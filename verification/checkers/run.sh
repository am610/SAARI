#!/usr/bin/env bash
# Export the built Saari library and check it with Doppio, nanoda or con-leche. See ../proof-checkers.md.
#
# Usage:  verification/checkers/run.sh doppio|nanoda|con-leche [OUT_DIR]      exit status 0: every check passed
# Environment:
#   SETS           which theorems to check: "headline audited" (default), or only one of the two
#   JOBS           threads for nanoda (default 2) and con-leche (default 4); more threads need more memory
#   DOPPIO_DIR, CON_LECHE_DIR   existing clones to use instead of downloading
set -euo pipefail
usage() { sed -n '4,8s/^# \{0,1\}//p' "$0" >&2; exit 2; }
checker=${1:-}
case $checker in doppio|nanoda|con-leche) ;; *) usage ;; esac
here=$(cd "$(dirname "$0")" && pwd)
lean_dir=$(cd "$here/../../lean" && pwd)
mkdir -p "${2:-$here/out}"
out=$(cd "${2:-$here/out}" && pwd)
sets=${SETS:-headline audited}
for name in $sets; do case $name in headline|audited) ;; *) usage ;; esac; done
source "$here/../doppio/doppio.conf"
CON_LECHE_URL=https://github.com/leanprover/con-leche
CON_LECHE_COMMIT=542178dca2a26d2e2c69d4fde1a1a822f7495ae8

sha256() { if command -v sha256sum > /dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi; }
pinned_clone() {  # DIR URL COMMIT
  [[ -d $1 ]] || git clone -q "$2" "$1"
  [[ $(git -C "$1" rev-parse HEAD) == "$3" ]] || git -C "$1" checkout -q "$3"
}

# con-leche is built with its own Lean version, so this comes before Lean 4.35.0 goes on PATH.
if [[ $checker == con-leche ]]; then
  src=${CON_LECHE_DIR:-$out/con-leche-src}
  pinned_clone "$src" "$CON_LECHE_URL" "$CON_LECHE_COMMIT"
  (cd "$src" && elan run --install "$(cat lean-toolchain)" lake build con-leche)
  bin=$src/.lake/build/bin/con-leche
fi

# leanexport and nanoda_bin come with Lean 4.35.0. elan has no shim for them, so use the toolchain's own folder.
cd "$lean_dir"
export PATH="$(lake env lean --print-prefix)/bin:$PATH"
lean --version
lake build --no-build Saari > "$out/$checker.lake.log" 2>&1 ||
  { echo "The library is not built, or not up to date with the sources. Run 'make lean-build' first." >&2; exit 2; }

case $checker in
  doppio)
    [[ $(uname -sm) == "Linux x86_64" ]] || { echo "Doppio runs only on x86-64 Linux" >&2; exit 2; }
    pinned_clone "${DOPPIO_DIR:-$out/doppio-src}" "$DOPPIO_URL" "$DOPPIO_COMMIT"
    # A private copy of the binary, exactly the one its soundness theorem names.
    bin=$out/doppio
    cp "${DOPPIO_DIR:-$out/doppio-src}/checker/bin/doppio" "$bin"
    echo "$DOPPIO_SHA256  $bin" | sha256sum -c - ;;
  nanoda) bin=$(command -v nanoda_bin) ;;
esac
sha256 "$bin"

# check EXPORT NAMES: run the checker on one export. Its exit status is the checker's.
check() {
  case $checker in
    doppio) "$bin" "$1" ;;
    nanoda)
      python3 - "$1" "$2" "${JOBS:-2}" > "$1.nanoda-config.json" <<'P'
import json, sys
export, names, threads = sys.argv[1:]
json.dump({"export_file_path": export, "use_stdin": False,
           "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
           "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
           "num_threads": int(threads), "pp_declars": open(names, encoding="utf-8").read().split(),
           "pp_to_stdout": True, "print_success_message": True}, sys.stdout, indent=1)
P
      (ulimit -s unlimited 2> /dev/null || true; "$bin" "$1.nanoda-config.json") ;;
    con-leche)
      (ulimit -s unlimited 2> /dev/null || true
       "$bin" --verified --jobs="${JOBS:-4}" --no-loop-partial-evaluation "$1") ;;
  esac
}

# Controls: the checker has to accept two true theorems and must not accept a sorry, an extra axiom or a false proof.
c=$out/controls-$checker; mkdir -p "$c"
cat > "$c/Controls.lean" <<'L'
theorem good (p : Prop) : p ∨ ¬p := Classical.em p
theorem hole : 1 + 1 = 3 := sorry
axiom bad : False
theorem fromBad : 1 + 1 = 3 := bad.elim
theorem two : 1 + 1 = 2 := rfl
L
(cd "$c" && lean -o Controls.olean Controls.lean > lean.log
 for n in good hole fromBad two; do echo $n > $n.txt; LEAN_PATH=. leanexport Controls -- $n > $n.ndjson; done
 # A false proof: give the theorem `two` a type that its proof does not have.
 python3 - <<'P'
import json
lines = open("two.ndjson", encoding="utf-8").read().splitlines()
last = json.loads(lines[-1]); last["thm"]["type"] = json.loads(lines[-2])["ie"]
lines[-1] = json.dumps(last, separators=(",", ":"))
open("wrong.ndjson", "w", encoding="utf-8").write("\n".join(lines) + "\n")
P
 cp two.txt wrong.txt)
case $checker in
  nanoda) refuse="hole:1 fromBad:1 wrong:101" ;;   # 1: extra axiom; 101: the checker stops at the false proof
  *) refuse="hole:2 fromBad:2 wrong:1" ;;          # 2: declined; 1: rejected
esac
for t in good:0 two:0 $refuse; do
  n=${t%:*}; s=0; check "$c/$n.ndjson" "$c/$n.txt" > "$c/$n.log" 2>&1 || s=$?
  [[ $s == "${t#*:}" ]] || { echo "FAIL: control $n gave status $s, expected ${t#*:}; see $c/$n.log"; exit 1; }
done
echo "OK: controls (accepts two true theorems; refuses sorry, an extra axiom and a false proof)"

# The main theorem alone ("headline"), and all theorems of Saari/Audit.lean ("audited"), with everything they rest on.
# The three checkers share these exports. An export older than the built library is made again.
echo Saari.saari_planar_four_equal_mass > "$out/headline.txt"
sed -n 's/^#print axioms \([^ ]*\)$/\1/p' Saari/Audit.lean > "$out/audited.txt"
for name in $sets; do
  file=$out/$name.ndjson; names=$out/$name.txt
  module=Saari; [[ $name == audited ]] || module=Saari.EqualMassTheorem
  echo "== $name: $(wc -l < "$names" | tr -d ' ') theorem(s)"
  (
    # One export at a time, so that checkers started together share it.
    if command -v flock > /dev/null; then flock 9; fi
    if [[ ! -s $file || -n $(find .lake/build/lib/lean Saari/Audit.lean \( -name '*.olean' -o -name Audit.lean \) -newer "$file" | head -n 1) ]]; then
      # shellcheck disable=SC2046
      lake env leanexport "$module" -- $(cat "$names") > "$file.$checker.tmp"
      mv "$file.$checker.tmp" "$file"
    fi
  ) 9> "$out/$name.lock"
  python3 "$here/../doppio/check_export.py" "$file" "$names" "$out/$name.$checker.export.json"
  sha256 "$file"
  SECONDS=0; s=0
  check "$file" "$names" > "$out/$name.$checker.log" 2>&1 || s=$?
  tail -n 3 "$out/$name.$checker.log"
  echo "{\"checker\": \"$checker\", \"status\": $s, \"seconds\": $SECONDS}" > "$out/$name.$checker.json"
  [[ $s == 0 ]] || { echo "NOT ACCEPTED: $checker ended with status $s on $name; see $out/$name.$checker.log"; exit 1; }
  echo "ACCEPTED by $checker: $name, ${SECONDS}s"
done
echo "CHECKED: $checker accepts: $sets."
