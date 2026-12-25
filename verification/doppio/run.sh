#!/usr/bin/env bash
# Check the built Saari library with Doppio (x86-64 Linux). See README.md in this directory.
# Usage: verification/doppio/run.sh [OUT_DIR]      exit status 0: every check passed
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lean_dir=$(cd "$here/../../lean" && pwd)
out=$(mkdir -p "${1:-$here/out}" && cd "${1:-$here/out}" && pwd)
source "$here/doppio.conf"
[[ $(uname -sm) == "Linux x86_64" ]] || { echo "Doppio runs only on x86-64 Linux" >&2; exit 2; }
cd "$lean_dir"

# The binary, exactly the one its soundness theorem names.
src=${DOPPIO_DIR:-$out/doppio-src}
[[ -d $src ]] || git clone -q "$DOPPIO_URL" "$src"
git -C "$src" checkout -q "$DOPPIO_COMMIT"
doppio=$out/doppio
cp "$src/checker/bin/doppio" "$doppio"
echo "$DOPPIO_SHA256  $doppio" | sha256sum -c -

# leanexport comes with Lean 4.35 but elan has no shim for it, so use the toolchain's own folder.
export PATH="$(lake env lean --print-prefix)/bin:$PATH"
lean --version

verdict() { local s=0; "$doppio" "$1" || s=$?; return $s; }

# Controls: Doppio has to accept a true theorem and must not accept a sorry, an extra axiom or a false proof.
c=$out/controls; mkdir -p "$c"
cat > "$c/Controls.lean" <<'L'
theorem good (p : Prop) : p ∨ ¬p := Classical.em p
theorem hole : 1 + 1 = 3 := sorry
axiom bad : False
theorem fromBad : 1 + 1 = 3 := bad.elim
theorem two : 1 + 1 = 2 := rfl
theorem three : 1 + 1 = 3 → True := fun _ => trivial
L
(cd "$c" && lean -o Controls.olean Controls.lean > lean.log
 for n in good hole fromBad two; do LEAN_PATH=. leanexport Controls -- $n > $n.ndjson; done
 # A false proof: give the theorem `two` a type that its proof does not have.
 python3 - <<'P'
import json
lines = open("two.ndjson", encoding="utf-8").read().splitlines()
last = json.loads(lines[-1]); last["thm"]["type"] = json.loads(lines[-2])["ie"]
lines[-1] = json.dumps(last, separators=(",", ":"))
open("wrong.ndjson", "w", encoding="utf-8").write("\n".join(lines) + "\n")
P
)
for t in good:0 hole:2 fromBad:2 wrong:1; do
  s=0; verdict "$c/${t%:*}.ndjson" > /dev/null 2>&1 || s=$?
  [[ $s == "${t#*:}" ]] || { echo "FAIL: control ${t%:*} gave status $s, expected ${t#*:}"; exit 1; }
done
echo "OK: controls (accepts a true theorem; refuses sorry, an extra axiom and a false proof)"

# The headline theorem alone, then every audited theorem, with everything each rests on.
echo Saari.saari_planar_four_equal_mass > "$out/headline.txt"
sed -n 's/^#print axioms \([^ ]*\)$/\1/p' Saari/Audit.lean > "$out/audited.txt"
for set in headline:Saari.EqualMassTheorem audited:Saari; do
  name=${set%:*}; file=$out/$name.ndjson
  echo "== $name: $(wc -l < "$out/$name.txt") theorem(s)"
  SECONDS=0
  # shellcheck disable=SC2046
  lake env leanexport "${set#*:}" -- $(cat "$out/$name.txt") > "$file"
  echo "exported in ${SECONDS}s"
  python3 "$here/check_export.py" "$file" "$out/$name.txt" "$out/$name.export.json"
  SECONDS=0; s=0; verdict "$file" 2>&1 | tee "$out/$name.doppio.log" || s=${PIPESTATUS[0]}
  echo "{\"status\": $s, \"seconds\": $SECONDS}" > "$out/$name.doppio.json"
  [[ $s == 0 ]] || { echo "NOT ACCEPTED: Doppio ended with status $s on $name (1 rejected, 2 declined, 3 no claim, 125 not run)"; exit 1; }
  echo "ACCEPTED by Doppio: $name, ${SECONDS}s"
done
echo "CHECKED: Doppio accepts the equal-mass theorem and all $(wc -l < "$out/audited.txt") audited theorems."
