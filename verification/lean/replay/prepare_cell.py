"""Prepare the split Lean proof for one physical coefficient at (order, scale, angle).

Run from any directory. The polynomial input and chart generators are versioned here.
The command prints the Lake target. Only Lean can verify the generated equalities.
"""
import argparse
import fcntl
import filecmp
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent


def prepare(order, scale, angle, work):
    source = PROJECT / "SaariVerification"
    stage = work / source.name
    stage.mkdir()
    suffix = f"Scale{scale}Angle{angle}"
    tag = f"FiniteTriangleIndependent{suffix}Jet"
    cell = f"FiniteTriangleIndependentIntegerOrder{order}{suffix}"
    patterns = [f"{tag}*.lean", f"FiniteTriangleIndependentIntegerOrder[2-5]{suffix}.lean",
                f"FiniteTriangleIndependentIntegerOrder[2-5]{suffix}*Prefix.lean"]
    for pattern in patterns:
        for path in source.glob(pattern):
            shutil.copyfile(path, stage / path.name)

    env = dict(os.environ, PYTHONPATH=os.pathsep.join(filter(None, [
        str(HERE / "python"), os.environ.get("PYTHONPATH")])))

    def run(helper, *args):
        subprocess.run([sys.executable, HERE / helper, *map(str, args)],
                       cwd=work, env=env, check=True)

    def exists(name):
        return (stage / f"{tag}{name}.lean").is_file()

    def potential(k):
        parts = ["Data", "Sum", "Product", "Archive"]
        if not all(exists(f"Potential{k}{part}") for part in parts) or not exists("Data"):
            run("python/generate_triangle_independent_potential_checkpoint.py",
                HERE / "independent6.sing", scale, angle, k, stage)

    potential(2)
    if not exists("Row0"):
        run("generate-row-proofs.py", scale, angle, 1 if (scale, angle) == (1, 0) else 0)
    if not exists("Local2Positions"):
        run("make-local-table-checks.py", scale, angle, 3)
    run("make-prefix-modules.py", scale, angle)
    if not exists("Local2PairingX"):
        run("make-known-resonance-check.py", scale, angle)
        run("make-physical-pairing-data.py", scale, angle)
    run("make-dense-positions.py", scale, angle, 3)

    if order == 2:
        prefix, theorem = "DensePrefix", "dense_prefix"
    else:
        if not exists("HighData"):
            run("make-high-table.py", scale, angle)
        potential(order)
        run("make-high-prefixes.py", scale, angle, order)
        prefix, theorem = "Prefix", "prefix"

    ns = "SaariVerification.IndependentPhysicalShape.IntegerGrid"
    final = stage / f"{cell}.lean"
    name = f"order{order}_scale{scale}_angle{angle}"
    final.write_text(f"import SaariVerification.{cell}{prefix}\n\nnamespace {ns}\n"
                     f"theorem {name} : lhs {order-2} {scale-1} {angle} = "
                     f"rhs {order-2} {scale-1} {angle} := {theorem}_{name}\nend {ns}\n")
    # Publish dependencies first. Identical files keep their timestamps for incremental builds.
    for path in sorted(stage.glob("*.lean"), key=lambda p: (p == final, p.name)):
        target = source / path.name
        if not target.exists() or not filecmp.cmp(path, target, shallow=False):
            path.replace(target)
    print(f"lake build +SaariVerification.{cell}:olean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=range(2, 6))
    parser.add_argument("scale", type=int)
    parser.add_argument("angle", type=int)
    args = parser.parse_args()
    if args.scale < 1 or args.angle < 0 or args.scale + args.angle > args.order + 2:
        parser.error("require scale >= 1, angle >= 0 and scale + angle <= order + 2")
    scratch = PROJECT / ".lake" / "prepare-cell"
    scratch.mkdir(parents=True, exist_ok=True)
    with (scratch / f"{args.scale}-{args.angle}.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with tempfile.TemporaryDirectory(dir=scratch) as tmp:
            prepare(args.order, args.scale, args.angle, Path(tmp))


if __name__ == "__main__":
    main()
