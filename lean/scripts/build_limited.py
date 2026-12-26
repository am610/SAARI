#!/usr/bin/env python3
"""Build the Saari library on a machine with limited memory.

A plain `lake build` can run several of the heavy certificate modules at once and exceed 36 GiB.
This script runs one `lake build <Module>` per module, in dependency order, and starts a module only
if the expected peak memory of all running modules stays within the budget. It ends with a plain
`lake build Saari`, so Lake itself confirms that everything is up to date.

Usage: python3 scripts/build_limited.py [--mem GIB] [--jobs N] [--threads N] [--log-dir DIR] [LEAN_DIR]
Environment: LAKE (default `lake`).
"""
import argparse, json, os, re, resource, subprocess, sys, time

# Expected peak resident memory in GiB, from lean/README.md with a small margin. First match wins.
PEAK = [
    (r"EqualMassDimOne\.TTUnifP0$", 19), (r"EqualMassDimOne\.TTGen$", 15),
    (r"TriangleMarchIndepOkR$", 14.5), (r"TriangleElimMem(P|K)\d", 17.5), (r"TriangleElimGoldenHeavy[45]", 18), (r"RuppertCerts$", 14),
    (r"RectCerts[PQ]$", 12.5), (r"TriangleMarchIndepYNode\d+$", 9.2),
    (r"TriangleMarchGoldenYOkR$|TriangleElimGoldenHeavy|FastCert$", 9),
    (r"\.EqualMassDimTwo", 4.2), (r".", 6),
]


# About this much of each peak is Mathlib's compiled files, which all Lean processes share.
SHARED = 1.5


def peak(module):
    return next(gib for pattern, gib in PEAK if re.search(pattern, module)) - SHARED


def preload(lean_dir):
    """Read the compiled files once in sequence; loading them page by page from a disk is very slow."""
    total = 0
    for root in (os.path.join(lean_dir, ".lake", "packages"),):
        for folder, _, files in os.walk(root):
            for name in files:
                if ".olean" in name:
                    with open(os.path.join(folder, name), "rb") as fh:
                        while chunk := fh.read(1 << 22):
                            total += len(chunk)
    return total / 2**30


def import_graph(lean_dir):
    graph, todo = {}, ["Saari"]
    while todo:
        module = todo.pop()
        if module in graph:
            continue
        with open(os.path.join(lean_dir, *module.split(".")) + ".lean", encoding="utf-8") as fh:
            graph[module] = set(re.findall(r"^import (Saari\S*)", fh.read(), flags=re.M))
        todo += graph[module]
    return graph


def heights(graph):
    """Length of the longest chain of modules that wait for each module; the longest goes first."""
    users = {m: [n for n in graph if m in graph[n]] for m in graph}
    memo = {}
    def height(m):
        if m not in memo:
            memo[m] = 1 + max((height(u) for u in users[m]), default=0)
        return memo[m]
    return {m: height(m) for m in graph}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("lean_dir", nargs="?", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument("--mem", type=float, default=24, help="memory budget in GiB, beside about 4 GiB for Mathlib (default 24)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() // 2, help="most modules at once (default: half the hardware threads)")
    ap.add_argument("--threads", type=int, default=4, help="LEAN_NUM_THREADS per module (default 4)")
    ap.add_argument("--log-dir", default="build-logs")
    args = ap.parse_args()
    lake, log_dir = os.environ.get("LAKE", "lake"), os.path.abspath(args.log_dir)
    os.makedirs(log_dir, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.threads))
    graph = import_graph(args.lean_dir)
    order = heights(graph)
    too_big = [m for m in graph if peak(m) > args.mem]
    if too_big:
        sys.exit("budget of %g GiB is too small for %s" % (args.mem, ", ".join(too_big)))

    began = time.time()
    print("read %.1f GiB of compiled Mathlib in %.0fs" % (preload(args.lean_dir), time.time() - began), flush=True)
    done, running, tried, times = set(), {}, {}, {}
    waiting, start = set(graph) - {"Saari"}, time.time()

    def launch(module):
        log = open(os.path.join(log_dir, module + ".log"), "a", encoding="utf-8")
        proc = subprocess.Popen([lake, "build", module], cwd=args.lean_dir, env=env, stdout=log, stderr=log)
        running[module] = (proc, log, time.time())
        tried[module] = tried.get(module, 0) + 1

    while waiting or running:
        ready = sorted((m for m in waiting if graph[m] <= done), key=lambda m: (-order[m], m))
        for module in ready:
            used = sum(peak(m) for m in running)
            # A module that failed once gets the machine to itself the second time.
            alone = tried.get(module) or any(tried[m] > 1 for m in running)
            if len(running) < args.jobs and used + peak(module) <= args.mem and not (alone and running):
                waiting.discard(module)
                launch(module)
        time.sleep(1)
        for module, (proc, log, began) in list(running.items()):
            if proc.poll() is None:
                continue
            log.close()
            del running[module]
            seconds = time.time() - began
            if proc.returncode == 0:
                done.add(module)
                times[module] = round(seconds)
                print("[%3d/%d] %6.0fs  %s (%.0fs)" % (len(done), len(graph), time.time() - start, module, seconds), flush=True)
            elif tried[module] < 2:
                print("RETRY alone: %s (exit %d)" % (module, proc.returncode), flush=True)
                waiting.add(module)
            else:
                for other, _, _ in running.values():
                    other.terminate()
                sys.exit("FAILED: %s, see %s" % (module, os.path.join(log_dir, module + ".log")))

    with open(os.path.join(log_dir, "Saari.log"), "w", encoding="utf-8") as log:
        final = subprocess.run([lake, "build", "Saari"], cwd=args.lean_dir, env=env, stdout=log, stderr=log)
    if final.returncode:
        sys.exit("FAILED: lake build Saari, see %s" % os.path.join(log_dir, "Saari.log"))
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    summary = {"modules": len(graph), "wall_seconds": round(time.time() - start),
               "cpu_seconds": round(usage.ru_utime + usage.ru_stime),
               "peak_gib_one_process": round(usage.ru_maxrss / 2**20, 1),  # ru_maxrss is in KiB on Linux
               "retried": sorted(m for m in tried if tried[m] > 1), "module_seconds": times}
    with open(os.path.join(log_dir, "summary.json"), "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=1)
    print("BUILT: %(modules)d modules, %(wall_seconds)d s wall, %(cpu_seconds)d s CPU, "
          "peak %(peak_gib_one_process)s GiB in one process" % summary)


if __name__ == "__main__":
    main()
