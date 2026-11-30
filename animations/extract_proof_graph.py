#!/usr/bin/env python3
"""Extract the real dependency graph of the SAARI proof repository and render
an interactive bioluminescent neural-tree visualization (HTML5 Canvas with
one-click 4K PNG export).

Zero external dependencies (Python 3 standard library only).
"""

from __future__ import annotations

import ast
import json
import os
import re
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "manuscript" / "main.tex"
OUT_JSON = Path(__file__).resolve().parent / "proof_graph.json"
OUT_HTML = Path(__file__).resolve().parent / "saari_dependency_graph.html"


# ---------------------------------------------------------------------------
# 1. Parse main.tex into structural blocks with labels, line counts, and refs
# ---------------------------------------------------------------------------
HEADER_RE = re.compile(r"^\\(section|subsection|paragraph)\*?\{([^}]*)\}")
LABEL_RE = re.compile(r"\\label\{([^}]+)\}")
REF_RE = re.compile(r"\\(?:(?:eq)?ref\{([^}]+)\}|hyperref\[([^\]]+)\])")
FILE_RE = re.compile(
    r"\\(?:path|texttt)\{([^}]*\.(?:py|json|sing|json\.gz))\}"
)


def clean_latex_title(raw: str) -> str:
    s = re.sub(r"\$([^$]*)\$", r"\1", raw)
    s = re.sub(r"\\[a-zA-Z]+\{([^}]*)\}", r"\1", s)
    s = s.replace("\\", "").replace("{", "").replace("}", "")
    return " ".join(s.split()).strip()


def parse_main_tex(tex_path: Path):
    lines = tex_path.read_text(encoding="utf-8", errors="replace").splitlines()
    blocks = []
    current = {
        "kind": "preamble",
        "title": "Theorem & Abstract",
        "start_line": 1,
        "lines": [],
        "labels": [],
        "refs": set(),
        "files": set(),
    }

    for idx, line in enumerate(lines, start=1):
        m = HEADER_RE.match(line.strip())
        if m:
            if current["lines"]:
                current["end_line"] = idx - 1
                blocks.append(current)
            kind, raw_title = m.group(1), m.group(2)
            current = {
                "kind": kind,
                "title": clean_latex_title(raw_title),
                "start_line": idx,
                "lines": [line],
                "labels": [],
                "refs": set(),
                "files": set(),
            }
        else:
            current["lines"].append(line)

        for lab in LABEL_RE.findall(line):
            current["labels"].append(lab)
        for ref_pair in REF_RE.findall(line):
            ref = ref_pair[0] or ref_pair[1]
            if ref:
                current["refs"].add(ref)
        for fref in FILE_RE.findall(line):
            cleaned = fref.replace("\\_", "_").strip()
            current["files"].add(cleaned)

    current["end_line"] = len(lines)
    blocks.append(current)

    nodes = {}
    label_to_node = {}
    for b in blocks:
        if b["kind"] == "preamble":
            continue
        nid = b["labels"][0] if b["labels"] else f"tex:{b['kind']}:{b['start_line']}"
        if nid in nodes:
            nid = f"{nid}:{b['start_line']}"
        for lab in b["labels"]:
            label_to_node[lab] = nid
        nodes[nid] = {
            "id": nid,
            "kind": f"tex_{b['kind']}",
            "title": b["title"],
            "file": tex_path.relative_to(ROOT).as_posix(),
            "start_line": b["start_line"],
            "end_line": b["end_line"],
            "line_count": b["end_line"] - b["start_line"] + 1,
            "labels": b["labels"],
            "raw_refs": sorted(b["refs"]),
            "raw_files": sorted(b["files"]),
        }

    return nodes, label_to_node, len(lines)


# ---------------------------------------------------------------------------
# 2. Parse Python scripts and audit files in the repository
# ---------------------------------------------------------------------------
def parse_python_and_audit(root: Path):
    verification = root / "verification"
    py_files = sorted(
        p for p in verification.glob("*.py") if p.is_file() and p.name != "__init__.py"
    )
    py_modules = {p.stem: p for p in py_files}
    nodes = {}
    edges = []

    for p in py_files:
        text = p.read_text(encoding="utf-8", errors="replace")
        line_count = len(text.splitlines())
        nid = f"py:{p.name}"
        doc_title = p.name
        try:
            tree = ast.parse(text)
            doc = ast.get_docstring(tree)
            if doc:
                first_line = doc.strip().splitlines()[0].strip().rstrip(".")
                if first_line:
                    doc_title = f"{p.name} — {first_line[:64]}"
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        mod = alias.name.split(".")[0]
                        if mod in py_modules and mod != p.stem:
                            edges.append((nid, f"py:{py_modules[mod].name}", "import"))
                elif isinstance(node, ast.ImportFrom) and node.module:
                    mod = node.module.split(".")[0]
                    if mod in py_modules and mod != p.stem:
                        edges.append((nid, f"py:{py_modules[mod].name}", "import"))
        except SyntaxError:
            pass

        nodes[nid] = {
            "id": nid,
            "kind": "python",
            "title": doc_title,
            "short_label": p.name,
            "file": p.relative_to(root).as_posix(),
            "line_count": line_count,
        }

    audit_dir = verification / "audit"
    if audit_dir.is_dir():
        for p in sorted(audit_dir.glob("*.sing")):
            text = p.read_text(encoding="utf-8", errors="replace")
            nid = f"sing:audit/{p.name}"
            nodes[nid] = {
                "id": nid,
                "kind": "singular",
                "title": f"audit/{p.name}",
                "short_label": p.name,
                "file": p.relative_to(root).as_posix(),
                "line_count": len(text.splitlines()),
            }

    return nodes, edges


# ---------------------------------------------------------------------------
# 3. Build unified directed graph & compute Spine / Branch / Dust tiers
# ---------------------------------------------------------------------------
def build_graph():
    tex_nodes, label_to_node, total_tex_lines = parse_main_tex(TEX_PATH)
    code_nodes, code_edges = parse_python_and_audit(ROOT)

    nodes = {}
    for nid, n in tex_nodes.items():
        n["short_label"] = n["labels"][0].replace("sec:", "") if n["labels"] else n["title"][:28]
        nodes[nid] = n
    for nid, n in code_nodes.items():
        nodes[nid] = n

    edge_set = set()
    edges = []

    def add_edge(src: str, dst: str, etype: str):
        if src == dst or src not in nodes or dst not in nodes:
            return
        key = (src, dst, etype)
        if key not in edge_set:
            edge_set.add(key)
            edges.append({"source": src, "target": dst, "type": etype})

    for nid, n in tex_nodes.items():
        for r in n["raw_refs"]:
            if r in label_to_node:
                add_edge(nid, label_to_node[r], "ref")
        for fref in n["raw_files"]:
            fname = os.path.basename(fref)
            if f"py:{fname}" in nodes:
                add_edge(nid, f"py:{fname}", "verifier")
            elif f"sing:audit/{fname}" in nodes:
                add_edge(nid, f"sing:audit/{fname}", "singular")

    for src, dst, etype in code_edges:
        add_edge(src, dst, etype)

    tex_ordered = sorted(tex_nodes.values(), key=lambda x: x["start_line"])
    current_sec = None
    for n in tex_ordered:
        if n["kind"] == "tex_section":
            current_sec = n["id"]
        elif current_sec is not None:
            if nodes[current_sec]["line_count"] <= 45:
                add_edge(current_sec, n["id"], "contains")

    adj = {nid: [] for nid in nodes}
    rev_adj = {nid: [] for nid in nodes}
    for e in edges:
        adj[e["source"]].append(e["target"])
        rev_adj[e["target"]].append(e["source"])

    def bfs_distances(roots: list[str]) -> dict[str, int]:
        dist = {}
        q = deque()
        for r in roots:
            if r in nodes:
                dist[r] = 0
                q.append(r)
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    q.append(v)
        return dist

    main_root = "sec:proof-of-main-theorem"
    eq_roots = [
        "sec:equal-mass-no-orbit-curve",
        "sec:no-equal-mass-orbit-surface",
        "sec:surface-forces-equal-masses",
        "sec:no-dimension-three",
    ]

    main_dist = bfs_distances([main_root])
    eq_dist = bfs_distances([r for r in eq_roots if r in nodes])

    for nid, n in nodes.items():
        d = main_dist.get(nid)
        n["main_depth"] = d
        n["in_equal_mass"] = nid in eq_dist
        n["out_degree"] = len(adj[nid])
        n["in_degree"] = len(rev_adj[nid])

        if d is None:
            n["tier"] = "dust"
        elif n["kind"].startswith("tex_") and (d <= 2 or (d == 3 and n["in_degree"] >= 3)):
            n["tier"] = "spine"
        else:
            n["tier"] = "branch"

    stats = {
        "total_nodes": len(nodes),
        "total_edges": len(edges),
        "total_tex_lines": total_tex_lines,
        "total_py_files": sum(1 for n in nodes.values() if n["kind"] == "python"),
        "total_py_lines": sum(
            n["line_count"] for n in nodes.values() if n["kind"] == "python"
        ),
        "tiers": {},
    }
    for tier in ("spine", "branch", "dust"):
        tnodes = [n for n in nodes.values() if n["tier"] == tier]
        stats["tiers"][tier] = {
            "count": len(tnodes),
            "tex_nodes": sum(1 for n in tnodes if n["kind"].startswith("tex_")),
            "code_nodes": sum(1 for n in tnodes if not n["kind"].startswith("tex_")),
            "tex_lines": sum(
                n["line_count"] for n in tnodes if n["kind"].startswith("tex_")
            ),
            "code_lines": sum(
                n["line_count"] for n in tnodes if not n["kind"].startswith("tex_")
            ),
        }

    clean_nodes = []
    for n in nodes.values():
        cn = {k: v for k, v in n.items() if k not in ("raw_refs", "raw_files")}
        clean_nodes.append(cn)

    return {
        "meta": {
            "project": "Saari's Conjecture (Planar 4-Body Problem)",
            "root_node": main_root,
            "stats": stats,
        },
        "nodes": clean_nodes,
        "edges": edges,
    }


# ---------------------------------------------------------------------------
# 4. Generate standalone bioluminescent HTML5 Canvas explorer + 4K PNG export
# ---------------------------------------------------------------------------
HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>SAARI — Proof Dependency Graph</title>
<style>
  * { box-sizing: border-box; margin: 0; padding: 0; }
  html, body {
    width: 100%; height: 100%; overflow: hidden;
    background: #05050a; color: #e9e4f5;
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
  }
  canvas { display: block; width: 100vw; height: 100vh; cursor: grab; }
  canvas:active { cursor: grabbing; }

  #hud-top {
    position: fixed; top: 16px; left: 18px; right: 18px;
    display: flex; justify-content: space-between; align-items: flex-start;
    pointer-events: none; z-index: 10;
  }
  .panel {
    background: rgba(10, 8, 18, 0.78);
    border: 1px solid rgba(210, 110, 255, 0.22);
    border-radius: 10px;
    padding: 12px 15px;
    backdrop-filter: blur(8px);
    pointer-events: auto;
    box-shadow: 0 0 28px rgba(180, 60, 255, 0.12);
  }
  h1 {
    font-size: 13px; letter-spacing: 0.08em; text-transform: uppercase;
    color: #ff9be8; font-weight: 600; margin-bottom: 4px;
  }
  .sub { font-size: 11px; color: #a79ec0; line-height: 1.45; }
  .controls { display: flex; gap: 8px; flex-wrap: wrap; align-items: center; }
  button {
    background: rgba(175, 70, 255, 0.14);
    border: 1px solid rgba(220, 120, 255, 0.35);
    color: #f3e6ff; font-family: inherit; font-size: 11px;
    padding: 6px 10px; border-radius: 6px; cursor: pointer;
    transition: all 0.15s ease;
  }
  button:hover { background: rgba(210, 90, 255, 0.28); border-color: #ff9be8; }
  button.active {
    background: rgba(255, 110, 220, 0.32);
    border-color: #ffb8f0; color: #ffffff;
    box-shadow: 0 0 12px rgba(255, 110, 220, 0.35);
  }

  #hud-bottom {
    position: fixed; bottom: 16px; left: 18px;
    pointer-events: none; z-index: 10;
  }
  .legend-row { display: flex; align-items: center; gap: 8px; font-size: 11px; margin: 3px 0; color: #cfc7e3; }
  .dot { width: 9px; height: 9px; border-radius: 50%; display: inline-block; }
  .dot-spine { background: #fff0fc; box-shadow: 0 0 10px #ff5ce1, 0 0 18px #ff5ce1; }
  .dot-branch { background: #c56bff; box-shadow: 0 0 8px #a53dff; }
  .dot-dust { background: #4a4859; }

  #tooltip {
    position: fixed; display: none; max-width: 340px;
    background: rgba(12, 9, 22, 0.94);
    border: 1px solid rgba(255, 140, 235, 0.48);
    border-radius: 8px; padding: 10px 12px;
    font-size: 11px; line-height: 1.45; pointer-events: none; z-index: 20;
    box-shadow: 0 6px 30px rgba(0,0,0,0.7), 0 0 18px rgba(220, 80, 255, 0.25);
  }
  #tooltip .t-title { color: #ffffff; font-weight: 600; margin-bottom: 4px; font-size: 12px; }
  #tooltip .t-meta { color: #d5b4ff; margin-bottom: 4px; }
  #tooltip .t-sub { color: #9c93b5; font-size: 10px; }
</style>
</head>
<body>
<canvas id="c"></canvas>

<div id="hud-top">
  <div class="panel">
    <h1>Saari's Conjecture (N = 4) — Proof Dependency Spine</h1>
    <div class="sub" id="stats-line"></div>
  </div>
  <div class="panel controls">
    <button id="btn-all" class="active">Full 4-Body Proof</button>
    <button id="btn-eq">Equal-Mass Sub-Spine</button>
    <button id="btn-dust" class="active">Show Dust</button>
    <button id="btn-labels" class="active">Margin Labels</button>
    <button id="btn-reset">Reset View</button>
    <button id="btn-export">Export 4K PNG</button>
  </div>
</div>

<div id="hud-bottom">
  <div class="panel" style="padding: 9px 13px;">
    <div class="legend-row"><span class="dot dot-spine"></span><span id="leg-spine"></span></div>
    <div class="legend-row"><span class="dot dot-branch"></span><span id="leg-branch"></span></div>
    <div class="legend-row"><span class="dot dot-dust"></span><span id="leg-dust"></span></div>
  </div>
</div>

<div id="tooltip"></div>

<script>
const GRAPH = __GRAPH_JSON__;

function mulberry32(a) {
  return function() {
    let t = a += 0x6D2B79F5;
    t = Math.imul(t ^ t >>> 15, t | 1);
    t ^= t + Math.imul(t ^ t >>> 7, t | 61);
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
}
const rand = mulberry32(20261124);

const nodes = GRAPH.nodes;
const edges = GRAPH.edges;
const nodeMap = new Map(nodes.map(n => [n.id, n]));
const stats = GRAPH.meta.stats;

document.getElementById("stats-line").textContent =
  `${stats.total_tex_lines.toLocaleString()} lines of LaTeX · ${stats.total_py_files} Python verifiers (${stats.total_py_lines.toLocaleString()} lines) · ${stats.total_nodes} nodes · ${stats.total_edges} edges`;
document.getElementById("leg-spine").textContent =
  `Main proof spine — ${stats.tiers.spine.count} core sections (${stats.tiers.spine.tex_lines.toLocaleString()} lines)`;
document.getElementById("leg-branch").textContent =
  `Supporting lemmas & verifiers — ${stats.tiers.branch.count} nodes (${(stats.tiers.branch.tex_lines + stats.tiers.branch.code_lines).toLocaleString()} lines)`;
document.getElementById("leg-dust").textContent =
  `Exploratory scaffolding / dust — ${stats.tiers.dust.count} unused nodes (${(stats.tiers.dust.tex_lines + stats.tiers.dust.code_lines).toLocaleString()} lines)`;

const spineNodes = nodes.filter(n => n.tier === "spine");
const branchNodes = nodes.filter(n => n.tier === "branch");
const dustNodes = nodes.filter(n => n.tier === "dust");

spineNodes.sort((a, b) =>
  (a.main_depth - b.main_depth) ||
  (b.in_degree - a.in_degree) ||
  ((a.start_line || 0) - (b.start_line || 0))
);

spineNodes.forEach((n, i) => {
  const t = spineNodes.length > 1 ? i / (spineNodes.length - 1) : 0;
  const y = -980 + t * 1960;
  const wave = Math.sin(t * Math.PI * 2.1 - 0.35) * 95 + Math.sin(t * Math.PI * 5.0) * 18;
  const jitter = (n.main_depth === 0) ? 0 : (rand() - 0.5) * 34;
  n.x = wave + jitter;
  n.y = y;
  n.r = n.main_depth === 0 ? 11 : Math.min(8.5, 3.6 + Math.sqrt(n.in_degree + 1) * 1.15);
});

const placed = new Set(spineNodes.map(n => n.id));
const neighborsOf = new Map(nodes.map(n => [n.id, []]));
edges.forEach(e => {
  neighborsOf.get(e.source).push(e.target);
  neighborsOf.get(e.target).push(e.source);
});

branchNodes.sort((a, b) => (a.main_depth - b.main_depth) || (b.in_degree - a.in_degree));
branchNodes.forEach((n, idx) => {
  const nbs = neighborsOf.get(n.id).filter(id => placed.has(id));
  let ay = -900 + rand() * 1800;
  let ax = 0;
  if (nbs.length > 0) {
    ay = nbs.reduce((s, id) => s + nodeMap.get(id).y, 0) / nbs.length;
    ax = nbs.reduce((s, id) => s + nodeMap.get(id).x, 0) / nbs.length;
  }
  const side = (idx % 2 === 0 ? 1 : -1);
  const depthSpread = 120 + Math.min(4, (n.main_depth || 2) - 1) * 115 + rand() * 210;
  const yJitter = (rand() - 0.42) * 260;
  n.x = ax + side * depthSpread;
  n.y = Math.max(-1040, Math.min(1060, ay + yJitter));
  n.r = n.kind === "python" ? 3.8 : 3.2;
  placed.add(n.id);
});

for (let iter = 0; iter < 18; iter++) {
  for (let i = 0; i < branchNodes.length; i++) {
    const a = branchNodes[i];
    for (let j = i + 1; j < branchNodes.length; j++) {
      const b = branchNodes[j];
      const dx = a.x - b.x, dy = a.y - b.y;
      const d2 = dx * dx + dy * dy + 1;
      if (d2 < 2600) {
        const f = (2600 - d2) / 2600 * 3.2;
        const d = Math.sqrt(d2);
        a.x += (dx / d) * f; a.y += (dy / d) * f;
        b.x -= (dx / d) * f; b.y -= (dy / d) * f;
      }
    }
  }
}

dustNodes.forEach((n, idx) => {
  const angle = rand() * Math.PI * 2;
  const side = idx % 2 === 0 ? 1 : -1;
  const band = 260 + rand() * 580;
  n.x = side * band + Math.cos(angle) * 120;
  n.y = -1080 + rand() * 2160;
  n.r = 2.0 + rand() * 1.2;
});

const CALLOUT_IDS = [
  "sec:proof-of-main-theorem",
  "sec:no-dimension-three",
  "sec:surface-forces-equal-masses",
  "sec:no-equal-mass-orbit-surface",
  "sec:equal-mass-no-orbit-curve",
  "sec:doubled-mass-saari",
  "sec:triple-mass-saari",
  "sec:finite-exception-saari",
  "sec:distinct-mass-exclusion",
  "sec:single-repetition-completion",
  "sec:higher-dimensional-adjacent-boundary",
  "sec:generic-shape-exclusion",
  "py:critical_equal_index_exclusion.py",
  "py:balanced_tie_exclusion.py",
  "py:single_repeated_tie_exclusion.py",
  "py:fifth_equal_index_exclusion.py",
].filter(id => nodeMap.has(id));

const canvas = document.getElementById("c");
const ctx = canvas.getContext("2d");

let mode = "all";
let showDust = true;
let showLabels = true;
let hovered = null;

let view = { x: 0, y: 0, scale: 1 };
function resetView() {
  const w = window.innerWidth, h = window.innerHeight;
  view.scale = Math.min(w / 1850, h / 2350) * 0.96;
  view.x = w / 2;
  view.y = h / 2 + 10;
}

function resize() {
  const dpr = window.devicePixelRatio || 1;
  canvas.width = Math.floor(window.innerWidth * dpr);
  canvas.height = Math.floor(window.innerHeight * dpr);
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  if (!view._init) { resetView(); view._init = true; }
  draw(ctx, window.innerWidth, window.innerHeight, view);
}
window.addEventListener("resize", resize);

function drawEdgeCurve(g, a, b, bend) {
  const mx = (a.x + b.x) * 0.5;
  const my = (a.y + b.y) * 0.5;
  const dx = b.x - a.x, dy = b.y - a.y;
  const cx = mx - dy * bend;
  const cy = my + dx * bend;
  g.beginPath();
  g.moveTo(a.x, a.y);
  g.quadraticCurveTo(cx, cy, b.x, b.y);
  g.stroke();
}

function draw(g, W, H, v, isExport = false) {
  g.save();
  g.globalCompositeOperation = "source-over";
  const bg = g.createRadialGradient(W * 0.5, H * 0.45, 40, W * 0.5, H * 0.5, Math.max(W, H) * 0.75);
  bg.addColorStop(0, "#12081c");
  bg.addColorStop(0.45, "#090612");
  bg.addColorStop(1, "#040408");
  g.fillStyle = bg;
  g.fillRect(0, 0, W, H);

  g.translate(v.x, v.y);
  g.scale(v.scale, v.scale);

  if (showDust) {
    g.lineWidth = 1.0;
    g.strokeStyle = "rgba(110, 102, 138, 0.14)";
    for (const e of edges) {
      const a = nodeMap.get(e.source), b = nodeMap.get(e.target);
      if (a.tier === "dust" || b.tier === "dust") {
        drawEdgeCurve(g, a, b, 0.12);
      }
    }
    for (const n of dustNodes) {
      g.fillStyle = "rgba(128, 120, 155, 0.28)";
      g.beginPath();
      g.arc(n.x, n.y, n.r, 0, Math.PI * 2);
      g.fill();
    }
  }

  g.globalCompositeOperation = "lighter";

  const activeSet = new Set();
  if (hovered) {
    activeSet.add(hovered.id);
    for (const nb of neighborsOf.get(hovered.id)) activeSet.add(nb);
  }

  for (const e of edges) {
    const a = nodeMap.get(e.source), b = nodeMap.get(e.target);
    if (a.tier === "dust" || b.tier === "dust") continue;
    const isSpineEdge = (a.tier === "spine" && b.tier === "spine");
    if (isSpineEdge) continue;
    const eqMatch = (mode === "all") || (a.in_equal_mass && b.in_equal_mass);
    const dim = (!eqMatch) || (hovered && !(activeSet.has(a.id) && activeSet.has(b.id)));
    const bend = ((a.x + b.y) % 2 === 0 ? 0.14 : -0.14);

    g.lineWidth = dim ? 1.0 : 4.2;
    g.strokeStyle = dim ? "rgba(120, 50, 190, 0.05)" : "rgba(162, 54, 255, 0.16)";
    drawEdgeCurve(g, a, b, bend);

    g.lineWidth = dim ? 0.6 : 1.35;
    g.strokeStyle = dim ? "rgba(155, 75, 220, 0.08)" : "rgba(218, 108, 255, 0.45)";
    drawEdgeCurve(g, a, b, bend);
  }

  for (const e of edges) {
    const a = nodeMap.get(e.source), b = nodeMap.get(e.target);
    if (!(a.tier === "spine" && b.tier === "spine")) continue;
    const eqMatch = (mode === "all") || (a.in_equal_mass && b.in_equal_mass);
    const dim = (!eqMatch) || (hovered && !(activeSet.has(a.id) && activeSet.has(b.id)));
    const bend = 0.08 * (a.x < b.x ? 1 : -1);

    g.lineWidth = dim ? 2.0 : 12.0;
    g.strokeStyle = dim ? "rgba(200, 60, 190, 0.06)" : "rgba(235, 55, 225, 0.14)";
    drawEdgeCurve(g, a, b, bend);

    g.lineWidth = dim ? 1.2 : 5.0;
    g.strokeStyle = dim ? "rgba(240, 110, 220, 0.12)" : "rgba(255, 115, 235, 0.36)";
    drawEdgeCurve(g, a, b, bend);

    g.lineWidth = dim ? 0.7 : 1.8;
    g.strokeStyle = dim ? "rgba(255, 210, 250, 0.18)" : "rgba(255, 244, 255, 0.85)";
    drawEdgeCurve(g, a, b, bend);
  }

  if (spineNodes.length > 1) {
    const activeSpine = mode === "all" ? spineNodes : spineNodes.filter(n => n.in_equal_mass);
    if (activeSpine.length > 1) {
      g.beginPath();
      g.moveTo(activeSpine[0].x, activeSpine[0].y);
      for (let i = 1; i < activeSpine.length; i++) {
        const p0 = activeSpine[i - 1], p1 = activeSpine[i];
        g.quadraticCurveTo(p0.x, (p0.y + p1.y) * 0.5, p1.x, p1.y);
      }
      g.lineWidth = 22;
      g.strokeStyle = "rgba(220, 50, 230, 0.10)";
      g.stroke();
      g.lineWidth = 7;
      g.strokeStyle = "rgba(255, 130, 240, 0.22)";
      g.stroke();
      g.lineWidth = 2;
      g.strokeStyle = "rgba(255, 248, 255, 0.55)";
      g.stroke();
    }
  }

  for (const n of branchNodes) {
    const eqMatch = (mode === "all") || n.in_equal_mass;
    const dim = (!eqMatch) || (hovered && !activeSet.has(n.id));
    const grad = g.createRadialGradient(n.x, n.y, 0.5, n.x, n.y, n.r * 4.2);
    if (n.kind === "python") {
      grad.addColorStop(0, dim ? "rgba(180,140,255,0.22)" : "rgba(235, 210, 255, 0.95)");
      grad.addColorStop(0.4, dim ? "rgba(130,80,220,0.08)" : "rgba(175, 95, 255, 0.45)");
      grad.addColorStop(1, "rgba(120, 40, 220, 0)");
    } else {
      grad.addColorStop(0, dim ? "rgba(190,110,240,0.18)" : "rgba(245, 185, 255, 0.88)");
      grad.addColorStop(0.4, dim ? "rgba(150,55,220,0.07)" : "rgba(190, 65, 255, 0.38)");
      grad.addColorStop(1, "rgba(140, 30, 220, 0)");
    }
    g.fillStyle = grad;
    g.beginPath();
    g.arc(n.x, n.y, n.r * 4.2, 0, Math.PI * 2);
    g.fill();
  }

  for (const n of spineNodes) {
    const eqMatch = (mode === "all") || n.in_equal_mass;
    const dim = (!eqMatch) || (hovered && !activeSet.has(n.id));
    const halo = n.main_depth === 0 ? 52 : n.r * 5.2;
    const grad = g.createRadialGradient(n.x, n.y, 1, n.x, n.y, halo);
    grad.addColorStop(0, dim ? "rgba(255,210,250,0.25)" : "rgba(255, 255, 255, 1.0)");
    grad.addColorStop(0.25, dim ? "rgba(240,95,220,0.12)" : "rgba(255, 120, 238, 0.72)");
    grad.addColorStop(0.6, dim ? "rgba(180,45,220,0.04)" : "rgba(205, 50, 255, 0.20)");
    grad.addColorStop(1, "rgba(160, 20, 255, 0)");
    g.fillStyle = grad;
    g.beginPath();
    g.arc(n.x, n.y, halo, 0, Math.PI * 2);
    g.fill();
  }

  g.globalCompositeOperation = "source-over";
  if (showLabels) {
    g.font = "500 17px ui-monospace, SFMono-Regular, Menlo, monospace";
    const leftItems = [], rightItems = [];
    CALLOUT_IDS.forEach((id, idx) => {
      const n = nodeMap.get(id);
      if (!n) return;
      if (mode === "eq" && !n.in_equal_mass) return;
      if (n.x < 0 || (Math.abs(n.x) < 25 && idx % 2 === 0)) leftItems.push(n);
      else rightItems.push(n);
    });
    const layoutColumn = (items, sideX, align) => {
      items.sort((a, b) => a.y - b.y);
      let lastY = -1080;
      for (const n of items) {
        const ly = Math.max(n.y, lastY + 46);
        lastY = ly;
        const label = n.short_label;
        g.strokeStyle = "rgba(230, 180, 255, 0.28)";
        g.lineWidth = 1.1;
        g.beginPath();
        g.moveTo(n.x, n.y);
        g.lineTo(sideX + (align === "left" ? 12 : -12), ly);
        g.stroke();

        g.fillStyle = n.tier === "spine" ? "rgba(255, 232, 252, 0.92)" : "rgba(210, 185, 245, 0.78)";
        g.textAlign = align;
        g.textBaseline = "middle";
        g.fillText(label, sideX, ly);
      }
    };
    layoutColumn(leftItems, -820, "left");
    layoutColumn(rightItems, 820, "right");
  }

  if (isExport) {
    g.setTransform(1, 0, 0, 1, 0, 0);
    g.fillStyle = "rgba(230, 210, 248, 0.72)";
    g.font = "500 26px ui-monospace, SFMono-Regular, Menlo, monospace";
    g.textAlign = "left";
    g.fillText("SAARI'S CONJECTURE (PLANAR N=4) — PROOF DEPENDENCY GRAPH", 70, H - 145);
    g.fillStyle = "rgba(180, 165, 205, 0.65)";
    g.font = "400 21px ui-monospace, SFMono-Regular, Menlo, monospace";
    g.fillText(
      `trunk = ${stats.tiers.spine.count} core sections (${stats.tiers.spine.tex_lines.toLocaleString()} lines)   ·   ` +
      `branches = ${stats.tiers.branch.count} lemmas & verifiers   ·   ` +
      `dust = ${stats.tiers.dust.count} exploratory derivations`,
      70, H - 102
    );
  }

  g.restore();
}

let dragging = false, dragStart = { x: 0, y: 0 };

function screenToWorld(sx, sy) {
  return { x: (sx - view.x) / view.scale, y: (sy - view.y) / view.scale };
}

canvas.addEventListener("mousedown", e => {
  dragging = true;
  dragStart = { x: e.clientX - view.x, y: e.clientY - view.y };
});
window.addEventListener("mouseup", () => { dragging = false; });

const tooltip = document.getElementById("tooltip");
canvas.addEventListener("mousemove", e => {
  if (dragging) {
    view.x = e.clientX - dragStart.x;
    view.y = e.clientY - dragStart.y;
    draw(ctx, window.innerWidth, window.innerHeight, view);
    return;
  }
  const w = screenToWorld(e.clientX, e.clientY);
  let best = null, bestD = 22 / view.scale;
  for (const n of nodes) {
    if (!showDust && n.tier === "dust") continue;
    const d = Math.hypot(n.x - w.x, n.y - w.y);
    if (d < bestD) { bestD = d; best = n; }
  }
  if (best !== hovered) {
    hovered = best;
    draw(ctx, window.innerWidth, window.innerHeight, view);
  }
  if (hovered) {
    tooltip.style.display = "block";
    tooltip.style.left = Math.min(window.innerWidth - 360, e.clientX + 16) + "px";
    tooltip.style.top = Math.min(window.innerHeight - 130, e.clientY + 14) + "px";
    tooltip.innerHTML =
      `<div class="t-title">${hovered.title}</div>` +
      `<div class="t-meta">tier: ${hovered.tier.toUpperCase()} · type: ${hovered.kind} · ${hovered.line_count} lines</div>` +
      `<div class="t-sub">id: ${hovered.id}<br/>cited by: ${hovered.in_degree} · depends on: ${hovered.out_degree}` +
      (hovered.start_line ? ` · ${hovered.file}:${hovered.start_line}–${hovered.end_line}` : "") +
      `</div>`;
  } else {
    tooltip.style.display = "none";
  }
});

canvas.addEventListener("wheel", e => {
  e.preventDefault();
  const factor = e.deltaY < 0 ? 1.12 : 1 / 1.12;
  const mx = e.clientX, my = e.clientY;
  view.x = mx - (mx - view.x) * factor;
  view.y = my - (my - view.y) * factor;
  view.scale = Math.max(0.15, Math.min(6.0, view.scale * factor));
  draw(ctx, window.innerWidth, window.innerHeight, view);
}, { passive: false });

document.getElementById("btn-all").onclick = (e) => {
  mode = "all";
  e.target.classList.add("active");
  document.getElementById("btn-eq").classList.remove("active");
  draw(ctx, window.innerWidth, window.innerHeight, view);
};
document.getElementById("btn-eq").onclick = (e) => {
  mode = "eq";
  e.target.classList.add("active");
  document.getElementById("btn-all").classList.remove("active");
  draw(ctx, window.innerWidth, window.innerHeight, view);
};
document.getElementById("btn-dust").onclick = (e) => {
  showDust = !showDust;
  e.target.classList.toggle("active", showDust);
  draw(ctx, window.innerWidth, window.innerHeight, view);
};
document.getElementById("btn-labels").onclick = (e) => {
  showLabels = !showLabels;
  e.target.classList.toggle("active", showLabels);
  draw(ctx, window.innerWidth, window.innerHeight, view);
};
document.getElementById("btn-reset").onclick = () => {
  resetView();
  draw(ctx, window.innerWidth, window.innerHeight, view);
};
document.getElementById("btn-export").onclick = () => {
  const EW = 2400, EH = 3600;
  const off = document.createElement("canvas");
  off.width = EW; off.height = EH;
  const og = off.getContext("2d");
  const ev = { x: EW / 2, y: EH * 0.485, scale: 1.38 };
  const prevHover = hovered;
  hovered = null;
  draw(og, EW, EH, ev, true);
  hovered = prevHover;
  const a = document.createElement("a");
  a.download = mode === "eq" ? "saari_equal_mass_dependency_graph_4k.png" : "saari_dependency_graph_4k.png";
  a.href = off.toDataURL("image/png");
  a.click();
};

resize();
</script>
</body>
</html>
"""


def main():
    graph = build_graph()
    OUT_JSON.write_text(json.dumps(graph, indent=2), encoding="utf-8")
    html = HTML_TEMPLATE.replace("__GRAPH_JSON__", json.dumps(graph))
    OUT_HTML.write_text(html, encoding="utf-8")

    st = graph["meta"]["stats"]
    print(f"Wrote {OUT_JSON.name} and {OUT_HTML.name}")
    print(f"Total LaTeX lines: {st['total_tex_lines']:,}")
    print(f"Total Python files: {st['total_py_files']} ({st['total_py_lines']:,} lines)")
    print(f"Nodes: {st['total_nodes']} | Edges: {st['total_edges']}")
    for tier in ("spine", "branch", "dust"):
        t = st["tiers"][tier]
        print(
            f"  {tier:6s}: {t['count']:3d} nodes "
            f"({t['tex_nodes']} LaTeX [{t['tex_lines']:,} lines], "
            f"{t['code_nodes']} code [{t['code_lines']:,} lines])"
        )


if __name__ == "__main__":
    main()
