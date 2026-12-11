#!/usr/bin/env python3
"""Render a single static publication figure ('Alluvial Stratigraphy & Genome Plate')
showing both the 4-stratum deductive spine and the full 736-node / 31,464-line
complexity of the planar four-body Saari proof.

Design constraints:
- Strictly rectilinear / alluvial / stratigraphic geometry (ZERO circles, dots,
  radial halos, or dark space backgrounds — cannot be mistaken for stars/planets).
- Reads real node/edge/line-count data directly from animations/proof_graph.json
  and verification/*.py.
- Writes SVG + vector PDF + high-res PNG via rsvg-convert when run; these outputs are
  not committed to the repository. The maintained sieve figure is the interactive page
  animations/saari_proof_sieve.html.
- The Lean bars model only the supporting modules of lean/Saari (all-masses material);
  the equal-mass modules of the 157,627-line suite are not drawn.
"""

from __future__ import annotations

import html
import json
import math
import pathlib
import subprocess
from collections import defaultdict

ROOT = pathlib.Path(__file__).resolve().parent.parent
GRAPH_JSON = ROOT / "animations" / "proof_graph.json"
OUT_SVG = ROOT / "animations" / "proof_spine_sieve.svg"
OUT_PDF = ROOT / "animations" / "proof_spine_sieve.pdf"
OUT_PNG = ROOT / "animations" / "proof_spine_sieve.png"


def esc(text: str) -> str:
    return html.escape(str(text), quote=True)


def wrap_words(text: str, max_chars: int) -> list[str]:
    words = text.split()
    lines: list[str] = []
    cur = ""
    for w in words:
        if not cur:
            cur = w
        elif len(cur) + 1 + len(w) <= max_chars:
            cur += " " + w
        else:
            lines.append(cur)
            cur = w
    if cur:
        lines.append(cur)
    return lines


def detect_arb_scripts() -> set[str]:
    arb = set()
    vdir = ROOT / "verification"
    for p in vdir.glob("*.py"):
        txt = p.read_text(encoding="utf-8", errors="ignore")
        if "flint" in txt or "arb" in txt or "acb" in txt:
            arb.add(p.name)
    return arb


def classify_tex_node(n: dict) -> str:
    s = n.get("start_line", 0)
    nid = n.get("id", "")
    if s < 390 or (1633 <= s <= 2669):
        return "intake"
    if 390 <= s < 1633:
        return "c1b"
    if 2670 <= s <= 4880:
        if any(k in nid for k in ("surface", "circular", "equal-mass-orbit-surface")):
            if "no-equal-mass" in nid:
                return "d2b"
            return "d2a"
        if 4070 <= s <= 4163 or 4820 <= s <= 4875 or (2670 <= s <= 2850):
            return "d2a"
        if 4164 <= s <= 4365 or 3303 <= s <= 3900:
            return "d2b"
        return "d3"
    if 4881 <= s < 9911:
        return "c1c"
    if 9911 <= s < 12540:
        return "c1a"
    if 12540 <= s < 13383:
        return "c1d"
    if 13383 <= s < 14385:
        return "c1e"
    if 14385 <= s < 15001:
        return "c1f"
    if 15001 <= s < 16028:
        return "c1g"
    if 16028 <= s < 20241:
        return "c1h"
    if 20241 <= s < 27480:
        return "c1c"
    if 27480 <= s < 28465:
        return "c1b"
    if 28465 <= s < 29660:
        return "c1h"
    if 29660 <= s <= 31464:
        return "jet"
    return "c1c"


def classify_code_node(n: dict, neighbors: dict[str, list[str]], tex_track: dict[str, str]) -> str:
    nid = n["id"]
    name = nid.split(":", 1)[-1].lower()
    if "doubled_mass" in name or "matched_binary" in name:
        return "c1d"
    if "triple_mass" in name or "triple_equal" in name:
        return "c1f"
    if "equal_index" in name:
        return "c1e"
    if "balanced_tie" in name or "balanced_unequal" in name or "tied_partition" in name or "slice" in name:
        return "c1g"
    if "single_repeated" in name or "near_equal" in name:
        return "c1h"
    if "rectangle" in name or "rhombus" in name or "parallelogram" in name:
        return "c1b"
    if "finite_triangle" in name or "degree_" in name or "equal_mass" in name:
        return "c1c"
    if "inertia_jet" in name or "normalized_flow" in name or "gram_flow" in name:
        return "jet"
    if "square" in name:
        return "d0"
    if "central_triangle" in name or "central_" in name:
        return "intake"
    for nb in neighbors.get(nid, []):
        if nb in tex_track:
            return tex_track[nb]
    return "c1c"


def engine_of_node(n: dict, arb_files: set[str]) -> str:
    kind = n["kind"]
    nid = n["id"]
    if kind == "singular":
        return "cas"
    if kind == "python":
        fname = nid.split(":", 1)[-1]
        if fname in arb_files:
            return "arb"
        return "cas"
    s = n.get("start_line", 0)
    lean_covered = (
        (245 <= s <= 280)
        or (2330 <= s <= 2420)
        or (2675 <= s <= 2700)
        or (4075 <= s <= 4163)
        or (27365 <= s <= 27479)
        or (65 <= s <= 108)
    )
    if lean_covered:
        return "lean"
    if n.get("tier") == "spine":
        return "spine"
    return "prose"


def sankey_ribbon(x0: float, y0_top: float, y0_bot: float,
                  x1: float, y1_top: float, y1_bot: float) -> str:
    xm = 0.5 * (x0 + x1)
    return (
        f"M {x0:.1f},{y0_top:.1f} "
        f"C {xm:.1f},{y0_top:.1f} {xm:.1f},{y1_top:.1f} {x1:.1f},{y1_top:.1f} "
        f"L {x1:.1f},{y1_bot:.1f} "
        f"C {xm:.1f},{y1_bot:.1f} {xm:.1f},{y0_bot:.1f} {x0:.1f},{y0_bot:.1f} Z"
    )


def build_svg() -> str:
    data = json.load(open(GRAPH_JSON, encoding="utf-8"))
    nodes = data["nodes"]
    edges = data["edges"]
    arb_files = detect_arb_scripts()

    neighbors: dict[str, list[str]] = defaultdict(list)
    for e in edges:
        neighbors[e["source"]].append(e["target"])
        neighbors[e["target"]].append(e["source"])

    tex_track: dict[str, str] = {}
    for n in nodes:
        if n["kind"].startswith("tex_"):
            tex_track[n["id"]] = classify_tex_node(n)

    track_nodes: dict[str, list[dict]] = defaultdict(list)
    for n in nodes:
        if n["kind"].startswith("tex_"):
            tr = tex_track[n["id"]]
        else:
            tr = classify_code_node(n, neighbors, tex_track)
        item = dict(n)
        item["engine"] = engine_of_node(n, arb_files)
        track_nodes[tr].append(item)

    lean_modules = [
        {"id": "lean:Definitions.lean", "line_count": 354, "start_line": 1, "engine": "lean"},
        {"id": "lean:Conservation.lean", "line_count": 1692, "start_line": 2, "engine": "lean"},
        {"id": "lean:DimensionZero.lean", "line_count": 417, "start_line": 3, "engine": "lean"},
        {"id": "lean:AlgebraicPillars_d3", "line_count": 155, "start_line": 4, "engine": "lean"},
        {"id": "lean:AlgebraicPillars_d2", "line_count": 450, "start_line": 5, "engine": "lean"},
        {"id": "lean:AlgebraicPillars_d1", "line_count": 570, "start_line": 6, "engine": "lean"},
        {"id": "lean:AlgebraicPillars_sq", "line_count": 403, "start_line": 7, "engine": "lean"},
        {"id": "lean:Spine.lean", "line_count": 1269, "start_line": 8, "engine": "lean"},
    ]
    track_nodes["intake"].extend(lean_modules[:2])
    track_nodes["d3"].append(lean_modules[3])
    track_nodes["d2a"].append(lean_modules[4])
    track_nodes["c1c"].append(lean_modules[5])
    track_nodes["d0"].extend([lean_modules[2], lean_modules[6], lean_modules[7]])

    for tr in track_nodes:
        track_nodes[tr].sort(key=lambda x: (x.get("start_line", 99999), x["id"]))

    W, H = 2360, 1420

    BG = "#FAF8F3"
    PANEL = "#FFFFFF"
    PANEL_ALT = "#F2EFE7"
    INK = "#13294B"
    INK_MUTED = "#52627A"
    BORDER = "#C8C1B2"
    NAVY_SPINE = "#1E3A6D"
    SLATE_LEMMA = "#6C86AB"
    TEAL_LEAN = "#0F766E"
    TEAL_BG = "#E2F3F0"
    AMBER_CAS = "#C26A08"
    AMBER_BG = "#FDF0DC"
    CRIMSON_ARB = "#B4163E"
    RED_WALL = "#B91C1C"
    ORANGE_ACCENT = "#E84A27"
    GREEN_PASS = "#047857"

    ENGINE_COLOR = {
        "lean": TEAL_LEAN,
        "spine": NAVY_SPINE,
        "prose": SLATE_LEMMA,
        "cas": AMBER_CAS,
        "arb": CRIMSON_ARB,
    }

    svg: list[str] = []
    svg.append(
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
        f'font-family="-apple-system, BlinkMacSystemFont, \'Segoe UI\', Helvetica, Arial, sans-serif">'
    )

    svg.append("""
  <defs>
    <pattern id="hatch-red" width="10" height="10" patternTransform="rotate(45 0 0)" patternUnits="userSpaceOnUse">
      <rect width="10" height="10" fill="#FEE2E2"/>
      <line x1="0" y1="0" x2="0" y2="10" stroke="#B91C1C" stroke-width="3.2"/>
    </pattern>
    <pattern id="draft-grid" width="40" height="40" patternUnits="userSpaceOnUse">
      <path d="M 40 0 L 0 0 0 40" fill="none" stroke="#13294B" stroke-opacity="0.04" stroke-width="1"/>
    </pattern>
    <pattern id="emerald-stripe" width="12" height="12" patternTransform="rotate(45 0 0)" patternUnits="userSpaceOnUse">
      <rect width="12" height="12" fill="#D1FAE5"/>
      <line x1="0" y1="0" x2="0" y2="12" stroke="#059669" stroke-opacity="0.18" stroke-width="3"/>
    </pattern>
  </defs>
""")

    svg.append(f'  <rect x="0" y="0" width="{W}" height="{H}" fill="{BG}"/>')
    svg.append(f'  <rect x="20" y="20" width="{W-40}" height="{H-40}" fill="url(#draft-grid)" stroke="{INK}" stroke-width="2"/>')

    # =========================================================================
    # 1. TOP ARCHITECTURAL HEADER & RECTANGULAR LEGEND BAR (y = 20..114)
    # =========================================================================
    svg.append(f'  <rect x="20" y="20" width="{W-40}" height="94" fill="{PANEL}" stroke="{INK}" stroke-width="2"/>')
    svg.append(f'  <rect x="20" y="20" width="12" height="94" fill="{ORANGE_ACCENT}"/>')

    svg.append(
        f'  <text x="48" y="56" font-family="Georgia, \'Times New Roman\', serif" font-size="25" '
        f'font-weight="bold" fill="{INK}">Deductive Spine &amp; Stratigraphic Complexity of the Planar Four-Body Saari Proof</text>'
    )
    svg.append(
        f'  <text x="48" y="81" font-size="12.2" fill="{INK_MUTED}" font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'MACRO FLOW: Zariski dimension trap d ∈ {{3, 2, 1, 0}} &amp; mass-stratum elimination  │  '
        f'MICRO BARCODE: 736 nodes · 31,464 TeX lines · 112 Py/Arb · 32 Singular · 157,627 Lean 4 lines'
        f'</text>'
    )
    svg.append(
        f'  <text x="48" y="101" font-size="11.5" fill="{INK_MUTED}" font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'Every vertical bar inside a channel is one real manuscript theorem/lemma block or verifier script, scaled by line count and colored by engine.'
        f'</text>'
    )

    # Divider before legend
    svg.append(f'  <line x1="1624" y1="30" x2="1624" y2="104" stroke="{BORDER}" stroke-width="1.2"/>')

    legend_items = [
        (TEAL_LEAN, "Lean 4 Kernel (157,627L · 0 sorry)", False),
        (NAVY_SPINE, "Core Spine Section (56)", False),
        (SLATE_LEMMA, "Supporting TeX Block (536)", False),
        (AMBER_CAS, "Singular / Resultant CAS (106)", False),
        (CRIMSON_ARB, "160-bit FLINT Arb Ball (38)", False),
        ("url(#hatch-red)", "Contradiction Bulkhead (✗)", True),
    ]
    lx = 1642
    ly = 34
    for idx, (col, label, bordered) in enumerate(legend_items):
        row = idx // 2
        col_i = idx % 2
        bx = lx + col_i * 345
        by = ly + row * 24
        stroke_attr = f'stroke="{RED_WALL}" stroke-width="1.2"' if bordered else f'stroke="{INK}" stroke-width="0.6"'
        svg.append(f'  <rect x="{bx}" y="{by}" width="16" height="13" fill="{col}" {stroke_attr}/>')
        svg.append(
            f'  <text x="{bx+23}" y="{by+10.5}" font-size="11.2" fill="{INK}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(label)}</text>'
        )

    # =========================================================================
    # 2. STAGE HEADERS (y = 126..150)
    # =========================================================================
    stage_cols = [
        (42, 290, "STAGE I · INTAKE & ZARISKI TRAP (ℂ⁶)"),
        (338, 178, "STAGE II · d-SPLIT"),
        (522, 1304, "STAGE III · STRATIGRAPHIC PROOF CHANNELS & GENOMIC MICRO-BARCODE (ALL 736 NODES)"),
        (1836, 482, "STAGE IV · SURVIVING BEDROCK & SCORECARD"),
    ]
    for sx, sw, stitle in stage_cols:
        svg.append(f'  <rect x="{sx}" y="126" width="{sw}" height="24" fill="{PANEL_ALT}" stroke="{BORDER}" stroke-width="1"/>')
        svg.append(
            f'  <text x="{sx+10}" y="142" font-size="11" font-weight="bold" letter-spacing="0.6" fill="{INK}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(stitle)}</text>'
        )

    # =========================================================================
    # 3. DEFINE THE 12 HORIZONTAL STRATA TRACKS (y = 162..1160)
    # =========================================================================
    # Note: x_end kept <= 1545 so every red wall label fits cleanly before Stage IV (x = 1836)!
    tracks = [
        ("d3",  "d = 3", "Threefold Closure: Signed-Potential Conic Collar",
         "L2855–4539 (~1,685L · 5.4%)", 164, 58, 1180,
         "✗ Conic collar hits collision wall ∀ mᵢ > 0", "#CBD5E1"),

        ("d2a", "d = 2A", "Unequal-Mass Surface: Symplectic & 14-Vertex Cover",
         "L2670–4163 (~1,150L · Lean 4)", 234, 56, 1140,
         "", "#FDE68A"),

        ("d2b", "d = 2B", "Equal-Mass Surface: Fixed Double-Pair Boundary",
         "L4164–4872 (~1,150L · 3.7%)", 306, 56, 1365,
         "✗ Equal-mass binary expansion fails", "#FCD34D"),

        # d = 1 Deep Trench (8 parallel chambers)
        ("c1a", "1A", "Pole Graphs & Mixed Infinity Zeros/Poles",
         "L9911–11710 (~1,800L)", 384, 58, 1465,
         "✗ 4th-edge violates real U > 0", "#FED7AA"),

        ("c1b", "1B", "Fixed-Pair Curves, Rectangles & Rhombi",
         "L394–1632, L27480–28464 (~2,220L)", 452, 58, 1485,
         "✗ Angle-curve genus & resultant", "#FED7AA"),

        ("c1c", "1C", "Equal Masses (1:1:1:1): Degrees 8–68+ & Finite Triangle",
         "L5474–9910, L20241–27479 (~11,670L · 37.1%!)", 520, 162, 1545,
         "✗ K≥54 CRT + Lean 4 r₄ sign flip", "#FDBA74"),

        ("c1d", "1D", "Doubled Masses (2 + 2): 5th-Order Matched Series",
         "L12540–13382 (~843L + 4 .sing)", 692, 58, 1475,
         "✗ Singular Q(i,4¹ᐟ³) elimination", "#FED7AA"),

        ("c1e", "1E", "Equal-Index Binary Cycles: 2nd & 5th Order",
         "L13383–14384 (~1,002L + Arb)", 760, 58, 1495,
         "✗ Critical Gröbner + 160-bit Arb", "#FECDD3"),

        ("c1f", "1F", "Triply Repeated Masses (3 + 1 Ratio Family)",
         "L14385–15000 (~616L + 8 .sing)", 828, 58, 1475,
         "✗ 8-pattern Singular elimination", "#FED7AA"),

        ("c1g", "1G", "Distinct Masses (1:1:1:1 Broken): 3-Partition J-Ties",
         "L15001–16027 (~1,027L + ArbJet1)", 896, 58, 1510,
         "✗ 3-tie lock + d(tie)/dx > 0", "#FECDD3"),

        ("c1h", "1H", "Single-Repeated (2+1+1) & 256-Box Near-Equal Grid",
         "L16028–20240, L28465–29659 (~5,390L)", 964, 84, 1535,
         "✗ Monotone → 256 Arb boxes", "#FDA4AF"),

        # d = 0 Unbroken Bedrock Highway
        ("d0",  "d = 0", "Zero-Dimensional Closure: Constant Distances → J = K",
         "100% Lean 4 Kernel-Verified (0 sorry)",
         1070, 86, 1816,
         "", "#A7F3D0"),
    ]

    # =========================================================================
    # 4. STAGE I: LEFT INTAKE TOWER (x = 42..332, y = 164..1156)
    # =========================================================================
    ix, iy, iw, ih = 42, 164, 290, 992
    svg.append(f'  <rect x="{ix}" y="{iy}" width="{iw}" height="{ih}" fill="{PANEL}" stroke="{INK}" stroke-width="2"/>')
    svg.append(f'  <rect x="{ix}" y="{iy}" width="{iw}" height="46" fill="{INK}"/>')
    svg.append(
        f'  <text x="{ix+14}" y="{iy+21}" font-size="12.5" font-weight="bold" fill="#FFFFFF" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">ALL CONSTANT-I TRAJECTORIES</text>'
    )
    svg.append(
        f'  <text x="{ix+14}" y="{iy+38}" font-size="11" fill="#CBD5E1" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">∀ m₁, m₂, m₃, m₄ &gt; 0 · I(t) = I₀</text>'
    )

    intake_gates = [
        ("GATE 0.1 · CONSERVATION", "Lean 4", TEAL_LEAN, TEAL_BG,
         "Center-of-Mass & Virial Lock",
         "I'' = 4T − 2U = 0 ⇒ 2T = U₀ > 0",
         "Sundman: J = UL² ≤ IU² = K",
         "Saari/Conservation.lean (1,692L)"),
        ("GATE 0.2 · ALGEBRAIC IDEAL", "Lean 4", TEAL_LEAN, TEAL_BG,
         "Squared-Distance Map to ℂ⁶",
         "sᵢⱼ = ‖zⱼ − zᵢ‖² ∈ ℂ⁶ (6 edges)",
         "Lagrange + 3×3 Gram cubic ∈ I(Z)",
         "Saari/Spine.lean (1,269L)"),
        ("GATE 0.3 · DIMENSION BOUND", "Py + Prose", NAVY_SPINE, "#E8EEF7",
         "Order-59 Velocity-Fiber Rank",
         "Jet derivatives bound dim_ℂ Z",
         "0 ≤ sqDistZariskiDim ≤ 3",
         "normalized_flow.py · gram_flow.py"),
        ("PILOT · CENTRAL CONFIGS", "Lean + CAS", AMBER_CAS, AMBER_BG,
         "Square & Central Triangle Pilots",
         "Square 4th-jet SOS in Lean 4",
         "31.5 MB μ=1 Nullstellensatz JSON",
         "AlgebraicPillars · audit/*.sing"),
    ]

    gy = iy + 62
    for gcode, gbadge, gcol, gbg, gtitle, gf1, gf2, gfile in intake_gates:
        gh = 158
        svg.append(f'  <rect x="{ix+14}" y="{gy}" width="{iw-28}" height="{gh}" fill="{PANEL_ALT}" stroke="{BORDER}" stroke-width="1.2"/>')
        svg.append(f'  <rect x="{ix+14}" y="{gy}" width="{iw-28}" height="4" fill="{gcol}"/>')
        svg.append(
            f'  <text x="{ix+24}" y="{gy+22}" font-size="10" font-weight="bold" fill="{INK_MUTED}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(gcode)}</text>'
        )
        svg.append(f'  <rect x="{ix+iw-98}" y="{gy+10}" width="74" height="16" fill="{gbg}" stroke="{gcol}" stroke-width="0.9"/>')
        svg.append(
            f'  <text x="{ix+iw-61}" y="{gy+21.5}" text-anchor="middle" font-size="9.5" font-weight="bold" fill="{gcol}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(gbadge)}</text>'
        )
        svg.append(f'  <text x="{ix+24}" y="{gy+45}" font-size="13.5" font-weight="bold" fill="{INK}">{esc(gtitle)}</text>')
        svg.append(f'  <rect x="{ix+24}" y="{gy+56}" width="{iw-48}" height="46" fill="{PANEL}" stroke="{BORDER}" stroke-width="0.8"/>')
        svg.append(
            f'  <text x="{ix+31}" y="{gy+74}" font-size="10.8" fill="{INK}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(gf1)}</text>'
        )
        svg.append(
            f'  <text x="{ix+31}" y="{gy+93}" font-size="10.8" fill="{INK}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(gf2)}</text>'
        )
        svg.append(
            f'  <text x="{ix+24}" y="{gy+122}" font-size="10" fill="{INK_MUTED}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(gfile)}</text>'
        )
        gy += gh + 16

    ib_y = gy + 4
    ib_h = (iy + ih) - ib_y - 14
    svg.append(f'  <rect x="{ix+14}" y="{ib_y}" width="{iw-28}" height="{ib_h}" fill="{PANEL}" stroke="{BORDER}" stroke-width="1"/>')
    svg.append(
        f'  <text x="{ix+24}" y="{ib_y+18}" font-size="10" font-weight="bold" fill="{INK_MUTED}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'FOUNDATIONS &amp; PILOT BARCODE ({len(track_nodes["intake"])} BLOCKS)</text>'
    )
    in_nodes = track_nodes["intake"]
    if in_nodes:
        bx0 = ix + 24
        bw_avail = iw - 48
        total_w = sum(max(1.5, math.sqrt(max(5, n.get("line_count", 20)))) for n in in_nodes)
        cur = bx0
        for n in in_nodes:
            w_raw = max(1.5, math.sqrt(max(5, n.get("line_count", 20))))
            sw_bar = max(1.2, (w_raw / total_w) * bw_avail - 0.8)
            col = ENGINE_COLOR[n["engine"]]
            bh = min(ib_h - 32, max(12, int(6 + 2.2 * math.log2(1 + n.get("line_count", 10)))))
            by_bar = ib_y + ib_h - 8 - bh
            svg.append(f'  <rect x="{cur:.2f}" y="{by_bar:.1f}" width="{sw_bar:.2f}" height="{bh}" fill="{col}"/>')
            cur += (w_raw / total_w) * bw_avail

    # =========================================================================
    # 5. STAGE II: ALLUVIAL SANKEY SPLIT RIBBONS (x = 332..522)
    # =========================================================================
    total_th = sum(t[5] for t in tracks)
    src_top = 220.0
    src_span = 905.0
    cur_src = src_top
    x_s0, x_s1 = 332.0, 522.0

    for key, badge, title, sub, yt, th, x_end, wall, rcol in tracks:
        sh = (th / total_th) * src_span
        path_d = sankey_ribbon(x_s0, cur_src, cur_src + sh, x_s1, float(yt), float(yt + th))
        op = "0.62" if key == "d0" else "0.42"
        stroke_c = TEAL_LEAN if key == "d0" else BORDER
        svg.append(f'  <path d="{path_d}" fill="{rcol}" fill-opacity="{op}" stroke="{stroke_c}" stroke-width="0.9"/>')
        cur_src += sh

    # Orange vertical architectural bracket highlighting the 8 channels of d = 1
    svg.append(f'  <rect x="498" y="384" width="16" height="664" fill="{ORANGE_ACCENT}"/>')
    svg.append(
        f'  <text x="509" y="716" text-anchor="middle" transform="rotate(-90 509 716)" '
        f'font-size="11" font-weight="bold" letter-spacing="1.2" fill="#FFFFFF" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'STRATUM d = 1 · ORBIT CURVE TRENCH · 74.7% OF MANUSCRIPT (8 PARALLEL LOCK CHAMBERS)</text>'
    )

    # =========================================================================
    # 6. STAGE III: STRATIGRAPHIC BARCODE CHANNELS + BULKHEADS
    # =========================================================================
    x_ch0 = 522.0

    for key, badge, title, sub, yt, th, x_end, wall, rcol in tracks:
        ch_w = x_end - x_ch0
        is_d0 = (key == "d0")
        border_col = TEAL_LEAN if is_d0 else INK
        border_w = "2.4" if is_d0 else "1.4"
        fill_bg = "url(#emerald-stripe)" if is_d0 else PANEL

        svg.append(
            f'  <rect x="{x_ch0}" y="{yt}" width="{ch_w}" height="{th}" '
            f'fill="{fill_bg}" stroke="{border_col}" stroke-width="{border_w}"/>'
        )

        # Left label plaque inside channel (wider 356px so wrapped words fit cleanly!)
        plaque_w = 356
        svg.append(
            f'  <rect x="{x_ch0}" y="{yt}" width="{plaque_w}" height="{th}" '
            f'fill="{PANEL_ALT if not is_d0 else TEAL_BG}" stroke="{BORDER}" stroke-width="1"/>'
        )

        badge_bg = (
            TEAL_LEAN if is_d0
            else (INK if key == "d3" else (AMBER_CAS if key.startswith("d2") else ORANGE_ACCENT))
        )
        svg.append(f'  <rect x="{x_ch0+8}" y="{yt+8}" width="54" height="19" fill="{badge_bg}"/>')
        svg.append(
            f'  <text x="{x_ch0+35}" y="{yt+21.5}" text-anchor="middle" font-size="11" font-weight="bold" fill="#FFFFFF" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(badge)}</text>'
        )

        wrapped_title = wrap_words(title, 38)
        for li, wline in enumerate(wrapped_title[:2]):
            svg.append(
                f'  <text x="{x_ch0+70}" y="{yt+20 + li*14}" font-size="11.8" font-weight="bold" fill="{INK}">{esc(wline)}</text>'
            )

        sub_y = yt + (50 if len(wrapped_title) > 1 else 41)
        if is_d0:
            sub_y = yt + 62
        svg.append(
            f'  <text x="{x_ch0+10}" y="{min(yt + th - 6, sub_y)}" font-size="10" fill="{INK_MUTED}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(sub)}</text>'
        )

        if key == "c1c":
            milestones = [
                "• K = IU² ≥ 54 & q=0 root exclusion (Lean 4)",
                "• Golden Q(φ) & indep. Q[A]/(P) CRT resultants",
                "• Degrees 8, 12, 16..44, 48..68+ genus/cycle sieve",
                "• All-degree 4th-order r₄ sign contradiction (Lean 4)",
            ]
            for mi, mtxt in enumerate(milestones):
                svg.append(
                    f'  <text x="{x_ch0+12}" y="{yt+70 + mi*21}" font-size="10.1" fill="{INK}" '
                    f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(mtxt)}</text>'
                )

        t_items = list(track_nodes.get(key, []))
        bx_start = x_ch0 + plaque_w + 8
        # For d2b, reserve x = 1140..1210 on the left/middle? Better: barcode from bx_start..1132,
        # funnel lands cleanly into a merge chamber at 1140..1205, then remaining bars 1212..x_end-8!
        bx_end = x_end - 8
        bx_span = max(40.0, bx_end - bx_start)

        if is_d0:
            d0_steps = [
                ("STEP 0.A · Spine.lean",
                 "Nullstellensatz dim_ℂ Z ≤ 0",
                 "⇒ ZeroLocus finite ⇒ rᵢⱼ(t) ≡ rᵢⱼ"),
                ("STEP 0.B · DimensionZero.lean",
                 "Weighted Lagrange identities",
                 "⇒ ⟨zᵢ, zⱼ⟩ const ⇒ wᵢ = iω(t)zᵢ"),
                ("STEP 0.C · Conservation.lean",
                 "Sundman J = K saturation",
                 "⇒ ω(t) ≡ ω ≠ 0 & global t ∈ ℝ"),
            ]
            step_w = (bx_span - 28) / 3.0
            for si, (st_code, st_l1, st_l2) in enumerate(d0_steps):
                sx_step = bx_start + si * (step_w + 14)
                svg.append(
                    f'  <rect x="{sx_step:.1f}" y="{yt+9}" width="{step_w:.1f}" height="{th-18}" '
                    f'fill="{PANEL}" stroke="{TEAL_LEAN}" stroke-width="1.6"/>'
                )
                svg.append(f'  <rect x="{sx_step:.1f}" y="{yt+9}" width="5" height="{th-18}" fill="{TEAL_LEAN}"/>')
                svg.append(
                    f'  <text x="{sx_step+13:.1f}" y="{yt+27}" font-size="10.5" font-weight="bold" fill="{TEAL_LEAN}" '
                    f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(st_code)}</text>'
                )
                svg.append(
                    f'  <text x="{sx_step+13:.1f}" y="{yt+46}" font-size="10.5" fill="{INK}" '
                    f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(st_l1)}</text>'
                )
                svg.append(
                    f'  <text x="{sx_step+13:.1f}" y="{yt+64}" font-size="10.5" fill="{INK}" '
                    f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(st_l2)}</text>'
                )
                if si < 2:
                    ax1 = sx_step + step_w + 2
                    ym = yt + th / 2
                    svg.append(
                        f'  <line x1="{ax1:.1f}" y1="{ym:.1f}" x2="{ax1+10:.1f}" y2="{ym:.1f}" '
                        f'stroke="{TEAL_LEAN}" stroke-width="2.8"/>'
                    )
        elif key == "d2b" and t_items:
            # Place d2b bars BEFORE x=1132 and AFTER x=1205 so the vertical funnel lands in an open merge bay!
            bay_l, bay_r = 1136.0, 1196.0
            svg.append(
                f'  <rect x="{bay_l}" y="{yt+4}" width="{bay_r-bay_l}" height="{th-8}" '
                f'fill="{AMBER_BG}" stroke="{AMBER_CAS}" stroke-dasharray="3,2" stroke-width="1"/>'
            )
            svg.append(
                f'  <text x="{0.5*(bay_l+bay_r):.1f}" y="{yt+45}" text-anchor="middle" font-size="9" font-weight="bold" fill="{AMBER_CAS}" '
                f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">MERGE</text>'
            )
            half = max(1, len(t_items) // 2)
            segs = [(t_items[:half], bx_start, bay_l - 8), (t_items[half:], bay_r + 8, bx_end)]
            for seg_items, s0, s1 in segs:
                if not seg_items:
                    continue
                span = max(20.0, s1 - s0)
                weights = [max(1.2, math.sqrt(max(4, it.get("line_count", 18)))) for it in seg_items]
                w_sum = sum(weights)
                cx = s0
                for it, wt in zip(seg_items, weights):
                    bw = max(2.0, (wt / w_sum) * (span - 2.0 * len(seg_items)))
                    bh = (th - 16) * min(1.0, 0.45 + 0.1 * math.log2(1 + it.get("line_count", 18)))
                    svg.append(
                        f'  <rect x="{cx:.2f}" y="{yt + th - 6 - bh:.1f}" width="{bw:.2f}" height="{bh:.1f}" '
                        f'fill="{ENGINE_COLOR[it["engine"]]}"/>'
                    )
                    cx += bw + 2.0
            cnt_txt = f"{len(t_items)} blocks"
            svg.append(
                f'  <rect x="{x_end-72}" y="{yt+4}" width="66" height="15" fill="{PANEL}" fill-opacity="0.92" stroke="{BORDER}" stroke-width="0.7"/>'
            )
            svg.append(
                f'  <text x="{x_end-39}" y="{yt+14.5}" text-anchor="middle" font-size="9.5" font-weight="bold" fill="{INK}" '
                f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{cnt_txt}</text>'
            )
        elif t_items:
            rows = 2 if key == "c1c" else 1
            per_row = math.ceil(len(t_items) / rows)
            row_h = (th - 12) / rows

            for r_idx in range(rows):
                chunk = t_items[r_idx * per_row : (r_idx + 1) * per_row]
                if not chunk:
                    continue
                ry_top = yt + 6 + r_idx * row_h
                ry_bot = ry_top + row_h - 3
                max_bar_h = row_h - 6

                weights = [max(1.2, math.sqrt(max(4, it.get("line_count", 18)))) for it in chunk]
                w_sum = sum(weights)
                gap = 1.0 if len(chunk) < 80 else 0.55
                usable_w = max(20.0, bx_span - gap * len(chunk))

                cx = bx_start
                bar_centers: dict[str, float] = {}
                for it, wt in zip(chunk, weights):
                    bw = max(1.0, (wt / w_sum) * usable_w)
                    lc = max(4, it.get("line_count", 18))
                    frac = min(1.0, 0.34 + 0.11 * math.log2(1 + lc))
                    bh = max(8.0, max_bar_h * frac)
                    by = ry_bot - bh
                    col = ENGINE_COLOR[it["engine"]]
                    svg.append(
                        f'  <rect x="{cx:.2f}" y="{by:.1f}" width="{bw:.2f}" height="{bh:.1f}" fill="{col}"/>'
                    )
                    bar_centers[it["id"]] = cx + 0.5 * bw
                    cx += bw + gap

                bus_count = 0
                for e in edges:
                    u, v = e["source"], e["target"]
                    if u in bar_centers and v in bar_centers and u != v:
                        x1, x2 = bar_centers[u], bar_centers[v]
                        if abs(x2 - x1) > 8:
                            staple_y = ry_top + 2 + (bus_count % 3) * 2.2
                            svg.append(
                                f'  <path d="M {x1:.1f},{ry_top+7:.1f} L {x1:.1f},{staple_y:.1f} '
                                f'L {x2:.1f},{staple_y:.1f} L {x2:.1f},{ry_top+7:.1f}" '
                                f'fill="none" stroke="{INK}" stroke-opacity="0.18" stroke-width="0.75"/>'
                            )
                            bus_count += 1
                            if bus_count >= 42:
                                break

            cnt_txt = f"{len(t_items)} blocks"
            svg.append(
                f'  <rect x="{x_end-72}" y="{yt+4}" width="66" height="15" fill="{PANEL}" fill-opacity="0.92" stroke="{BORDER}" stroke-width="0.7"/>'
            )
            svg.append(
                f'  <text x="{x_end-39}" y="{yt+14.5}" text-anchor="middle" font-size="9.5" font-weight="bold" fill="{INK}" '
                f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{cnt_txt}</text>'
            )

        if wall:
            svg.append(
                f'  <rect x="{x_end}" y="{yt-1}" width="18" height="{th+2}" '
                f'fill="url(#hatch-red)" stroke="{RED_WALL}" stroke-width="1.6"/>'
            )
            svg.append(
                f'  <text x="{x_end+25}" y="{yt + th/2 + 4:.1f}" font-size="11" font-weight="bold" fill="{RED_WALL}" '
                f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(wall)}</text>'
            )

    # Clean orthogonal downward chute from end of d2a (x=1140) straight down into d2b's MERGE bay (x=1136..1196)!
    svg.append(
        f'  <path d="M 1140,248 L 1178,248 L 1178,314 L 1154,314 L 1154,274 L 1140,274 Z" '
        f'fill="{AMBER_BG}" stroke="{AMBER_CAS}" stroke-width="1.8"/>'
    )
    svg.append(
        f'  <polygon points="1150,312 1166,328 1182,312" fill="{AMBER_CAS}"/>'
    )
    svg.append(
        f'  <rect x="1190" y="241" width="298" height="42" fill="{AMBER_BG}" stroke="{AMBER_CAS}" stroke-width="1.2"/>'
    )
    svg.append(
        f'  <text x="1200" y="258" font-size="10.8" font-weight="bold" fill="{AMBER_CAS}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">▼ 14-VERTEX SYMPLECTIC FUNNEL (Lean 4)</text>'
    )
    svg.append(
        f'  <text x="1200" y="275" font-size="10.4" fill="{INK}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">Forces m₁ = m₂ = m₃ = m₄ into Track 2B</text>'
    )

    # =========================================================================
    # 7. STAGE IV (UPPER RIGHT): QUANTITATIVE PROOF-MASS SCORECARD (x=1836..2318)
    # =========================================================================
    sc_x, sc_y, sc_w, sc_h = 1836, 164, 482, 292
    svg.append(f'  <rect x="{sc_x}" y="{sc_y}" width="{sc_w}" height="{sc_h}" fill="{PANEL}" stroke="{INK}" stroke-width="1.8"/>')
    svg.append(f'  <rect x="{sc_x}" y="{sc_y}" width="{sc_w}" height="32" fill="{INK}"/>')
    svg.append(
        f'  <text x="{sc_x+14}" y="{sc_y+21}" font-size="11.5" font-weight="bold" fill="#FFFFFF" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">PROOF COMPLEXITY SCORECARD (BY STRATUM)</text>'
    )

    score_rows = [
        ("d = 1 Curves", "23,500 L (74.7%)", 0.747, ORANGE_ACCENT, "8 mass & pole lock chambers"),
        ("Intake & Pilots", "2,850 L (9.1%)", 0.091, NAVY_SPINE, "ℂ⁶ trap, central configs, square"),
        ("d = 2 Surfaces", "2,300 L (7.3%)", 0.073, AMBER_CAS, "14-vertex cover → equal mass"),
        ("d = 3 Threefolds", "1,685 L (5.4%)", 0.054, "#475569", "Signed-potential conic collar"),
        ("d = 0 + N* Cutoff", "1,129 L (3.6%)", 0.036, TEAL_LEAN, "Rigid rotation + jet bounds"),
    ]
    ry = sc_y + 48
    for s_lbl, s_num, s_frac, s_col, s_note in score_rows:
        svg.append(
            f'  <text x="{sc_x+14}" y="{ry+12}" font-size="11" font-weight="bold" fill="{INK}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(s_lbl)}</text>'
        )
        svg.append(
            f'  <text x="{sc_x+sc_w-14}" y="{ry+12}" text-anchor="end" font-size="10.5" fill="{INK_MUTED}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(s_num)}</text>'
        )
        svg.append(f'  <rect x="{sc_x+14}" y="{ry+17}" width="{sc_w-28}" height="9" fill="{PANEL_ALT}" stroke="{BORDER}" stroke-width="0.6"/>')
        svg.append(f'  <rect x="{sc_x+14}" y="{ry+17}" width="{max(6, (sc_w-28)*s_frac):.1f}" height="9" fill="{s_col}"/>')
        svg.append(
            f'  <text x="{sc_x+14}" y="{ry+38}" font-size="9.8" fill="{INK_MUTED}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(s_note)}</text>'
        )
        ry += 46

    # Verification Layer Totals Box (2×3 compact grid at x=1836..2318, y=474..850)
    vt_x, vt_y, vt_w, vt_h = 1836, 474, 482, 376
    svg.append(f'  <rect x="{vt_x}" y="{vt_y}" width="{vt_w}" height="{vt_h}" fill="{PANEL}" stroke="{BORDER}" stroke-width="1.5"/>')
    svg.append(f'  <rect x="{vt_x}" y="{vt_y}" width="{vt_w}" height="30" fill="{PANEL_ALT}" stroke="{BORDER}" stroke-width="1"/>')
    svg.append(
        f'  <text x="{vt_x+14}" y="{vt_y+20}" font-size="11" font-weight="bold" fill="{INK}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">REPOSITORY VERIFICATION STACK &amp; AUDIT SUMMARY</text>'
    )
    stack_stats = [
        ("31,464", "Manuscript TeX lines (main.tex)", NAVY_SPINE),
        ("736 / 1,186", "Extracted proof nodes / ref edges", SLATE_LEMMA),
        ("157,627", "Lean 4 lines (0 sorry · 0 custom axioms)", TEAL_LEAN),
        ("20,187", "Python symbolic & test suite lines (112 files)", AMBER_CAS),
        ("32 + CRT", "Singular Gröbner (.sing) + char-0 resultants", AMBER_CAS),
        ("160-bit", "FLINT Arb Krawczyk & ArbJet1 enclosures", CRIMSON_ARB),
    ]
    sy = vt_y + 52
    for big, cap, col in stack_stats:
        svg.append(f'  <rect x="{vt_x+16}" y="{sy-13}" width="5" height="36" fill="{col}"/>')
        svg.append(
            f'  <text x="{vt_x+30}" y="{sy+3}" font-size="15.5" font-weight="bold" fill="{INK}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(big)}</text>'
        )
        svg.append(
            f'  <text x="{vt_x+156}" y="{sy+3}" font-size="11" fill="{INK_MUTED}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(cap)}</text>'
        )
        svg.append(f'  <line x1="{vt_x+16}" y1="{sy+29}" x2="{vt_x+vt_w-16}" y2="{sy+29}" stroke="{PANEL_ALT}" stroke-width="1.2"/>')
        sy += 53

    # =========================================================================
    # 8. STAGE IV (BOTTOM RIGHT): BEDROCK THEOREM & UNIFORM JET CUTOFF
    # =========================================================================
    out_x, out_w = 1836, 482

    cor_y, cor_h = 868, 180
    svg.append(f'  <rect x="{out_x}" y="{cor_y}" width="{out_w}" height="{cor_h}" fill="{PANEL}" stroke="{TEAL_LEAN}" stroke-width="2"/>')
    svg.append(f'  <rect x="{out_x}" y="{cor_y}" width="{out_w}" height="28" fill="{TEAL_LEAN}"/>')
    svg.append(
        f'  <text x="{out_x+12}" y="{cor_y+18.5}" font-size="11" font-weight="bold" fill="#FFFFFF" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'✓ SINGLE-INSTANT COROLLARY (L98–108 · Saari/Spine.lean)</text>'
    )
    svg.append(
        f'  <text x="{out_x+14}" y="{cor_y+52}" font-family="Georgia, serif" font-size="16.5" font-weight="bold" fill="{INK}">'
        f'Uniform Finite Derivative-Test Cutoff</text>'
    )
    svg.append(f'  <rect x="{out_x+14}" y="{cor_y+62}" width="{out_w-28}" height="30" fill="{TEAL_BG}" stroke="{TEAL_LEAN}" stroke-width="0.9"/>')
    svg.append(
        f'  <text x="{out_x+22}" y="{cor_y+81.5}" font-size="12" font-weight="bold" fill="{INK}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'14 ≤ N_* ≤ 2¹⁸ · 81¹⁷   (I\'(t₀)=⋯=I⁽ᴺ*⁾(t₀)=0 ⇒ Rigid)</text>'
    )
    jet_items = track_nodes["jet"]
    svg.append(
        f'  <text x="{out_x+14}" y="{cor_y+112}" font-size="10" fill="{INK_MUTED}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'JET &amp; WITNESS BARCODE ({len(jet_items)} BLOCKS · inertia_jet_witness.py)</text>'
    )
    if jet_items:
        jx0 = out_x + 14
        jw_avail = out_w - 28
        jtot = sum(max(1.5, math.sqrt(max(4, it.get("line_count", 20)))) for it in jet_items)
        jcur = jx0
        for it in jet_items:
            jw = max(1.5, math.sqrt(max(4, it.get("line_count", 20))))
            bw = max(1.4, (jw / jtot) * jw_avail - 1.0)
            bh = min(44, max(12, int(8 + 2.5 * math.log2(1 + it.get("line_count", 15)))))
            svg.append(
                f'  <rect x="{jcur:.2f}" y="{cor_y + cor_h - 10 - bh}" width="{bw:.2f}" height="{bh}" '
                f'fill="{ENGINE_COLOR[it["engine"]]}"/>'
            )
            jcur += (jw / jtot) * jw_avail

    thm_y, thm_h = 1064, 98
    svg.append(f'  <rect x="{out_x}" y="{thm_y}" width="{out_w}" height="{thm_h}" fill="#D1FAE5" stroke="{GREEN_PASS}" stroke-width="2.6"/>')
    svg.append(f'  <rect x="{out_x}" y="{thm_y}" width="{out_w}" height="26" fill="{GREEN_PASS}"/>')
    svg.append(
        f'  <text x="{out_x+12}" y="{thm_y+17.5}" font-size="11" font-weight="bold" fill="#FFFFFF" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'✓ MAIN THEOREM · ALL POSITIVE MASSES (SaariPlanarFourBody)</text>'
    )
    svg.append(
        f'  <text x="{out_x+14}" y="{thm_y+51}" font-family="Georgia, serif" font-size="17.5" font-weight="bold" fill="{INK}">'
        f'Global SO(2) Relative Equilibrium on ℝ</text>'
    )
    svg.append(
        f'  <text x="{out_x+14}" y="{thm_y+72}" font-size="12" font-weight="bold" fill="{INK}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'qᵢ(t) − c(t) = R(ωt)(qᵢ(0) − c(0)),   ω ≠ 0,   ∀ t ∈ ℝ</text>'
    )
    svg.append(
        f'  <text x="{out_x+14}" y="{thm_y+89}" font-size="10.4" fill="{INK_MUTED}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'c(t) = c(0) + t·c\'(0)  │  All d ∈ {{1, 2, 3}} sealed ⇒ Only d = 0 survives</text>'
    )

    svg.append(f'  <rect x="1816" y="1105" width="20" height="16" fill="{GREEN_PASS}"/>')
    svg.append(f'  <path d="M 2077,1064 L 2077,1048" stroke="{TEAL_LEAN}" stroke-width="3.5"/>')

    # =========================================================================
    # 9. BOTTOM MANUSCRIPT CHROMOSOME / SEISMIC STRIP (L1 -> L31,464)
    # =========================================================================
    strip_x, strip_y, strip_w, strip_h = 42, 1188, 2276, 190
    svg.append(f'  <rect x="{strip_x}" y="{strip_y}" width="{strip_w}" height="{strip_h}" fill="{PANEL}" stroke="{INK}" stroke-width="1.8"/>')
    svg.append(
        f'  <text x="{strip_x+16}" y="{strip_y+25}" font-size="12" font-weight="bold" fill="{INK}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'LINEAR MANUSCRIPT GENOME IDEOGRAM — manuscript/main.tex (LINES 1 TO 31,464 IN EXACT PAGE ORDER)</text>'
    )
    svg.append(
        f'  <text x="{strip_x+strip_w-16}" y="{strip_y+25}" text-anchor="end" font-size="11" fill="{INK_MUTED}" '
        f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">'
        f'592 TeX structural blocks · Full spine height = core spine section · Shorter height = supporting lemma</text>'
    )

    bar_x0 = strip_x + 18
    bar_w = strip_w - 36
    bar_y0 = strip_y + 42
    bar_h = 62
    total_lines = 31464.0

    STRATUM_STRIP_COLOR = {
        "intake": "#64748B",
        "d3": "#334155",
        "d2a": "#D97706",
        "d2b": "#B45309",
        "c1a": "#EA580C",
        "c1b": "#F97316",
        "c1c": "#E84A27",
        "c1d": "#C2410C",
        "c1e": "#BE123C",
        "c1f": "#9A3412",
        "c1g": "#E11D48",
        "c1h": "#9F1239",
        "d0": TEAL_LEAN,
        "jet": TEAL_LEAN,
    }

    svg.append(f'  <rect x="{bar_x0}" y="{bar_y0}" width="{bar_w}" height="{bar_h}" fill="{PANEL_ALT}" stroke="{INK}" stroke-width="1.2"/>')

    tex_blocks = sorted(
        [n for n in nodes if n["kind"].startswith("tex_") and n.get("start_line")],
        key=lambda x: x["start_line"],
    )
    for b in tex_blocks:
        s_line = max(1, b["start_line"])
        e_line = min(31464, b.get("end_line", s_line + max(1, b.get("line_count", 10))))
        bx = bar_x0 + ((s_line - 1) / total_lines) * bar_w
        bw = max(0.95, ((e_line - s_line + 1) / total_lines) * bar_w)
        tr = tex_track.get(b["id"], "c1c")
        col = STRATUM_STRIP_COLOR.get(tr, ORANGE_ACCENT)
        is_sp = (b.get("tier") == "spine")
        by = bar_y0 if is_sp else bar_y0 + 11
        bh = bar_h if is_sp else bar_h - 11
        op = "0.96" if is_sp else "0.74"
        svg.append(f'  <rect x="{bx:.2f}" y="{by}" width="{bw:.2f}" height="{bh}" fill="{col}" fill-opacity="{op}"/>')

    ticks = [
        (1, "L1 · Main Thm"),
        (2855, "L2,855 · d=3 & d=2"),
        (5474, "L5,474 · d=1 Deg 8–12"),
        (9911, "L9,911 · Poles"),
        (12540, "L12,540 · 2+2 / 3+1 / Distinct"),
        (16028, "L16,028 · (2+1+1) & Boxes"),
        (20241, "L20,241 · Equal-Mass Deg 16–68+"),
        (27365, "L27,365 · r₄ Sign"),
        (29660, "L29,660 · N* Jet Cutoff"),
    ]
    for idx_t, (tline, tlbl) in enumerate(ticks):
        tx = bar_x0 + ((tline - 1) / total_lines) * bar_w
        ty_lbl = bar_y0 + bar_h + (20 if idx_t % 2 == 0 else 40)
        svg.append(f'  <line x1="{tx:.1f}" y1="{bar_y0+bar_h}" x2="{tx:.1f}" y2="{ty_lbl-11:.1f}" stroke="{INK}" stroke-width="1"/>')
        anchor = "end" if tline > 28000 else ("start" if tline < 500 else "middle")
        svg.append(
            f'  <text x="{tx:.1f}" y="{ty_lbl}" text-anchor="{anchor}" font-size="10.2" font-weight="bold" fill="{INK}" '
            f'font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace">{esc(tlbl)}</text>'
        )

    svg.append("</svg>\n")
    return "\n".join(svg)


def main() -> None:
    svg_text = build_svg()
    OUT_SVG.write_text(svg_text, encoding="utf-8")
    subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(OUT_PDF), str(OUT_SVG)], check=True)
    subprocess.run(["rsvg-convert", "-w", "3540", "-o", str(OUT_PNG), str(OUT_SVG)], check=True)
    print(f"Wrote:\n  {OUT_SVG}\n  {OUT_PDF}\n  {OUT_PNG}")


if __name__ == "__main__":
    main()
