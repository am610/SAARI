#!/usr/bin/env python3
"""Build animations/proof_outline_data.js for proof-outline.html.

Everything is read from the repository; no number in the output is typed in by hand.
All counts (modules, lines, declarations, nodes) are measured at run time, stored in
`payload["meta"]`, and printed, so that the count strings of proof-outline.html can be
set from the printed values.

Output (`window.SAARI_OUTLINE_DATA`):

1. `lean_dag`: the Lean 4 declarations of the modules listed in `SUPPORT_MODULES` and
   `EQUAL_MASS_MODULES` (the nine supporting modules, and the assembly, shared-base and
   interface modules of the equal-mass proof), with identifier call-graph edges, plus one
   "group" summary node per README-listed group of the deep certificate directories
   (`CERT_GROUPS`; measured file and line counts, no embedded code). The root is the root
   module `Saari`; its first child is the real theorem `saari_planar_four_equal_mass`
   (lean/Saari/EqualMassTheorem.lean, proved with no hypothesis). The all-masses theorems
   of lean/Saari/Spine.lean are reductions conditional on hypothesis structures.
2. `blueprint_dag`: the 8-pillar blueprint of the all-masses manuscript argument
   (root and pillars tagged "spine": conditional, not a Lean theorem), uniting the same
   Lean nodes with the manuscript / Python / Singular nodes of animations/proof_graph.json.
   Manuscript nodes are re-anchored to the current manuscript/main.tex by their section
   headers, because proof_graph.json may be older than main.tex.
3. `lean_modules`: full source of the root module and of every parsed module, for the
   Lean viewer.
4. `meta`: the measured counts. 5. `lean_hero`: the headline of the Lean viewer (real text
   of the equal-mass theorem and its unfolded statement, then the conditional reductions).
"""

from __future__ import annotations

import difflib
import fnmatch
import json
import pathlib
import re
from collections import defaultdict, deque

ROOT = pathlib.Path(__file__).resolve().parent.parent
GRAPH_JSON = ROOT / "animations" / "proof_graph.json"
TEX_FILE = ROOT / "manuscript" / "main.tex"
LEAN_DIR = ROOT / "lean" / "Saari"
OUT_JS = ROOT / "animations" / "proof_outline_data.js"

# (path below lean/Saari, module name, blueprint pillar)
SUPPORT_MODULES = [
    ("Definitions.lean", "Saari.Definitions", 1),
    ("Conservation.lean", "Saari.Conservation", 1),
    ("DimensionZero.lean", "Saari.DimensionZero", 2),
    ("Collinear.lean", "Saari.Collinear", 2),
    ("AlgebraicPillars.lean", "Saari.AlgebraicPillars", 5),
    ("MassStrata.lean", "Saari.MassStrata", 6),
    ("SurfaceAndRankOne.lean", "Saari.SurfaceAndRankOne", 4),
    ("JetFlow.lean", "Saari.JetFlow", 8),
    ("Spine.lean", "Saari.Spine", 8),
]

# Assembly, shared-base and interface modules of the equal-mass proof (lean/README.md, module
# map), in an order compatible with their imports. Pillars: 1 = bound d <= 3, 3 = dimension
# three (lean/Saari.lean describes EqualMassHaar and EqualMassJetFlow as the base of the d = 3
# exclusion), 5 = dimension one, 4 = dimension two, 8 = final assembly.
EQUAL_MASS_MODULES = [
    ("EqualMassDimBound.lean", "Saari.EqualMassDimBound", 1),
    ("EqualMassHaar.lean", "Saari.EqualMassHaar", 3),
    ("EqualMassJetFlow.lean", "Saari.EqualMassJetFlow", 3),
    ("EqualMassDimThree/Closure.lean", "Saari.EqualMassDimThree.Closure", 3),
    ("EqualMassDimThree.lean", "Saari.EqualMassDimThree", 3),
    ("EqualMassDimOne/Interface/Field.lean", "Saari.EqualMassDimOne.Interface.Field", 5),
    ("EqualMassDimOne/Interface/Curve.lean", "Saari.EqualMassDimOne.Interface.Curve", 5),
    ("EqualMassDimOne/Interface/Laurent.lean", "Saari.EqualMassDimOne.Interface.Laurent", 5),
    ("EqualMassDimOne/Interface/Infinity.lean", "Saari.EqualMassDimOne.Interface.Infinity", 5),
    ("EqualMassDimOne/Interface/Triangles.lean", "Saari.EqualMassDimOne.Interface.Triangles", 5),
    ("EqualMassDimOne/NoThreeOrMoreZeros.lean", "Saari.EqualMassDimOne.NoThreeOrMoreZeros", 5),
    ("EqualMassDimOne/Interface/NoDimOne.lean", "Saari.EqualMassDimOne.Interface.NoDimOne", 5),
    ("EqualMassDimTwo/Closure.lean", "Saari.EqualMassDimTwo.Closure", 4),
    ("EqualMassDimTwo/Exclusion.lean", "Saari.EqualMassDimTwo.Exclusion", 4),
    ("EqualMassDimTwo.lean", "Saari.EqualMassDimTwo", 4),
    ("EqualMassTheorem.lean", "Saari.EqualMassTheorem", 8),
]
LEAN_MODULES = SUPPORT_MODULES + EQUAL_MASS_MODULES
SUPPORT_FILES = {f"lean/Saari/{f}" for f, _, _ in SUPPORT_MODULES}
MODULE_PILLAR = {f"lean/Saari/{f}": p for f, _, p in LEAN_MODULES}

# Summary groups of the certificate directories, following the tables of lean/README.md.
# (directory below lean/Saari, label, fnmatch patterns on the module stem, excluded patterns,
#  content as described in lean/README.md). Modules of these directories that are parsed in
# full (EQUAL_MASS_MODULES) are not part of any group. Every other module of a directory must
# fall in exactly one group; `measure_cert_groups` checks this.
CERT_GROUPS = [
    ("EqualMassDimThree", "Kronecker", ["Kronecker"], [],
     "Kronecker-packed polynomial verifier and mod-p common-root exclusion"),
    ("EqualMassDimThree", "RectFlow", ["RectFlow"], [],
     "The jet flow on the unit-inertia rectangle family; the homogeneous velocity system"),
    ("EqualMassDimThree", "RectModBridge, RectCertHelpers, RectShared",
     ["RectModBridge", "RectCertHelpers", "RectShared"], [],
     "From certificates modulo a prime to statements over ℂ"),
    ("EqualMassDimThree", "RectCerts*", ["RectCertsBase", "RectCertsP", "RectCertsQ"], [],
     "Exact elimination certificates for the rectangle charts (decide)"),
    ("EqualMassDimThree", "RectElim", ["RectElim"], [],
     "Projective velocity elimination at every nonsquare unit rectangle"),
    ("EqualMassDimThree", "Ruppert*", ["RuppertDefs", "RuppertCerts", "Ruppert"], [],
     "Irreducibility of a slice pencil by Ruppert's criterion"),
    ("EqualMassDimThree", "Fast*", ["Fast*"], [],
     "Verified modular elimination; the 430 × 430 determinant"),
    ("EqualMassDimThree", "Irred", ["Irred"], [],
     "The complex potential level is irreducible"),
    ("EqualMassDimOne", "Prelude, Laurent, Normalize", ["Prelude", "Laurent", "Normalize"], [],
     "Complexified jet polynomials, Laurent phase arcs, time normalization"),
    ("EqualMassDimOne", "Infinity*", ["Infinity*"], [],
     "Shape infinity: no distance zero there; the conic elimination identity"),
    ("EqualMassDimOne", "LocalBase, Local, ThreeFive", ["LocalBase", "Local", "ThreeFive"], [],
     "Local finite-time collision analysis: exclusion of four and five vanishing distances, reduction of three"),
    ("EqualMassDimOne", "TrueTriple*, TT*", ["TrueTriple*", "TT*"], [],
     "Exclusion of finite complex true-triple collisions"),
    ("EqualMassDimOne", "Triangle* (charts, profiles, classification)", ["Triangle*"],
     ["TriangleElim*", "TriangleMarch*"],
     "Nontrue triangles: charts, gauges, the two profiles, coprimality, classification"),
    ("EqualMassDimOne", "TriangleElim*", ["TriangleElim*"], [],
     "Elimination link for both profiles (resultants, packed-integer certificates)"),
    ("EqualMassDimOne", "TriangleMarch*", ["TriangleMarch*"], [],
     "The march certificates: generic checker, golden profile, independent profile"),
    ("EqualMassDimTwo", "Surface, Bridge, Indep, Quadric, Graphs",
     ["Surface", "Bridge", "Indep", "Quadric", "Graphs"], [],
     "Surface model; the quadric obstruction (not all complementary potentials are constant); collision-graph census"),
    ("EqualMassDimTwo", "Trdeg*", ["Trdeg*"], [],
     "Transcendence degree of the phase field"),
    ("EqualMassDimTwo", "Divisor*, Transverse*, FlowBox*", ["Divisor*", "Transverse*", "FlowBox*"], [],
     "Divisorial places, transverse divisors, formal flow box"),
    ("EqualMassDimTwo", "Tan*, Tangent* (coefficient level)", ["Tan*"], ["TangentSeries*"],
     "Tangential divisors: coefficient-level exclusions for each limiting collision graph, critical systems"),
    ("EqualMassDimTwo", "TangentSeries*", ["TangentSeries*"], [],
     "Series-level exclusions"),
]
# Blueprint pillar and assembly-level declaration of each certificate directory.
CERT_DIR_INFO = {
    "EqualMassDimThree": (3, "equal_mass_no_dim_three", "dimension three"),
    "EqualMassDimOne": (5, "equal_mass_no_dim_one", "dimension one"),
    "EqualMassDimTwo": (4, "equal_mass_no_dim_two", "dimension two"),
}
# Directories whose groups a parsed module may refer to (import closure, by directory).
CERT_DIRS_VISIBLE = {
    "EqualMassDimThree": ["EqualMassDimThree"],
    "EqualMassDimOne": ["EqualMassDimOne"],
    "EqualMassDimTwo": ["EqualMassDimTwo", "EqualMassDimOne"],
}
# Parsed modules whose declarations a certificate group may refer to (they are imported by
# all three certificate directories and import none of them).
CERT_BASE_FILES = {
    "lean/Saari/EqualMassDimBound.lean",
    "lean/Saari/EqualMassHaar.lean",
    "lean/Saari/EqualMassJetFlow.lean",
}

# The assembly of lean/Saari/EqualMassTheorem.lean, as listed in its module docstring and in
# lean/README.md ("What is unconditional"). These become the first children of the theorem.
EQUAL_MASS_ROOT = "saari_planar_four_equal_mass"
EQUAL_MASS_ASSEMBLY = [
    "equalMassExclusions",
    "equalMassPositiveDimClosure",
    "equal_mass_sqDistZariskiDim_le_three",
    "equal_mass_no_dim_three",
    "equal_mass_no_dim_two",
    "equal_mass_no_dim_one",
]

GITHUB_TREE = "https://github.com/am610/SAARI/tree/main"

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:private\s+|protected\s+)?(theorem|lemma|def|abbrev|structure)\s+([^\s(:{\[⦃]+)"
)
# Top-level commands that end the preceding declaration.
DECL_END_RE = re.compile(
    r"^(?:/--|/-!|end\b|section\b|namespace\b|open\b|variable\b|universe\b|set_option\b|attribute\b"
    r"|instance\b|example\b|@\[|omit\b|include\b|local\b|scoped\b|noncomputable\s+section\b)"
)
NS_RE = re.compile(r"^(namespace|section|end)\b\s*([A-Za-z0-9_'.]*)")

STOPWORDS = {
    "a", "an", "the", "of", "for", "in", "on", "at", "by", "to", "from", "with",
    "and", "or", "as", "is", "are", "be", "into", "over", "under", "via", "its",
    "their", "all", "any", "some", "that", "this", "these", "those",
    "theorem", "lemma", "proposition", "corollary", "remark", "definition",
    "section", "subsection", "proof", "step", "part", "case",
}

LATEX_SUBS = [
    (r"\\mathbb\{R\}", "ℝ"),
    (r"\\mathbb\{C\}", "ℂ"),
    (r"\\mathbb\{Q\}", "ℚ"),
    (r"\\mathbb\{Z\}", "ℤ"),
    (r"\\mathbb\{N\}", "ℕ"),
    (r"\\mathbb\{P\}", "ℙ"),
    (r"\\mathcal\{([A-Za-z])\}", r"\1"),
    (r"\\mathrm\{([^}]+)\}", r"\1"),
    (r"\\operatorname\*?\{([^}]+)\}", r"\1"),
    (r"\\text(?:rm|bf|it)?\{([^}]+)\}", r"\1"),
    (r"\\emph\{([^}]+)\}", r"\1"),
    (r"\\(?:bigl|bigr|Bigl|Bigr|big|Big|left|right)", ""),
    (r"\\le\b|\\leq\b", "≤"),
    (r"\\ge\b|\\geq\b", "≥"),
    (r"\\ne\b|\\neq\b", "≠"),
    (r"\\equiv\b", "≡"),
    (r"\\approx\b", "≈"),
    (r"\\simeq\b|\\cong\b", "≃"),
    (r"\\sim\b", "∼"),
    (r"\\in\b", "∈"),
    (r"\\notin\b", "∉"),
    (r"\\subseteq\b", "⊆"),
    (r"\\subset\b", "⊂"),
    (r"\\cup\b", "∪"),
    (r"\\cap\b", "∩"),
    (r"\\setminus\b", "∖"),
    (r"\\emptyset\b|\\varnothing\b", "∅"),
    (r"\\forall\b", "∀"),
    (r"\\exists\b", "∃"),
    (r"\\implies\b|\\Rightarrow\b|\\Longrightarrow\b", "⇒"),
    (r"\\iff\b|\\Leftrightarrow\b|\\Longleftrightarrow\b", "↔"),
    (r"\\mapsto\b", "↦"),
    (r"\\to\b|\\rightarrow\b|\\longrightarrow\b", "→"),
    (r"\\sum\b", "∑"),
    (r"\\prod\b", "∏"),
    (r"\\int\b", "∫"),
    (r"\\times\b", "×"),
    (r"\\oplus\b", "⊕"),
    (r"\\otimes\b", "⊗"),
    (r"\\cdot\b", "·"),
    (r"\\pm\b", "±"),
    (r"\\mp\b", "∓"),
    (r"\\infty\b", "∞"),
    (r"\\partial\b", "∂"),
    (r"\\nabla\b", "∇"),
    (r"\\langle\b", "⟨"),
    (r"\\rangle\b", "⟩"),
    (r"\\\|", "‖"),
    (r"\\(?:dots|ldots|cdots)\b", "…"),
    (r"\\alpha\b", "α"),
    (r"\\beta\b", "β"),
    (r"\\gamma\b", "γ"),
    (r"\\delta\b", "δ"),
    (r"\\varepsilon\b|\\epsilon\b", "ε"),
    (r"\\zeta\b", "ζ"),
    (r"\\eta\b", "η"),
    (r"\\theta\b", "θ"),
    (r"\\kappa\b", "κ"),
    (r"\\lambda\b", "λ"),
    (r"\\mu\b", "μ"),
    (r"\\nu\b", "ν"),
    (r"\\xi\b", "ξ"),
    (r"\\pi\b", "π"),
    (r"\\rho\b", "ρ"),
    (r"\\sigma\b", "σ"),
    (r"\\tau\b", "τ"),
    (r"\\varphi\b|\\phi\b", "φ"),
    (r"\\chi\b", "χ"),
    (r"\\psi\b", "ψ"),
    (r"\\omega\b", "ω"),
    (r"\\Delta\b", "Δ"),
    (r"\\Gamma\b", "Γ"),
    (r"\\Lambda\b", "Λ"),
    (r"\\Omega\b", "Ω"),
    (r"\\Sigma\b", "Σ"),
    (r"\\Phi\b", "Φ"),
    (r"\\frac\{([^{}]+)\}\{([^{}]+)\}", r"(\1)/(\2)"),
    (r"\\sqrt\{([^{}]+)\}", r"√(\1)"),
    (r"\\overline\{([^{}]+)\}", r"cl(\1)"),
    (r"_\{?0\}?", "₀"),
    (r"_\{?1\}?", "₁"),
    (r"_\{?2\}?", "₂"),
    (r"_\{?3\}?", "₃"),
    (r"_\{?4\}?", "₄"),
    (r"_\{?5\}?", "₅"),
    (r"_\{?6\}?", "₆"),
    (r"\^\{?2\}?", "²"),
    (r"\^\{?3\}?", "³"),
    (r"\^\{?4\}?", "⁴"),
    (r"\\[,;:!]|\\quad\b|\\qquad\b", " "),
]


def latex_to_unicode(text: str) -> str:
    s = text
    s = re.sub(r"\\(?:cref|Cref|ref|eqref)\{([^}]+)\}", r"\1", s)
    s = re.sub(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", r"[\1]", s)
    for pat, rep in LATEX_SUBS:
        s = re.sub(pat, rep, s)
    s = s.replace("$", "").replace("{", "").replace("}", "").replace("~", " ")
    s = re.sub(r"\\[a-zA-Z]+", "", s)
    s = " ".join(s.split())
    return s


def trim_words(text: str, limit: int = 160) -> str:
    text = " ".join(text.split())
    if len(text) <= limit:
        return text
    cut = text[:limit].rsplit(" ", 1)[0]
    return cut.rstrip(".,;:") + "…"


def make_snake_name(nid: str, title: str, kind: str, used: set[str]) -> str:
    """Turn any LaTeX label, paragraph heading, or verifier filename into an idiomatic snake_case lemma name."""
    base = ""
    if kind == "python":
        base = nid.split(":", 1)[-1].replace(".py", "")
    elif kind == "singular":
        base = nid.split("/")[-1].replace(".sing", "")
    elif not nid.startswith("tex:"):
        # Explicit \label like sec:no-dimension-three or lem:signed-potential
        raw = re.sub(r"^(?:sec|subsec|lem|thm|prop|cor|rem|def|eq):", "", nid)
        base = re.sub(r"[^a-zA-Z0-9]+", "_", raw).strip("_").lower()
    else:
        # Derive from human title
        t = latex_to_unicode(title)
        t = re.sub(r"^(?:Theorem|Lemma|Proposition|Corollary|Remark|Definition|Step|Case)\s*[0-9.]*\s*[:.]?\s*", "", t, flags=re.I)
        words = [w.lower() for w in re.findall(r"[A-Za-z0-9]+", t) if w.lower() not in STOPWORDS]
        if not words:
            words = [w.lower() for w in re.findall(r"[A-Za-z0-9]+", t)]
        base = "_".join(words[:6])

    base = re.sub(r"_+", "_", base).strip("_")
    if not base or base[0].isdigit():
        base = "lem_" + (base or "step")
    if len(base) > 48:
        parts = base.split("_")
        acc: list[str] = []
        for p in parts:
            if sum(len(x) + 1 for x in acc) + len(p) > 46 and len(acc) >= 3:
                break
            acc.append(p)
        base = "_".join(acc)

    cand = base
    suffix = 2
    while cand in used:
        cand = f"{base}_{suffix}"
        suffix += 1
    used.add(cand)
    return cand


def fmt_int(n: int) -> str:
    return f"{n:,}"


def measure_suite() -> dict:
    """Module and line counts of the Lean library, measured as lean/README.md counts them:
    the root module and every module below lean/Saari, except the two audit files."""
    files = [ROOT / "lean" / "Saari.lean"] + sorted(
        p for p in LEAN_DIR.rglob("*.lean") if p.name not in ("Audit.lean", "AuditLight.lean")
    )
    return {
        "modules": len(files),
        "lines": sum(len(p.read_text(encoding="utf-8").splitlines()) for p in files),
    }


def parse_lean_declarations() -> tuple[list[dict], list[dict]]:
    """Extract the declarations of the modules in LEAN_MODULES, and the root Saari.lean."""
    modules_out: list[dict] = []
    decls: list[dict] = []
    used_ids: set[str] = set()

    for fname, mod_name, _pil in LEAN_MODULES:
        fpath = LEAN_DIR / fname
        text = fpath.read_text(encoding="utf-8")
        lines = text.splitlines()
        modules_out.append({
            "file": f"lean/Saari/{fname}",
            "module": mod_name,
            "lines": len(lines),
            "source": text,
        })

        # Namespace in force at each line (sections are tracked only to match their `end`).
        ns_at: list[str] = []
        stack: list[tuple[str, str]] = []
        for ln in lines:
            m = NS_RE.match(ln)
            if m:
                kw, nm = m.group(1), m.group(2)
                if kw == "end":
                    if stack and (stack[-1][1] == nm or not nm):
                        stack.pop()
                elif kw == "namespace" and nm:
                    stack.append(("namespace", nm))
                elif kw == "section":
                    stack.append(("section", nm))
            ns_at.append(".".join(nm for kw, nm in stack if kw == "namespace"))

        i = 0
        n = len(lines)
        while i < n:
            m = DECL_RE.match(lines[i])
            if not m:
                i += 1
                continue
            kind, raw_name = m.group(1), m.group(2)

            # Preceding /-- ... -/ docstring (attribute and `set_option … in` lines may sit between)
            doc_lines: list[str] = []
            j = i - 1
            while j >= 0 and (
                not lines[j].strip()
                or lines[j].startswith("@[")
                or (lines[j].startswith("set_option") and lines[j].rstrip().endswith(" in"))
            ):
                j -= 1
            if j >= 0 and lines[j].rstrip().endswith("-/"):
                k = j
                while k >= 0 and "/--" not in lines[k] and "/-!" not in lines[k]:
                    k -= 1
                if k >= 0 and "/--" in lines[k]:
                    raw_doc = "\n".join(lines[k : j + 1])
                    raw_doc = re.sub(r"^/--\s*", "", raw_doc.strip())
                    raw_doc = re.sub(r"\s*-/$", "", raw_doc)
                    doc_lines = [ln.strip() for ln in raw_doc.splitlines()]

            start_idx = i
            k = i + 1
            while k < n:
                s = lines[k]
                if DECL_RE.match(s) or DECL_END_RE.match(s):
                    break
                k += 1
            end_idx = k - 1
            while end_idx > start_idx and not lines[end_idx].strip():
                end_idx -= 1

            full_code = "\n".join(lines[start_idx : end_idx + 1])

            stmt = full_code
            if kind in ("theorem", "lemma"):
                parts = re.split(r":=\s*by\b", full_code, maxsplit=1)
                if len(parts) == 2:
                    stmt = parts[0].rstrip()
                else:
                    parts2 = re.split(r"\s:=\s", full_code, maxsplit=1)
                    if len(parts2) == 2:
                        stmt = parts2[0].rstrip()
            elif kind != "structure":
                parts = re.split(r":=", full_code, maxsplit=1)
                if len(parts) == 2:
                    stmt = parts[0].rstrip()

            # Extract concise one-line goal conclusion after the outer ':' following binders (not inside '∃ x : T')
            stmt_flat = " ".join(ln.strip() for ln in stmt.splitlines())
            after_head = re.sub(
                r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|structure)\s+[^\s(:{\[⦃]+\s*",
                "",
                stmt_flat,
            )
            depth = 0
            colon_pos = -1
            for ci, ch in enumerate(after_head):
                if ch in "([{⦃":
                    depth += 1
                elif ch in ")]}⦄":
                    depth = max(0, depth - 1)
                elif ch == ":" and depth == 0 and (ci + 1 >= len(after_head) or after_head[ci + 1] != "="):
                    colon_pos = ci
                    break
            if colon_pos >= 0:
                prop_preview = after_head[colon_pos + 1 :].strip()
            else:
                prop_preview = after_head.strip() or stmt_flat

            # Fully qualified name: enclosing namespaces + the name as written.
            ns = ns_at[start_idx]
            if raw_name.startswith("_root_."):
                qual = raw_name[len("_root_."):]
            else:
                qual = f"{ns}.{raw_name}" if ns else raw_name
            uid = qual[len("Saari."):] if qual.startswith("Saari.") else qual
            if uid in used_ids:
                uid = f"{qual}@{mod_name}:{start_idx + 1}"
            used_ids.add(uid)

            short_name = raw_name.split(".")[-1]
            decls.append({
                "name": raw_name,
                "qual": qual,
                "uid": uid,
                "short": short_name,
                "decl_kind": kind,
                "module": mod_name,
                "file": f"lean/Saari/{fname}",
                "start_line": start_idx + 1,
                "end_line": end_idx + 1,
                "lines": end_idx - start_idx + 1,
                "doc": " ".join(doc_lines),
                "prop": trim_words(prop_preview, 130),
                "stmt_lines": len(stmt.splitlines()),
                "code": full_code,
            })
            i = end_idx + 1

    root_lean = (ROOT / "lean" / "Saari.lean").read_text(encoding="utf-8")
    modules_out.insert(0, {
        "file": "lean/Saari.lean",
        "module": "Saari",
        "lines": len(root_lean.splitlines()),
        "source": root_lean,
    })

    return modules_out, decls


IDENT_RE = re.compile(r"(\.?)\b([A-Za-z_][A-Za-z0-9_']*)\b")
# A declaration whose last name component is one of these words is linked only when it is
# written with a dot in front (`hN.false`), never from a bare occurrence of the word.
GENERIC_SHORT = {"false", "true", "mk", "trans", "symm", "refl", "intro", "elim", "ne", "le", "lt", "eq", "of", "comp", "map", "id", "zero", "one"}


def compute_lean_callgraph(decls: list[dict]) -> list[list[int]]:
    """Identifier call graph: declaration i -> every earlier declaration whose name occurs in
    the source text of i (comments included). Exact for names that are unique among the
    earlier declarations; an ambiguous last component gives no edge."""
    by_name = {d["name"]: i for i, d in enumerate(decls)}
    by_short: dict[str, list[int]] = defaultdict(list)
    for i, d in enumerate(decls):
        by_short[d["short"]].append(i)

    children: list[list[int]] = [[] for _ in decls]
    for i, d in enumerate(decls):
        seen: set[int] = set()
        for dot, tok in IDENT_RE.findall(d["code"]):
            if len(tok) < 2:
                continue  # one-letter names (e.g. `DimOneCurveModel.d`) cannot be told from binders and fields
            cand = None
            if tok in by_name and by_name[tok] < i:
                cand = by_name[tok]
            elif tok in by_short:
                if (tok in GENERIC_SHORT or len(tok) < 3) and not dot:
                    continue
                earlier = [j for j in by_short[tok] if j < i]
                if len(earlier) == 1:
                    cand = earlier[0]
            if cand is not None and cand != i and cand not in seen:
                seen.add(cand)
                children[i].append(cand)
    return children


def measure_cert_groups(decls: list[dict], lean_children: list[list[int]]) -> list[dict]:
    """One summary item per README-listed group of the certificate directories.

    Appends the groups to the call graph: a parsed declaration gets an edge to a group when
    its source names a declaration that only that group defines; a group gets edges to the
    declarations of the shared base modules (CERT_BASE_FILES) that its sources name. Groups
    that no parsed declaration names are attached to the assembly-level declaration of their
    directory. Returns the group items; `lean_children` is extended in place (group g has
    item index len(decls) + g)."""
    parsed_files = {d["file"] for d in decls}
    groups: list[dict] = []
    for sub in CERT_DIR_INFO:
        d = LEAN_DIR / sub
        files = sorted(p for p in d.glob("*.lean") if f"lean/Saari/{sub}/{p.name}" not in parsed_files)
        claimed: dict[str, int] = {}
        for label_dir, label, pats, excl, content in CERT_GROUPS:
            if label_dir != sub:
                continue
            members = [
                p for p in files
                if any(fnmatch.fnmatchcase(p.stem, pt) for pt in pats)
                and not any(fnmatch.fnmatchcase(p.stem, ex) for ex in excl)
            ]
            if not members:
                raise SystemExit(f"certificate group {sub}/{label}: no module matches")
            for p in members:
                if p.name in claimed:
                    raise SystemExit(f"{sub}/{p.name} is in two certificate groups")
                claimed[p.name] = len(groups)
            groups.append({"dir": sub, "label": label, "content": content, "members": members})
        missing = [p.name for p in files if p.name not in claimed]
        if missing:
            raise SystemExit(f"modules of {sub}/ in no certificate group: {missing}")

    # Names defined in each group (names only; the sources are not embedded).
    defined_in: dict[str, set[int]] = defaultdict(set)
    texts: list[str] = []
    for gi, g in enumerate(groups):
        n_lines = 0
        n_decls = 0
        chunks = []
        for p in g["members"]:
            txt = p.read_text(encoding="utf-8")
            chunks.append(txt)
            ls = txt.splitlines()
            n_lines += len(ls)
            for ln in ls:
                m = DECL_RE.match(ln)
                if m:
                    n_decls += 1
                    defined_in[m.group(2).split(".")[-1]].add(gi)
        g["lines"] = n_lines
        g["n_decls"] = n_decls
        texts.append("\n".join(chunks))

    parsed_shorts = {d["short"] for d in decls}
    n0 = len(decls)
    by_dir_assembly = {d["name"]: i for i, d in enumerate(decls)}
    referenced: set[int] = set()
    for i, d in enumerate(decls):
        mdir = d["file"][len("lean/Saari/"):].split("/")[0].replace(".lean", "")
        visible = CERT_DIRS_VISIBLE.get(mdir)
        if not visible:
            continue
        seen: set[int] = set()
        for _dot, tok in IDENT_RE.findall(d["code"]):
            if len(tok) < 6 or tok in parsed_shorts or tok in GENERIC_SHORT:
                continue
            gs = defined_in.get(tok)
            if gs and len(gs) == 1:
                gi = next(iter(gs))
                if groups[gi]["dir"] in visible and gi not in seen:
                    seen.add(gi)
                    lean_children[i].append(n0 + gi)
                    referenced.add(gi)

    base_short: dict[str, list[int]] = defaultdict(list)
    for i, d in enumerate(decls):
        if d["file"] in CERT_BASE_FILES:
            base_short[d["short"]].append(i)
    # The certificate directories are in `namespace Saari.EqualMass`, like the base modules, so a
    # name of a base module is resolved there before a homonym of the supporting modules.
    for gi, g in enumerate(groups):
        toks = {tok for _dot, tok in IDENT_RE.findall(texts[gi])}
        kids = sorted(
            js[0] for sh, js in base_short.items()
            if len(js) == 1 and len(sh) >= 6 and sh in toks and sh not in defined_in
        )
        lean_children.append(kids)
        if gi not in referenced:
            parent = by_dir_assembly[CERT_DIR_INFO[g["dir"]][1]]
            lean_children[parent].append(n0 + gi)
            g["attached"] = True

    items: list[dict] = []
    for g in groups:
        pil, assembly, dim_word = CERT_DIR_INFO[g["dir"]]
        stems = [p.stem for p in g["members"]]
        rel_dir = f"lean/Saari/{g['dir']}/"
        mod_word = "module" if len(stems) == 1 else "modules"
        wrapped: list[str] = []
        cur = "--   "
        for st in stems:
            if len(cur) + len(st) + 2 > 92:
                wrapped.append(cur.rstrip())
                cur = "--   "
            cur += st + ", "
        wrapped.append(cur.rstrip().rstrip(","))
        statement = "\n".join([
            f"-- {rel_dir} · group summary (not a single declaration; sources not embedded)",
            f"-- {len(stems)} {mod_word} · {fmt_int(g['lines'])} lines · {fmt_int(g['n_decls'])} declarations",
            f"-- Part of the exclusion of {dim_word} (`{assembly}`).",
            f"-- {g['content']}",
            "-- Modules:",
        ] + wrapped)
        how = (
            f"Attached to {assembly} at module level (no parsed declaration names a declaration of this group directly)."
            if g.get("attached") else
            "Edges to this node come from parsed declarations that name a declaration defined only in these modules."
        )
        items.append({
            "name": f"{g['dir']}/{g['label']}",
            "qual": f"{g['dir']}/{g['label']}",
            "uid": f"group:{g['dir']}/{g['label']}",
            "short": "",
            "decl_kind": "group",
            "module": f"Saari.{g['dir']}",
            "file": rel_dir,
            "start_line": 0,
            "end_line": 0,
            "lines": g["lines"],
            "n_modules": len(stems),
            "n_decls": g["n_decls"],
            "first_module": f"{rel_dir}{g['members'][0].name}",
            "github": f"{GITHUB_TREE}/{rel_dir.rstrip('/')}",
            "doc": (
                f"Summary node for {len(stems)} {mod_word} of {rel_dir} ({fmt_int(g['lines'])} lines, "
                f"{fmt_int(g['n_decls'])} declarations): {g['content']}. {how}"
            ),
            "prop": f"{g['content']} ({len(stems)} {mod_word}, {fmt_int(g['lines'])} lines)",
            "stmt_lines": 0,
            "statement": statement,
            "pillar": pil,
        })
    return items


def lean_item_node(d: dict, children: list[int]) -> dict:
    """Output node of a parsed declaration or of a certificate group."""
    if d["decl_kind"] == "group":
        return {
            "id": d["uid"],
            "name": d["name"],
            "prop": d["prop"],
            "doc": d["doc"],
            "engine": "lean",
            "decl_kind": "group",
            "file": d["file"],
            "start_line": 0,
            "end_line": 0,
            "lines": d["lines"],
            "n_modules": d["n_modules"],
            "first_module": d["first_module"],
            "github": d["github"],
            "statement": d["statement"],
            "aux": False,
            "children": children,
        }
    return {
        "id": f"lean:{d['uid']}",
        "name": d["name"],
        "qual": d["qual"],
        "prop": d["prop"],
        "doc": d["doc"],
        "engine": "lean",
        "decl_kind": d["decl_kind"],
        "file": d["file"],
        "start_line": d["start_line"],
        "end_line": d["end_line"],
        "lines": d["lines"],
        "stmt_lines": d["stmt_lines"],
        "aux": False,
        "children": children,
    }


def build_lean_hero(decls: list[dict]) -> dict:
    """Headline of the Lean tab, assembled from real source text: the theorem proved with no
    hypothesis (with its unfolded statement), then the conditional all-masses reductions."""
    by_name = {d["name"]: d for d in decls}

    def need(nm: str) -> dict:
        if nm not in by_name:
            raise SystemExit(f"headline declaration {nm} not found in the parsed Lean modules")
        return by_name[nm]

    def stmt_of(d: dict) -> str:
        return re.sub(r"\s*:=(\s*by)?\s*$", "", "\n".join(d["code"].splitlines()[: d["stmt_lines"]]))

    thm = need(EQUAL_MASS_ROOT)
    dfn = need("SaariPlanarFourEqualMass")
    cond = [need(nm) for nm in (
        "saari_planar_four_body_of_stratified_closure",
        "saari_planar_four_body_global_of_positive_dim",
        "saari_uniform_jet_cutoff_of_positive_dim",
    )]
    return {
        "proved": {
            "title": "The theorem proved in Lean",
            "note": "Saari.saari_planar_four_equal_mass · four equal masses · no hypothesis",
            "code": (
                f"-- {thm['file']}:{thm['start_line']}\n{thm['code']}\n\n"
                f"-- {dfn['file']}:{dfn['start_line']} (the statement, unfolded)\n{dfn['code']}"
            ),
        },
        "conditional": {
            "title": "Arbitrary masses: conditional reductions only",
            "note": "each takes a hypothesis structure that Lean does not prove",
            "code": "\n\n".join(f"-- {d['file']}:{d['start_line']}\n{stmt_of(d)}" for d in cond),
        },
    }


def add_assembly_edges(items: list[dict], lean_children: list[list[int]]) -> None:
    """Make the assembly-level declarations the first children of the equal-mass theorem."""
    by_name = {d["name"]: i for i, d in enumerate(items)}
    missing = [nm for nm in [EQUAL_MASS_ROOT] + EQUAL_MASS_ASSEMBLY if nm not in by_name]
    if missing:
        raise SystemExit(f"assembly declarations not found in the parsed modules: {missing}")
    r = by_name[EQUAL_MASS_ROOT]
    first = [by_name[nm] for nm in EQUAL_MASS_ASSEMBLY]
    lean_children[r] = first + [c for c in lean_children[r] if c not in first]


def build_lean_only_dag(items: list[dict], lean_children: list[list[int]], meta: dict) -> dict:
    """Lean DAG: root module `Saari`, then the equal-mass theorem and the top-level theorems
    of the supporting modules."""
    by_name = {d["name"]: i for i, d in enumerate(items)}
    top_theorems = [
        EQUAL_MASS_ROOT,
        "saari_planar_four_body_global_of_positive_dim",
        "saari_uniform_jet_cutoff_of_binyamini17",
        "saari_collinear_global",
        "sqDistZariskiDim_le_zero_imp_constant_distances",
        "relativeEquilibrium_of_constant_distances",
        "seven_point_divisor_forces_equal_masses",
        "constant_inertia_through_square_is_relative_equilibrium",
        "equal_mass_curve_r4_contradiction_from_indices",
        "planarGram_square_obstruction",
    ]
    root_kids = [by_name[t] + 1 for t in top_theorems if t in by_name]

    root_src = (ROOT / "lean" / "Saari.lean").read_text(encoding="utf-8").splitlines()
    n_imports = 0
    while n_imports < len(root_src) and root_src[n_imports].startswith("import "):
        n_imports += 1

    nodes_out: list[dict] = [{
        "id": "lean:root",
        "name": "Saari",
        "prop": (
            "Root module: saari_planar_four_equal_mass : SaariPlanarFourEqualMass (no hypothesis); "
            "all-masses statements are conditional reductions"
        ),
        "doc": (
            f"Root module lean/Saari.lean of the Lean 4.35.0 library ({fmt_int(meta['suite_lines'])} lines in "
            f"{fmt_int(meta['suite_modules'])} modules, counted as in lean/README.md). Its headline theorem "
            "Saari.saari_planar_four_equal_mass (first child) is proved with no hypothesis. The all-masses "
            "theorems of Saari/Spine.lean shown next to it are reductions that take a hypothesis structure as "
            "an argument; no claim about unequal masses is proved in Lean. This DAG shows the "
            f"{fmt_int(meta['parsed_decls'])} declarations of {fmt_int(meta['parsed_modules'])} modules "
            f"({fmt_int(meta['parsed_lines'])} lines: the nine supporting modules and the assembly, shared-base "
            f"and interface modules of the equal-mass proof) and {fmt_int(meta['group_nodes'])} summary nodes for "
            f"the remaining {fmt_int(meta['group_modules'])} modules ({fmt_int(meta['group_lines'])} lines) of the "
            "certificate directories, whose sources are not embedded here."
        ),
        "engine": "lean",
        "decl_kind": "module",
        "file": "lean/Saari.lean",
        "start_line": 1,
        "end_line": len(root_src),
        "lines": len(root_src),
        "stmt_lines": n_imports,
        "aux": False,
        "children": list(root_kids),
    }]

    for i, d in enumerate(items):
        nodes_out.append(lean_item_node(d, [c + 1 for c in lean_children[i]]))

    # Declarations not reachable from the top-level theorems are marked auxiliary and attached
    # to the root.
    reached = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in nodes_out[u]["children"]:
            if v not in reached:
                reached.add(v)
                q.append(v)

    for idx in range(1, len(nodes_out)):
        if idx not in reached:
            nodes_out[idx]["aux"] = True
            nodes_out[0]["children"].append(idx)
            q.append(idx)
            reached.add(idx)
            while q:
                u = q.popleft()
                for v in nodes_out[u]["children"]:
                    if v not in reached:
                        reached.add(v)
                        q.append(v)

    return {"root": 0, "nodes": nodes_out}


def reanchor_tex_nodes(raw_nodes: list[dict], tex_lines: list[str]) -> dict[str, tuple[int, int]]:
    """Current (start_line, end_line) in manuscript/main.tex of the tex nodes of
    proof_graph.json, found by their labels and section headers (same block rule as
    animations/extract_proof_graph.py). Nodes whose header is no longer in main.tex are
    absent from the result."""
    header_re = re.compile(r"^\\(section|subsection|paragraph)\*?\{([^}]*)\}")
    label_re = re.compile(r"\\label\{([^}]+)\}")

    def clean_title(raw: str) -> str:
        s = re.sub(r"\$([^$]*)\$", r"\1", raw)
        s = re.sub(r"\\[a-zA-Z]+\{([^}]*)\}", r"\1", s)
        s = s.replace("\\", "").replace("{", "").replace("}", "")
        return " ".join(s.split()).strip()

    blocks: list[dict] = []
    cur = None
    for idx, line in enumerate(tex_lines, start=1):
        m = header_re.match(line.strip())
        if m:
            if cur is not None:
                cur["end"] = idx - 1
                blocks.append(cur)
            cur = {"kind": f"tex_{m.group(1)}", "title": clean_title(m.group(2)), "start": idx, "labels": []}
        if cur is not None:
            cur["labels"].extend(label_re.findall(line))
    if cur is not None:
        cur["end"] = len(tex_lines)
        blocks.append(cur)

    tex_nodes = sorted(
        (n for n in raw_nodes if n["kind"].startswith("tex_")),
        key=lambda x: (x.get("start_line", 0), x["id"]),
    )
    out: dict[str, tuple[int, int]] = {}
    used_blocks: set[int] = set()
    by_label: dict[str, int] = {}
    for bi, b in enumerate(blocks):
        for lab in b["labels"]:
            by_label.setdefault(lab, bi)
    pending: list[dict] = []
    for n in tex_nodes:
        bi = None
        for lab in n.get("labels") or []:
            cand = by_label.get(lab)
            if cand is not None and cand not in used_blocks and blocks[cand]["kind"] == n["kind"]:
                bi = cand
                break
        if bi is None:
            pending.append(n)
        else:
            used_blocks.add(bi)
            out[n["id"]] = (blocks[bi]["start"], blocks[bi]["end"])
    # Unlabelled (or relabelled) nodes: order-preserving alignment of (kind, title).
    free = [bi for bi in range(len(blocks)) if bi not in used_blocks]
    a = [(n["kind"], n["title"]) for n in pending]
    b_keys = [(blocks[bi]["kind"], blocks[bi]["title"]) for bi in free]
    sm = difflib.SequenceMatcher(a=a, b=b_keys, autojunk=False)
    for blk in sm.get_matching_blocks():
        for k in range(blk.size):
            bi = free[blk.b + k]
            out[pending[blk.a + k]["id"]] = (blocks[bi]["start"], blocks[bi]["end"])
    return out


def clean_tex_node(lines: list[str], start: int, end: int, snake_name: str, title: str, file_label: str) -> tuple[str, str, str]:
    """Return (one_line_prop, statement_block, raw_source_excerpt)."""
    chunk = lines[max(0, start - 1) : min(len(lines), end)]
    raw_excerpt = "\n".join(ln[:140] for ln in chunk[:42])

    cleaned: list[str] = []
    for ln in chunk[:24]:
        s = ln.strip()
        if not s or s.startswith("%") or s.startswith("\\label"):
            continue
        s = re.sub(r"^\\(?:section|subsection|paragraph)\*?\{[^}]*\}\s*", "", s)
        s = re.sub(r"\\(?:begin|end)\{(?:theorem|lemma|proposition|corollary|remark|proof|align\*?|equation\*?|itemize|enumerate)\}(?:\[[^\]]*\])?", "", s)
        s = re.sub(r"\\item\b", "•", s)
        s = latex_to_unicode(s)
        if s:
            cleaned.append(s)
        if sum(len(x) for x in cleaned) > 300:
            break

    prose_body = " ".join(cleaned) if cleaned else latex_to_unicode(title)
    prop_line = trim_words(prose_body, 128)

    clean_title = latex_to_unicode(title)
    wrapped_lines: list[str] = []
    words = trim_words(prose_body, 320).split()
    cur = "    "
    for w in words:
        if len(cur) + len(w) + 1 > 78:
            wrapped_lines.append(cur.rstrip())
            cur = "    " + w + " "
        else:
            cur += w + " "
    if cur.strip():
        wrapped_lines.append(cur.rstrip())

    stmt_block = (
        f"-- {file_label} (L{start}–L{end}) · {clean_title}\n"
        f"lemma {snake_name} :\n" + "\n".join(wrapped_lines)
    )
    return prop_line, stmt_block, raw_excerpt


def build_unified_blueprint_dag(decls: list[dict], lean_children: list[list[int]], meta: dict) -> dict:
    """Build the 8-pillar unified DAG (Lean 4 + Manuscript + CAS). `decls` holds the parsed
    declarations followed by the certificate-group items."""
    g = json.load(open(GRAPH_JSON, encoding="utf-8"))
    tex_lines = TEX_FILE.read_text(encoding="utf-8", errors="replace").splitlines()
    tex_anchor = reanchor_tex_nodes(g["nodes"], tex_lines)

    arb_files: set[str] = set()
    py_info: dict[str, tuple[str, str]] = {}
    for p in (ROOT / "verification").glob("*.py"):
        txt = p.read_text(encoding="utf-8", errors="ignore")
        if "flint" in txt or "arb" in txt or "acb" in txt:
            arb_files.add(p.name)
        m = re.match(r'^\s*"""([\s\S]*?)"""', txt)
        doc = " ".join(m.group(1).strip().split()) if m else f"Exact verification script {p.name}"
        excerpt = "\n".join(
            (ln[:150] + (" …" if len(ln) > 150 else "")) for ln in txt.splitlines()[:45]
        )
        py_info[p.name] = (doc, excerpt)

    sing_info: dict[str, str] = {}
    for p in (ROOT / "verification" / "audit").rglob("*.sing"):
        rel = p.relative_to(ROOT / "verification").as_posix()
        txt = p.read_text(encoding="utf-8", errors="ignore")
        sing_info[rel] = "\n".join(
            (ln[:150] + (" …" if len(ln) > 150 else "")) for ln in txt.splitlines()[:40]
        )

    used_names: set[str] = {
        "saari_planar_four_body",
        "mechanics_and_zariski_trap",
        "dim_zero_distance_rigidity",
        "no_dim_three_orbit_threefold",
        "no_dim_two_orbit_surface",
        "no_dim_one_equal_mass_curve",
        "no_dim_one_symmetric_mass_strata",
        "no_dim_one_distinct_and_near_equal_masses",
        "global_gluing_and_uniform_jet_cutoff",
    }
    for d in decls:
        used_names.add(d["name"])

    # Index 0: Root theorem; Indices 1..8: The 8 architectural pillars (matching Weil's 8 top-level pillars!)
    PILLARS = [
        (
            "mechanics_and_zariski_trap",
            "∀ m q v, IsNewtonianSolution G m q v a b → HasConstantMomentOfInertia m q a b → sqDistZariskiDim 4 q a b ≤ 3",
            "Analytical mechanics, Galilean & unit-G reductions, Lagrange–Jacobi 2T = U = U₀ > 0, Sundman inequality J ≤ K, planar 3×3 Cayley–Menger Gram ideal, and the order-59 jet rank bound dim_ℂ Z ≤ 3. Lean counterpart for four equal masses: equal_mass_sqDistZariskiDim_le_three (lean/Saari/EqualMassDimBound.lean).",
            "lean/Saari/Conservation.lean + manuscript/main.tex",
        ),
        (
            "dim_zero_distance_rigidity",
            "∀ (n : ℕ), 2 ≤ n → sqDistZariskiDim n q a b ≤ 0 → IsRelativeEquilibrium m q v a b",
            "Blueprint pillar whose content is proved in Lean for all n ≥ 2 (sqDistZariskiDim_le_zero_imp_constant_distances, relativeEquilibrium_of_constant_distances; see the child nodes): Hilbert's Nullstellensatz + Noetherian minimal primes + connectedness of (a,b) force constant mutual distances r_ij(t) ≡ r_ij, locking inner products via weighted Lagrange identities and saturating J = K.",
            "lean/Saari/DimensionZero.lean + lean/Saari/Spine.lean",
        ),
        (
            "no_dim_three_orbit_threefold",
            "∀ Z ⊆ ℂ⁶, IsFourBodyConstantInertiaVariety m Z → ¬ (dim_ℂ Z = 3)",
            "Dimension d = 3 exclusion: Klein-four odd-cubic planar Gram square law forces smooth conic sections on signed-potential fibers, transporting branches to an adjacent binary collision r_ij = 0 where singular Newton forces fail. Lean counterpart, for four equal masses only: equal_mass_no_dim_three (lean/Saari/EqualMassDimThree.lean), verified in Lean.",
            "lean/Saari/AlgebraicPillars.lean + manuscript/main.tex §no-dimension-three",
        ),
        (
            "no_dim_two_orbit_surface",
            "∀ S ⊆ ℂ⁶, IsFourBodyConstantInertiaSurface m S → m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3 ∧ False",
            "Dimension d = 2 exclusion: Hamiltonian radical vanishing makes S symplectically isotropic; connectedness of the (1,1) pairing divisor on the 14-vertex circular double cover forces equal masses (proved in Lean 4), where double-pair Puiseux series fail. Lean counterpart, for four equal masses only: equal_mass_no_dim_two (lean/Saari/EqualMassDimTwo.lean), verified in Lean.",
            "lean/Saari/AlgebraicPillars.lean + manuscript/main.tex §no-equal-mass-orbit-surface",
        ),
        (
            "no_dim_one_equal_mass_curve",
            "∀ C ⊆ ℂ⁶, EqualMasses m → IsFourBodyConstantInertiaCurve m C → False",
            "Dimension d = 1 equal-mass exclusion: physical bound K = I U² ≥ 54, square trajectory rigidity, complex q = 0 finite-triangle root exclusion, char-0 CRT resultants over ℚ(φ) and ℚ[A]/(P), and the all-degree coincident-center 4th-order r₄ sign contradiction. Lean counterpart: equal_mass_no_dim_one (lean/Saari/EqualMassDimOne/Interface/NoDimOne.lean), verified in Lean by a different route (Laurent models and exact march certificates).",
            "lean/Saari/AlgebraicPillars.lean + manuscript/main.tex §§equal-mass-curves",
        ),
        (
            "no_dim_one_symmetric_mass_strata",
            "∀ C ⊆ ℂ⁶, (DoubledMasses m ∨ EqualIndexMasses m ∨ TripleMasses m) → ¬ IsOrbitCurve m C",
            "Dimension d = 1 pole combinatorics, partially fixed distance curves, and symmetric unequal-mass strata (2+2 doubled, equal-index cycle, and 3+1 triple masses) closed via matched-binary Laurent series and 12 committed Singular Gröbner eliminations.",
            "manuscript/main.tex + verification/audit/*.sing",
        ),
        (
            "no_dim_one_distinct_and_near_equal_masses",
            "∀ C ⊆ ℂ⁶, GenericOrSingleRepeatedMasses m → ¬ IsFourBodyConstantInertiaCurve m C",
            "Dimension d = 1 generic distinct masses, single-repeated (a,a,b,c) strata, and the 256-box near-equal unequal-index neighborhood certified via three-partition J = U L² tie reduction, ArbJet1 monotonicity, and 160-bit FLINT Arb Krawczyk enclosures.",
            "manuscript/main.tex + verification/*_tie_*.py",
        ),
        (
            "global_gluing_and_uniform_jet_cutoff",
            "SaariConjecturePlanarGlobal 4 ∧ (∃ N_star : ℕ, IsUniformInertiaJetOrder 4 N_star ∧ 14 ≤ N_star ∧ N_star ≤ 2^18 * 81^17)",
            "Global t ∈ ℝ interval gluing (locking a single ω ≠ 0 and linear COM drift in Lean 4) together with polynomial-flow Noetherian multiplicity N ≤ 2^18 · 81^17 and the 160-bit Arb Krawczyk order-13 non-equilibrium witness proving N_* ≥ 14. The four-equal-mass theorem is assembled in Lean with no hypothesis: saari_planar_four_equal_mass (lean/Saari/EqualMassTheorem.lean).",
            "lean/Saari/Spine.lean + verification/inertia_jet_witness.py",
        ),
    ]

    root_stmt = (
        "theorem saari_planar_four_body\n"
        "    (G : ℝ) (m : Fin 4 → ℝ) (q v : ℝ → Fin 4 → Plane)\n"
        "    (hSol : IsNewtonianSolutionGlobal G m q v)\n"
        "    (hI : HasConstantMomentOfInertiaGlobal m q) :\n"
        "    IsRelativeEquilibriumGlobal m q v"
    )
    root_code = (
        root_stmt + " := by\n"
        "  -- Blueprint sketch of the manuscript argument for all positive masses (not a Lean proof).\n"
        "  -- In Lean, only the four-equal-mass case is proved with no hypothesis: saari_planar_four_equal_mass.\n"
        "  have h_trap := mechanics_and_zariski_trap G m q v hSol hI\n"
        "  have h_d3   := no_dim_three_orbit_threefold m q v h_trap\n"
        "  have h_d2   := no_dim_two_orbit_surface m q v h_trap\n"
        "  have h_d1a  := no_dim_one_equal_mass_curve m q v h_trap\n"
        "  have h_d1b  := no_dim_one_symmetric_mass_strata m q v h_trap\n"
        "  have h_d1c  := no_dim_one_distinct_and_near_equal_masses m q v h_trap\n"
        "  have h_d0   := dim_zero_distance_rigidity 4 q v h_d3 h_d2 h_d1a h_d1b h_d1c\n"
        "  exact (global_gluing_and_uniform_jet_cutoff G m q v hSol hI h_d0).1"
    )

    spine_decls = [d for d in decls if d["name"] in (
        "saari_planar_four_body_of_stratified_closure",
        "saari_planar_four_body_global_of_stratified_closure",
    )]
    if not spine_decls:
        raise SystemExit("saari_planar_four_body_of_stratified_closure not found in lean/Saari/Spine.lean")
    nodes_out: list[dict] = [{
        "id": "blueprint:root",
        "name": "saari_planar_four_body",
        "prop": "∀ (G : ℝ) (m : Fin 4 → ℝ) (q v : ℝ → Fin 4 → Plane), IsNewtonianSolutionGlobal G m q v → HasConstantMomentOfInertiaGlobal m q → IsRelativeEquilibriumGlobal m q v",
        "doc": "Main Theorem (Saari's Conjecture for Four Planar Bodies, All Positive Masses): Every global collision-free planar 4-body Newtonian solution with constant polar moment of inertia rotates rigidly as a uniform SO(2) relative equilibrium, with uniform single-instant derivative cutoff 14 ≤ N_* ≤ 2^18 · 81^17. Status: manuscript statement. In Lean, the four-equal-mass case is proved with no hypothesis (Saari.saari_planar_four_equal_mass, lean/Saari/EqualMassTheorem.lean); for arbitrary masses Lean contains only reductions conditional on hypothesis structures (saari_planar_four_body_of_stratified_closure, lean/Saari/Spine.lean).",
        "engine": "spine",
        "decl_kind": "theorem",
        "file": spine_decls[0]["file"],
        "start_line": min(d["start_line"] for d in spine_decls),
        "end_line": max(d["end_line"] for d in spine_decls),
        "lines": len(root_code.splitlines()),
        "pillar": 0,
        "statement": root_stmt,
        "code": root_code,
        "aux": False,
        "children": [1, 2, 3, 4, 5, 6, 7, 8],
    }]

    for idx_p, (pname, pprop, pdoc, pfile) in enumerate(PILLARS, start=1):
        pstmt = f"theorem {pname} :\n    {pprop}"
        nodes_out.append({
            "id": f"pillar:{pname}",
            "name": pname,
            "prop": pprop,
            "doc": pdoc,
            # Pillars are blueprint nodes, not Lean declarations; their Lean children carry the Lean tag.
            "engine": "spine",
            "decl_kind": "pillar",
            "file": pfile,
            "start_line": 1,
            "end_line": 24,
            "lines": 24,
            "pillar": idx_p,
            "statement": pstmt,
            "code": pstmt + " := by\n  -- Top-level proof pillar: see child lemmas below",
            "aux": False,
            "children": [],
        })

    # Add the Lean declarations and certificate groups starting at offset 9
    lean_offset = len(nodes_out)
    lean_by_name: dict[str, int] = {}
    for i, d in enumerate(decls):
        nid = lean_offset + i
        lean_by_name.setdefault(d["name"], nid)
        if d["decl_kind"] == "group":
            pil_l = d["pillar"]
        else:
            pil_l = MODULE_PILLAR.get(d["file"], 1)
            if d["file"] in SUPPORT_FILES:
                if "planarGram_square" in d["name"] or "SignedElem" in d["name"] or "kleinFour" in d["name"]:
                    pil_l = 3
                elif "seven_point" in d["name"] or "skewSymmetric_2D" in d["name"] or "MultiEdge" in d["name"] or "SheetVertex" in d["name"] or "mOrthogonal" in d["name"]:
                    pil_l = 4
                elif "planarGramMvPoly" in d["name"] or "lagrangeInertiaMvPoly" in d["name"]:
                    pil_l = 1
                elif "sqDistZariskiDim_le_zero" in d["name"] or "saari_dimension_zero" in d["name"]:
                    pil_l = 2
            elif d["name"] in ("EqualMassExclusions", "EqualMassExclusions.toEqualMassPositiveDimClosure") or "_of_exclusions" in d["name"]:
                pil_l = 8
        node = lean_item_node(d, [lean_offset + c for c in lean_children[i]])
        node["pillar"] = pil_l
        nodes_out.append(node)

    # Add manuscript & CAS nodes from proof_graph.json (excluding sec:proof-of-main-theorem which is represented by root,
    # or keeping its outgoing edges to route core reachability!)
    raw_nodes = g["nodes"]
    raw_edges = g["edges"]
    root_ms_id = g["meta"]["root_node"]

    ordered_ms = [n for n in sorted(raw_nodes, key=lambda x: (x.get("start_line", 99999), x["id"])) if n["id"] != root_ms_id]
    ms_offset = len(nodes_out)
    ms_id_to_node_idx: dict[str, int] = {}

    for i, n in enumerate(ordered_ms):
        ms_id_to_node_idx[n["id"]] = ms_offset + i

    # Determine which manuscript/CAS nodes are directly reachable from sec:proof-of-main-theorem in proof_graph.json
    ms_adj_raw: dict[str, list[str]] = defaultdict(list)
    for e in raw_edges:
        ms_adj_raw[e["source"]].append(e["target"])

    core_ms_ids: set[str] = set()
    q_ms = deque(ms_adj_raw.get(root_ms_id, []))
    for x in q_ms:
        core_ms_ids.add(x)
    while q_ms:
        u = q_ms.popleft()
        for v in ms_adj_raw.get(u, []):
            if v != root_ms_id and v not in core_ms_ids:
                core_ms_ids.add(v)
                q_ms.append(v)

    # Classify each manuscript tex_* node into one of the 8 pillars (1..8) by its position in manuscript/main.tex,
    # then inherit pillar for Python / Singular verifiers from the manuscript sections that invoke them!
    # The strata are intervals of main.tex delimited by section headers. Each boundary is the
    # first header of a stratum, named by its label or by (kind, title), so that the
    # classification follows the manuscript when lines are inserted.
    PILLAR_ANCHORS = {
        "cutoff_intro": ("tex_paragraph", "Corollary. A uniform derivative test."),
        "square": "sec:square",
        "rect68": ("tex_section", "Exclusion at a rectangle with sides 6 and 8"),
        "equal_central": "sec:equal-central",
        "adjacent_boundary": "sec:higher-dimensional-adjacent-boundary",
        "bounded_infinity_surface": "sec:no-single-bounded-infinity-surface",
        "dim_three": "sec:no-dimension-three",
        "unequal_degree_bound": "sec:unequal-curve-degree-bound",
        "degree_sixteen_surface": "sec:no-degree-sixteen-surface",
        "count_poles": "sec:count-poles-infinity",
        "unequal_index_degree": "sec:unequal-index-degree",
        "repeated_poles": "sec:repeated-complementary-poles",
        "extremal_infinity": "sec:extremal-infinity-zero-orders",
        "isolated_binary": "sec:isolated-binary",
        "gram_flow": "sec:gram-flow",
    }
    A: dict[str, int] = {}
    for aname, akey in PILLAR_ANCHORS.items():
        if isinstance(akey, str):
            hits = [n for n in raw_nodes if n["id"] == akey]
        else:
            hits = [n for n in raw_nodes if n["kind"] == akey[0] and n["title"] == akey[1]]
        if len(hits) != 1:
            raise SystemExit(f"pillar anchor {akey!r}: {len(hits)} matching nodes in proof_graph.json")
        A[aname] = hits[0]["start_line"]

    def classify_tex_pillar(n: dict) -> int:
        s = n.get("start_line", 0)
        nid = n["id"]
        if "jet" in nid or "inertia-order" in nid or "witness" in nid or s >= A["gram_flow"] or (A["cutoff_intro"] <= s < A["square"]):
            return 8
        if (A["adjacent_boundary"] <= s < A["bounded_infinity_surface"]) or (A["dim_three"] <= s < A["unequal_degree_bound"]) or "dimension-three" in nid:
            return 3
        if A["adjacent_boundary"] <= s < A["degree_sixteen_surface"]:
            return 4
        if (A["count_poles"] <= s < A["unequal_index_degree"]) or (A["extremal_infinity"] <= s < A["isolated_binary"]):
            return 6
        if (A["unequal_index_degree"] <= s < A["repeated_poles"]) or (A["isolated_binary"] <= s < A["gram_flow"]):
            return 7
        if (A["degree_sixteen_surface"] <= s < A["count_poles"]) or (A["repeated_poles"] <= s < A["extremal_infinity"]) or (A["rect68"] <= s < A["equal_central"]):
            return 5
        return 1

    tex_pil_by_id: dict[str, int] = {}
    for n in ordered_ms:
        if n["kind"].startswith("tex_"):
            tex_pil_by_id[n["id"]] = classify_tex_pillar(n)

    # Reverse adjacency from tex_* callers to python/singular targets
    caller_pillars: dict[str, list[int]] = defaultdict(list)
    for e in raw_edges:
        src, tgt = e["source"], e["target"]
        if src in tex_pil_by_id:
            caller_pillars[tgt].append(tex_pil_by_id[src])

    def classify_ms_pillar(n: dict) -> int:
        nid = n["id"]
        if nid in tex_pil_by_id:
            return tex_pil_by_id[nid]
        if caller_pillars.get(nid):
            # Most frequent caller pillar
            cnts = defaultdict(int)
            for p in caller_pillars[nid]:
                cnts[p] += 1
            return max(cnts.items(), key=lambda kv: kv[1])[0]
        low = nid.lower()
        if any(w in low for w in ("jet", "witness", "inertia_order")):
            return 8
        if any(w in low for w in ("dimension_three", "gram", "conic", "signed_potential")):
            return 3
        if any(w in low for w in ("surface", "isotropic", "divisor", "puiseux")):
            return 4
        if any(w in low for w in ("doubled", "triple", "equal_index", "pole", "disjoint", "mixed_infinity")):
            return 6
        if any(w in low for w in ("tie", "near_equal", "single_repeated", "distinct", "unequal")):
            return 7
        if any(w in low for w in ("equal_mass", "triangle", "rectangle", "rhombus", "degree", "mu1", "coincident")):
            return 5
        return 1

    ms_pillar_of: dict[int, int] = {}
    for i, n in enumerate(ordered_ms):
        node_idx = ms_offset + i
        kind = n["kind"]
        nid = n["id"]
        s_line = n.get("start_line", 1)
        e_line = n.get("end_line", s_line + max(1, n.get("line_count", 1)))
        l_cnt = n.get("line_count", max(1, e_line - s_line + 1))
        if kind.startswith("tex_"):
            # Line numbers of proof_graph.json may be stale: use the current position of the header.
            if nid in tex_anchor:
                s_line, e_line = tex_anchor[nid]
                l_cnt = e_line - s_line + 1
            else:
                s_line = e_line = 0
        snake = make_snake_name(nid, n["title"], kind, used_names)
        pil = classify_ms_pillar(n)
        ms_pillar_of[node_idx] = pil

        if kind.startswith("tex_"):
            if s_line:
                prop_line, stmt_block, code_body = clean_tex_node(
                    tex_lines, s_line, e_line, snake, n["title"], n.get("file", "manuscript/main.tex")
                )
            else:
                clean_t = latex_to_unicode(n["title"])
                prop_line = trim_words(clean_t, 128)
                stmt_block = (
                    f"-- {n.get('file', 'manuscript/main.tex')} · {clean_t}\n"
                    f"-- (this heading of animations/proof_graph.json is not in the current main.tex)\n"
                    f"lemma {snake} :\n    {clean_t}"
                )
                code_body = ""
            eng = "spine" if n.get("tier") == "spine" else "tex"
            doc_str = latex_to_unicode(n["title"])
        elif kind == "python":
            fname = nid.split(":", 1)[-1]
            doc_raw, code_body = py_info.get(fname, (n["title"], f"# {fname}"))
            prop_line = trim_words(doc_raw, 128)
            stmt_block = f"-- verification/{fname} ({l_cnt} lines)\ncertificate {snake} :\n    {trim_words(doc_raw, 260)}"
            eng = "arb" if fname in arb_files else "py"
            doc_str = trim_words(doc_raw, 280)
        else:
            rel = nid.split(":", 1)[-1]
            code_body = sing_info.get(rel, f"// verification/{rel}")
            prop_line = f"Exact Singular Gröbner / ideal elimination certificate ({rel})"
            stmt_block = f"-- verification/{rel} ({l_cnt} lines)\ncertificate {snake} :\n    Committed Singular characteristic-zero ideal elimination ({rel})"
            eng = "sing"
            doc_str = prop_line

        kids_idx = []
        seen_k: set[int] = set()
        for tgt in ms_adj_raw.get(nid, []):
            t_idx = ms_id_to_node_idx.get(tgt)
            if t_idx is not None and t_idx != node_idx and t_idx not in seen_k:
                seen_k.add(t_idx)
                kids_idx.append(t_idx)

        nodes_out.append({
            "id": nid,
            "name": snake,
            "prop": prop_line,
            "doc": doc_str,
            "engine": eng,
            "decl_kind": kind.replace("tex_", ""),
            "file": n.get("file", ""),
            "start_line": s_line,
            "end_line": e_line,
            "lines": l_cnt,
            "pillar": pil,
            "statement": stmt_block,
            "body": code_body,
            "aux": nid not in core_ms_ids,
            "children": kids_idx,
        })

    # Attach flagship Lean 4 declarations to their respective architectural pillars (1..8)
    PILLAR_LEAN_ROOTS = {
        1: [
            "equal_mass_sqDistZariskiDim_le_three",
            "constant_inertia_virial_and_bounds",
            "relativeEquilibrium_of_J_eq_K",
            "planarGramMvPoly_mem_vanishingIdeal",
            "lagrangeInertiaMvPoly_mem_vanishingIdeal",
            "sqDistZariskiDim_bounds",
            "unit_gravity_reduction",
            "center_of_mass_reduction",
        ],
        2: [
            "sqDistZariskiDim_le_zero_imp_constant_distances",
            "relativeEquilibrium_of_constant_distances",
            "saari_collinear_global",
        ],
        3: [
            "equal_mass_no_dim_three",
            "planarGram_square_obstruction",
        ],
        4: [
            "equal_mass_no_dim_two",
            "seven_point_divisor_forces_equal_masses",
            "skewSymmetric_2D_eq_zero_of_kernel",
        ],
        5: [
            "equal_mass_no_dim_one",
            "constant_inertia_through_square_is_relative_equilibrium",
            "equal_mass_K_ge_54",
            "finite_triangle_cubic_root_exclusion_complex",
            "equal_mass_curve_r4_contradiction_from_indices",
        ],
        6: [],
        7: [],
        8: [
            EQUAL_MASS_ROOT,
            "saari_planar_four_body_global_of_positive_dim",
            "saari_planar_four_equal_mass_global_of_positive_dim",
            "saari_uniform_jet_cutoff_of_binyamini17",
            "saari_uniform_jet_cutoff_of_positive_dim",
            "newtonian_lifts_to_jetFlow17",
            "saariConjecturePlanar_imp_global",
        ],
    }
    for pil, lnames in PILLAR_LEAN_ROOTS.items():
        for ln in lnames:
            if ln not in lean_by_name:
                raise SystemExit(f"flagship declaration {ln} not found in the parsed Lean modules")
            nodes_out[pil]["children"].append(lean_by_name[ln])

    # Attach root's direct manuscript children from sec:proof-of-main-theorem to their respective pillars!
    for tgt in ms_adj_raw.get(root_ms_id, []):
        t_idx = ms_id_to_node_idx.get(tgt)
        if t_idx is not None:
            pil = ms_pillar_of[t_idx]
            if t_idx not in nodes_out[pil]["children"]:
                nodes_out[pil]["children"].append(t_idx)

    # Ensure every core node is ALSO reachable within its own pillar (so same-pillar BFS keeps strata pure!)
    for pil in range(1, 9):
        in_pil_reached: set[int] = {pil}
        qp = deque([pil])
        while qp:
            u = qp.popleft()
            for v in nodes_out[u]["children"]:
                if not nodes_out[v]["aux"] and nodes_out[v]["pillar"] == pil and v not in in_pil_reached:
                    in_pil_reached.add(v)
                    qp.append(v)
        # Attach same-pillar unreached roots (preferring nodes with 0 same-pillar core parents)
        cand_pil = [idx for idx in range(9, len(nodes_out)) if not nodes_out[idx]["aux"] and nodes_out[idx]["pillar"] == pil and idx not in in_pil_reached]
        cand_set = set(cand_pil)
        in_deg_p = {idx: 0 for idx in cand_pil}
        for u in cand_pil:
            for v in nodes_out[u]["children"]:
                if v in cand_set:
                    in_deg_p[v] += 1
        for idx in [x for x in cand_pil if in_deg_p[x] == 0] + cand_pil:
            if idx not in in_pil_reached:
                nodes_out[pil]["children"].append(idx)
                qp.append(idx)
                in_pil_reached.add(idx)
                while qp:
                    u = qp.popleft()
                    for v in nodes_out[u]["children"]:
                        if not nodes_out[v]["aux"] and nodes_out[v]["pillar"] == pil and v not in in_pil_reached:
                            in_pil_reached.add(v)
                            qp.append(v)

    # Similarly ensure every auxiliary node is reachable within its own pillar when showAux=true
    for pil in range(1, 9):
        in_pil_all: set[int] = {pil}
        qp = deque([pil])
        while qp:
            u = qp.popleft()
            for v in nodes_out[u]["children"]:
                if nodes_out[v]["pillar"] == pil and v not in in_pil_all:
                    in_pil_all.add(v)
                    qp.append(v)
        cand_aux = [idx for idx in range(9, len(nodes_out)) if nodes_out[idx]["pillar"] == pil and idx not in in_pil_all]
        cand_set = set(cand_aux)
        in_deg_a = {idx: 0 for idx in cand_aux}
        for u in cand_aux:
            for v in nodes_out[u]["children"]:
                if v in cand_set:
                    in_deg_a[v] += 1
        for idx in [x for x in cand_aux if in_deg_a[x] == 0] + cand_aux:
            if idx not in in_pil_all:
                nodes_out[pil]["children"].append(idx)
                qp.append(idx)
                in_pil_all.add(idx)
                while qp:
                    u = qp.popleft()
                    for v in nodes_out[u]["children"]:
                        if nodes_out[v]["pillar"] == pil and v not in in_pil_all:
                            in_pil_all.add(v)
                            qp.append(v)

    # Generate realistic blueprint tactic sketches on the 8 pillar nodes listing their direct core child lemmas!
    for pil in range(1, 9):
        pnode = nodes_out[pil]
        core_kids = [nodes_out[c] for c in pnode["children"] if not nodes_out[c]["aux"]]
        sketch_lines = [
            pnode["statement"] + " := by",
            f"  -- Pillar {pil}/8 · {len(core_kids)} direct sub-goals ({pnode['file']})",
        ]
        named_kids = [ck for ck in core_kids if ck["decl_kind"] != "group"]
        for j, ck in enumerate(named_kids[:24], start=1):
            sketch_lines.append(f"  have h_{j} := {ck['name']}")
        if len(core_kids) > min(24, len(named_kids)):
            sketch_lines.append(f"  -- ... plus {len(core_kids) - min(24, len(named_kids))} further items in this stratum")
        sketch_lines.append("  exact close_stratum_goal  -- placeholder: this sketch is not Lean code")
        pnode["code"] = "\n".join(sketch_lines)
        pnode["lines"] = len(sketch_lines)

    return {"root": 0, "nodes": nodes_out}


def main() -> None:
    lean_modules, lean_decls = parse_lean_declarations()
    lean_children = compute_lean_callgraph(lean_decls)
    groups = measure_cert_groups(lean_decls, lean_children)
    n_parsed = len(lean_decls)
    items = lean_decls + groups
    add_assembly_edges(items, lean_children)

    suite = measure_suite()
    support_lines = sum(m["lines"] for m in lean_modules if m["file"] in SUPPORT_FILES)
    parsed_lines = sum(m["lines"] for m in lean_modules if m["file"] != "lean/Saari.lean")
    tex_line_count = len(TEX_FILE.read_text(encoding="utf-8", errors="replace").splitlines())
    meta = {
        "suite_modules": suite["modules"],
        "suite_lines": suite["lines"],
        "support_modules": len(SUPPORT_MODULES),
        "support_lines": support_lines,
        "support_decls": sum(1 for d in lean_decls if d["file"] in SUPPORT_FILES),
        "parsed_modules": len(LEAN_MODULES),
        "parsed_lines": parsed_lines,
        "parsed_decls": n_parsed,
        "embedded_files": len(lean_modules),
        "embedded_lines": sum(m["lines"] for m in lean_modules),
        "group_nodes": len(groups),
        "group_modules": sum(g["n_modules"] for g in groups),
        "group_lines": sum(g["lines"] for g in groups),
        "tex_lines": tex_line_count,
    }
    covered = meta["embedded_files"] + meta["group_modules"]
    covered_lines = meta["embedded_lines"] + meta["group_lines"]
    if (covered, covered_lines) != (suite["modules"], suite["lines"]):
        raise SystemExit(
            f"embedded + grouped modules ({covered} modules, {covered_lines} lines) do not cover the "
            f"suite ({suite['modules']} modules, {suite['lines']} lines)"
        )

    lean_dag = build_lean_only_dag(items, lean_children, meta)
    blueprint_dag = build_unified_blueprint_dag(items, lean_children, meta)

    bp = blueprint_dag["nodes"]
    meta.update({
        "lean_dag_nodes": len(lean_dag["nodes"]),
        "lean_dag_core_nodes": sum(1 for n in lean_dag["nodes"] if not n.get("aux")),
        "blueprint_nodes": len(bp),
        "blueprint_core_nodes": sum(1 for n in bp if not n.get("aux")),
        "blueprint_lean_nodes": sum(1 for n in bp if n["engine"] == "lean"),
        "blueprint_manuscript_cas_nodes": sum(1 for n in bp if n["engine"] != "lean" and n["decl_kind"] != "pillar" and n["id"] != "blueprint:root"),
        "blueprint_tex_nodes_not_in_current_tex": sum(1 for n in bp if n["file"].endswith(".tex") and n["start_line"] == 0),
    })

    payload = {
        "meta": meta,
        "lean_hero": build_lean_hero(lean_decls),
        "blueprint_dag": blueprint_dag,
        "lean_dag": lean_dag,
        "lean_modules": lean_modules,
    }

    js = "window.SAARI_OUTLINE_DATA = " + json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + ";\n"
    OUT_JS.write_text(js, encoding="utf-8")
    size_kb = OUT_JS.stat().st_size / 1024.0

    print(f"Wrote {OUT_JS.relative_to(ROOT)} ({size_kb:.1f} KB)")
    for k, v in meta.items():
        print(f"  {k}: {v:,}")
    print("\nCertificate groups (modules / lines / declarations):")
    for gnode in groups:
        print(f"  {gnode['name']}: {gnode['n_modules']} / {gnode['lines']:,} / {gnode['n_decls']:,}")
    print("\nTop-level pillars under saari_planar_four_body:")
    for c in blueprint_dag["nodes"][0]["children"]:
        nd = blueprint_dag["nodes"][c]
        ck = sum(1 for x in nd["children"] if not blueprint_dag["nodes"][x]["aux"])
        print(f"  [{c}] {nd['name']} -> {ck} direct core children | {nd['prop'][:70]}")


if __name__ == "__main__":
    main()
