"""Generate the Lean checks linking a stored Newtonian potential to its archived numerator.

Supply independent6.sing, the integer scale and angle, the potential order (2–5)
and the Lean module directory. The slope stays symbolic. The output contains
the potential and archived numerator, plus the separate sum, product and
archive checks. For order two this also writes the underlying four-row replay
table. Higher orders read the extended replay table from the HighData module.
"""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_triangle_independent_jet_checkpoints as jets
from generate_triangle_quadratic_jet_replay import read_jet


def archived_numerator(source, scale, angle, order):
    prefix = f"poly f{order}="
    line, = (line for line in source.read_text().splitlines() if line.startswith(prefix))
    _, coefficients = read_jet(line[len(prefix):].removesuffix(";"), 2 if order <= 3 else 4)
    entries = {}
    for w, scale_terms in enumerate(reversed(coefficients)):
        for h, slope_terms in enumerate(scale_terms):
            factor = angle**w * scale ** (h + order % 2)
            for q_degree, shape_terms in enumerate(slope_terms):
                for shape_degree, value in enumerate(shape_terms):
                    index = q_degree, shape_degree
                    entries[index] = entries.get(index, 0) + int(value) * factor
    return jets.ChartFraction(jets.R.from_dict(entries))


def clearing_multiplier(order):
    q = jets.ChartFraction(jets.q)
    ratio = q**2 - jets.chart.factors[1]
    factors = [q, q - 1, q - ratio, *jets.chart.factors[1:]]
    clearing = [1620, 1296, 8164800, 13996800]
    exponents = [
        (1, 1, 0, 4, 6, 6, 1),
        (1, 1, 0, 6, 8, 8, 1),
        (2, 2, 2, 8, 11, 11, 2),
        (2, 2, 2, 10, 13, 13, 2),
    ]
    result = jets.ChartFraction.coerce(clearing[order - 2])
    for factor, exponent in zip(factors, exponents[order - 2]):
        result *= factor**exponent
    return result


def write_if_changed(path, text):
    if path.is_file() and path.read_text() == text:
        return
    with TemporaryDirectory(dir=path.parent) as tmp:
        output = Path(tmp) / path.name
        output.write_text(text)
        output.replace(path)


def generate(source, scale, angle, order, directory):
    tag = f"FiniteTriangleIndependentScale{scale}Angle{angle}Jet"
    archive = archived_numerator(source, scale, angle, order)
    with TemporaryDirectory() as tmp:
        output = Path(tmp) / "replay.lean"
        inner, exterior = jets.write_table(scale, angle, order + 1, output)
        if order == 2:
            write_if_changed(directory / f"{tag}Data.lean", output.read_text())
    potential = sum((r[order + 1] for r in inner), jets.chart.zero)
    potential += sum((e[order] for e in exterior), jets.chart.zero)
    if clearing_multiplier(order) * potential * scale**(order + 1) != archive:
        raise ArithmeticError(f"Physical and archived order {order} disagree at ({scale}, {angle})")

    name = tag + f"Potential{order}"
    table = "table" if order == 2 else "highTable"
    table_module = tag + ("Data" if order == 2 else "HighData")
    data_input = table_module if order == 2 else "FiniteTriangleIndependentCheckpointData"
    namespace = f"SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{scale}Angle{angle}"
    header = (f"namespace {namespace}\nopen TriangleJetCoefficients\nnoncomputable section\n"
              "set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n")
    end = f"\nend\nend {namespace}\n"
    definitions = [
        f"import SaariVerification.{data_input}",
        header,
        f"def densePotential{order} : Frac := " + jets.lean_value(potential),
        f"def denseArchive{order} : Frac := " + jets.lean_value(archive),
    ]
    write_if_changed(directory / f"{name}Data.lean", "\n\n".join(definitions) + end)
    base = (f"import SaariVerification.{name}Data\n"
            "import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck\n")
    s = scale - 1
    parts = [
        ("Sum", f"(ofReplayTable {table}).potentialCoeff {order}", f"densePotential{order}",
         f"import SaariVerification.{table_module}\n" if order > 2 else ""),
        ("Archive", f"compactRhs {order - 2} {s} {angle}", f"denseArchive{order}",
         "import SaariVerification.FiniteTriangleIndependentCompactArchive\n"),
        ("Product", f"liftSlope denseMultiplier{order} * ((rational (({s} : ℚ)+1))^{order+1} * densePotential{order})",
         f"denseArchive{order}", f"import SaariVerification.FiniteTriangleIndependentMultiplier{order}Check\n"),
    ]
    for suffix, left, right, imports in parts:
        claim = (f"theorem potential{order}_{suffix} : {left} = {right} := by\n"
                 "  apply eq_of_equalWithDen denseDen denseDen_eq\n  decide +kernel\n")
        write_if_changed(directory / f"{name}{suffix}.lean", base + imports + "\n" + header + "\n" + claim + end)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Path to the archived independent6.sing")
    parser.add_argument("scale", type=int, choices=range(1, 8))
    parser.add_argument("angle", type=int, choices=range(7))
    parser.add_argument("order", type=int, choices=range(2, 6))
    parser.add_argument("directory", type=Path, help="Directory for the generated Lean modules")
    args = parser.parse_args()
    generate(args.source, args.scale, args.angle, args.order, args.directory)
