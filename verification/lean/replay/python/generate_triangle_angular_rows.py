"""Export exact angular eliminants in ascending (scale, slope, shape) order to Lean.

Input is the six Singular g3/g4/g5 files from finite_triangle_{golden,independent}_audit.
Keep the same integral normalization as the scale replay. Each generated slope
row is checked against the existing determinant input, including any degree
drop at the selected residue. The independent variable in each integer list
is the profile root. These certificates do not derive the inputs from jets.
"""

import argparse
from collections import defaultdict
from pathlib import Path

from finite_triangle_golden_audit import read_eliminant
from finite_triangle_independent_audit import integer_lift


def integer_rows(profile, path):
    if profile == "golden":
        return [
            [[int(column[q]) for column in row] for q in range(1 + max(p.degree() for p in row))]
            for row in read_eliminant(path)
        ]
    coefficients = integer_lift(path.read_text(), 12)
    widths = defaultdict(int)
    for _, h, q in coefficients:
        widths[h] = max(widths[h], q + 1)
    return [
        [[coefficients.get((a, h, q), 0) for a in range(12)] for q in range(widths[h])]
        for h in range(len(widths))
    ]


def write_module(out, name, namespace, imports, body):
    imports = "".join(f"import SaariVerification.{item}\n" for item in imports)
    (out / f"{name}.lean").write_text(
        f"{imports}\nnamespace SaariVerification.{namespace}\n\nopen Polynomial BivariateIdentityExpr\n\n"
        f"set_option maxRecDepth 18000\nset_option maxHeartbeats 3500000\n\n{body}\n\n"
        f"end SaariVerification.{namespace}\n"
    )


def write_linear_factor_check(output, profile, j, d):
    prefix = f"FiniteTriangle{profile.capitalize()}ExactAngular"
    mode = "true" if profile == "independent" else "false"
    checks = "\n".join(
        f"  · apply AngularLinearFactor.row_dvd a row{j}_{n} one\n"
        "    cases one <;> decide +kernel"
        for n in range(d + 1)
    )
    body = f"""theorem g{j}_linear_factors {{R : Type*}} [CommRing R] (a : R) (one : Bool) (n : ℕ) (hn : n ≤ {d}) :
    (if one then (X - 1 : R[X]) else X) ^
      triangleAngularBoundaryOrder {mode} (if one then 1 else 0) {j-3} n ∣ (g{j} a).coeff n := by
  rw [g{j}, coeff_polynomialOfCoefficients]
  interval_cases n
{checks}"""
    write_module(output, prefix + f"{j}LinearFactors", prefix,
                 [prefix + str(j), "FiniteTriangleAngularLinearFactors",
                  "FiniteTriangleScaleBoundaryWeights"], body)

    if profile == "golden":
        checks = "\n".join(f"  · exact GoldenAngularShift.row_dvd φ hφ row{j}_{n} _ (by decide +kernel)"
                            for n in range(d + 1))
        body = f"""theorem g{j}_shift_order {{K : Type*}} [Field K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (n : ℕ) (hn : n ≤ {d}) :
    (X - C (φ - 1)) ^ triangleAngularBoundaryOrder false 2 {j-3} n ∣ (g{j} φ).coeff n := by
  rw [g{j}, coeff_polynomialOfCoefficients]
  interval_cases n
{checks}"""
        write_module(output, prefix + f"{j}Shift", prefix,
                     [prefix + str(j), "FiniteTriangleGoldenAngularShift",
                      "FiniteTriangleScaleBoundaryWeights"], body)


def write_golden_quadratic_checks(output, j, degree):
    prefix = "FiniteTriangleGoldenExactAngular"
    stem = f"{prefix}{j}Quadratic"
    imports = []
    for factor in range(3):
        name = f"{stem}{factor + 3}"
        imports.append(name)
        rows = "\n".join(
            f"  · exact GoldenAngularQuadratic.row_dvd φ z hφ {factor} row{j}_{n} _ (by decide +kernel)"
            for n in range(degree + 1)
        )
        body = f"""theorem g{j}_quadratic_{factor + 3} {{K : Type*}} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (n : ℕ) (hn : n ≤ {degree}) :
    finiteTriangleScaleBoundaryFactor (φ-1) z {factor + 3} ^
      triangleAngularBoundaryOrder false {factor + 3} {j-3} n ∣ (g{j} φ).coeff n := by
  rw [g{j}, coeff_polynomialOfCoefficients]
  interval_cases n
{rows}"""
        write_module(output, name, prefix, [prefix + str(j), "FiniteTriangleGoldenAngularQuadratics"], body)

    cases = "\n".join(f"  · exact g{j}_quadratic_{factor} φ z hφ n hn" for factor in (3, 4, 5))
    body = f"""theorem g{j}_quadratic_orders {{K : Type*}} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (i : Fin 3) (n : ℕ) (hn : n ≤ {degree}) :
    let a : Fin 7 := ⟨i.val+3, by omega⟩
    finiteTriangleScaleBoundaryFactor (φ-1) z a ^
      triangleAngularBoundaryOrder false a {j-3} n ∣ (g{j} φ).coeff n := by
  fin_cases i
{cases}"""
    write_module(output, stem + "Orders", prefix, imports, body)


def generate(profile, directory, output):
    output.mkdir(parents=True, exist_ok=True)
    prime, root = (89, 10) if profile == "golden" else (113, 100)
    prefix = f"FiniteTriangle{profile.capitalize()}"
    namespace = prefix + "ExactAngular"
    for j in (3, 4, 5):
        rows = integer_rows(profile, directory / f"{profile}-g{j}.txt")
        d = len(rows) - 1
        expected = 8 if j == 3 else 14
        if d != expected:
            raise ValueError(f"{profile} G{j} has scale degree {d}, expected {expected}")
        replay = prefix + f"ScaleReplay{max(4, j)}"
        pair = f"{replay}.pair{int(j == 3)}"
        stem = namespace + str(j)
        refs = []
        for h, row in enumerate(rows):
            name = f"row{j}_{h}"
            refs.append(name)
            # Keeping every q position allows a coefficient to vanish after specialization.
            if profile == "independent" and j >= 4:
                # Smaller declarations localize elaboration of long signed integers.
                chunks = [row[i:i + 12] for i in range(0, len(row), 12)]
                names = [f"{name}Block{i}" for i in range(len(chunks))]
                defs = [
                    f"private def {n} : List (List ℤ) :=\n  [" + ",\n   ".join(map(str, block)) + "]"
                    for n, block in zip(names, chunks, strict=True)
                ]
                defs.append(f"def {name} : List (List ℤ) :=\n  " + " ++ ".join(names))
                declaration = "\n\n".join(defs)
            else:
                declaration = f"def {name} : List (List ℤ) :=\n  [" + ",\n   ".join(map(str, row)) + "]"
            bound = len(row) - 1
            body = f"""{declaration}

theorem {name}_degree {{R : Type*}} [CommRing R] (a : R) :
    (triangleAngularExactRow a {name}).natDegree ≤ {bound} :=
  triangleAngularExactRow_degree a {name} {bound} (by decide +kernel)

theorem {name}_residue :
    triangleAngularExactRow ({root} : ZMod {prime}) {name} = ({pair}.reduce {prime}).coeff {h} := by
  rw [{pair}, reduce_blocks, reduce_rows_coeff]
  exact triangleAngularExactRow_residue {prime} {root} {name} _ (by decide +kernel)"""
            write_module(output, stem + f"Row{h}", namespace,
                         ["FiniteTriangleAngularCoefficientRows", replay + "Input"], body)

        expr = ",\n    ".join(f"triangleAngularExactRow a {name}" for name in refs)
        terms = "\n".join(f"    · exact {name}_residue" for name in refs)
        degree_name = {3: "angularThreeDegrees", 4: "angularFourDegrees"}.get(j)
        slope_proof = ""
        if degree_name:
            degree_terms = "\n".join(f"    · exact {name}_degree a" for name in refs)
            slope_proof = f"""

theorem g{j}_slope_degree {{R : Type*}} [CommRing R] (a : R) (n : ℕ) :
    ((g{j} a).coeff n).natDegree ≤ {degree_name} n := by
  by_cases hn : n ≤ {d}
  · rw [g{j}, coeff_polynomialOfCoefficients]
    interval_cases n
{degree_terms}
  · rw [coeff_eq_zero_of_natDegree_lt ((g{j}_degree a).trans_lt (lt_of_not_ge hn)), natDegree_zero]
    exact Nat.zero_le _"""
        body = f"""noncomputable def g{j} {{R : Type*}} [CommRing R] (a : R) : R[X][X] :=
  polynomialOfCoefficients [{expr}]

theorem g{j}_degree {{R : Type*}} [CommRing R] (a : R) : (g{j} a).natDegree ≤ {d} :=
  natDegree_polynomialOfCoefficients_le _ {d} le_rfl

theorem g{j}_map {{R S : Type*}} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (g{j} a).map (mapRingHom f) = g{j} (f a) := by
  simp only [g{j}, map_polynomialOfCoefficients, List.map_cons, List.map_nil, coe_mapRingHom,
    triangleAngularExactRow_map]

theorem g{j}_residue : g{j} ({root} : ZMod {prime}) = {pair}.reduce {prime} := by
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ {d}
  · rw [g{j}, coeff_polynomialOfCoefficients]
    interval_cases n
{terms}
  · have hb : ({pair}.reduce {prime}).natDegree ≤ {d} :=
      (reduce_natDegree_le _ _).trans (by decide)
    rw [coeff_eq_zero_of_natDegree_lt ((g{j}_degree _).trans_lt (lt_of_not_ge hn)),
      coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_not_ge hn))]{slope_proof}"""
        write_module(output, stem, namespace, ["FiniteTriangleScaleDegree", *[stem + f"Row{h}" for h in range(d + 1)]], body)
        write_linear_factor_check(output, profile, j, d)
        if profile == "golden":
            write_golden_quadratic_checks(output, j, d)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=["golden", "independent"])
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.profile, args.directory, args.output)
