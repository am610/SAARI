"""Screen signed-distance potential levels at certified rational shapes.

Rebuild the exact homogeneous exclusion and verify that the potential
level has a unique smooth component through that shape. The optional
finite-field calculation is a decomposition diagnostic.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess

import sympy as sp

from configuration_pilot import geometry, velocity_reduction
from gram_flow import reproduce_witness
from macaulay_certificate import verify_saved
from rectangle_pilot import require


DISTANCES = sp.symbols("r12 r13 r14 r23 r24")
ROOT = Path(__file__).resolve().parent
SOURCES = (ROOT / "configuration_pilot_certificate.json",
           ROOT / "configuration_circle_certificate.json")


def level_equations():
    s12, s13, s14, s23, s24 = (distance**2 for distance in DISTANCES)
    s34 = sp.S.One
    g12 = (s14+s24-s12)/2
    g13 = (s14+s34-s13)/2
    g23 = (s24+s34-s23)/2
    gram = sp.Matrix(((s14, g12, g13), (g12, s24, g23), (g13, g23, s34)))
    inertia = (s12+s13+s14+s23+s24+s34)/4
    potential = 1 + sum(1/distance for distance in DISTANCES)
    return gram.det(), inertia*potential**2


def verify_base(source):
    record = json.loads(source.read_text())
    masses, points, centered, radii = geometry(record["masses"], record["input_positions"])
    require(tuple(masses) == (1, 1, 1, 1),
            "The shape-level equations use four unit masses")
    require(len(radii) == 6 and all(radius > 0 for radius in radii),
            "The base must be in the positive signed-distance chart")
    require(sp.Matrix.hstack(points[1]-points[3], points[2]-points[3]).det() != 0,
            "Bodies 2, 3, and 4 must span the plane")
    require(tuple(tuple(map(sp.Rational, point)) for point in record["centered_positions"])
            == tuple(tuple(point) for point in centered), "The saved centered geometry must replay")
    saved_reduction = record["velocity_reduction"]
    _, _, reduction = velocity_reduction(masses, centered, saved_reduction["pivot_columns"])
    require(reduction["kernel_matrix"] == saved_reduction["kernel_matrix"],
            "The saved velocity kernel must replay")
    algebraic_certificate = record["algebraic_certificate"]
    require(record["status"] == "excluded", "A full homogeneous exclusion certificate is required")
    verify_saved(algebraic_certificate)
    reproduce_witness(source)

    germ, invariant = level_equations()
    normalized = tuple(radius/radii[-1] for radius in radii)
    point = dict(zip(DISTANCES, normalized[:-1], strict=True))
    require(germ.subs(point) == 0, "The geometry must have a planar Gram matrix")
    level = invariant.subs(point)
    gradient_minor = sp.Matrix([germ, invariant]).jacobian(DISTANCES).subs(point)[:, :2].det()
    require(gradient_minor != 0, "The selected potential-level Jacobian minor vanished")
    return {
        "source": source.name,
        "positive_distances": [str(radius) for radius in normalized],
        "invariant_IU_squared": str(level),
        "jacobian_columns": [str(distance) for distance in DISTANCES[:2]],
        "jacobian_minor": str(gradient_minor),
        "exclusion_derivatives": record["derivatives_checked_through"],
        "base_rank_witness": {
            "velocity_pivot": saved_reduction["pivot_determinant"],
            "prime": algebraic_certificate["modular_prime"],
            "integer_minor_determinant_mod_prime": algebraic_certificate["minor_determinant_mod_prime"],
        },
        "dimension_three_component_through_base_excluded": True,
    }


def finite_field_diagnostic(executable, prime, level):
    """Check dimension after collision saturation and run a factorizing basis."""
    if prime <= 2 or not sp.isprime(prime) or level.q % prime == 0:
        raise ValueError("Choose an odd prime coprime to the level denominator")
    gram, invariant = level_equations()
    product = sp.prod(DISTANCES)
    cleared = sp.cancel(4*product**2*(invariant-level))
    names = ",".join(map(str, DISTANCES))

    def integer_polynomial(expression):
        _, polynomial = sp.Poly(expression, *DISTANCES, domain=sp.QQ).clear_denoms()
        return str(polynomial.as_expr()).replace("**", "^")

    script = f'''LIB "elim.lib";
ring R={prime},({names}),dp;
poly P={integer_polynomial(product)};
poly G={integer_polynomial(gram)};
poly Q={integer_polynomial(cleared)};
ideal level=G,Q;
list result=sat(level,ideal(P));
ideal torus=result[1];
print("SATURATED_DIM="+string(dim(std(torus))));
print("FACTORING_BRANCHES="+string(size(facstd(torus))));
quit;
'''
    run = subprocess.run([executable, "-q"], input=script, text=True, capture_output=True,
                         check=True, timeout=60)
    require(not re.search(r"^\s*\?", run.stdout, re.M) and not run.stderr.strip(),
            f"Singular reported an error\n{run.stdout}{run.stderr}")
    dimension = re.search(r"^SATURATED_DIM=(\d+)$", run.stdout, re.M)
    branches = re.search(r"^FACTORING_BRANCHES=(\d+)$", run.stdout, re.M)
    require(dimension is not None and branches is not None, "Missing Singular diagnostic output")
    return {"prime": prime, "dimension": int(dimension.group(1)),
            "factorizing_standard_basis_branches": int(branches.group(1))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", help="Run an optional finite-field diagnostic with this executable")
    parser.add_argument("--prime", type=int, default=101)
    args = parser.parse_args()
    reports = [verify_base(source) for source in SOURCES]
    if args.singular:
        for report in reports:
            report["finite_field_diagnostic"] = finite_field_diagnostic(
                args.singular, args.prime, sp.Rational(report["invariant_IU_squared"]))
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
