"""Verify the cycle exclusion for all unequal doubled-mass ratios.

Use the symbolic Newton coefficients in matched_binary_cycles.py.
Eliminate the center and slow amplitude with exact arithmetic over
Q(i, 4**(1/3)). Singular checks that the necessary polynomials and
their conjugates have no common positive root other than one.
"""

import argparse
from collections import defaultdict
from itertools import product
from pathlib import Path
import subprocess

import sympy as sp
from sympy.polys.rings import ring

from matched_binary_cycles import BETA, FIELD, inertia_constraints
from rectangle_pilot import require


POLYNOMIALS, MASS_ROOT, AMPLITUDE = ring("l q", FIELD)
ONE = POLYNOMIALS.one
IMAGINARY = POLYNOMIALS.ground_new(FIELD.from_sympy(sp.I))
RADIUS = POLYNOMIALS.ground_new(FIELD.from_sympy(BETA))
CONJUGATE_ROOT = FIELD.from_sympy(sp.conjugate(FIELD.to_sympy(FIELD.unit)).expand(complex=True))


def clear_coefficients(value):
    """Clear q, lambda, and (1+lambda**2) poles, keeping powers of C separate."""
    mass_order = min(i-j for _, _, _, i, j, _ in value)
    amplitude_order = min(j-k for _, j, k, _, _, _ in value)
    denominator_order = max(total for _, _, _, _, _, total in value)
    coefficients = defaultdict(lambda: POLYNOMIALS.zero)
    for (center, plus, minus, mass, inverse, total), coefficient in value.items():
        term = POLYNOMIALS.ground_new(coefficient)
        term *= MASS_ROOT**(mass-inverse-mass_order)*AMPLITUDE**(plus-minus-amplitude_order)
        term *= (1+MASS_ROOT**2)**(denominator_order-total)
        coefficients[center] += term
    return coefficients, amplitude_order


def substitute_center(value, constant, linear):
    """Substitute C=-constant/linear and clear the denominator."""
    coefficients, _ = clear_coefficients(value)
    degree = max(coefficients)
    return sum(coefficient*(-constant)**power*linear**(degree-power)
               for power, coefficient in coefficients.items())


def amplitude_coefficients(value):
    coefficients = defaultdict(lambda: POLYNOMIALS.zero)
    for (mass, power), coefficient in value.items():
        coefficients[power] += POLYNOMIALS.ground_new(coefficient)*MASS_ROOT**mass
    return coefficients


def primitive_amplitude_polynomial(value):
    coefficients = amplitude_coefficients(value)
    content = POLYNOMIALS.zero
    for coefficient in coefficients.values():
        content = content.gcd(coefficient)
    lowest = min(coefficients)
    primitive = sum(coefficient.exquo(content)*AMPLITUDE**(power-lowest)
                    for power, coefficient in coefficients.items())
    return primitive, content


def nonuniform_obstruction(equations, inertia_four, signs):
    opposite_first, opposite_second = (int(sign == -1) for sign in signs)
    numerator = -RADIUS**2*(opposite_first-IMAGINARY*MASS_ROOT**3*opposite_second)
    denominator = 3*(opposite_first+IMAGINARY*MASS_ROOT**5*opposite_second)
    resonance, _ = clear_coefficients(equations["resonance 2"])
    require(set(resonance) == {0}, "The resonant condition is independent of the center")
    coefficients = amplitude_coefficients(resonance[0])
    require(set(coefficients) == {0, 2}
            and not (coefficients[0]*denominator+coefficients[2]*numerator),
            "The slow amplitude square follows from the fast resonance")

    # Reduce modulo denominator*q**2-numerator without rational divisions.
    power = max(exponent//2 for _, exponent in inertia_four)
    even, odd = POLYNOMIALS.zero, POLYNOMIALS.zero
    for (mass, exponent), coefficient in inertia_four.items():
        term = POLYNOMIALS.ground_new(coefficient)*MASS_ROOT**mass
        term *= numerator**(exponent//2)*denominator**(power-exponent//2)
        if exponent % 2:
            odd += term
        else:
            even += term
    return coefficients[2], denominator*even**2-numerator*odd**2


def conjugate(coefficient):
    value = FIELD.zero
    for term in coefficient.to_list():
        value = value*CONJUGATE_ROOT+FIELD.convert(term)
    return value


def singular_polynomial(value, conjugated=False):
    terms = []
    for (mass, amplitude), coefficient in value.items():
        if conjugated:
            coefficient = conjugate(coefficient)
        powers = coefficient.to_list()[::-1]
        factor = "+".join(f"({entry})*A^{j}" for j, entry in enumerate(powers) if entry)
        if factor:
            terms.append(f"({factor})*l^{mass}*q^{amplitude}")
    return "+".join(terms) or "0"


def singular_check(equations, signs):
    center_equation, lowest = clear_coefficients(equations["inertia 3"])
    require(set(center_equation) == {0, 1}, "Inertia determines the center linearly")
    constant, linear = center_equation[0], center_equation[1]
    center_coefficients = amplitude_coefficients(linear)
    require(set(center_coefficients) == {-lowest}, "The center coefficient is independent of the amplitude")
    center_coefficient = center_coefficients[-lowest]
    fourth = substitute_center(equations["inertia 4"], constant, linear)

    minimal = FIELD.ext.minpoly.as_expr()
    minimal = str(minimal.subs(next(iter(minimal.free_symbols)), sp.Symbol("A"))).replace("**", "^")
    source = ["ring rr=(0,A),(q,l),dp;", f"minpoly={minimal};"]
    source.extend((
        "proc only_allowed_factors(poly p)",
        "{",
        "  if (p==0) { return(0); }",
        "  poly allowed=l*(l^2-1)*(l^2+1);",
        "  poly factor_gcd;",
        "  while (deg(p)>0)",
        "  {",
        "    factor_gcd=gcd(p,allowed);",
        "    if (deg(factor_gcd)==0) { return(0); }",
        "    p=p/factor_gcd;",
        "  }",
        "  return(1);",
        "}",
    ))

    polynomials = {"cen": center_coefficient}
    required = ["gcd(cen,cenb)"]
    if signs == (1, 1):
        require(not equations["resonance 2"], "The uniform case has no amplitude-square condition")
        fifth = substitute_center(equations["inertia 5"], constant, linear)
        f, factor_f = primitive_amplitude_polynomial(fourth)
        g, factor_g = primitive_amplitude_polynomial(fifth)
        fourth_coefficients = amplitude_coefficients(f)
        require(min(fourth_coefficients) == 0 and max(fourth_coefficients) == 6,
                "Fourth-order inertia has the full Laurent span in the uniform case")
        polynomials.update(f=f, g=g, contentf=factor_f, contentg=factor_g)
        polynomials.update(lowf=fourth_coefficients[0], highf=fourth_coefficients[6])
        required.extend(("gcd(contentf,contentfb)", "gcd(contentg,contentgb)",
                         "gcd(lowf,lowfb)", "gcd(highf,highfb)"))
        required.append("gcd(resultant(f,g,q),resultant(fb,gb,q))")
    else:
        leading, obstruction = nonuniform_obstruction(equations, fourth, signs)
        polynomials.update(resonance=leading, obstruction=obstruction)
        required.extend(("gcd(resonance,resonanceb)", "gcd(obstruction,obstructionb)"))

    for name, polynomial in polynomials.items():
        source.append(f"poly {name}={singular_polynomial(polynomial)};")
        source.append(f"poly {name}b={singular_polynomial(polynomial, conjugated=True)};")
    for condition in required:
        source.append(f'if (!only_allowed_factors({condition})) {{ print("Unexpected factor"); quit; }}')
    source.extend(('print("Verified positive-ratio elimination");', "quit;"))
    return "\n".join(source)+"\n"


def sign_tag(signs):
    return "".join("p" if s > 0 else "m" for s in signs)


def verify_doubled_mass_elimination(executable, audit_dir=None):
    if audit_dir is not None:
        audit_dir = Path(audit_dir)
        audit_dir.mkdir(parents=True, exist_ok=True)
    for signs in product((-1, 1), repeat=2):
        order = 5 if signs == (1, 1) else 4
        equations = inertia_constraints(signs, order)
        source = singular_check(equations, signs)
        result = subprocess.run([executable, "-q"], input=source, text=True, capture_output=True, check=True)
        require(result.stdout.strip() == "Verified positive-ratio elimination" and not result.stderr,
                f"Elimination failed for signs {signs}\n{result.stdout}{result.stderr}")
        if audit_dir is not None:
            stem = f"doubled_mass_elimination_{sign_tag(signs)}"
            (audit_dir / f"{stem}.sing").write_text(source)
            (audit_dir / f"{stem}.log").write_text(result.stdout)
        print(f"Verified every positive unequal ratio for crossing signs {signs}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default="Singular", help="path to the Singular executable")
    parser.add_argument("--audit-dir", type=Path, help="optional directory to save Singular .sing and .log files")
    args = parser.parse_args()
    verify_doubled_mass_elimination(args.singular, args.audit_dir)
