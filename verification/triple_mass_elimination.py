"""Exclude 2:1 cycles for every unequal triply repeated positive mass ratio.

Construct the exact Laurent recurrences with a symbolic third-to-fourth
mass ratio. Remove the center by third-order inertia or by its reality.
Singular eliminates the slower amplitude and checks the surviving mass
factors. For the slower equal pair, use the inverse radius and its monic
cubic relation before taking the norm to Q(i)[lambda].
"""

import argparse
from collections import defaultdict
from itertools import product
from pathlib import Path
import subprocess

import sympy as sp
from sympy.polys.rings import ring

from matched_binary_cycles import BinaryCycleSeries
from rectangle_pilot import require


FIELD = sp.QQ.algebraic_field(sp.I)
POLYNOMIALS, Q, C, U, L = ring("q C u l", FIELD)
ONE = POLYNOMIALS.one


def symbolic_series(fast_equal):
    if fast_equal:
        recurrence, _, q, qi, b, bi, mi, ti = ring("C q qi b bi mi ti", FIELD, order="grevlex")
        one = recurrence.one
        mass = b**3/2-1
        relations = (q*qi-1, b*bi-1, mass*mi-1, (4+b**3)*ti-1)
        masses = ((one, one), (one, mass))
        inverse_totals = (one/2, 2*bi**3)
        inverse_reduced = (2*one, 1+mi)
        center_reduced = 2*b**3*ti
        mass_root = one
        values = ((C, ONE), (Q, ONE), (ONE, Q), (U, ONE), (ONE, U),
                  (ONE, U**3/2-1), (ONE, 4+U**3))
    else:
        recurrence, _, q, qi, l, li, b, bi, si, ti = ring(
            "C q qi l li b bi si ti", FIELD, order="grevlex")
        one = recurrence.one
        mass = l**2
        relations = (q*qi-1, l*li-1, b*bi-1, (1+mass)*si-1,
                     (3+mass)*ti-1, b**3-8*si)
        masses = ((one, mass), (one, one))
        inverse_totals = (si, one/2)
        inverse_reduced = (1+li**2, 2*one)
        center_reduced = 2-4*ti
        mass_root = l
        values = ((C, ONE), (Q, ONE), (ONE, Q), (L, ONE), (ONE, L), (ONE, U),
                  (U, ONE), (ONE, 1+L**2), (ONE, 3+L**2))

    groebner = sp.groebner([value.as_expr() for value in relations],
                           *(value.as_expr() for value in recurrence.gens), domain=FIELD, order="grevlex")
    reduction = tuple(recurrence.from_expr(value) for value in groebner)
    imaginary = recurrence.ground_new(FIELD.from_sympy(sp.I))
    series = BinaryCycleSeries(recurrence, reduction, masses, inverse_totals, inverse_reduced,
                               center_reduced, b, bi, imaginary, mass_root)
    return series, values


def clear_polynomial(value, substitutions):
    numerators, denominators = zip(*substitutions, strict=True)
    denominator_powers = tuple(max(powers) for powers in zip(*value, strict=True))
    cleared = POLYNOMIALS.zero
    for powers, coefficient in value.items():
        term = POLYNOMIALS.ground_new(coefficient)
        for power, maximum, numerator, denominator in zip(
                powers, denominator_powers, numerators, denominators, strict=True):
            term *= numerator**power*denominator**(maximum-power)
        cleared += term
    return cleared


def coefficients_in_center(value):
    coefficients = defaultdict(lambda: POLYNOMIALS.zero)
    for (amplitude, center, radius, mass), coefficient in value.items():
        coefficients[center] += POLYNOMIALS({(amplitude, 0, radius, mass): coefficient})
    return coefficients


def eliminate_center(value, constant, linear):
    coefficients = coefficients_in_center(value)
    degree = max(coefficients)
    return sum(coefficient*(-constant)**power*linear**(degree-power)
               for power, coefficient in coefficients.items())


def in_amplitude_square(value):
    low = min(amp for amp, _, _, _ in value)
    require(all((amp-low) % 2 == 0 for amp, _, _, _ in value),
            "The uniform equal slow pair has only even amplitude powers")
    return POLYNOMIALS({((amp-low)//2, center, radius, mass): coefficient
                        for (amp, center, radius, mass), coefficient in value.items()})


def singular_polynomial(value, conjugated=False):
    terms = []
    for (amp, center, radius, mass), coefficient in value.items():
        powers = coefficient.to_list()[::-1]
        sign = -1 if conjugated else 1
        factor = "+".join(f"({entry*sign**j})*I^{j}" for j, entry in enumerate(powers) if entry)
        if factor:
            terms.append(f"({factor})*q^{amp}*C^{center}*u^{radius}*l^{mass}")
    return "+".join(terms) or "0"


def elimination_input(series, substitutions, fast_equal, signs):
    alternating = not fast_equal and signs == (-1, -1)
    uniform = signs == (1, 1)
    maximum_order = 6 if alternating or uniform else 5
    equations = series.constraints(signs, maximum_order)
    polynomials = {}
    checks = []
    if alternating:
        require(not equations["inertia 3"], "The alternating slow pair has even Laurent series")
    else:
        center = coefficients_in_center(clear_polynomial(equations["inertia 3"], substitutions))
        require(set(center) == {0, 1} and len({amp for amp, _, _, _ in center[1]}) == 1,
                "Third-order inertia determines C independently of the amplitude")
        polynomials["centerterm"] = center[1]
        checks.append("strip(gcd(centerterm,centertermb),permitted)")
    for order, name in ((4, "f"), (5, "g"), (6, "h")):
        if order > maximum_order or (alternating and order == 5):
            continue
        equation = clear_polynomial(equations[f"inertia {order}"], substitutions)
        if not alternating:
            equation = eliminate_center(equation, center[0], center[1])
        if uniform and not fast_equal:
            equation = in_amplitude_square(equation)
        polynomials[name] = equation
    if not uniform:
        polynomials["R2"] = clear_polynomial(equations["resonance 2"], substitutions)
    if alternating:
        fourth = coefficients_in_center(polynomials["f"])
        require(set(fourth) == {0, 1}, "Inertia at order four is affine in the real center")
        polynomials["centerfourth"] = fourth[1]
        checks.append("gcd(mass_norm(resultant(R2,centerfourth,q)),"
                      "mass_norm(resultant(R2b,centerfourthb,q)))")
    if uniform and not fast_equal:
        fifth = polynomials["g"]
        powers = {amp for amp, _, _, _ in fifth}
        require(min(powers) == 0 and max(powers) == 4,
                "Fifth-order inertia has full Laurent span in the squared amplitude")
        for name, power in (("lowg", 0), ("highg", 4)):
            polynomials[name] = POLYNOMIALS({(0, center, radius, mass): coefficient
                                            for (amp, center, radius, mass), coefficient in fifth.items()
                                            if amp == power})
            checks.append(f"gcd(mass_norm({name}),mass_norm({name}b))")

    source = ["ring rr=(0,I),(q,C,u,l),lp;", "minpoly=I^2+1;"]
    for name, value in polynomials.items():
        source.append(f"poly {name}={singular_polynomial(value)};")
        if name in ("centerterm", "centerfourth", "lowg", "highg") or (alternating and name in ("R2", "f")):
            source.append(f"poly {name}b={singular_polynomial(value, conjugated=True)};")
    source.extend((
        "proc strip(poly p, poly allowed)",
        "{",
        "  poly g;",
        "  while (p!=0)",
        "  {",
        "    g=gcd(p,allowed);",
        "    if (deg(g)==0) { return(p); }",
        "    p=p/g;",
        "  }",
        "  return(p);",
        "}",
    ))
    if fast_equal:
        source.extend((
            "poly permitted=q*u*(u^3-2)*(u^3-4);",
            "proc clean(poly p) { return(strip(p,permitted)); }",
            "proc mass_norm(poly p) { return(clean(p)); }",
            "poly nonreal=1;",
        ))
    else:
        source.extend((
            "poly permitted=q*u*l*(l^2-1)*(1+l^2)*(3+l^2);",
            "poly relation=u^3-(1+l^2)/8;",
            "ideal chart=std(ideal(relation));",
            "proc clean(poly p) { return(reduce(strip(p,permitted),chart)); }",
            "proc mass_norm(poly p) { return(strip(resultant(relation,clean(p),u),permitted)); }",
            "poly nonreal=((l^2-1)^2+l^2)*((l^4-l^2+1)^2+l^2*(l^2-1)^2);",
        ))
    if alternating:
        source.extend((
            "poly F=clean(resultant(R2,f,q));",
            "poly Fb=clean(resultant(R2b,fb,q));",
            "poly H=clean(resultant(R2,h,q));",
            "poly A=mass_norm(resultant(F,Fb,C));",
            "poly B=mass_norm(resultant(F,H,C));",
        ))
    elif uniform:
        source.extend((
            "f=clean(f); g=clean(g); h=clean(h);",
            "poly A=mass_norm(resultant(f,g,q));",
            "poly B=mass_norm(resultant(f,h,q));",
        ))
    else:
        source.extend((
            "R2=clean(R2); f=clean(f); g=clean(g);",
            "poly A=mass_norm(resultant(R2,f,q));",
            "poly B=mass_norm(resultant(R2,g,q));",
        ))
    checks.append("strip(gcd(A,B),permitted*nonreal)")
    for index, check in enumerate(checks):
        source.append(f"poly test{index}={check};")
        source.append(f'if (test{index}==0 || deg(test{index})>0) {{ print("Unexpected factor"); quit; }}')
    source.extend(('print("Verified all unequal triple-mass ratios");', "quit;"))
    return "\n".join(source)+"\n"


def sign_tag(signs):
    return "".join("p" if s > 0 else "m" for s in signs)


def verify_triple_mass_elimination(executable, audit_dir=None):
    if audit_dir is not None:
        audit_dir = Path(audit_dir)
        audit_dir.mkdir(parents=True, exist_ok=True)
    for fast_equal in (True, False):
        series, substitutions = symbolic_series(fast_equal)
        for signs in product((-1, 1), repeat=2):
            source = elimination_input(series, substitutions, fast_equal, signs)
            result = subprocess.run([executable, "-q"], input=source, text=True,
                                    capture_output=True, check=True)
            require(result.stdout.strip() == "Verified all unequal triple-mass ratios" and not result.stderr,
                    f"Elimination failed for fast_equal={fast_equal}, signs={signs}\n{result.stdout}{result.stderr}")
            if audit_dir is not None:
                mode_tag = "fast_equal" if fast_equal else "slow_equal"
                stem = f"triple_mass_elimination_{mode_tag}_{sign_tag(signs)}"
                (audit_dir / f"{stem}.sing").write_text(source)
                (audit_dir / f"{stem}.log").write_text(result.stdout)
            print(f"Verified fast_equal={fast_equal}, crossing signs {signs}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default="Singular", help="path to the Singular executable")
    parser.add_argument("--audit-dir", type=Path, help="optional directory to save Singular .sing and .log files")
    args = parser.parse_args()
    verify_triple_mass_elimination(args.singular, args.audit_dir)
