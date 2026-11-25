"""Exclude reciprocal cancellation at a transitive signed collinear star.

Construct the exact elimination ideal from centrality, the exterior
reciprocal sum, and reality of U^2 I. Replay the saturated ideal
membership using Singular. Pass --singular PATH when the executable is
outside PATH.
"""

import argparse
import subprocess

import sympy as sp
from sympy.polys.rings import ring

from rectangle_pilot import require


RING, T, A, B = ring("t,A,B", sp.QQ)
QUADRATIC = T*T-A*T+B


def coefficients_mod_quadratic(polynomial):
    remainder = polynomial.rem([QUADRATIC])
    pieces = [{}, {}]
    for (degree, a, b), coefficient in remainder.items():
        pieces[degree][0, a, b] = coefficient
    return tuple(RING.from_dict(piece) for piece in pieces)


def mass_rows():
    """Compute the two centrality rows for a conjugate pair of gap ratios."""
    a, b, c = sp.symbols("a b c")
    t = T.as_expr()
    first = a+b+c*(1/(1+t)**2-1/t**2)
    second = (b+c)/t**3 + a*(1/(1+t)**2-1)/t
    centrality = sp.Poly(sp.cancel((first-second)*t**3*(1+t)**2), a, b, c)
    row = tuple(RING.from_expr(centrality.coeff_monomial(mass)) for mass in (a, b, c))
    constant, linear = zip(*(coefficients_mod_quadratic(value) for value in row), strict=True)
    masses = tuple(constant[(i+1)%3]*linear[(i+2)%3]-constant[(i+2)%3]*linear[(i+1)%3]
                   for i in range(3))
    return row, masses


def verify_rank_loss(row, masses):
    a, b = A.as_expr(), B.as_expr()
    basis = sp.groebner([value.as_expr() for value in masses], a, b)
    targets = (
        a*a+2*a-b**4-3*b*b+2*b+1,
        (b-1)*(b**4+b**3+4*b*b+b+1),
    )
    require(all(basis.reduce(sp.expand(value))[1] == 0 for value in targets),
            "The only possible nonreal rank loss has B=1 and A^2+2A-1=0")
    t = T.as_expr()
    for value in row:
        remainder = sp.rem(sp.rem(value.as_expr().subs(b, 1), t*t-a*t+1, t), a*a+2*a-1, a)
        require(sp.expand(remainder-(2-3*(a+1)*t)) == 0,
                "Rank loss would require zero total mass")


def elimination_polynomials(masses):
    m1, m2, m3 = masses
    total = sum(masses)
    center = m2+(1+T)*m3
    p = tuple(total*position-center for position in (RING.zero, RING.one, 1+T))
    diagonal = sum(masses[i]**4*(p[(i+1)%3]**2*p[(i+2)%3]**2).rem([QUADRATIC]) for i in range(3))
    mixed = sum(masses[i]**2*masses[j]**2*(p[i]*p[j]*p[3-i-j]**2).rem([QUADRATIC])
                for i in range(3) for j in range(i+1, 3))
    cancellation = tuple(value.exquo(total) for value in coefficients_mod_quadratic(diagonal-2*mixed))

    potential = (m1*m2*T*(1+T)+m2*m3*(1+T)+m1*m3*T).rem([QUADRATIC])
    inertia = (m1*m2+m2*m3*T*T+m1*m3*(1+T)**2).rem([QUADRATIC])
    n0, n1 = coefficients_mod_quadratic((potential**2).rem([QUADRATIC])*inertia)
    d0, d1 = coefficients_mod_quadratic(T*T*(1+T)**2)
    nonzero = m1*m2*m3*B*(A*A-4*B)*(B-1)*(A+B+1)
    reality = (n0*d1-n1*d0).exquo(nonzero)
    return (*cancellation, reality), total*nonzero


def singular_source(polynomials, disallowed):
    lines = ["ring rr=0,(A,B),dp;", "option(redSB);"]
    for name, polynomial in zip(("f", "g", "h", "d"), (*polynomials, disallowed), strict=True):
        expression = str(polynomial.as_expr()).replace("**", "^")
        lines.append(f"poly {name}={expression};")
    lines.extend((
        "ideal equations=f,g,h;",
        "ideal basis=slimgb(equations);",
        "if (reduce(d^2,basis)==0) {",
        '    print("Verified exact transitive star elimination");',
        "} else {",
        '    print("Nonzero elimination remainder");',
        "}",
        "quit;",
    ))
    return "\n".join(lines)+"\n"


def verify_transitive_collinear_star(executable):
    row, masses = mass_rows()
    verify_rank_loss(row, masses)
    polynomials, disallowed = elimination_polynomials(masses)
    source = singular_source(polynomials, disallowed)
    result = subprocess.run([executable, "-q"], input=source, text=True, capture_output=True, check=True)
    require(result.stdout.strip() == "Verified exact transitive star elimination" and not result.stderr,
            f"Singular returned an unexpected result\n{result.stdout}{result.stderr}")
    print(result.stdout.strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default="Singular", help="path to the Singular executable")
    args = parser.parse_args()
    verify_transitive_collinear_star(args.singular)
