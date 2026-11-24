"""Verify the positive-quadratic obstruction for a small distance curve.

Use symbolic real quadratic forms to check the determinant pairing, its
invariance under real affine changes, and the incompatible pole conditions.
"""

from itertools import combinations, combinations_with_replacement

from sympy import I, cancel, conjugate, expand, im, re, symbols

from rectangle_pilot import require


def pairing(first, second):
    a, b, c = first
    d, e, f = second
    return 2*(a*f+c*d)-b*e


def verify_quadratic_pairing():
    a, b, c, d, e, f, k, shift, scale = symbols("a b c d e f k shift scale", real=True)
    first, second = (a, b, c), (d, e, f)

    def transformed(form):
        u, v, w = form
        return u*scale**2, (2*u*shift+v)*scale, u*shift**2+v*shift+w

    require(expand(pairing(first, first)-(4*a*c-b**2)) == 0, "positive-quadratic determinant")
    require(expand(pairing(transformed(first), transformed(second))-scale**2*pairing(first, second)) == 0,
            "invariance under affine parameter changes")
    normalized = (k, 0, k)
    evaluated = re((c-a+I*b)*conjugate(f-d+I*e))
    orthogonal = pairing(normalized, first)*pairing(normalized, second)
    orthogonal -= pairing(normalized, normalized)*pairing(first, second)
    require(expand(orthogonal-4*k**2*evaluated) == 0, "equivalence to purely imaginary value ratio")

    ab, ac, bc = symbols("AB AC BC")
    identity = ab*(ab*ac-bc)+(ab*bc-ac)
    require(expand(identity-(ab**2-1)*ac) == 0, "elimination of the two pole conditions")


def verify_partner_count():
    pairs = tuple(combinations(range(3), 2))
    candidates = []
    for count in range(1, 4):
        for graph in combinations_with_replacement(pairs, count):
            if all(sum(vertex in edge for edge in set(graph)) >= 2 for vertex in range(3)):
                candidates.append(graph)
    require(candidates == [pairs], "three pole pairs require all three complementary links")


def verify_infinity_cancellation():
    x, slope = symbols("x slope", real=True)
    y = symbols("y", real=True, nonzero=True)
    affine = 1+slope*(x+I*y)
    inverse = 1/affine
    require(cancel(re(inverse)+x*im(inverse)/y-1/(affine*conjugate(affine))) == 0,
            "positive projection of a normalized affine reciprocal at a nonreal argument")
    require(cancel(1-re(inverse)+x*im(inverse)/y-slope**2*(x**2+y**2)/(affine*conjugate(affine))) == 0,
            "a real reciprocal sum at a nonreal argument cannot exceed its baseline")


if __name__ == "__main__":
    verify_quadratic_pairing()
    verify_partner_count()
    verify_infinity_cancellation()
    print("Verified the positive-quadratic, complementary-pole, and infinity identities.")
