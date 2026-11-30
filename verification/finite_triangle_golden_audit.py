"""Replay the exact golden-ratio finite-triangle resultant audit (`saari_equal_mass.tex`).

Verifies the degree, boundary-divisibility, and coprimality claims of
saari_equal_mass.tex (`The golden-ratio profile is impossible`, L4531-4580):
- `(q, h)` degrees of `G_3, G_4, G_5` are `(122, 8), (192, 14), (214, 14)`,
- `deg(R_{34}) = 3220` and `deg(R_{35}) = 3396`,
- exact divisibility by the 8-factor boundary product `D(q)` of degree `916`
  with factor exponents `(24, 24, 136, 16, 136, 144, 136, 5)` in the manuscript's
  displayed order of `S_0(q)`,
- quotient degrees `(2304, 2480)` modulo `89` (`phi -> 10`), and
- `gcd(Q_{34}, Q_{35}) = 1` modulo `89`.
"""

from flint import nmod, nmod_poly

from finite_triangle_elimination import eliminate_w_and_h
from rectangle_pilot import require


GOLDEN_PRIME = 89
GOLDEN_PHI = 10
EXPECTED_EXPONENTS = (24, 24, 136, 16, 136, 144, 136, 5)


def displayed_boundary_factors_mod89():
    p = GOLDEN_PRIME
    F = lambda v: int(nmod(v % p, p))
    phi = GOLDEN_PHI
    inv3 = int(nmod(1, p) / nmod(3, p))
    require((phi * phi - phi - 1) % p == 0, "Invalid root of phi^2 - phi - 1 mod 89")
    return (
        nmod_poly([0, 1], p),  # q
        nmod_poly([F(-1), 1], p),  # q - 1
        nmod_poly([F(-phi), 1], p),  # q - phi
        nmod_poly([F(-phi + 1), 1], p),  # q - phi + 1
        nmod_poly([F(phi - 2), 1], p),  # q + phi - 2
        nmod_poly([F(-phi + 1), 0, 1], p),  # q^2 - phi + 1
        nmod_poly([F(phi - 1), F(2 - 2 * phi), 1], p),  # q^2 + (2 - 2 phi) q + phi - 1
        nmod_poly(
            [
                F(2 - phi),
                F(-4 * inv3),
                F((10 - 2 * phi) * inv3),
                F(-4 * phi * inv3),
                1,
            ],
            p,
        ),
    )


def exact_divide_power(poly, factor, exponent):
    cur = poly
    for _ in range(exponent):
        quo, rem = divmod(cur, factor)
        require(rem == 0, f"Boundary factor {factor} failed to divide to power {exponent}")
        cur = quo
    return cur


def main():
    factors = displayed_boundary_factors_mod89()
    boundary_deg = sum(fac.degree() * exp for fac, exp in zip(factors, EXPECTED_EXPONENTS, strict=True))
    require(boundary_deg == 916, f"Expected boundary degree 916, got {boundary_deg}")

    result = eliminate_w_and_h(GOLDEN_PRIME, (-1 - GOLDEN_PHI, GOLDEN_PHI, 1), "proportional")
    require(
        result["G_degrees"] == [(122, 8), (192, 14), (214, 14)],
        f"Unexpected G_j degrees: {result['G_degrees']}",
    )
    R34, R35 = result["R34"], result["R35"]
    require(
        (R34.degree(), R35.degree()) == (3220, 3396),
        f"Unexpected resultant degrees: {(R34.degree(), R35.degree())}",
    )

    Q34, Q35 = R34, R35
    for fac, exp in zip(factors, EXPECTED_EXPONENTS, strict=True):
        Q34 = exact_divide_power(Q34, fac, exp)
        Q35 = exact_divide_power(Q35, fac, exp)

    require(
        (Q34.degree(), Q35.degree()) == (2304, 2480),
        f"Unexpected quotient degrees: {(Q34.degree(), Q35.degree())}",
    )
    g = Q34.gcd(Q35)
    require(g.degree() == 0 and g != 0, "Golden-ratio resultant quotients are not coprime mod 89")
    print(
        "PASS  Golden-ratio finite-triangle audit (mod 89, phi -> 10): "
        "G degrees [(122, 8), (192, 14), (214, 14)], "
        "R degrees (3220, 3396), D degree 916, Q degrees (2304, 2480), gcd = 1."
    )


if __name__ == "__main__":
    main()
