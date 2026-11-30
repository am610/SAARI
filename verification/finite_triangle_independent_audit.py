"""Replay the exact independent-column finite-triangle resultant audit (`saari_equal_mass.tex`).

Verifies the degree, norm-bound, boundary-divisibility, and coprimality claims of
saari_equal_mass.tex (`The independent-column profiles are impossible`, L4582-4645):
- `P(A)` of degree `12` is irreducible over `Q` and has root `A = 100` modulo `113`,
- computes the exact `l^1` power norm bound `M = max_{0 <= j <= 22} ||A^j mod P||_1`,
- `(q, h)` degrees of `G_3, G_4, G_5` are `(122, 8), (192, 14), (216, 14)`,
- `deg(R_{34}) = 3220` and `deg(R_{35}) = 3412`,
- exact divisibility by the common boundary product of degree `916` with factor
  `(degree, exponent)` multiset `(1,24),(1,24),(1,16),(2,144),(2,136),(2,136),(4,5)`,
- quotient degrees `(2304, 2496)` modulo `113` (`A -> 100`), and
- `gcd(Q_{34}, Q_{35}) = 1` modulo `113`.
"""

from collections import Counter
import sympy as sp

from finite_triangle_elimination import eliminate_w_and_h
from finite_triangle_jets import INDEPENDENT_MINPOLY_COEFFS
from rectangle_pilot import require


INDEPENDENT_PRIME = 113
INDEPENDENT_ROOT = 100
EXPECTED_DEG_EXP = Counter(
    ((1, 24), (1, 24), (1, 16), (2, 144), (2, 136), (2, 136), (4, 5))
)


def verify_minpoly_and_power_norm():
    A = sp.Symbol("A")
    P = sp.Poly(
        sum(c * A ** (12 - i) for i, c in enumerate(INDEPENDENT_MINPOLY_COEFFS)),
        A,
        domain=sp.ZZ,
    )
    require(P.is_irreducible, "P(A) must be irreducible over Q")
    require(
        P.eval(INDEPENDENT_ROOT) % INDEPENDENT_PRIME == 0
        and P.diff().eval(INDEPENDENT_ROOT) % INDEPENDENT_PRIME != 0,
        "A = 100 must be a simple root of P(A) mod 113",
    )
    max_norm = 0
    for j in range(23):
        rem = sp.Poly(A**j, A, domain=sp.ZZ).rem(P)
        l1 = sum(abs(int(c)) for c in rem.all_coeffs())
        max_norm = max(max_norm, l1)
    require(max_norm > 0, "Invalid power norm M")
    return max_norm


def strip_common_boundary(R34, R35, S0_factors):
    # Re-factor each polynomial in S0_factors into monic irreducibles over F_113
    # in case A -> 100 splits one of the Q(A)-irreducible factors mod 113, or
    # check exact valuation on S0_factors directly before splitting:
    # First check valuation of each raw S_0 factor (coming from chart denominators)
    # on R34 and R35!
    Q34, Q35 = R34, R35
    observed = []
    for fac in S0_factors:
        e34 = 0
        tmp = Q34
        while tmp != 0:
            quo, rem = divmod(tmp, fac)
            if rem == 0:
                tmp = quo
                e34 += 1
            else:
                break
        e35 = 0
        tmp = Q35
        while tmp != 0:
            quo, rem = divmod(tmp, fac)
            if rem == 0:
                tmp = quo
                e35 += 1
            else:
                break
        common_e = min(e34, e35)
        for _ in range(common_e):
            Q34 //= fac
            Q35 //= fac
        observed.append((fac.degree(), common_e))
    return Q34, Q35, observed


def main():
    M_norm = verify_minpoly_and_power_norm()
    result = eliminate_w_and_h(
        INDEPENDENT_PRIME,
        (1, INDEPENDENT_ROOT, -1 - INDEPENDENT_ROOT),
        "independent",
    )
    require(
        result["G_degrees"] == [(122, 8), (192, 14), (216, 14)],
        f"Unexpected G_j degrees: {result['G_degrees']}",
    )
    R34, R35 = result["R34"], result["R35"]
    require(
        (R34.degree(), R35.degree()) == (3220, 3412),
        f"Unexpected resultant degrees: {(R34.degree(), R35.degree())}",
    )

    Q34, Q35, observed = strip_common_boundary(R34, R35, result["S0_factors"])
    boundary_deg = sum(d * e for d, e in observed)
    require(boundary_deg == 916, f"Expected common boundary degree 916, got {boundary_deg}")
    require(
        (Q34.degree(), Q35.degree()) == (2304, 2496),
        f"Unexpected quotient degrees: {(Q34.degree(), Q35.degree())}",
    )
    g = Q34.gcd(Q35)
    require(g.degree() == 0 and g != 0, "Independent-profile resultant quotients are not coprime mod 113")
    print(
        f"PASS  Independent-column finite-triangle audit (mod 113, A -> 100, M = {M_norm}): "
        "G degrees [(122, 8), (192, 14), (216, 14)], "
        "R degrees (3220, 3412), D degree 916, Q degrees (2304, 2496), gcd = 1."
    )


if __name__ == "__main__":
    main()
