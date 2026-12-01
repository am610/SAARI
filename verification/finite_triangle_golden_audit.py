"""Replay the exact characteristic-zero golden-ratio finite-triangle audit (`saari_equal_mass.tex`).

Verifies every characteristic-zero and local-ring claim of
saari_equal_mass.tex (`The golden-ratio profile is impossible`, L4537-4586):
- constructs `F_2..F_5` and primitive integral `G_3, G_4, G_5` directly over
  `Q(phi)` (`phi^2 - phi - 1 = 0`), verifying `(q, h)` degrees `(122, 8), (192, 14), (214, 14)`,
- reconstructs the exact integral scale resultants `R_{34}, R_{35}` in `Z[phi][q]`
  via rigorous height bounds `22! * M_phi^21 * ||G_3||_1^14 * ||G_j||_1^8`,
  split-prime CRT, Vandermonde inversion, `4096`-slope interpolation, and fresh-slope checks,
  verifying characteristic-zero degrees `(3220, 3396)`,
- verifies that the 8 displayed boundary factors of `S_0(q)` have only power-of-`3`
  denominators and divide `R_{34}, R_{35}` in `Q(phi)[q]` to exact powers
  `(24, 24, 136, 16, 136, 144, 136, 5)` (total degree `916`) with zero remainder,
- verifies that the exact characteristic-zero quotients `Q_{34}, Q_{35}` have degrees
  `(2304, 2480)` and denominators purely powers of `3` (hence integral at `(89, phi - 10)`), and
- verifies degree preservation and `gcd = 1` upon reduction modulo `(89, phi - 10)`.
"""

from flint import fmpq, fmpq_poly, nmod, nmod_poly
import sympy as sp

from finite_triangle_elimination import (
    eliminate_w_and_h,
    generate_conic_chart_char0,
    reconstruct_scale_resultants_char0,
)
from rectangle_pilot import require


GOLDEN_MINPOLY_ASC = (-1, -1, 1)  # phi^2 - phi - 1
GOLDEN_PRIME = 89
GOLDEN_PHI_MOD = 10
EXPECTED_EXPONENTS = (24, 24, 136, 16, 136, 144, 136, 5)


def is_power_of_three(n):
    n = abs(int(n))
    if n < 1:
        return False
    while n % 3 == 0:
        n //= 3
    return n == 1


def compute_golden_power_norm():
    phi = sp.Symbol("phi")
    P = sp.Poly(phi**2 - phi - 1, phi, domain=sp.ZZ)
    max_norm = 0
    for j in range(23):
        rem = sp.Poly(phi**j, phi, domain=sp.ZZ).rem(P)
        max_norm = max(max_norm, sum(abs(int(c)) for c in rem.all_coeffs()))
    require(max_norm > 0, "Invalid golden power norm")
    return max_norm


def displayed_boundary_factors_char0():
    """Return the 8 displayed factors of `S_0(q)` in `Q(phi)[q]` (ascending in `q`)."""
    ZERO = fmpq_poly([])
    ONE = fmpq_poly([1])
    phi = fmpq_poly([0, 1])
    q_f = fmpq
    return (
        [ZERO, ONE],  # q
        [fmpq_poly([-1]), ONE],  # q - 1
        [-phi, ONE],  # q - phi
        [fmpq_poly([1]) - phi, ONE],  # q - phi + 1
        [phi - fmpq_poly([2]), ONE],  # q + phi - 2
        [fmpq_poly([1]) - phi, ZERO, ONE],  # q^2 - phi + 1
        [phi - fmpq_poly([1]), fmpq_poly([2]) - 2 * phi, ONE],  # q^2 + (2 - 2 phi) q + phi - 1
        [
            fmpq_poly([2]) - phi,
            fmpq_poly([q_f(-4, 3)]),
            fmpq_poly([q_f(10, 3), q_f(-2, 3)]),
            fmpq_poly([0, q_f(-4, 3)]),
            ONE,
        ],  # q^4 - 4/3 phi q^3 + (10/3 - 2/3 phi) q^2 - 4/3 q + 2 - phi
    )


def poly_q_mul_nf(A_q, B_q, P_q):
    ZERO = fmpq_poly([])
    out = [ZERO] * (len(A_q) + len(B_q) - 1)
    for i, ca in enumerate(A_q):
        if ca == ZERO:
            continue
        for j, cb in enumerate(B_q):
            if cb != ZERO:
                out[i + j] = (out[i + j] + ca * cb) % P_q
    while len(out) > 1 and out[-1] == ZERO:
        out.pop()
    return out


def poly_q_div_monic_nf(num_q, monic_div_q, P_q):
    """Exact polynomial division in `Q(phi)[q]` by a monic divisor `monic_div_q`."""
    ZERO = fmpq_poly([])
    ONE = fmpq_poly([1])
    dq = len(monic_div_q) - 1
    require(monic_div_q[dq] == ONE, "Divisor must be monic in q")
    rem = [c % P_q for c in num_q]
    require(len(rem) - 1 >= dq, "Dividend degree below divisor degree")
    quo = [ZERO] * (len(rem) - dq)
    for j in range(len(rem) - 1, dq - 1, -1):
        cj = rem[j]
        if cj != ZERO:
            quo[j - dq] = cj
            for m in range(dq):
                if monic_div_q[m] != ZERO:
                    rem[j - dq + m] = (rem[j - dq + m] - cj * monic_div_q[m]) % P_q
            rem[j] = ZERO
    require(all(rem[m] == ZERO for m in range(dq)), "Nonzero remainder in characteristic-zero boundary division")
    while len(quo) > 1 and quo[-1] == ZERO:
        quo.pop()
    return quo


def check_only_three_power_denominators(poly_q, label):
    for coeff_nf in poly_q:
        for deg_a in range(coeff_nf.degree() + 1):
            c = coeff_nf[deg_a]
            require(is_power_of_three(c.q), f"Non-3-power denominator {c.q} in {label}")


def reduce_poly_q_mod_prime(poly_q, p, alpha_mod):
    coeffs_mod = []
    for coeff_nf in poly_q:
        acc = 0
        for a in range(coeff_nf.degree() + 1):
            c = coeff_nf[a]
            num_m = int(c.p) % p
            den_m = int(c.q) % p
            require(den_m != 0, f"Prime {p} divides a coefficient denominator")
            acc = (acc + num_m * pow(den_m, p - 2, p) * pow(alpha_mod, a, p)) % p
        coeffs_mod.append(acc)
    return nmod_poly(coeffs_mod, p)


def main():
    require((GOLDEN_PHI_MOD**2 - GOLDEN_PHI_MOD - 1) % GOLDEN_PRIME == 0, "Invalid root of phi^2 - phi - 1 mod 89")
    M_phi = compute_golden_power_norm()

    char0 = generate_conic_chart_char0(
        GOLDEN_MINPOLY_ASC,
        ((-1, -1), (0, 1), (1,)),
        "proportional",
        probe_prime=GOLDEN_PRIME,
        probe_root=GOLDEN_PHI_MOD,
    )
    P_q = char0["P_q"]
    require(
        char0["G_degrees"] == [(122, 8), (192, 14), (214, 14)],
        f"Unexpected characteristic-zero G_j degrees: {char0['G_degrees']}",
    )

    factors_disp = displayed_boundary_factors_char0()
    require(len(char0["S0_factors_nf"]) == len(factors_disp), "Boundary factor count mismatch")
    prod_chart = [fmpq_poly([1])]
    prod_disp = [fmpq_poly([1])]
    for fac_c, fac_d in zip(char0["S0_factors_nf"], factors_disp, strict=True):
        prod_chart = poly_q_mul_nf(prod_chart, fac_c, P_q)
        prod_disp = poly_q_mul_nf(prod_disp, fac_d, P_q)
        check_only_three_power_denominators(fac_d, "displayed S_0 factor")
    require(prod_chart == prod_disp, "Displayed golden S_0 factors do not multiply to chart S_0(q)")

    D_char0 = [fmpq_poly([1])]
    for fac, exp in zip(factors_disp, EXPECTED_EXPONENTS, strict=True):
        cur_pow = [fmpq_poly([1])]
        for _ in range(exp):
            cur_pow = poly_q_mul_nf(cur_pow, fac, P_q)
        D_char0 = poly_q_mul_nf(D_char0, cur_pow, P_q)
    require(len(D_char0) - 1 == 916, f"Expected deg(D) == 916, got {len(D_char0) - 1}")
    check_only_three_power_denominators(D_char0, "boundary product D(q)")

    rec = reconstruct_scale_resultants_char0(GOLDEN_MINPOLY_ASC, char0["G_int_dicts"], M_phi)
    R34_nf = [fmpq_poly(list(vec)) for vec in rec["R34_q"]]
    R35_nf = [fmpq_poly(list(vec)) for vec in rec["R35_q"]]
    require(
        (len(R34_nf) - 1, len(R35_nf) - 1) == (3220, 3396),
        f"Unexpected characteristic-zero resultant degrees: {(len(R34_nf) - 1, len(R35_nf) - 1)}",
    )

    Q34_nf = poly_q_div_monic_nf(R34_nf, D_char0, P_q)
    Q35_nf = poly_q_div_monic_nf(R35_nf, D_char0, P_q)
    require(
        (len(Q34_nf) - 1, len(Q35_nf) - 1) == (2304, 2480),
        f"Unexpected characteristic-zero quotient degrees: {(len(Q34_nf) - 1, len(Q35_nf) - 1)}",
    )
    check_only_three_power_denominators(Q34_nf, "Q_{34}(q)")
    check_only_three_power_denominators(Q35_nf, "Q_{35}(q)")

    Q34_mod89 = reduce_poly_q_mod_prime(Q34_nf, GOLDEN_PRIME, GOLDEN_PHI_MOD)
    Q35_mod89 = reduce_poly_q_mod_prime(Q35_nf, GOLDEN_PRIME, GOLDEN_PHI_MOD)
    require(
        (Q34_mod89.degree(), Q35_mod89.degree()) == (2304, 2480),
        "Reduction modulo (89, phi - 10) failed to preserve quotient degrees",
    )
    g = Q34_mod89.gcd(Q35_mod89)
    require(g.degree() == 0 and g != 0, "Golden-ratio resultant quotients are not coprime mod 89")

    # Cross-check against independent direct mod-89 elimination
    mod_replay = eliminate_w_and_h(GOLDEN_PRIME, (-1 - GOLDEN_PHI_MOD, GOLDEN_PHI_MOD, 1), "proportional")
    D_mod89 = reduce_poly_q_mod_prime(D_char0, GOLDEN_PRIME, GOLDEN_PHI_MOD)
    q34_direct, r34_direct = divmod(mod_replay["R34"], D_mod89)
    q35_direct, r35_direct = divmod(mod_replay["R35"], D_mod89)
    require(r34_direct == 0 and r35_direct == 0, "Direct mod-89 boundary division failed")
    s34 = nmod(int(q34_direct[2304]), GOLDEN_PRIME) / nmod(int(Q34_mod89[2304]), GOLDEN_PRIME)
    s35 = nmod(int(q35_direct[2480]), GOLDEN_PRIME) / nmod(int(Q35_mod89[2480]), GOLDEN_PRIME)
    require(
        Q34_mod89 * int(s34) == q34_direct and Q35_mod89 * int(s35) == q35_direct,
        "Reconstructed char-0 quotients disagree with direct mod-89 replay",
    )

    print(
        f"PASS  Golden-ratio characteristic-zero audit (Q(phi), {rec['num_primes']} split primes, "
        f"{rec['modulus_bits']} CRT bits + mod 89): "
        "G degrees [(122, 8), (192, 14), (214, 14)], "
        "R degrees (3220, 3396), D degree 916 (3-power denominators only), "
        "Q degrees (2304, 2480), gcd mod 89 = 1."
    )


if __name__ == "__main__":
    main()
