"""Replay the exact characteristic-zero independent-column finite-triangle audit (`saari_equal_mass.tex`).

Verifies every characteristic-zero, height-bound, CRT-reconstruction, and
local-ring claim of saari_equal_mass.tex (`The independent-column profiles are impossible`, L4588-4650):
- verifies `P(A)` of degree `12` is monic and irreducible over `Q` with simple root
  `A = 100` modulo `113`, and computes `M = max_{0 <= j <= 22} ||A^j mod P||_1`,
- constructs `F_2..F_5` and primitive integral `G_3, G_4, G_5` directly over
  `Q[A]/(P)`, verifying `(q, h)` degrees `(122, 8), (192, 14), (216, 14)`,
- computes the exact integer height bounds `22! * M^21 * ||G_3||_1^14 * ||G_j||_1^8`
  and reconstructs the exact integral scale resultants `R_{34}, R_{35}` in `Z[A]/(P)[q]`
  across completely split primes (`prod p_k > 2 * bound`) via `12 x 12` Vandermonde
  inversion and `4096`-slope evaluation/interpolation (with full `22 x 22` Sylvester
  fallback and fresh-slope verification), confirming characteristic-zero degrees `(3220, 3412)`,
- rescales the slope by `9` (`u = 9 q`) so all `7` boundary factors of `S_0` become
  monic integral polynomials in `Z[A]/(P)[u]`, divides out the exact common boundary
  product of degree `916` (`(1,24),(1,24),(1,16),(2,144),(2,136),(2,136),(4,5)`)
  in characteristic zero, and confirms quotient degrees `(2304, 2496)`, and
- verifies degree preservation and `gcd = 1` upon reduction at `(113, A -> 100)`.
"""

from collections import Counter

from flint import fmpz_mpoly_ctx, fmpz_poly, nmod, nmod_mat, nmod_poly
import sympy as sp

from finite_triangle_elimination import (
    eliminate_w_and_h,
    find_split_primes,
    generate_conic_chart_char0,
    reconstruct_scale_resultants_char0,
)
from finite_triangle_jets import INDEPENDENT_MINPOLY_COEFFS
from rectangle_pilot import require


INDEPENDENT_MINPOLY_ASC = tuple(int(c) for c in reversed(INDEPENDENT_MINPOLY_COEFFS))
INDEPENDENT_PRIME = 113
INDEPENDENT_ROOT = 100
SLOPE_RESCALE = 9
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


def rescale_s0_factor_to_monic_int(fac_nf, scale):
    """Transform monic `S_i(q)` in `Q[A]/(P)[q]` to `scale^d S_i(u / scale)` in `Z[A]/(P)[u]`."""
    deg_q = len(fac_nf) - 1
    out = []
    for eq, coeff_q in enumerate(fac_nf):
        mult = scale ** (deg_q - eq)
        scaled = coeff_q * mult
        int_coeffs = []
        for a in range(scaled.degree() + 1):
            c = scaled[a]
            require(int(c.q) == 1, f"Rescaled boundary factor not integral at u^{eq}, A^{a}: denom={c.q}")
            int_coeffs.append(int(c.p))
        out.append(fmpz_poly(int_coeffs))
    require(out[deg_q] == fmpz_poly([1]), "Rescaled boundary factor must be monic in u")
    return out


def rescale_int_poly_q(R_vec_list, scale):
    """Transform `R(q)` in `Z[A]/(P)[q]` to `scale^deg R(u / scale)` in `Z[A]/(P)[u]`."""
    deg_q = len(R_vec_list) - 1
    out = []
    pow_s = 1
    # Store powers scale^(deg_q - eq)
    pows = [1] * (deg_q + 1)
    for k in range(1, deg_q + 1):
        pows[k] = pows[k - 1] * scale
    for eq, vec in enumerate(R_vec_list):
        mult = pows[deg_q - eq]
        out.append(fmpz_poly([c * mult for c in vec]))
    return out


def poly_u_mul_int(A_u, B_u, P_z):
    ZERO = fmpz_poly([])
    out = [ZERO] * (len(A_u) + len(B_u) - 1)
    for i, ca in enumerate(A_u):
        if ca == ZERO:
            continue
        for j, cb in enumerate(B_u):
            if cb != ZERO:
                out[i + j] = (out[i + j] + ca * cb) % P_z
    while len(out) > 1 and out[-1] == ZERO:
        out.pop()
    return out


def poly_u_pow_int(base_u, exp, P_z):
    res = [fmpz_poly([1])]
    cur = base_u
    e = int(exp)
    while e > 0:
        if e & 1:
            res = poly_u_mul_int(res, cur, P_z)
        e >>= 1
        if e:
            cur = poly_u_mul_int(cur, cur, P_z)
    return res


def exact_div_monic_int_u_certified(R34_u, R35_u, D_u):
    """Divide `(R34_u, R35_u)` by monic `D_u` in `Z[A]/(P)[u]` and certify `R == Q * D` in C.

    Candidate quotients `(Q34_u, Q35_u)` in `Z[A]/(P)[u]` are reconstructed across
    completely split primes via exact `nmod_poly` division and `12 x 12` Vandermonde
    inversion, then unconditionally certified in characteristic zero by verifying
    `R34_u - Q34_u * D_u == 0 (mod P(A))` and `R35_u - Q35_u * D_u == 0 (mod P(A))`
    in FLINT C `fmpz_mpoly` (since `D_u` is monic in `u`, it is a non-zero-divisor
    in `(Z[A]/(P))[u]`, so `R == Q * D` uniquely certifies exact divisibility and `Q`).
    """
    degP = len(INDEPENDENT_MINPOLY_ASC) - 1
    degQ34 = len(R34_u) - len(D_u)
    degQ35 = len(R35_u) - len(D_u)
    require(degQ34 >= 0 and degQ35 >= 0, "Dividend degree below boundary degree")

    # Estimate bits needed for Q_u (~16,000 bits covers 9^2496 * ||R||_inf)
    max_r_bits = max(
        max(( abs(int(c[a])).bit_length() for a in range(c.degree() + 1) ), default=0)
        for poly_u in (R34_u, R35_u)
        for c in poly_u
    )
    target_bits = max_r_bits + 4096
    primes_and_roots, _ = find_split_primes(INDEPENDENT_MINPOLY_ASC, 1 << target_bits, start_above=1 << 58)

    def unpack_poly_u(poly_u):
        return [
            [int(cz[a]) if a <= cz.degree() else 0 for cz in poly_u]
            for a in range(degP)
        ]

    R34_int_mat = unpack_poly_u(R34_u)
    R35_int_mat = unpack_poly_u(R35_u)
    D_int_mat = unpack_poly_u(D_u)

    def eval_unpacked_at_roots(int_mat, p, V_mat):
        C_mod = nmod_mat([[v % p for v in row] for row in int_mat], p)
        eval_mat = V_mat * C_mod
        deg_u_p1 = eval_mat.ncols()
        return [nmod_poly([int(eval_mat[m, eu]) for eu in range(deg_u_p1)], p) for m in range(degP)]

    acc34 = [[0] * (degQ34 + 1) for _ in range(degP)]
    acc35 = [[0] * (degQ35 + 1) for _ in range(degP)]
    mod_so_far = 1
    for p, roots in primes_and_roots:
        V_mat = nmod_mat([[pow(rv, a, p) for a in range(degP)] for rv in roots], p)
        r34_at = eval_unpacked_at_roots(R34_int_mat, p, V_mat)
        r35_at = eval_unpacked_at_roots(R35_int_mat, p, V_mat)
        d_at = eval_unpacked_at_roots(D_int_mat, p, V_mat)
        q34_rows = []
        q35_rows = []
        for m in range(degP):
            q34_m, rem34_m = divmod(r34_at[m], d_at[m])
            q35_m, rem35_m = divmod(r35_at[m], d_at[m])
            require(rem34_m == 0 and rem35_m == 0, "Boundary polynomial D_u failed to divide R_u at split prime")
            q34_rows.append([int(q34_m[e]) if e <= q34_m.degree() else 0 for e in range(degQ34 + 1)])
            q35_rows.append([int(q35_m[e]) if e <= q35_m.degree() else 0 for e in range(degQ35 + 1)])
        V_inv = V_mat.inv()
        C34 = V_inv * nmod_mat(q34_rows, p)
        C35 = V_inv * nmod_mat(q35_rows, p)
        if mod_so_far == 1:
            for a in range(degP):
                for e in range(degQ34 + 1):
                    acc34[a][e] = int(C34[a, e])
                for e in range(degQ35 + 1):
                    acc35[a][e] = int(C35[a, e])
            mod_so_far = p
        else:
            inv_m = pow(mod_so_far % p, p - 2, p)
            for a in range(degP):
                row34 = acc34[a]
                for e in range(degQ34 + 1):
                    diff = ((int(C34[a, e]) - row34[e]) % p) * inv_m % p
                    if diff:
                        row34[e] += diff * mod_so_far
                row35 = acc35[a]
                for e in range(degQ35 + 1):
                    diff = ((int(C35[a, e]) - row35[e]) % p) * inv_m % p
                    if diff:
                        row35[e] += diff * mod_so_far
            mod_so_far *= p

    half_mod = mod_so_far // 2

    def build_q_list(acc, degQ):
        out = []
        for e in range(degQ + 1):
            vec = []
            for a in range(degP):
                val = acc[a][e]
                if val > half_mod:
                    val -= mod_so_far
                vec.append(val)
            out.append(fmpz_poly(vec))
        return out

    Q34_u = build_q_list(acc34, degQ34)
    Q35_u = build_q_list(acc35, degQ35)

    # Unconditional characteristic-zero verification: R_u - Q_u * D_u == 0 in Z[A, u] / (P(A))
    ctx_zu = fmpz_mpoly_ctx.get(("A", "u"), "lex")
    P_mp = ctx_zu.from_dict({(a, 0): c for a, c in enumerate(INDEPENDENT_MINPOLY_ASC) if c})

    def list_to_mp(poly_u):
        d = {}
        for eu, cz in enumerate(poly_u):
            for ea in range(cz.degree() + 1):
                val = int(cz[ea])
                if val:
                    d[(ea, eu)] = val
        return ctx_zu.from_dict(d) if d else ctx_zu.constant(0)

    D_mp = list_to_mp(D_u)
    for R_u, Q_u, label in ((R34_u, Q34_u, "R_{34}"), (R35_u, Q35_u, "R_{35}")):
        diff_mp = list_to_mp(R_u) - list_to_mp(Q_u) * D_mp
        if diff_mp != 0 and diff_mp.degrees()[0] >= degP:
            diff_mp = divmod(diff_mp, P_mp)[1]
        require(diff_mp == 0, f"Exact characteristic-zero identity {label} == Q * D failed in Z[A]/(P)[u]")

    return Q34_u, Q35_u


def reduce_u_poly_to_q_mod_prime(poly_u, scale, p, root_mod):
    """Evaluate `u = scale * q, A = root_mod` modulo `p` (dividing out `scale^deg`)."""
    deg_u = len(poly_u) - 1
    inv_scale_deg = pow(pow(scale, deg_u, p), p - 2, p)
    coeffs_q = []
    scale_pow = 1
    for coeff_z in poly_u:
        acc = 0
        for a in range(coeff_z.degree() + 1):
            acc = (acc + (int(coeff_z[a]) % p) * pow(root_mod, a, p)) % p
        coeffs_q.append((acc * scale_pow * inv_scale_deg) % p)
        scale_pow = (scale_pow * scale) % p
    return nmod_poly(coeffs_q, p)


def main():
    M_norm = verify_minpoly_and_power_norm()
    P_z = fmpz_poly(list(INDEPENDENT_MINPOLY_ASC))

    char0 = generate_conic_chart_char0(
        INDEPENDENT_MINPOLY_ASC,
        ((1,), (0, 1), (-1, -1)),
        "independent",
        probe_prime=INDEPENDENT_PRIME,
        probe_root=INDEPENDENT_ROOT,
    )
    require(
        char0["G_degrees"] == [(122, 8), (192, 14), (216, 14)],
        f"Unexpected characteristic-zero G_j degrees: {char0['G_degrees']}",
    )

    rec = reconstruct_scale_resultants_char0(
        INDEPENDENT_MINPOLY_ASC,
        char0["G_int_dicts"],
        M_norm,
    )
    R34_q, R35_q = rec["R34_q"], rec["R35_q"]
    require(
        (len(R34_q) - 1, len(R35_q) - 1) == (3220, 3412),
        f"Unexpected characteristic-zero resultant degrees: {(len(R34_q) - 1, len(R35_q) - 1)}",
    )

    rescaled_factors = [rescale_s0_factor_to_monic_int(fac, SLOPE_RESCALE) for fac in char0["S0_factors_nf"]]
    require(len(rescaled_factors) == 7, f"Expected 7 S_0 factors over Q[A]/(P), got {len(rescaled_factors)}")

    mod_replay = eliminate_w_and_h(
        INDEPENDENT_PRIME,
        (1, INDEPENDENT_ROOT, -1 - INDEPENDENT_ROOT),
        "independent",
    )

    R34_u = rescale_int_poly_q(R34_q, SLOPE_RESCALE)
    R35_u = rescale_int_poly_q(R35_q, SLOPE_RESCALE)
    observed = []
    D_u = [fmpz_poly([1])]
    D_mod113 = nmod_poly([1], INDEPENDENT_PRIME)
    for fac_u in rescaled_factors:
        fac_mod = reduce_u_poly_to_q_mod_prime(fac_u, SLOPE_RESCALE, INDEPENDENT_PRIME, INDEPENDENT_ROOT)
        # Predict candidate common exponent mod 113, then certify exactness in Z[A]/(P)[u]
        e34_m, tmp34 = 0, mod_replay["R34"]
        while tmp34 != 0:
            q_m, r_m = divmod(tmp34, fac_mod)
            if r_m == 0:
                tmp34, e34_m = q_m, e34_m + 1
            else:
                break
        e35_m, tmp35 = 0, mod_replay["R35"]
        while tmp35 != 0:
            q_m, r_m = divmod(tmp35, fac_mod)
            if r_m == 0:
                tmp35, e35_m = q_m, e35_m + 1
            else:
                break
        cand_e = min(e34_m, e35_m)
        D_u = poly_u_mul_int(D_u, poly_u_pow_int(fac_u, cand_e, P_z), P_z)
        D_mod113 = D_mod113 * (fac_mod**cand_e)
        observed.append((len(fac_u) - 1, cand_e))

    Q34_u, Q35_u = exact_div_monic_int_u_certified(R34_u, R35_u, D_u)

    require(
        Counter(observed) == EXPECTED_DEG_EXP,
        f"Unexpected characteristic-zero boundary (deg, exp) multiset: {observed}",
    )
    boundary_deg = sum(d * e for d, e in observed)
    require(boundary_deg == 916, f"Expected boundary degree 916, got {boundary_deg}")
    require(
        (len(Q34_u) - 1, len(Q35_u) - 1) == (2304, 2496),
        f"Unexpected characteristic-zero quotient degrees: {(len(Q34_u) - 1, len(Q35_u) - 1)}",
    )

    Q34_mod113 = reduce_u_poly_to_q_mod_prime(Q34_u, SLOPE_RESCALE, INDEPENDENT_PRIME, INDEPENDENT_ROOT)
    Q35_mod113 = reduce_u_poly_to_q_mod_prime(Q35_u, SLOPE_RESCALE, INDEPENDENT_PRIME, INDEPENDENT_ROOT)
    require(
        (Q34_mod113.degree(), Q35_mod113.degree()) == (2304, 2496),
        "Reduction modulo (113, A - 100) failed to preserve quotient degrees",
    )
    g = Q34_mod113.gcd(Q35_mod113)
    require(g.degree() == 0 and g != 0, "Independent-profile resultant quotients are not coprime mod 113")

    q34_direct, r34_direct = divmod(mod_replay["R34"], D_mod113)
    q35_direct, r35_direct = divmod(mod_replay["R35"], D_mod113)
    require(r34_direct == 0 and r35_direct == 0, "Direct mod-113 boundary division failed")
    s34 = nmod(int(q34_direct[2304]), INDEPENDENT_PRIME) / nmod(int(Q34_mod113[2304]), INDEPENDENT_PRIME)
    s35 = nmod(int(q35_direct[2496]), INDEPENDENT_PRIME) / nmod(int(Q35_mod113[2496]), INDEPENDENT_PRIME)
    require(
        Q34_mod113 * int(s34) == q34_direct and Q35_mod113 * int(s35) == q35_direct,
        "Reconstructed char-0 quotients disagree with direct mod-113 replay",
    )

    b34_bits, b35_bits = (b.bit_length() for b in rec["height_bounds"])
    print(
        f"PASS  Independent-column characteristic-zero audit (Q[A]/(P), M = {M_norm}, "
        f"height bounds ({b34_bits}, {b35_bits}) bits, {rec['num_primes']} split primes, "
        f"{rec['modulus_bits']} CRT bits + mod 113): "
        "G degrees [(122, 8), (192, 14), (216, 14)], "
        "R degrees (3220, 3412), 9-rescaled monic Z[A]/(P)[u] D degree 916, "
        "Q degrees (2304, 2496), gcd mod 113 = 1."
    )


if __name__ == "__main__":
    main()
