"""Generate finite-triangle exterior conic chart numerators and resultant eliminants.

Implements the uniform exterior conic chart `(q, h, w)` and Newtonian Puiseux
marching of saari_equal_mass.tex (`A uniform exterior conic chart`), providing:
1. Exact characteristic-zero generation over `Q[alpha]/(P(alpha))[q, h, w]` of
   `F_2, F_3, F_4, F_5`, the nonvanishing boundary factors of `S(q, h) = h S_0(q)`,
   and the primitive integral angular-momentum eliminants `G_3, G_4, G_5` in
   `Z[alpha]/(P(alpha))[q, h]` with all boundary factors supported on `S` removed.
2. Exact characteristic-zero reconstruction of the `22 x 22` Sylvester scale
   resultants `R_{34}, R_{35}` in `Z[alpha]/(P(alpha))[q]` using the rigorous
   integer height bounds `22! * M^21 * ||G_3||_1^14 * ||G_j||_1^8`, primes at
   which `P` splits completely, Vandermonde root inversion, and `4096`-slope
   evaluation/interpolation (evaluating the full `22 x 22` Sylvester matrix
   whenever `deg_h` drops), together with fresh-slope verification.
3. Fast prime-field specialization (`RatMod`) for modular cross-checks.
"""

from itertools import combinations
from math import factorial, gcd
from multiprocessing import get_context
import os
import sys

from flint import fmpq_mpoly_ctx, fmpq_poly, fmpz, nmod, nmod_mat, nmod_mpoly_ctx, nmod_poly
from sympy import nextprime

from rectangle_pilot import require


class RatMod:
    """Reduced rational function `num / den` over `F_p(q, h, w)` backed by FLINT `nmod_mpoly`."""

    __slots__ = ("num", "den")

    def __init__(self, num, den=None):
        if den is None:
            self.num = num
            self.den = num.context().constant(1)
            return
        if num == 0:
            self.num = num
            self.den = num.context().constant(1)
            return
        g = num.gcd(den)
        if g != 1:
            num = num // g
            den = den // g
        lc = den.coeffs()[0]
        if lc != 1:
            mod_p = int(den.context().modulus())
            inv_lc = int(nmod(1, mod_p) / nmod(lc, mod_p))
            num = num * inv_lc
            den = den * inv_lc
        self.num = num
        self.den = den

    def __add__(self, other):
        if not isinstance(other, RatMod):
            other = RatMod(self.num.context().constant(int(other)))
        if self.num == 0:
            return other
        if other.num == 0:
            return self
        if self.den == other.den:
            return RatMod(self.num + other.num, self.den)
        g = self.den.gcd(other.den)
        d1 = self.den // g
        d2 = other.den // g
        return RatMod(self.num * d2 + other.num * d1, d1 * other.den)

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self):
        return RatMod(-self.num, self.den)

    def __sub__(self, other):
        if not isinstance(other, RatMod):
            other = RatMod(self.num.context().constant(int(other)))
        return self.__add__(-other)

    def __rsub__(self, other):
        return (-self).__add__(other)

    def __mul__(self, other):
        if not isinstance(other, RatMod):
            c = int(other)
            if c == 0:
                return RatMod(self.num.context().constant(0))
            return RatMod(self.num * c, self.den)
        if self.num == 0 or other.num == 0:
            return RatMod(self.num.context().constant(0))
        g1 = self.num.gcd(other.den)
        g2 = other.num.gcd(self.den)
        return RatMod((self.num // g1) * (other.num // g2), (self.den // g2) * (other.den // g1))

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        if not isinstance(other, RatMod):
            p = int(self.num.context().modulus())
            inv_c = int(nmod(1, p) / nmod(int(other), p))
            return RatMod(self.num * inv_c, self.den)
        return self * RatMod(other.den, other.num)


def generate_conic_chart_polynomials(prime, z_vals, mode):
    """Build `F_2, F_3, F_4, F_5` and denominator polynomials in `F_p[q, h, w]`."""
    F = lambda v: nmod(int(v) % prime, prime)
    ctx = nmod_mpoly_ctx.get(("q", "h", "w"), prime)
    q_var, h_var, w_var = ctx.gens()
    R_const = lambda v: RatMod(ctx.constant(int(F(v))))
    q = RatMod(q_var)
    h = RatMod(h_var)
    w = RatMod(w_var)
    ZERO = R_const(0)
    ONE = R_const(1)
    inv2 = F(1) / F(2)
    inv3 = F(1) / F(3)

    z1, z2, z3 = F(z_vals[0]), F(z_vals[1]), F(z_vals[2])
    require(z1 + z2 + z3 == 0, "Leading reciprocal roots must sum to zero")
    b1sq, b2sq, b3sq = F(1) / (z1 * z1), F(1) / (z2 * z2), F(1) / (z3 * z3)
    k1, k2, k3 = z1**3, z2**3, z3**3

    if mode == "proportional":
        dx0 = F(1)
        dx1 = (b3sq - b1sq - b2sq) / (F(2) * b1sq)
        dx2 = -dx0 - dx1
        dy0, dy1, dy2 = b1sq * dx0, b1sq * dx1, b1sq * dx2
    elif mode == "independent":
        raw_dy = [k1 * (k2 - k3), k2 * (k3 - k1), k3 * (k1 - k2)]
        raw_dx = [b1sq / raw_dy[0], b2sq / raw_dy[1], b3sq / raw_dy[2]]
        sc = F(1) / raw_dx[0]
        dx0, dx1, dx2 = raw_dx[0] * sc, raw_dx[1] * sc, raw_dx[2] * sc
        dy0, dy1, dy2 = raw_dy[0] / sc, raw_dy[1] / sc, raw_dy[2] / sc
    else:
        raise ValueError(f"Unknown profile mode: {mode}")

    def diffs_to_centered(d0, d1):
        c0 = (-F(2) * d0 - d1) * inv3
        c1 = c0 + d0
        c2 = c1 + d1
        return [c0, c1, c2]

    X0_f = diffs_to_centered(dx0, dx1)
    Y0_f = diffs_to_centered(dy0, dy1)
    k_mat = [[F(0), k1, k3], [k1, F(0), k2], [k3, k2, F(0)]]
    DX0_f = [sum(k_mat[i][j] * (X0_f[j] - X0_f[i]) for j in range(3) if j != i) for i in range(3)]
    DY0_f = [sum(k_mat[i][j] * (Y0_f[j] - Y0_f[i]) for j in range(3) if j != i) for i in range(3)]
    B_pair = sum(X0_f[i] * Y0_f[i] for i in range(3))
    c_param = (X0_f[2] - X0_f[0]) / (X0_f[2] - X0_f[1])
    require(c_param != F(0) and c_param != F(1), "Invalid conic parameter c")

    X0 = [R_const(v) for v in X0_f]
    Y0 = [R_const(v) for v in Y0_f]
    ea = [R_const(1), R_const(-1), ZERO]
    eb = [ZERO, R_const(1), R_const(-1)]

    denom = ONE - int(c_param) * (q * q)
    u_ext = (int(F(2) * c_param) * q - int(c_param) * (q * q) - ONE) / denom
    v_ext = (ONE + int(c_param) * (q * q) - int(F(2)) * q) / denom
    b_ext = (h * h) * (u_ext * u_ext - ONE) / int(X0_f[2] - X0_f[0])
    a_ext = R_const(X0_f[2]) + (h * h) / b_ext

    ext_len = [h * u_ext, h * v_ext, h]
    ext_k = [ONE / length for length in ext_len]

    mu = F(3) / F(4)
    Vp_val = w / (b_ext * int(mu))
    Vm_val = (-R_const(B_pair) - w) / (a_ext * int(mu))

    N = 7
    X = [None] * N
    Y = [None] * N
    Wp = [ZERO] * N
    Wm = [ZERO] * N
    X[0] = X0[:]
    Y[0] = Y0[:]
    Wp[0], Wm[0] = a_ext, b_ext
    Wp[2], Wm[2] = Vp_val, Vm_val
    X[1] = [R_const(-F(4) * v) for v in DX0_f]
    Y[1] = [R_const(F(4) * inv3 * v) for v in DY0_f]

    def ps_mul(A_seq, B_seq, M):
        out = []
        for m in range(M):
            acc = ZERO
            for j in range(m + 1):
                acc = acc + A_seq[j] * B_seq[m - j]
            out.append(acc)
        return out

    def ps_inv_pow(S_seq, lead_inv, alpha, M):
        invS0 = ONE / S_seq[0]
        u_seq = [S_seq[m] * invS0 for m in range(M)]
        g = [ZERO] * M
        g[0] = ONE
        for m in range(1, M):
            acc = ZERO
            for j in range(m):
                coeff = int(F(j) + inv2 * F(m - j))
                acc = acc + (g[j] * u_seq[m - j]) * coeff
            g[m] = (-acc) / int(F(m))
        g1 = [lead_inv * val for val in g]
        if alpha == 1:
            return g1
        return ps_mul(ps_mul(g1, g1, M), g1, M)

    edges_int = [(0, 1, R_const(z1)), (1, 2, R_const(z2)), (2, 0, R_const(z3))]

    def int_forces_and_pot(M):
        Fp = [[ZERO] * 3 for _ in range(M)]
        Fm = [[ZERO] * 3 for _ in range(M)]
        U_in = [ZERO] * M
        for i, j, zij in edges_int:
            dX = [X[m][j] - X[m][i] for m in range(M)]
            dY = [Y[m][j] - Y[m][i] for m in range(M)]
            prod_XY = ps_mul(dX, dY, M)
            inv_r1 = ps_inv_pow(prod_XY, zij, 1, M)
            inv_r3 = ps_inv_pow(prod_XY, zij, 3, M)
            for m in range(M):
                U_in[m] = U_in[m] + inv_r1[m]
            tp = ps_mul(dX, inv_r3, M)
            tm = ps_mul(dY, inv_r3, M)
            for m in range(M):
                Fp[m][i] = Fp[m][i] + tp[m]
                Fp[m][j] = Fp[m][j] - tp[m]
                Fm[m][i] = Fm[m][i] + tm[m]
                Fm[m][j] = Fm[m][j] - tm[m]
        return Fp, Fm, U_in

    def ext_forces_and_pot(M):
        Fp_i4 = [[ZERO] * M for _ in range(3)]
        Fm_i4 = [[ZERO] * M for _ in range(3)]
        U_ex = [ZERO] * M
        for i in range(3):
            dWp = [Wp[m] - X[m][i] for m in range(M)]
            dWm = [Wm[m] - (Y[m - 2][i] if m >= 2 else ZERO) for m in range(M)]
            sq = ps_mul(dWp, dWm, M)
            inv_r1 = ps_inv_pow(sq, ext_k[i], 1, M)
            inv_r3 = ps_inv_pow(sq, ext_k[i], 3, M)
            for m in range(M):
                U_ex[m] = U_ex[m] + inv_r1[m]
            tp = ps_mul(dWp, inv_r3, M)
            tm = ps_mul(dWm, inv_r3, M)
            for m in range(M):
                Fp_i4[i][m] = tp[m]
                Fm_i4[i][m] = tm[m]
        ddot_Wp = [-(Fp_i4[0][m] + Fp_i4[1][m] + Fp_i4[2][m]) * int(F(4) * inv3) for m in range(M)]
        ddot_Wm = [-(Fm_i4[0][m] + Fm_i4[1][m] + Fm_i4[2][m]) * int(F(4) * inv3) for m in range(M)]
        sum_p = [(Fp_i4[0][m] + Fp_i4[1][m] + Fp_i4[2][m]) * int(inv3) for m in range(M)]
        sum_m = [(Fm_i4[0][m] + Fm_i4[1][m] + Fm_i4[2][m]) * int(inv3) for m in range(M)]
        F_ext_p = [[Fp_i4[i][m] - sum_p[m] for i in range(3)] for m in range(M)]
        F_ext_m = [[Fm_i4[i][m] - sum_m[m] for i in range(3)] for m in range(M)]
        return ddot_Wp, ddot_Wm, F_ext_p, F_ext_m, U_ex

    _, Fm2, _ = int_forces_and_pot(2)
    ddot_Wp0, ddot_Wm0, _, F_ext_m0, _ = ext_forces_and_pot(1)
    Y[2] = [(Fm2[1][i] + F_ext_m0[0][i]) * int(inv2) for i in range(3)]
    Wp[4] = ddot_Wp0[0] * int(inv2)
    Wm[4] = ddot_Wm0[0] * int(inv2)

    X[2] = [ZERO, ZERO, ZERO]
    _, _, U_in3 = int_forces_and_pot(3)
    _, _, _, _, U_ex2 = ext_forces_and_pot(2)
    v0_U = U_in3[2] + U_ex2[1]
    v0_I = (
        sum((X[0][i] * Y[2][i] + X[1][i] * Y[1][i] for i in range(3)), ZERO)
        + (Wp[0] * Wm[4] + Wp[2] * Wm[2] + Wp[4] * Wm[0]) * int(mu)
    )

    m00 = int(Y0_f[0] - Y0_f[1])
    m01 = int(Y0_f[1] - Y0_f[2])
    X[2] = ea
    _, _, U_in3_a = int_forces_and_pot(3)
    va_U = (U_in3_a[2] + U_ex2[1]) - v0_U
    X[2] = eb
    _, _, U_in3_b = int_forces_and_pot(3)
    vb_U = (U_in3_b[2] + U_ex2[1]) - v0_U
    require(va_U.den == 1 and vb_U.den == 1, "Linear [tau] U system had non-scalar coefficients")
    m10 = int(va_U.num.coeffs()[0]) if va_U.num != 0 else 0
    m11 = int(vb_U.num.coeffs()[0]) if vb_U.num != 0 else 0
    detM = F(m00 * m11 - m01 * m10)
    require(detM != 0, "Linear system for X_2 is singular")
    inv_detM = F(1) / detM
    ca = ((-v0_I) * int(F(m11)) - (-v0_U) * int(F(m01))) * int(inv_detM)
    cb = ((-v0_U) * int(F(m00)) - (-v0_I) * int(F(m10))) * int(inv_detM)
    X[2] = [ca, cb - ca, -cb]

    for k in range(3, N):
        Fpk, Fmk, _ = int_forces_and_pot(k)
        ddot_Wpk, ddot_Wmk, F_ext_pk, F_ext_mk, _ = ext_forces_and_pot(k - 1)
        sc_X = int(F(4) / F(k * (k - 2)))
        sc_Y = int(F(4) / F((k + 2) * k))
        X[k] = [(Fpk[k - 1][i] + (F_ext_pk[k - 4][i] if k >= 4 else ZERO)) * sc_X for i in range(3)]
        Y[k] = [(Fmk[k - 1][i] + F_ext_mk[k - 2][i]) * sc_Y for i in range(3)]
        if k + 2 < N:
            Wp[k + 2] = ddot_Wpk[k - 2] * sc_Y
            Wm[k + 2] = ddot_Wmk[k - 2] * sc_Y

    _, _, U_in_full = int_forces_and_pot(N)
    _, _, _, _, U_ex_full = ext_forces_and_pot(N - 1)
    U_rats = [U_in_full[m + 1] + U_ex_full[m] for m in (2, 3, 4, 5)]
    F_polys = [r.num for r in U_rats]
    D_polys = [r.den for r in U_rats]
    return ctx, F_polys, D_polys


def sylvester_resultant_w(A, B, ctx2):
    """Resultant of `A, B` in `F_p[q, h][w]` with respect to `w`."""
    degA = A.degrees()[2]
    degB = B.degrees()[2]
    cA = [ctx2.constant(0) for _ in range(degA + 1)]
    cB = [ctx2.constant(0) for _ in range(degB + 1)]
    dA = [{} for _ in range(degA + 1)]
    for (eq, eh, ew), coeff in zip(A.monoms(), A.coeffs()):
        dA[ew][(eq, eh)] = coeff
    for ew in range(degA + 1):
        if dA[ew]:
            cA[ew] = ctx2.from_dict(dA[ew])
    dB = [{} for _ in range(degB + 1)]
    for (eq, eh, ew), coeff in zip(B.monoms(), B.coeffs()):
        dB[ew][(eq, eh)] = coeff
    for ew in range(degB + 1):
        if dB[ew]:
            cB[ew] = ctx2.from_dict(dB[ew])
    require(degA == 2, f"Expected deg_w(F_2) == 2, got {degA}")
    a2, a1, a0 = cA[2], cA[1], cA[0]
    if degB == 2:
        b2, b1, b0 = cB[2], cB[1], cB[0]
        return (a2 * b0 - a0 * b2) ** 2 - (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1)
    require(degB == 4, f"Unexpected deg_w == {degB}")
    M = [[ctx2.constant(0)] * 6 for _ in range(6)]
    for i in range(4):
        M[i][i] = a2
        M[i][i + 1] = a1
        M[i][i + 2] = a0
    for i in range(2):
        for j in range(5):
            M[4 + i][j + i] = cB[4 - j]
    prev = ctx2.constant(1)
    sign = 1
    for k in range(5):
        if M[k][k] == 0:
            for r in range(k + 1, 6):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    sign = -sign
                    break
        piv = M[k][k]
        for i in range(k + 1, 6):
            for j in range(k + 1, 6):
                num = M[i][j] * piv - M[i][k] * M[k][j]
                M[i][j] = num // prev if k > 0 else num
        prev = piv
    return M[5][5] * sign


def eliminate_w_and_h(prime, z_vals, mode):
    """Compute `(G_3, G_4, G_5)`, `(R_{34}, R_{35})`, boundary factors, and quotients mod `prime`."""
    _, F_polys, D_polys = generate_conic_chart_polynomials(prime, z_vals, mode)
    ctx2 = nmod_mpoly_ctx.get(("q", "h"), prime)
    _, h2 = ctx2.gens()

    S_factors = []
    for dp in D_polys:
        dd = {(eq, eh): c for (eq, eh, _), c in zip(dp.monoms(), dp.coeffs())}
        poly2 = ctx2.from_dict(dd)
        for fac, _ in poly2.factor()[1]:
            if all(fac != existing for existing in S_factors):
                S_factors.append(fac)
    if all(h2 != f for f in S_factors):
        S_factors.append(h2)

    G_list = []
    for Fj in F_polys[1:]:
        rawG = sylvester_resultant_w(F_polys[0], Fj, ctx2)
        for sf in S_factors:
            while rawG != 0:
                quo, rem = divmod(rawG, sf)
                if rem == 0:
                    rawG = quo
                else:
                    break
        G_list.append(rawG)

    def poly2_to_qh_coeffs(G):
        deg_q, deg_h = G.degrees()
        buckets = [[0] * (deg_q + 1) for _ in range(deg_h + 1)]
        for (eq, eh), c in zip(G.monoms(), G.coeffs()):
            buckets[eh][eq] = int(c)
        return [nmod_poly(b, prime) for b in buckets]

    cG3 = poly2_to_qh_coeffs(G_list[0])
    cG4 = poly2_to_qh_coeffs(G_list[1])
    cG5 = poly2_to_qh_coeffs(G_list[2])
    require(len(cG3) == 9 and len(cG4) == 15 and len(cG5) == 15,
            "Unexpected h-degrees in G_3, G_4, G_5")

    def bareiss_sylvester_h(cA, cB):
        zero_p = nmod_poly([], prime)
        M = [[zero_p] * 22 for _ in range(22)]
        for i in range(14):
            for j in range(9):
                M[i][i + j] = cA[8 - j]
        for i in range(8):
            for j in range(15):
                M[14 + i][i + j] = cB[14 - j]
        prev = nmod_poly([1], prime)
        sign = 1
        for k in range(21):
            if M[k][k] == zero_p:
                for r in range(k + 1, 22):
                    if M[r][k] != zero_p:
                        M[k], M[r] = M[r], M[k]
                        sign = -sign
                        break
            piv = M[k][k]
            for i in range(k + 1, 22):
                mik = M[i][k]
                for j in range(k + 1, 22):
                    num = M[i][j] * piv - mik * M[k][j]
                    if k > 0:
                        quo, rem = divmod(num, prev)
                        require(rem == zero_p, "Inexact Bareiss division")
                        M[i][j] = quo
                    else:
                        M[i][j] = num
            prev = piv
        return M[21][21] * (sign % prime)

    R34 = bareiss_sylvester_h(cG3, cG4)
    R35 = bareiss_sylvester_h(cG3, cG5)

    S0_uni = []
    for sf in S_factors:
        if sf == h2:
            continue
        dq, dh = sf.degrees()
        require(dh == 0, "Unexpected h-dependent factor in S_0(q)")
        cs = [0] * (dq + 1)
        for (eq, _), c in zip(sf.monoms(), sf.coeffs()):
            cs[eq] = int(c)
        S0_uni.append(nmod_poly(cs, prime))

    return {
        "F_degrees": [fp.degrees() for fp in F_polys],
        "G_degrees": [gp.degrees() for gp in G_list],
        "R34": R34,
        "R35": R35,
        "S0_factors": S0_uni,
    }


def generate_conic_chart_char0(minpoly_asc, z_polys_in_alpha, mode, probe_prime=None, probe_root=None):
    """Build exact characteristic-zero `F_2..F_5`, `S_0` factors, and integral `G_3, G_4, G_5`.

    All arithmetic is performed directly over `Q[alpha]/(P(alpha))` using FLINT
    `fmpq_poly` and `fmpq_mpoly`. When `(probe_prime, probe_root)` is given, it is
    used solely to predict candidate boundary exponents for one-shot characteristic-zero
    division; every division and non-divisibility check is verified in characteristic zero.
    """
    P_q = fmpq_poly(list(minpoly_asc))
    degP = P_q.degree()
    require(degP >= 1 and P_q[degP] == 1, "Minimal polynomial must be monic and nonconstant")
    ONE_nf = fmpq_poly([1])
    ZERO_nf = fmpq_poly([])

    def nf_red(p):
        return p % P_q

    def nf_inv(p):
        p = p % P_q
        g, s, _ = p.xgcd(P_q)
        require(g.degree() == 0 and g != ZERO_nf, "Non-invertible element in Q[alpha]/(P)")
        return (s / g[0]) % P_q

    def nf_div(a, b):
        return nf_red(a * nf_inv(b))

    z1, z2, z3 = [fmpq_poly(list(zp)) % P_q for zp in z_polys_in_alpha]
    require(nf_red(z1 + z2 + z3) == ZERO_nf, "Characteristic-zero reciprocal roots must sum to zero")
    b1sq, b2sq, b3sq = nf_inv(z1 * z1), nf_inv(z2 * z2), nf_inv(z3 * z3)
    k1, k2, k3 = nf_red(z1**3), nf_red(z2**3), nf_red(z3**3)

    if mode == "proportional":
        dx0 = ONE_nf
        dx1 = nf_div(b3sq - b1sq - b2sq, 2 * b1sq)
        dx2 = -dx0 - dx1
        dy0, dy1, dy2 = nf_red(b1sq * dx0), nf_red(b1sq * dx1), nf_red(b1sq * dx2)
    elif mode == "independent":
        raw_dy = [nf_red(k1 * (k2 - k3)), nf_red(k2 * (k3 - k1)), nf_red(k3 * (k1 - k2))]
        raw_dx = [nf_div(b1sq, raw_dy[0]), nf_div(b2sq, raw_dy[1]), nf_div(b3sq, raw_dy[2])]
        sc = nf_inv(raw_dx[0])
        dx0, dx1, dx2 = [nf_red(v * sc) for v in raw_dx]
        dy0, dy1, dy2 = [nf_div(v, sc) for v in raw_dy]
    else:
        raise ValueError(f"Unknown profile mode: {mode}")

    def diffs_to_centered(d0, d1):
        c0 = nf_red((-2 * d0 - d1) / 3)
        return [c0, c0 + d0, c0 + d0 + d1]

    X0_nf = diffs_to_centered(dx0, dx1)
    Y0_nf = diffs_to_centered(dy0, dy1)
    k_mat = [[ZERO_nf, k1, k3], [k1, ZERO_nf, k2], [k3, k2, ZERO_nf]]
    DX0_nf = [nf_red(sum((k_mat[i][j] * (X0_nf[j] - X0_nf[i]) for j in range(3) if j != i), ZERO_nf)) for i in range(3)]
    DY0_nf = [nf_red(sum((k_mat[i][j] * (Y0_nf[j] - Y0_nf[i]) for j in range(3) if j != i), ZERO_nf)) for i in range(3)]
    B_pair_nf = nf_red(sum((X0_nf[i] * Y0_nf[i] for i in range(3)), ZERO_nf))
    c_nf = nf_div(X0_nf[2] - X0_nf[0], X0_nf[2] - X0_nf[1])
    invc_nf = nf_inv(c_nf)
    d31_nf = X0_nf[2] - X0_nf[0]

    ctx = fmpq_mpoly_ctx.get(("alpha", "w", "h", "q"), "lex")
    a_v, w_v, h_v, q_v = ctx.gens()
    ZERO_mp = ctx.constant(0)
    ONE_mp = ctx.constant(1)

    def nf_to_mp(p_nf):
        d = {(deg_a, 0, 0, 0): p_nf[deg_a] for deg_a in range(p_nf.degree() + 1) if p_nf[deg_a] != 0}
        return ctx.from_dict(d) if d else ZERO_mp

    P_mp = nf_to_mp(P_q)

    def mp_red(m):
        if m == ZERO_mp or m.degrees()[0] < degP:
            return m
        return divmod(m, P_mp)[1]

    f0 = h_v
    f1 = q_v
    f2 = q_v - 1
    f3 = q_v - nf_to_mp(invc_nf)
    f4 = q_v**2 - nf_to_mp(invc_nf)
    f5 = q_v**2 - 2 * q_v + nf_to_mp(invc_nf)
    f6 = q_v**2 - nf_to_mp(2 * invc_nf) * q_v + nf_to_mp(invc_nf)
    raw_fa = mp_red(nf_to_mp(X0_nf[2]) * f1 * f2 * f3 - nf_to_mp(d31_nf / 4) * (f4 * f4))
    f7 = mp_red(raw_fa * nf_to_mp(nf_inv(-d31_nf / 4)))

    if mode == "proportional":
        # Over Q(phi) with c = phi, q^2 - 2 q + phi^(-1) = (q - phi)(q + phi - 2).
        require(mp_red((q_v - a_v) * (q_v + a_v - 2) - f5) == ZERO_mp,
                "Unexpected factorization of u_ext numerator over Q(phi)")
        bfacs = [f0, f1, f2, q_v - a_v, f3, q_v + a_v - 2, f4, f6, f7]
    else:
        bfacs = [f0, f1, f2, f3, f4, f5, f6, f7]
    nbf = len(bfacs)

    pow_cache = [{0: ONE_mp} for _ in range(nbf)]

    def get_pow(idx, exp):
        pc = pow_cache[idx]
        if exp not in pc:
            pc[exp] = mp_red(bfacs[idx] ** exp)
        return pc[exp]

    def monic_q_coeffs(poly_q):
        dq = poly_q.degrees()[3]
        qc = [ZERO_mp] * (dq + 1)
        buckets = [{} for _ in range(dq + 1)]
        for (ea, ew, eh, eq), coeff in zip(poly_q.monoms(), poly_q.coeffs()):
            buckets[eq][(ea, ew, eh, 0)] = coeff
        for eq in range(dq + 1):
            if buckets[eq]:
                qc[eq] = ctx.from_dict(buckets[eq])
        require(qc[dq] == ONE_mp, "Expected monic polynomial in q")
        return qc

    def try_div_monic_q(poly, div_poly):
        """Exact polynomial division in `Q[alpha]/(P)[w, h][q]` by monic `div_poly(alpha, q)`."""
        if poly == ZERO_mp:
            return ZERO_mp
        if div_poly.degrees()[0] == 0:
            # Pure rational polynomial in q: FLINT C divmod is already exact in Q[alpha]/(P)[w, h, q]
            quo, rem = divmod(poly, div_poly)
            return quo if rem == ZERO_mp else None
        qc = monic_q_coeffs(div_poly)
        dq = len(qc) - 1
        deg_p = poly.degrees()[3]
        if deg_p < dq:
            return None
        buckets = [{} for _ in range(deg_p + 1)]
        for (ea, ew, eh, eq), c in zip(poly.monoms(), poly.coeffs()):
            buckets[eq][(ea, ew, eh, 0)] = c
        C = [ctx.from_dict(b) if b else ZERO_mp for b in buckets]
        Q = [ZERO_mp] * (deg_p - dq + 1)
        for j in range(deg_p, dq - 1, -1):
            cj = C[j]
            if cj != ZERO_mp:
                Q[j - dq] = cj
                for m in range(dq):
                    if qc[m] != ZERO_mp:
                        C[j - dq + m] = mp_red(C[j - dq + m] - cj * qc[m])
        if any(C[m] != ZERO_mp for m in range(dq)):
            return None
        out_dict = {}
        for eq, qpoly in enumerate(Q):
            if qpoly != ZERO_mp:
                for (ea, ew, eh, _), c in zip(qpoly.monoms(), qpoly.coeffs()):
                    out_dict[(ea, ew, eh, eq)] = c
        return ctx.from_dict(out_dict) if out_dict else ZERO_mp

    probe_ctx = nmod_mpoly_ctx.get(("q", "h", "w"), probe_prime) if probe_prime is not None else None

    def reduce_to_probe(poly):
        p = probe_prime
        r = probe_root % p
        r_pows = [pow(r, k, p) for k in range(degP)]
        d = {}
        for (ea, ew, eh, eq), coeff in zip(poly.monoms(), poly.coeffs()):
            num_m = int(coeff.p) % p
            den_m = int(coeff.q) % p
            val = (num_m * pow(den_m, p - 2, p) * r_pows[ea]) % p
            if val:
                key = (eq, eh, ew)
                d[key] = (d.get(key, 0) + val) % p
        d = {k: v for k, v in d.items() if v}
        return probe_ctx.from_dict(d) if d else probe_ctx.constant(0)

    probe_bfacs = [reduce_to_probe(bf) for bf in bfacs] if probe_prime is not None else None

    def strip_boundary_factors(poly, max_exps=None):
        """Strip all powers of `bfacs` dividing `poly` in exact characteristic zero."""
        if poly == ZERO_mp:
            return ZERO_mp, (0,) * nbf
        removed = [0] * nbf
        # Factor 0 is h_v: strip exact minimum h-exponent in one pass
        monoms = poly.monoms()
        min_h = min(eh for (_, _, eh, _) in monoms)
        if max_exps is not None:
            min_h = min(min_h, max_exps[0])
        if min_h > 0:
            poly = ctx.from_dict({(ea, ew, eh - min_h, eq): c for (ea, ew, eh, eq), c in zip(monoms, poly.coeffs())})
            removed[0] = min_h

        p_poly_cur = reduce_to_probe(poly) if probe_prime is not None else None
        for idx in range(1, nbf):
            cap = max_exps[idx] if max_exps is not None else None
            if cap == 0:
                continue
            mod_val = None
            if p_poly_cur is not None and p_poly_cur != 0:
                mod_val = 0
                p_fac = probe_bfacs[idx]
                while cap is None or mod_val < cap:
                    q_mod, r_mod = divmod(p_poly_cur, p_fac)
                    if r_mod == 0:
                        p_poly_cur = q_mod
                        mod_val += 1
                    else:
                        break
                cand = mod_val
            else:
                cand = cap if cap is not None else 0

            while cand > 0:
                quo = try_div_monic_q(poly, get_pow(idx, cand))
                if quo is not None:
                    poly = quo
                    removed[idx] += cand
                    break
                cand -= 1

            # When p_poly_cur != 0 and removed[idx] == mod_val, the reduced quotient is
            # coprime to probe_bfacs[idx], certifying no higher power of bfacs[idx] divides poly.
            if mod_val is None or removed[idx] < mod_val:
                while cap is None or removed[idx] < cap:
                    quo = try_div_monic_q(poly, bfacs[idx])
                    if quo is not None:
                        poly = quo
                        removed[idx] += 1
                    else:
                        break
        return poly, tuple(removed)

    class RatNF:
        __slots__ = ("num", "exps")

        def __init__(self, num, exps=None):
            num = mp_red(num)
            if num == ZERO_mp:
                self.num = ZERO_mp
                self.exps = (0,) * nbf
            else:
                self.num = num
                self.exps = exps if exps is not None else (0,) * nbf

        def simplify(self):
            if self.num == ZERO_mp:
                return self
            s_num, rem_exps = strip_boundary_factors(self.num, self.exps)
            new_exps = tuple(a - b for a, b in zip(self.exps, rem_exps, strict=True))
            return RatNF(s_num, new_exps)

        def _pow_facs(self, diff_exps):
            res = ONE_mp
            for idx, e in enumerate(diff_exps):
                if e > 0:
                    res = mp_red(res * get_pow(idx, e))
            return res

        def __add__(self, other):
            if self.num == ZERO_mp:
                return other
            if other.num == ZERO_mp:
                return self
            if self.exps == other.exps:
                return RatNF(self.num + other.num, self.exps)
            common = tuple(max(a, b) for a, b in zip(self.exps, other.exps))
            d1 = tuple(c - a for c, a in zip(common, self.exps))
            d2 = tuple(c - b for c, b in zip(common, other.exps))
            return RatNF(mp_red(self.num * self._pow_facs(d1) + other.num * self._pow_facs(d2)), common)

        def __neg__(self):
            return RatNF(-self.num, self.exps)

        def __sub__(self, other):
            return self + (-other)

        def __mul__(self, other):
            if not isinstance(other, RatNF):
                if isinstance(other, (int, fmpz)):
                    return RatNF(ZERO_mp) if other == 0 else RatNF(self.num * int(other), self.exps)
                return RatNF(mp_red(self.num * other), self.exps)
            if self.num == ZERO_mp or other.num == ZERO_mp:
                return RatNF(ZERO_mp)
            return RatNF(mp_red(self.num * other.num), tuple(a + b for a, b in zip(self.exps, other.exps)))

    R_nf = lambda p_nf: RatNF(nf_to_mp(p_nf))
    ZERO, ONE = RatNF(ZERO_mp), RatNF(ONE_mp)

    def make_exps(d):
        e = [0] * nbf
        for k, v in d.items():
            e[k] = v
        return tuple(e)

    if mode == "proportional":
        b_ext = RatNF(mp_red(nf_to_mp(nf_div(fmpq_poly([-4]), d31_nf)) * (f0**2) * f1 * f2 * f3), make_exps({6: 2}))
        a_ext = RatNF(mp_red(nf_to_mp(-d31_nf / 4) * f7), make_exps({1: 1, 2: 1, 4: 1}))
        ext_k = [
            RatNF(f4, make_exps({0: 1, 3: 1, 5: 1})),
            RatNF(-f4, make_exps({0: 1, 7: 1})),
            RatNF(ONE_mp, make_exps({0: 1})),
        ]
        inv_b_ext = RatNF(mp_red(nf_to_mp(-d31_nf / 4) * (f4**2)), make_exps({0: 2, 1: 1, 2: 1, 4: 1}))
        inv_a_ext = RatNF(mp_red(nf_to_mp(nf_div(fmpq_poly([-4]), d31_nf)) * f1 * f2 * f3), make_exps({8: 1}))
    else:
        b_ext = RatNF(mp_red(nf_to_mp(nf_div(fmpq_poly([-4]), d31_nf)) * (f0**2) * f1 * f2 * f3), make_exps({4: 2}))
        a_ext = RatNF(mp_red(nf_to_mp(-d31_nf / 4) * f7), make_exps({1: 1, 2: 1, 3: 1}))
        ext_k = [
            RatNF(f4, make_exps({0: 1, 5: 1})),
            RatNF(-f4, make_exps({0: 1, 6: 1})),
            RatNF(ONE_mp, make_exps({0: 1})),
        ]
        inv_b_ext = RatNF(mp_red(nf_to_mp(-d31_nf / 4) * (f4**2)), make_exps({0: 2, 1: 1, 2: 1, 3: 1}))
        inv_a_ext = RatNF(mp_red(nf_to_mp(nf_div(fmpq_poly([-4]), d31_nf)) * f1 * f2 * f3), make_exps({7: 1}))

    w_rat = RatNF(w_v)
    Vp_val = w_rat * inv_b_ext * nf_to_mp(fmpq_poly([4]) / 3)
    Vm_val = (R_nf(-B_pair_nf) - w_rat) * inv_a_ext * nf_to_mp(fmpq_poly([4]) / 3)
    X0, Y0 = [R_nf(v) for v in X0_nf], [R_nf(v) for v in Y0_nf]

    N = 7
    X, Y, Wp, Wm = [None] * N, [None] * N, [ZERO] * N, [ZERO] * N
    X[0], Y[0] = X0[:], Y0[:]
    Wp[0], Wm[0] = a_ext, b_ext
    Wp[2], Wm[2] = Vp_val, Vm_val
    X[1] = [R_nf(-4 * v) for v in DX0_nf]
    Y[1] = [R_nf((4 * v) / 3) for v in DY0_nf]

    edges_int = [
        (0, 1, R_nf(z1), R_nf(nf_red(z1 * z1))),
        (1, 2, R_nf(z2), R_nf(nf_red(z2 * z2))),
        (2, 0, R_nf(z3), R_nf(nf_red(z3 * z3))),
    ]
    ext_inv_S0 = [ek * ek for ek in ext_k]
    int_state = [{"dX": [], "dY": [], "S": [], "u": [], "g": [], "r1": [], "r12": [], "r3": []} for _ in range(3)]
    ext_state = [{"dWp": [], "dWm": [], "S": [], "u": [], "g": [], "r1": [], "r12": [], "r3": [], "Fp": [], "Fm": []} for _ in range(3)]
    U_in, U_ex = [ZERO] * N, [ZERO] * (N - 1)
    Fp_in, Fm_in = [[ZERO] * 3 for _ in range(N)], [[ZERO] * 3 for _ in range(N)]
    ddot_Wp, ddot_Wm = [ZERO] * (N - 1), [ZERO] * (N - 1)
    F_ext_p, F_ext_m = [[ZERO] * 3 for _ in range(N - 1)], [[ZERO] * 3 for _ in range(N - 1)]
    sc43 = nf_to_mp(fmpq_poly([4]) / 3)
    sc13 = nf_to_mp(fmpq_poly([1]) / 3)
    half_mp = nf_to_mp(fmpq_poly([1]) / 2)
    mu_mp = nf_to_mp(fmpq_poly([3]) / 4)

    def step_int(m):
        for e_idx, (i, j, zij, invS0) in enumerate(edges_int):
            st = int_state[e_idx]
            st["dX"].append(X[m][j] - X[m][i])
            st["dY"].append(Y[m][j] - Y[m][i])
            sm = sum((st["dX"][r] * st["dY"][m - r] for r in range(m + 1)), ZERO)
            st["S"].append(sm)
            st["u"].append(sm * invS0)
            if m == 0:
                st["g"].append(ONE)
            else:
                st["g"].append(
                    -sum(
                        (
                            (st["g"][r] * st["u"][m - r]) * nf_to_mp(fmpq_poly([2 * r + (m - r)]) / (2 * m))
                            for r in range(m)
                        ),
                        ZERO,
                    )
                )
            st["r1"].append(zij * st["g"][m])
            st["r12"].append(sum((st["r1"][r] * st["r1"][m - r] for r in range(m + 1)), ZERO))
            st["r3"].append(sum((st["r12"][r] * st["r1"][m - r] for r in range(m + 1)), ZERO))
            U_in[m] = U_in[m] + st["r1"][m]
            tp = sum((st["dX"][r] * st["r3"][m - r] for r in range(m + 1)), ZERO)
            tm = sum((st["dY"][r] * st["r3"][m - r] for r in range(m + 1)), ZERO)
            Fp_in[m][i] = Fp_in[m][i] + tp
            Fp_in[m][j] = Fp_in[m][j] - tp
            Fm_in[m][i] = Fm_in[m][i] + tm
            Fm_in[m][j] = Fm_in[m][j] - tm

    def step_ext(m):
        for i in range(3):
            st = ext_state[i]
            st["dWp"].append(Wp[m] - X[m][i])
            st["dWm"].append(Wm[m] - (Y[m - 2][i] if m >= 2 else ZERO))
            sm = sum((st["dWp"][r] * st["dWm"][m - r] for r in range(m + 1)), ZERO)
            st["S"].append(sm)
            st["u"].append(sm * ext_inv_S0[i])
            if m == 0:
                st["g"].append(ONE)
            else:
                st["g"].append(
                    -sum(
                        (
                            (st["g"][r] * st["u"][m - r]) * nf_to_mp(fmpq_poly([2 * r + (m - r)]) / (2 * m))
                            for r in range(m)
                        ),
                        ZERO,
                    )
                )
            st["r1"].append(ext_k[i] * st["g"][m])
            st["r12"].append(sum((st["r1"][r] * st["r1"][m - r] for r in range(m + 1)), ZERO))
            st["r3"].append(sum((st["r12"][r] * st["r1"][m - r] for r in range(m + 1)), ZERO))
            U_ex[m] = U_ex[m] + st["r1"][m]
            st["Fp"].append(sum((st["dWp"][r] * st["r3"][m - r] for r in range(m + 1)), ZERO))
            st["Fm"].append(sum((st["dWm"][r] * st["r3"][m - r] for r in range(m + 1)), ZERO))
        sp_tot = ext_state[0]["Fp"][m] + ext_state[1]["Fp"][m] + ext_state[2]["Fp"][m]
        sm_tot = ext_state[0]["Fm"][m] + ext_state[1]["Fm"][m] + ext_state[2]["Fm"][m]
        ddot_Wp[m] = -sp_tot * sc43
        ddot_Wm[m] = -sm_tot * sc43
        sp_avg, sm_avg = sp_tot * sc13, sm_tot * sc13
        for i in range(3):
            F_ext_p[m][i] = ext_state[i]["Fp"][m] - sp_avg
            F_ext_m[m][i] = ext_state[i]["Fm"][m] - sm_avg

    step_int(0)
    step_int(1)
    step_ext(0)
    step_ext(1)
    Y[2] = [((Fm_in[1][i] + F_ext_m[0][i]) * half_mp).simplify() for i in range(3)]
    Wp[4] = (ddot_Wp[0] * half_mp).simplify()
    Wm[4] = (ddot_Wm[0] * half_mp).simplify()

    u_in2_x2zero = ZERO
    for e_idx, (i, j, zij, invS0) in enumerate(edges_int):
        st = int_state[e_idx]
        sm2_0 = st["dX"][0] * (Y[2][j] - Y[2][i]) + st["dX"][1] * st["dY"][1]
        g2_0 = -(
            (st["g"][0] * (sm2_0 * invS0)) * nf_to_mp(fmpq_poly([2]) / 4)
            + (st["g"][1] * st["u"][1]) * nf_to_mp(fmpq_poly([3]) / 4)
        )
        u_in2_x2zero = u_in2_x2zero + zij * g2_0
    v0_U = u_in2_x2zero + U_ex[1]
    v0_I = (
        sum((X[0][i] * Y[2][i] + X[1][i] * Y[1][i] for i in range(3)), ZERO)
        + (Wp[0] * Wm[4] + Wp[2] * Wm[2] + Wp[4] * Wm[0]) * mu_mp
    )
    m00_nf, m01_nf = Y0_nf[0] - Y0_nf[1], Y0_nf[1] - Y0_nf[2]
    m10_nf, m11_nf = (DY0_nf[0] - DY0_nf[1]) / 2, (DY0_nf[1] - DY0_nf[2]) / 2
    detM_inv_nf = nf_inv(nf_red(m00_nf * m11_nf - m01_nf * m10_nf))
    ca = (((-v0_I) * nf_to_mp(m11_nf) - (-v0_U) * nf_to_mp(m01_nf)) * nf_to_mp(detM_inv_nf)).simplify()
    cb = (((-v0_U) * nf_to_mp(m00_nf) - (-v0_I) * nf_to_mp(m10_nf)) * nf_to_mp(detM_inv_nf)).simplify()
    X[2] = [ca, (cb - ca).simplify(), -cb]
    step_int(2)
    step_ext(2)

    for k in range(3, N):
        sc_X = nf_to_mp(fmpq_poly([4]) / (k * (k - 2)))
        sc_Y = nf_to_mp(fmpq_poly([4]) / ((k + 2) * k))
        X[k] = [((Fp_in[k - 1][i] + (F_ext_p[k - 4][i] if k >= 4 else ZERO)) * sc_X).simplify() for i in range(3)]
        Y[k] = [((Fm_in[k - 1][i] + F_ext_m[k - 2][i]) * sc_Y).simplify() for i in range(3)]
        if k + 2 < N:
            Wp[k + 2] = (ddot_Wp[k - 2] * sc_Y).simplify()
            Wm[k + 2] = (ddot_Wm[k - 2] * sc_Y).simplify()
        step_int(k)
        if k < N - 1:
            step_ext(k)

    U_rats = [(U_in[m + 1] + U_ex[m]).simplify() for m in (2, 3, 4, 5)]
    F_polys = [r.num for r in U_rats]

    def w_coeffs(poly, deg_w):
        buckets = [{} for _ in range(deg_w + 1)]
        for (ea, ew, eh, eq), coeff in zip(poly.monoms(), poly.coeffs()):
            buckets[ew][(ea, 0, eh, eq)] = coeff
        return [ctx.from_dict(b) if b else ZERO_mp for b in buckets]

    require(F_polys[0].degrees()[1] == 2, "Expected deg_w(F_2) == 2 in characteristic zero")
    a0, a1, a2 = w_coeffs(F_polys[0], 2)

    def res_w_char0(Fj):
        dw = Fj.degrees()[1]
        if dw == 2:
            b0, b1, b2 = w_coeffs(Fj, 2)
            return mp_red(mp_red(a2 * b0 - a0 * b2) ** 2 - mp_red(a2 * b1 - a1 * b2) * mp_red(a1 * b0 - a0 * b1))
        require(dw == 4, f"Unexpected deg_w == {dw} in characteristic zero")
        b0, b1, b2, b3, b4 = w_coeffs(Fj, 4)
        row4 = [b4, b3, b2, b1, b0, ZERO_mp]
        row5 = [ZERO_mp, b4, b3, b2, b1, b0]
        M_top = [
            [a2, a1, a0, ZERO_mp, ZERO_mp, ZERO_mp],
            [ZERO_mp, a2, a1, a0, ZERO_mp, ZERO_mp],
            [ZERO_mp, ZERO_mp, a2, a1, a0, ZERO_mp],
            [ZERO_mp, ZERO_mp, ZERO_mp, a2, a1, a0],
        ]

        def det4(cols):
            acc = ZERO_mp
            for p0, p1 in combinations(range(4), 2):
                q_cols = [c for c in range(4) if c not in (p0, p1)]
                m01 = mp_red(M_top[0][cols[p0]] * M_top[1][cols[p1]] - M_top[0][cols[p1]] * M_top[1][cols[p0]])
                if m01 == ZERO_mp:
                    continue
                m23 = mp_red(
                    M_top[2][cols[q_cols[0]]] * M_top[3][cols[q_cols[1]]]
                    - M_top[2][cols[q_cols[1]]] * M_top[3][cols[q_cols[0]]]
                )
                if m23 == ZERO_mp:
                    continue
                acc = acc + m01 * m23 * ((-1) ** (p0 + p1 + 1))
            return mp_red(acc)

        total = ZERO_mp
        for c0, c1 in combinations(range(6), 2):
            m45 = mp_red(row4[c0] * row5[c1] - row4[c1] * row5[c0])
            if m45 == ZERO_mp:
                continue
            rem_cols = [c for c in range(6) if c not in (c0, c1)]
            d4 = det4(rem_cols)
            if d4 == ZERO_mp:
                continue
            total = total + mp_red(m45 * d4) * ((-1) ** (c0 + c1 + 1))
        return mp_red(total)

    G_int_dicts = []
    G_degrees = []
    for Fj in F_polys[1:]:
        rawG = res_w_char0(Fj)
        cleanG, _ = strip_boundary_factors(rawG)
        G_degrees.append((cleanG.degrees()[3], cleanG.degrees()[2]))
        monoms = cleanG.monoms()
        coeffs = cleanG.coeffs()
        den_lcm = 1
        for c in coeffs:
            cq = int(c.q)
            den_lcm = (den_lcm * cq) // gcd(den_lcm, cq)
        int_cs = [int(c.p) * (den_lcm // int(c.q)) for c in coeffs]
        content = 0
        for ic in int_cs:
            content = gcd(content, abs(ic))
        require(content > 0, "Zero eliminant G_j in characteristic zero")
        g_dict = {}
        for (ea, ew, eh, eq), ic in zip(monoms, int_cs, strict=True):
            require(ew == 0, "Unexpected w-dependence in G_j")
            g_dict[(ea, eh, eq)] = ic // content
        G_int_dicts.append(g_dict)

    # Extract exact characteristic-zero S_0 factors as lists of fmpq_poly in alpha (ascending in q)
    S0_factors_nf = []
    for bf in bfacs[1:]:
        dq = bf.degrees()[3]
        q_coeffs = [[0] * degP for _ in range(dq + 1)]
        for (ea, ew, eh, eq), c in zip(bf.monoms(), bf.coeffs()):
            require(ew == 0 and eh == 0, "Unexpected w/h dependence in S_0 factor")
            q_coeffs[eq][ea] = c
        S0_factors_nf.append([fmpq_poly(cs) for cs in q_coeffs])

    return {
        "F_degrees": [(fp.degrees()[3], fp.degrees()[2], fp.degrees()[1]) for fp in F_polys],
        "G_degrees": G_degrees,
        "G_int_dicts": G_int_dicts,
        "S0_factors_nf": S0_factors_nf,
        "P_q": P_q,
    }


def _eval_split_prime_worker(args):
    """Worker: evaluate and interpolate `(R_{34}, R_{35}) mod p` at a completely split prime."""
    p, roots, degP, G_by_eh, num_slopes = args
    leaves = [nmod_poly([(-x) % p, 1], p) for x in range(num_slopes)]
    tree = [leaves]
    while len(tree[-1]) > 1:
        cur = tree[-1]
        tree.append([cur[2 * i] * cur[2 * i + 1] for i in range(len(cur) // 2)])

    def multipoint_eval(poly):
        rems = [poly % tree[-1][0]]
        for level in range(len(tree) - 2, -1, -1):
            nxt = []
            nodes = tree[level]
            for idx, r in enumerate(rems):
                nxt.append(r % nodes[2 * idx])
                nxt.append(r % nodes[2 * idx + 1])
            rems = nxt
        return [int(r[0]) if r.degree() >= 0 else 0 for r in rems]

    deriv_vals = multipoint_eval(tree[-1][0].derivative())
    inv_weights = [int(nmod(1, p) / nmod(v, p)) for v in deriv_vals]

    def fast_interpolate(ys):
        cur = [nmod_poly([(ys[i] * inv_weights[i]) % p], p) for i in range(num_slopes)]
        for level in range(len(tree) - 1):
            nodes = tree[level]
            cur = [cur[2 * i] * nodes[2 * i + 1] + cur[2 * i + 1] * nodes[2 * i] for i in range(len(cur) // 2)]
        return cur[0]

    def eval_G_at_root(g_eh, root_val):
        r_pows = [pow(root_val, a, p) for a in range(degP)]
        h_evals = []
        for q_terms in g_eh:
            if not q_terms:
                h_evals.append([0] * num_slopes)
                continue
            max_q = max(q_terms)
            q_coeffs = [0] * (max_q + 1)
            for eq, a_list in q_terms.items():
                acc = 0
                for ea, c_int in a_list:
                    acc += (c_int % p) * r_pows[ea]
                q_coeffs[eq] = acc % p
            h_evals.append(multipoint_eval(nmod_poly(q_coeffs, p)))
        return h_evals

    def full_sylvester_det_22(ac, bc):
        ar = tuple(ac[::-1])
        br = tuple(bc[::-1])
        rows = [(0,) * i + ar + (0,) * (13 - i) for i in range(14)] + [
            (0,) * i + br + (0,) * (7 - i) for i in range(8)
        ]
        return int(nmod_mat(rows, p).det())

    Y34_rows = []
    Y35_rows = []
    for r_val in roots:
        g3_v = eval_G_at_root(G_by_eh[0], r_val)
        g4_v = eval_G_at_root(G_by_eh[1], r_val)
        g5_v = eval_G_at_root(G_by_eh[2], r_val)
        a_asc = [list(t) for t in zip(*g3_v)]
        b4_asc = [list(t) for t in zip(*g4_v)]
        b5_asc = [list(t) for t in zip(*g5_v)]
        row34 = [0] * num_slopes
        row35 = [0] * num_slopes
        for s in range(num_slopes):
            ac = a_asc[s]
            b4c = b4_asc[s]
            b5c = b5_asc[s]
            pa = nmod_poly(ac, p) if ac[8] != 0 else None
            if pa is not None and b4c[14] != 0:
                row34[s] = int(pa.resultant(nmod_poly(b4c, p)))
            else:
                row34[s] = full_sylvester_det_22(ac, b4c)
            if pa is not None and b5c[14] != 0:
                row35[s] = int(pa.resultant(nmod_poly(b5c, p)))
            else:
                row35[s] = full_sylvester_det_22(ac, b5c)
        Y34_rows.append(row34)
        Y35_rows.append(row35)

    V = nmod_mat([[pow(r_val, a, p) for a in range(degP)] for r_val in roots], p)
    V_inv = V.inv()
    C34_mat = V_inv * nmod_mat(Y34_rows, p)
    C35_mat = V_inv * nmod_mat(Y35_rows, p)

    R34_mod = []
    R35_mod = []
    for a in range(degP):
        poly34 = fast_interpolate([int(C34_mat[a, s]) for s in range(num_slopes)])
        poly35 = fast_interpolate([int(C35_mat[a, s]) for s in range(num_slopes)])
        R34_mod.append([int(poly34[e]) for e in range(poly34.degree() + 1)])
        R35_mod.append([int(poly35[e]) for e in range(poly35.degree() + 1)])
    return p, R34_mod, R35_mod


def find_split_primes(minpoly_asc, count_or_target_prod, start_above=1 << 59):
    """Find distinct primes `> start_above` at which `minpoly_asc` splits into distinct linear factors."""
    degP = len(minpoly_asc) - 1
    primes_and_roots = []
    prod = 1
    cur = int(start_above)
    while prod <= count_or_target_prod:
        cur = int(nextprime(cur))
        fp = nmod_poly([c % cur for c in minpoly_asc], cur)
        facs = fp.factor()[1]
        if len(facs) == degP and all(f.degree() == 1 and e == 1 for f, e in facs):
            roots = [int(-f[0]) % cur for f, _ in facs]
            primes_and_roots.append((cur, roots))
            prod *= cur
    return primes_and_roots, prod


def reconstruct_scale_resultants_char0(minpoly_asc, G_int_dicts, power_norm_M, num_slopes=4096):
    """Reconstruct exact integral `R_{34}, R_{35}` in `Z[alpha]/(P)[q]` via rigorous CRT bounds."""
    degP = len(minpoly_asc) - 1
    G_norms = [sum(abs(c) for c in gd.values()) for gd in G_int_dicts]
    fac22 = factorial(22)
    M_pow = int(power_norm_M) ** 21
    B34 = fac22 * M_pow * (G_norms[0] ** 14) * (G_norms[1] ** 8)
    B35 = fac22 * M_pow * (G_norms[0] ** 14) * (G_norms[2] ** 8)
    max_bound = max(B34, B35)
    target_modulus = 2 * max_bound + 1

    # Organize G_j by h-degree -> {eq: [(ea, coeff), ...]}
    expected_h_degs = (8, 14, 14)
    G_by_eh = []
    for gd, dh in zip(G_int_dicts, expected_h_degs, strict=True):
        by_h = [{} for _ in range(dh + 1)]
        for (ea, eh, eq), coeff in gd.items():
            require(0 <= eh <= dh, f"Unexpected h-exponent {eh}")
            by_h[eh].setdefault(eq, []).append((ea, coeff))
        G_by_eh.append(by_h)

    primes_and_roots, total_mod = find_split_primes(minpoly_asc, target_modulus)
    require(total_mod > 2 * B34 and total_mod > 2 * B35, "Split-prime product below twice height bound")

    tasks = [(p, roots, degP, G_by_eh, num_slopes) for p, roots in primes_and_roots]
    main_file = getattr(sys.modules.get("__main__"), "__file__", None)
    workers = min(16, len(tasks), os.cpu_count() or 1) if (main_file and os.path.isfile(main_file)) else 1
    if workers > 1:
        with get_context("spawn").Pool(workers) as pool:
            modular_results = pool.map(_eval_split_prime_worker, tasks)
    else:
        modular_results = [_eval_split_prime_worker(t) for t in tasks]

    # Combine via incremental Chinese Remainder Theorem
    acc34 = [[0] * num_slopes for _ in range(degP)]
    acc35 = [[0] * num_slopes for _ in range(degP)]
    mod_so_far = 1
    for p, r34_m, r35_m in modular_results:
        if mod_so_far == 1:
            for a in range(degP):
                for e, val in enumerate(r34_m[a]):
                    acc34[a][e] = val
                for e, val in enumerate(r35_m[a]):
                    acc35[a][e] = val
            mod_so_far = p
        else:
            inv_m = pow(mod_so_far % p, p - 2, p)
            for a in range(degP):
                row34_a = acc34[a]
                src34_a = r34_m[a]
                len34 = len(src34_a)
                for e in range(num_slopes):
                    v_p = src34_a[e] if e < len34 else 0
                    diff = ((v_p - row34_a[e]) % p) * inv_m % p
                    if diff:
                        row34_a[e] += diff * mod_so_far
                row35_a = acc35[a]
                src35_a = r35_m[a]
                len35 = len(src35_a)
                for e in range(num_slopes):
                    v_p = src35_a[e] if e < len35 else 0
                    diff = ((v_p - row35_a[e]) % p) * inv_m % p
                    if diff:
                        row35_a[e] += diff * mod_so_far
            mod_so_far *= p

    require(mod_so_far == total_mod, "CRT modulus product mismatch")
    half_mod = mod_so_far // 2

    def finalize_poly(acc_rows, bound):
        max_deg = -1
        for a in range(degP):
            row = acc_rows[a]
            for e in range(num_slopes):
                val = row[e]
                if val > half_mod:
                    val -= mod_so_far
                require(abs(val) <= bound, "Reconstructed coefficient exceeded height bound")
                row[e] = val
                if val != 0 and e > max_deg:
                    max_deg = e
        require(max_deg >= 0 and max_deg < num_slopes - 1, "Interpolation degree bound saturated")
        # Return list of length max_deg + 1 of tuples (c_0, ..., c_{degP - 1}) in Z[alpha]/(P)
        return [tuple(acc_rows[a][e] for a in range(degP)) for e in range(max_deg + 1)]

    R34_q = finalize_poly(acc34, B34)
    R35_q = finalize_poly(acc35, B35)

    # Fresh-slope & fresh-prime check outside the interpolation grid {0, ..., num_slopes - 1}
    fresh_primes, _ = find_split_primes(minpoly_asc, 2, start_above=primes_and_roots[-1][0] + 1)
    fp_check, froots = fresh_primes[0]
    fresh_slopes = (num_slopes + 1, num_slopes + 7, num_slopes + 19)
    for r_val in froots:
        r_pows = [pow(r_val, a, fp_check) for a in range(degP)]
        for q0 in fresh_slopes:
            # Evaluate G_3, G_4, G_5 directly at (alpha = r_val, q = q0) mod fp_check
            h_lists = []
            for by_h in G_by_eh:
                hc = []
                for q_terms in by_h:
                    val_h = 0
                    for eq, a_list in q_terms.items():
                        s_a = sum((c_int % fp_check) * r_pows[ea] for ea, c_int in a_list) % fp_check
                        val_h = (val_h + s_a * pow(q0, eq, fp_check)) % fp_check
                    hc.append(val_h)
                h_lists.append(hc)
            for R_poly, hj in ((R34_q, h_lists[1]), (R35_q, h_lists[2])):
                ar = tuple(h_lists[0][::-1])
                br = tuple(hj[::-1])
                rows = [(0,) * i + ar + (0,) * (13 - i) for i in range(14)] + [
                    (0,) * i + br + (0,) * (7 - i) for i in range(8)
                ]
                direct_det = int(nmod_mat(rows, fp_check).det())
                rec_val = 0
                q_pow = 1
                for coeff_vec in R_poly:
                    c_at_r = sum(( coeff_vec[a] % fp_check ) * r_pows[a] for a in range(degP)) % fp_check
                    rec_val = (rec_val + c_at_r * q_pow) % fp_check
                    q_pow = (q_pow * q0) % fp_check
                require(rec_val == direct_det, "Fresh-slope check failed for reconstructed scale resultant")

    return {
        "G_norms": G_norms,
        "height_bounds": (B34, B35),
        "num_primes": len(primes_and_roots),
        "modulus_bits": mod_so_far.bit_length(),
        "R34_q": R34_q,
        "R35_q": R35_q,
    }


def main():
    for label, prime, z_vals, mode in (
        ("golden mod 89", 89, (-11, 10, 1), "proportional"),
        ("independent mod 113", 113, (1, 100, -101), "independent"),
    ):
        _, F_polys, _ = generate_conic_chart_polynomials(prime, z_vals, mode)
        degs = [fp.degrees() for fp in F_polys]
        print(f"PASS  {label}: generated F_2..F_5 with (q, h, w) degrees {degs}.")


if __name__ == "__main__":
    main()
