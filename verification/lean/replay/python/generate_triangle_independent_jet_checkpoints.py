"""Write exact independent-profile Newtonian coefficients as a Lean replay table.

Run with SCALE ANGLE DEGREE OUTPUT. Coordinates are rational polynomials in
the slope and the degree-twelve shape generator, localized at five explicit
conic factors. The calculation solves the two resonant conservation equations,
then uses the Newtonian recurrence in finite_triangle_jets.py. At export,
every entry has a power of the same denominator. Lean checks the table
against its own recurrence. The calculation requires python-flint and SymPy.
"""

from pathlib import Path
from math import lcm
from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly
from finite_triangle_jets import (
    TriangleProfile,
    build_profile,
    build_jets,
    conservation_coefficients,
    product,
    difference,
    reciprocal_length_power,
    EDGES,
)
import argparse

R = fmpq_mpoly_ctx.get(["q", "z"], "lex")
q, z = R.gens()
relation = [1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6, 1]
modulus = R.from_dict({(0, i): v for i, v in enumerate(relation)})
mod_z = fmpq_poly(relation)
zero_exps = (0,) * 5


class Chart:
    def __init__(self):
        self.factors = []
        self.powers = {}
        self.zero = ChartFraction(R.constant(0))
        self.one = ChartFraction(R.constant(1))

    def power(self, i, n):
        if n == 0:
            return R.constant(1)
        key = i, n
        if key not in self.powers:
            self.powers[key] = self.factors[i].num ** n % modulus
        return self.powers[key]

    def shape(self, value):
        return ChartFraction(
            R.from_dict(
                {
                    (0, i): fmpq(str(c))
                    for i, c in enumerate(reversed(value.to_list()))
                    if c
                }
            )
        )

    def factor_inverse(self, i):
        return ChartFraction(R.constant(1), tuple(int(j == i) for j in range(5)))


class ChartFraction:
    def __init__(self, num, exp=zero_exps):
        self.num = num
        self.exp = exp if num else zero_exps

    @property
    def ring(self):
        return chart

    @staticmethod
    def coerce(x):
        return (
            x
            if isinstance(x, ChartFraction)
            else ChartFraction(R.constant(fmpq(str(x))))
        )

    def raise_num(self, exps):
        n = self.num
        for i, (a, b) in enumerate(zip(self.exp, exps)):
            if b > a:
                n = n * chart.power(i, b - a) % modulus
        return n

    def __add__(self, other):
        v = self.coerce(other)
        if not self.num:
            return v
        if not v.num:
            return self
        e = tuple(map(max, zip(self.exp, v.exp)))
        return ChartFraction(self.raise_num(e) + v.raise_num(e), e)

    __radd__ = __add__

    def __neg__(self):
        return ChartFraction(-self.num, self.exp)

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __mul__(self, other):
        v = self.coerce(other)
        if not v.num or not self.num:
            return chart.zero
        return ChartFraction(
            self.num * v.num % modulus, tuple(a + b for a, b in zip(self.exp, v.exp))
        )

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            return self.inverse() ** (-n)
        if n == 0:
            return chart.one
        if n == 1:
            return self
        return ChartFraction(self.num**n % modulus, tuple(a * n for a in self.exp))

    def inverse(self):
        if not self.num:
            raise ZeroDivisionError
        data = self.num.to_dict()
        if any(i for i, j in data):
            raise ValueError("expected an invertible shape constant")
        f = fmpq_poly([data.get((0, i), 0) for i in range(12)])
        g, coef, _ = f.xgcd(mod_z)
        if g != 1:
            raise ValueError("nonunit")
        value = R.from_dict({(0, i): a for i, a in enumerate(coef) if a})
        for i, n in enumerate(self.exp):
            if n:
                value = value * chart.power(i, n) % modulus
        return ChartFraction(value)

    def __truediv__(self, x):
        return self * self.coerce(x).inverse()

    def __rtruediv__(self, x):
        return self.coerce(x) * self.inverse()

    def __eq__(self, x):
        return not (self - self.coerce(x)).num


def evaluate(poly, values):
    out = chart.zero
    for ex, c in poly.items():
        term = chart.shape(c)
        for k, p in enumerate(ex):
            if p:
                term = term * values[k] ** p
        out += term
    return out


def lean_value(v):
    if not v.num:
        return "0"
    n = max(v.exp)
    terms = v.raise_num((n,) * 5).to_dict()
    denominator = lcm(*(int(val.q) for val in terms.values()))
    rows = []
    for i in range(12):
        row = {j: int(val * denominator) for (j, k), val in terms.items() if k == i}
        rows.append(
            "["
            + ",".join(str(row.get(j, 0)) for j in range(max(row, default=-1) + 1))
            + "]"
        )
    return f"entry {n} {denominator-1} [" + ",".join(rows) + "]"


def write_table(h, w, order, out, *, include_positions=False):
    source = build_profile("independent")
    embed = lambda p: chart.shape(p.const())
    x = [embed(a) for a in source.plus]
    y = [embed(a) for a in source.minus]
    lengths = [embed(a) for a in source.signed_lengths]
    dx = x[2] - x[0]
    t = (x[2] - x[1]) / dx
    zz = x[2] / dx
    Q = ChartFraction(q)
    chart.factors = [
        Q * (Q - 1) * (Q - t),
        Q**2 - t,
        Q**2 - 2 * Q + t,
        Q**2 - 2 * t * Q + t,
        Q**4
        - 4 * zz * Q**3
        + (-2 * t + 4 * zz * (1 + t)) * Q**2
        - 4 * zz * t * Q
        + t * t,
    ]
    s = chart.factors
    inv = chart.factor_inverse
    a = -dx * s[4] * inv(0) / 4
    b = -4 * s[0] * dx.inverse() * inv(1) ** 2 * h * h
    ai = -4 * s[0] * dx.inverse() * inv(4)
    bi = -dx * s[1] ** 2 * inv(0) / (4 * h * h)
    pairing = sum((aa * bb for aa, bb in zip(x, y)), chart.zero)
    ex = [s[1] * inv(2) / h, -s[1] * inv(3) / h, chart.one / h]
    values = [
        a,
        b,
        4 * w * bi / 3,
        4 * (-w - pairing) * ai / 3,
        chart.zero,
        chart.zero,
        *ex,
    ]
    I, U = conservation_coefficients(source, 4)
    cx, cy = source.polynomials.gens[4:6]
    ci, di, cu, du = [embed(p.diff(v)) for p in (I[4], U[1]) for v in (cx, cy)]
    i0, u0 = evaluate(I[4], values), evaluate(U[1], values)
    determinant = ci * du - di * cu
    values[4] = (di * u0 - du * i0) / determinant
    values[5] = (cu * i0 - ci * u0) / determinant
    chart.gens = values
    profile = TriangleProfile(tuple(lengths), tuple(x), tuple(y), chart)
    X, Y, WX, WY = build_jets(profile, order)
    rr = []
    ee = []
    for (i, j), length in zip(EDGES, profile.signed_lengths):
        sq = product(
            difference(X[j], X[i], order), difference(Y[j], Y[i], order), order
        )
        rr.append(reciprocal_length_power(sq, chart.one / length, 1, order))
    for i, rv in enumerate(ex):
        sq = product(
            difference(WX, X[i], order),
            difference(WY, [chart.zero] * 2 + Y[i], order),
            order,
        )
        ee.append(reciprocal_length_power(sq, rv, 1, order))
    ns = f"SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{h}Angle{w}"
    lines = [
        "import SaariVerification.FiniteTriangleIndependentCheckpointData",
        "",
        f"namespace {ns}",
        "open TriangleJetCoefficients",
        "noncomputable section",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
    ]
    for j in range(order + 1):
        lines.append(f"def row{j} : Row Frac where")
        for key, tables in [("x", X), ("y", Y), ("r", rr), ("e", ee)]:
            lines.append(
                "  "
                + key
                + " := ("
                + ",\n    ".join(lean_value(v[j]) for v in tables)
                + ")"
            )
        lines.extend(
            [
                "  wPlus := " + lean_value(WX[j] / 4),
                "  wMinus := " + lean_value(WY[j] / 4),
                "",
            ]
        )
    lines.extend(
        [
            "def table : Array (Row Frac) := #["
            + ",".join(f"row{j}" for j in range(order + 1))
            + "]",
            "end",
            f"end {ns}",
            "",
        ]
    )
    out.write_text("\n".join(lines))
    print(h, w, order, out.stat().st_size, flush=True)
    if include_positions:
        return X, Y, WX, WY, rr, ee
    return rr, ee


chart = Chart()
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scale", type=int, choices=range(1, 8))
    parser.add_argument("angle", type=int, choices=range(7))
    parser.add_argument("degree", type=int, choices=range(1, 7))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    write_table(args.scale, args.angle, args.degree, args.output)
