"""Exact parallelogram dynamics in a fixed oblique basis.

Two rational chart parameters make all pair distances and the Gram metric
rational even when the Cartesian height is irrational. No moving basis is
used: the initial oblique vectors stay fixed throughout the Taylor series.
"""

import argparse
from itertools import combinations
import json
from math import factorial
from pathlib import Path
from time import perf_counter

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from macaulay_certificate import certify_with_primes, verify_saved
from rectangle_pilot import require


VARIABLES = sp.symbols("omega sigma p q", real=True)
SIGNS = ((1, 1), (-1, 1), (-1, -1), (1, -1))


def chart(s, k):
    s, k = map(sp.Rational, (s, k))
    if not -1 < s < 1 or not k > 1 + abs(s):
        raise ValueError("The physical chart requires abs(s)<1 and k>1+abs(s)")
    r = (k + (1 - s**2) / k) / 2
    b = (k - (1 - s**2) / k) / 2
    plus, minus, g = r + s, r - s, r * s
    metric = sp.Matrix([[1, g], [g, b**2]])
    require(metric.det() == (r**2 - 1) * (1 - s**2) > 0, "The fixed Gram metric must be positive definite")
    require(plus**2 == 1 + b**2 + 2 * g and minus**2 == 1 + b**2 - 2 * g,
            "The rational diagonal lengths do not match the metric")
    return s, k, b, plus, minus, metric


def basis(metric, b, plus, minus):
    g = metric[0, 1]
    e1, e2 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    gradient_u = -metric * e1 - metric * (e1 + e2) / (2 * plus**3) - metric * (e1 - e2) / (2 * minus**3)
    gradient_v = -metric * e2 / b**3 - metric * (e1 + e2) / (2 * plus**3) + metric * (e1 - e2) / (2 * minus**3)
    linear = sp.Matrix([[8, 8 * g, 8 * g, 8 * b**2], [*(2 * gradient_u), *(2 * gradient_v)]])
    rotation = sp.Matrix([-g, 1, -b**2, g])
    # The mass metric sends rotation to det(metric)*(0,1,-1,0).
    normal = sp.Matrix([[0, 1, -1, 0]])
    require(sp.diag(metric, metric) * rotation == metric.det() * normal.T,
            "The physical rotation metric identity failed")
    if linear.rank() != 2:
        raise ValueError("The square uses its separate rigid rotation control")
    rows = linear.col_join(normal)
    raw = sp.Matrix([(-1)**j * rows[:, [i for i in range(4) if i != j]].det() for j in range(4)])
    denominator = sp.ilcm(*[value.q for value in raw])
    content = sp.igcd(*[int(value * denominator) for value in raw])
    tangent = raw * sp.Rational(denominator, content)
    require(linear * rotation == linear * tangent == sp.zeros(2, 1)
            and sp.Matrix.hstack(rotation, tangent).rank() == 2,
            "The complete oblique velocity reduction failed")
    return linear, rotation, tangent


def gram_derivatives(s, k, order=8):
    """Return exact physical inertia derivatives, not a coordinate norm."""
    if not isinstance(order, int) or not 4 <= order <= 10:
        raise ValueError("Supported derivative orders run from four through ten")
    s, k, b, plus, minus, metric = chart(s, k)
    linear, rotation, tangent = basis(metric, b, plus, minus)
    R, omega, sigma, p, q = ring(VARIABLES, QQ)
    modes = [omega * rotation[i] + sigma * tangent[i] for i in range(4)]
    jets = [[(R(first), R(second)),
             (first * modes[0] + second * modes[2] + first * second * p,
              first * modes[1] + second * modes[3] + first * second * q)] for first, second in SIGNS]

    def dot(first, second):
        return sum((first[i] * metric[i, j] * second[j] for i in range(2) for j in range(2)), R.zero)

    pairs = {}
    for i, j in combinations(range(4), 2):
        dx, dy = [SIGNS[i][axis] - SIGNS[j][axis] for axis in range(2)]
        radius = 2 if dy == 0 else 2 * b if dx == 0 else 2 * plus if dx == dy else 2 * minus
        require(sp.Matrix([dx, dy]).dot(metric * sp.Matrix([dx, dy])) == radius**2,
                "A pair distance disagrees with the physical metric")
        pairs[i, j] = ([], [], radius)
    potential = []
    for n in range(order - 1):
        acceleration = [[R.zero, R.zero] for _ in SIGNS]
        potential_coefficient = R.zero
        for (i, j), (squared, inverse, radius) in pairs.items():
            delta = [tuple(jets[i][jindex][axis] - jets[j][jindex][axis] for axis in range(2))
                     for jindex in range(n + 1)]
            squared.append(sum((dot(delta[jindex], delta[n - jindex]) for jindex in range(n + 1)), R.zero))
            if n == 0:
                inverse.append(R.ground_new(1 / radius**3))
            else:
                inverse.append(sum(((-QQ(1, 2) * jindex - n) * squared[jindex] * inverse[n - jindex]
                                    for jindex in range(1, n + 1)), R.zero) / (n * squared[0]))
            # S*S**(-3/2) gives S**(-1/2), independently checking the inertia identity.
            potential_coefficient += sum((squared[jindex] * inverse[n - jindex]
                                          for jindex in range(n + 1)), R.zero)
            for axis in range(2):
                force = sum((delta[jindex][axis] * inverse[n - jindex] for jindex in range(n + 1)), R.zero)
                acceleration[i][axis] -= force
                acceleration[j][axis] += force
        potential.append(potential_coefficient)
        for i in range(4):
            jets[i].append(tuple(value / ((n + 1) * (n + 2)) for value in acceleration[i]))
    derivatives = []
    for n in range(1, order + 1):
        value = factorial(n) * sum((sum((dot(body[jindex], body[n - jindex])
                                       for jindex in range(n + 1)), R.zero) for body in jets), R.zero)
        if n >= 3:
            require(value == 2 * factorial(n - 2) * potential[n - 2],
                    "The exact oblique force and inertia calculations disagree")
        derivatives.append(value.as_expr())
    require(derivatives[0] == derivatives[2] == 0, "The complete oblique linear constraints failed")
    return tuple(derivatives), {"s": str(s), "k": str(k), "second_side_length": str(b),
                                "half_diagonal_lengths": [str(plus), str(minus)],
                                "gram_metric": [[str(value) for value in row] for row in metric.tolist()],
                                "cartesian_second_vector": [str(metric[0, 1]), str(sp.sqrt(metric.det()))],
                                "short_to_long_side_ratio": str(min(b, 1) / max(b, 1)),
                                "absolute_angle_cosine": str(abs(metric[0, 1]) / b),
                                "rotation_basis": [str(value) for value in rotation],
                                "shape_tangent": [str(value) for value in tangent],
                                "linear_constraints": [[str(value) for value in row] for row in linear.tolist()]}


def calculate(s, k, order=8, matrix_degree=9, prime=101):
    derivatives, geometry = gram_derivatives(s, k, order)
    generators = []
    for n in (2,) + tuple(range(4, order + 1)):
        polynomial = sp.Poly(derivatives[n - 1], *VARIABLES, domain=sp.QQ).clear_denoms()[1].primitive()[1]
        generators.append((polynomial, 2 if n == 2 else n - 2, n))
    algebraic, trials = certify_with_primes(generators, VARIABLES, matrix_degree, (prime, 103, 107))
    if algebraic["status"] == "excluded":
        verify_saved(algebraic)
    return {"schema": 1, "scope": "This fixed equal mass parallelogram and every centered real planar velocity",
            "geometry": geometry, "derivatives_checked_through": order, "status": algebraic["status"],
            "algebraic_certificate": algebraic, "modular_trials": trials, "all_parallelograms_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chart", nargs=2, default=["1/4", "2"], metavar=("S", "K"))
    parser.add_argument("--order", type=int, default=8)
    parser.add_argument("--matrix-degree", type=int, default=9)
    parser.add_argument("--prime", type=int, default=101)
    parser.add_argument("--output", type=Path, default=Path("parallelogram_gram_certificate.json"))
    args = parser.parse_args()
    started = perf_counter()
    certificate = calculate(*args.chart, args.order, args.matrix_degree, args.prime)
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(f"{certificate['status']} through derivative {args.order}; saved {args.output}")
    print(f"Elapsed: {perf_counter() - started:.2f} seconds")


if __name__ == "__main__":
    main()
