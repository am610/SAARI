"""Certify changing four-body initial data with vanishing inertia derivatives.

Use Arb enclosures for the Newtonian Taylor coefficients and their Jacobian.
The decimal centers below are rational input data for the interval proof.
Run this file with the dependencies in requirements-audit.txt.
"""

from dataclasses import dataclass
from itertools import combinations
from math import factorial

from flint import arb, arb_mat, ctx


PAIRS = tuple(combinations(range(4), 2))
ASYMMETRIC = ("-0.8262331941729311", "2.0348143355832287", "0.046545439750504514",
              "1.3975062899718633", "0.36119961316966", "-0.9938830888876452",
              "1.0968602871138335", "0.7794143426420489", "-0.20512157431428613",
              "-1.4807614185185642")
REVERSING = ("0.3051517124411808", "0.3165346714846013", "1.5318716691349616",
             "-1.9187058430015975", "-3.1411227388349374")
UNEQUAL = ("0.9613541799429167", "-0.47043789115677725", "-0.20916696885225658",
           "0.36960252951703015", "-1.7470844539423704", "1.2931862214405845",
           "-1.8957786742292964", "-0.8384695328943378", "0.7030785486617676",
           "0.9197805292933857", "0.8620171848259752", "0.7314916170272694",
           "1.1919938273102155")


@dataclass(frozen=True)
class Differential:
    """An interval value and its gradient in the initial-data coordinates."""

    value: arb
    gradient: tuple

    def __add__(self, other):
        return Differential(self.value + other.value,
                            tuple(a + b for a, b in zip(self.gradient, other.gradient, strict=True)))

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            return Differential(self.value * other, tuple(a * other for a in self.gradient))
        return Differential(self.value * other.value,
                            tuple(a * other.value + b * self.value
                                  for a, b in zip(self.gradient, other.gradient, strict=True)))

    def __truediv__(self, other):
        if isinstance(other, int):
            return Differential(self.value / other, tuple(a / other for a in self.gradient))
        inverse = 1 / other.value
        return self * other.compose(inverse, -inverse * inverse)

    def compose(self, value, slope):
        return Differential(value, tuple(slope * a for a in self.gradient))


def initial_values(values, reversing):
    """Fix q_4=v_4=0 and q_3=(1,0), with all velocities relative to body 4."""
    n = len(values)
    x = [Differential(value, tuple(arb(i == j) for j in range(n))) for i, value in enumerate(values)]
    zero = Differential(arb(0), (arb(0),) * n)
    one = Differential(arb(1), zero.gradient)
    if reversing:
        a, b, c, d, e = x
        return (((a, b), (c, d)), ((a, -b), (-c, d)),
                ((one, zero), (zero, e)), ((zero, zero), (zero, zero))), (one,) * 4, zero
    bodies = (((x[0], x[1]), (x[4], x[5])), ((x[2], x[3]), (x[6], x[7])),
              ((one, zero), (x[8], x[9])), ((zero, zero), (zero, zero)))
    masses = tuple(x[10:]) + (one,) * (14-n)
    return bodies, masses, zero


def inertia_coefficients(values, order, reversing):
    """Return coefficients of M I(t) and the squared distances."""
    initial, masses, zero = initial_values(values, reversing)
    positions = [list(body) for body in initial]
    distances = [[] for _ in PAIRS]
    inverse_cubes = [[] for _ in PAIRS]
    inertia = []
    for n in range(order + 1):
        acceleration = [[zero, zero] for _ in positions]
        for (i, j), squared, inverse_cube in zip(PAIRS, distances, inverse_cubes, strict=True):
            separation = [tuple(x - y for x, y in zip(left, right, strict=True))
                          for left, right in zip(positions[i], positions[j], strict=True)]
            squared.append(sum((separation[k][axis] * separation[n-k][axis]
                                for k in range(n+1) for axis in range(2)), zero))
            if n > order - 2:
                continue
            base = squared[0]
            if n == 0:
                if not base.value > 0:
                    raise ArithmeticError("The box does not certify positive pair distances")
                value = 1 / (base.value * base.value.sqrt())
                inverse_cube.append(base.compose(value, -3 * value / (2 * base.value)))
            else:
                # Coefficients of S F' = (-3/2) S' F, with F = S^(-3/2).
                numerator = sum((squared[k] * inverse_cube[n-k] * (-k-2*n)
                                 for k in range(1, n+1)), zero)
                inverse_cube.append(numerator / (base * (2*n)))
            for axis in range(2):
                force = sum((separation[k][axis] * inverse_cube[n-k] for k in range(n+1)), zero)
                acceleration[i][axis] = acceleration[i][axis] - force * masses[j]
                acceleration[j][axis] = acceleration[j][axis] + force * masses[i]
        inertia.append(sum((masses[i] * masses[j] * squared[n]
                            for (i, j), squared in zip(PAIRS, distances, strict=True)), zero))
        if n <= order - 2:
            for body, force in zip(positions, acceleration, strict=True):
                body.append(tuple(value / ((n+1)*(n+2)) for value in force))
    return inertia, distances


def certify(center, reversing=False):
    """Bound a contraction and the first nonzero derivative on its whole box."""
    center = tuple(map(arb, center))
    radius = arb("1e-11")
    box = tuple(value + arb(0, radius) for value in center)
    orders = tuple(range(2, 11, 2) if reversing else range(1, len(center)+1))
    failing_order = 12 if reversing else len(center)+1
    point_jet, _ = inertia_coefficients(center, orders[-1], reversing)
    box_jet, distance_jets = inertia_coefficients(box, failing_order, reversing)
    values = arb_mat([[point_jet[i].value] for i in orders])
    point_jacobian = arb_mat([point_jet[i].gradient for i in orders])
    box_jacobian = arb_mat([box_jet[i].gradient for i in orders])
    inverse = point_jacobian.mid().inv().mid()
    dimension = len(orders)
    identity = arb_mat([[int(i == j) for j in range(dimension)] for i in range(dimension)])
    remainder = identity - inverse * box_jacobian
    displacement = inverse * values
    contraction = max(sum(remainder[i, j].abs_upper() for j in range(dimension)).upper()
                      for i in range(dimension))
    shift = (max(displacement[i, 0].abs_upper() for i in range(dimension)) / radius).upper()
    if not (contraction < arb(1) / 4 and shift < arb(1) / 4):
        raise ArithmeticError(f"Could not certify the root box: {contraction=}, {shift=}")

    initial, masses, _ = initial_values(box, reversing)
    if not all(mass.value > 0 for mass in masses):
        raise ArithmeticError("The box does not certify positive masses")
    lengths = [jet[0].value for jet in distance_jets]
    if not any(not jet[1].value.contains(0) for jet in distance_jets):
        raise ArithmeticError("The box does not certify a changing mutual distance")
    absolute_rates = [abs(jet[1].value) for jet in distance_jets]
    for rate, jet in zip(absolute_rates, distance_jets, strict=True):
        if not any(other > rate for other in absolute_rates) and jet[2].value.contains(0):
            raise ArithmeticError("A pair with fastest squared-distance rate could be stationary in rate")
    if initial[0][0][1].value.contains(0):
        raise ArithmeticError("The first, third and fourth positions could be collinear")
    if not reversing and any((a - b).contains(0) for a, b in combinations(lengths, 2)):
        raise ArithmeticError("The asymmetric witness needs six distinct distances")
    failing_derivative = box_jet[failing_order].value * factorial(failing_order) / sum(mass.value for mass in masses)
    if failing_derivative.contains(0):
        raise ArithmeticError(f"Derivative {failing_order} could vanish")
    if reversing:
        # The reference pair lies on the reflection axis. Its initial
        # squared-distance derivative vanishes identically in this chart.
        reference = distance_jets[-1]
        if not (all(length < 1 for length in lengths[:-1]) and reference[1].value.is_zero()
                and reference[2].value < 0):
            raise ArithmeticError("The reference pair must have a strict local maximum of distance")
    elif any(not any(other > length for other in lengths) and jet[1].value.contains(0)
             for length, jet in zip(lengths, distance_jets, strict=True)):
        raise ArithmeticError("A longest pair could be stationary")
    return contraction, shift, failing_derivative


def main():
    with ctx.workprec(160):
        for name, center, reversing in (("asymmetric equal masses", ASYMMETRIC, False),
                                        ("reversing equal masses", REVERSING, True),
                                        ("asymmetric unequal masses", UNEQUAL, False)):
            contraction, shift, derivative = certify(center, reversing)
            last_zero = 11 if reversing else len(center)
            print(f"{name}, derivatives 1 through {last_zero} vanish")
            print(f"contraction bound {contraction}, relative displacement bound {shift}")
            print(f"derivative {last_zero+1} lies in {derivative}")
        print("No witness has stationary squared-distance rate for a pair of maximal absolute rate")


if __name__ == "__main__":
    main()
