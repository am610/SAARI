"""Controls for the exact Newtonian Taylor calculation."""

import unittest

import sympy as sp

from square_pilot import check_zero, inertia_derivatives
from taylor_dynamics import (
    inertia_derivatives_from_taylor,
    inverse_power_coefficients,
    position_taylor_coefficients,
    potential_coefficients,
)


class TaylorDynamicsTests(unittest.TestCase):
    def test_circular_binary_through_order_eight(self):
        masses = [4, 4]
        positions = [sp.Matrix([1, 0]), sp.Matrix([-1, 0])]
        velocities = [sp.Matrix([0, 1]), sp.Matrix([0, -1])]
        coefficients = position_taylor_coefficients(masses, positions, velocities, 8)
        # The exact solution is (+cos(t), +sin(t)) and its opposite.
        t = sp.Symbol("t")
        for n, coefficient in enumerate(coefficients[0]):
            expected = sp.Matrix([sp.diff(sp.cos(t), t, n).subs(t, 0),
                                  sp.diff(sp.sin(t), t, n).subs(t, 0)]) / sp.factorial(n)
            self.assertEqual(coefficient, expected)
        self.assertEqual(inertia_derivatives_from_taylor(masses, coefficients), (0,) * 8)

    def test_rectangle_against_pair_formulas_and_conservation(self):
        masses = [1] * 4
        positions = [sp.Matrix(point) for point in [(3, 4), (-3, 4), (-3, -4), (3, -4)]]
        velocities = [sp.Matrix([sp.Rational(1, 7), sp.Rational(2, 9)]),
                      sp.Matrix([sp.Rational(-1, 3), sp.Rational(3, 8)]),
                      sp.Matrix([sp.Rational(1, 5), sp.Rational(-4, 11)])]
        velocities.append(-sum(velocities, sp.zeros(2, 1)))
        coefficients = position_taylor_coefficients(masses, positions, velocities, 8)
        derivatives = inertia_derivatives_from_taylor(masses, coefficients)
        direct, _ = inertia_derivatives(masses, positions, velocities)
        self.assertEqual(derivatives[:4], tuple(sp.expand(value) for value in direct))
        potential = potential_coefficients(masses, coefficients, 6)
        for n in range(3, 9):
            check_zero(derivatives[n - 1] - 2 * sp.factorial(n - 2) * potential[n - 2],
                       "Independent potential identity")
        for n in range(1, 7):
            kinetic = sum(mass * sum(
                ((k + 1) * body[k + 1]).dot((n - k + 1) * body[n - k + 1])
                for k in range(n + 1)) / 2 for mass, body in zip(masses, coefficients))
            self.assertEqual(sp.expand(kinetic - potential[n]), 0)

    def test_inverse_power_against_direct_differentiation(self):
        t = sp.Symbol("t")
        series = [sp.Integer(25), sp.Integer(3), sp.Integer(2), sp.Integer(1)]
        result = inverse_power_coefficients(series, -sp.Rational(3, 2))
        expression = (25 + 3 * t + 2 * t**2 + t**3)**(-sp.Rational(3, 2))
        for n, value in enumerate(result):
            self.assertEqual(value, sp.diff(expression, t, n).subs(t, 0) / sp.factorial(n))

    def test_invalid_initial_data(self):
        point, speed = sp.Matrix([1, 0]), sp.Matrix([0, 1])
        with self.assertRaises(ValueError):
            position_taylor_coefficients([1, 1], [point, point], [speed, -speed])
        with self.assertRaises(ValueError):
            position_taylor_coefficients([1, 1], [point], [speed])
        with self.assertRaises(ValueError):
            position_taylor_coefficients([1], [point], [speed], 0)


if __name__ == "__main__":
    unittest.main()
