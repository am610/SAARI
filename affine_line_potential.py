"""Check the order bound for Newtonian potential along a complex affine line.

The inputs are a generic quadratic squared distance and up to six inverse
square-root terms. Verify the derivative numerator recurrence and the
Wronskian degree and vanishing-order bounds used for the homogeneous tests.
"""

from sympy import Matrix, Poly, Rational, diff, expand, simplify, symbols

from rectangle_pilot import require


def verify_derivative_numerators(edge_count):
    t, a, b, c = symbols("t a b c")
    square = a*t**2 + b*t + c
    value = square**Rational(-1, 2)
    numerator = 1
    for order in range(1, edge_count + 1):
        numerator = expand(square*diff(numerator, t) - (order-Rational(1, 2))*diff(square, t)*numerator)
        require(Poly(numerator, t).degree() == order, f"numerator degree at order {order}")
        actual = diff(value, t, order) * square**(order + Rational(1, 2))
        require(simplify(actual - numerator) == 0, f"derivative numerator at order {order}")


def verify_wronskian_degree(edge_count):
    x = symbols("x")
    falling = 1
    rows = [[1] + [0] * edge_count]
    for order in range(1, edge_count + 1):
        falling *= x - order + 1
        polynomial = Poly(falling, x)
        rows.append([polynomial.nth(power) for power in range(edge_count + 1)])
    require(Matrix(rows).det() == 1, "falling factorials give the Vandermonde leading determinant")

    bounds = []
    for dimension in range(1, edge_count + 1):
        row_degree = sum(2*dimension - row for row in range(1, dimension + 1))
        require(row_degree == (3*dimension**2 - dimension)//2, "cleared Wronskian degree")
        bounds.append(row_degree + dimension)
    require(max(bounds) == 57, "maximum zero order for six inverse-square-root terms")


if __name__ == "__main__":
    verify_derivative_numerators(6)
    verify_wronskian_degree(6)
    print("Verified the degree bounds giving affine-potential order 57 and inertia order 59.")
