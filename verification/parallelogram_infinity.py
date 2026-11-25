"""Replay the shape equation and the two coefficients at complex infinity.

The inputs are a fixed inertia, symbolic potential terms on the shape sphere,
and the first Taylor coefficient of the complex potential level. All checks
use exact symbolic arithmetic.
"""

from sympy import I, Rational, diff, expand, series, simplify, symbols

from rectangle_pilot import require


def verify_rotation_reduction():
    x, x_rate, phi_rate, alpha_rate, momentum = symbols("x dx dphi dalpha L", real=True)
    h = 1 - x**2
    kinetic = (x_rate**2 / (8*h) + (1 + x)*alpha_rate**2 / 4
               + (1 - x)*(alpha_rate + phi_rate)**2 / 4)
    spin = alpha_rate + (1 - x)*phi_rate / 2
    shape_speed = x_rate**2 / h + h*phi_rate**2
    require(simplify(diff(kinetic, alpha_rate) - spin) == 0, "angular momentum")
    require(simplify(kinetic - spin**2 / 2 - shape_speed / 8) == 0, "shape kinetic energy")
    routh = (kinetic - momentum*alpha_rate).subs(alpha_rate, momentum - (1 - x)*phi_rate / 2)
    require(simplify(routh - shape_speed / 8 + momentum**2 / 2
                     - momentum*(1 - x)*phi_rate / 2) == 0, "Routh Lagrangian")


def verify_complex_metric():
    y, x, x_rate = symbols("Y x x_Y", real=True)
    h = 1 - x**2
    z_squared = y**2 + h
    denominator = (1 + y**2)*x_rate**2 - 2*x*y*x_rate - h
    metric = x_rate**2 - 1 + (y - x*x_rate)**2 / z_squared
    cross_squared = -(h + x*y*x_rate)**2 / z_squared
    require(simplify(metric - denominator / z_squared) == 0, "complex tangent metric")
    require(simplify(cross_squared / metric - h + z_squared*x_rate**2 / denominator) == 0,
            "complex magnetic term")

    t = symbols("t", positive=True)
    base, first = symbols("X e", real=True)
    along = {x: base + first*t, x_rate: -first*t**3 / 2, y: t**-2}
    metric_factor = (metric / t**4).subs(along, simultaneous=True)
    base_h = 1 - base**2
    require(simplify(metric_factor.limit(t, 0) + base_h) == 0, "leading metric at infinity")
    magnetic = (cross_squared / metric).subs(along, simultaneous=True)
    require(simplify(series(magnetic, t, 0, 2).removeO() - (base_h - 2*base*first*t)) == 0,
            "linear magnetic term at infinity")
    # Along this parametrization d/dY = -(t**3/2) d/dt.
    motion = first * (Rational(1, 4) - t*diff(metric_factor, t)/(8*metric_factor)) / metric_factor
    require(simplify(motion.limit(t, 0) + first / (4*base_h)) == 0,
            "linear x acceleration")


def verify_potential_coefficients():
    f, d = symbols("f d", positive=True)
    t = symbols("t", positive=True)
    sides = t * ((f*t**2 + I*d)**Rational(-1, 2) + (f*t**2 - I*d)**Rational(-1, 2))
    leading = series(sides, t, 0, 3).removeO()
    require(simplify(expand(leading, complex=True) - t*(2/d)**Rational(1, 2)) == 0,
            "conjugate side roots at infinity")

    x, a, b, speed = symbols("X A B S", real=True)
    h, potential = 1 - x**2, a + b
    slope = (-a/(1 + x) + b/(1 - x)) / 2
    curvature = Rational(3, 4) * (a/(1 + x)**2 + b/(1 - x)**2)
    require(simplify(2*h*slope - potential*x - (b - a)) == 0, "limiting potential slope")
    require(simplify(4*h*curvature - 3*potential - 12*x*slope) == 0,
            "limiting potential curvature")
    constant = speed*x - 4*h*slope
    linear = speed - speed/(4*h) - 4*h*curvature + 10*x*slope
    balance = speed / 4 - potential*h - 2*x*h*slope
    require(simplify(h*linear + x*constant - 3*balance) == 0, "linear force balance")
    r, nu = symbols("r nu", real=True)
    leading_force = ((1 - 2*r)*x - nu)**2 - 4*r*(1 - r)*h
    require(expand(leading_force - (x + nu)**2 + 4*(1 - r)*(x*nu + r)) == 0,
            "constant and linear balances force zero limiting slope")


if __name__ == "__main__":
    verify_rotation_reduction()
    verify_complex_metric()
    verify_potential_coefficients()
    print("Verified the reduced shape equations and the force coefficients at infinity.")
