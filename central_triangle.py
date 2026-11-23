"""A genuine rank loss family inside the general analytic exceptional set.

Three unit masses form an equilateral triangle of radius one. A positive
mass mu is at its center. Every centered planar velocity is retained.
"""

import argparse
import json
from math import factorial
from pathlib import Path
from time import perf_counter

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from rectangle_pilot import require
from square_pilot import check_zero, inertia_derivatives


H = sp.sqrt(3)
MU = sp.Symbol("mu", positive=True)
A, T, W, P, Q = sp.symbols("a t omega p q", real=True)
VARIABLES = (A, T, W, P, Q)
CRITICAL_MASS = (81+64*H)/249


def initial_identity():
    positions = [sp.Matrix(point) for point in ((1, 0), (-sp.Rational(1, 2), H/2),
                                               (-sp.Rational(1, 2), -H/2), (0, 0))]
    matrix = sp.Matrix([[A, T-W], [T+W, -A]])
    mean = sp.Matrix([P, Q])
    velocities = [matrix*point+mean for point in positions[:3]]+[-3*mean/MU]
    derivatives, accelerations = inertia_derivatives([1, 1, 1, MU], positions, velocities)
    lam = MU+1/H
    for point, acceleration in zip(positions, accelerations):
        for value in acceleration+lam*point:
            check_zero(value, "The triangle and center form a central configuration")
    trace = sp.Symbol("trace_half", real=True)
    full_velocities = [velocity+trace*point for point, velocity in zip(positions, velocities)]
    full_first = 2*sum(mass*point.dot(velocity) for mass, point, velocity in
                       zip((1, 1, 1, MU), positions, full_velocities))
    full_third = 2*sum(mass*acceleration.dot(velocity) for mass, acceleration, velocity in
                       zip((1, 1, 1, MU), accelerations, full_velocities))
    check_zero(full_first-6*trace, "The full six dimensional first derivative constraint")
    check_zero(full_third+lam*full_first, "The genuine rank loss before velocity reduction")
    check_zero(derivatives[0], "The first derivative after trace removal")
    check_zero(derivatives[2], "The third derivative is dependent at this central configuration")
    alpha = 3*(3*MU+H)
    beta = (MU+3)*(9*MU+2*H+9)/MU
    gamma = 9*(MU+3)
    identity = alpha*(A*A+T*T)+beta*(P*P+Q*Q)+2*gamma*(A*P-T*Q)
    check_zero(derivatives[3]+lam*derivatives[1]-identity, "The complete central triangle fourth derivative identity")
    determinant = sp.factor(alpha*beta-gamma*gamma, extension=H)
    expected = (162-45*H)*(MU+3)*(CRITICAL_MASS-MU)/MU
    check_zero(determinant-expected, "The exact central mass transition")
    check_zero(identity-alpha*((A+gamma/alpha*P)**2+(T-gamma/alpha*Q)**2)
               -(determinant/alpha)*(P*P+Q*Q), "The completed square identity")
    expected_second = 6*(A*A+T*T+W*W+(1+3/MU)*(P*P+Q*Q)-lam)
    check_zero(derivatives[1]-expected_second, "The central triangle physical energy constraint")
    return {"geometry": "Three unit outer masses at an equilateral triangle of radius one and a central mass mu>0",
            "full_centered_velocity_dimension": 6, "after_first_constraint_dimension": 5,
            "velocity_definition": "v_outer=[[a,t-omega],[t+omega,-a]]*q+(p,q); v_center=-3*(p,q)/mu",
            "central_acceleration_coefficient": str(lam),
            "generic_constraint_rank": 1, "lies_in_general_Phi_zero": True,
            "full_first_derivative": str(full_first), "full_third_derivative": str(sp.factor(full_third)),
            "second_derivative": str(expected_second),
            "fourth_plus_lambda_second": str(identity),
            "alpha": str(alpha), "beta": str(beta), "gamma": str(gamma),
            "block_determinant": str(determinant), "critical_mass": str(CRITICAL_MASS),
            "strict_positive_mass_interval": "0<mu<(81+64*sqrt(3))/249",
            "conclusion_below_transition": "The first four inertia conditions force a=t=p=q=0 and omega**2=mu+1/sqrt(3), hence rigid rotation",
            "equal_mass_fourth_test_inconclusive": True,
            "all_positive_central_masses_proved": False}


def triangle_derivatives(mu=1, order=8, critical_kernel=False, progress=None):
    if not 4 <= order <= 10:
        raise ValueError("Supported derivative orders run from four through ten")
    mu = sp.sympify(mu, locals={"mu": MU})
    if not mu.is_positive:
        raise ValueError("The central mass must be positive")
    if mu.free_symbols:
        require(mu == MU, "The symbolic family uses the positive parameter mu")
        F = QQ.algebraic_field(H).frac_field(MU)
    else:
        F = QQ.algebraic_field(H)
    h, mass = F.from_sympy(H), F.from_sympy(mu)
    R, a, t, omega, p, q = ring(VARIABLES, F)

    def normalize_coefficient(value):
        if not mu.free_symbols:
            return value
        if not value.numer:
            return F.zero
        leading = value.denom.LC
        return value.raw_new(value.numer.quo_ground(leading), value.denom.quo_ground(leading))

    def normalize(polynomial):
        if not mu.free_symbols:
            return polynomial
        return R.from_dict({powers: normalize_coefficient(value) for powers, value in polynomial.items()})
    if critical_kernel:
        require(sp.simplify(mu-CRITICAL_MASS) == 0, "The semidefinite kernel is valid only at the critical mass")
        ratio = F.from_sympy(sp.cancel(9*(mu+3)/(3*(3*mu+H))))
        a, t = -ratio*p, ratio*q
    half = normalize_coefficient(F(1)/2)
    half_h = normalize_coefficient(h/2)
    points = ((F.one, F.zero), (-half, half_h), (-half, -half_h), (F.zero, F.zero))
    masses = (F.one, F.one, F.one, mass)
    jets = [[(R.ground_new(x), R.ground_new(y)),
             (a*x+(t-omega)*y+p, (t+omega)*x-a*y+q)] for x, y in points[:3]]
    jets.append([(R.zero, R.zero), (-3*p/mass, -3*q/mass)])
    pairs = {(i, j): ([], [], F.one if j == 3 else h)
             for i in range(4) for j in range(i+1, 4)}
    derivatives = [R.zero]
    for n in range(order-1):
        acceleration = [[R.zero, R.zero] for _ in points]
        potential = R.zero
        for (i, j), (squared, inverse, radius) in pairs.items():
            delta = [tuple(jets[i][aindex][axis]-jets[j][aindex][axis] for axis in range(2)) for aindex in range(n+1)]
            squared.append(normalize(sum((sum((delta[aindex][axis]*delta[n-aindex][axis] for axis in range(2)), R.zero)
                                          for aindex in range(n+1)), R.zero)))
            if n == 0:
                require(squared[0]-R.ground_new(radius**2) == R.zero, "The central triangle pair radius is incorrect")
                inverse.append(normalize(R.ground_new(F.one/radius**3)))
            else:
                inverse.append(normalize(sum(((-QQ(1, 2)*aindex-n)*squared[aindex]*inverse[n-aindex]
                                              for aindex in range(1, n+1)), R.zero)/(n*squared[0])))
            potential += masses[i]*masses[j]*sum((squared[aindex]*inverse[n-aindex] for aindex in range(n+1)), R.zero)
            for axis in range(2):
                force = sum((delta[aindex][axis]*inverse[n-aindex] for aindex in range(n+1)), R.zero)
                acceleration[i][axis] -= masses[j]*force
                acceleration[j][axis] += masses[i]*force
        for i in range(4):
            jets[i].append(tuple(normalize(value/((n+1)*(n+2))) for value in acceleration[i]))
        derivative = factorial(n+2)*sum((masses[i]*sum((sum((body[j][axis]*body[n+2-j][axis]
                                                            for axis in range(2)), R.zero) for j in range(n+3)), R.zero)
                                          for i, body in enumerate(jets)), R.zero)
        if n >= 1:
            require(derivative-2*factorial(n)*potential == R.zero, "The central triangle potential identity failed")
        derivatives.append(normalize(derivative))
        if progress:
            progress(n+2, derivatives)
    return derivatives


def derivative_records(derivatives):
    return [{"inertia_derivative_order": n,
             "terms": [{"powers": list(powers), "coefficient": str(polynomial.ring.domain.to_sympy(value))}
                       for powers, value in polynomial.terms()]}
            for n, polynomial in enumerate(derivatives, 1)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mass", default="1")
    parser.add_argument("--order", type=int, default=8)
    parser.add_argument("--critical-kernel", action="store_true")
    parser.add_argument("--symbolic-mass", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    identity = initial_identity()
    require(not (args.critical_kernel and args.symbolic_mass), "Choose the critical kernel or the symbolic mass family")
    mu = MU if args.symbolic_mass else CRITICAL_MASS if args.critical_kernel else sp.sympify(args.mass)
    output = args.output or Path("central_triangle_symbolic_equations.json" if args.symbolic_mass else "central_triangle_certificate.json")
    data = {"schema": 1, "identity": identity, "central_mass": str(mu),
            "critical_semidefinite_kernel": args.critical_kernel,
            "scope": "Exact derivative equations on a genuine family inside Phi=0; exclusion claims are recorded in separate structural and global certificates",
            "equations_only_certificate": True, "derivatives": []}
    started = perf_counter()

    def save(order, derivatives):
        data["computed_through_order"] = order
        data["derivatives"] = derivative_records(derivatives)
        output.write_text(json.dumps(data, indent=2)+"\n")
        print(f"Computed central triangle derivative {order}: {len(derivatives[-1])} terms, {perf_counter()-started:.2f} seconds", flush=True)

    triangle_derivatives(mu, args.order, args.critical_kernel, save)
    print(f"Saved {output}")


if __name__ == "__main__":
    main()
