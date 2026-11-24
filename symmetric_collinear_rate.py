"""Certify the full symmetric collinear family at a pair-rate extremum.

The shape is (-1,-s,s,1) with equal unit masses and 0<s<1. Tied pairs
split the velocity test into two branches. Rebuild the rational potential
jets, the binary resultants and the isolated boundary signs.
"""

from functools import reduce
from itertools import combinations

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from rectangle_pilot import require
from taylor_dynamics import position_taylor_coefficients, potential_coefficients


FIELD = QQ.frac_field("s")
S, = FIELD.gens
RING, C, R, T = ring("c,r,t", FIELD)
POSITIONS = (-FIELD.one, -S, S, FIELD.one)
PAIRS = tuple(combinations(range(4), 2))
POTENTIAL = sum(1/(POSITIONS[j]-POSITIONS[i]) for i, j in PAIRS)
ALPHA = ((1+S)*(1+1/S**2)/4+2/(1+S))/POTENTIAL
S_SYMBOL, C_SYMBOL, R_SYMBOL, T_SYMBOL = sp.symbols("s c r t")
BOUNDARY = sp.Poly(S_SYMBOL**4-2*S_SYMBOL**3+8*S_SYMBOL**2+2*S_SYMBOL-1, S_SYMBOL)
CENTRAL = sp.Poly(S_SYMBOL**7+6*S_SYMBOL**5-S_SYMBOL**4+25*S_SYMBOL**3+2*S_SYMBOL**2-1,
                  S_SYMBOL)


def potential_forms(odd_transverse, last_order):
    """Return homogeneous Taylor coefficients using effective gravity K/U."""
    axial = (C, -C, -C, C)
    if odd_transverse:
        vertical = ((R+T)/2, (R-T)/2, (T-R)/2, -(R+T)/2)
    else:
        vertical = (R+T, -R-T, T-R, R-T)
    velocities = tuple(zip(axial, vertical, strict=True))
    kinetic = sum(u*u+v*v for u, v in velocities)
    gravity = kinetic/POTENTIAL
    series = [[(RING(point), RING.zero), velocity]
              for point, velocity in zip(POSITIONS, velocities, strict=True)]
    squared = {pair: [] for pair in PAIRS}
    inverse_cubes = {pair: [] for pair in PAIRS}
    forms = {}
    for n in range(last_order+1):
        forces = [[RING.zero, RING.zero] for _ in POSITIONS]
        potential = RING.zero
        for i, j in PAIRS:
            distance = POSITIONS[j]-POSITIONS[i]
            difference = [tuple(a-b for a, b in zip(left, right, strict=True))
                          for left, right in zip(series[i], series[j], strict=True)]
            squares, inverses = squared[i, j], inverse_cubes[i, j]
            squares.append(sum(difference[k][axis]*difference[n-k][axis]
                               for k in range(n+1) for axis in (0, 1)))
            inverses.append(RING(distance**-3) if n == 0 else
                            -sum((2*n+k)*squares[k]*inverses[n-k]
                                 for k in range(1, n+1))/(2*n*distance**2))
            potential += sum(squares[k]*inverses[n-k] for k in range(n+1))
            if n+2 <= last_order:
                for axis in (0, 1):
                    force = sum(difference[k][axis]*inverses[n-k] for k in range(n+1))
                    forces[i][axis] -= force
                    forces[j][axis] += force
        if n >= 2:
            forms[n] = potential
        if n+2 <= last_order:
            for body, force in zip(series, forces, strict=True):
                body.append(tuple(value*gravity/((n+1)*(n+2)) for value in force))
    cross_check(forms, velocities, gravity)
    return forms


def cross_check(forms, velocities, gravity):
    """Compare both Taylor constructions at rational s and rational velocities."""
    values = {S_SYMBOL: sp.Rational(1, 3), C_SYMBOL: sp.Rational(2, 3),
              R_SYMBOL: sp.Rational(3, 5), T_SYMBOL: -sp.Rational(1, 7)}
    points = [(position.as_expr().subs(values), 0) for position in POSITIONS]
    speeds = [tuple(value.as_expr().subs(values) for value in velocity) for velocity in velocities]
    last_order = max(forms)
    effective_mass = gravity.as_expr().subs(values)
    series = position_taylor_coefficients([effective_mass]*4, points, speeds, last_order)
    independent = potential_coefficients([1]*4, series, last_order)
    require(all(value.as_expr().subs(values) == independent[n] for n, value in forms.items()),
            "The symmetric collinear jets disagree with the Cartesian calculation")


def verify_resultants(forms):
    """Eliminate c squared and apply both resultants with t set to one."""
    require(all(not forms[n] for n in (3, 5)), "Odd orders must vanish on the first branch")
    allowed = sp.Poly(S_SYMBOL*(S_SYMBOL**2-1)*BOUNDARY.as_expr(), S_SYMBOL)
    c_squared = (ALPHA*T*T-(1-ALPHA)*R*R)/(4*(1-ALPHA))
    binary = {}
    for n in (2, 4, 6):
        require(all(powers[0] % 2 == 0 and sum(powers) == n for powers in forms[n]),
                "The potential form must be even in the axial velocity")
        reduced = sum(coefficient*c_squared**(a//2)*R**b*T**c
                      for (a, b, c), coefficient in forms[n].items())
        denominators = [sp.Poly(coefficient.denom.as_expr(), S_SYMBOL) for coefficient in reduced.values()]
        denominator = reduce(lambda left, right: left.lcm(right), denominators)
        require(allowed.rem(denominator.sqf_part()).is_zero, "Unexpected pole in the open branch")
        expression = (FIELD(denominator.as_expr())*reduced).as_expr().subs(T_SYMBOL, 1)
        cleared = sp.Poly(expression, R_SYMBOL, domain=QQ.poly_ring(S_SYMBOL))
        require(cleared.degree() == n, "The homogeneous resultant has the wrong degree")
        binary[n] = cleared
    resultants = [sp.Poly(sp.resultant(binary[2], binary[n], R_SYMBOL), S_SYMBOL, domain=QQ)
                  for n in (4, 6)]
    expected = sp.Poly(S_SYMBOL**8*(S_SYMBOL-1)**6*(S_SYMBOL+1)**8, S_SYMBOL, domain=QQ)
    expected *= BOUNDARY**4 * CENTRAL**2
    require(resultants[0].gcd(resultants[1]).monic() == expected.monic(),
            "The exact resultant gcd has an unclassified factor")
    print(f"Resultant degrees {tuple(value.degree() for value in resultants)}; "
          "the interior common factors are the boundary and central polynomials")


def positive_on_interval(value, interval):
    """Prove a rational coefficient positive over the isolating interval."""
    low, high = interval
    midpoint = (low+high)/2
    numerator, denominator = (sp.Poly(term.as_expr(), S_SYMBOL, domain=QQ)
                              for term in (value.numer, value.denom))
    return (numerator.count_roots(low, high) == denominator.count_roots(low, high) == 0
            and numerator.eval(midpoint)*denominator.eval(midpoint) > 0)


def verify_boundary(forms):
    """At alpha=1, use the quadratic equation to test the quartic at t=0."""
    roots = BOUNDARY.intervals(eps=sp.Rational(1, 10**12), inf=0, sup=1)
    require(len(roots) == 1 and roots[0][1] == 1, "Expected one simple boundary root")
    interval = roots[0][0]
    quadratic = {powers[:2]: value for powers, value in forms[2].items() if powers[2] == 0}
    quartic = {powers[:2]: value for powers, value in forms[4].items() if powers[2] == 0}
    require(set(quadratic) == {(2, 0), (0, 2)} and set(quartic) == {(4, 0), (2, 2), (0, 4)},
            "Unexpected velocity dependence at the boundary")
    a, b = quadratic[2, 0], quadratic[0, 2]
    c, d, e = quartic[4, 0], quartic[2, 2], quartic[0, 4]
    require(positive_on_interval(-b, interval) and positive_on_interval(c*b*b-d*a*b+e*a*a, interval),
            "The boundary quartic did not exclude a nonzero axial velocity")


def main():
    forces = [sum((POSITIONS[j]-point)/(POSITIONS[max(i, j)]-POSITIONS[min(i, j)])**3
                  for j in range(4) if i != j) for i, point in enumerate(POSITIONS)]
    require((forces[2]/S-forces[3]).numer.as_expr() == CENTRAL.as_expr()
            and all(-(POSITIONS[i]-POSITIONS[j])*(forces[i]-forces[j]) == ALPHA*POTENTIAL
                    for i, j in ((0, 2), (1, 3))),
            "The central and tied-pair force formulas did not verify")
    require((ALPHA-1).numer.as_expr().expand() == ((S_SYMBOL+1)*BOUNDARY.as_expr()).expand(),
            "The interior boundary polynomial did not verify")
    odd = potential_forms(True, 6)
    mixed = potential_forms(False, 4)
    require(mixed[3] == -48*C*R*T/(S-1)**4, "The mixed branch cubic did not verify")
    verify_resultants(odd)
    for forms in (odd, mixed):
        verify_boundary(forms)
    print("Verified both velocity branches, including alpha=1")


if __name__ == "__main__":
    main()
