"""Certify the cubic obstruction at the unequal equilateral star resonance.

Parametrize the sorted inner masses by m3/m2 on [0, 1]. At every
parameter, bound the three absolute contributions to the cubic condition
using complex Arb balls. The heaviest body's contribution exceeds the
sum of the other two, for every choice of the exterior distance signs.
Run with the dependencies in requirements-audit.txt.
"""

from flint import acb, arb, ctx, fmpq

from rectangle_pilot import require


def pairing(left, right, masses):
    return sum(masses[i]*(left[0][i]*right[1][i]+left[1][i]*right[0][i])/2 for i in range(3))


def quadratic_force(vertices, vector, masses):
    result = [[acb(0) for _ in range(3)] for _ in range(2)]
    for i in range(3):
        for j in range(i+1, 3):
            edge_plus, edge_minus = (component[j]-component[i] for component in vertices)
            v_plus, v_minus = (component[j]-component[i] for component in vector)
            square_linear = edge_plus*v_minus+edge_minus*v_plus
            linear = -square_linear/2
            quadratic = -v_plus*v_minus/2+5*square_linear**2/24
            force = (linear*v_plus+quadratic*edge_plus, linear*v_minus+quadratic*edge_minus)
            for axis, value in enumerate(force):
                result[axis][i] += masses[j]*value
                result[axis][j] -= masses[i]*value
    return result


def box_masses(ratio):
    beta = arb(fmpq(5, 576))
    denominator = 1+ratio+((1+ratio)**2-4*(1+ratio+ratio**2)*beta).sqrt()
    middle = 2*beta/denominator
    return (1-(1+ratio)*middle, middle, ratio*middle)


def cubic_terms(ratio, vertices):
    masses = box_masses(ratio)
    a, b, c = masses
    omega = vertices[0][1]
    conjugate = omega.conjugate()
    pivot = (1-b)*(omega+1)-c
    require(not pivot.contains(0), "Nonzero pivot for the star mode")
    plus12_over_ratio = (c-1+b*(omega+1))/pivot
    minus12_over_ratio = -fmpq(8, 11)*((-c+(c-1)*conjugate)*plus12_over_ratio+b*(conjugate+2))
    minus13 = -fmpq(8, 11)*(b*(1-conjugate)*ratio*plus12_over_ratio+1-2*b+(1-b)*conjugate)
    mode_scaled = []
    for edge12_over_ratio, edge13 in ((plus12_over_ratio, 1), (minus12_over_ratio, minus13)):
        mean_over_ratio = b*(edge12_over_ratio+edge13)
        mode_scaled.append((-mean_over_ratio, edge12_over_ratio-mean_over_ratio, edge13-ratio*mean_over_ratio))
    mode = tuple((ratio*axis[0], ratio*axis[1], axis[2]) for axis in mode_scaled)
    adjoint_plus_mode = (tuple(-fmpq(58, 33)*value for value in mode_scaled[0]),
                         tuple(-fmpq(14, 3)*value for value in mode_scaled[1]))
    quadratic = quadratic_force(vertices, mode, masses)
    # The cubic and Hessian pairings share a factor m3/m2. Cancel it
    # before bounding their coefficients, including near the endpoint.
    cubic = pairing(adjoint_plus_mode, quadratic, (a, b, b))
    hessian_pairing = -pairing(mode_scaled, mode, (a, b, b))/16
    first_position = b*(1-omega)+c*(1-conjugate)
    p = (first_position, first_position+omega-1, first_position+conjugate-1)
    coefficients = tuple(mass*(fmpq(10, 99)*v*hessian_pairing/position-6*cubic)
                         for mass, v, position in zip(masses, mode[0], p, strict=True))
    return tuple(abs(coefficient)/abs(position).sqrt()
                 for coefficient, position in zip(coefficients, p, strict=True))


def verify_cubic_obstruction():
    ctx.prec = 128
    omega = acb(-arb(1)/2, arb(3).sqrt()/2)
    vertices = ((acb(1), omega, omega.conjugate()), (acb(1), omega.conjugate(), omega))
    count = 256
    for k in range(count):
        ratio = arb(fmpq(2*k+1, 2*count), fmpq(1, 2*count))
        large, middle, small = cubic_terms(ratio, vertices)
        require(large > 2*(middle+small), f"Cubic star dominance on [{k}/{count}, {k+1}/{count}]")
    print(f"Verified the unequal equilateral cubic obstruction on {count} exact mass-ratio intervals.")


if __name__ == "__main__":
    verify_cubic_obstruction()
