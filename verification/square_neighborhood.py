"""Verify the positive quadratic form for the six-derivative square result.

The square has four unit masses and moment of inertia four. Rebuild the
shape Hessian from pair forces and the second and fourth derivatives of
its quadratic potential along the linearized shape dynamics.
"""

from itertools import combinations

import sympy as sp

from rectangle_pilot import require


SQRT_TWO = sp.sqrt(2)
ROTATION = sp.Matrix([[0, -1], [1, 0]])
LAMBDA = (1 + 2*SQRT_TWO)/4


def quadratic_matrices():
    points = tuple(map(sp.Matrix, ((1, 0), (-1, 0), (0, 1), (0, -1))))
    signs = (1, 1, -1, -1)
    basis = (tuple(sp.diag(1, -1)*p/2 for p in points),
             tuple(sp.Matrix([[0, 1], [1, 0]])*p/2 for p in points),
             tuple(sp.Matrix([sign, 0])/2 for sign in signs),
             tuple(sp.Matrix([0, sign])/2 for sign in signs))
    gram = sp.Matrix(4, 4, lambda i, j: sum(a.dot(b) for a, b in zip(basis[i], basis[j], strict=True)))
    require(gram == sp.eye(4) and all(sum(p.dot(v) for p, v in zip(points, direction, strict=True)) == 0
            and sum((ROTATION*p).dot(v) for p, v in zip(points, direction, strict=True)) == 0
            and sum(direction, sp.zeros(2, 1)) == sp.zeros(2, 1) for direction in basis),
            "The basis must be centered, orthonormal and perpendicular to scale and rotation")
    shape_rotation = sp.Matrix(4, 4, lambda i, j: sum(a.dot(ROTATION*b)
                               for a, b in zip(basis[i], basis[j], strict=True)))
    require(shape_rotation == sp.diag(ROTATION, ROTATION), "The basis does not verify the shape rotation")

    hessian = LAMBDA * gram
    for i, j in combinations(range(4), 2):
        delta = points[i] - points[j]
        r = delta.norm()
        pair_hessian = 3*delta*delta.T/r**5 - sp.eye(2)/r**3
        relative_basis = sp.Matrix.hstack(*(direction[i] - direction[j] for direction in basis))
        hessian += relative_basis.T * pair_hessian * relative_basis
    hessian = hessian.applyfunc(sp.simplify)
    require(hessian == sp.diag(sp.Rational(3, 4), 3*SQRT_TWO/2, sp.Rational(1, 4)+SQRT_TWO,
                               sp.Rational(1, 4)+SQRT_TWO), "The square shape Hessian did not verify")

    # Use time sqrt(lambda)*t and the derivative in that time as velocity.
    dynamics = sp.BlockMatrix([[sp.zeros(4), sp.eye(4)], [hessian/LAMBDA, -2*shape_rotation]]).as_explicit()
    dynamics = dynamics.applyfunc(lambda value: sp.expand(sp.radsimp(value)))
    matrices = [sp.diag(hessian, sp.zeros(4))]
    for _ in range(4):
        current = matrices[-1]
        matrices.append((dynamics.T*current + current*dynamics).applyfunc(sp.expand))
    return matrices


def positive_radical(value):
    """Decide positivity of a + b*sqrt(2) by rational comparisons."""
    value = sp.expand(value)
    b = value.coeff(SQRT_TWO)
    a = value - b*SQRT_TWO
    require(a.is_Rational and b.is_Rational, "The sign test requires Q(sqrt(2))")
    if b >= 0:
        return a + b > 0 if a >= 0 else 2*b*b > a*a
    return a > 0 and a*a > 2*b*b


def verify():
    matrices = quadratic_matrices()
    shifted = matrices[4] + 4*matrices[2] - sp.eye(8)/8
    blocks = ((0, 5), (1, 4), (2, 7), (3, 6))
    require(all(shifted[i, j] == 0 for i in range(8) for j in range(8)
                if not any(i in block and j in block for block in blocks)),
            "The square quadratic form must split into four blocks")
    bounds = ((3, 13), (83, 1), (40, 388), (40, 388))
    for indices, (diagonal_bound, determinant_bound) in zip(blocks, bounds, strict=True):
        block = shifted.extract(indices, indices)
        require(block == block.T and positive_radical(block[0, 0]-diagonal_bound)
                and positive_radical(block.det()-determinant_bound),
                f"The shifted quadratic form is not positive definite in block {indices}")


if __name__ == "__main__":
    verify()
    print("Verified over Q(sqrt(2)) that B4 + 4 B2 is strictly above the identity divided by eight")
