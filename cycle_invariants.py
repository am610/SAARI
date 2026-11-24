"""Check the cycle force identities and angular momentum separation.

The exact algebra gives the possible values of U L^2 at each bounded
partition. Real Arb enclosures at one rational mass vector prove the
sets from different partitions are distinct as algebraic functions.
"""

from flint import arb, ctx
import sympy as sp

from rectangle_pilot import require


def verify_binary_compatibility():
    j, n, nu, shift = sp.symbols("j n nu shift")
    matrix = sp.diag(j*(j-2*nu), j*(j+2*nu)) + 3*nu**2*sp.ones(2)/2
    response = matrix.adjugate()*sp.Matrix([0, 1])
    require(sp.expand(matrix.det()-j*j*(j*j-nu*nu)) == 0
            and sp.expand(sum(response)-j*(j-2*nu)) == 0,
            "Binary determinant and inertia coefficient at a cycle")
    first, second = n+shift, n-shift
    elimination = ((2*first-n)*(second*second-n*n)+(2*second-n)*(first*first-n*n))
    require(sp.expand(elimination+6*n*shift**2) == 0, "Coinciding-center compatibility")


def verify_complex_radius_phases():
    ratio, phase = sp.symbols("ratio phase")
    delta = ratio*phase
    invariant = (4+delta)*(2+delta)**2
    reduced = sp.rem(sp.expand(invariant), phase**2+phase+1, phase)
    expected_imaginary_factor = 20*ratio-8*ratio**2
    require(sp.expand(reduced.coeff(phase)-expected_imaginary_factor) == 0,
            "The nonreal radius phase condition")
    require(reduced.subs(ratio, sp.Rational(5, 2)) == -sp.Rational(147, 8),
            "The nonreal phase gives negative U L squared")


def verify_equal_smaller_binary_responses():
    x = sp.Symbol("x")
    low = 1+x
    first = -low*(low-4)/(low**2-4)
    second = 2*low*(low+2*x)/(low**2-x**2)
    expected = 6*((1-x*x)**2+2*x**3)/((x-1)*(x+3)*(2*x+1))
    require(sp.cancel(first+second-3-expected) == 0,
            "Inertia response below the matched ratio")

    high = 3-x
    first = -3*high*(high-4)/(high**2-4)
    second = 2*high*(high-2*x)/(high**2-x**2)
    expected = -2*(x**4-6*x**3+14*x**2-24*x+21)/((x-5)*(x-1)*(2*x-3))
    require(sp.cancel(first+second-1-expected) == 0,
            "Inertia response above the matched ratio")


def verify_equal_index_second_order():
    p, frequency, inertia = sp.symbols("p omega_squared inertia", nonzero=True)
    q = -p/2
    common = -sp.Rational(3, 2)*p*q+sp.Rational(15, 8)*(p+q)**2
    quadratic = -frequency*sp.Matrix([common-3*p*(p+q)/2, common-3*q*(p+q)/2])
    left_kernel = sp.Matrix([[-3, 1]])
    require(sp.expand((left_kernel*quadratic)[0]+3*frequency*p*p/16) == 0,
            "Projection of the second-order Kepler force")
    first_derivative = -frequency*inertia*p/16
    projected_force = 3*frequency*p*p/16
    require(sp.expand(inertia*projected_force/2+first_derivative*p-frequency*inertia*p*p/32) == 0,
            "Mixed derivative compatibility at equal indices")


def verify_matching_pair_mass_ratios():
    x, t = sp.symbols("x t")
    a, b, c, d, e, f = sp.symbols("a b c d e f")
    formula = (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)
    require(sp.expand(sp.resultant(a*t*t+b*t+c, d*t*t+e*t+f, t)-formula) == 0,
            "Quadratic resultant formula")

    total = -1-sp.I*x**5
    first = {a: x*x-1, b: 2*x**6, c: -total**2*x**6}
    second = {d: 5*total, e: -5*total**3, f: total**5-x**10-sp.I*x**15}
    resultant = sp.Poly(formula.subs({**first, **second}), x, domain=sp.QQ_I)
    coefficients = resultant.rep.to_dict()
    real = sp.Poly.from_dict({degree: value.x for degree, value in coefficients.items()}, x, domain=sp.QQ)
    imaginary = sp.Poly.from_dict({degree: value.y for degree, value in coefficients.items()}, x, domain=sp.QQ)
    require(real.gcd(imaginary).as_expr() == x**4+2*x*x+1,
            "No positive matched mass ratio satisfies the equal-index resultant")


def verify_complementary_hierarchy():
    alpha, w, amplitude = sp.symbols("alpha w P", nonzero=True)
    first, second, mass_a, mass_b = sp.symbols("a b M_A M_B", nonzero=True)
    reciprocal_force = ((1-alpha)/(first*w*alpha*amplitude)
                        +alpha/(second*w*(1-alpha)*amplitude))
    potential = mass_a*mass_b*((1-alpha)**2/first+alpha**2/second)
    require(sp.cancel(mass_a*mass_b*alpha*(1-alpha)*w*amplitude*reciprocal_force-potential) == 0,
            "The two weaker crossing forces give the leading exterior potential")


def verify_complementary_projectors():
    m1, m2, m3 = sp.symbols("m1 m2 m3", positive=True)
    m4 = m1*m2/m3
    masses = (m1, m2, m3, m4)
    metric = sp.diag(*masses)
    p = sp.Matrix([m2+m4, -m1-m3, m2+m4, -m1-m3])
    q = sp.Matrix([m2+m3, -m1-m4, -m1-m4, m2+m3])
    require(sp.cancel((p.T*metric*q)[0]) == 0, "Leading circular lines are mass-orthogonal")

    for edges, active, kernel in ((((0, 3), (1, 2)), p, q), (((0, 2), (1, 3)), q, p)):
        operator = sp.zeros(4)
        for i, j in edges:
            total = masses[i]+masses[j]
            operator[i, i] = masses[j]/total
            operator[j, j] = masses[i]/total
            operator[i, j] = -masses[j]/total
            operator[j, i] = -masses[i]/total
        require((operator*active-active).applyfunc(sp.cancel) == sp.zeros(4, 1)
                and (operator*kernel).applyfunc(sp.cancel) == sp.zeros(4, 1),
                "The equal-frequency pair operator is the required orthogonal projection")


def verify_distinct_partition_invariants():
    ctx.prec = 100
    masses = (1, 2, 5, 13)

    def pair_weight(i, j):
        return arb(masses[i]*masses[j])/arb(masses[i]+masses[j]).root(3)

    two = arb(2).root(3)
    partitions = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
    intervals = ((17000, 19000), (2000, 2600), (1000, 1500))
    for (i, j, k, l), (lower, upper) in zip(partitions, intervals, strict=True):
        a, b = pair_weight(i, j), pair_weight(k, l)
        invariants = ((a+b)**3, (a+b/two**2)*(a+two*b)**2, (b+a/two**2)*(b+two*a)**2)
        require(all(lower < value < upper for value in invariants),
                f"Invariants of the bounded partition {i+1}{j+1}|{k+1}{l+1}")


if __name__ == "__main__":
    verify_binary_compatibility()
    verify_complex_radius_phases()
    verify_equal_smaller_binary_responses()
    verify_equal_index_second_order()
    verify_matching_pair_mass_ratios()
    verify_complementary_hierarchy()
    verify_complementary_projectors()
    verify_distinct_partition_invariants()
    print("Verified the cycle compatibility and separation of the three bounded partitions.")
