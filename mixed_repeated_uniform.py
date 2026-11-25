"""Check the uniform 2:1 cycle obstruction for mixed repeated-mass pairs.

Normalize the two pairs to (1, lambda**2) and
(1, beta**3*(1+lambda**2)/4-1). Build the Newton inertia equations
through order five, solve for the leading center at order three, and
reconstruct the amplitude resultant over the Gaussian integers.
"""

from math import lcm

from flint import fmpz_mpoly_ctx, nmod_mpoly_ctx
import sympy as sp
from sympy.polys.rings import ring

from cycle_center_arithmetic import strip_supported_factors
from general_cycle_coefficients import symbolic_unequal_index_series
from rectangle_pilot import require


def specialized_inertia(series):
    field = series.ring.domain
    polynomials, q, center, mass, radius = ring("q C l b", field)
    imaginary = polynomials.ground_new(field.from_sympy(sp.I))
    mass_sum = 1+mass**2
    slow_total = radius**3*mass_sum
    complement = slow_total-4
    total_factor = 4+radius**3
    supported = (q, mass, radius, mass_sum, total_factor, complement, slow_total-8,
                 1+imaginary*mass**5, 1-imaginary*mass**5)

    def specialize(value):
        terms = []
        for (c, a, ai, l, li, b, bi, e, ei, fi, si, ti), coefficient in value.items():
            fraction_power = e-ei
            total_power = fi-fraction_power
            powers = (a-ai, l-li, b-bi+3*total_power, total_power-si, fraction_power, -ti)
            terms.append((c, powers, coefficient/field.convert(4**fi)))
        lowest = tuple(min(exponents) for exponents in zip(*(powers for _, powers, _ in terms)))
        generators = (q, mass, radius, mass_sum, complement, total_factor)
        result = polynomials.zero
        for center_power, powers, coefficient in terms:
            term = polynomials.ground_new(coefficient)*center**center_power
            for generator, exponent, minimum in zip(generators, powers, lowest, strict=True):
                term *= generator**(exponent-minimum)
            result += term
        return strip_supported_factors(result, supported)

    def center_coefficients(value):
        coefficients = {}
        for (amplitude, center_power, l, b), coefficient in value.items():
            term = polynomials({(amplitude, 0, l, b): coefficient})
            coefficients[center_power] = coefficients.get(center_power, polynomials.zero)+term
        return coefficients

    equations = series.constraints((1, 1), 5)
    third = center_coefficients(specialize(equations["inertia 3"]))
    require(set(third) == {0, 1}, "The order-three center equation is affine")
    constant, linear = third[0], third[1]
    result = []
    for order in (4, 5):
        coefficients = center_coefficients(specialize(equations[f"inertia {order}"]))
        degree = max(coefficients)
        substitution = sum(coefficient*(-constant)**power*linear**(degree-power)
                           for power, coefficient in coefficients.items())
        result.append(strip_supported_factors(substitution, supported))
    return result


def gaussian_integer_terms(value):
    terms = {}
    for (amplitude, center, mass, radius), coefficient in value.items():
        require(center == 0, "The center has been eliminated")
        powers = coefficient.to_list()[::-1]
        real, imaginary = (powers+[0, 0])[:2]
        terms[(amplitude, mass, radius)] = (real, imaginary)
    denominator = lcm(*(int(part.denominator) for term in terms.values() for part in term))
    return {monomial: tuple(int(part*denominator) for part in coefficient)
            for monomial, coefficient in terms.items()}


def gaussian_resultant(first, second):
    first, second = map(gaussian_integer_terms, (first, second))
    first_degree = max(exponent[0] for exponent in first)
    second_degree = max(exponent[0] for exponent in second)
    norm_first = sum(abs(real)+abs(imaginary) for real, imaginary in first.values())
    norm_second = sum(abs(real)+abs(imaginary) for real, imaginary in second.values())
    bound = norm_first**second_degree*norm_second**first_degree
    modulus = 1
    prime = 2**61
    real_coefficients, imaginary_coefficients = {}, {}
    while modulus <= 2*bound:
        prime = int(sp.prevprime(prime))
        if prime % 4 != 1:
            continue
        imaginary_unit = int(sp.sqrt_mod(-1, prime))
        context = nmod_mpoly_ctx.get(("q", "l", "b"), prime)

        def modular_polynomials(unit):
            return [context.from_dict({monomial: (re+unit*im) % prime
                                       for monomial, (re, im) in polynomial.items()})
                    for polynomial in (first, second)]

        plus, minus = [modular_polynomials(unit) for unit in (imaginary_unit, -imaginary_unit)]
        if any((f.degrees()[0], g.degrees()[0]) != (first_degree, second_degree) for f, g in (plus, minus)):
            continue
        positive = plus[0].resultant(plus[1], "q").to_dict()
        negative = minus[0].resultant(minus[1], "q").to_dict()
        inverse_two = pow(2, -1, prime)
        inverse_two_imaginary = pow(2*imaginary_unit, -1, prime)
        inverse_modulus = pow(modulus, -1, prime)
        monomials = positive.keys() | negative.keys() | real_coefficients.keys() | imaginary_coefficients.keys()
        for monomial in monomials:
            pos, neg = int(positive.get(monomial, 0)), int(negative.get(monomial, 0))
            for coefficients, residue in ((real_coefficients, (pos+neg)*inverse_two),
                                           (imaginary_coefficients, (pos-neg)*inverse_two_imaginary)):
                old = coefficients.get(monomial, 0)
                coefficients[monomial] = old+modulus*((residue-old)*inverse_modulus % prime)
        modulus *= prime

    output = fmpz_mpoly_ctx.get(("l", "b"))

    def reconstruct(coefficients):
        return output.from_dict({(mass, radius): value if 2*value <= modulus else value-modulus
                                 for (_, mass, radius), value in coefficients.items() if value})

    return reconstruct(real_coefficients), reconstruct(imaginary_coefficients), output.gens()


def verify_mixed_repeated_uniform():
    series = symbolic_unequal_index_series()
    first, second = specialized_inertia(series)
    real, imaginary, (mass, radius) = gaussian_resultant(first, second)
    total = radius**3*(1+mass**2)
    supported = mass*radius*(1+mass**2)*(4+radius**3)*(1+mass**10)*(total-4)*(total-8)
    common = real.gcd(imaginary)
    while common:
        divisor = common.gcd(supported)
        if divisor.is_constant():
            break
        common = common//divisor
    require(bool(common) and common.is_constant(),
            "The uniform resultant and its conjugate have no admissible common mass curve")
    print("Verified finiteness for a mixed repeated pair with uniform crossing signs.", flush=True)


if __name__ == "__main__":
    verify_mixed_repeated_uniform()
