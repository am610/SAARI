"""Check exact discriminant and resultant factors for equal-index cycles.

Use mass odds r and s to construct the normalized crossing polynomials.
After excluding known nonphysical factors, the discriminant and the
shared-sign resultant are square-free over Q. Compute the larger fifth
resultant by modular reconstruction with an integer coefficient bound.
"""

from flint import fmpz_mpoly_ctx, nmod_mpoly_ctx
from sympy import prevprime

from equal_index_polynomials import reciprocal_polynomials
from rectangle_pilot import require


def strip_supported_factors(value, supported):
    while value:
        common = value.gcd(supported)
        if common.is_constant():
            break
        value = value//common
    return value


def integer_resultant(first, second, context):
    """Reconstruct the Sylvester determinant once the modulus fixes all coefficients."""
    first_terms = {monomial: int(coefficient) for monomial, coefficient in first.to_dict().items()}
    second_terms = {monomial: int(coefficient) for monomial, coefficient in second.to_dict().items()}
    first_degree, second_degree = first.degrees()[0], second.degrees()[0]
    first_norm = sum(abs(coefficient) for coefficient in first_terms.values())
    second_norm = sum(abs(coefficient) for coefficient in second_terms.values())
    # Each row of the Sylvester determinant has coefficient l1 sum at
    # most the l1 norm of its source polynomial. Bound the determinant
    # using all choices of one entry per row, including the permutations.
    bound = first_norm**second_degree*second_norm**first_degree
    modulus = 1
    coefficients = {}
    prime = 2**61
    while modulus <= 2*bound:
        prime = int(prevprime(prime))
        modular_context = nmod_mpoly_ctx.get(("t", "r", "s"), prime)
        modular_first, modular_second = [
            modular_context.from_dict({monomial: value % prime for monomial, value in terms.items()})
            for terms in (first_terms, second_terms)
        ]
        if (modular_first.degrees()[0], modular_second.degrees()[0]) != (first_degree, second_degree):
            continue
        residues = modular_first.resultant(modular_second, "t").to_dict()
        inverse = pow(modulus, -1, prime)
        combined = {}
        for monomial in coefficients.keys() | residues.keys():
            previous = coefficients.get(monomial, 0)
            shift = (int(residues.get(monomial, 0))-previous)*inverse % prime
            combined[monomial] = previous+modulus*shift
        coefficients = combined
        modulus *= prime
    return context.from_dict({monomial: value if 2*value <= modulus else value-modulus
                              for monomial, value in coefficients.items() if value})


def odds_polynomials(context):
    t, r, s = context.gens()
    first, second = r-s*t, r+t
    first_product, second_product = first*(first-1-r), second*(second-1-r)
    potential, fifth, denominator = reciprocal_polynomials(t, first, second, 1+r, (1, r), (1, s))
    shift = denominator//(t*first_product*second_product)
    multiplier = (1+r)*(s*second_product**2*(2*first-1-r)+first_product**2*(2*second-1-r))
    reduced_fifth = (fifth-multiplier*potential)//shift
    require(fifth == multiplier*potential+shift*reduced_fifth,
            "The smaller fifth polynomial has the same admissible roots with P")
    mass_boundaries = r*s*(r-1)*(s-1)*(r+1)*(s+1)
    potential = strip_supported_factors(potential, denominator*mass_boundaries)
    reduced_fifth = strip_supported_factors(reduced_fifth, denominator*mass_boundaries)
    require(potential.degrees()[0] == 12 and reduced_fifth.degrees()[0] == 14,
            "The two polynomial degrees in the leading ratio are twelve and fourteen")

    lead = context.from_dict({(0, i, j): coefficient
                              for (power, i, j), coefficient in potential.to_dict().items() if power == 12})
    expected_lead = (((r-1)**2*s**3+(r+1)**2)*((r+1)**2*s**3+(r-1)**2)
                     *(s**2-s+1)**2*(r-1)**2*s**4)
    require(lead == expected_lead, "The discriminant denominator is nonzero for admissible mass odds")

    def cyclotomic(x):
        return x**4-x**3+x**2-x+1

    supported = (mass_boundaries*(r-s)*(r*s-1)*(r**2-r+1)*(s**2-s+1)
                 *(s**2*cyclotomic(r)+r**2*cyclotomic(s)))
    return potential, reduced_fifth, lead, supported


def fraction_eliminants(context, cases=("critical", "fifth")):
    potential, fifth, lead, supported = odds_polynomials(context)
    for name in cases:
        other = potential.derivative("t") if name == "critical" else fifth
        eliminant = integer_resultant(potential, other, context)
        if name == "critical":
            require(eliminant % lead == 0, "The derivative resultant contains the leading coefficient")
            eliminant = eliminant//lead
        reduced = strip_supported_factors(eliminant, supported)
        require(bool(reduced) and not reduced.is_constant(), f"The admissible {name} eliminant is nonconstant")
        yield name, reduced


def verify_equal_index_fraction_finiteness():
    context = fmpz_mpoly_ctx.get(("t", "r", "s"))
    for name, reduced in fraction_eliminants(context):
        _, factors = reduced.factor_squarefree()
        require(all(multiplicity == 1 for _, multiplicity in factors),
                f"The {name} eliminant is square-free at the admissible mass odds")
        print(f"Verified square-free {name} eliminant with mass degrees {reduced.degrees()[1:]}.", flush=True)


if __name__ == "__main__":
    verify_equal_index_fraction_finiteness()
