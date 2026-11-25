"""Check the exact discriminant factors for critical equal-index cycles.

Use mass odds r and s to construct the normalized crossing polynomials.
After excluding known nonphysical factors, the discriminant is square-free
over Q. An admissible nonreal critical root and its conjugate make the
two-variable discriminant zero set singular.
"""

from flint import fmpz_mpoly_ctx

from equal_index_polynomials import reciprocal_polynomials
from rectangle_pilot import require


def strip_supported_factors(value, supported):
    while value:
        common = value.gcd(supported)
        if common.is_constant():
            break
        value = value//common
    return value


def verify_equal_index_fraction_finiteness():
    context = fmpz_mpoly_ctx.get(("t", "r", "s"))
    t, r, s = context.gens()
    potential, _, denominator = reciprocal_polynomials(t, r-s*t, r+t, 1+r, (1, r), (1, s))
    mass_boundaries = r*s*(r-1)*(s-1)*(r+1)*(s+1)
    potential = strip_supported_factors(potential, denominator*mass_boundaries)
    require(potential.degrees()[0] == 12, "The potential polynomial has degree twelve")

    lead = context.from_dict({(0, i, j): coefficient
                              for (power, i, j), coefficient in potential.to_dict().items() if power == 12})
    expected_lead = (((r-1)**2*s**3+(r+1)**2)*((r+1)**2*s**3+(r-1)**2)
                     *(s**2-s+1)**2*(r-1)**2*s**4)
    require(lead == expected_lead, "The discriminant denominator is nonzero for admissible mass odds")

    def cyclotomic(x):
        return x**4-x**3+x**2-x+1

    supported = (mass_boundaries*(r-s)*(r*s-1)*(r**2-r+1)*(s**2-s+1)
                 *(s**2*cyclotomic(r)+r**2*cyclotomic(s)))
    reduced = strip_supported_factors(potential.discriminant("t"), supported)
    require(bool(reduced) and not reduced.is_constant(), "The admissible discriminant is nonconstant")
    _, factors = reduced.factor_squarefree()
    require(all(multiplicity == 1 for _, multiplicity in factors),
            "The critical discriminant is square-free at the admissible mass odds")
    print(f"Verified square-free critical discriminant with mass degrees {reduced.degrees()[1:]}.", flush=True)


if __name__ == "__main__":
    verify_equal_index_fraction_finiteness()
