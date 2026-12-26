# Research notes and certificate index

These notes retain the detailed project record from before the repository reorganization. Run the examples here from this directory. See the [project overview](../README.md) for the current reading guide.

**The manuscript proves the planar Newtonian four-body Saari conjecture for every positive mass vector and every collision-free shape.** Every solution with constant moment of inertia about its center of mass is a relative equilibrium.

Section 1 of the [working manuscript](../manuscript/main.tex) gives the proof and links to its lemmas. The algebraic closure of a hypothetical nonrigid orbit's squared distances must be a curve. Complex boundary geometry and the binary Newton equations restrict the curve's points at infinity. Invariant comparisons and exact exclusions complete the proof across the mass families.

The theorem also gives a uniform single-instant derivative test. The least sufficient order is at least 14 by an [exact unequal-mass witness](inertia_jet_witness.py), and at most `2^18 * 81^17` by a polynomial-trajectory multiplicity bound.

## Replay the local exclusions

Install the pinned Python dependencies and put Singular on `PATH`. The verifiers use exact coefficients and rigorous ball arithmetic for root and sign bounds. The replay environment used Python 3.12 and Singular 4.4.1.

```bash
python -m pip install -r requirements.txt -r requirements-audit.txt
python doubled_mass_elimination.py --singular Singular
python triple_equal_index_elimination.py
python triple_mass_elimination.py --singular Singular
python critical_equal_index_exclusion.py --singular Singular
python fifth_equal_index_exclusion.py
python near_equal_unequal_index.py
python balanced_tie_exclusion.py
python single_repeated_tie_exclusion.py
```

The first three scripts cover the doubly and triply repeated mass vectors. The two equal-index scripts constrain the possible signed poles with equal binary frequencies and exclude their remaining phases. For distinct masses, the near-equal and balanced tie verifiers exclude the two possible arrangements with a shared invariant. The single-repetition verifier covers both remaining ties through compact interval enclosures and analytic endpoint estimates. Its near-equal boxes use the preceding near-equal certificate. The [single-repetition figure](../manuscript/figures/single_repeated_ties.pdf) illustrates the necessary ties.

The earlier [rational mass scan](rational_mass_scan.py) covers primitive integer mass totals at most 18,000. The [tied partition checks](tied_partition_slice.py) give exact local controls at two plotted crossings of invariant candidates. [Crossing figure](../manuscript/figures/invariant_ties.pdf).

## Further results and controls

The exact calculations below also record the finite-order results. At every nonsquare rectangle or rhombus of equal masses, no centered real planar velocity satisfies the first ten inertia conditions. At the square, the first four conditions force circular rigid rotation. The order-seven analytic determinant excludes an open dense subset of the joint shape and mass space.

The square, the rectangle with sides 6 and 8, the 11 shape survey, the continuous interval, and the isolated algebraic cases remain as independently checkable stages and controls. Some lower order candidates survive through the seventh or eighth derivative. The global argument includes every velocity branch and every singular linear case.

The search inside the exceptional set also settles four equal masses at an equilateral triangle and its center. Every centered real velocity satisfying the first eight conditions is a rigid rotation. Exact nonrigid controls satisfy the first seven conditions and fail the eighth, so the cutoff is sharp for that geometry. Completed exact Singular runs and their mathematical inputs are saved for replay.

For four equal masses at **every central configuration**, including the collinear one, the first nine inertia derivatives force rigid rotation. The remaining two configurations are settled by the [equal-mass rank certificate](central_equal_mass_certificate.json).

Saari's assertion holds for the **complete invariant parallelogram family with matching opposite masses**, with arbitrary positive ratio between the two pair masses. If both positions and velocities are antipodal in two opposite pairs, a constant-inertia solution is a relative equilibrium. The reduced shape equations contradict the first two coefficients of a complex continuation of the potential level. The [shape equation verifier](parallelogram_infinity.py) checks these exact coefficients. For equal masses, the separate real shape sphere proof reaches a rectangle or rhombus and uses the exact family certificates.

The reflection argument applies to arbitrary positive masses. A constant-inertia orbit with a persistent mass-preserving reflection is a relative equilibrium, including when the axis moves. For four equal masses, this and the rotational symmetry cases imply that a nonrigid candidate can be symmetric or collinear only at isolated times.

For **arbitrary positive masses**, a constant-inertia orbit with a fixed affine dependence among its four positions is a relative equilibrium. Any nonrigid candidate must change its affine dependence and span at least three affine dimensions in squared-distance space. Three fixed pair distances therefore force rigidity. The [affine dependence verifier](affine_dependence.py) checks the force coefficients and exact case splits used in the proof.

If the squared distances of a nonrigid orbit have complex algebraic closure of dimension `d`, its degree is divisible by `2^(d+1)` and is at least `2^(d+2)`. Its affine span has dimension at least `d+2`.

**Algebraic dimension three is excluded for every positive mass vector.** Every three-dimensional component of the signed potential level reaches a generic finite complex boundary where two adjacent distances vanish. The limiting disjoint and projective-infinity branches connect to that boundary by explicit local deformations. A rescaled Newton balance excludes the boundary, including when tangent velocities have poles. The [finite-end verifier](finite_complex_limits.py) checks the coefficients.

**Algebraic dimension two is excluded for every positive mass vector.** The complex infinity divisor is connected. The local force and symplectic exclusions leave only fixed double-pair types as its possible connections. Their three mass-product equalities force all four masses to agree. At equal masses, matched and unmatched binary frequencies at those last double-pair boundaries both give force contradictions.

**The equal-mass curve case is excluded in every degree.** A coincident-center pole is necessary. There the first bounded-distance correction has opposite signs in the direct binary equation and the conservation laws.

**One fixed pair separation excludes algebraic dimension two for every positive mass vector and forces rigidity at equal masses.** The fixed distance adds a pencil of lines to the circular projection. The remaining surface components still reach an adjacent complex boundary excluded by the Newton equations. The [finite-end verifier](finite_complex_limits.py) checks the pencil and its rescaled junctions.

The two-dimensional phase closure would have vanishing restricted symplectic form. Its projected velocity one-form must satisfy `dα = −L dA`, where `A` is the angular connection, and the projected normal acceleration satisfies a second-fundamental-form equation. A separate shape Hessian test in [the diameter verifier](diameter_velocity.py) excludes every real velocity through order four throughout a rational asymmetric shape box, with no angular momentum parameter in the certificate.

For any positive masses, each circular projection of a two-dimensional orbit closure must cover a projective plane with generically finite fibers. A pair of curve projections or a projective linear relation between the two circular shapes would force every reciprocal distance to vanish at a complex boundary, contradicting the constant positive potential.

**A two-dimensional squared-distance closure must have degree at least twenty-four**, for every positive mass vector. The lowest remaining signed-distance degree was four. The real inertia quadric and positive reciprocal potential exclude every surface of that degree.

At fixed conserved levels, the first 59 inertia equations already bound every physical phase component to dimension at most two. The rescaled boundary contradiction needs at most order 58. The resulting Bézout bound gives a finite degree range for orbit surfaces, with upper endpoint `78,702,110,310,400`. At equal masses the normalized potential and angular momentum of any candidate lie on finitely many algebraic curves or isolated points in the level plane. The [normalized flow verifier](normalized_flow.py) checks the phase degrees entering the bound.

For unequal masses, any remaining orbit curve is periodic up to a common rotation and has a uniform degree ceiling. A surface component of the order-59 system either meets its conjugate along the curve or is cut by the derivative of a polynomial vanishing on that component. The resulting squared-distance degree bound is about `9.68e25`, too large for a degree-by-degree enumeration.

On an orbit curve, a polar distance function cannot have a nonconstant polynomial limit in rescaled time. This removes five-pole configurations with one bounded length, four-pole configurations with a bounded edge and a weaker complementary pole or two vanishing complementary edges, and the adjacent two-edge profiles at infinity.

At squared-distance degree twenty-four, a signed surface must span at least a projective five-space. Repeated infinity conics in a four-space lead to a contradiction. With three distinct conics, the uncancelled reciprocal pole of a remaining group gives the exclusion.

For equal masses, every physical component of a hypothetical two-dimensional phase closure is a smooth compact torus or Klein bottle with a nonvanishing Newton flow. At zero angular momentum the closed velocity one-form gives a global transverse section.

For any positive masses, a nonrigid constant-inertia orbit with one-dimensional algebraic closure must repeat up to a common rotation. Its reduced phase orbit is a smooth circle in the real algebraic locus, with a nonvanishing flow.

At a generic finite equal-mass boundary with two disjoint vanishing distances and nonzero limiting separation vectors, the flow is transverse. The limiting squared-distance speed satisfies `(U − H₀) d₀² = −16/3`, where `H₀` is the potential from the four crossing edges at the boundary. When the phase divisor has a shape image of the same dimension, the signed distance zeros are simple and the canonical momentum one-form extends across the divisor.

For any positive masses, the closed one-form excludes a generic surface divisor at infinity with one bounded distance and five poles. The rescaled binary equations force a leading circular drift, and closedness of the one-form makes that drift incompatible with a nonconstant projection along the corresponding circular edge line.

Above a generic circular edge line, an infinity divisor also cannot have its complementary edge vanish in the other circular projection. The separate force comparisons cover two finite lengths, one weaker pole, and two vanishing lengths, for every positive mass vector.

The same vanishing edge in both circular projections is also excluded at generic infinity. The first displacement coefficient forces agreement of the crossing signs, and the quadratic displacement term then gives incompatible coefficients in the potential and binary force equations. The adjacent infinity profile is excluded by the scaled equations and the closed momentum form. Together these arguments exclude every infinity component whose varying circular projection lies along an edge line.

At a finite complex end of such an orbit, exactly two vanishing distances can occur only on disjoint edges whose limiting separations are nonzero complex vectors of zero bilinear square. A vanishing triangle with one true coincidence is excluded. When an equal-mass triple truly coincides, its leading distances must vanish with order `2/3` and cube-root phases, and the leading triple has null inertia. For four equal masses, exact checks through order 18 in the cube root of complex time exclude this true triple branch for every exterior sign pattern. The [finite-end verifier](finite_complex_limits.py) and the [triple-series verifier](true_triple_puiseux.py) reproduce the balances and eliminations.

Any finite point with exactly three vanishing distances must have those edges form a triangle. When all three separations are nonzero complex vectors and their masses agree, their distances vanish with order `1/2`. A cycle of exactly four vanishing edges is impossible for four equal masses.

At the general lower bound of degree eight, at least three distances on a hypothetical squared-distance curve must vanish together at a finite complex point. The [small-degree verifier](distance_curve_degree.py) checks the quadratic identities behind the pole-count argument.

For four equal masses at degree eight, the forced finite coincidence has exactly three vanishing edges, forming a triangle whose limiting separations are nonzero complex vectors. The three distances vanish with physical-time order `1/2`. The [degree-eight verifier](degree_eight_coincidence.py) checks the graph, order-ratio, and force balances that exclude four and five zeros.

**Degree eight is excluded for four equal masses.** The finite signed-distance zeros are simple, and the zero counts together with the potential and inertia identities exclude both rational and elliptic signed-distance quartics. The [finite-end verifier](finite_complex_limits.py) and [degree-eight verifier](degree_eight_coincidence.py) replay the coefficient and divisor checks.

Through squared-distance degree sixteen for four equal masses, every finite signed-distance zero is simple. The only simultaneous finite zeros are disjoint pairs and triangles with nonzero complex separation vectors. At degree sixteen, the remaining four-edge balance is ruled out by the centered force determinant and positivity of the rational quadratics.

For any positive masses at degree twelve, a signed-distance zero at infinity can occur only at a simple point of the infinity divisor, and the zero is itself simple. If a zero occurs at infinity or the infinity divisor has a repeated pair, the curve has genus at most two. In positive genus its infinity divisor is then linearly equivalent to three fibers of a real degree-two map.

For every positive mass vector, a degree-twelve curve must have a finite complex point where at least three distances vanish together. For four equal masses, exactly three vanish and form a triangle of nonzero separation vectors with zero bilinear square. A pole and zero divisor argument, followed by a planar distance identity, excludes the last rational configuration without such a point. The [small-degree verifier](distance_curve_degree.py) replays the exact identities.

For four equal masses at degree twelve, the normalization must have genus zero, one or two. At higher genus the sextic lies in a three-dimensional projective span, where the triangles and the distance hyperplanes at infinity force incompatible pole divisors on complementary edges.

For four equal masses at degree twelve, **if all distance zeros are finite, at least four triangular points are necessary**. Degree-two partial potentials and the first force coefficients exclude positive genus in the two-point case. In genus zero the pole classification and Newton's equations at a simple star of poles exclude every remaining arrangement.

At a simple star of poles with nonzero finite limits for the other three distances, the leading weighted reciprocal sum of the three diverging distances vanishes for arbitrary positive masses. The finite triple tends to a complex central configuration after circular rescaling. For four unit masses the three leading pole coefficients have distinct cube-root phases, the bounded signed distances all tend to `3/U`, and `UL²=9`.

**A star of three poles and three finite nonzero inner lengths is impossible for every positive mass vector, including when one pole has smaller order.** For a common-order star with a noncollinear triple, the bounded lengths have the same positive limit. The [finite-end verifier](finite_complex_limits.py) and [cubic verifier](star_resonance.py) force the inner masses to coincide, and the [centered Newton series](equal_inner_star_series.py) excludes that case at order nine.

For collinear limits, [the conjugate-shape verifier](collinear_star_resonance.py) checks both exceptional force-eigenvalue ratios and the cyclic branch. The [transitive-branch verifier](transitive_collinear_star.py) replays the final rational ideal membership with Singular.

**Three maximal-order poles cannot form a path or triangle for any positive masses when no length tends to zero.** At a path, the response of the two bounded binaries to the weaker crossing force has the opposite potential correction from conservation.

Exactly two maximal poles are impossible at a point where no length tends to zero. The [coefficient verifier](cluster_harmonics.py) checks the first potential correction for adjacent poles. For complementary poles, the two projected binary force equations contradict one another even when the complementary mass products agree.

**For every positive mass vector, every infinity point of a hypothetical orbit curve has four common-order poles and two finite nonzero complementary lengths.** At a mixed star, the angular and inertia balances would make the total potential nonpositive. The [finite-end verifier](finite_complex_limits.py) checks the kinetic coefficient identity.

Mixed zeros with two adjacent maximal poles are excluded for every positive mass vector. The leading forces require `m4 = (m2 m3)^(3/2)/(m2+m3)^2`. The remaining finite-edge cases contradict the potential bound on the real orbit.

The conserved quantity `UL²` takes different candidate values at infinity for different bounded partitions, outside a further proper algebraic mass subset. Hence both distances in one complementary pair are bounded everywhere on the compact curve and are constant. The two-fixed-distance theorem gives rigidity. The [cycle invariant verifier](cycle_invariants.py) checks the binary compatibility and certifies separation of the partitions at a concrete mass vector.

Among the remaining mass vectors, equal-index cycles with different scaled centers are excluded when the two bounded pairs have matching internal mass ratios. This applies to every partition of a vector of the form `(a,a,b,b)` for that cycle type.

Coinciding scaled centers require equal masses within each pair, the same frequency magnitude for both binaries, and a nonzero center constant. The [cycle invariant verifier](cycle_invariants.py) excludes all other coinciding-center orders and gives a finite candidate list for `UL²` on the two-pair mass family.

At an infinity point with no distance zero, at most four distances can have maximal pole order, for every positive mass vector. If exactly four diverge at that order, the other two edges must be complementary, even when one has a smaller pole order. For four equal masses at degree twelve with all zeros finite, the resulting count leaves four, six, or eight triangular points.

For four unit masses, a simple four-pole point with two bounded nonzero distances gives either `UL² = 1 + β + 5β²/8` with `β = 4^(1/3)`, or opposite signed pole coefficients within both complementary cross groups, according to whether the scaled binary centers differ or agree. Together with the star theorem this excludes six triangular points on a rational degree-twelve normalization with all zeros finite and a reduced infinity divisor.

For four equal masses, **squared-distance degree twelve requires a repeated infinity pair and all distance zeros finite**. With all zeros finite, every reduced-divisor pattern fails by local force balances and degree-two maps. A distance zero at infinity would force a star of poles and a triangle of zeros. The force and inertia balances exclude that arrangement in positive genus, and the divisor and force constraints exclude it on a rational curve. The remaining pole counts require four or six finite triangular points.

**Genus two is excluded for four equal masses at degree twelve.** For a repeated infinity pair, the degree-two involution and finite triangular zero counts force all six distances to have a pole at the same pair. The potential would then tend to zero.

Two adjacent double poles force either an incompatible external force on a bounded triangle or the value `UL² = 1/2` from a single bounded pair. The simple infinity pair excludes that value. The remaining pole supports are incompatible with rational normalization and its conjugate pairs of zeros.

**Degree twelve is excluded for four equal masses.** In genus one, the two infinity pairs are fibers of a real degree-two map. At the repeated pair, complementary double poles contradict the constant potential, cycles contradict the pole and zero counts, and stars supply too many triangular edge incidences.

For four equal masses, if all distance zeros are finite and no three distances vanish together, the infinity divisor needs at least four conjugate pairs, each of multiplicity at least two. A simple infinity point makes the complementary sums trace a conic on which the Gram determinant forces a square with a simple zero. The pole supports exclude curves with only two or three infinity pairs. In particular, every hypothetical squared-distance curve below degree thirty-two must have a finite coincidence of at least three distances or a distance zero at infinity.

For four equal masses at degree sixteen with a reduced infinity divisor, each infinity pair has two or four poles. The invariant comparison and divisor counts exclude every pole star. The finite count leaves four or eight triangular points, and rational normalization requires eight. With four triangles there are at most two four-pole pairs. With eight triangles and four four-pole pairs, the leading binary centers must differ at every pair.

For any positive masses, if the signed-distance infinity divisor has degree twice `d`, the multiplicity of an infinity pair plus the maximal vanishing order there is at most `d−1`. Equality forces genus at most `d−1`. At squared-distance degree sixteen this bounds the genus by three for a double zero at a simple infinity pair, a zero at a double pair, or a triple infinity pair.

For four equal masses at degree sixteen, **all distance zeros are finite**. A simple infinity pair with zeros would force `L²/(IU)=1/9`, while zeros at a double pair would force `L²/(IU)=1/25`. The local force profiles, complementary products, and divisor counts exclude these possibilities on every reduced and nonreduced infinity divisor. Every degree-sixteen candidate therefore has a finite triangle of zeros.

**A triple infinity pair is excluded at degree sixteen.** Two adjacent triple poles give an angular invariant incompatible with the remaining simple pair. For complementary triple poles and triple-pole cycles, paired orders and the complementary sums give impossible finite zero counts. A triple-pole star also fails the finite triangle counts.

For four equal masses, at a star of three poles of common order `n` the three bounded distances equal `3/U` through order `n`, and the leading polar coefficients have distinct cube-root phases. This excludes every double pole star at degree sixteen.

**The degree-sixteen infinity divisor must be reduced.** The local force orders rule out adjacent double poles. At a cycle of poles of common order `n`, the two bounded distances have no corrections of orders `1` through `n-1`. At two complementary poles the inverse cubes within each bounded pair agree through order `2n-1`. These identities and the angular and divisor constraints exclude `2A+2B` and `2A+B+C`.

**Degree sixteen is excluded for four equal masses.** The final pole pattern has complementary group multiplicities `(3,3,2)` and eight nonreal finite triangles. Two complementary distances lie on an explicit conic and define a degree-two map. Its involution determines an invariant distance ratio with incompatible values on two exchanged infinity pairs.

**Every infinity pair at degree twenty has multiplicity at most two.** At a no-zero pair of multiplicity `n` with all poles of order `n`, the squared-distance degree is at least `12n` for complementary two-pole supports, `8n+4` for stars, and `8n` for cycles. At any infinity pair of multiplicity `n` with distance zeros, the poles form a star, the opposite triangle has a common zero order `s`, and the angular ratio is `L²/(IU) = s²/(2n+s)²`. These restrictions, the adjacent-pole force orders, and a finite zero count exclude `4A+B`, `3A+2B`, and `3A+B+C`.

**Two double infinity pairs are excluded at degree twenty.** For pairs without distance zeros, the first allowed corrections of the bounded distances and the squared-sum pole counts exclude `2A+2B+C`. With a zero triangle at one double pair, its degree-two distance map forces real leading ratios, which violate the force balance.

**The degree-twenty infinity divisor must be reduced.** In the last single double pair case, two distances give an explicit degree-two map. The real root counts of their cubic numerators determine how its involution exchanges two triangle labels, which contradicts the limits of the other distances. The five remaining infinity pairs are simple and any zeros there have order at most two.

**All distance zeros at degree twenty are finite.** The five simple infinity pairs have two or four poles, with at most one two-pole pair. If a two-pole pair is present, the other four are cycles with different leading centers. Without a two-pole pair there are five cycles, at most one with coincident leading centers.

**Degree twenty is excluded for four equal masses.** The remaining pole patterns require twelve finite triangles. The first corrections of the bounded distances force either a conic with no real triangle points or a contradictory sign in a divisor identity. A hypothetical nonrigid equal-mass orbit with one-dimensional squared-distance closure must have degree at least twenty-four.

**Infinity multiplicities four and five are excluded at degree twenty-four.** The local force and divisor bounds exclude every divisor `nA+B` with `n≥2` in any degree. The remaining quadruple-pair supports at degree twenty-four fail a second-order calculation of the bounded triangle or the complementary pole constraints.

**Triple infinity pairs are also excluded at degree twenty-four.** The bounded-distance corrections rule out triples without zeros. For triples with zero triangles, real degree-two maps and finite incidence counts exclude the remaining pole divisors.

At a pole cycle of common order `n` with different leading binary centers, the fast and slow circular exponents have magnitudes `2n` and `n`. The bounded distance sum and square sum satisfy the same affine relation through order `2n−1` as at simple cycles. The force comparison holds at every pole order.

**The normalization rules out pure complementary two-pole supports at every pole order.** For four equal masses, the transverse force makes the centers of the two polar pairs coincide, which forces rigidity. A pole star or a cycle with different leading centers cannot repeat, because each signed distance would have a Laurent expansion in a proper power of the local uniformizer.

**Three double infinity pairs are excluded at degree twenty-four.** Any remaining double pair must carry a triangle of distance zeros. A no-zero double cycle with a lower pole of its center separation is the only no-zero double support left by the local analysis, and its angular invariant excludes a simple pair or a double pair with zeros.

**The degree-twenty-four infinity divisor must be reduced.** For the remaining divisors with one or two double pairs, the zero triangles force incompatible finite incidence counts or constant-product corrections. The only degree-twenty-four possibility has six simple infinity pairs.

**Degree twenty-four is excluded for four equal masses.** The second-order force balance fixes the phase relations of the remaining simple cycles. Their divisor identities and a quartic for the three spectator distances exclude the last triangle patterns. A hypothetical nonrigid equal-mass orbit with one-dimensional squared-distance closure must have degree at least twenty-eight.

**Degree twenty-eight has no infinity pair of multiplicity five or six.** The same argument eliminates all divisors `nA+2B` and `nA+B+C` for `n≥4` at any degree. The normalization also classifies double and triple pairs without distance zeros as cycles with a lower pole of their binary-center separation. Their angular invariants distinguish the double and triple cases.

**Degree twenty-eight has no quadruple infinity pair.** Angular invariants and finite zero counts eliminate the quadruple pole stars. For the remaining two-maximal-pole supports, real degree-two maps force an incompatible second derivative or an incompatible ratio of leading poles.

**Degree twenty-eight has no triple infinity pair.** The angular ratios and shared zero edges exclude the other repeated pairs. With four simple pairs, the available pole incidences and the finite triangle weights are incompatible. Any remaining degree-twenty-eight divisor has simple pairs and double pairs with distance zeros.

**For four equal masses, all distance zeros on an orbit curve are finite, in every degree.** At a pole star whose opposite triangle vanishes, both leading circular force equations must vanish. They force a signed collinear triangle with incompatible squared ratios. This also excludes every double infinity pair at degree twenty-eight, leaving seven simple pairs. For unequal masses, the same simultaneous force cancellations would require one internal inverse square root of mass to equal the sum of the other two.

**If every infinity pair is simple, all supports are cycles.** Any ordinary star would force a constant divisor product in each complementary group. Its sign would make the partial potential of three distances exceed the total potential. When all cycles have different leading centers, the three complementary groups have equal polar degrees and the squared-distance degree is divisible by twelve.

**Degree twenty-eight is excluded for four equal masses.** The finite zero weights allow at most one cycle with coincident leading centers. The second-order constraints and the fourth-order bounded distances then exclude all seven-cycle patterns. A hypothetical nonrigid orbit with one-dimensional squared-distance closure must have degree at least thirty-two.

**At degree thirty-two only eight simple cycles remain.** First-order force corrections exclude adjacent maximal poles at every quadruple pair. The complementary square sums and the lower poles of the binary-center separation exclude the other repeated pairs.

**Degree thirty-two is excluded for four equal masses.** Subtracting the bounded lengths at a coincident-center cycle produces a distance ratio with too many preimages of `i` for its degree. The group pole counts exclude every distribution of eight cycles. The lower bound for a one-dimensional squared-distance closure is now thirty-six.

**Degree thirty-six has two remaining infinity patterns.** The divisor either has nine simple cycles with different leading centers or three triple cycles with a double pole of the binary-center separation. In the reduced case, a degree-four distance ratio forces the total distance sum to be constant if any simple cycle has coincident leading centers, contradicting the physical potential.

**Degree thirty-six is excluded for four equal masses.** For the nine simple cycles, a parity obstruction excludes conic fibers, and the spectator quartic cancels every finite partial-potential pole with its full order. At a coincident-center cycle of any pole order, the three complementary distance products have sum tending to minus half the squared difference of the two bounded lengths. This contradicts positivity for the three triple cycles. The lower bound for one-dimensional squared-distance closures is now forty.

**Every equal-mass infinity pair is a simple cycle, in every degree.** The first exterior force on a pair of adjacent maximal poles is incompatible with the internal binary or triangle corrections. Angular momentum rules out repeated cycles, and the complementary square sums force a nonreal divisor ratio if two complementary maximal poles have a lower polar group.

**Degree forty is excluded for four equal masses.** The ten simple cycles leave two final arrangements with coincident leading centers. In each arrangement an exact divisor identity would give a real constant whose local phase is nonreal. The lower bound for a one-dimensional squared-distance closure is now forty-four.

**Both types of leading binary centers must occur in every degree.** The plus equation on the attached edge rules out the last finite true-pair resonance without a degree bound. The conic and spectator-quartic arguments then exclude divisors consisting entirely of different-center cycles, while the complementary products exclude divisors consisting entirely of coincident-center cycles.

**The finite zero graphs are fully classified for four equal masses.** Only two complementary edges or the three edges of a triangle can vanish at a finite point. Each zero is simple and comes from a nonzero complex separation. In particular no additional edge can vanish at a triangle.

**Degree forty-four is reduced to three cycle patterns.** The complementary group multiplicities must be `(7,7,8)`. There can be one coincident-center cycle with twenty-four triangles, two bounding different groups with twenty-eight triangles, or three with twenty-eight triangles.

**A coincident-center cycle induces global label symmetries.** Each swap within a bounded binary preserves the signed-distance curve and exchanges the conjugate points. Their product fixes both points. Before the last degree-forty-four exclusion, the double-swap symmetry leaves one pattern, with one coincident-center cycle and twenty-four finite triangles.

**One-dimensional equal-mass counterexamples have a single pair of conserved levels.** With `β = 4^(1/3)`, these are `UL² = 1 + β + 5β²/8` and `U²I = 39 + 201β/8 + 63β²/4`. The exact values are available as two equality constraints in the real diameter chart. Below degree seventy-two, all coincident-center cycles must bound the same group.

**The time differential bounds the genus of an orbit curve.** Its finite zeros and infinity poles give the exact genus of the phase cover. Any additional branching of time on the signed-distance curve is collinear. In the last degree-forty-four case the signed-distance genus is at most six and the label-symmetry quotient has genus at most three.

**Degree forty-four is excluded for four equal masses.** The sixth-order bounded-distance corrections give a real degree-two map whose involution is a single label swap. The two bounded distances then have rational forms whose coefficient signs prohibit a shared finite zero, although their divisors require four. The lower bound for one-dimensional squared-distance closures is now forty-eight.

**Degrees forty-eight through sixty-four are excluded.** The binary swaps and the sixth-order correction rule out occupied-group multiplicity eight beyond eleven pole pairs. The same swaps make the finite triangle count divisible by eight when all coincident-center cycles bound one group. That excludes the last degree-sixty-four pattern and raises the lower bound to sixty-eight.

**Before the all-degree curve exclusion, degree sixty-eight reduces to three count patterns.** The complementary group multiplicities are `(12,11,11)`. One coincident-center cycle can have thirty-two or forty triangles, and two can have forty. A divisor ratio excludes the three-cycle case.

At every real collision-free shape with positive masses, the homogenized inertia equations through order 59 exclude all nonzero complex velocity directions with zero kinetic quadratic form. This makes the complex velocity fiber finite, including at rank loss. The [affine-line verifier](affine_line_potential.py) checks the Wronskian degree bound used in the proof.

For any positive masses, **any two fixed pair distances** force a constant-inertia trajectory to be rigid. For disjoint pairs the proof uses the fixed distance between the pair centers and the complex limits of the relative angles. For pairs that share a body it uses the radial equations of the two fixed rods to rule out angular poles and cancellation of the potential at complex infinity. The [disjoint-pair verifier](fixed_disjoint_pairs.py) and [adjacent-pair verifier](fixed_adjacent_pairs.py) check the respective coordinates and force identities.

For arbitrary positive masses, **two fixed distances from the center of mass** also force rigidity. The complex force limits and the constant potential give incompatible constraints on the first correction at a pole of the relative angle. The [center-radius verifier](fixed_center_radii.py) checks the coefficients and polynomial elimination.

Rigidity also follows if one body keeps both a fixed center-of-mass radius and a fixed distance to a second body. The [mixed-constraint verifier](fixed_incident_center.py) checks the inertia identity and the force limits for this case.

The same holds when the fixed pair is disjoint from the body with fixed radius. Thus **any two of the ten separations among the four bodies and their center of mass force rigidity when fixed**, for every positive mass vector. In the disjoint case the [Jacobi and equilateral verifier](fixed_disjoint_center.py) checks the force corrections and the exact elimination for the limiting triple.

For equal masses, an extremum of the weighted rate of affine dependence selects an asymmetric, noncollinear state on any hypothetical nonrigid orbit closure. The [affine rate verifier](affine_rate_generic.py) gives an exact order-six exclusion for all four label choices on an open dense set of selected geometries. The exceptional locus remains to be resolved.

For any fixed positive masses, a sequence of unit-inertia constant-inertia solutions cannot approach a configuration with one coincident pair and two distinct exterior bodies. The two-pair limit requires comparable scales and equal limiting Kepler frequencies. A triple limit also requires comparable internal scales, and its fast motion is a three-body relative equilibrium. The separated-scale proofs use a polynomial differential equation for the slower three-body background and the nonzero tidal harmonic of the tight binary. The two remaining cluster partitions give only two possible limits of `|L|` for four unit masses at unit inertia, `2` and `sqrt(3 sqrt(3)/2)`.

Both fast limits of an equal-mass triple are excluded. In the equilateral case the expanding and contracting shape directions keep the correction at tidal order, leaving a nonvanishing exterior third harmonic. In the collinear case the inner shape frequencies cannot supply the forced second harmonic. For four equal masses the two-pair limit would require equal limiting binary sizes and `|L|` tending to `2` at unit inertia. The two internal spin signs determine the first angular momentum correction. The eccentricities must be at most of tidal size, and the fourth and sixth crossing harmonics exclude this last collision limit. Thus **all four-equal-mass constant-inertia states at unit inertia lie in a uniformly collision-free compact region**. The separation bound is qualitative. The [cluster harmonic verifier](cluster_harmonics.py) checks the Hessians, spectral conditions, and harmonic coefficients exactly.

The first six inertia derivatives force rigid rotation throughout an **open neighborhood of the square**, with arbitrary real planar velocities. The result covers an entire interval just above the minimum of the scale-invariant potential \(\sqrt I U\). The proof uses an exact positive quadratic combination of two derivatives of the normalized potential in the linearized shape dynamics.

The three other equal-mass central shapes also have complete open-neighborhood exclusions. The first eleven derivatives suffice near the collinear configuration, twelve near the concave kite, and sixteen near the centered equilateral triangle. The last proof uses a cubic coefficient to rule out oscillations whose quadratic potential stays constant. These exclusions and a force bound near collision give a **uniform positive lower bound on `1 - L²/(I U)`** for any nonrigid equal-mass state satisfying the first sixteen inertia constraints. The global gap is qualitative. With unit inertia and shortest distance at most `1/12`, the explicit bound is `1/96` and needs only the second and fourth conditions.

For masses in an open neighborhood of equality, the first forty inertia derivatives force rigid rotation throughout neighborhoods of all central configurations. Orders six, eleven and twelve still suffice for the continued square, collinear shape and concave kite. The continued triangle uses the full quadratic spectrum and a modular nonresonance check. The same mass neighborhood can be chosen to retain a uniform normalized angular momentum gap for nonrigid states passing order forty. The sizes of the neighborhoods and the gap are qualitative.

The collision exclusion also holds uniformly as the masses approach equality. The triple analysis separates the lower quadratic harmonic from the cubic one, and the two-binary analysis retains the mass weights while isolating the fourth and sixth harmonics. Compactness, the equal-mass theorem, and the angular momentum gap give the full result on an open mass neighborhood. Its radius is qualitative.

## Run on a laptop

The calculations use Python, SymPy and NumPy on the CPU. From this directory, with the dependencies in requirements.txt installed, run

~~~sh
python3 square_pilot.py
python3 square_neighborhood.py
python3 rectangle_pilot.py
python3 rectangle_family.py --output rectangle_survey.json
python3 rectangle_symbolic.py --output rectangle_interval_certificate.json
python3 rectangle_exceptions.py --output rectangle_exception_certificate.json
python3 rectangle_global.py --output rectangle_global_certificate.json
python3 -m unittest -v test_dynamics test_rectangles
~~~

The square script checks a rotating triangle with masses 1, 2, and 3, verifies a symbolic identity for all velocities at the square, and distinguishes a rigid rotation from a changing shape that passes the first three derivative tests.

The [square neighborhood verifier](square_neighborhood.py) rebuilds the shape Hessian from the Newtonian pair potential and proves the needed positive definiteness over `Q(sqrt(2))`. The manuscript gives the nonlinear argument and the comparison with the other equal-mass central configurations.

The [other central neighborhood verifiers](central_neighborhoods.py) rebuild two degree-five full row rank certificates and the modular cubic checks for the centered triangle. Run `python3 central_neighborhoods.py` with `requirements-audit.txt` installed.

The rectangle script starts with six free centered velocity components. The first and third derivative constraints remove two components. The fifth derivative splits the remaining search into branches. Exact Sturm counts exclude one branch at order six, and polynomial coprimality excludes the other at order eight. An explicit changing shape control passes the first five derivatives and fails the sixth. The completed rectangle run took about one second in this workspace with Python 3.11 and SymPy 1.14.0.

The independent Taylor module expands Newton's equations directly. The tests check a known circular binary through order eight, the original pair formulas at a rational rectangle state, and energy conservation. The rectangle script also checks the potential identities through every computed derivative. All calculations use exact arithmetic.

The general rectangle script retains all three factors of the fifth derivative and includes every case where a divided velocity is zero. Its default survey checks 11 rational shapes, from 119:120 to 199:19800. Every surveyed shape is excluded by order eight. The listed derivative orders are upper bounds. They are not asserted to be minimal.

The symbolic script computes over the rational function field in the shape parameter. Its original interval proof covers `49/100 <= u <= 51/100` using a Mobius transformation and Descartes' rule. The symbolic force calculation is checked against a separate implementation through order eight at two exact shapes, and through order ten in both zero mode branches. Additional controls check fixed pseudodivision and rejection of an unhandled physical parameter. Fourteen tests pass.

The exception script computes the sixth and tenth derivative resultants modulo 101 and certifies coprimality with each degree 347 parameter factor. It also checks the other zero mode branch, all zero velocity charts, and the mixed branch at every isolated real root in the physical parameter domain. All 22 parameter roots are excluded by order ten. Exchanging the rectangle axes can give two parameter descriptions of one shape, so 22 parameter roots does not mean 22 distinct aspect ratios.

The global script proves the mixed branch exclusion throughout the nonsquare physical domain, handles all zero velocity charts, and resolves both degree 12 factors without dividing by their vanishing Cramer numerators. A fixed sequence of pseudodivision operations makes the modular critical case elimination valid under specialization. It also verifies that the earlier polynomial normalizations differ from the raw equations only by nonzero rational constants.

On a fresh machine, install the dependencies in a Python environment with the following command.

~~~sh
python3 -m pip install -r requirements.txt
~~~

## Reproduce the certificate and note

Regenerate the checked integer polynomials, rational intervals, and modular Bezout identity with

~~~sh
python3 rectangle_pilot.py --certificate rectangle_certificate.json
~~~

The [certificate](rectangle_certificate.json) records the exact polynomial coefficients in descending powers of the velocity ratio. The [manuscript](../manuscript/main.tex) gives the branch argument, full numerator coefficients, and the limits of the result.

The [survey certificate](rectangle_survey.json) records all branches for each listed shape. The [interval certificate](rectangle_interval_certificate.json) contains the symbolic numerator polynomials, resultant factors, normalization checks, and polynomial sign certificates for the continuous interval. It also isolates the real roots of every resultant factor in the physical parameter domain, providing exact locations for the next investigation. These locations are elimination exceptions and are not established physical candidates. Integer coefficients in these two files are stored as strings to preserve exactness in JSON readers.

The [exception certificate](rectangle_exception_certificate.json) contains the tenth derivative numerators, modular resultant identities, and branch checks that resolve the two large parameter factors. Its scope is those isolated parameter roots. It does not assert exclusion at every parameter outside the earlier continuous interval.

The [global certificate](rectangle_global_certificate.json) completes the nonsquare rectangle exclusion. It records the mixed branch gcds, singular case checks, all resultant factor classifications, the tenth derivative identities, and the direct critical factor eliminations. It uses the exact base factorizations produced by `rectangle_symbolic.py` and records that input file's SHA256 hash. Its independently reconstructed raw numerators are checked against the base polynomial definitions. Use `--recompute-base-resultants` to repeat the already verified base resultant construction as well.

For an individual geometry or a chosen parameter list, use

~~~sh
python3 rectangle_family.py --half-sides 5 12 --output rectangle_5_12.json
python3 rectangle_family.py --u 1/2 3/5 2/3 --output selected_rectangles.json
~~~

The current general survey requires positive rational half sides and a rational half diagonal. The square uses its separate benchmark. The symbolic interval proof covers real parameter values throughout its stated interval.

## Active continuation beyond rectangles

Calculations now extend to centered parallelograms with all six initial velocity components retained. Twenty skew geometries have exact homogeneous matrix certificates excluding all centered real velocities through derivative eight. Eight use rational Cartesian positions. Twelve use a rational Gram metric, allowing irrational Cartesian heights with exact rational force coefficients. The first skew case also has an exclusion through derivative seven: a 1820 by 1820 integer minor is nonzero modulo 101.

The fixed minor continues as an explicitly defined real analytic function of the two shape parameters. Its nonzero base value proves an exclusion on an open dense set of parallelogram shapes through derivative seven. The full exceptional zero set has not been classified, so this does not prove the claim for every parallelogram.

The separate rhombus calculation is complete: every nonsquare rhombus with four identical positive masses is excluded by tests through order ten. Its fifth derivative has coefficients that vanish individually at diagonal ratio 2. The mixed branch is parameterized without division by either coefficient, and those cases remain included. A degree 20 critical factor and a degree 320 ordinary factor are both resolved exactly.

Reproduce these continuation calculations with

~~~sh
python3 parallelogram_pilot.py
python3 parallelogram_pilot.py --order 7 --matrix-degree 12 --output parallelogram_order_seven_certificate.json
python3 parallelogram_generic.py
python3 parallelogram_survey.py
python3 parallelogram_gram.py
python3 parallelogram_gram_survey.py
python3 rhombus_global.py
python3 -m unittest -v test_parallelograms
~~~

The [seventh derivative witness](parallelogram_order_seven_certificate.json), [analytic continuation certificate](parallelogram_generic_certificate.json), [skew survey](parallelogram_survey.json), and [rhombus family certificate](rhombus_global_certificate.json) record the results. The files `rectangle_macaulay_control.json` and `rhombus_macaulay_control.json` record cases where the homogeneous rank test is unresolved. Those geometries are settled by the separate family calculations. A deficient modular rank does not establish a physical candidate.

The matrix method requires full homogeneous row rank. Its nonzero integer minor lifts from a finite field to characteristic zero. Tests include a genuine rational root that becomes an affine unit equation modulo 101, protecting against an invalid lift based only on an affine modular Groebner basis.

The [Gram metric survey](parallelogram_gram_survey.json) covers the twelve additional skew shapes. Scalar products use the fixed initial Gram metric throughout the Newtonian series. The chart covers every nondegenerate parallelogram over real parameters, although the survey certifies only its listed rational values. An independent Cartesian series at an irrational height agrees through order six. One sampled shape requires prime 103 after a deficient reduction at 101; both attempts are recorded.

## General shapes and positive masses

The [general configuration pilot](configuration_pilot.py) starts with six independent centered velocities for arbitrary positive rational masses. The first and third derivative rows are calculated directly from positions and accelerations. A cleared kernel matrix uses a fixed two column pivot without dividing by its determinant, leaving four free velocity variables whenever that pivot is nonzero.

The [base witness](configuration_pilot_certificate.json) excludes a skew equal mass shape through order seven. The [general analytic certificate](configuration_generic_certificate.json) verifies every continued generator at that base and specifies a fixed homogeneous minor. The pivot times this minor is a nonzero real analytic function on a connected chart of general four body shapes and positive masses. Its nonzero set is open and dense. The same base proves an open dense result separately for equal mass shapes. This joint generic result does not establish the assertion for every fixed unequal mass vector.

The [projective certificate](configuration_projective_certificate.json) uses the kinetic energy condition to reduce the base matrix from 1820 to 364 rows. On a complete rank-two velocity chart, the resulting four forms characterize the real velocity directions satisfying the seven derivative conditions. The complex projective resultant supplies a condition independent of the velocity basis for studying the noncentral exceptional configurations.

A separate nonparallelogram geometry has [an equal mass exclusion](configuration_circle_certificate.json) through order eight and [an unequal mass exclusion](configuration_unequal_certificate.json) for masses 1, 2, 3, and 4 through order eight. Both include every centered real planar velocity. The equal mass example needs prime 103 because the chosen velocity basis loses rank modulo 101. That deficient reduction is retained in the certificate.

~~~sh
python3 configuration_pilot.py
python3 configuration_generic.py
python3 configuration_generic.py --energy-projective
python3 configuration_pilot.py --geometry circle --order 8 --matrix-degree 9 --output configuration_circle_certificate.json
python3 configuration_pilot.py --geometry circle --masses 1 2 3 4 --order 8 --matrix-degree 9 --output configuration_unequal_certificate.json
python3 -m unittest -v test_dynamics test_rectangles test_parallelograms test_configurations test_exceptional_triangle test_slice
~~~

The complete suite has 61 passing tests. It includes direct pair formulas, independent Cartesian Taylor series, exact conservation controls, complete velocity kernels, rejection of an invalid modular lift, retries after a bad prime, the exceptional mass transition, the completed exact CAS basis, symbolic mass specialization, and complete real frame coverage. The full 49 test run took 179 seconds while CAS jobs were active; the two added frame continuation controls and the ninth and tenth derivative specialization control also pass. Saved full row minors for the general shape examples were reconstructed and verified separately.

## Search inside the exceptional set

The open mathematical case is the unequal-mass orbit curve. The finite-order calculations below also study the exceptional set `Phi=0`. A zero of one selected minor can reflect its matrix choice, a singular velocity pivot, a rigid rotation, or an unresolved finite-order state.

The first structural target is three unit outer masses at an equilateral triangle of radius one, with a positive central mass `mu`. Every such mass ratio is a central configuration, so the first and third inertia constraints are dependent before reducing velocities. This is a genuine family inside `Phi=0` for every choice of the generic pivot. All six centered velocity components are retained before the first constraint leaves five free variables.

The [exact structural certificate](central_triangle_exception_certificate.json) proves that the first six inertia conditions force rigid rotation whenever `0 < mu <= (81+64*sqrt(3))/249`, approximately 0.7705. Below the endpoint, an exact fourth derivative identity is positive and only four conditions are needed. At the endpoint it becomes semidefinite. The fifth condition restricts the remaining directions to three symmetry lines, and a sixth derivative quadratic with negative discriminant excludes every nonrigid direction. This is a completed result for that stated mass range.

Four equal masses correspond to `mu=1`, above this transition. Their fourth derivative identity has both signs. The [unrestricted equations](central_triangle_certificate.json) retain all five remaining velocity variables through derivative ten. The [completed exact CAS certificate](central_triangle_global_certificate.json) proves that the first eight inertia conditions force rigid rotation for **every centered real planar velocity** at this geometry. Two exact characteristic zero algorithms returned the same standard basis through order eight. The basis contains the positive polynomial `r**2+1` after the nonrigid mean velocity substitution. A third exact calculation through order ten returned the same basis.

The [reversing symmetry certificate](central_triangle_reversing_certificate.json) completes one sector at `mu=1`. In this sector `a=p=0` and all odd conditions through order nine vanish automatically. The second and fourth conditions reduce the problem to two velocity ratios. Exact sixth and eighth derivative elimination excludes every nonrigid velocity in this sector. The certificate also constructs two real ratio branches that satisfy the first seven conditions exactly and fail the eighth. Their approximate eighth derivatives are 11604.5 and 22790.5. These are finite derivative controls, not constant inertia motions.

~~~sh
python3 central_triangle.py --order 10
python3 central_triangle.py --critical-kernel --order 8 --output central_triangle_critical_certificate.json
python3 central_triangle_exception.py
python3 central_triangle_reversing.py
python3 central_triangle_global.py
python3 -m unittest -v test_exceptional_triangle
~~~

The [Singular exporter](central_triangle_search.py) separates the nonrigid mean velocity from rigid rotation and exports the unrestricted equations over `Q(sqrt(3))`. The exact script is [audit/central_triangle_search.sing](audit/central_triangle_search.sing). The [finite field diagnostic](central_triangle_modular_diagnostic.json) remains a discovery stage and is not used as a characteristic zero proof. The completed exact runs are separately saved as [order eight standard basis input](audit/central_triangle_exact_order_eight_std.sing), [order eight output](audit/central_triangle_exact_order_eight_std.log), and corresponding `slimgb` and order ten files in `audit`. Their reported CPU times are 616, 629 and 634 seconds. The global certificate checks the exact mathematical input and saved output provenance, verifies input polynomial consistency independently, and checks all rigid controls. The exporter enforces an irreducible coefficient field for modular diagnostics.

~~~sh
python3 central_triangle_search.py
python3 central_triangle_search.py --run --timeout 1800
python3 central_triangle_search.py --prime 101 --method std --run --script audit/central_triangle_search_modular.sing --output central_triangle_modular_diagnostic.json
python3 central_triangle_global.py --recompute
~~~

The CAS search and full replay commands require the Singular executable. Fast consistency verification of the saved completed runs uses the ordinary calculation dependencies. The generated script can be transferred to another machine without changing its mathematical input. An explicit multiplier witness for an equivalent real frame at `mu=1` has now been exported and verified independently, as described below. For the current scope of the accompanying Lean 4 formalization (`../lean/`), see [Lean 4 formalization, conditional blueprint, and novelty assessment](#lean-4-formalization-conditional-blueprint-and-novelty-assessment) below.

## Symbolic central mass continuation

The [mass diagnostic sweep](central_triangle_mass_sweep.json) checks `39/50, 4/5, 5/6, 9/10, 1, 101/100, 11/10, 3/2, 2, 3, 5, 10`. Every sampled mass has the modular `r**2+1` obstruction through order eight. Prime 101 is rejected at `101/100` because the mass becomes zero; that case succeeds at 103. These are finite field diagnostics. They do not prove a characteristic zero exclusion or establish any real surviving velocity.

The exact symbolic equations are saved [through order eight](central_triangle_symbolic_equations.json) and [through order ten](central_triangle_symbolic_order_ten.json). Coefficients lie in `Q(sqrt(3))(mu)`. The exporter clears only powers of `mu` and nonzero constants, retaining every positive physical mass. Independent fixed mass calculations agree at `4/5`, `3/2` and `2`, and an independent Cartesian Taylor calculation agrees at `4/5`.

~~~sh
python3 central_triangle_mass_sweep.py
python3 central_triangle.py --symbolic-mass --order 10 --output central_triangle_symbolic_order_ten.json
python3 -m unittest -v test_central_mass_family test_central_triangle_frame
~~~

The [real frame](central_triangle_frame.py) removes the artificial complex isotropic orientation component of the original mean velocity chart. For a nonzero real mean, write `p=rho*cos(theta)`, `q=rho*sin(theta)`, with `rho>0`, and set

~~~text
a = rho*(X*cos(theta)+Y*sin(theta))
t = rho*(Y*cos(theta)-X*sin(theta))
b = rho*cos(3*theta), c = rho*sin(3*theta)
~~~

Then `b**2+c**2=rho**2`. Exact Fourier reduction leaves polynomial equations in `X,Y,b,c,omega,mu`. The fourth condition becomes `A*(X**2+Y**2)+2*C*X+B=0`, with the earlier coefficients `A,B,C`. This covers every real mean direction, including `p=0`; the zero mean case separately forces rigid rotation. Higher conditions are divided only by `rho**2>0`.

At `mu=1`, the [completed exact frame calculation](central_triangle_frame_mu_one_exact.json) gives the unit ideal. The [compressed multiplier witness](audit/central_triangle_frame_mu_one_identity.json.gz) contains six explicit polynomials whose combination with the six frame generators equals one over `Q(sqrt(3))`. The [arithmetic audit](central_triangle_frame_audit.py) reconstructs the generators and verifies this identity using rational multivariate polynomial arithmetic, independently of Singular. Its [certificate](central_triangle_frame_audit_certificate.json) covers `mu=1` only. This is an exported arithmetic witness, not a Lean proof.

~~~sh
python3 -m pip install -r requirements-audit.txt
python3 central_triangle_frame_audit.py
Singular -q audit/central_triangle_frame_mu_one_lift.sing > /tmp/central_triangle_frame_mu_one_lift.log
python3 central_triangle_frame_audit.py --pack-log /tmp/central_triangle_frame_mu_one_lift.log
~~~

Keeping `mu` as a polynomial variable, the completed order eight calculation modulo 101 produces a degree 185 mass elimination polynomial. The [order ten continuation](central_triangle_mass_elimination.json) reduces the ninth and tenth equations by that saved basis and uses incremental standard basis computation. The possible mass factor then reduces to `(mu+3)*(mu+h/3)`, where `h**2=3` in the finite coefficient field. Its coefficient `1/3` is 34 modulo 101. A direct order ten computation modulo 103 returns the same factor, with `1/3` represented by `-34`. No conclusion about characteristic zero mass roots follows from these modular factorizations.

~~~sh
python3 central_triangle_frame.py --polynomial-mass --prime 101 --method std --run --script audit/central_triangle_frame_mass_modular.sing --output central_triangle_frame_mass_modular.json
python3 central_triangle_mass_elimination.py --run
python3 central_triangle_frame.py --equations central_triangle_symbolic_order_ten.json --order 10 --polynomial-mass --run --timeout 900 --script audit/central_triangle_frame_mass_order_ten_exact.sing --output central_triangle_frame_mass_order_ten_exact.json
~~~

The direct exact order ten run reached its 900 second limit without a basis. The generic real frame calculation and an early attempt to construct an explicit identity using `nfmodSyz` each reached 300 seconds without a result. The associated JSON files record those outcomes.

The portable input [audit/central_triangle_mass_syzygy.sing](audit/central_triangle_mass_syzygy.sing) targets the explicit identity `(mu+3)*(3*mu+sqrt(3)) = sum(U_j*F_j)`. Every returned multiplier must be checked in characteristic zero before this can establish exclusion.

The [velocity reduction](central_triangle_frame_reduce.py) and [exact projection verifier](central_triangle_frame_projection.py) settle the full family. For every positive central mass, the first ten inertia derivatives force circular rigid rotation. On `Y*b != 0`, set `u=Y*c/b`. Orders two, four and five determine `b^2`, `Y^2` and `Y*w/b`, respectively. The remaining equations are in `X,u,mu`. The sixth-order polynomial is quadratic in `u` and its resultants with orders seven through nine give three necessary equations in `X,mu`. The verifier computes two further resultants in `X` using split primes. A Sylvester determinant bound makes the Chinese remainder reconstruction exact over `Q(sqrt(3))`. The rational norm gcd leaves one candidate mass above the fourth-order threshold, near `2.604239931`. At that mass the common roots in `X` force `Y=0`.

The other three nonzero mean branches are excluded in characteristic zero. For `Y=0, b!=0`, the only possible positive mass through order five lies near `2.604239931`. A rational interval check makes the sixth-order quadratic form positive definite there. For `b=0, Y!=0`, resultants through order eight leave only `mu=sqrt(3)/3` among positive masses. The specialized saturated ideal is the unit ideal at that mass. For `b=Y=0`, resultants from orders four, six, eight and ten have no common positive mass.

~~~sh
python3 central_triangle_frame_projection.py
python3 central_triangle_frame_reduce.py y-zero
python3 central_triangle_frame_reduce.py b-zero --resultants --output /tmp/saari-b-zero.sing
Singular -q /tmp/saari-b-zero.sing
python3 central_triangle_frame_reduce.py axis --resultants --output /tmp/saari-axis.sing
Singular -q /tmp/saari-axis.sing
python3 central_triangle_frame_reduce.py main --output /tmp/saari-main.sing
python3 central_triangle_frame_reduce.py main --resultants --output /tmp/saari-main-resultants.sing
~~~

## Symbolic slice checkpoint

The `S=1/4` parallelogram slice is computed symbolically through order eight over `Q(k)`. A strictly positive velocity pivot covers every `k>5/4`, with no excluded physical parameter in that reduction. The [equations](parallelogram_slice_equations.json) retain every centered velocity and all denominator factors, which are proved nonzero throughout the physical domain. Specialization agrees with independent fixed shape calculations at two exact shapes.

The [interval certificate](parallelogram_slice_interval_certificate.json) proves exclusion only on `2-1/10**9 <= k <= 2+1/10**9`. It uses a rational polynomial combination of derivative conditions and an exact bound containing every physical velocity. Numerical algebra discovers multipliers, and a separate rational verifier checks the result. This narrow interval is a checkpoint; the complete slice is not proved, and extending isolated slices is not the current main target.

~~~sh
python3 parallelogram_slice.py --order 8
python3 parallelogram_slice_interval.py --verify parallelogram_slice_interval_certificate.json
python3 -m unittest -v test_slice
~~~

To discover a new interval certificate, install `requirements-discovery.txt` and use `--multiplier-degree 6 --parameter-scale 1/100`. Verification uses the ordinary calculation dependencies and does not require SciPy. Exact equations, certificates and proof scopes are saved independently of any unfinished CAS run.

## Continue the calculation

The full equilateral triangle and center family has an exact order ten exclusion for all positive central masses. The equal mass member has a sharp order eight exclusion and an independently checked multiplier witness, with exact nonrigid controls through order seven. The rectangle and rhombus families have complete computational certificates. The general shape calculation proves an open dense exclusion, and classification of the rest of its exceptional set remains open. The global multiplier identity with target `(mu+3)*(3*mu+sqrt(3))` remains a separate calculation.

The [equal-mass central configuration verifier](central_equal_mass.py) covers the concave isosceles and collinear configurations through order nine. Linearization at rigid rotation eliminates constant and linear shape-velocity terms. The number of independent quadratic terms gives characteristic-zero rank bounds, with two additional symmetry constraints in the collinear case. The degree-11 ranks modulo 107 and 101 attain the respective bounds. The rank lift gives every eleventh power of a shape velocity in the homogeneous ideal, so the full real velocity space is covered. Together with the square and equilateral calculations, this removes every equal-mass central configuration from the search for nonrigid trajectories. The remaining candidates in the general shape chart must stay in the noncentral part of the exceptional set.

The [polynomial Gram flow](gram_flow.py) keeps the full planar shape and velocity information modulo orthogonal transformations. Its reciprocal-distance constraints, Gram rank and positivity conditions, and positive shape-motion term specify the real feasibility problem for the remaining configurations. The [flow audit](gram_flow_certificate.json) verifies the conserved quantities with symbolic masses and replays three existing derivative systems exactly. Choosing two independent relative positions as a moving basis reduces the 27-variable Gram model to a 17-variable chart with no rank minors. Export the equal-mass equations with `python3 gram_flow.py --singular /tmp/saari-gram.sing`. Add `--noncollinear-chart` for the smaller system.

For the equal-mass orbit problem the export supplies `noncollinearValue > 0` and 13 `asymmetryValues > 0` tests on squared pair distances. Their strict inequalities select noncollinear, asymmetric states. It suffices to exclude nonrigid states on these charts because any putative nonrigid constant-inertia orbit must pass through one.

The [spin projection](spin_projection.py) uses the strictly positive rotation coefficient of the fourth derivative at any noncentral shape to eliminate the common rotation. It gives six homogeneous equations in three shape-velocity variables, with a discriminant check for a real spin if all linear remainders vanish. Running `python3 spin_projection.py` replays the exact [91-row rank witnesses](spin_projection_certificate.json) at the skew base and the asymmetric examples with equal and unequal masses. This excludes all three fixed geometries through order seven.

~~~sh
python3 -m pip install -r requirements-audit.txt
python3 central_equal_mass.py
python3 plot_central_equal_mass.py
~~~

The square remains a separate case where the initial linear constraints change rank. Keep all six centered velocity components free until derivative constraints are applied in any extension to another family.

A surviving velocity is a candidate for the next derivative test. A counterexample requires a solution that preserves inertia throughout an interval while changing shape.

## Orbit diameter and limits of the derivative tests

The [unit-distance flow](normalized_flow.py) uses ten phase coordinates and five reciprocal distances. Its diameter conditions apply at a state that maximizes pair distance on the compact closure of a hypothetical nonrigid constant-inertia orbit. At this state, a longest pair has zero radial speed and nonpositive radial acceleration. The other normalized distances are at most one. Imposing zero radial speed leaves nine phase coordinates. Equal masses require one reference pair by relabeling. A fixed unequal mass vector requires all choices of reference pair.

The same exporter gives a second test at the maximum absolute rate of change of squared pair distance over the orbit closure. Choosing the positive sign, the reference rate is nonzero, its acceleration vanishes, and its jerk is nonpositive. Any rank loss at this state would force a central configuration. For four equal masses the central configurations are already excluded on nonrigid orbits, so this selection always yields a rank-two search with two affine velocity coordinates and at most two spin roots at each point.

The [order-six rate determinant](pair_rate_generic.py) certifies exclusion at the rational skew base for equal masses and for `(1, 2, 3, 4)`. Its analytic continuation excludes an open dense set in the joint mass and shape chart, and an open dense set of shapes for each fixed mass vector outside a proper algebraic mass set, including all masses sufficiently close to equality. The [real velocity verifier](pair_rate_velocity.py) also excludes both equal-mass high-order witness shape boxes of radius `1e-8`, through order six at the rate extremum. It checks every velocity and all six choices of reference pair in each box.

Projecting the relative velocity onto the first and third inertia constraints gives a position-only bound for the rate test. The [diameter velocity verifier](diameter_velocity.py) checks it in a four-dimensional shape box of radius `1e-4` about `((0.2, 0.3), (0.8, -0.2))` for the two bodies off the reference pair. The pair-rate comparisons give a separate position-only exclusion near every noncentral, noncollinear rank-one shape for that reference pair, verified explicitly on the asymmetric arc below. In the equal-mass problem a compactness argument also bounds the selected rates and rank pivots uniformly away from zero on any hypothetical nonrigid constant-inertia orbit at unit inertia.

At most four pairs can attain the maximal absolute squared-distance rate at the selected extremum. Each tied pair has zero squared-distance acceleration and the corresponding sign of its jerk. The exporter supplies these derivatives for all six pairs. The affine comparison bound can be saturated only for a negative affine-dependence multiplier.

The [symmetric collinear verifier](symmetric_collinear_rate.py) excludes the entire equal-mass family `(-1, -s, s, 1)` with `0 < s < 1` at the rate extremum. Its two fastest pairs tie in absolute rate, and their acceleration equations split the velocity problem into two cases. Exact binary resultants and a boundary sign test exclude all noncentral shapes through inertia order eight. The central shape uses the separate order-nine rigidity result.

For general collinear shapes the fourth derivative determines the axial velocity squared. The remaining equations give two conics and a quartic in transverse velocity. The [order-six determinant verifier](pair_rate_generic.py) then checks six `28 × 36` matrices at `(0, 1, 3, 7)`, one per reference pair. This confines any selected equal-mass collinear state to a proper algebraic subset of the two gap ratios.

The [consecutive equal gap verifier](equispaced_collinear_rate.py) excludes every shape `(0, 1, 2, 2+s)` with `s > 0` at the rate extremum through inertia order seven. It reconstructs exact univariate determinants for all six reference pairs and checks the remaining irreducible factors by modular rank at algebraic shape parameters.

A weighted maximum of the pair rates selects a noncollinear, asymmetric shape on every hypothetical nonrigid equal-mass orbit. The weight vanishes on the excluded geometric sets and is common to all six pairs, so the linear rate comparisons and the regular velocity chart still apply. The order-six determinant has an exact weighted certificate at an asymmetric cocircular base. Export these constraints with `python3 normalized_flow.py --order 6 --weighted-rate --singular /tmp/saari-weighted.sing`.

The [rate spin projection](rate_spin_projection.py) eliminates spin from the stationarity equation and the inertia conditions through order six. Six projected equations in two affine rate coordinates cover the regular and zero-linear-coefficient cases. The exact base matrices shrink from `165 × 259` to `45 × 53`. The real velocity verifier also excludes all six weighted reference pairs on the asymmetric equal-mass witness box of radius `1e-8`.

The [weighted quadratic pencil verifier](weighted_quadratic_pencil.py) gives a position-only order-four exclusion for all six reference pairs on an explicit asymmetric shape box of radius `1e-6`. It proves a positive definite combination of weighted stationarity and the fourth inertia equation throughout the box. The fourth inertia form itself is indefinite there.

The [weighted rate witness](weighted_rate_witness.py) proves that the local weighted maximum conditions admit an order-five velocity at every shape in a box of radius `1e-10` about the asymmetric equal-mass witness center. It certifies a unique fastest pair, a strict local maximum of its weighted rate, and a positive sixth inertia derivative. The order-six interval exclusion covers this entire box.

For each rank-two diameter geometry, the first and third conditions and the fourth-derivative spin quadratic reduce the real velocity search to one projective slope. The [diameter velocity verifier](diameter_velocity.py) excludes every stationary-reference velocity through order twelve in a four-dimensional shape box of radius `1e-10` containing the order-eleven witness geometry. It also replays the exact collinear rank calculation. The manuscript classifies rank loss in that stratum and in the kites whose reflection fixes the diameter endpoints. It gives position-only equations for the general rank-one branch and rules out three collinear bodies in any noncollinear member of that branch.

The nonnegative affine-dependence multiplier on the noncollinear rank-one branch gives only rhombi with shorter diagonal at most `1/sqrt(3)` in the unit-diameter chart. The remaining sign has a normalized affine-dependence chart and a reduced fourth-order equation. The [rank-one verifier](diameter_rank_one.py) certifies a genuinely asymmetric analytic arc for `|z1.x - 0.31| <= 1e-7`, then excludes every stationary-reference velocity through order seven in the arc's shape enclosure.

For any fixed positive mass vector, rank loss for a given reference pair throughout an open time interval forces rigid rotation on a constant-inertia trajectory. The shared force proportionality gives finitely many frequencies for the positions. An algebraic constant-potential argument then fixes all six mutual distances. Thus a nonrigid constant-inertia trajectory can have rank loss only at isolated times, which may include diameter extrema.

The [Taylor coefficient exporter](diameter_taylor.py) expresses the same equal-mass finite derivative constraints with quadratic auxiliary definitions and cubic initial distance equations. Each auxiliary coefficient is determined by earlier ones. This avoids full expansion of high derivatives. Generate the order-sixteen version with `python3 diameter_taylor.py --order 16 --singular /tmp/saari-diameter16.sing`. The script compares all inertia derivatives and the diameter inequalities with independent Cartesian Taylor data at an exact rational state.

The [interval verifier](inertia_jet_witness.py) certifies real changing-shape states that pass through order ten for an asymmetric equal-mass geometry, order eleven for an equal-mass reflection with time reversal, and order thirteen for an asymmetric unequal-mass geometry. In each case the next derivative is strictly nonzero. The two asymmetric examples have nonzero radial speed for every longest pair. The reversing example satisfies the local diameter constraints through order eleven, with a strict local maximum of its longest separation. All three examples fail the squared-distance rate extremum test for every possible reference pair.

~~~sh
python3 -m pip install -r requirements-audit.txt
python3 inertia_jet_witness.py
python3 normalized_flow.py --order 7 --singular /tmp/saari-normalized.sing
Singular -q /tmp/saari-normalized.sing
~~~

The remaining orbit problem is to exclude real nonrigid states under a necessary extremum selection or to rule out the surviving states on invariant trajectories. A regular zero of all ten derivative equations for fixed masses is isolated in the unit-distance chart and cannot sustain changing shape.

## Figures

The coverage figure shows the full nonsquare rectangle exclusion and the separate square rigid rotation result. The survey and algebraic parameter checks remain visible as verification stages.

![Rectangle coverage](../manuscript/figures/rectangle_coverage.png)

The branch figure counts feasible isolated velocity ratios after the sixth derivative, then shows their exclusion by the eighth derivative for the surveyed shapes. Counts concern the chart with nonzero `b`; the other velocity cases are verified separately.

![Surviving velocity ratios](../manuscript/figures/rectangle_branch_survivors.png)

The continuation figure distinguishes complete family exclusions, exact sampled shapes, and the scope of the generic analytic result. The unsampled interior is not assigned a certificate by the plot.

![Scope of continuation calculations](../manuscript/figures/continuation_scope.png)

The central configuration figure compares the exact quotient dimensions with the characteristic-zero bounds used for the rank lift. Both fixed configurations reach their respective bounds at order nine.

![Degree-11 ranks at the remaining equal-mass central configurations](../manuscript/figures/equal_mass_central_ranks.png)

The potential-level figure shows the axis endpoints used in the invariant parallelogram proof. The curves are level curves of the normalized potential.

![Potential levels for the invariant parallelogram family](../manuscript/figures/parallelogram_potential_levels.png)

The pole figure compares the analytic fourth-order length corrections from conservation and the binary equation. The open markers indicate the common cycle residue for the equal-mass curve case.

![Opposite fourth-order corrections at the required complex pole](../manuscript/figures/curve_force_signs.png)

The connecting conic figure shows two real arcs of the scaled signed-potential curve used in the dimension-three proof. Both arcs reach the disjoint and adjacent limits.

![Scaled potential conic between the disjoint and adjacent limits](../manuscript/figures/potential_connector.png)

The figures are also saved as vector PDFs in `../manuscript/figures`. Regenerate them from the exact JSON certificates and analytic formulas with

~~~sh
python3 -m pip install -r requirements-plots.txt
python3 plot_rectangles.py
python3 plot_continuation.py
python3 plot_central_equal_mass.py
python3 plot_parallelogram_levels.py
python3 plot_curve_force_signs.py
python3 plot_potential_connector.py
~~~

## Literature and scope

[Moeckel's three body proof](https://www.aimsciences.org/article/doi/10.3934/dcdss.2008.1.631) provides precedent for derivative constraints and algebraic elimination. [Schmah and Stoica](https://www.cs.toronto.edu/~schmah/pubs/SchSt07_Saari.pdf) study generic vector fields and potentials through jet transversality. A genericity theorem does not directly certify this particular Newtonian calculation.

The arXiv entry titled [A proof of Saari's conjecture](https://arxiv.org/abs/2212.09718) was checked on November 22, 2026. Its current version is withdrawn and says the proof is incomplete. It is not used as an established proof here. For the circular restricted $N$-body problem—where $N - 1 \ge 2$ primaries rotate rigidly by hypothesis and a massless test particle ($m_N = 0$) moves at constant amended potential in a two-variable rotating plane—[Roberts and Melanson (2007)](https://doi.org/10.1007/s10569-006-9061-6) settled $N = 3$ and [Qinglong Zhou (`arXiv:2611.33570`, 2026)](https://arxiv.org/abs/2611.33570v1) settled all $N \ge 3$; fixing the primaries eliminates the velocity in closed form at second order and prevents the $d = 2, 3$ orbit varieties, finite three-body complex triangles, and $2:1$ binary resonances at infinity that arise in the unrestricted positive-mass four-body problem treated here.

## Lean 4 formalization, conditional blueprint, and novelty assessment

The repository includes a `159,446`-line Lean 4 library in [`../lean/`](../lean/README.md) (`342` modules, `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, compiled and kernel-audited from the repository root via [`make`](../Makefile) with `0 sorry`, `0 admit`, and `0` custom axioms). To keep expectations and refereeing crystal-clear, below is the exact boundary between what Lean 4 proves unconditionally, what it proves conditionally, what remains outside Lean, and where the novelty lies across each layer.

### What Lean 4 actually does (`../lean/Saari/`)

For four equal masses Lean 4 proves the whole theorem with no hypothesis (`Saari.saari_planar_four_equal_mass`, [`EqualMassTheorem.lean`](../lean/Saari/EqualMassTheorem.lean)), including the dimension bound and the exclusions of $d = 3, 2, 1$; the proof is checked by the Lean kernel and by three other proof checkers, Doppio, `nanoda` and `con-leche`. For arbitrary positive masses Lean 4 does **not** prove the complex algebraic-geometric middle of the manuscript ($d = 3, 2, 1$). Instead, it performs four specific, machine-checked roles around it:

1. **Locks down the physical problem statement ([`Definitions.lean`](../lean/Saari/Definitions.lean)):**
   Defines collision-free planar Newtonian $n$-body trajectories directly in real Euclidean space (`Plane := EuclideanSpace ℝ (Fin 2)`) on open intervals `(a, b)` using rigorous `HasDerivAt` position and velocity hypotheses, center-of-mass `momentOfInertia`, and uniform $\mathrm{SO}(2)$ `IsRelativeEquilibrium`. Proves unconditionally (`saariConjecturePlanar_iff_complex`) via an explicit $\mathbb{R}$-linear isometry $\mathbb{R}^2 \simeq_{\mathbb{R}} \mathbb{C}$ that the real Euclidean and complex formulations of Saari's conjecture are logically equivalent—ruling out subtle goal-post shifts, center-of-mass omissions, or angle branch-cut assumptions.
2. **Proves 100% of the analytical mechanics and the `d = 0` endgame unconditionally ([`Conservation.lean`](../lean/Saari/Conservation.lean), [`DimensionZero.lean`](../lean/Saari/DimensionZero.lean)):**
   Proves from first principles internal force cancellation, center-of-mass frame reduction, conservation of mechanical energy and angular momentum, Euler homogeneity of the Newtonian potential, the Lagrange–Jacobi identity $\ddot{I} = 4T - 2U$, the constant-inertia virial relation $2T = U = U_0 > 0$ and pairwise separation lower bounds, Sundman's inequality $L^2 \le 2IT$ ($J \le K$), $J = K$ relative-equilibrium rigidity, the lower bound $K = IU^2 \ge 54$ for four unit masses with $G=1$, and **complete branch-cut-free $d = 0$ mutual-distance rigidity (`relativeEquilibrium_of_constant_distances`) for all $n \ge 2$ and all positive masses** (covering both noncollinear and collinear configurations).
3. **Spot-checks five finite-dimensional algebraic/symplectic bottlenecks inside `d = 1, 2, 3` ([`AlgebraicPillars.lean`](../lean/Saari/AlgebraicPillars.lean)):**
   Isolates and proves five delicate algebraic and combinatorial lemmas where a sign slip or case omission would invalidate a dimension reduction:
   - Klein-four invariance, odd-cubic decomposition, and rational square obstruction of the planar 4-body Gram determinant (`planarGram_square_obstruction`),
   - Unit-mass square central-configuration balance, 4th-order sum-of-squares velocity rigidity, and hyperbolic stretching counterexample (`square_jet_rigidity`),
   - Vanishing of any 2D alternating bilinear form with a nonzero radical vector, singleton non-orthogonality, and the **bipartite conjugation double-cover theorem forcing $m_1 = m_2 = m_3 = m_4$ on a connected pairing divisor** (`surface_divisor_forces_equal_masses`),
   - The **equal-mass $d = 1$ fourth-order sign contradiction** $r_4 > 0$ (conservation) vs. $r_4 < 0$ (binary Newton force) for $\theta \in (3/4, 1)$ (`equal_mass_curve_r4_contradiction`),
   - Finite-triangle polynomial clearing identities and norm-triangle exclusion of the cubic-root profile $q = 0$ (`finite_triangle_cubic_root_exclusion`).
4. **Audits the top-level case split via an explicit conditional blueprint ([`Spine.lean`](../lean/Saari/Spine.lean)):**
   In `Spine.lean`, the top-level theorems
   ```lean
   theorem saari_planar_four_equal_mass_of_positive_dim (H : EqualMassPositiveDimClosure) : SaariPlanarFourEqualMass
   theorem saari_planar_four_body_of_positive_dim       (H : FourBodyPositiveDimClosure)  : SaariPlanarFourBody
   ```
   take the $d \in \{1, 2, 3\}$ exclusions as an explicit typed input `H`; the equal-mass input is proved in Lean (`equalMassPositiveDimClosure`), the general-mass input is not (rather than hiding them behind `sorry` or custom `axiom`s). Lean proves that **if** `H` supplies those positive-dimension exclusions, **then** unit-gravity scaling ($G > 0 \to G = 1$), center-of-mass reduction, the $d = 2$ pairing-divisor $\implies$ equal-mass reduction (via `surface_divisor_forces_equal_masses`), and the $d = 0$ rigidity theorem combine with zero remaining gaps to yield `SaariPlanarFourEqualMass` and `SaariPlanarFourBody` in $\mathbb{R}^2$.

### What Lean 4 does NOT do (and where human + CAS review carries the proof)

- For arbitrary positive masses, Lean does **not** prove Zariski closure dimension bounds ($d \le 3$), complex/real signed-potential collar connectivity ($d = 3$), compactness/smoothness and ample $(1,1)$ divisor intersection theory on $\mathbb{P}^2 \times \mathbb{P}^2$ ($d = 2$), or Puiseux valuation completeness at infinity ($d = 1$).
- Lean does **not** execute or verify the `112` SymPy, Singular, and FLINT/Arb resultant and interval-ball scripts in this directory (`61/61` unit tests via `python -m unittest discover -v`).
- Consequently, the fields of `FourBodyPositiveDimClosure` in [`Spine.lean`](../lean/Saari/Spine.lean) (`no_dim_three`, `dim_two_pairing_divisor`, `no_dim_two_equal_mass`, `no_dim_one_equal_mass`, `no_dim_one_unequal_mass`) serve directly as the **exact human refereeing checklist** mapping the boundary between kernel-verified Lean theorems and the prose + computer-algebra proof.

### Novelty across mathematics, formal verification, and methodology

1. **Mathematical novelty (primary contribution):** Settling the unrestricted planar Newtonian four-body Saari conjecture across all positive masses—and establishing the uniform single-instant finite-derivative rigidity cutoff ($14 \le N_* \le 2^{18}\cdot 81^{17}$, with $N_* \ge 14$ certified by [`inertia_jet_witness.py`](inertia_jet_witness.py))—crosses the 20-year barrier beyond three bodies open since Moeckel (2005–2008). This mathematical advance stands on the prose arguments and exact symbolic/interval certificates even independently of Lean.
2. **Formal-verification novelty (supporting contribution):** Mathlib (`v4.35.0`) contains no $N$-body celestial mechanics; [`../lean/`](../lean/README.md) provides a novel `0 sorry` formalization of planar Newtonian $n$-body analytical mechanics, Sundman's inequality, $J = K$ rigidity, $K \ge 54$, arbitrary-$n$ trig-free $d = 0$ mutual-distance rigidity, and the $d = 2$ bipartite mass-equality theorem.
3. **Methodological novelty ("Lean Blueprint + Exact CAS/Arb"):** Combining (i) a frontier mathematical proof, (ii) deterministic characteristic-zero polynomial eliminations and outward-rounded ball arithmetic, and (iii) a `0 sorry` Lean 4 formalization of the problem statement, $d = 0$ base case, delicate algebraic lemmas, and conditional top-level blueprint establishes an auditable "glass-box" standard for AI-assisted mathematical physics.

## Build the manuscript

See the [manuscript build notes](../manuscript/README.md) for local compilation and the standalone source layout.
