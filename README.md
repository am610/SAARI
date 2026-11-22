# Saari's conjecture for four bodies

Can four gravitating bodies with positive masses continually change shape while their moment of inertia stays constant? The long term target is the planar Newtonian problem. Exact calculations now cover equal masses at a square, 11 individual rectangle aspect ratios, and a continuous interval of rectangle aspect ratios. Every calculation permits all centered planar velocities.

At the square, the first four inertia derivatives force rigid rotation at the circular speed. At the rectangle with sides 6 and 8, no velocity satisfies all eight derivative conditions. Some candidates survive through order seven. The same exclusion now holds for every short to long side ratio in the closed interval **[7399/10200, 7599/9800]**, approximately **[0.7254, 0.7754]**. This interval includes irrational ratios. Exact tenth derivative calculations also exclude all 22 physical parameter roots of the two degree 347 resultant factors, with every velocity branch checked at those parameters. The result for every rectangle remains unfinished, and no priority claim is made.

## Run on a laptop

The calculations use Python and SymPy on the CPU. From this directory, with the dependency in requirements.txt installed, run

~~~sh
python3 square_pilot.py
python3 rectangle_pilot.py
python3 rectangle_family.py --output rectangle_survey.json
python3 rectangle_symbolic.py --output rectangle_interval_certificate.json
python3 rectangle_exceptions.py --output rectangle_exception_certificate.json
python3 -m unittest -v test_dynamics test_rectangles
~~~

The square script checks a rotating triangle with masses 1, 2, and 3, verifies a symbolic identity for all velocities at the square, and distinguishes a rigid rotation from a changing shape that passes the first three derivative tests.

The rectangle script starts with six free centered velocity components. The first and third derivative constraints remove two components. The fifth derivative splits the remaining search into branches. Exact Sturm counts exclude one branch at order six, and polynomial coprimality excludes the other at order eight. An explicit changing shape control passes the first five derivatives and fails the sixth. The completed rectangle run took about one second in this workspace with Python 3.11 and SymPy 1.14.0.

The independent Taylor module expands Newton's equations directly. The tests check a known circular binary through order eight, the original pair formulas at a rational rectangle state, and energy conservation. The rectangle script also checks the potential identities through every computed derivative. All calculations use exact arithmetic.

The general rectangle script retains all three factors of the fifth derivative and includes every case where a divided velocity is zero. Its default survey checks 11 rational shapes, from 119:120 to 199:19800. Every surveyed shape is excluded by order eight. The listed derivative orders are upper bounds. They are not asserted to be minimal.

The symbolic script computes over the rational function field in the shape parameter. For `49/100 <= u <= 51/100`, it proves that the required resultants, determinants, and normalization divisors stay nonzero. A Mobius transformation and Descartes' rule certify the full closed interval. The symbolic calculation is checked against a separate implementation through order eight at two exact shapes, and through order ten in both zero mode branches. Twelve tests pass.

The exception script computes the sixth and tenth derivative resultants modulo 101 and certifies coprimality with each degree 347 parameter factor. It also checks the other zero mode branch, all zero velocity charts, and the mixed branch at every isolated real root in the physical parameter domain. All 22 parameter roots are excluded by order ten. Exchanging the rectangle axes can give two parameter descriptions of one shape, so 22 parameter roots does not mean 22 distinct aspect ratios.

On a fresh machine, install the dependency in a Python environment with the following command.

~~~sh
python3 -m pip install -r requirements.txt
~~~

## Reproduce the certificate and note

Regenerate the checked integer polynomials, rational intervals, and modular Bezout identity with

~~~sh
python3 rectangle_pilot.py --certificate rectangle_certificate.json
~~~

The [certificate](rectangle_certificate.json) records the exact polynomial coefficients in descending powers of the velocity ratio. The [research note](main.tex) gives the branch argument, full numerator coefficients, and the limits of the result. A compiled copy is available locally as [main.pdf](main.pdf). The PDF is generated locally and excluded from Git; Overleaf builds it from the source.

The [survey certificate](rectangle_survey.json) records all branches for each listed shape. The [interval certificate](rectangle_interval_certificate.json) contains the symbolic numerator polynomials, resultant factors, normalization checks, and polynomial sign certificates for the continuous interval. It also isolates the real roots of every resultant factor in the physical parameter domain, providing exact locations for the next investigation. These locations are elimination exceptions and are not established physical candidates. Integer coefficients in these two files are stored as strings to preserve exactness in JSON readers.

The [exception certificate](rectangle_exception_certificate.json) contains the tenth derivative numerators, modular resultant identities, and branch checks that resolve the two large parameter factors. Its scope is those isolated parameter roots. It does not assert exclusion at every parameter outside the earlier continuous interval.

For an individual geometry or a chosen parameter list, use

~~~sh
python3 rectangle_family.py --half-sides 5 12 --output rectangle_5_12.json
python3 rectangle_family.py --u 1/2 3/5 2/3 --output selected_rectangles.json
~~~

The current general survey requires positive rational half sides and a rational half diagonal. The square uses its separate benchmark. The symbolic interval proof covers real parameter values throughout its stated interval.

Build the PDF with pdfLaTeX or Tectonic. Run pdfLaTeX twice to resolve the internal references.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
~~~

## Continue the calculation

Extend the interval certificate outside its current range and analyze the remaining parameter factors. Half sides `1-u**2` and `2*u` give diagonal `1+u**2` for `0 < u < 1`. The two degree 347 factors are now resolved by order ten. The degree 12 factors, special normalization values, and the mixed branch away from the certified sets still require analysis. At such values, return to the original equations before dividing by a vanishing determinant or normalization factor. A resultant zero alone is not a physical candidate.

The square is a special case where the initial linear constraints change rank. Keep all six centered velocity components free until those constraints are applied. The next broad target is still every rectangle with four equal masses.

A surviving velocity is a candidate for the next derivative test. A counterexample requires a solution that preserves inertia throughout an interval while changing shape. Use the laptop for the next symbolic reduction. Perlmutter CPU nodes become useful if a measured elimination exceeds local memory or requires many independent exact calculations.

## Figures

The coverage figure separates the continuous interval proof, individual exact survey results, and the algebraic parameter values now excluded by order ten. Orange marks show remaining roots of the stored order eight resultants and do not establish physical candidates. The square has its separate rigid rotation result.

![Rectangle coverage](figures/rectangle_coverage.png)

The branch figure counts feasible isolated velocity ratios after the sixth derivative, then shows their exclusion by the eighth derivative for the surveyed shapes. Counts concern the chart with nonzero `b`; the other velocity cases are verified separately.

![Surviving velocity ratios](figures/rectangle_branch_survivors.png)

Both figures are also saved as vector PDFs in `figures`. Regenerate them from the exact JSON certificates with

~~~sh
python3 -m pip install -r requirements-plots.txt
python3 plot_rectangles.py
~~~

## Literature and scope

[Moeckel's three body proof](https://www.aimsciences.org/article/doi/10.3934/dcdss.2008.1.631) provides precedent for derivative constraints and algebraic elimination. [Schmah and Stoica](https://www.cs.toronto.edu/~schmah/pubs/SchSt07_Saari.pdf) study generic vector fields and potentials through jet transversality. A genericity theorem does not directly certify this particular Newtonian calculation.

The arXiv entry titled [A proof of Saari's conjecture](https://arxiv.org/abs/2212.09718) was checked on November 22, 2026. Its current version is withdrawn and says the proof is incomplete. It is not used as an established proof here. This focused search does not establish novelty or replace a complete literature review.

## Edit in Overleaf

The main document is [main.tex](main.tex). It compiles with pdfLaTeX and includes its references. In Overleaf, link your GitHub account, select **New project → GitHub repo**, choose **am610/SAARI**, and import. GitHub synchronization requires premium access, which can include an institutional subscription. For a one time import, create a blank project and upload main.tex. [Overleaf instructions](https://docs.overleaf.com/integrations-and-add-ons/git-integration-and-github-synchronization/github-synchronization)
