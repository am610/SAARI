# Saari's conjecture for four bodies

Can four gravitating bodies with positive masses continually change shape while their moment of inertia stays constant? The long term target is the planar Newtonian problem. The complete family calculations now cover **every rectangle and every rhombus with four identical positive masses**, permitting all centered planar velocities.

At every nonsquare shape in either family, no centered real planar velocity satisfies all ten inertia derivative conditions. At the square, the first four derivatives force circular rigid rotation. Consequently, a solution with constant inertia passing through either family must be a uniformly rotating square. A separate explicit analytic determinant excludes an open dense set of general equal mass shapes through order seven, and an open dense set in the joint space of shapes and positive masses. Its exceptional zero set is unclassified. The general four body conjecture remains unresolved, and no priority claim is made.

The square, the rectangle with sides 6 and 8, the 11 shape survey, the continuous interval, and the isolated algebraic cases remain as independently checkable stages and controls. Some lower order candidates survive through the seventh or eighth derivative. The global argument includes every velocity branch and every singular linear case.

## Run on a laptop

The calculations use Python, SymPy and NumPy on the CPU. From this directory, with the dependencies in requirements.txt installed, run

~~~sh
python3 square_pilot.py
python3 rectangle_pilot.py
python3 rectangle_family.py --output rectangle_survey.json
python3 rectangle_symbolic.py --output rectangle_interval_certificate.json
python3 rectangle_exceptions.py --output rectangle_exception_certificate.json
python3 rectangle_global.py --output rectangle_global_certificate.json
python3 -m unittest -v test_dynamics test_rectangles
~~~

The square script checks a rotating triangle with masses 1, 2, and 3, verifies a symbolic identity for all velocities at the square, and distinguishes a rigid rotation from a changing shape that passes the first three derivative tests.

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

The [certificate](rectangle_certificate.json) records the exact polynomial coefficients in descending powers of the velocity ratio. The [research note](main.tex) gives the branch argument, full numerator coefficients, and the limits of the result. A compiled copy is available locally as [main.pdf](main.pdf). The PDF is generated locally and excluded from Git; Overleaf builds it from the source.

The [survey certificate](rectangle_survey.json) records all branches for each listed shape. The [interval certificate](rectangle_interval_certificate.json) contains the symbolic numerator polynomials, resultant factors, normalization checks, and polynomial sign certificates for the continuous interval. It also isolates the real roots of every resultant factor in the physical parameter domain, providing exact locations for the next investigation. These locations are elimination exceptions and are not established physical candidates. Integer coefficients in these two files are stored as strings to preserve exactness in JSON readers.

The [exception certificate](rectangle_exception_certificate.json) contains the tenth derivative numerators, modular resultant identities, and branch checks that resolve the two large parameter factors. Its scope is those isolated parameter roots. It does not assert exclusion at every parameter outside the earlier continuous interval.

The [global certificate](rectangle_global_certificate.json) completes the nonsquare rectangle exclusion. It records the mixed branch gcds, singular case checks, all resultant factor classifications, the tenth derivative identities, and the direct critical factor eliminations. It uses the exact base factorizations produced by `rectangle_symbolic.py` and records that input file's SHA256 hash. Its independently reconstructed raw numerators are checked against the base polynomial definitions. Use `--recompute-base-resultants` to repeat the already verified base resultant construction as well.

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

A separate nonparallelogram geometry has [an equal mass exclusion](configuration_circle_certificate.json) through order eight and [an unequal mass exclusion](configuration_unequal_certificate.json) for masses 1, 2, 3, and 4 through order eight. Both include every centered real planar velocity. The equal mass example needs prime 103 because the chosen velocity basis loses rank modulo 101. That deficient reduction is retained in the certificate.

~~~sh
python3 configuration_pilot.py
python3 configuration_generic.py
python3 configuration_pilot.py --geometry circle --order 8 --matrix-degree 9 --output configuration_circle_certificate.json
python3 configuration_pilot.py --geometry circle --masses 1 2 3 4 --order 8 --matrix-degree 9 --output configuration_unequal_certificate.json
python3 -m unittest -v test_dynamics test_rectangles test_parallelograms test_configurations
~~~

The complete suite has 31 passing tests. It includes direct pair formulas, independent Cartesian Taylor series, exact conservation controls, complete velocity kernels, rejection of an invalid modular lift, and retries after a bad prime. The full run took 88 seconds in this workspace. Saved full row minors for the general shape examples were also reconstructed and verified separately.

## Continue the calculation

Continue classifying the exceptional zero sets of the explicit analytic minors. The rectangle and rhombus families now have complete computational certificates. The general shape calculation proves an open dense exclusion but does not classify its complement. Independent algebraic audit and literature review accompany this continuing calculation.

The square remains a separate case where the initial linear constraints change rank. Keep all six centered velocity components free until derivative constraints are applied in any extension to another family.

A surviving velocity is a candidate for the next derivative test. A counterexample requires a solution that preserves inertia throughout an interval while changing shape. Use the laptop for the next symbolic reduction. Perlmutter CPU nodes become useful if a measured elimination exceeds local memory or requires many independent exact calculations.

## Figures

The coverage figure shows the full nonsquare rectangle exclusion and the separate square rigid rotation result. The survey and algebraic parameter checks remain visible as verification stages.

![Rectangle coverage](figures/rectangle_coverage.png)

The branch figure counts feasible isolated velocity ratios after the sixth derivative, then shows their exclusion by the eighth derivative for the surveyed shapes. Counts concern the chart with nonzero `b`; the other velocity cases are verified separately.

![Surviving velocity ratios](figures/rectangle_branch_survivors.png)

The continuation figure distinguishes complete family exclusions, exact sampled shapes, and the scope of the generic analytic result. The unsampled interior is not assigned a certificate by the plot.

![Scope of continuation calculations](figures/continuation_scope.png)

All three figures are also saved as vector PDFs in `figures`. Regenerate them from the exact JSON certificates with

~~~sh
python3 -m pip install -r requirements-plots.txt
python3 plot_rectangles.py
python3 plot_continuation.py
~~~

## Literature and scope

[Moeckel's three body proof](https://www.aimsciences.org/article/doi/10.3934/dcdss.2008.1.631) provides precedent for derivative constraints and algebraic elimination. [Schmah and Stoica](https://www.cs.toronto.edu/~schmah/pubs/SchSt07_Saari.pdf) study generic vector fields and potentials through jet transversality. A genericity theorem does not directly certify this particular Newtonian calculation.

The arXiv entry titled [A proof of Saari's conjecture](https://arxiv.org/abs/2212.09718) was checked on November 22, 2026. Its current version is withdrawn and says the proof is incomplete. It is not used as an established proof here. This focused search does not establish novelty or replace a complete literature review.

## Edit in Overleaf

The main document is [main.tex](main.tex). It compiles with pdfLaTeX and includes its references. In Overleaf, link your GitHub account, select **New project → GitHub repo**, choose **am610/SAARI**, and import. GitHub synchronization requires premium access, which can include an institutional subscription. For a one time import, upload main.tex and the figures folder containing both PDF figures. [Overleaf instructions](https://docs.overleaf.com/integrations-and-add-ons/git-integration-and-github-synchronization/github-synchronization)
