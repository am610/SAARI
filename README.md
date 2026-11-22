# Saari's conjecture for four bodies

Can four gravitating bodies with positive masses continually change shape while their moment of inertia stays constant? The long term target is the planar Newtonian problem. The first calculation considers equal masses at a square and permits every centered planar velocity. It is a benchmark for the search.

## Run on a laptop

The starting calculation uses Python and SymPy on the CPU. From this directory, with the dependency in requirements.txt installed, run

~~~sh
python3 square_pilot.py
~~~

The script checks a rotating triangle with masses 1, 2, and 3, verifies a symbolic identity for all velocities at the square, and distinguishes a rigid rotation from a changing shape that passes the first three derivative tests. The tests use exact arithmetic. On the M3 Pro with 18 GB of memory the pilot took under one second with Python 3.11 and SymPy 1.14.0.

On a fresh machine, install the dependency in a Python environment with the following command.

~~~sh
python3 -m pip install -r requirements.txt
~~~

## Continue the calculation

Start with the rectangle with sides 6 and 8 in the last paragraph of the [research note](main.tex). Keep the six centered velocity components free before imposing the derivative constraints. A surviving velocity is a candidate for the next derivative test. A counterexample requires a solution that preserves inertia throughout an interval while changing shape. Use the laptop for the next symbolic reduction. Perlmutter CPU nodes become useful if a measured elimination exceeds local memory or requires many independent exact calculations.

## Edit in Overleaf

The main document is [main.tex](main.tex). It compiles with pdfLaTeX and includes its references. In Overleaf, link your GitHub account, select **New project → GitHub repo**, choose **am610/SAARI**, and import. GitHub synchronization requires premium access, which can include an institutional subscription. For a one time import, create a blank project and upload main.tex. [Overleaf instructions](https://docs.overleaf.com/integrations-and-add-ons/git-integration-and-github-synchronization/github-synchronization)
