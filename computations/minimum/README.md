# Minimum crossings on the closed double torus

The computer-assisted proof gives **40 crossings at distance five** and **132 crossings at distance six**. For the latter lower bound the direct census checks 17,383,334 width vectors that passed the first path test, 2,123,473,921 cyclic gluings and 540,360,860 connected presentations. Each connected case admits a path of at most five moves. Each row counts presentations and can include several encodings of one isotopy class. [Proof and chart diagram](../../paper/minimum-six.pdf) · [Per-size counts](census.csv) · [Signed crossing words](witnesses.json)

## Check the extremal examples

From the repository root, with Python 3.9 or newer, run

~~~sh
python computations/minimum/verify_witnesses.py --uniform-bound
~~~

This checks the six-chart atlas against all 10,395 triangle-side involutions, constructs the signed crossing words from the weights and shifts, and reconstructs their squares and hexagons. It separately finds a path and excludes all shorter paths using the efficient-geodesic theorem. With the larger bound on every normal coordinate, the shortcut test for the first 132-crossing example reaches 429,456 terminal diagrams. The two distance-six witnesses have absolute algebraic intersections 96 and 48, so no homeomorphism interchanges the two unordered pairs. [Saved run with both sets of search counts and path coordinates](endpoint-audit.txt) · [Lean reconstruction](../../proof/MinimumExamples.lean) · [Birman–Margalit–Menasco, Theorem 1.1](https://arxiv.org/pdf/1408.4133)

## Reproduce the lower bounds

The direct verifier requires a C++17 compiler. These shell commands compile it and check all positive intersection counts strictly below the thresholds. Choose `--jobs` to match the CPU. On Windows, use the path to the compiled `.exe` in place of `./certify_lower`.

~~~sh
c++ -std=c++17 -O3 computations/minimum/certify_lower.cpp -o certify_lower
python computations/minimum/run_census.py ./certify_lower 4 11 audit-four --jobs 4 --verify
python computations/minimum/run_census.py ./certify_lower 5 39 audit-five --jobs 4 --verify
python computations/minimum/run_census.py ./certify_lower 6 131 audit-six --jobs 8 --verify
~~~

Each output directory contains one transcript per intersection count and a combined CSV. For each target the released file has the same rows, in intersection order. The final column records completion of every shift and chart in the row. The number of surviving vectors times the crossing count equals the number of gluings. Zero surviving diagrams means that every connected gluing received a short-path certificate. For the boundary cases, running `./certify_lower 5 40 40 first` or `./certify_lower 6 132 132 first` stops at the first unresolved diagram. Stopping there does not count all minimizers. The dedicated endpoint verifier decides its exact distance for the published coordinates.

The proof only needs the implication that a short path found by the program exists in the surface graph. For each connected pair the code computes the ribbon genus or follows explicit embedded circuits through parallel bands. An established threshold at a smaller target can finish the path argument early. The target being proved is disabled as an input threshold. No width-vector symmetry reduction is used in this verifier.

## Distances seven and eight

The minimum at distance seven is 454. The C++17 checker measures short loops in the weighted dual graph, then tests remaining connected gluings for a short path. At distance seven the ledger covers every integer from 301 through 453. At distance eight doubling gives 908, and the next ledger excludes 908 through 1,010. [Proof](../../paper/progressive-bounds.pdf) · [Distance-seven rows](seven-seams.csv) · [Distance-eight rows](eight-seams.csv)

~~~sh
c++ -std=c++17 -O3 computations/minimum/seam_sieve.cpp -o seam_sieve
./seam_sieve 301 453
./seam_sieve --next 908 1010 4 12 40 132 454
./seam_sieve probe 2 100 102 25 25 100 102 205
python computations/minimum/progress.py
python computations/minimum/progress.py --diagram 2 100 102 25 25 100 102 90
python computations/minimum/upper_bounds.py --through 12
python computations/minimum/overlay_ribbons.py
python computations/minimum/twist_lower.py --direct ./certify_lower --seam ./seam_sieve
python computations/minimum/boundary_orbits.py --checker ./certify_lower
python computations/minimum/square_shortcut.py 132 2 77 78 20 20 77 78 159
~~~

For larger exclusions, the syntax is `seam_sieve --next FIRST LAST LOWER3 LOWER4 ... LOWERprevious`. Each supplied number must be a proved lower bound for the corresponding minimum on this surface. The program tests every crossing count from `FIRST` through `LAST`. Any surviving gluing needs its own distance test. The optional `probe` command uses the distance-seven bounds. The Python ledger checker also verifies the unrestricted width counts independently and evaluates the rational polytope vertices in the proof. The square-cover command prints an explicit short test curve for a diagram in the near-doubling range.

The direct verifier rules out all sizes from 264 through 300, with 275,458,418 connected presentations and zero survivors. Below 264 the doubling inequality applies. An independent width sum checks the coverage of both remaining charts at every size. To verify the 454-crossing example, the endpoint audit disables all intersection thresholds, uses the BMM bounds, and counts terminal faces directly on the uncut four-valent graph. Five explicit normal moves leave one crossing. Two moves via the boundary of a one-holed torus finish the seven-edge path. [Proof, chart inequalities and coordinates](../../paper/distance-questions.pdf) · [Seven-distance ledger](seven-census.csv) · [Endpoint transcript](seven-audit.txt)

~~~sh
c++ -std=c++17 -O3 computations/minimum/certify_lower.cpp -o certify_lower
python computations/minimum/run_census.py ./certify_lower 7 300 audit-seven --first 264 --jobs 8 --verify
./certify_lower 7 264 264 all generic
python computations/minimum/atlas.py atlas.txt
c++ -std=c++17 -O3 computations/minimum/discovery.cpp -o discovery
python computations/minimum/seven.py --checker ./discovery --atlas atlas.txt
~~~

The last command reconstructs the marked pair from the chart. It reports 2,583,544 filling terminals at budget two. Add `--word` to print all 454 signed labels. The optional `generic` argument asks the lower verifier to enumerate all six charts before filtering by their original circuit inequalities.

The complete row at 454 leaves four ordered gluings in two unordered homeomorphism classes. The following commands replay that entire row and both six-edge exclusions, then verify both 1,600-crossing one-twist examples. Omitting the optional executables replays the stored 454 row and the positive paths. [454-crossing row](seven-boundary.txt) · [Six-edge exclusions for both twists](five-twist-audit.txt)

~~~sh
python computations/minimum/boundary_seven.py --seam ./seam_sieve --checker ./discovery --atlas atlas.txt
python computations/minimum/five_twists.py --checker ./discovery --atlas atlas.txt
~~~

The separate distance-eight twist calculation uses the direct checker to enumerate eligible ordered seeds. It twists each representative once and uses the proved distance-seven threshold to find short paths. The resulting restricted lower bound is 2,304 crossings. [Seed counts](twist-eight-seeds.csv) · [Positive paths for the two 40-crossing orders](five_twists.py)

## Construct examples at any fixed-twist displacement of at least four

To generate a curve moved a prescribed number of edges by one fixed nonseparating Dehn twist, use `fixed_twist.py N` for any $N\ge4$. It starts with a certified example of the correct parity. The `--from-base` flag starts at four or five and performs successive extensions. The run below finds a distance-six example with 18 axis crossings. The sharp example has 14. Large targets can require extensive efficient-geodesic searches. [Construction and termination proof](../../paper/one-twist-at-every-distance.pdf)

~~~sh
python computations/minimum/fixed_twist.py 6 --from-base
~~~

## Reproduce the separate discovery computation at distances five and six

~~~sh
python computations/minimum/atlas.py atlas.txt
c++ -std=c++17 -O3 computations/minimum/discovery.cpp -o discovery
./discovery atlas.txt census 5 24 40 24
./discovery atlas.txt census 6 48 132 40
~~~

The last argument supplies a proven lower threshold for distance at least five. Use 24 while searching at distance five and 40 after the five-distance census is complete. This implementation partitions widths by the boundary incidence of each edge, reduces under chart symmetries, and reads crossing orders by following matched strand ends. It searches normal curves in triangulated polygons. The published ledger records completed rows below the first witness. On the overlap, both implementations have identical counts of width vectors passing the first cut at **each individual intersection count**. [Discovery ledger](discovery-census.csv) · [Direct verifier](certify_lower.cpp) · [Discovery source](discovery.cpp)

The two programs use the same topological classification of weighted cut surfaces. Their agreement checks two implementations of that argument. The mathematical coverage of surface pairs and the identification of the finite distance test with the curve graph are explained in the paper.
