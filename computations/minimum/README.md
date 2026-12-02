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

The paper's three-slope lower recurrence can be replayed in exact rational arithmetic. At each vertex of the two width polytopes, the mean displacement error on the admissible sheets is at most half the excess over twice the previous minimum. The second command constructs the test loops for one specified gluing. [Geometric proof](../../paper/progressive-bounds.pdf#page=8)

~~~sh
python computations/minimum/midpoint_slopes.py
python computations/minimum/midpoint_slopes.py --diagram 132 2 77 78 20 20 77 78 159
~~~

The minimum at distance seven is 454. The C++17 checker measures short loops in the weighted dual graph, then tests remaining connected gluings for a short path. At distance seven the ledger covers every integer from 301 through 453. At distance eight doubling gives 908, and the next ledger excludes 908 through 1,024. [Proof](../../paper/progressive-bounds.pdf) · [Distance-seven rows](seven-seams.csv) · [Distance-eight rows](eight-seams.csv)

~~~sh
c++ -std=c++17 -O3 computations/minimum/seam_sieve.cpp -o seam_sieve
./seam_sieve 301 453
./seam_sieve --next 908 1024 4 12 40 132 454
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

The distance-eight twist calculation enumerates all eligible ordered seeds through 47 crossings and finds a short path after twisting each representative once. A 48-crossing seed reaches eight, so 2,304 endpoint crossings is sharp. [Small-seed exclusions](twist-eight-seeds.csv) · [All 402 branches at the upper endpoint](eight-twist-branches.csv)

### Checking the 48-crossing seed

For integer multiples of its six band widths, an independent shift census examines every one of the 54,144 gluings at smaller scales. Each either fails to produce a single curve or admits at most seven moves. At scale 48, the only two shifts retained represent the same unordered pair. Run `python computations/minimum/scaled_widths.py --checker ./seam_sieve` to compare their entire signed diagrams after exchanging the endpoints. [Per-scale counts](scaled-eight.csv)

In chart 2 use widths $(5,10,9,9,5,10)$ and shift 27. The starting curves have distance five. After a unit twist their 2,304-crossing diagram admits six disjoint moves leaving 720, 237, 52, 17, 4 and 1 crossings with the other endpoint. A curve meeting the endpoint once has a common neighbor with it, so the route uses eight edges. Lean independently constructs this path. It also enumerates 402 possible first moves for a seven-edge shortcut. [Witness replay](twist_eight.py) · [Lean checks](../../proof/EightExample.lean)

~~~sh
python computations/minimum/atlas.py atlas.txt
c++ -std=c++17 -O3 -pthread computations/minimum/branch_audit.cpp -o branch_audit
python computations/minimum/twist_eight.py --word eight.word
./branch_audit atlas.txt eight.word 7 8 > branches.txt
python computations/minimum/twist_eight.py --audit-log branches.txt --ledger checked.csv --compare-roots ./branch_audit --atlas atlas.txt
~~~

The fourth command tests whether an efficient first move leaves a route of at most six edges. All 402 answers are negative. Jobs can be split by appending a half-open interval such as `0 100` after the thread count. The last command accepts multiple logs, requires an answer for every index and compares the complete signed child diagrams across the Python and C++ enumerations. To check the published ledger and all its root equivalences directly, pass `--ledger computations/minimum/eight-twist-branches.csv --compare-roots ./branch_audit --atlas atlas.txt` to `twist_eight.py`.

The checker groups homeomorphic root diagrams only after comparing their cyclic sequences of signed crossing-label differences. The differences and one choice of initial label recover the entire signed word. At deeper levels it may reuse a completed exclusion for a homeomorphic pair. Cutting the first curve puts the ends of the second curve's arcs on two boundary circles. On each interval of parallel strands the matching advances one position per crossing, forward on opposite sides and backward on the same side. The stored interval lengths, starting images on both circles and side labels reconstruct the entire matching. Matching keys are compared in full. Capping the complementary disks extends a ribbon isomorphism to a surface homeomorphism.

At a two-edge budget the test asks whether the two curves fill. A bigon needs adjacent labels of opposite signs along both curves. In the absence of bigons, two intersecting simple curves on a torus can be straightened. Their signs are then constant and their crossing labels advance by a constant increment modulo their number of crossings. A word failing both the bigon and torus tests already carries two handles. All other cases use the original ribbon face count. To replay every root with the original child constructor and face count throughout, run `./branch_audit atlas.txt eight.word 7 8 0 402 reference`. This mode also disables all cached exclusions and root grouping. [Branch checker](branch_audit.cpp) · [Birman–Margalit–Menasco, Proposition 3.7](https://arxiv.org/pdf/1408.4133#page=24)

## Construct examples at any fixed-twist displacement of at least four

To generate a curve moved a prescribed number of edges by one fixed nonseparating Dehn twist, use `fixed_twist.py N` for any $N\ge4$. It starts with a certified example of the correct parity. The `--from-base` flag starts at four or five and performs successive extensions. The run below finds a distance-six example with 18 axis crossings. The sharp example has 14. Large targets can require extensive efficient-geodesic searches. [Construction and termination proof](../../paper/one-twist-at-every-distance.pdf)

~~~sh
python computations/minimum/fixed_twist.py 6 --from-base
~~~

## Minimum when the genus may vary

The genus-three verifier enumerates every connected positive-band spine, its integral widths and every boundary shift. Its two enumeration modes at target four give the same width counts, connected counts and individual retained words. An independent recurrence counts all 384,168 rooted spines. At target five the completed 46–49 census excludes 1,843,972 connected presentations. The graph systole lemma in the paper covers separating cuts and larger genera. [Proof across genera](../../paper/minimum-across-genera.pdf) · [Four-distance output](genus-three-four.txt) · [Five-distance output](genus-three-five.txt)

~~~sh
c++ -O3 -std=c++17 computations/minimum/genus_three.cpp -o genus_three
python computations/minimum/genus_charts.py 3
python computations/minimum/genus_three_witness.py --all-classes --checker ./genus_three
python computations/minimum/genus_three_witness.py --upper
./genus_three 3 46 49 five
./genus_three 3 50 50 five
./genus_three 3 46 49 five-girth > girth.txt
python computations/minimum/genus_three_witness.py --five-girth girth.txt
~~~

In the last two commands, checking the shortest circuit after cutting at each endpoint leaves 772 presentations, or 92 unordered classes. The Python program constructs a path of length at most four for each class using triangulated polygons and the full ribbon face count. [Retained words and per-size totals](genus-three-girth.txt)

The additional row at 50 crossings accounts for 9,983,165 connected gluings and raises the genus-three lower bounds to 51 at distance five and 136 at distance six. [Size-50 census](genus-three-extra.txt)

The 119- and 89-crossing upper examples both have distance five. The `--upper` command reconstructs their face counts, exhibits a path and runs the full four-edge exclusion. [Signed words](genus-three-upper.txt)

For an individual pair in minimal position, the native distance test accepts the closed orientable genus, an edge budget of at least two, and one signed word per input line. It checks whether the distance is at most the supplied budget. Running successive budgets determines the exact distance of a filling pair. The following example tests a four-edge shortcut for the 89-crossing pair. Its output has 532 calls at budget three and 14,858 filling terminal diagrams. [Native checker](surface_distance.cpp) · [Geometric justification and the cases at distance at most two](../../paper/distance-questions.pdf)

~~~sh
c++ -O3 -std=c++17 computations/minimum/surface_distance.cpp -o surface_distance
tail -1 computations/minimum/genus-three-upper.txt | cut -d ' ' -f 2- | ./surface_distance 3 4
~~~

Appending `bands` uses the first-neighbor bound on each original arc in Birman–Margalit–Menasco, Proposition 3.7. For edge budget $B$, some first neighbor crosses each original band representative at most $B-2$ times. An added diagonal divides a complementary polygon into two lists of $p$ and $q$ original sides. Draw the neighbor’s disjoint segments as chords. Each crossing of that diagonal uses one chord endpoint on each list, so there are at most $(B-2)\min(p,q)$ crossings. The normal-curve enumeration uses those separate bounds and requires one closed component. This variant also covers polygons larger than triangles. [Proposition 3.7](https://arxiv.org/pdf/1408.4133#page=24)

## Reproduce the genus-three twist census

The axis is marked, so exchanging the two curves can change the class. Every one of the 31 marked 17-crossing minimizing pairs and all 143 classes from the 18-crossing row have one-turn distance five. The program traces each twisted curve, constructs a path of at most five edges, and exhausts all four-edge shortcuts. At 19 crossings explicit paths suffice for all 1,075 retained marked classes. These three rows give the genus-three lower bound of 400 for a twist at distance six. Output CSV paths below are relative to the directory from which the commands run. [Proof, page 5](../../paper/minimum-across-genera.pdf#page=5) · [17-crossing release](genus-three-twists.csv) · [18-crossing release](genus-three-eighteen-twists.csv) · [19-crossing release](genus-three-nineteen-paths.csv)

~~~sh
./genus_three 3 18 18 > seeds18.txt
./genus_three 3 19 19 > seeds19.txt
python computations/minimum/genus_three_witness.py --twist-ledger twist17.csv --distance-checker ./surface_distance
python computations/minimum/genus_three_witness.py --eighteen --twist-ledger twist18.csv --distance-checker ./surface_distance
python computations/minimum/genus_three_witness.py --shorter-twists seeds19.txt twist19.csv
~~~

A 20-crossing seed realizes equality in the lower bound of 400. Its twisted ribbon has 388 squares and eight hexagons, so every root coordinate bound at budget five is three. The Python checker matches the full signed word of each of the 6,338 first neighbors to its SHA-256 entry. The ledger records 2,783,106 calls at budget three and 58,357,014 terminal tests for a two-edge path. To reproduce every row, use `--replay`. The `--check` option starts the native verifier directly on the twisted pair. Both runs reran every child and reproduced all three totals. [Witness and verifier](genus_three_six.py) · [All 6,338 results](genus-three-six-branches.csv)

~~~sh
python computations/minimum/genus_three_six.py
python computations/minimum/genus_three_six.py --check ./surface_distance
python computations/minimum/genus_three_six.py --replay ./surface_distance
~~~

## Test smaller crossing counts at distance six in genus three

A genus-three pair needs at least 51 intersections to have distance five. A curve disjoint from either endpoint of a distance-six pair must therefore cross the other endpoint at least 51 times. On each cut surface, a simple circuit in the weighted dual graph supplies such a curve. The graph bound gives a first possible size of 136. A separating endpoint would require at least 230 crossings. [Proof and census table](../../paper/minimum-across-genera.pdf#page=6)

The first command below enumerates the 21,819 two-boundary ribbon graphs, positive integer widths, and cyclic gluings in the indicated range. It prints each connected diagram that passes the short-cycle test on both ends. The second command constructs a path of at most five disjoint moves for each remaining unordered class. The released file includes the full signed words so that the path checks can also run without repeating the census. [Completed enumeration](genus-three-six-lower.txt) · [Path checker](genus_three_six.py)

~~~sh
c++ -O3 -std=c++17 computations/minimum/genus_three.cpp -o genus_three
./genus_three 3 136 140 six-girth > six-lower.txt
python computations/minimum/genus_three_six.py --lower six-lower.txt
~~~

At 139 crossings all three retained classes have distance three. At 140, fifteen classes have distance three and four have distance four. Python checks each class. Lean reconstructs a shortcut from the signed word of every one of the 184 presentations, with 168 three-edge and 16 four-edge cases. [Lean proof](../../proof/ThreeHandleTurn.lean)

The width solver combines the circumference, balance and cycle constraints to give an integer certificate for each coordinate bound. In shifted coordinates every width variable satisfies $0\le z_e\le h_e$. For lower bound constraints $Az\ge b$ and any nonnegative integer multipliers $y$, let $D=3600$ and $r=A^Ty-D\mathbf{e}_k$. Then $Dz_k\ge y^Tb-\sum_e\max(0,r_e)h_e$. This identity validates each proposed bound even if the floating-point optimizer returns a poor choice of multipliers. Reflecting a coordinate in its interval gives the upper bound. The alternative mode `six-reference` independently tests the second cut by listing its simple circuits, including loops and pairs of parallel edges. [Integer bound checker](coordinate_intervals.hpp)

These two cycle tests produced identical counts at every size and identical multisets of all 184 signed presentations.

~~~sh
./genus_three 3 136 140 six-reference > six-reference.txt
python computations/minimum/genus_three_six.py --lower six-lower.txt --compare-lower six-reference.txt
~~~

Four labeled ribbon graphs pass the preliminary width bounds for the entire range. Each is an eight-cycle with four rungs between opposite vertices. The following two commands export their edge lists and independently count their integral widths using the four square and eight pentagon lengths. The second command compares the totals with the released census, including all 337,780 widths at 140. [Spine edge lists and balance equations](genus-three-six-spines.txt) · [Parity proof and derivation](../../paper/minimum-across-genera.pdf#page=6)

~~~sh
./genus_three 3 136 140 six-spines > spines.txt
python computations/minimum/ladder_widths.py spines.txt
~~~

## Reproduce the genus-four witness for Mahanta's square-bound question

The 560-crossing example has a five-edge path. The first program tries all 9,215 possible first neighbors of a four-edge shortcut and all 712,752 resulting terminal diagrams. For the second check Python reconstructs the first neighbors, then a C++ program pairs marked sides of the untriangulated complementary polygons and counts cycles on four darts per crossing. Both calculations give the same totals and every terminal pair fills. [Three-page proof](../../paper/square-bound.pdf) · [Signed word](genus-four-five.word) · [Coordinates and replay](genus_four.py) · [Independent polygon verifier](polygon_three.cpp)

The Lean proof also computes the full exclusion directly from the 560-crossing word. Its route cache holds a proof that each stored array is the result of enumerating the bounded normal curves. [Lean finite check](../../proof/FourHandleDistance.lean)

~~~sh
c++ -O3 -std=c++17 computations/minimum/surface_distance.cpp -o surface_distance
c++ -O3 -std=c++17 computations/minimum/polygon_three.cpp -o polygon_three
python computations/minimum/genus_four.py --distance-checker ./surface_distance --polygon-checker ./polygon_three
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
