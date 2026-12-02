# Minimum intersections in the curve graph

**Mahanta's square-bound question has an affirmative answer on every closed orientable surface of genus at least two.** Write $m_n(g)$ for the least number of crossings at distance $n$ in genus $g$. We prove $m_{n+1}(g)\le m_n(g)^2$ for every $n\ge3$. The case $n=4$ is Question 2 in Mahanta's August 2023 preprint. The exceptional genus-four case uses a 560-crossing distance-five pair and the lower bound $m_4(4)\ge24$. Two independent searches check all 9,215 possible first moves of a four-edge shortcut. [Square-bound paper](paper/square-bound.pdf) · [Mahanta's original question](https://arxiv.org/pdf/2211.15290v3#page=2) · [Genus-four witness](computations/minimum/genus_four.py) · [Lean deductions](proof/SquareBound.lean)

**132 is the fewest crossings possible at distance six on a closed orientable surface of any genus.** Up to homeomorphism and exchange of endpoints, exactly two pairs attain it, both on the double torus. In genus three, a separate computation gives exactly 17 crossings at distance four and excludes every distance-five pair through 50 crossings. At distance six the graph systole estimate gives an initial lower bound of 136. Four Möbius-ladder diagrams, a parity argument and a search for shorter paths raise it to **141**. Genus four and above require at least 267. The overall distance-five minimum is 40. [Proof across genera](paper/minimum-across-genera.pdf) · [Five-distance census](computations/minimum/genus-three-five.txt) · [Six-distance census](computations/minimum/genus-three-six-lower.txt) · [Independent width count](computations/minimum/ladder_widths.py) · [Graph systole theorem](https://arxiv.org/pdf/2212.08152#page=3)

**One fixed Dehn twist realizes every distance from four onward.** Fix a nonseparating axis on the double torus and turn once. The possible displacements are zero, two, and every integer at least four. We extend Mahanta's distance-five example by two edges at a time, using the same axis and exponent. The minimum intersection number for this fixed twist has the same exponential growth rate as the unrestricted minimum. [Proof of the displacement spectrum and growth rate](paper/one-twist-at-every-distance.pdf) · [Constructive algorithm](computations/minimum/fixed_twist.py) · [Lean metric argument](proof/FixedTwist.lean)

Allowing the genus to vary gives unrestricted intervals of **376–454 at distance seven** and **1,003–2,304 at distance eight**. At seven the only surface that could beat the double torus is the genus-three surface. [Bounds by genus, page 4](paper/minimum-across-genera.pdf#page=4)

**The minimum at distance seven is 454 crossings. Exactly two unordered pairs attain it up to homeomorphism of the closed double torus.** Their absolute algebraic intersections are 0 and 226. Each has a seven-edge path, and an efficient-geodesic computation excludes every shorter path. A separate census covers separating and nonseparating curves and excludes every smaller crossing count. [Distance-seven paper](paper/progressive-bounds.pdf) · [Both extremal pairs](computations/minimum/boundary_seven.py) · [Exhaustive census](computations/minimum/seven-seams.csv)

**On the closed double torus, the minimum is 132 crossings at distance six and 40 crossings at distance five.** An explicit pair attains each value. A computer-assisted proof covers all smaller diagrams, including pairs with separating endpoints. Jin and Menasco's general intersection inequality had supplied lower bounds of 48 and 24, respectively. Two implementations check the global exclusion. Python and Lean reconstruct the extremal diagrams. The paper states the topological arguments and the scope of the formalization. [Minimum-intersection paper](paper/minimum-six.pdf) · [LaTeX](paper/minimum-six.tex) · [Reproduce the census](computations/minimum/) · [Prior intersection bounds](paper/minimum-six-literature.md)

**What changes if one curve must be a twist of the other?** Start with curves $a,b$ four moves apart. Twist $a$ once about $b$, then measure the distance from $a$ to its image. The least starting intersection number giving distance six is **14**, producing **196** endpoint crossings. Mahanta had proved that her 12-crossing example reaches distance five in one turn. The sharp small-twist results and their relation to her conjectures appear in our first paper. [Short-twist paper](paper/short-twists.pdf) · [LaTeX](paper/short-twists.tex) · [Literature and priority](paper/literature-and-priority.md)

The new proof note traces all fourteen strands, proves the seed has distance four with a six-case table and constructs a six-edge path after one twist. It gives the finite shortcut exclusion and a worked terminal diagram. It also gives exact algorithms for the distance of a specified pair and for the minimum at any prescribed distance. The earliest general algorithm we verified for closed surfaces of genus at least two is Leasure's 2002 thesis, Corollary 3.2.6. [Illustrated proof note](paper/distance-questions.pdf) · [LaTeX](paper/distance-questions.tex) · [Fourteen-crossing replay](computations/explain_fourteen.py) · [Primary-source review](paper/distance-questions-sources.md)

In the distance-seven census, crossing counts 301 through 453 represent 1,017,757,601,318 gluings after symmetry reduction. Shortcuts come from a third curve that crosses the first curve a few times or from a sequence of disjoint moves. At the five- and six-distance minima there are one and two classes respectively up to homeomorphism and exchange of endpoints. [Computation instructions](computations/minimum/) · [Seven-edge witness](computations/minimum/seven.py) · [Classification at 40 and 132 crossings](computations/minimum/boundary_orbits.py)

Requiring one endpoint to be a twist power of the other gives sharp minima of **1,600 crossings at distance seven** and **2,304 at distance eight**, across all closed orientable genera. Either axis in the genus-two 40-crossing distance-five pair reaches seven in one turn. A 48-crossing seed reaches eight. Six disjoint moves leave 720, 237, 52, 17, 4 and 1 crossings, then a common neighbor finishes the path. All 402 possible first moves of a seven-edge shortcut fail. Every eligible seed through 47 crossings gives at most seven edges after one turn. [Twist proof](paper/progressive-bounds.pdf#page=7) · [All 402 branch results](computations/minimum/eight-twist-branches.csv) · [Signed-diagram verification](computations/minimum/twist_eight.py)

For unrestricted pairs on the double torus the distance-eight interval is **1,025 to 2,304**, improving the previous upper bound of 9,600. At distance nine the upper bound falls from **69,696** to **40,120** by combining two marked systems, then to **39,804** by changing one diagonal. The same method gives **569,630** at distance eleven. For every $n\ge5$, the minima satisfy $9m_n\ge16m_{n-1}+8m_{n-2}$. Their exponential growth rate lies between **2.19638** and **5.970**. [Proof and drawings](paper/progressive-bounds.pdf) · [Distance-eight census](computations/minimum/eight-seams.csv) · [Integer upper bounds](computations/minimum/upper_bounds.py) · [Three test slopes](computations/minimum/midpoint_slopes.py) · [Lean checks](proof/ProgressiveBounds.lean)

For **every closed orientable surface of genus at least two**, the logarithm of the crossing growth rate equals the infimum of $\log\lambda(f)/\tau(f)$ over pseudo-Anosov maps. Here $\lambda$ measures stretching on the surface and $\tau$ measures curve-graph progress per iterate. Baik and Kim's exact translation length for products of two large twists gives one inequality. Crossing growth along each pseudo-Anosov orbit gives the reverse. An independently certified map with a smaller ratio would improve the asymptotic upper bound. [Proof](paper/progressive-bounds.pdf#page=11) · [Baik–Kim, Theorem 3.1](https://arxiv.org/pdf/2212.09891#page=5) · [Lean proof of growth transfer to the fixed twist](proof/FixedTwistGrowth.lean)

[![Six moves on a double torus. A two-handled surface and the sharp 14-crossing threshold.](video/poster.jpg)](video/six-moves.mp4)

[Watch the narrated film](video/six-moves.mp4) · [English captions](video/captions.vtt) · [Animation and narration source](video/)

## What Mahanta established

A vertex represents an essential simple closed curve, up to isotopy. An edge means that two distinct curves can be drawn disjointly. Distance is the fewest edges in any path. Drawing six edges gives an upper bound. A shortcut anywhere in this infinitely branching graph could still lower the answer.

Existence at every distance follows from infinite diameter. Masur and Schleimer trace the early argument to Kobayashi's 1988 Proposition 2.2. Direct geometric constructions include Schleimer's 2006 preprint and Ido, Jang and Kobayashi's Construction 4.6, where one can set $n=6$. Aougab and Taylor's Lemma 5.1 also produces length six by folding a geodesic with a large twist power. [Historical attribution](https://sschleimer.warwick.ac.uk/Maths/2012geom_disk_complex.pdf#page=5) · [Schleimer, Proposition 3.1](https://arxiv.org/pdf/math/0608505#page=4) · [Ido–Jang–Kobayashi, p. 1403](https://msp.org/agt/2014/14-3/agt-v14-n3-p06-p.pdf#page=9) · [Aougab–Taylor, §5](https://arxiv.org/pdf/1310.4711#page=11)

Mahanta and Palaparthi proved that **every distance-three pair** gives distance four after one Dehn twist. Starting instead at distance four, Mahanta showed that one twist gives a distance between four and six. Her Lemma 9 characterizes four-edge shortcuts by a geometric condition called stacking. Theorem 2 simplifies the test when the starting curves leave no hexagonal regions. [Mahanta–Palaparthi, Theorem 2](https://doi.org/10.1016/j.topol.2022.108137) · [Mahanta, Lemma 9 and Theorem 2](https://arxiv.org/pdf/2211.15290v3#page=19)

Her actual genus-two example has hexagons. She exhibited a five-edge route and excluded every four-edge shortcut for the 12-crossing pair in Figure 18. One twist therefore gives distance exactly five with 144 endpoint crossings. The starting diagram comes from Birman, Margalit and Menasco. The MICC paper established the 12-crossing minimum at distance four and tabulated starting weights at 12, 13 and 14 crossings. [First preprint, November 2022, §4](https://arxiv.org/pdf/2211.15290v1#page=15) · [Figure 18 in version 3](https://arxiv.org/pdf/2211.15290v3#page=20) · [MICC, §6](https://arxiv.org/pdf/1408.4134#page=18)

## What this paper extends

Write $D_k=d(a,T_b^k a)$ for the distance after $k$ twists about $b$.

| Starting curves on the double torus | Exact outcome |
|---|---|
| Mahanta's marked Figure 18 | $D_0=0$, $D_{1}=D_{-1}=5$, and $D_k=6$ for every $\lvert k\rvert\ge2$. |
| Every distance-four starting pair with 12 crossings | All 5 ordered classes give $D_1=5$. |
| Every distance-four starting pair with 13 crossings | All 11 ordered classes give $D_1=5$. |
| A specified distance-four starting pair with 14 crossings | $D_1=6$. Its signed word is printed below. |
| Every distance-five starting pair with 40 crossings | $D_{1}=D_{-1}=7$ for either choice of axis. |

The 12- and 13-crossing counts identify ordered pairs up to homeomorphisms of either orientation. Together the rows settle two different conjecture wordings. Minimum intersection **suffices** in genus two, as proposed in March 2023 and in Mahanta's thesis. The 13-crossing pairs disprove the **necessity** proposed in the August 2023 preprint. For Figure 18 the complete power calculation also answers Question 1 of that preprint for its named example. A classification for every distance-four pair and every small power remains open in this work. [March version, p. 2](https://arxiv.org/pdf/2211.15290v2#page=2) · [August version, p. 2](https://arxiv.org/pdf/2211.15290v3#page=2) · [Thesis, Question 4](https://gyan.iitg.ac.in/server/api/core/bitstreams/5ff9c20a-8ec9-40de-b253-4c1d153e1534/content#page=19)

In Figure 18 a second turn **about the original axis** takes the distance from five to six. Starting afresh with two curves already five apart gives a separate question. The last row answers it for every starting pair with the minimum possible intersection. [Starting diagrams and endpoint tests](computations/minimum/five_twists.py)

On the closed genus-three surface, all **31 marked** minimizing distance-four pairs at 17 crossings give distance five after one twist. All **143 marked** pairs retained at 18 crossings give five too. Thus the sufficient condition in the March preprint holds also in genus three, and the necessary condition in the August version fails there. The least twist costs are **289 crossings at distance five** and **400 at distance six**. A 20-crossing seed attains six in one turn, and every one of its 6,338 possible first moves fails to start a five-edge shortcut. The corresponding unrestricted intervals are **51–89** and **141–400**. [Genus-three theorem and counts](paper/minimum-across-genera.pdf#page=5) · [400-crossing witness](computations/minimum/genus_three_six.py) · [Signed first-move results](computations/minimum/genus-three-six-branches.csv)

Here is the 14-crossing example. Number the intersections in order on $a$. Read their signed labels in order along $b$, using the side convention in §2 to recover the ribbon surface.

~~~text
(1, -9, -3, -11, -5, -6, -7, -8, -2, -10, -4, 12, 13, 14)
~~~

Higher twist powers produce at least $2\cdot12^2=288$ intersections for these distance-four inputs. One unrestricted extremal pair has six bands of widths $(30,30,6,6,30,30)$ and gluing shift 13. Its 132 crossings bound 126 squares and four hexagons. A second minimizer has widths $(29,30,7,7,30,29)$ and the same shift. Their absolute algebraic intersections are 96 and 48, so they represent different homeomorphism orbits. [Gluing diagram and coordinates](paper/minimum-six.pdf#page=4) · [Signed crossing words](computations/minimum/witnesses.json)

## Reproduce the checks

Run the following from the repository root with Python 3.9 or newer. The geometry and census scripts use the standard library.

~~~sh
python computations/verify_distance_six.py --audit
python computations/census_small_seeds.py 12 13
python computations/generate_seeds.py
python computations/certificates.py
python computations/verify_distance_six.py --distance 7
python computations/minimum/verify_witnesses.py --uniform-bound
python computations/explain_fourteen.py --branches
python computations/curve_questions.py distance --word 1,-9,-3,-11,-5,-6,-7,-8,-2,-10,-4,12,13,14
python computations/curve_questions.py minimum 4 --through 12
~~~

The first command checks the marked twist examples. The second enumerates the small starting intersection counts. The command with argument 7 prints twist words for any requested nonnegative distance. The final command reconstructs the 40- and 132-crossing examples and checks their exact distances with two choices of search bound. Instructions for reproducing the global minimum use a C++17 compiler and the released per-size counts. [Twist verification transcripts](computations/audit/) · [Unrestricted census](computations/minimum/)

The Lean package pins Lean **4.8.0** and mathlib **v4.8.0**. From the repository root, run

~~~sh
lake exe cache get
lake build
~~~

Lean constructs the two marked essential embedded circles on a compact quotient of the real cylinder. It proves that the second represents the once-twisted first curve and that the specified representatives meet in exactly **196 points**. Lean also independently regenerates the 12- and 13-crossing census. The distance-six declaration takes explicit hypotheses about how the search represents curves and captures all short paths. The formal identification of the quotient with the double torus and the proof of those hypotheses remain open. [Formal results and open obligations](proof/README.md) · [Named examples](proof/SurfaceExamples.lean) · [Library and source audit](proof/library-audit.md)

For the four-handle example in Mahanta's square-bound question, Lean builds every one of the 9,215 possible first moves and all 712,752 terminal diagrams directly from the signed crossing word. For the three-handle 400-crossing twist, it checks the seed, constructs the twist, and reconstructs all 6,338 first-move crossing counts. The full genus-three terminal search runs in C++. [Genus-four Lean verification](proof/FourHandleDistance.lean) · [Genus-three Lean verification](proof/ThreeHandleTurn.lean)

## Inside the film

The opening illustrates a legal disjoint move on a two-handled surface. Read the signed crossing order of the starting pair, then watch its strands wrap through a cut-open collar. A four-edge path folds into a six-edge route. An annular distance ruler explains the large-power proof. After the 14-crossing twist example and a construction at distance seven, the eighth chapter shows the six bands and gluing shift that realize 132 crossings. The ninth draws the weighted graph of a 17-crossing genus-three example and explains why more handles cannot lower that minimum. The last chapter animates the square in Mahanta's question and illustrates the general theorem with the four-handle comparison.

The video uses Manim Community for animation and the Kokoro-82M model with the stock English voice **af_heart** for narration. Spoken phrases set the animation and caption times. The selected subtitles are also available separately. [Film source and rendering instructions](video/) · [Manim Community](https://www.manim.community/) · [Kokoro model card](https://huggingface.co/hexgrad/Kokoro-82M) · [Kokoro ONNX](https://github.com/thewh1teagle/kokoro-onnx)
