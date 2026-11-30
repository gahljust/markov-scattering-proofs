# Two-loop scalar scattering from separating polygons

For any massless cyclic order with \(n\ge4\), the two-loop planar cubic scalar integrand can be assembled from three types of separating cut. The construction uses the two punctures and boundary order to generate the cut cells. Each cell contributes an ordinary scalar tree. A positive overlap normalization counts every cubic term once, including terms with repeated loop propagators. Independent rooted ribbon enumerations verify the result at four and five external particles.

## Which cuts can see an external scale

Fix the leading-color cyclic cubic scalar model with unit oriented cubic vertex after stripping the coupling and common propagator conventions. Work with the dimensionally regulated, amputated integrand modulo massless scaleless terms and with generic external invariants. Let \(i\) label the boundary region at \(K_i\). A nonconsecutive pair of distinct anchors has \((K_i-K_j)^2\ne0\), while a consecutive pair has null separation. The two internal regions are \(A,B\). Write \(a_i,b_i\) for their respective boundary propagator labels and \(c\) for the internal edge \(AB\). The propagator of a diagonal \(xy\) is \(X_{xy}\), the squared difference of its two region momenta.

A pole support missing \(c\) separates the loop integrations. Each loop needs two nonconsecutive anchors, or its denominator depends on at most a single null external difference. A pole support containing \(c\) needs at least one anchor on each loop. Without it the other loop attaches only through one vertex and gives a shifted scaleless tensor integral. The combined anchor set also needs a nonconsecutive pair. Otherwise it consists of at most two consecutive labels for \(n\ge4\) and again gives no Lorentz-invariant scale. These vanishing rules hold for repeated powers and for a factor depending only on external invariants.

The inclusion-minimal supports that survive these tests are exactly the following.

- An internal path \(\{a_i,c,b_j\}\) connecting two nonconsecutive anchors \(i,j\).
- Two separate anchored paths \(\{a_i,a_j,b_k,b_l\}\) with nonconsecutive pairs on both loops.
- A joined support \(\{a_i,a_j,c,b_k\}\), or its \(A\leftrightarrow B\) image, where \(i,j\) are nonconsecutive and \(k\) is consecutive to both.

For the proof, first consider \(c\) absent and apply the separate loop test. When \(c\) is present, a cross-loop nonconsecutive pair immediately gives the first support. If that pair does not exist, the scale-carrying pair belongs to a single loop \(A\). Select any anchor of the other loop. It must be consecutive to both anchors of that pair, giving the third support. Planarity is a further local gate. For example two separate paths cannot connect alternating distinct boundary pairs. The proof uses no list of integrand diagrams or their coefficients.

## Draw the cut cells and sew their scalar trees

Draw the boundary cycle and a candidate support as noncrossing dual arcs, leaving both punctures as labeled vertices. These three shapes split the disk into ordinary polygons. Enumerate their possible rotations at the cut vertices, holding the boundary cyclic order fixed. The genus-zero condition is the face count from Euler's identity. The retained rotations are precisely the admissible planar embeddings, including the two embeddings of some cuts with the same anchor pair on both punctures.

Each remaining polygon has the scalar tree canonical function
\[
A_f=\sum_{\tau\text{ a triangulation of } f}
       \prod_{xy\text{ a diagonal of }\tau}\frac1{X_{xy}}.
\]
The cut input for a fixed embedded support is the product of its polygon functions. This is the local on-shell tree gluing, with the denominators evaluated on the chosen cut and continued as rational functions of the remaining region slacks. Cutting a primal ribbon graph on a separating dual support gives those polygons. Restoring their triangulations and the original cut edges is its inverse. Accordingly, each cut observes exactly the terms whose denominator support contains it.

**Repeated loop lines stay visible.** In a nondegenerate cubic dual triangulation two arcs with identical endpoints \(A,i\) bound a lens. That lens can contain no other boundary point, and it must contain the other puncture \(B\), since a disk with no interior or boundary vertex available cannot be triangulated between two distinct parallel sides. Three copies would leave an empty lens. A repeated \(AB\) likewise leaves an empty lens. For a repeated \(a_i\) surviving the scale tests, \(B\) can attach only to \(A\) and \(i\), and must attach to both. A minimal support then cannot contain \(a_i\). The putative cross cut \(\{a_i,c,b_i\}\) has no exterior separation. If a cut also uses \(a_j\) nonconsecutive to \(i\), it already contains the smaller support \(\{a_j,c,b_i\}\). If the scale comes from a pair of other \(A\)-anchors, both boundary-to-\(A\) cuts use those other edges. Thus all chosen minimal cuts act on simple lines in every compatible diagram. Doubled lines are genuine spectator powers that survive the local product. This argument uses both the planar ribbon geometry and the fact there are just two punctures. The earlier arbitrary-power counterexample applies when repeated poles are unconstrained. [Rectangular jets and the ordinary-residue failure](geometry-sewing-loop-forest.md)

The observed terms can be overlapped without inserting any diagram weights. Expand each product of local scalar trees and attach its cut propagators. For a resulting labeled multiset \(T\) of propagator curves use
\[
m(T)=\#\{S:\ S\text{ is an admissible minimal support and }S\subseteq
            \operatorname{supp}(T)\}.
\]
Every complete labeled ribbon occurs \(m(T)\) times in this readout, once for each cut, as follows from the inverse dissection. It receives weight \(1/m(T)\) at each occurrence. If distinct ribbons share a denominator multiset, their multiplicity is preserved. Averaging the two labelings of punctures gives the integrated loop normalization. External-channel edges can occur more than once, and each occurrence is kept.

The procedure has an ordinary finite positive Markov realization. Select the cut support and one admissible rotation from local anchor and puncture choices. In each polygon select triangles recursively at a marked boundary edge. The number of triangulations of each subpolygon gives the branching weights for a uniform draw of local tree terms. The reported observable is the product of inverse slacks times the number of local choices and \(1/m(T)\). On positive collars every weight is positive. The rational integrand continues to generic kinematics. Algebraic separating cuts include analytic continuations of spacelike channels and are not simultaneous real production cuts.

The one-attachment and null-separation omissions concern the massless dimensional prescription. Excluding same-region zero denominators and on-shell external self-energy lines corresponds to the nondegenerate amputated representative. The proof fixes the bare scalar integrand in that class. UV counterterms, infrared prescriptions, causal continuation, higher loop order and gauge-state sums require their own input. Cao and Zhu give the broader planar reconstruction by signed Möbius inversion and physical Yang–Mills state-summed tree cuts. The present positive coverage formula applies termwise to this explicit scalar dissection, with the two-puncture proof that its cut edges are simple even when the integrand contains doubled spectator lines. [Planar loop integrands from cuts in \(D\) dimensions](https://arxiv.org/abs/2606.28052)

## Independent whole-integrand checks

An independent generator starts from all rooted plane binary trees on \(n+4\) boundary leaves, marks \(n\) external leaves in the fixed order and sews the other four leaves in every pair matching. It checks the ribbon-face permutation for genus zero and one common external boundary, then quotients by canonical rooted ribbon isomorphism. Every connected planar two-loop map is in this enumeration since opening its two primal edges complementary to a spanning tree produces one of the tested trees. This direct check neither chooses nor glues the three separating cut types. It applies the same definition of the massless scaleless equivalence class.

| External legs | Minimal labeled cuts | Non-scaleless rooted ribbons | Labeled denominator multisets | Multisets with repeated loop pole |
| --- | ---: | ---: | ---: | ---: |
| 4 | 14 | 48 | 92 | 40 |
| 5 | 35 | 255 | 490 | 180 |

The complete integer coefficient lists agree in both multiplicities. Each local cut also matches the independent restriction to its own support. At four points the 14 cuts consist of four path cuts, two cuts of paired parallel paths, and eight joined type cuts. Before scaleless and degenerate removal the direct enumeration has 560 rooted ribbons at four points and 2,520 at five. At the four-point positive collar \(X_{02}=5,X_{13}=11,X_{AB}=19\), with \(a_i=(2,3,7,13)\) and \(b_i=(17,23,29,31)\), the full loop-label-averaged rational result is
\[
\frac{153692121067130881}{8030301492069765909000}.
\]
A doubled \(a_0\) term with spectator factors \(X_{02}^{-2},a_2^{-1},b_0^{-1},c^{-1}\) is seen from the cut \(\{a_2,b_0,c\}\), which avoids the repeated pole. Its label-swapped partner contributes equally after integration. Cutting through the ordinary simple \(a_0\) residue would lose this term. [Exact whole-integrand verification](geometry_sewing_loop_scalar.py)

## An integrated physical channel coefficient

The four-point reconstruction gives unit coefficient after the loop-label average to
\[
\frac{1}{X_{02}^2 a_0a_2b_0b_2c}.
\]
It is visible in three distinct separating cuts. In the Euclidean \(s\)-channel with \(X_{02}=Q^2>0\), the five loop factors form the four-dimensional massless propagator kite. Its absolute convergence allows an independent angular integral with \(\pi^{-2}\) per loop:
\[
\int\frac{d^4x\,d^4y}{\pi^4\,x^2(x-Q)^2 y^2(y-Q)^2(x-y)^2}
=\frac{6\zeta(3)}{Q^2}.
\]
Including the two external-channel factors, the tested term is \(6\zeta(3)/(Q^2)^3\). This is one term's integrated coefficient, while the full benchmark above checks every term before integration.

For a direct calculation take \(|Q|=1\) by scaling. Expand each of the three pair-distance propagators in \(C_n^{(1)}\) on the normalized sphere. With radii \(r=|x|,s=|y|\), let \(A_n(r)=r^n\) for \(r<1\) and \(r^{-n-2}\) otherwise. Orthogonality of the two angular convolutions contributes \(1/(n+1)\), leaving the radial integrand
\[
4rs\,A_n(r)A_n(s)\,\frac{\min(r,s)^n}{\max(r,s)^{n+2}}.
\]
On \(s<r\), the regions \(s<r<1,\ s<1<r,\ 1<s<r\) each integrate to \(1/[4(n+1)^2]\) before the prefactor 4. Doubling for the other radial order gives \(6/(n+1)^3\) after the angular weight. The propagator series converge uniformly in the angles away from the radial coincidences. The nonnegative radial series then converges to the full integral under exhaustion. The executable checks the resulting coefficient with a rigorous integral-test remainder. [Gegenbauer technique](https://doi.org/10.1016/0550-3213(80)90289-8), [massless two-loop propagator periods](https://arxiv.org/abs/hep-ph/0308311)
