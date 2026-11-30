# Rooted cut trees and repeated-pole jets

There is an all-loop sewing criterion in the formal planar Gram ring. Rooted spanning-tree cuts detect every denominator support that can contribute after dimensionally regulated integration. A cut through a repeated propagator requires a jet. Replacing every such jet by its usual simple-pole residue loses even a positive, absolutely convergent two-loop integral.

## Formal planar propagator coordinates

Take \(L\) internal region variables \(\ell_a\) and \(n\) external anchors \(K_i\). The candidate loop-dependent propagators are
\[
d_{ai}=(\ell_a+K_i)^2,\qquad e_{ab}=(\ell_a-\ell_b)^2,\quad a<b.
\]
An external-only propagator can be included in the coefficient ring. Choose \(K_0=0\). In the unrestricted planar Gram ring the \(\ell_a^2,\ell_a\cdot K_i\ (i>0),\ell_a\cdot\ell_b\) are independent coordinates. The change to \(d,e\) is triangular. First read \(\ell_a^2=d_{a0}\), then obtain \(2\ell_a\cdot K_i=d_{ai}-d_{a0}-K_i^2\), then obtain \(2\ell_a\cdot\ell_b=d_{a0}+d_{b0}-e_{ab}\). Numerator contractions with polarization vectors and other independent data may be coefficients. This describes a global planar routing with labeled regions. An arbitrary family of nonplanar momentum combinations does not have this coordinate form.

Use \(x_i\) for either type of propagator, \(m_i\geq1\) for its common-denominator exponent, and write
\[
I(x)=\frac{N(x)}{\prod_i x_i^{m_i}}.
\]
The rectangular jet on a cut \(S\) is
\[
J_S=N\bmod \langle x_i^{m_i}:i\in S\rangle.
\]
It keeps all simultaneous principal part coefficients in the cut variables after the other denominators have been cleared. If all \(m_i=1\), it is the usual cleared iterated residue. For a pair \(S,T\), their comparison is in the quotient for \(S\cup T\).

**Exact extension.** Any finite family of these jets has a polynomial extension if and only if every pair agrees on its overlap. Expand in monomials with coefficients in the unchanged numerator ring. A coefficient is visible in \(J_S\) exactly when \(\alpha_i<m_i\) for all \(i\in S\). Two visible readings of the same coefficient lie in the overlap and agree. Keep the coefficients that were read and set every other coefficient to zero. This also preserves any monomial degree bound obeyed by the supplied jets. For the monomial \(x^\alpha\), the actual pole support after division is
\[
T_\alpha=\{i:\alpha_i<m_i\}.
\]
The entire undetermined submodule is spanned by the monomials whose \(T_\alpha\) contains no cut \(S\). This statement includes numerator cancellations and all repeated powers. Polynomial lift here is coordinatewise and introduces no artificial poles.

## Which cut sets suffice after integration

Identify the external anchors only for the topology of a finite multigraph. The distinguished exterior root is \(*\), each \(d_{ai}\) is a different edge \(a*\) retaining its anchor label \(i\), and each \(e_{ab}\) is the edge \(ab\). Observe the rectangular jet on every rooted spanning tree of this graph.

A support contains a rooted spanning tree if and only if all its internal vertices are connected to the root. Therefore each invisible monomial has a component \(U\) of internal vertices disconnected from the root. All denominator factors involving \(\ell_U\) then have the form \((\ell_a-\ell_b)^2\) for \(a,b\in U\). Holding all other loop momenta fixed, polynomial numerator factors expand into a finite sum of tensors in \(\ell_U\) with external coefficients. The component integral has no dimensionful input. Changing its common translation variable even exhibits a free polynomial integration. Dimensional regularization sets each such tensor term to zero. Thus rooted cut jets determine the regulated integral of the class modulo scaleless terms. A mass or a momentum cutoff that gives scaleless subintegrals a value changes this conclusion. Subtraction terms require separate renormalization data.

This family is sufficient and can include cuts of individually scaleless supports. For one loop, for example, each root tree is a single \(d_{1i}\), while every support with just one distinct anchor is a shifted tadpole. A useful further vanishing rule is any set of internal vertices attached to its complement through a single dual vertex. Translating by the fixed adjoining momentum leaves a scaleless tensor integral. No converse to this second test is needed.

The tree condition has a graph meaning independent of the algebra. For a connected planar term with the exterior dual face assigned to \(*\), the primal complement of a dual spanning tree is a primal spanning tree. Indeed, if the complement disconnects the primal vertices, a minimal cutset gives a dual cycle, contrary to the chosen spanning tree. The complement has \(|V_{\rm primal}|-1\) edges by Euler's formula. Thus the \(L\) cut edges open the diagram to a connected tree with \(2L\) extra half-edges. Each opened pair carries opposite momenta. This is a statement about the support of the cut. Constructing the singular forward tree value requires a regulator and a prescription.

## A positive selection and one signed reading

The candidate multigraph is determined by the number of internal regions and labeled anchor slots, without a list of diagrams for the amplitude. Give each local edge a positive conductance and apply a rooted loop-erased random walk. Each edge of a parallel family has its own transition label. Wilson's algorithm produces a rooted spanning tree and assigns positive probability to every one. The loop-erased path and accumulated tree have finitely many states and can be kept in the Markov register. Positive coverage is the input to the sewing rule. [Wilson's original algorithm](https://doi.org/10.1145/237814.237880)

On a coordinate cut, a jet coefficient can be extracted with positive collar grid points. In one coordinate, the \(k\)-th difference of the values at \(h,2h,\ldots,(k+1)h\), divided by \(k!h^k\), tends to the \(x^k\) coefficient. Lower powers cancel and higher powers contribute \(O(h)\). Tensor products give all rectangular jets. The alternating signs are in the observable. These collars are independent formal Gram coordinates, and the measured quantity is the locally normalized cut numerator. The dynamics and its off-shell derivatives supply the measured values.

There is a larger dimension in which a generic formal Gram table is realized by vectors over a complex field. A fixed four-dimensional external set with many anchors already has Gram relations, and the argument above assumes readings of the unrestricted data before specialization. A graph-level continuation must preserve numerators, dimensional state sums and any prescribed integration scheme. For fixed four-dimensional external data, a separate argument groups anchor labels at each loop before gluing and retains the independent transverse Gram contractions. [Fixed external rooted sewing](geometry-sewing-loop-gram.md)

## Two independent integral failures

Use \(\pi^{-D/2}\) per Euclidean loop and let \(q^2=Q^2>0\). Consider first
\[
I_D(Q;a)=\int \frac{d^D\ell_1d^D\ell_2}{\pi^D\,
 (\ell_1^2)^a(\ell_1+Q)^2\,\ell_2^2(\ell_2-\ell_1)^2}.
\]
The inner massless bubble depends on the off-shell scale \(\ell_1^2\), with factor \((\ell_1^2)^{D/2-2}\). Setting \(\ell_1^2=0\) before integration makes the inner bubble scaleless. Applying that deletion to the off-shell insertion loses a nonzero integral. The nested beta calculation gives \(I_3(Q;3/4)=4\pi^2(q^2)^{-3/4}\) in a common convergence domain. Direct angular and radial integrations give the same answer at \(q=1,2,7/3\), without the nested gamma evaluation. For the physical integer pole \(a=2\), meromorphic continuation to \(D=7/2\) gives
\[
I_{7/2}(Q;2)=
\frac{\Gamma(-1/2)\Gamma(3/4)^3}{\Gamma(9/4)}(q^2)^{-3/2}.
\]
Its coefficient is about \(-5.757384333985392\). That value uses analytic continuation. The \(D=3,a=3/4\) check is a separate absolutely convergent positive integral.

An even stronger ordinary-residue counterexample is
\[
J_7(Q)=
\int \frac{d^7\ell_1d^7\ell_2}{\pi^7\,
  (\ell_1^2)^2((\ell_1+Q)^2)^2(\ell_2^2)^2((\ell_2-\ell_1)^2)^2}
=\frac{\pi}{9q^2}.
\]
Its full Laurent expansion in its four independent formal propagator coordinates is the single exponent \((-2,-2,-2,-2)\). Every ordinary \(x^{-1}\) residue, and hence every iterated ordinary residue, vanishes. The rectangular jets retain it. The inner seven-dimensional bubble contributes \(\pi^{3/2}/8\) and the remaining one contributes \(8/(9\sqrt{\pi}q^2)\). Each integration is absolutely convergent. Independent angular quadrature at \(q=1,11/7\) folds the two radial domains and evaluates the normalized angular average \({}_2F_1(2,-1/2;7/2;r^2)\), giving the same coefficient. This example allows arbitrary repeated powers, as obtained by independently differentiating four mass parameters. It does not claim an all-doubled bare cubic planar graph. The zero readings are algebraic quadratic-propagator residues. Higher-pole energy contours or distributional Cutkosky derivatives carry additional information.

The exact jet benchmark reconstructs 60 of 72 coefficients from 8 rooted tree cuts at two loops and two anchors, and 2,330 of 2,592 from 50 cuts at three loops and two anchors. Independent connectivity of the actual denominator support characterizes every missing coefficient. Deliberately changing a shared coefficient in one cut is detected. The code also checks the positive-grid derivative and both analytic versus direct integration tests. [Exact jet and integral checks](geometry_sewing_loop_forest.py)

## Relation to physical loop reconstruction

Cao and Zhu give a stronger physical input from products of \(D\)-dimensional gauge tree amplitudes on separating refinements of planar propagator supports. Their minimal spanning cuts are minimal non-scaleless diagrams, distinct from the dual spanning trees here. Their universal Möbius inversion and two-loop five-gluon integral checks concern simple-pole reconstruction in their prescribed representation. The present criterion treats arbitrary repeated coordinate powers and gives a direct exact recognition condition for rectangular jets. [Planar loop integrands from cuts in \(D\) dimensions, Sections 2–3](https://arxiv.org/abs/2606.28052)

Surface kinematics retains boundary variables that would otherwise be zero. The later Yang–Mills recursion distinguishes which reduced massless-bubble terms can become non-scaleless after gluing. Loop–tree duality gives another scheme with UV subtraction, a regularized forward limit and on-shell field and mass renormalization used to eliminate higher-pole contributions in that representation. These constructions explain why deleting divergent or apparently scaleless forward subtrees before their embedding is not a regulator-independent rule. [Surface kinematics](https://arxiv.org/abs/2408.11891), [Yang–Mills recursion](https://arxiv.org/abs/2503.15860), [Renormalized loop–tree duality](https://arxiv.org/abs/1906.02218)
