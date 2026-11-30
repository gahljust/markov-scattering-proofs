# A finite Markov trace for the one-loop halohedron

For the massless planar cubic biadjoint scalar with the same cyclic order on both colors, a single append-and-erase rule gives the **one-loop integrand for every external multiplicity \(n\ge3\)**. On positive abstract kinematics its return time gives the canonical form of the halohedron. With the usual external-state and propagator prescription, selected returns give the physical integrand at fixed loop momentum. At four points the seven surviving terms include the two internal bubbles with their double poles.

The one-loop geometry, its vertices and its relation to scalar diagrams are established results. The construction below realizes that geometry as an affine section of finite stochastic matrices and reads its canonical function from those same matrices. It extends the [tree-level ABHY trace](conjecture-7.md). The halohedron is the one-loop counterpart of the tree associahedron. Related work has already expressed loop scattering through stochastic sampling. Here the identities follow from exact return equations. [Devadoss, Heath and Vipismakul](https://arxiv.org/abs/1002.1676) · [Salvatori on the halohedron](https://arxiv.org/abs/1806.01842) · [Salvatori on all-loop sampling](https://link.springer.com/article/10.1007/JHEP02%282026%29196)

## Positive geometry in the space of chains

Take a connected simple graph on \(n\) sites. A *tube* is a nonempty connected set of sites, including the full set \(V\). Give every nonsingleton tube \(T\) a weight \(c_T>0\), and put \(c_{\{i\}}=0\). For any set \(S\) let

$$
d(S)=\sum_{T\subseteq S}c_T,\quad
w_i>d(V),\quad W=\sum_i w_i,\quad y_i=w_i-x_i .
$$

The proposed polytope has one square facet \(X_i=x_i\ge0\) per site and one round facet \(R_T=\sum_{i\in T}y_i-d(T)\ge0\) per tube. The widths are a sufficient choice for this realization. The singleton constraints bound each \(y_i\) between zero and \(w_i\), and taking \(d(V)<y_i<w_i\) gives an interior point.

Use one random draw with the following possible outcomes. A square at site \(i\) has probability \(x_i/W\). Each mandatory token \(T\) has probability \(c_T/W\) and must land at a site in \(T\). Free tokens may land anywhere. The combined site marginal for mandatory and free tokens at \(i\) is \(y_i/W\). Such an allocation exists throughout the polytope. The fractional matching criterion is \(y(S)\ge d(S)\) for every \(S\). Both sides add over the connected components of \(S\), giving exactly the stated constraints. The residual total mass is free.

The states of the Markov chain are ordered lists of distinct sites marked round or square. At each step draw a uniformly random signed site from the \(2n\) possibilities. Append it if its site is absent. If it matches the final letter, make an independent token draw. This erases the letter if a square token lands on a square-marked site, a free token lands on a round-marked site, or a mandatory token lands on a round-marked site and its eligible set extends outside the round sites. Otherwise the list stays put. With round sites \(P\), square sites \(B\), and connected components \(\operatorname{cc}(P)\), the erasure gate has probability \(D(P,B)/W\), where

$$
D(P,B)=\sum_{J\in\operatorname{cc}(P)}R_J+\sum_{i\in B}X_i.
$$

Indeed, mandatory tokens with their entire scope in \(P\) have total mass \(d(P)/W\). This argument works for any allocation with the required marginals. An append edge has probability \(1/(2n)\), and its reverse has probability \(D/(2nW)\). Extend these entries affinely in \(x\) outside the feasible set and define the holding entries by row sums. A negative \(X_i\) or \(R_T\) makes the reverse edge for the corresponding all-square singleton or all-round tube negative. On the feasible set the token experiment makes every row stochastic. The singleton square entries recover \(x\). Thus the matrix plane cuts the full stochastic polytope out in exactly this bounded \(n\)-dimensional shape.

## Vertices and the measured return

Two round tubes on a vertex must be nested or disjoint and nonadjacent. For conflicting tubes \(A,B\), their union is connected and its strictly positive token makes \(d(A\cup B)+d(A\cap B)>d(A)+d(B)\). Adding the two proposed facet equalities violates the inequalities for union and intersection. A square at \(i\) excludes any round tube containing \(i\), since \(y_i=w_i>d(V)\).

For any set of squares, decompose its complement into connected components. On each component take the entire tube, choose one pivot site to delete, and repeat on the resulting components. This produces the maximal compatible tube families. To see exhaustiveness, any missing maximal tube disjoint from all squares can be added if it is a component of their complement. The proper maximal sub-tubes of each included tube are nonadjacent, so they leave at least one pivot uncovered. Choosing an uncovered pivot extends the family recursively. Thus every compatible family extends to one of the displayed families.

Each such family gives a vertex. Set \(y_i=w_i\) for the squares. Assign every token confined to their complement to the pivot of the smallest family tube containing that token and set \(y_i\) on the complement to its allocated total. Connectivity forces each token to contain its assigned pivot. The prescribed tubes are saturated. A smaller, unprescribed connected set \(S\) contains the pivot of its minimal family tube \(J\), and receives the strictly positive \(c_J\) from outside \(S\). Every tube touching a square is strict by the width bound. The \(n\) facet normals are triangular with unit diagonal, up to row order and signs, by successively removing the descendants of each pivot. Hence every such point is simple and has absolute determinant one. This realizes the square and round tubing description of the graph cubeahedron. In cube coordinates the coefficient of its canonical form is the sum over vertices of the reciprocal products of their incident facets, by the simple-polytope vertex formula. [Graph cubeahedra](https://arxiv.org/abs/1002.1676) · [Canonical-form vertex expansion as used for the halohedron](https://arxiv.org/abs/1806.01842)

Record only visits to the empty list and to completed lists. Let \(\tau^+\) be the first positive return to empty, counting **recorded** steps. In the interior, detailed balance on the tree of lists gives the ratio \(W/D\) of each child's stationary weight to its parent's. Restriction of the stationary distribution to the recorded states then gives

$$
\frac{\mathbb E_{\varnothing}\tau^+-1}{W^n}
=\sum_{\text{completed words}}\ \prod_{k=1}^n D(P_k,B_k)^{-1}.
$$

Grouping histories by their last letter, their scaled sum \(F(P,B)\) obeys \(D(P,B)F(P,B)=\sum_{i\in P}F(P-i,B)+\sum_{j\in B}F(P,B-j)\), with \(F(\varnothing,\varnothing)=1\). Induction factors this into \(\prod_{i\in B}X_i^{-1}\) and independent round components, since deleting a site changes only its own component and their costs add to \(D\). For a connected set \(J\) the remaining recursion is

$$
F(J)=\frac1{R_J}\sum_{i\in J}\prod_{J'\in\operatorname{cc}(J-i)}F(J').
$$

This is precisely the pivot recursion above. It generates each vertex term with coefficient one. Equivalently, if one fixes a particular vertex, the orders producing it are interleavings of its constituent branches. The same deletion proof restricted to their root pivots gives the reciprocal of that vertex's facet product. This last observation also permits recording only selected vertices.

## Closing the line into a physical loop

Use the cycle graph on the \(n\) gaps of a fixed cyclic ordering. Its cubeahedron is the halohedron. The square at gap \(i\) maps to \(L_i=q_i^2\), where \(q_j-q_i\) is the sum of external momenta between the two gaps, with a common choice of loop momentum. A proper run of round gaps \(a,\ldots,b-1\) maps to the tree propagator \(s_{a\ldots b}=(p_a+\cdots+p_b)^2\). The full round tube is the abstract UV facet. A run of \(k\) gaps represents \(k+1\) legs.

Retain only the empty list and completed lists in which every round run has length at most \(n-3\). This local condition implements the published reduction that discards tadpoles and massless external bubbles. The remaining square gaps partition the labeled legs into consecutive blocks around a ring. The pivot recursion constructs one ordered binary tree on each block. Conversely, cutting any reduced planar cubic loop graph at its branch attachments recovers these gaps and trees uniquely. There is no choice of the first loop corner in the count. Internal two-edge bubbles retain both complementary branch propagators, which coincide after momentum conservation and therefore yield a squared pole. [One-loop diagram derivation and momentum convention](loop-graphs.md) · [Physical reduction from the halohedron](https://arxiv.org/abs/1806.01842)

The affine polytope uses abstract positive coordinates. For real physical kinematics away from poles, substitute the propagators into the vertex function, treating them as independent during the substitution. To realize its signed value with genuine transition probabilities, replace each facet by its magnitude **before** summing the component costs. Use any \(W\) bounding every resulting \(D\), for example the sum of all facet magnitudes. Assign the discarded round facets arbitrary strictly positive magnitudes. When a square is appended, record the sign of its \(L_i\). When a round site is appended, record the sign of the propagator for its newly joined component. The product of the signs depends only on the terminal vertex. Applying the restricted interleaving identity to the magnitudes gives

$$
I_n(\ell)=W^{-n}\left(\mathbb E_{\varnothing}\tau^+_{\text{positive}}
                      -\mathbb E_{\varnothing}\tau^+_{\text{negative}}\right).
$$

The two observers each keep empty and the physical terminal states of the indicated sign. This prescription defines the rational integrand away from its poles. Integration over \(\ell\), boundary values at poles and regularization require further input. A separate countable-chain construction performs the integration for the equal-mass bubble. [Integrated bubble and physical threshold](bubble-return.md)

## Independent checks and factorization

| External legs | Abstract vertices | Physical one-loop terms | Nonadjacent double cuts checked |
|---:|---:|---:|---:|
| 3 | 16 | 1 | 0 |
| 4 | 55 | 7 | 2 |
| 5 | 196 | 31 | 5 |
| 6 | 714 | 126 | 9 |
| 7 | 2,640 | 498 | 14 |
| 8 | 9,867 | 1,947 | 20 |

For two nonadjacent gap propagators, the coefficient of \(1/(L_iL_j)\) factorizes into the ordered tree amplitudes on the two arcs, with the cut momenta supplying two extra legs on each side. Cutting opens the ring into two independent planar trees. Gluing any such pair gives an allowed loop because each arc contains at least two original legs. This proves the cut identity for every \(n\). The check evaluated all 50 nonadjacent double cuts through eight legs against a separate tree recursion with distinguishable channel values. At each multiplicity it also evaluated the signed return expression against the graph sum at conserving real external momenta.

For \(n=3,4\) all vertices and normals were obtained a second way by intersecting halfspaces. Corresponding tests on a three-site path and four-site star check the noncyclic theorem. A direct trace of the three-site matrices and independent elimination on the 633-state four-site parent reproduce the return formula. At a conserving real four-particle point with both signs of tree propagator the latter gives \(3764837/8609239317656250000\), in agreement with the independent box, triangle and bubble sum. The graph comparison also locates a reversed difference in the published four-point expression relative to its own preceding equation. [Derivation of the sign discrepancy](loop-graphs.md#four-point-check) · [Published equations 4.10–4.11](https://arxiv.org/pdf/1806.01842#page=15)

The assumed cyclic ordering, the scalar propagators and the prescription for external massless states are physical inputs. The chain determines the terms, multiplicities and cut factorization once those inputs are fixed. This proves an existence result in the scattering-amplitude part of Conjecture 7. Selecting the dynamics of actual observers and extending to general QFT remain open. The return construction also grows rapidly in number of states. [White paper, Table 1](https://traceinstitute.org/papers/Trace-Whitepaper.pdf#page=8) · [Implementation](halo_trace.py) · [Exact checks](check_halo_trace.py)
