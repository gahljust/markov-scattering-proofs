# Sewing spin-one scattering amplitudes on channel faces

In universal massless kinematic space, the pairwise intersections of channel faces are enough to decide whether their boundary data extend to a global tree amplitude. This holds at every multiplicity \(n\ge5\), including the full set of nonplanar channels. For massless spin one, the cubic on-shell tensor and the Ward identity fix the four-point seed. Higher amplitudes then follow from local face contractions and dimensional power counting. The construction evaluates a six-gluon non-MHV amplitude and a fully color-dressed amplitude using only the face data. An independent calculation evaluates the same amplitudes with ordinary vertices.

The new input here is the exact extension criterion for the linear channel arrangement, with a finite invariant-space evaluation algorithm and a Markov realization of the positive channel charts. Related graph-free recursive characterizations and on-shell recursions are established results. Nützi and Reiterer use sheaves on the four-dimensional complex momenta variety and establish existence using minimal model brackets. Schuster and Toro propagate complex factorization from the four-point test using BCFW. The present argument proves existence directly on the unrestricted Gram invariants by elementary polynomial division. [Nützi–Reiterer, Theorems 10.11 and 10.16](https://arxiv.org/abs/1812.06454) · [Schuster–Toro](https://arxiv.org/abs/0811.3207) · [Britto–Cachazo–Feng–Witten](https://arxiv.org/abs/hep-th/0501052)

## The channel arrangement and its extension test

Let \(s_{ij}=2p_i\cdot p_j\) and let \(H_I\) denote the hyperplane \(s_I=0\) for a split \(I\mid I^c\) with both sides of size at least two. Fix leg \(n\) outside the chosen side \(I\). The independent Mandelstam variables can be taken to be the \(s_{ij}\) for \(i,j<n\), subject to the single relation

$$
\sum_{i<j<n}s_{ij}=0,\qquad s_I=\sum_{\{i,j\}\subset I}s_{ij}.
$$

This is the universal kinematic space, before imposing a low-dimensional Gram determinant. To describe vector amplitudes, adjoin the variables \(x_{ia}=\epsilon_i\cdot p_a\) and \(y_{ij}=\epsilon_i\cdot\epsilon_j\) with the linear constraints \(x_{ii}=0\) and \(\sum_a x_{ia}=0\). The resulting covariant ring is a polynomial ring after solving the displayed linear constraints. It describes parity-even contractions for generic complex vectors in dimension at least \(2n-1\). In a formal expression the dimension can stay arbitrary. Tree identity on this open formal domain implies the corresponding rational identity after specializing to four-dimensional data wherever the physical pole denominators are finite. [ABHY, universal kinematic space in §2.1](https://arxiv.org/abs/1711.09102)

**Channel arrangement lemma.** For \(n\ge5\), the normals to any three distinct \(H_I\) are linearly independent. At \(n=4\) the three full channels lie in one pencil \(s+t+u=0\).

To prove the lemma, represent the normal by the incidence vector of the complete graph on \(I\), modulo the all-ones vector on all pairs of the first \(n-1\) labels. Two distinct proper nonempty cliques with at least two vertices give nonproportional normals. For a pair proportionality, their union would either miss an edge, forcing identical supports, or cover all edges. Covering all edges with two proper cliques is impossible since either they are nested or there is an uncovered edge between vertices in their respective differences.

Suppose three clique normals are dependent. Denote the nonzero coefficients by \(a,b,c\) and the constant value of their weighted sum on every full pair by \(e\). If their union misses an edge, then \(e=0\). Every covered edge must belong to at least two cliques. A vertex in exactly one clique has an edge unique to that clique and is therefore excluded. Two vertices in different two-clique membership types would also give a uniquely covered edge. With at most one such membership type, two of the cliques coincide.

If their union covers every edge, then a vertex in exactly one clique would force that clique to contain all vertices, contrary to its being proper. All vertices belong to at least two cliques. Properness of all three cliques requires all three two-clique membership types, and the edges between these types give \(a=b=c=e\). As \(n-1\ge4\), there must be an edge between vertices sharing at least two memberships. Its weighted value is then \(2e\) or \(3e\), which contradicts that all coefficients equal the nonzero \(e\). The case \(n-1=3\) gives the stated four-point pencil.

**Extension criterion.** Consider any finite set of nonproportional linear forms \(l_i\) in a polynomial ring over a field, with \(D=\prod_i l_i\). An amplitude with only the allowed simple divisor poles can be written \(N/D\). On \(H_i=\{l_i=0\}\), let \(R_i\) be its required residue, normalized as \(\lim_{l_i\to0}l_i A\). Suppose \(g_i=(D/l_i)R_i\) is polynomial on \(H_i\). If any three normals are independent, such an amplitude exists exactly when

$$
g_i=g_j\pmod{(l_i,l_j)} \qquad\text{on every pair of faces.}
$$

The extension is unique modulo a polynomial contact term. Homogeneous data have a homogeneous extension of the same degree for \(N\), and all statements hold component by component for a fixed vector or color tensor.

For the proof, lift \(g_1\) to \(N_1\). After matching the first \(k\) faces, seek \(N_{k+1}=N_k+(l_1\cdots l_k)h\). On \(H_{k+1}\), pairwise agreement says \(g_{k+1}-N_k\) is divisible by each restricted \(l_i\), \(i\le k\). These are nonproportional linear primes because there are no three normals in a pencil. Their product divides the difference in the polynomial ring of the new face. Its quotient lifts to the required \(h\). Homogeneous lifts and divisions preserve the grading. Two solutions differ by a numerator divisible by every \(l_i\), and hence by \(D\).

The test is sharp for unrestricted polynomial boundary data. If a face is in a pencil with two others, put zero data on every other face and prescribe on this face the product of all **distinct** restricted linear factors. Every pair still agrees. A global polynomial would be divisible by the product of all other \(l_i\), whose restriction has a repeated factor. For the simplest pencil \(x,y,x+y\), zero data on \(x=0,y=0\) and \(x\) on \(x+y=0\) already give an obstruction. The extension criterion concerns the universal arrangement. After a dimension-specific Gram constraint or other specialization the face ideals can change, so the proof is applied before such a restriction.

## Which local spin data are required

Assign degree two to \(s\), degree one to \(x\), and degree zero to \(y\). These are momentum degrees with the polarization vectors held dimensionless. We require a parity-even expression multilinear in the \(n\) polarizations and homogeneous of momentum degree \(4-n\), after removing the coupling. We assume one massless spin-one multiplet with a nondegenerate invariant internal metric. The physical Ward substitution \(\delta_i\) replaces \(\epsilon_i\) by \(p_i\) in a multilinear expression.

At three points all \(s_{ij}\) vanish. There are three independent monomials of degree one, one for each polarization pairing with the remaining polarization dotted into momentum. Transversality and conservation give the displayed cyclic momentum differences as representatives. A Ward substitution gives equal coefficients. Thus the kinematic tensor is fixed up to one scale and is antisymmetric under interchange of legs,

$$
V(1,2,3)=y_{12}(p_1-p_2)\cdot\epsilon_3
        +y_{23}(p_2-p_3)\cdot\epsilon_1
        +y_{31}(p_3-p_1)\cdot\epsilon_2.
$$

The full amplitude has an antisymmetric cubic color coefficient. A measured invariant metric and elementary bracket, such as the word-order protocol, supply this coefficient. For an open vertex with the other two legs on shell define

$$
J_{ij}=y_{ij}(p_i-p_j)+2x_{ij}\epsilon_j-2x_{ji}\epsilon_i.
$$

It satisfies \(J_{ij}\cdot(p_i+p_j)=0\) even off the channel face. Using it to lift the three-particle cuts gives a four-particle pole expression

$$
c_s\frac{J_{12}\cdot J_{34}}{s}
+c_t\frac{J_{23}\cdot J_{41}}{t}
+c_u\frac{J_{13}\cdot J_{24}}{u}.
$$

Here \(c_s,c_t,c_u\) are the contractions in the indicated oriented pairings. A contact term can contain only \(y_{12}y_{34},y_{13}y_{24},y_{14}y_{23}\) at this degree. In \(\delta_1\) of the pole expression the coefficient of \(y_{34}\) is

$$
(c_s-2c_t)x_{23}+(-c_s+2c_u)x_{24}.
$$

Cancellation with a contact term proportional to \(x_{21}y_{34}\) requires \(c_s=c_t+c_u\), exactly the Jacobi identity in these orientations. For this relation the unique four-point term is

$$
(c_s-2c_t)y_{12}y_{34}+(c_s+c_t)y_{13}y_{24}-(c_s+c_u)y_{14}y_{23}.
$$

It cancels all four Ward variations. One may verify each directly, or express the four-point result as \(c_s A(1,2,3,4)+c_u A(1,3,2,4)\). For \(A(1,2,3,4)\) take \(c_s=c_t=1,c_u=0\). Its cyclic symmetry makes the first Ward check sufficient. This argument characterizes Ward-consistent sewing of the three cuts. A four-point rational interpolation without the Ward requirement is weaker. [Stochastic word bracket](word-color.md) · [Benincasa–Cachazo on the four-particle test](https://arxiv.org/abs/0705.4305)

## Sewing all higher multiplicities

On \(H_I\), give the two sides opposite extra momenta \(P_I,-P_I\). The two subamplitudes are linear in their shared external polarization, hence define currents in \(P_I^\perp/\langle P_I\rangle\). A polynomial lift of a numerator to unconstrained polarizations changes its open current by a multiple of \(P_I\). Each current is transverse by the lower-point Ward identity. Pairing the representatives with the Lorentz metric is therefore independent of both lifts and equals the physical transverse polarization sum. Contract the shared color with its measured metric as well. This gives the proposed \(R_I\) without a choice of reference vector or off-shell vertex.

Every lower-point pole pulls back to an allowed split compatible with \(I\). Thus \(g_I=(D/s_I)R_I\) is polynomial on the face. For an incompatible pair \(I,J\), neither residue has a pole on the other face. Both \(g_I\) and \(g_J\) consequently restrict to zero there. For compatible \(I,J\), the two iterated residues contract the same three lower-point amplitudes with the same two physical state sums. The contractions commute. Multiplying by the common remaining factors of \(D\) gives \(g_I=g_J\) on the intersection. The independence of the third normals ensures that no other allowed denominator vanishes identically on that intersection. The extension criterion now gives the unique amplitude of degree \(4-n<0\).

There is a Ward check in the induction. The residue of every \(\delta_i A_n\) vanishes because the lower-point factor containing leg \(i\) is gauge invariant. Therefore \(\delta_i A_n=C_i\) is polynomial of momentum degree \(5-n\). For \(n\ge6\) this degree is negative, giving zero. For \(n=5\) a possible \(C_i\) is a sum of products of two \(y\)'s, using exactly the four remaining polarizations. For \(j\ne i\), the commuting substitutions give \(\delta_j C_i=\delta_i C_j\). The left side is linear in the variables \(x_{k j}\) for \(k\notin\{i,j\}\), and the right side is linear in \(x_{k i}\) for the same \(k\). For each such \(k\), the two variables are independent after \(x_{kk}=0\) and \(\sum_a x_{ka}=0\). Their coefficients contain only \(y\)'s on the other polarizations, so both sides must vanish. Substituting any one polarization with its momentum is injective on momentum-degree-zero multilinear polynomials in the \(y\)'s, by that same independence of the \(x\)'s. Hence \(C_i=0\) also at five points. This closes the recursion.

Permutation covariance in the color-dressed case and cyclic covariance in the ordered case follow by uniqueness applied to relabeled face data. Comparing with the tree amplitudes of pure Yang–Mills identifies the resulting expression. Their cut products, grading and three-point normalization are the same, and the four-point Ward contact is unique. The comparison establishes the physical identification while the construction itself uses only the three-point data, the Ward identity and the channel face arrangement. [Arkani-Hamed–Rodina–Trnka on locality, power counting and gauge invariance](https://arxiv.org/abs/1612.02797) · [ABHY, projective scattering forms in §9](https://arxiv.org/abs/1711.09102)

## Exact evaluation and positive charts

Let a generic affine line \(s(z)=s+z v\) vary only the independent Mandelstam variables. The \(x,y\) variables stay fixed. Each allowed face is reached at \(z_I=-s_I(s)/s_I(v)\). At a point off the faces, the nonzero slopes and distinct roots require avoiding only finitely many hyperplanes for \(v\). If the number of allowed channels is \(M\), the numerator degree in \(s\) is at most \(M+\lfloor(4-n)/2\rfloor\). Thus the line value decays at infinity when \(n\ge5\). Taking its ordinary one-variable partial fractions gives the full evaluation

$$
A_n(s,x,y)=\sum_I\frac{R_I(s+z_Iv,x,y)}{s_I(s)}.
$$

In each subamplitude the open polarization can be evaluated by probing its independent dot products with the inherited momentum and polarization slots. The known linear relation with the channel momentum fixes the remaining dot product. The resulting coefficients give both currents as linear combinations of known vectors, so their contraction needs only the shifted Gram table. The line shifts need never be realized as spinor shifts in a fixed four-dimensional space. The final rational expression can still be evaluated on four-dimensional momenta, including non-MHV data. The implementation permits exact rational shifts and cancels their dependence by equality of the global solution. [Executable face-only sewing](geometry_sewing.py)

Each positive normal coordinate can be represented by a two-state Markov face. Choose a common scale \(L>\max(1,s_I)\) on a bounded positive collar, with \(0\to1\) probability \(1/L\) and \(1\to0\) probability \(s_I/L\), and holds on the diagonal. Its stationary ratio is exactly \(1/s_I\). The return transition vanishes on the face and \(s_I\) fixes the leading residue normalization. Products of these affine charts are ordinary separately marked stochastic kernels. At a planar positive kinematic point the same slacks are the actual facets of the existing Markov associahedron. The positive-chart observations supply the scalar channel denominators. The signed observations supply the polarization contractions, and the marked face restrictions choose their lower-multiplicity inputs. The full color-dressed universal arrangement requires local positive charts and rational sewing since simultaneous positivity of every massless pair invariant would contradict the momentum sum. Shifted evaluations beyond a collar use the rational continuation. The input also includes the massless spacetime inner product and the internal polarization and color metrics. [Markov associahedron](shared-associahedron.md)

In the stripped cubic convention the ordered five-gluon benchmark is \(-2\). The alternating six-gluon helicity benchmark is \(-250274047/108258150\). Its full \(SU(2)\) color-dressed value at color labels \((0,1,0,1,2,2)\) is \(123299902690821149/168516316834866000\). Both sewing directions agree exactly with the vertex-tree evaluator. Replacing an external polarization by its null momentum gives zero. At five points the result also agrees with the independent Parke–Taylor formula after the repository's overall partial-amplitude factor of two. [Berends–Giele, independent vertex recursion](https://doi.org/10.1016/0550-3213(88)90442-7) · [Checked kinematics and comparisons](geometry_sewing.py)

The degree bound is necessary for selection by these cuts. For example a higher-derivative contact term built from four linearized field strengths is gauge invariant and has zero residues on every four-point channel. Its normalization must be supplied independently. Different spin, masses, loop branch cuts and low-dimensional intrinsic face ideals require separate treatment.
