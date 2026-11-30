# Color-order nulls and gravity from shared tree observations

The order identities can be derived from the same face sewing that constructs spin-one trees. The key is that collapsing a channel block preserves the momentum increments in a fundamental BCJ sum. Two independent order probes on a shared Markov tree give the scalar overlap matrix. Its physical quotient has a canonical inverse pairing and yields gravity from two gauge readouts. In the six-graviton NMHV benchmark it agrees exactly with a separate graviton recursion. A strictly positive weight for every tree cannot produce the physical overlap's rank with these same probes.

## Cut collapse gives the fundamental order relation

Take a cyclic base order \(\beta=(2,\ldots,n)\) and insert leg \(1\) after a base label \(i\). Denote the resulting partial amplitude by \(A_i\). The insertion after the last label is included in the unweighted sum. Put \(k_i=\sum_{j=2}^i s_{1j}\), so \(k_n=0\). The two relations are

$$
\sum_i A_i=0,\qquad \sum_i k_i A_i=0 .
$$

The first is \(U(1)\) decoupling, and the second is the fundamental Bern–Carrasco–Johansson relation. Consider the residue on any channel, represented by the side \(S\) excluding leg \(1\). Unless \(S\) is a consecutive cyclic block in \(\beta\), every term is regular. Otherwise collapse \(S\) to one leg of momentum \(P_S\). Exactly the insertions outside the interior of \(S\) survive, including the two boundary positions. They run over all insertion positions on the reduced cyclic order. The subtree on \(S\) and the internal polarization sum are common to all terms. Hence the residue of the first combination is a lower-point decoupling sum.

For the weighted combination, crossing an ordinary base leg still changes \(k_i\) by its \(s_{1j}\). Crossing the collapsed block changes it by \(\sum_{j\in S}s_{1j}=2p_1\cdot P_S\). Thus the coefficients are exactly the lower-point BCJ coefficients up to an additive constant that reflects the choice of cyclic starting point. The constant gives the lower decoupling sum. This works also for channels that wrap around the chosen start. At three points the unweighted antisymmetry is the orientation of the cubic tensor, and the BCJ coefficients vanish. The four-point relations follow directly from the Ward-completed four-point polynomial. The executable checks them in the unrestricted symbolic Gram ring.

In the induction all simple channel residues of the combinations vanish, so their denominators cancel. The unweighted residual has degree \(4-n<0\) for \(n\ge5\). The weighted residual is gauge invariant of degree \(6-n\), which is automatically zero for \(n\ge7\). At six points a degree-zero residual can contain only polarization pairings. A Ward substitution changes one such pair to an independent \(x_{ji}=\epsilon_j\cdot p_i\), so that residual vanishes. At five points the residual is linear in one \(x_{ij}\) times two polarization pairings. In the Ward variation for \(i\), terms containing \(x_{ij}\) give \(s_{ij}/2\) times polarization pairings, while terms where \(\epsilon_i\) was in a pairing give two \(x\)'s. These two types are independent in the unrestricted Gram ring. For a fixed \(i\), the \(s_{ij}\) with \(j\ne i\) have just their single row-sum relation, as do the \(x_{ij}\). Therefore the terms originally containing \(x_{ij}\) vanish. Applying this to every \(i\) excludes a five-point contact. This gives the order relations from face sewing and the same power counting, without constructing Jacobi numerators. The conclusion specializes to fixed-dimensional external data. [Local tree construction](geometry-sewing.md) · [Earlier on-shell field-theory proof of the order identities](https://arxiv.org/abs/1004.3417)

## The scalar overlap of two simultaneous probes

Use the shared unordered labeled-tree experiment with its Markov channel weights. Let \(\chi_\alpha(T)\) be the signed cyclic-word observation of an order \(\alpha\) on a tree \(T\), normalized to \(0,\pm1\). The product of two independent word probes conditioned on the same tree gives

$$
M_{\alpha\beta}=\sum_T\frac{\chi_\alpha(T)\chi_\beta(T)}
{\prod_{I\in T}s_I}.
$$

An observation vanishes unless the tree embeds in the prescribed polygon order, and its sign is the orientation from the cubic word comparisons. This is the signed doubly ordered scalar matrix in the convention with propagators \(1/s_I\). The entries do not use gluon or graviton amplitudes. Calculations at signed massless invariants use the rational continuation of the individual face weights. [Cyclic word probes and the shared branching experiment](word-color.md)

Take the \((n-2)!\) orders \((1,\sigma,n)\) as a full color-coordinate basis. The unweighted observation matrix \(V_{\alpha T}=\chi_\alpha(T)\) has full row rank. For each \(\sigma\), choose the cubic half-ladder with nested word \([[\cdots[X_1,X_{\sigma_1}],X_{\sigma_2}],\ldots]\) applied to the final trace pairing. Of its word sequences, there is exactly one with leg \(1\) first. At each word comparison one must append the next letter on the right to keep \(1\) first. Therefore the half-ladders give a diagonal minor with entries \(\pm1\). It follows that any strictly positive weights on all these trees make \(V W V^T\) positive definite of rank \((n-2)!\).

The physical doubly ordered matrix instead has rank \((n-3)!\) at generic massless kinematics. The established scattering-equation representation factors it through \((n-3)!\) simple solutions. KLT orthogonality proves that the mixed-order block with rows \((1,\rho,n-1,n)\) and columns \((1,\tau,n,n-1)\) is invertible. Thus there is no positive reweighting on the same fully supported tree ensemble with the same order probes that gives the physical matrix. The cancellation here uses the physical kinematic specialization. A positive realization with a different worldsheet support, discussed separately, does not satisfy the hypothesis of this obstruction. [KLT orthogonality](https://arxiv.org/abs/1306.6575) · [Double-partial scalar amplitudes and the inverse kernel](https://arxiv.org/abs/1309.0885)

## The inverse pairing needs only measured overlaps

For two vectors \(A=Mx\) and \(\widetilde A=My\) of ordered amplitudes, define

$$
\mathcal B_M(A,\widetilde A)=x^T M y .
$$

The value is independent of the choices of \(x,y\). It is the unique bilinear operation on the image of \(M\) for which \(\mathcal B_M(Me_\alpha,Me_\beta)=M_{\alpha\beta}\). A mixed invertible block \(M_{L,R}\) gives the finite implementation

$$
\mathcal B_M(A,\widetilde A)=\widetilde A_R^{\,T}M_{L,R}^{-1}A_L .
$$

The matrix is measured from two scalar order probes. The vectors are measured or computed from the spin-one local sewing. Thus the evaluation uses neither a supplied momentum-kernel array nor chosen kinematic numerators. The conventional momentum kernel can be tested as a separate check on the measured inverse. In the word convention of the executable the mixed-block inverse compares to the negative of the ordered polynomial product in that check.

For the physical identification, use the established common scattering-equation representation. Let \(U_{\alpha a}\) be the Parke–Taylor section at solution \(a\), and let \(W\) be the diagonal orientation-normalized Jacobian weight. The scalar block has \(M=U W U^T\). A gauge readout is \(A=U W E\), with \(E\) the reduced polarization Pfaffian, in the same orientation and stripped normalization. The mixed bases are invertible by KLT orthogonality. Consequently \(A\) lies in the image and \(\mathcal B_M(A,\widetilde A)=E^T W\widetilde E\), the two-polarization gravity representation. This proof relies on the established scattering-equation normalization and gravity identification. The actual numerical construction does not solve those equations. In four dimensions equal helicities in both copies select the pure external graviton amplitudes. Different tensor-product external states can carry the additional scalar or two-form polarizations of the unprojected double copy. [Cachazo–He–Yuan, scalar, gluon and graviton representations in §§3–4](https://arxiv.org/abs/1309.0885)

## Exact four- through six-point checks

The finite scalar probe is evaluated from labeled branching outcomes. The gauge vectors come from the graph-free invariant-line sewing, then receive the same overall factor as the Parke–Taylor convention. The independent gravity benchmark uses only the two cubic graviton helicity tensors and the ordinary complex graviton factorization recursion. It has no order-overlap matrix. The exact comparisons are:

| Legs | Rank of a positive full-support tree overlap | Rank of the physical overlap | Reduced graviton amplitude |
|---:|---:|---:|---:|
| 4 | 2 | 1 | \(2816/3\) |
| 5 | 6 | 2 | \(-18944\) |
| 6 | 24 | 6 | \(530964829515887211860286797/330871255835457211875\) |

The six-point external helicities alternate between minus and plus. The full gauge vector has the same span rank as the physical scalar overlap. The independent test also matches the fundamental weighted and unweighted order relations at each multiplicity. [Executable order overlaps and gravity benchmark](geometry_sewing_klt.py) · [Independent graviton recursion](https://arxiv.org/abs/hep-th/0702032)
