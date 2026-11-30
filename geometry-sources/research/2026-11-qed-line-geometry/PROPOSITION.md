# PROPOSITION: all-n proofs for the matter-line rule (C1, C3, C4, C5, and a Schwinger corollary)

Study `2026-11-qed-line-geometry`. Companion to `BRIEF.md`; notation and claim numbers are the BRIEF's.
No novelty is claimed: everything below is an assembly of standard facts (second-order/Feynman-Schwinger
treatment of the Dirac propagator, Edmonds' greedy theorem and generalized permutohedra, zonotopes,
canonical forms of polytopes, Schwinger parametrization, abelian Ward identities).
Steps that rest on a cited result are tagged **[F1]..[F5]**; the list is at the end (section 7).
Exact checks are in section 8; their scripts and recorded outputs are archived in `proof-checks/` (re-created at close-out after the
independent review noted the originals were scratch files).

---------------------------------------------------------------------------------------------------

## 0. Corrections to the BRIEF

1. **C1 needs the region c_ij < 0, which is not the physical-emission region.** For two real outgoing
   photons k_i.k_j >= 0, so c_ij >= 0. For n = 2 the set {a_1 + a_2 = -c_12, a_1 >= 0, a_2 >= 0} is
   *empty* when c_12 > 0 (and for c_12 = 0 it is a point). So C1 is a statement about the rational
   function in the region where the polytope exists; at physical kinematics the function is used by
   analytic continuation (Feynman +i0), not as a literal polytope. The hypothesis p^2 = m^2 is also genuinely
   needed for the statement as written (with p^2 != m^2 the facet inequalities are a(S) >= z(S) - (p^2-m^2)
   and I do not claim the face lattice). Everything else in C1 is proved as stated (section 1).
2. **C3 holds under exactly one on-shell condition: p^2 = m^2.** Not used: p'^2 = m^2, k_i^2 = 0,
   e_i.k_i = 0 (confirms the BRIEF's "only p^2 = m^2"). It fails for p^2 != m^2 (checked exactly, n = 2).
   The scalar statement is not a theorem about a nontrivial identity: the scalar kernel *is* the scalar-QED
   diagram sum by construction (section 2.4), with no on-shell condition at all.
3. **C5 is stronger than stated, and needs weaker hypotheses.** For p^2 = m^2 and p'^2 = m^2 (that is
   X_{[n]} = 0) one has K_n |_{e_i := k_i} = 0 *as a matrix, without* right-multiplication by (p-slash + m);
   no photon on-shell condition (k_j^2 = 0, e_j.k_j = 0) is needed, k_j and the other e_j are arbitrary.
   This follows from an exact off-shell identity (Lemma W, section 4):
   K_S |_{e_i = k_i} = - X_S K_{S\i} / X~_{S\i}. It holds for the scalar kernel too.
4. **C4: the factorization is exact and needs no on-shell condition** (section 3.1); the *uniqueness*
   statement is true only inside an explicitly stated ansatz class (poles only at the X_T, simple;
   homogeneous of degree 2-n in (p, k, m); multilinear in the e_i). Leaves (n = 1) are inputs, not derived.
   For n >= 3 no further hypothesis is needed. For n = 2 the constant (contact) term is fixed by the Ward
   identity once Lorentz covariance is imposed (parity and Bose symmetry are *not* needed). Without the
   degree hypothesis (e.g. allowing dimensionful gauge-invariant contact operators) uniqueness fails.
   The matrix form of the residue (the oracle's first-order product) additionally needs p^2 = m^2 and X_S = 0.
5. BRIEF statements confirmed as written: the leaf identity and V(P) (section 2), W_ij = -2 e_i.e_j,
   the Schwinger exponent E = -sum a_i tau_i - sum c_ij max(tau_i,tau_j) with the orientation of section 5
   (the sign conventions there are consistent as written).

---------------------------------------------------------------------------------------------------

## 0.1 Notation used throughout

Metric (+,-,-,-). For a vector v, `v̸ = v_mu gamma^mu`; only {gamma^mu, gamma^nu} = 2 g^{mu nu} is used, so all
algebra is representation independent, and e_i, k_i, p may be complex. [n] = {1..n}. For S subset [n]:
k_S, P_S = p - k_S, X_S = P_S^2 - m^2. X~_empty = 1 and X~_T = X_T for T != empty (as in the BRIEF).
Writing delta0 = p^2 - m^2 = X_empty:

    X_S = delta0 + a(S) + c(S),     a(S) = sum_{i in S} a_i,   c(S) = sum_{i<j in S} c_ij,
    a_i = k_i^2 - 2 p.k_i,          c_ij = 2 k_i.k_j.

(Proof: k_S^2 = sum k_i^2 + sum_{i<j} c_ij.) Consequently, for T disjoint from S and a'_j := k_j^2 - 2 P_S.k_j
= a_j + sum_{i in S} c_ij,

    X_{S u T} = X_S + a'(T) + c(T).                                                           (0.1)

The kernel K_S(p) for any start momentum p and any S is defined by the BRIEF's recursion; all its terms are
products of weights over products of X_T's. Expanding the recursion (induction on |S|):

**Expansion E.** K_S(p) = sum over *ordered set partitions* beta = (B_1, ..., B_s) of S with |B_u| in {1,2}
of

    w(B_s; P_{T_{s-1}}) ... w(B_2; P_{T_1}) w(B_1; p)  /  prod_{u=1}^{s-1} X_{T_u},     T_u = B_1 u ... u B_u,

where w({i}; P) = V_i(P), w({i,j}; P) = W_ij (later blocks multiply on the left). Each denominator X_{T_u}
has T_u nonempty and proper in S, and the T_u are distinct, so every term has only *simple* factors.
(The factor for the empty prefix is X~_empty = 1: this is why no 1/X_empty appears.)

---------------------------------------------------------------------------------------------------

## 1. P1 (C1): the geometry

**Setting.** p^2 = m^2 (delta0 = 0), c_ij < 0 for all i<j. Put w_ij := -c_ij > 0 and

    z(S) = sum_{i<j in S} w_ij = -c(S).

Then X_S = a(S) - z(S), and on X_{[n]} = 0 (the hyperplane A: a([n]) = z([n]))

    P_n = { a in A : a(S) >= z(S) for all empty != S != [n] }.

**Lemma 1.1 (strict supermodularity).** For all S, T: z(S u T) + z(S n T) - z(S) - z(T) =
sum_{i in S\T, j in T\S} w_ij. In particular it is > 0 iff S\T and T\S are both nonempty.
*Proof.* Count each pair {i,j} on both sides: pairs inside S n T cancel (1+1-1-1), pairs inside S (or T)
but not in S n T cancel (1-1), and only "cross" pairs i in S\T, j in T\S contribute, once, from z(S u T). []

(So P_n is the base polytope of the strictly supermodular z, i.e. a generalized permutohedron in the sense of
Postnikov [F2]; by Edmonds' greedy theorem [F2] its vertices are the greedy points. To keep the proof
checkable I prove what is needed directly.)

**Proposition 1.2 (vertices, facets, face lattice).** Let n >= 1.

(i) For an ordering sigma (sigma(1) first), S_r = {sigma(1..r)}, define v^sigma by
    v^sigma_{sigma(r)} = z(S_r) - z(S_{r-1}) = sum_{s<r} w_{sigma(s) sigma(r)}.
Then v^sigma in P_n, a(S) = z(S) holds at v^sigma iff S is some S_r (r = 0..n), and the v^sigma are
pairwise distinct.

(ii) P_n is bounded of dimension n-1; its vertices are exactly the n! points v^sigma.

(iii) Each vertex lies on exactly n-1 of the hyperplanes {a(S) = z(S)}, with linearly independent
normals; the facets are exactly F_S = P_n n {a(S) = z(S)}, one for each of the 2^n - 2 nonempty proper S.
So P_n is simple with f-vector (n!, ..., 2^n - 2), and vertex sigma lies on F_S iff S is an initial segment
of sigma.

(iv) The face lattice of P_n equals that of the permutohedron [F2].

*Proof.* (i) Feasibility: a(S_r) = z(S_r) by telescoping, so a([n]) = z([n]). For any S,
a(S) = sum_{r: sigma(r) in S} sum_{s<r} w_{sigma(s)sigma(r)} >= sum_{r: sigma(r) in S} sum_{s<r, sigma(s) in S}
w_{sigma(s)sigma(r)} = z(S), because all w > 0 and the right side drops the terms with sigma(s) not in S.
Equality holds iff, for every sigma(r) in S, every sigma(s) with s<r is in S (all w > 0), i.e. iff S is an
initial segment of sigma. The tight sets of v^sigma determine the chain S_1 < ... < S_{n-1}, hence sigma.

(ii) Boundedness: a_i = a({i}) >= z({i}) = 0, and a_i = z([n]) - a([n]\i) <= z([n]) - z([n]\i).
Minimization: let w in R^n and sigma with w_{sigma(1)} >= ... >= w_{sigma(n)}. With A_r = a(S_r),
Abel summation gives w.a = sum_{r<n} A_r (w_{sigma(r)} - w_{sigma(r+1)}) + w_{sigma(n)} z([n]). All
coefficients are >= 0 and A_r >= z(S_r), so min_{P_n} w.a = w.v^sigma; if the w_i are distinct all
coefficients are > 0 and the minimizer is unique (A_r = z(S_r) for all r forces a = v^sigma).
Every vertex of a polytope is the unique minimizer of a linear functional, and the set of such functionals is
open and nonempty [F1]; it contains a vector with distinct entries; hence every vertex is some v^sigma.
Each v^sigma is a vertex (unique minimizer for distinct-entry w). By (i) there are n! of them.
Dimension: if sigma' differs from sigma by swapping adjacent sigma(r) = i, sigma(r+1) = j, then
v^{sigma'} - v^sigma = w_ij (e_i - e_j). Every pair (i,j) occurs, and these span {x : sum x = 0}, so
dim aff P_n = n-1.

(iii) Normals of the n-1 tight constraints at v^sigma are the indicators 1_{S_1},...,1_{S_{n-1}}; together
with 1_{[n]} (the equation of A) they are triangular, hence independent, so the n-1 tight constraints are
independent on A. Each constraint a(S) >= z(S) defines a face containing v^sigma for some sigma (take any
sigma starting with S), and the product description in Prop. 1.3 shows it has dimension n-2, hence is
a facet. Distinct S give distinct faces: for S != S' choose sigma with S as a prefix and S' not
(possible: if S' is a proper subset of S order S starting outside S'; otherwise swap the roles of S and S').
A facet-defining inequality of a polytope given in the form (all inequalities) must be among them, so there
are no further facets.

(iv) Faces of a polytope are determined by vertex-facet incidences [F1]. Here vertex sigma lies on F_S iff
S is an initial segment of sigma, which is the incidence of the permutohedron [F2]. []

**Proposition 1.3 (facet product structure).** For empty != S != [n] define, for the variables
a_S = (a_i)_{i in S} and a'_{S^c} = (a'_j)_{j in S^c} with a'_j = a_j + sum_{i in S} c_ij = a_j - sum_{i in S} w_ij,
    F_S = { a in P_n : a(S) = z(S) } = P_{|S|}(a_S; c|_S) x P_{n-|S|}(a'; c|_{S^c}),
with the same recipe (c restricted, polytope of the same type) in each factor; the map a -> (a_S, a') is
a lattice isomorphism of the hyperplane pieces.

*Proof.* Let a in A with a(S) = z(S). (1) For T subset S the constraints a(T) >= z(T) are exactly those of
P(a_S). (2) For T subset S^c: a(S u T) >= z(S u T) and a(S) = z(S) give a(T) >= z(S u T) - z(S) =
z(T) + sum_{j in T} sum_{i in S} w_ij, i.e. a'(T) >= z(T). (3) Conversely let a_S in P(a_S), a' in P(a'),
and T = T1 u T2 with T1 subset S, T2 subset S^c, T2 nonempty. Then
a(T) = a(T1) + a(T2) >= z(T1) + z(T2) + sum_{j in T2, i in S} w_ij >= z(T1) + z(T2) + sum_{j in T2, i in T1} w_ij
= z(T), using T1 subset S. Also a([n]) = z(S) + z(S^c) + sum_{i in S,j in S^c} w_ij = z([n]). So the mixed
constraints are implied. The totals: a'(S^c) = a(S^c) - cross = z(S^c) (the total on the second factor).
Both maps are unimodular translations/shears. Dimension (|S|-1) + (n-|S|-1) = n-2. []

(Cross-check, not used: the support function min_{P_n} w.a = sum_{i<j} w_ij min(w_i, w_j) shows
P_n = sum_{i<j} w_ij [e_i, e_j], a zonotope with the braid-arrangement face lattice [F2], consistent with
(iv).)

**Canonical function.** The canonical form of a full-dimensional polytope P in an affine space of dimension d
with lattice measure d^d a is Omega(P) = omega(a) d^d a, where omega is characterized [F3] as the unique
rational function with
(a) at most simple poles, only along the facet hyperplanes;
(b) along each facet hyperplane H_F the residue is omega_F, the canonical function of the facet F, with
    omega = 1 for a point (d = 0);
(c) omega = O(|a|^{-(d+1)}) at infinity (equivalently: omega d^d a is regular on the hyperplane at infinity).
Uniqueness: two such functions differ by a function with no poles on any facet hyperplane (zero residues),
hence by a polynomial, which is zero by (c). Orientation/sign convention: omega > 0 in the interior of P;
residues are taken with respect to the lattice measures induced as in 1.3 (X_S is a unimodular coordinate:
it has coefficient 1 on a_{s0} for any s0 in S).
Products: omega_{P1 x P2} = omega_{P1} omega_{P2} [F3].

**Measure.** On A take d^{n-1}a = |da_{i_1} ^ ... ^ da_{i_{n-1}}| for any n-1 coordinates; all choices agree
(eliminating a_j through a([n]) = const is a unimodular change).

**Theorem 1.4 (canonical function of P_n).** For c_ij < 0 and p^2 = m^2,

    Omega(P_n) = [ sum_{sigma in S_n} prod_{r=1}^{n-1} 1 / X_{sigma(1..r)} ]  d^{n-1}a,

(for n = 1 the empty sum-of-products is 1). This is K_n^skel (V = 1, W = 0) of the BRIEF.

*Proof.* Let Sigma_n(a) denote the right-hand sum. Induction on n; n = 1 is trivial.
(a) Each term has denominators X_{S_r}, r = 1..n-1, distinct simple factors; every X_S = a(S) - z(S) with
S proper nonempty is a facet hyperplane by 1.2(iii).
(b) Residue along X_S = 0: the terms without 1/X_S are regular at a generic point of H_S. Terms with S an
initial segment are (sigma_S, sigma_{S^c}) with sigma_S an ordering of S and sigma_{S^c} of S^c, and equal
(1/X_S) times
    [ prod_{r<|S|} 1/X_{sigma_S(1..r)} ] x [ prod_{r<|S^c|} 1/X_{S u sigma_{S^c}(1..r)} ].
The first factor is the term for sigma_S of Sigma_{|S|}(a_S) (X_T = a(T) - z(T), T subset S). By (0.1), on
X_S = 0, X_{S u T'} = a'(T') + c(T') = a'(T') - z(T'), so the second factor is the term for sigma_{S^c} of
Sigma_{n-|S|}(a'). Summing over all (sigma_S, sigma_{S^c}) (a bijection with the permutations having S as
prefix): Res_{X_S=0} Sigma_n = Sigma_{|S|}(a_S) Sigma_{n-|S|}(a'). By induction and Prop. 1.3 this is
omega_{P_{|S|}} omega_{P_{n-|S|}} = omega_{F_S}.
(c) Decay. The classical identity (proved by induction on n: split by the last element j, use the identity
for [n]\j, and sum_j prod_{i != j}... = (sum_j a_j)/prod a_i):
    sum_{sigma in S_n} prod_{r=1}^{n} 1/a(S_r) = prod_{i=1}^n 1/a_i     (a(S_r) = a_{sigma(1)}+...+a_{sigma(r)}).
Hence for generic b with total T = sum b_i, f(b) := sum_sigma prod_{r=1}^{n-1} 1/b(S_r) = T / prod b_i, which
vanishes at T = 0. Along a ray a = a_0 + lambda b in A (so sum b = 0), each term of Sigma_n is
lambda^{-(n-1)} prod 1/(b(S_r) + O(1/lambda)), and the leading coefficient is f(b) = 0. So Sigma_n =
O(lambda^{-n}) = O(lambda^{-(d+1)}) with d = n-1: condition (c).
By the characterization [F3], Sigma_n = omega(P_n). []

**Remark 1.4a (closing the generic-ray gap in (c), added after review).** Condition (c) was verified above along generic rays only.
For a rational function it is equivalent to the statement needed. Write Sigma_n = N/D on A (coordinates a_1..a_{n-1}, a_n eliminated), D a product of
the affine forms X_S, N a polynomial. (1) Along a ray a_0 + lambda b with b outside the proper algebraic set {top(N) top(D) = 0} (both top-degree forms
are nonzero polynomials on A, so generic b qualifies), the decay rate is exactly lambda^{deg N - deg D}; the computation above shows this rate is at
most lambda^{-n}, hence deg D - deg N >= n = d+1. (2) Homogenizing with a_i = x_i/x_0, the form Sigma_n d^d a equals
x_0^{deg D - deg N - (d+1)} times a form regular on x_0 = 0 (each affine X_S has nonzero constant term on the chart, so D_h is not divisible by x_0 and
the homogenized form has no pole there), so it has no pole on the hyperplane at infinity iff deg D - deg N >= d+1. Combining (1) and (2), condition (c)
holds in every direction, not only along generic rays. Exact degree check: `proof-checks/check_7_infinity.py` (n = 3: deg D - deg N = 4; n = 4: 6; both >= n).
The orientation convention (omega > 0 inside P_n) is immediate: for a in the interior all X_S > 0, so every term of the vertex sum is positive.

**Remark 1.5 (unimodularity, the "det = 1" statement).** At vertex sigma the tight functions are
l_r = X_{S_r} = a_{sigma(1)} + ... + a_{sigma(r)} - z(S_r), r = 1..n-1, in the coordinates
(a_{sigma(1)}, ..., a_{sigma(n-1)}) (a_{sigma(n)} eliminated): a unitriangular matrix, |det| = 1. So the
tangent cone at v^sigma has canonical function |det|/prod l_r = prod 1/X_{S_r}, and Theorem 1.4 says the
canonical function is the vertex sum of tangent-cone functions (Brianchon-Gram/Brion type decomposition
[F3]); here I have proved it directly from the axioms instead of citing that decomposition.
Independent check: n = 3 (hexagon), vertex sum = triangulation sum exactly (section 8).

**Theorem 1.6 (facet factorization, C1 last sentence).** Res_{X_S=0} Omega(P_n) = Omega(P_{|S|}) x
Omega(P_{n-|S|}) with the shifted a'_j = a_j + sum_{i in S} c_ij in the second factor. This is step (b) above.

---------------------------------------------------------------------------------------------------

## 2. P2 (C3): the spin rule, all n

### 2.1 Statement
Let p^2 = m^2. For arbitrary k_i, e_i in C^4 (off shell, unconstrained) and all n >= 1, with spinor weights,

    (p̸' + m) F_n (p̸ + m) = K_n(p) (p̸ + m),    F_n = sum_sigma e̸_{sigma(n)} (P̸_{sigma,n-1}+m)/X_{sigma,n-1} ... (P̸_{sigma,1}+m)/X_{sigma,1} e̸_{sigma(1)},

where P_{sigma,r} = p - k_{sigma(1)} - ... - k_{sigma(r)}, X_{sigma,r} = P_{sigma,r}^2 - m^2, p' = P_{sigma,n}.
The condition p'^2 = m^2 is **not** used; X_{[n]} never appears.

### 2.2 The one-step identity
**Lemma 2.1.** For any vectors P, k, e (no condition):
    (P̸ - k̸ + m) e̸ = V(P) - e̸ (P̸ - m),    V(P) = e.(2P - k) - (1/2)[k̸, e̸].
*Proof.* (P̸-k̸+m)e̸ = P̸e̸ + m e̸ - k̸e̸. Use P̸e̸ = 2P.e - e̸P̸ and k̸e̸ = k.e + (1/2)[k̸,e̸]. So the expression is
2P.e - e̸(P̸ - m) - k.e - (1/2)[k̸,e̸]. []
(Scalar weight: V = e.(2P-k), which equals (P_in + P_out).e for P_out = P - k. Verified exactly with explicit
Dirac matrices, section 8.)

### 2.3 Induction
For an ordered sequence (i_1,...,i_r) of distinct indices define Psi() = p̸ + m and
    Psi(i_1..i_r) = (P̸_r + m) e̸_{i_r} Psi(i_1..i_{r-1}) / X~_{r-1},    P_r = p - k_{i_1} - ... - k_{i_r},
X~_0 = 1, X~_u = X_{P_u} for u >= 1. Then (p̸'+m) F_n (p̸+m) = sum over orderings of [n] of Psi(sigma).

**Lemma 2.2.** Let p^2 = m^2. For r = 1: Psi(i_1) = V_{i_1}(p) Psi(). For r >= 2:
    Psi(i_1..i_r) = V_{i_r}(P_{r-1}) Psi(i_1..i_{r-1}) / X~_{r-1} - e̸_{i_r} e̸_{i_{r-1}} Psi(i_1..i_{r-2}) / X~_{r-2}.
*Proof.* By Lemma 2.1, Psi(i_1..i_r) = [V_{i_r}(P_{r-1}) - e̸_{i_r}(P̸_{r-1} - m)] Psi(i_1..i_{r-1}) / X~_{r-1}.
Case r = 1: (p̸ - m) Psi() = (p̸-m)(p̸+m) = p^2 - m^2 = 0. **This is the only use of an on-shell condition.**
Case r >= 2: Psi(i_1..i_{r-1}) = (P̸_{r-1}+m) e̸_{i_{r-1}} Psi(i_1..i_{r-2}) / X~_{r-2}, and
(P̸_{r-1} - m)(P̸_{r-1} + m) = P_{r-1}^2 - m^2 = X_{r-1} = X~_{r-1}. Hence the second term is
- e̸_{i_r} X_{r-1} e̸_{i_{r-1}} Psi(i_1..i_{r-2}) / (X~_{r-1} X~_{r-2}) = - e̸_{i_r} e̸_{i_{r-1}} Psi(..)/X~_{r-2}. []

**Theorem 2.3 (C3).** Let G_S := sum over orderings of S of Psi. If p^2 = m^2 then G_S = K_S(p)(p̸ + m) for
every S, with the spinor weights; in particular (p̸'+m) F_n (p̸+m) = K_n (p̸+m).
*Proof.* Induction on |S|; G_empty = p̸ + m = K_empty (p̸+m). For |S| >= 1 apply Lemma 2.2 to every ordering
of S and group terms:
- first terms: grouped by the last index i = i_r. The data V_i(P_{r-1}), X~_{r-1} depend on i and the *set*
  S\i only (P_{r-1} = P_{S\i}), and summing the remaining factor over orderings of S\i gives G_{S\i}. So
  they contribute sum_{i in S} V_i(P_{S\i}) G_{S\i} / X~_{S\i}.
- second terms (|S| >= 2): grouped by the unordered pair {i,j} = {i_r, i_{r-1}}; X~_{r-2} = X~_{S\{i,j}} depends
  on the set; the two orders contribute -(e̸_i e̸_j + e̸_j e̸_i) = -2 e_i.e_j = W_ij (from the Clifford
  relation), and summing over orderings of S\{i,j} gives G_{S\{i,j}}. So they contribute
  sum_{i<j in S} W_ij G_{S\{i,j}} / X~_{S\{i,j}}.
Thus G_S satisfies the recursion defining K_S(p) (p̸+m), with the same initial value. []
This is exactly the BRIEF's sketch; the verification above supplies the case r = 1 (the single use of p^2 = m^2)
and the grouping step. For |S| = 1, 2 the formulas reduce to V_i(p) and V_j(P_i) V_i(p)/X_i + V_i(P_j) V_j(p)/X_j + W_ij.

### 2.4 Scalar case
Scalar QED, L = |D phi|^2 - m^2|phi|^2, D = d + i e A: cubic vertex -ie (P_in + P_out).epsilon, seagull
+2 i e^2 epsilon_i.epsilon_j g, propagator i/(P^2 - m^2). A diagram with m_c cubic and m_s seagull vertices
(m_c + 2 m_s = n, m_c + m_s - 1 propagators) carries (-ie)^{m_c} (2ie^2)^{m_s} i^{m_c+m_s-1}. Since
2 i e^2 = (-2i)(-ie)^2, this equals (-ie)^n i^{n-1} (-2)^{m_s}: after stripping the universal
(-ie)^n i^{n-1}, the cubic weight is (P_in+P_out).e = e.(2P - k), the seagull weight is -2 e_i.e_j, and every
propagator is 1/X. The diagrams are exactly the chains of cubic and seagull vertices, i.e. the ordered set
partitions of Expansion E with blocks of size <= 2. Hence **the scalar-weight kernel K_n is the scalar-QED
first-order sum identically, for any p, k_i, e_i**; the first-order Dirac sum is related to the same
structure by Theorem 2.3 with the extra Pauli term -(1/2)[k̸,e̸] in the leaf only (the "second order"
formalism). No on-shell condition is used in the scalar statement.

---------------------------------------------------------------------------------------------------

## 3. P3 (C4): pole structure, factorization, uniqueness

### 3.1 Exact factorization (no on-shell conditions)
**Proposition 3.1.** For every n >= 2, empty != S != [n], every p, k_i, e_i (spinor, scalar or skeleton
weights):

    K_n(p) = K_{S^c}(P_S) K_S(p) / X_S + R_S,

where K_{S^c}(P_S) is the BRIEF's kernel of the emissions of S^c from start momentum P_S (its denominators are
X^{(P_S)}_T = X_{S u T}), and R_S is the sum of the terms of Expansion E that do not contain the factor 1/X_S,
a rational function whose denominators are the X_T with T != S. Thus K_n has at most simple poles, only along
X_T = 0 (T nonempty proper), and

    Res_{X_S = 0} K_n := ( X_S K_n )|_{X_S = 0} = K_{S^c}(P_S) K_S(p)|_{X_S = 0}.

*Proof.* In Expansion E the denominator X_S occurs iff S = T_u for some u, i.e. S is a union of the first u
blocks. Such partitions are in bijection with pairs (ordered partition of S, ordered partition of S^c)
(blocks of size <= 2 never straddle S in this case). The term factors as
[ later blocks with momenta P_{T_{u'-1}} = P_S - k_{(T_{u'-1}\S)}, denominators X_{T_{u'}} = X^{(P_S)}_{T_{u'}\S} ]
x (1/X_S) x [ earlier blocks, denominators X_{T}, T subset S ], and the sum over both factors is K_{S^c}(P_S) K_S(p),
with the earlier factor on the right (earlier = adjacent to p). The empty-prefix convention X~_empty = 1 in the
second kernel corresponds exactly to the explicit 1/X_S. Pair blocks {i,j} with i in S, j in S^c lie in R_S. []
Exactness checked with symbolic limits (section 8). Note the pairs crossing the cut give *no* residue.

**Corollary 3.2 (matrix form, T4).** If p^2 = m^2 and X_S = 0, then
    (p̸'+m) F_{S^c} (P̸_S+m) F_S (p̸+m) = K_{S^c}(P_S) K_S(p) (p̸+m).
*Proof.* Apply Theorem 2.3 to S^c with start momentum P_S (needs P_S^2 = m^2, i.e. X_S = 0) and to S with start p
(needs p^2 = m^2): the middle (P̸_S+m) F_S (p̸+m) = K_S(p)(p̸+m), and then (p̸'+m) F_{S^c} (P̸_S+m) = K_{S^c}(P_S)(P̸_S+m). []
Linear approach: X_S K_n = K_{S^c}K_S + X_S R_S, and R_S is regular near a generic point of X_S = 0, so the
difference is O(delta) when X_S = delta.

### 3.2 Which class; why there is no remainder for n >= 3
Let n >= 1 and let the data be (p, k_1..k_n, m) in C^{4n+5} (components) and e_1..e_n in C^4.

**Class C_n.** Functions f, valued in C (scalar/skeleton) or End(C^4) (spinor), such that
(C1) f is multilinear in e_1..e_n;
(C2) f = Q / prod_{empty != T != [n]} X_T with Q polynomial in the components of (p, k_i, m);
(C3) f is homogeneous of degree 2 - n under (p, k_i, m) -> lambda (p, k_i, m) (e's carry no weight).

**Lemma 3.3 (power counting).** K_n in C_n for all n >= 1.
*Proof.* (C1) is clear from E; (C2) holds since in E each denominator is some X_T, T nonempty proper, and
Q is the common-denominator numerator. (C3): a term of Expansion E with b_1 single blocks and b_2 pair blocks
(n = b_1 + 2 b_2, s = b_1 + b_2) has numerator degree b_1 (each V has degree 1 in (P,k): the spin part -(1/2)[k̸,e̸]
is degree 1 in k; each W has degree 0) and denominator degree 2(s-1) (each X_T has degree 2 in (p,k,m)).
Total: b_1 - 2(b_1 + b_2) + 2 = 2 - n. []

**Lemma 3.4 (irreducibility).** For nonempty S, X_S is an irreducible polynomial, and X_S, X_T are not
associates for S != T.
*Proof.* In the linear coordinates P = p - k_S (other coordinates unchanged), X_S = P^2 - m^2 is a nondegenerate
quadratic form in the 5 variables (P, m): irreducible. For S != T the coefficients of k_i (i in S Delta T) differ. []

**Theorem 3.5 (uniqueness).** Let n >= 3, f in C_n, and suppose that for every empty != S != [n] the function
X_S f restricted to {X_S = 0} equals (K_{S^c}(P_S) K_S(p))|_{X_S = 0}. Then f = K_n.
*Proof.* D = f - K_n lies in C_n and has zero residue along every {X_S = 0}. Write D = Q/prod_T X_T. Then
Q / prod_{T != S} X_T vanishes on {X_S = 0} (a generic point of it; the other X_T do not vanish identically
there by Lemma 3.4), so Q vanishes on that hypersurface. It is irreducible with Zariski-dense real points
(a nondegenerate real quadric), so by the Nullstellensatz [F4] X_S | Q. The X_T are pairwise coprime
(Lemma 3.4), so prod_T X_T | Q and D is a polynomial. By (C3) D is a homogeneous polynomial of degree 2 - n < 0,
hence D = 0. []

So for n >= 3 **there is no polynomial remainder** (no contact term beyond those generated by the recursion):
a contact term would be a polynomial of degree >= 0. The residue rule uses K_{S^c} K_S for |S|, |S^c| < n, so
K_1, K_2, ..., K_{n-1} determine K_n by induction.

**Theorem 3.6 (n = 2; what is fixed and what is assumed).** Let f in C_2 (spinor case) with the residues
prescribed by the leaves: X_{{1}} f|_{X_1 = 0} = V_2(P_1) V_1(p), X_{{2}} f|_{X_2=0} = V_1(P_2) V_2(p).
Then f = K_2 + M(e_1, e_2) with M a *constant* (independent of p, k, m) bilinear matrix-valued form
(same proof as 3.5; degree 0). **Assume** M is Lorentz covariant (a Lorentz-invariant tensor times Dirac
structures). Then M = e_1.e_2 (c_1 + c_3 gamma_5) + (c_2 + c_4 gamma_5) [e̸_1, e̸_2]-type terms, i.e. M lies in the
span of {1, gamma_5, sigma(e_1,e_2), gamma_5 sigma(e_1,e_2)} with coefficients invariant constants; in the scalar case
M = c e_1.e_2. **If in addition** the Ward identity K_2|_{e_1 = k_1} = 0 (equivalently, K_2|_{e_1=k_1} (p̸+m) = 0; either
form works) holds on the physical locus p^2 = p'^2 = m^2, k_i^2 = 0, e_2.k_2 = 0, then M = -2 e_1.e_2, i.e.
f = K_2.
*Proof.* Set M' = f - K_2 (constant, covariant), so M' = c_1 (e_1.e_2) 1 + c_2 sigma(e_1,e_2) + c_3 (e_1.e_2) gamma_5
+ c_4 gamma_5 sigma(e_1,e_2), with sigma(a,b) := [a̸, b̸]. By Theorem 4.1, K_2|_{e_1=k_1} = 0 on the locus; f satisfies
the same Ward identity by hypothesis, so M'|_{e_1=k_1} = 0 there, i.e. c_1 (k_1.e_2) 1 + c_2 [k̸_1,e̸_2] + c_3 (k_1.e_2) gamma_5
+ c_4 gamma_5 [k̸_1,e̸_2] = 0, also after right multiplication by p̸+m if only the weak form is assumed. The four matrices
{1, gamma_5, [k̸_1,e̸_2], gamma_5[k̸_1,e̸_2]} are linearly independent (also after right multiplication by p̸+m) for
non-parallel k_1, e_2 (exact rank check, section 8), and such points lie on the locus; with k_1.e_2 != 0 this gives
c_1 = c_2 = c_3 = c_4 = 0. []

**Two further limits of the uniqueness statement (added after review).** (a) The theorem determines the matrix representative K_n, not the physical
object K_n (pslash + m), which is the one needed for amplitudes. (b) The physical amplitude is already fixed by the Feynman rules, so "determine"
here is a statement about which rational functions satisfy a boundary rule inside the class C_n, with no independent physical content.

**What is assumed, stated honestly.** (1) the class C_n (simple poles only at the X_T; multilinearity;
degree 2-n): this is the Feynman-rule power counting with no dimensionful couplings, and it is *false* to
claim uniqueness without it: for n = 2 one could add momentum-dependent local terms of the right Lorentz
type only by breaking the degree; with a dimensionful scale 1/Lambda gauge-invariant contact operators
(e.g. F-F contractions, degree 2 - n + 2) could be added for n >= 2. (2) The leaves K_1 = V(p) are inputs;
they are *not* determined by the residue rule (there is no pole at n = 1) nor by the Ward identity
(K_1|_{e=k} = X_empty - X_1 = -X_1, zero on shell p'^2 = m^2, whatever Pauli coefficient is used, since [k̸,k̸] = 0). (3) For
n = 2 Lorentz covariance of M and the Ward identity; parity and Bose symmetry are not needed. (4) "Residue"
means the restriction of X_S f to the hypersurface at generic points.

---------------------------------------------------------------------------------------------------

## 4. P4 (C5): the Ward identity

**Lemma W (exact off-shell identity).** Let p^2 = m^2 (X_empty = 0). For every nonempty S, i in S, any k_j, any e_j
(j != i) and any weights of the BRIEF (scalar or spinor), with e_i := k_i:

    K_S(p) |_{e_i = k_i} = - X_S K_{S\i}(p) / X~_{S\i}.

*Proof.* With e_i = k_i the spin part -(1/2)[k̸_i, e̸_i] vanishes and V_i(P) = k_i.(2P - k_i) = P^2 - (P-k_i)^2, so
V_i(P_T) = X_T - X_{T u i} (a scalar; for T = empty X_empty - X_i). Also, for j != i,
V_j(P) - V_j(P - k_i) = 2 e_j.k_i (the spin part is momentum independent).

Induction on |S|. |S| = 1: K_{i} = V_i(p) = X_empty - X_i = -X_i = -X_S K_empty/X~_empty. ok.
|S| >= 2: sum the terms of the recursion:
(1) single block i: (X_{S\i} - X_S) K_{S\i}/X_{S\i} = K_{S\i} - X_S K_{S\i}/X_{S\i}.
(2) single block j != i: V_j(P_{S\j}) K_{S\j}|/X_{S\j}, with the induction hypothesis
    K_{S\j}| = -X_{S\j} K_{S\{i,j}}/X~_{S\{i,j}}: gives -V_j(P_{S\j}) K_{S\{i,j}}/X~_{S\{i,j}}.
(3) pair {j,l} not containing i: W_jl K_{S\{j,l}}|/X_{S\{j,l}} = -W_jl K_{S\{i,j,l}}/X~_{S\{i,j,l}}.
(4) pair {i,j}: W_ij| = -2 k_i.e_j: gives -2 k_i.e_j K_{S\{i,j}}/X~_{S\{i,j}}.
Now expand K_{S\i} = sum_{j != i} V_j(P_{S\{i,j}}) K_{S\{i,j}}/X~_{S\{i,j}} + sum_{j<l, != i} W_jl K_{S\{i,j,l}}/X~_{S\{i,j,l}}
in (1). The W_jl terms cancel against (3). The remaining V terms give
sum_{j != i} [V_j(P_{S\{i,j}}) - V_j(P_{S\{i,j}} - k_i)] K_{S\{i,j}}/X~ = sum_j 2 e_j.k_i K_{S\{i,j}}/X~_{S\{i,j}}
(since P_{S\j} = P_{S\{i,j}} - k_i), which cancels (4). What is left is -X_S K_{S\i}/X_{S\i}. []
(Only the base case uses p^2 = m^2; the induction step is an identity.)

**Theorem 4.1 (C5).** If p^2 = m^2 and p'^2 = m^2 (X_{[n]} = 0), then for every i, with e_i := k_i and all other
k_j, e_j arbitrary: K_n = 0 (matrix, scalar or spinor) and a fortiori K_n (p̸+m) = 0.
*Proof.* Lemma W with S = [n]: K_n| = -X_{[n]} K_{[n]\i}/X_{[n]\i} = 0 (generic X_{[n]\i} != 0). []
The BRIEF's version (physical photons) is the special case; the statement does not need k_j^2 = 0 or e_j.k_j = 0.
Independent check via first-order sums: with C3 it reproduces the standard telescoping of
S(Q - k) k̸ S(Q) = S(Q - k) - S(Q) over insertion positions; the boundary terms are proportional to
X_empty and X_{[n]}; this is the same statement for (p̸'+m) F_n (p̸+m), proved there only up to the projector.
Verified exactly for n = 2, 3, 4 with off-shell k_j (section 8).

---------------------------------------------------------------------------------------------------

## 5. P5 (corollary; **not numerically tested**): Schwinger / tropical form

**Status (after review).** Lemma 5.1 and Proposition 5.2 are proved and were checked independently by the reviewer (Lemma 5.1(c) exact for n = 3, 4, 5;
Prop. 5.2 for n = 3 numerically, 2.36102 against 2.36111 from the vertex sum, a grid error). **Propositions 5.3 and 5.4 are SKETCHES**: the delta terms on the
walls, the distributional derivative and the boundary terms at coincident strata were never tested and are not proved to the standard of sections 1 to 4.
Nothing else in this document depends on them.

**Conventions.** Work at p^2 = m^2, X_{[n]} = 0 (so a([n]) = -c([n])), a in the interior of P_n (all X_S > 0,
empty != S != [n]; this requires c_ij < 0, see 0.1). t in R^n / R 1 (t = tau of the BRIEF), measure
d^{n-1}t = lattice measure in the coordinates t_i - t_{j0} (unimodular).

    E(t) = - sum_i a_i t_i - sum_{i<j} c_ij max(t_i, t_j).

**Lemma 5.1.** (a) E(t + lambda 1) = E(t) (uses X_{[n]} = 0). (b) E(t) = h_P(t) - <a, t>, h_P(t) = max_{a' in P_n}
<a', t> = -sum c_ij max(t_i, t_j) (support function), so E >= 0 on P_n with E = 0 only on the lineality
space. (c) On the cone C_sigma = {t_{sigma(1)} <= ... <= t_{sigma(n)}} (the max-type normal cone of the vertex v^sigma;
the cones C_sigma form the braid fan = normal fan of P_n) with gaps s_r = t_{sigma(r+1)} - t_{sigma(r)} >= 0:
    E = sum_{r=1}^{n-1} s_r X_{S_r},    S_r = {sigma(1..r)}.
*Proof.* (a) E(t + lambda 1) - E(t) = -lambda (a([n]) + c([n])) = -lambda X_{[n]} = 0. (b) Greedy/Abel as in
1.2(ii) with w = t ascending: the maximum over P_n of <a', t> is attained at v^sigma, value
sum_r t_{sigma(r)} sum_{s<r} w_{sigma(s)sigma(r)} = sum_{i<j in sigma-order} w_ij max(t_i,t_j) = -sum c_ij max. (c) Put t_{sigma(1)} = 0
(allowed by (a)); t_{sigma(q)} = sum_{r<q} s_r. Then -sum_q a_{sigma(q)} t_{sigma(q)} = -sum_r s_r a(S_r^c) and
-sum_{q<q'} c_{sigma(q)sigma(q')} t_{sigma(q')} = -sum_r s_r (c([n]) - c(S_r)); using a([n]) + c([n]) = 0 the total is
sum_r s_r (a(S_r) + c(S_r)) = sum_r s_r X_{S_r}. []
Orientation: ascending t = emission order; sigma(1) (smallest t) is attached to the incoming line p, as in E,
and the exponent is the BRIEF's. The map (t_{sigma(1)}, s) is unimodular.

**Proposition 5.2 (skeleton).** For a in int P_n: int_{R^n/R} d^{n-1}t e^{-E(t)} = sum_sigma prod_r 1/X_{S_r} = omega(P_n).
*Proof.* Chambers C_sigma cover R^n/R up to walls; on each use 5.1(c): int_{s >= 0} d^{n-1}s e^{-sum s_r X_{S_r}} = prod 1/X_{S_r}
(convergent iff all X_{S_r} > 0; every proper S is some S_r). Sum and Theorem 1.4. []
(Check n = 2, t_1 = 0, t = t_2: E = a_1 t for t > 0, E = a_2 |t| for t < 0; int = 1/a_1 + 1/a_2 = 1/X_1 + 1/X_2.)
The convergence region is exactly int P_n; elsewhere K_n is defined by the rational function (analytic continuation).

**Proposition 5.3 (full kernel).** In int P_n,
    K_n = int_{R^n/R} d^{n-1}t e^{-E(t)} N(t),
    N(t) = sum_{M} [ prod_{(ij) in M} W_ij delta(t_i - t_j) ] N_M(t),
M over matchings (sets of disjoint pairs) of [n]; N_M(t) = the path-ordered product: group [n] into blocks (the pairs of M and
the remaining singletons), order the blocks by their common t-value ascending (B_1 smallest), and form
w(B_s; P_{T_{s-1}}) ... w(B_1; p) (T_u = B_1 u..u B_u; later = larger t, on the left). N_M is piecewise constant (it depends
only on the block ordering), so N is piecewise constant on the open chambers C_sigma (all W = 0 there: leaf
weights V_{sigma(r)}(P_{S_{r-1}}) in path order) plus delta-terms on the walls t_i = t_j, carrying W_ij, and
higher strata for several disjoint walls. Triple coincidences t_i = t_j = t_l carry no weight.
*Proof.* Fix an ordered set partition beta of [n] with blocks of size <= 2 (s blocks). Its stratum is {t : t is constant on
each block and strictly increasing across blocks}, parametrized by the s - 1 gaps u_v = t(B_{v+1}) - t(B_v) > 0, with
d^{n-1}t = prod_{pairs} d(t_i - t_j) prod_v du_v and delta's integrating the pair coordinates (unimodular). On the stratum E = sum_v u_v X_{T_v}
(5.1(c) with s_r = 0 for the skipped r, by continuity of E), so the integral is prod_{v<s} 1/X_{T_v}, the weight of beta in Expansion E. []
Sign of delta normalization: integral of delta(t_i - t_j) f dt over t_j is f at t_j = t_i.

**Proposition 5.4 (Ward identity as a total t_i-derivative).** Let e_i = k_i. For generic t put T = T_i(t) = {j : t_j < t_i}.
Then dE/dt_i = -a_i - sum_{j in T} c_ij = X_T - X_{T u i} = V_i(P_T) (a scalar when e_i = k_i, as in the proof of
Lemma W: V_i(P_T) = P_T^2 - (P_T - k_i)^2). On the chamber/stratum, N = (dE/dt_i) N^{(i)} where N^{(i)} is the
path-ordered product of the *other* n-1 emissions with the momenta shifted by -k_i for blocks of larger t than t_i.
Therefore
    N e^{-E} = -N^{(i)} d_{t_i} e^{-E} = -d_{t_i}( N^{(i)} e^{-E} ) + (d_{t_i} N^{(i)}) e^{-E}.
Distributionally, d_{t_i} N^{(i)} = sum_{j != i} delta(t_i - t_j) [N^{(i)}(t_i = t_j^+) - N^{(i)}(t_i = t_j^-)], and when j is a singleton
the jump is V_j(P) - V_j(P - k_i) = 2 e_j.k_i (j moves from after to before i); when j belongs to a pair block the
weight W is momentum independent and the jump is zero. The jump terms are exactly minus the wall terms of N with the pair {i,j},
W_ij|_{e_i=k_i} = -2 k_i.e_j, so they cancel. What remains is the integral of a total derivative -d_{t_i}(N^{(i)} e^{-E})
over R^n/R. Choosing the gauge t_{j0} = 0 for some j0 != i (n >= 2), the boundary terms are at t_i -> -infinity,
where E ~ a_i |t_i| = X_i |t_i| -> +infinity, and t_i -> +infinity, where E ~ t_i X_{[n]\i} -> +infinity
(since a_i + sum_{j != i} c_ij = X_{[n]} - X_{[n]\i} = -X_{[n]\i}); both decay for X_i > 0, X_{[n]\i} > 0. So K_n|_{e_i = k_i} = 0 in int P_n,
hence everywhere by rationality. This is Theorem 4.1 re-expressed (X_empty = 0 and X_{[n]} = 0 are what make the
boundary terms and the translation invariance vanish); Lemma W is the proof, 5.4 is a reading of it.
For n = 1 there is no integral and K_1|_{e=k} = X_empty - X_1 = 0 on shell.

**Not claimed/untested.** The integral representation with delta terms was not evaluated numerically; the "path-ordered" wording for
spinor matrices relies on the ordering convention of E (earlier on the right).

---------------------------------------------------------------------------------------------------

## 6. Summary of what each proof uses

| Result | on-shell/other conditions used |
|---|---|
| Thm 1.4 / 1.6 (geometry, canonical function) | p^2 = m^2, X_{[n]} = 0, all c_ij < 0 |
| Lemma 2.1, Thm 2.3 (C3) | only p^2 = m^2 (once, at r = 1); k_i, e_i, p' arbitrary |
| Scalar kernel = scalar-QED sum | none |
| Prop 3.1 (exact factorization) | none (kernel as rational function) |
| Cor 3.2 (matrix residue) | p^2 = m^2 and X_S = 0 |
| Thm 3.5 (uniqueness, n >= 3) | class C_n (degree 2-n etc.) |
| Thm 3.6 (n = 2) | class C_2, Lorentz covariance of the constant, Ward identity on the physical locus |
| Lemma W, Thm 4.1 (C5) | p^2 = m^2 for the identity; plus X_{[n]} = 0 for the Ward vanishing |
| Sec. 5 | p^2 = m^2, X_{[n]} = 0, a in int P_n |

---------------------------------------------------------------------------------------------------

## 7. Cited standard results

- **[F1]** Basic polytope theory: a polytope is the convex hull of its vertices; every vertex is the unique
  minimizer of a linear functional, on an open set of functionals; faces are intersections of facets and
  the face lattice is determined by the vertex-facet incidence (e.g. G. M. Ziegler, *Lectures on Polytopes*,
  GTM 152, ch. 2).
- **[F2]** Generalized permutohedra / base polytopes: J. Edmonds, "Submodular functions, matroids and certain
  polyhedra" (1970) (greedy vertices of base polytopes); A. Postnikov, "Permutohedra, associahedra, and
  beyond", IMRN 2009 (arXiv:math/0507163) (generalized permutohedra as base polytopes of submodular
  functions; permutohedron and its face lattice); zonotopes: Ziegler, ch. 7 (face lattice of a zonotope is
  determined by the hyperplane arrangement of its generators, not by their positive lengths). Section 1 proves
  directly what is needed, so these are only for orientation.
- **[F3]** Canonical forms: N. Arkani-Hamed, Y. Bai, T. Lam, "Positive geometries and canonical forms",
  JHEP 2017 (arXiv:1703.04541): definition by recursive residues, uniqueness, products, polytopes
  (adjoint of degree #facets - d - 1), and the triangulation/tangent-cone decompositions. I use: (a)(b)(c)
  characterization and product rule. For the permutohedron-type forms of this problem see also arXiv:1708.08701
  and arXiv:1803.11302 (as cited in the BRIEF).
- **[F4]** Hilbert's Nullstellensatz (a polynomial vanishing on the zero set of an irreducible polynomial is a
  multiple of it) and unique factorization in polynomial rings.
- **[F5]** Clifford algebra relation {gamma^mu, gamma^nu} = 2 g^{mu nu} and the standard second-order/worldline
  treatment of the Dirac propagator (Feynman 1950 and later); the Feynman rules of scalar QED.

---------------------------------------------------------------------------------------------------

## 8. Exact checks performed (archived in `proof-checks/`)

Scripts, outputs and a runner are in `research/2026-11-qed-line-geometry/proof-checks/` (`common.py` has the Dirac-representation matrices, the BRIEF
recursion and the first-order sum, written independently of `scientific/matter_line.py`). Run: `bash research/2026-11-qed-line-geometry/proof-checks/run_all.sh`
(uses `.venv-scientific/bin/python`, sympy 1.14, exact rationals; about 90 s). These scripts were re-created at close-out from the descriptions below; the
original scratch files were not kept. Recorded outputs (`check_*.out`), all seven end in PASS:
1. `check_1_c3.py`: Lemma 2.1 (3 samples) and Theorem 2.3: (p'+m) F_n (p+m) == K_n (p+m) for n = 1..4, masses 1 and 2/3, p^2 = m^2, off-shell k_i, arbitrary e_i
   (p' off shell): all True. p^2 != m^2, n = 2: False, as expected.
2. `check_2_lemmaW.py`: Lemma W for every subset S and every i in S, n <= 4, spinor and scalar weights: 96 (S, i) cases True; off-shell p: False, as expected.
3. `check_3_ward.py`: Theorem 4.1, K_n with e_i := k_i is the zero matrix (no projector) for n = 2, 3, 4 and every i with p'^2 = m^2; nonzero when p' is off shell.
4. `check_4_factorization.py`: Proposition 3.1 for n = 3, S = {3} and S = {1,2}: exact limit eps -> 0 of X_S K_3 equals K_{S^c}(P_S) K_S(p).
5. `check_5_rank.py`: rank 4 of {1, gamma_5, [k,e], gamma_5 [k,e]}, also after right multiplication by (pslash+m) (3 samples).
6. `check_6_hexagon.py`: Theorem 1.4 at n = 3, the vertex sum equals the fan-triangulation sum of simplex canonical functions, exactly as rational functions (3 random negative c).
7. `check_7_infinity.py` (new): the classical identity of Theorem 1.4(c) for n = 3, 4, and the degree condition of Remark 1.4a.
Not tested: Propositions 5.3 and 5.4 (sketches); P1 for n >= 4 beyond acceptance test T1 and the reviewer's `t_c1.py`.
