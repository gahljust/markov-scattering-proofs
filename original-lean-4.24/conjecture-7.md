# An ordinary Markov trace for the ABHY scattering amplitudes

**A precise version of the Trace Institute's Conjecture 7 has a constructive proof.** For every particle count \(n\ge4\), and every positive ABHY slice of massless biadjoint cubic scalar theory, its associahedron is an affine section of a finite Markov polytope. The mean number of observer records before one state returns gives the full ordered tree amplitude after a known normalization. At five and six particles we solved the finite matrices directly and tested every channel. Within a specified class of local updates, one four-particle value and one five-particle pole uniquely select the same rule for every particle count. The authors do not specify which chains their observer dynamics would physically select. That larger identification is still open. [White paper, Sections 3–5 and Table 1](https://traceinstitute.org/papers/Trace-Whitepaper.pdf#page=8)

## What the observer sees

Imagine building an ordered list of distinct sites from a line. A move either appends a site, erases the last one, or waits. The observer records the empty list and the longest lists, skipping the intermediate steps. These records form a Markov chain in exactly the white paper's sense. If \(p_0\) is the long-run fraction of records that are empty, then

$$
\boxed{\displaystyle C^{n-3} A_n=\frac{1-p_0}{p_0}
=\mathbb E_{\rm empty}^{\rm trace}[\text{steps to return}]-1.}
$$

Here \(C\) is the overall mass-squared scale of the kinematic slice and the cubic coupling is set to one. A dimensionless transition matrix determines the quantity on the left as a whole. Scaling all squared momenta by the same positive factor leaves the matrix unchanged.

| Exact example | Five particles | Six particles |
|---|---:|---:|
| States in the original matrix | 10 | 41 |
| States visible to the observer | 7 | 25 |
| Geometry in the space of original matrices | Pentagon | 14 vertices, 21 edges, 9 faces |
| Mass-squared scale \(C\) | 3 | 6 |
| Stationary empty fraction \(p_0\) | \(1/46\) | \(1/705\) |
| Recovered tree amplitude | \(5\) | \(88/27\) |

For this table every pair weight defined below is one, and all adjacent masses are equal at fixed \(n\). At five particles the first row of the visible matrix is especially simple. Starting empty, each of the seven possible next records has probability \(1/7\). The stationary empty fraction uses the transitions from all seven states.

## Building a parent matrix from positive trials

Choose the cyclic order, with external leg \(n\) as root. The other \(n-1\) legs have \(m=n-2\) gaps, numbered \(1,\ldots,m\). For each nonadjacent pair \(i<j<n\), its eligible gaps form \(I=[i,j-1]\). Write \(s_{ij}=(p_i+p_j)^2\) for all-outgoing massless kinematics. Let \(c_I=-s_{ij}>0\), \(y_i=s_{i,i+1}\), and \(C=\sum_I c_I=\sum_i y_i\). The equality follows from momentum conservation. Work initially in the positive kinematic region. The convention is the ordered scalar amplitude with positive diagram coefficients. [ABHY, Sections 2–3](https://arxiv.org/abs/1711.09102)

One primitive draw chooses an interval \(I\) with probability \(p_I=c_I/C\) and a site \(a\in I\), whose marginal is \(q_a=y_a/C\). For a set \(S\) of sites, the following is a directly sampleable event:

$$
\delta(S)=\Pr(a\in S,\ I\not\subseteq S)
          = q(S)-\sum_{I\subseteq S}p_I .
$$

The identity holds for **every** joint law with these marginals and eligibility. Such a law exists throughout the closed polytope by the bipartite flow criterion. Equivalently, one can start with an actual positive path walk, draw the interval, and allocate it using the differences in endpoint-hitting probabilities along the path. Varying the walk covers the entire interior. Starting with kinematics can be convenient for comparison. Starting with the random experiment works in the opposite direction. [Cycle and path trace derivation](/Users/justingahley/github_projects/markov-scattering/trace-path.md) · [Interval-simplex construction](https://arxiv.org/abs/1912.08707)

The states of the parent chain are words \(w\) of distinct sites of length \(0,\ldots,m-1\). At each step pick one site uniformly.

1. If the chosen site is absent and the word has room, append it.
2. If it is the last site of the word, make one independent primitive draw. Erase that site exactly when the event above occurs for the current set of sites.
3. In every other case, stay in place.

Hence \(Q(w,wa)=1/m\) for an allowed extension, and \(Q(wa,w)=\delta(S_{wa})/m\). These transitions involve one uniform choice and one Boolean event. A diagram list, its coefficients, and its canonical form are outputs of the calculation.

## The associahedron is an affine section

Keep \(p_I\) fixed and extend the formula \(q\mapsto Q(q)\) to every real vector with \(\sum q_i=1\). This map is affine and injective because the singleton erasure entries give \(q_i/m\). A negative \(\delta(S)\) makes an erasure entry negative. Conversely, if all proper subset slacks are nonnegative, the singleton tests give \(q_i\ge0\), and \(0\le\delta(S)\le q(S)\le1\). All rows are then genuine probability distributions, including their holding probabilities. Thus the intersection of this affine plane with the full polytope \(\mathcal M_N\) of row-stochastic matrices consists **exactly** of the admissible kernels.

For a proper run \(J=[a,b]\) of gaps, summing the pair invariants gives

$$
C\delta(J)=(p_a+\cdots+p_{b+1})^2=X_{a,b+2}.
$$

For disconnected \(S\), \(\delta(S)\) is the sum of its run slacks because the eligible sets are intervals. Consequently the matrix inequalities give precisely the ABHY channel inequalities with their correct offsets. Every channel facet is where specific erasure probabilities reach zero. The section is in the space of the parent matrices. The visible trace is a rational function of those matrices and need not vary affinely.

An affine embedding on its own is easy for any bounded polytope. For each facet inequality one can place its slack, scaled to lie between zero and one on the polytope, and its complement in a dedicated row of a stochastic matrix. In the construction here the very entries that realize the facets also govern the measured return time and its pole residues.

## Proof of the amplitude identity

In the interior, the word tree is irreducible and reversible. Normalize its stationary weights by \(\mu(\varnothing)=1\). Detailed balance gives \(\mu(wa)=\mu(w)/\delta(S_{wa})\). Let \(L\) contain the words of maximal length and \(B=\{\varnothing\}\cup L\). For the visible and hidden blocks \(B,H\), the paper's trace is the stochastic complement

$$
T=Q_{BB}+Q_{BH}(1-Q_{HH})^{-1}Q_{HB}.
$$

It records the next visit to \(B\), including an immediate return. Its stationary weights are \(\mu\) restricted to \(B\). Each maximal word is a full permutation \(\sigma\) with its last missing site understood. Denote its first \(k\) sites by \(S_k\). The stationary odds of maximal versus empty and the mean recurrence identity now give

$$
\frac{1-p_0}{p_0}=\sum_{w\in L}\mu(w)
=\sum_{\sigma}\prod_{k=1}^{m-1}\frac1{\delta(S_k)}
=C^{m-1}A_n.
$$

To see the last equality directly, set \(D=C\delta\). Sum inverse prefix products on a proper subset \(S\), including the final \(1/D(S)\), and call the result \(F(S)\), with \(F(\varnothing)=1\). Sorting by the last element gives \(D(S)F(S)=\sum_{i\in S}F(S\setminus\{i\})\). Induction shows that \(F\) of disjoint runs is their product, since deleting a site affects just its own run and the run slacks add. On an interval, deleting its last site gives a left and a right interval. Repeating this rule produces the planar binary trees, with one \(1/X\) per internal edge and unit coefficient. The full set omits its own denominator. The usual equal-order canonical form has this coefficient and the product of the lower amplitudes as each channel residue. [Dual volume and planar tree formula, Propositions 13.2 and 14.10](https://arxiv.org/html/2410.21688v1#S13) · [Meyer on stochastic complementation](https://carlmeyer.com/pdfFiles/StochasticComplementation.pdf)

At a generic point of a facet \(J\), the \(|J|!\) ordered prefixes with site set \(J\) have zero erasure probability. Upon entering such a prefix the walk can never erase it. This leaves \(|J|!\) closed descendant classes accessible from the root and an infinite mean time to return there. The visible trace itself still exists on the boundary because every hidden word can reach a maximal word through positive append steps. We checked this distinction on every five- and six-particle facet.

## Changing the observed states changes the color ordering

For a fixed primary order \(\alpha\), one parent also supplies all scalar double-partial amplitudes \(A_n(\alpha|\beta)\). The second cyclic order \(\beta\) is an external choice. Every maximal word specifies a tree by recursively splitting a run at its last-ranked gap. The total stationary weight of all the words for one tree is its propagator product times \(C^{m-1}\). This holds separately for each tree by summing the interleavings of the left and right runs in the prefix recursion.

For the second order retain just the terminal words whose trees can also be drawn in that order. At each vertex reversing the order of its two children changes the orientation sign. Put the compatible words in \(L_+\) or \(L_-\) according to the resulting sign. If \(t_\pm\) are the mean returns to the empty state in the two traces onto \(\{\varnothing\}\cup L_\pm\), then

$$
A_n(\alpha|\beta)=C^{-(n-3)}(t_+-t_-).
$$

We use the convention in which equal orders give a positive amplitude. A window containing only the empty state has return time one. Comparing these actual trace returns to an independently implemented double-current recursion gave exact equality for all 24 cyclic second orderings at five points and all 120 at six. These totals fix the first order, count each cyclic rotation once, and retain reflections. Relabelling the input gives any first order. [ABHY, Section 3.4](https://arxiv.org/pdf/1711.09102#page=20) · [Cachazo, He and Yuan, Section 3](https://arxiv.org/abs/1309.0885) · [Mafra's independent signed recursion](https://arxiv.org/abs/1603.09731)

## What can be recovered from the visible trace alone

Inside this model, the root and maximal words can be recognized even if the parent rows and columns are scrambled. Append steps are exactly the fastest off-diagonal transitions, with probability \(1/m\). Their unique source is the root and their sinks are the maximal words. In the observed trace the root is the only state directly connected to every other state. Terminal states in different first branches must pass through the root.

There is an inverse for the dimensionless kinematics. Let \(\nu\) be the stationary weights of \(T\) relative to \(\nu(\varnothing)=1\). Give an edge of the unobserved word tree conductance \(\mu(w)Q(w,wa)=\mu(w)/m\). Form the Laplacian \(\mathrm{diag}(\nu)(1-T)\), ground the root by deleting its row and column, and invert. The entry \(G_{ab}\) for two terminals is the resistance from the root to their last common ancestor. Indeed, injecting one unit of current at \(b\) and draining the root sends current only along their tree path. Terminal \(a\) has the potential at the branching point. Eliminating hidden states preserves this boundary measurement. [Dörfler and Bullo on network reduction](https://arxiv.org/abs/1102.2950)

For fixed \(a\), the level sets \(\{b:G_{ab}\ge h\}\) recover its ancestral branches at the distinct measured heights \(h=G_{ab}\). Every hidden vertex has at least two children, so all vertices occur. A child edge of resistance \(R\) gives the parent weight \(m/R\). Terminal weights come directly from \(\nu\). The weight ratio across each edge then gives its erasure probability \(\delta(S)\) before the uniform site selection.

With labelled terminals this recovers every subset slack. For anonymous terminals, assume different same-sized subsets have distinct slacks, a generic condition. All words with a given site set share an erasure probability. The first branches on which that value occurs identify exactly the sites of the set, since every ordering of the set occurs. Now \(q_i=\delta(\{i\})\), and \(q(S)-\delta(S)=\sum_{I\subseteq S}p_I\). Subset inversion recovers all the \(p_I\). The positive two-site coefficients are exactly the edges of the gap path, identifying the order up to reversal. The implementation rebuilds the whole model from the inferred data and checks that its trace reproduces the input matrix entry for entry.

This inverse has been checked after shuffling **every** state, including the root, at generic five- and six-particle configurations. The overall dimensionful scale remains free. The inverse assumes the stated family. For instance, adding holding time to every hidden state changes the raw parent return time but leaves the whole visible trace identical. [Exact inverse](/Users/justingahley/github_projects/markov-scattering/trace_inverse.py)

## Can small scattering experiments select the entire update rule?

Two known pieces of scattering information suffice **within this class of observers**. Fix the ordered word states, uniform site choice, interval-and-site draw, and the empty/terminal observer. Allow a fresh random decision on each proposed erasure. The decision sees only whether the selected site belongs to the current set \(S\) and whether the entire drawn interval belongs to \(S\). Use the same decision table at every state and particle count. This allows every probabilistic rule with those two inputs. Since the selected site always belongs to its drawn interval, only three outcomes are possible.

| Outcome of the draw | Probability of the outcome | Probability of erasing when it occurs |
|---|---|---|
| Selected site outside \(S\) | \(1-q(S)\) | \(u\) |
| Entire interval inside \(S\) | \(f(S)=\sum_{I\subseteq S}p_I\) | \(v\) |
| Selected site inside, interval extends outside | \(\delta(S)=q(S)-f(S)\) | \(w\) |

The conditional erase probability is the sum of the three products in this table. The three unknown numbers \(u,v,w\) can take any value in \([0,1]\).

1. At the symmetric four-particle point take \(C=1\) and \(q_1=q_2=1/2\). Either singleton has outcome probabilities \((1/2,0,1/2)\), so its erase probability is \((u+w)/2\). Summing the two terminal stationary weights gives \(4/(u+w)\). The known unit-coupling result there is \(1/(1/2)+1/(1/2)=4\), which fixes \(u+w=1\).
2. At five particles require a pole where the two-gap channel \(J=\{1,2\}\) goes on shell. Take, for example, all three source weights equal to one and adjacent squared masses \((1/2,1/2,2)\). Only \(J\) has zero channel slack. Every proper set has positive probability of selecting a site outside it, so any \(u>0\) keeps every erasure possible. A finite irreducible chain then has a finite continuous mean return at this point. The pole forces \(u=0\), hence \(w=1\). On this facet only \(J\) has zero crossing probability, and the entire interval lies in \(J\) with probability \(1/3\). Any \(v>0\) would keep that last erasure possible as well. Thus \(v=0\).

The unique rule is \((u,v,w)=(0,0,1)\). This proof uses one four-particle normalization and the **existence** of one five-particle pole. Its residue, the rest of the five-particle function, and the entire six-particle amplitude follow from the selected rule. The two-input restriction and the hidden word dynamics are assumptions of this construction. The exact check obtains the three event probabilities directly from a joint draw, and solves the boundary matrices for competing rules. [Check of the calibration and the pole](/Users/justingahley/github_projects/markov-scattering/check_finite_trace.py)

## What is settled and what would settle more

**There is a choice with physical content.** Give the erasure rule one extra input, whether \(S\) is disconnected. Keep the same word tree and observer and toss one extra fair coin before erasing a disconnected set. Both low-point tests still pass and the pentagon stays the same. At five particles this doubles exactly the term \(1/(y_1y_3)\). The other four terms retain their original coefficients. At the table's point the amplitude changes from 5 to 6. At a second point it changes from \(837/175\) to \(1089/175\), ruling out an overall rescaling. The altered rule violates the required factorization residues.

Within the narrower class of policies that may veto a witnessed erasure while preserving all append probabilities, the stated rule also has a selection property. Each veto probability multiplies a reverse transition by a factor at most one. Every descendant terminal's weight increases by the reciprocal factor. Accepting every witness is therefore the unique choice of positive edge rates minimizing the mean visible return within this class. Identifying such a principle with the physical observer dynamics would require an additional argument.

**The word “subpolytope” matters.** An affine section is realized exactly here. A requirement that its vertices also be vertices of the ambient Markov polytope would be impossible already for the pentagon. Every vertex of \(\mathcal M_N\) is a deterministic \(0/1\) matrix. On any \(d\)-dimensional affine subspace, some projection onto \(d\) entries is injective, giving at most \(2^d\) distinct binary vertices. Five exceed four in a plane, and fourteen exceed eight in three dimensions. The authors previously used the Birkhoff polytope as an example satisfying both meanings. Conjecture 7 does not specify the stronger one. [Hoffman, Prakash and Prentner, Appendix A](https://pmc.ncbi.nlm.nih.gov/articles/PMC9858210/)

There is a related size constraint if one demands a single recurrence readout on a parent with affine entries. On a generic fixed slice the amplitude has \(f=n(n-3)/2\) distinct genuine linear poles. The Markov-chain tree theorem expresses each parent stationary weight by a polynomial of degree at most \(N-1\) in the entries. The stationary odds in a trace have the same parent root weight as their denominator. A single such readout with a kinematically constant prefactor therefore needs \(N\ge f+1\). This gives lower bounds of 6 and 10 parent states in our two cases. [Anantharam and Tsoucas, Markov chain tree theorem](https://people.eecs.berkeley.edu/~ananth/1987-1989/MC_TreeTheorem.pdf)

**The scope of the physical claim remains open.** The finite theorem covers massless biadjoint cubic scalar trees in their positive geometry. Its rational functions continue to real scattering kinematics away from poles. The positive return-time experiment itself operates in the positive chamber. To establish a broader physical reading of Conjecture 7, the authors would need to define which observer kernels correspond to which interactions and show that the resulting trace observables give the amplitudes throughout that stated scope. In particular, the paper supplies no policy selecting our path and erasure rule over the counterexample. Spin, gauge interactions and loop amplitudes would require their own derivations if included in the claim. An experimentally new prediction is a further aim in the paper, distinct from proving this existence theorem. No new physical scattering effect is inferred here. [White paper, Section 5.1](https://traceinstitute.org/papers/Trace-Whitepaper.pdf#page=8)

## Reproducing the results

Run the following in this directory. Both programs use rational arithmetic and the Python standard library.

    python3 -B check_finite_trace.py
    python3 -B verify.py

The first program builds the full matrices from nonnegative event probabilities, computes their actual first-return traces by elimination, solves the return equations, and performs the inverse and counterexample tests. It also tests explicit conserved four-momenta in split signature. The second checks the independent polygon sums, residues, physical continuation, and formal coefficient identities. The exact stack construction is our realization of the conjecture's scalar case. The target amplitudes and several identities used in the proof are established in the cited literature. Publication priority for the specific trace realization has not been established. [Parent matrix and trace](/Users/justingahley/github_projects/markov-scattering/finite_trace.py) · [Exact checks](/Users/justingahley/github_projects/markov-scattering/check_finite_trace.py)
