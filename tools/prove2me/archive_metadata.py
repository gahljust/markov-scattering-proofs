"""Descriptions for submissions backed by the original Lean archive."""

from pathlib import Path
import re


CYCLE = (
    "The nearest-neighbor walk on ℤ/nℤ has unnormalized forward and backward "
    "step weights exp(η) and exp(−η), added when they lead to the same vertex. "
    "Their sum E(η) normalizes the kernel. For n ≥ 3 the neighbors are distinct, "
    "the drift v is the difference of their normalized probabilities, and the "
    "observed shell pair is (E, Ev)."
)
BEAM = (
    "The source takes a leading-order closed form for the Møller beam-normal "
    "single-spin asymmetry in the center-of-mass frame as input. Its value in "
    "units of α is √κ G(κ, θ), where κ = m²/p² and θ is the scattering angle. "
    "The prefactor-free expression G is the numerator divided by sin³(θ) W."
)
PLANAR = (
    "The chain is traced by first hits among visible words. The return starts at "
    "the empty word and is measured in transitions of the traced chain. The "
    "independent tree sum uses reciprocal interval slacks for internal channels."
)
WALK = (
    "The walk chooses an involutive permutation with probability proportional to "
    "its nonnegative rate. The update index set is finite and the total rate is positive."
)
RESPONSE = (
    "The model uses matrices on square-free subsets of a fixed finite photon-label "
    "set. Strict source transitions add labels, so the response is a finite polynomial "
    "in the local propagator and source blocks."
)
SPIN = (
    "In the paired E8 matter model, directional quarter-phase hop rows define three "
    "spatial slopes on four orbitals. The integral spin matrices are twice the spin "
    "readout and have Gaussian-integer entries."
)
RETURN = (
    "A finite rooted chain has a stochastic kernel, positive stationary mass, and "
    "a positive-probability path from every state to the root."
)

# Each line contains the original identifier, an editorial title, and the reviewed claim.
REVIEWED = {
    "SpacetimeCycle": (CYCLE, """
cycleEnergy_pos | Positivity of the cycle normalization | For every real tilt η, E(η) = exp(η) + exp(−η) is strictly positive.
cycleWeight_row_sum | Row sum of the biased cycle | For every positive n, real tilt η and vertex x, the sum of the unnormalized weights from x to all vertices is E(η).
cycleWeight_reverse | Reversal of the biased cycle weights | For every natural modulus n and real tilt η, the unnormalized weight from x to y at tilt −η equals the weight from y to x at tilt η for all x and y in ℤ/nℤ.
cycleKernel_doublyStochastic | Double stochasticity of the biased cycle | For every positive n and real tilt η, the normalized cycle kernel is nonnegative and every row and column sums to one.
cycleWeight_constant_mode | Constant eigenmode of the biased cycle | For every positive n and real tilt η, applying the unnormalized cycle operator to a constant function multiplies it by E(η).
cycleWeight_positive_eigenvalue | Eigenvalue of a positive cycle eigenfunction | For every positive n and real tilt η, a real eigenfunction of the unnormalized cycle operator that is strictly positive at every vertex has eigenvalue E(η).
cycleNeighbors_ne | Distinct forward and backward neighbors | If n ≥ 3, then x + 1 and x − 1 are distinct for every x in ℤ/nℤ.
cycleKernel_neighbors | Transition probabilities at the two cycle neighbors | For n ≥ 3 the normalized forward and backward probabilities at every vertex are exp(η)/E(η) and exp(−η)/E(η), respectively.
cycleWeight_add_tilt | Exponential tilting of cycle weights | For n ≥ 3, the weight at real tilt η+s equals the weight at η times exp(sδ(x,y)), where δ is +1 for y = x+1 and −1 otherwise.
cycleKernel_retilt | Exponential retilting of the normalized cycle kernel | For n ≥ 3, multiply each entry of the kernel at tilt η by exp(sδ(x,y)) and normalize to unit row sum. The result is the kernel at tilt η+s, where δ is +1 for y = x+1 and −1 otherwise.
cycleShell_eq | Exponential coordinates of the biased cycle shell | For n ≥ 3 and every real tilt η, the shell pair at every vertex is (exp(η) + exp(−η), exp(η) − exp(−η)).
cycleBoost_preserves_square | Cycle boosts preserve the Minkowski square | For all real pairs (E, P) and rapidities s, the boost (E cosh(s) + P sinh(s), P cosh(s) + E sinh(s)) preserves E² − P².
cycleShell_hyperbolic | Hyperbolic coordinates of the biased cycle shell | For n ≥ 3 and every real tilt η, the shell pair at every vertex is (2 cosh(η), 2 sinh(η)).
cycleShell_minkowski | Positive-energy mass-two shell of the biased cycle | For n ≥ 3 and every real tilt η, the shell pair (E, P) at every vertex satisfies E > 0 and E² − P² = 4.
cycleShell_add_tilt | Additional cycle tilt acts as a Lorentz boost | For n ≥ 3 and real tilts η and s, the shell pair at tilt η+s is the Lorentz boost of rapidity s of the pair at tilt η, at every vertex.
cycleDrift_eq_tanh | Mean displacement of the biased cycle | For n ≥ 3 and every real tilt η, the mean signed displacement per step is tanh(η) at every vertex.
cycleDrift_add | Composition law for biased-cycle drifts | For n ≥ 3 and real tilts η and s, the drift at tilt η+s is (v(η) + v(s))/(1 + v(η)v(s)), with all drifts measured at the same vertex.
cycleBoost_zero | Zero-rapidity cycle boost | For every real energy–momentum pair, the cycle boost of rapidity zero leaves the pair fixed.
cycleBoost_add | Composition of cycle boosts | For real s and t, boosting any real energy–momentum pair by s+t equals applying the boost by s followed by the boost by t.
cycleShell_parametrizes | Unique tilt for every point of the mass-two shell | For n ≥ 3 and any fixed vertex, a real pair (E, P) is observed at a unique real tilt exactly when E > 0 and E² − P² = 4.
"""),
    "BeamNormalAsymmetry": (BEAM, """
aa_pos | Positive forward half-angle factor | For 0 < θ < π, the factor a(θ) = (1−cos(θ))/2 is positive.
dd_pos | Positive backward half-angle factor | For 0 < θ < π, the factor d(θ) = (1+cos(θ))/2 is positive.
W_pos | Positivity of the finite-mass Møller angular denominator | If κ ≥ 0 and 0 < θ < π, then W(κ, θ) = ((2+κ)² R(R−3) + 4(1+R))/4 is positive, where R = 4/sin²(θ).
aa_pi_sub | Angle reflection exchanges the forward half-angle factor | For every real θ, a(π−θ) = d(θ), where a(θ) = (1−cos(θ))/2 and d(θ) = (1+cos(θ))/2.
dd_pi_sub | Angle reflection exchanges the backward half-angle factor | For every real θ, d(π−θ) = a(θ), where a(θ) = (1−cos(θ))/2 and d(θ) = (1+cos(θ))/2.
numer_pi_sub | Odd reflection of the Møller asymmetry numerator | For real κ and θ, the numerator of the closed form at π−θ is the negative of its value at θ.
W_pi_sub | Even reflection of the Møller angular denominator | For real κ and θ, the angular denominator satisfies W(κ, π−θ) = W(κ, θ).
G_pi_sub | Odd reflection of the prefactor-free Møller asymmetry | For real κ and θ, the prefactor-free expression satisfies G(κ, π−θ) = −G(κ, θ).
asym_pi_sub | Odd reflection of the Møller beam-normal asymmetry | For real κ and θ, the closed-form asymmetry in units of α changes sign under θ ↦ π−θ.
numer_pi_div_two | Møller asymmetry numerator vanishes at 90 degrees | For every real κ, the numerator of the closed form is zero at θ = π/2.
asym_pi_div_two | Møller beam-normal asymmetry vanishes at 90 degrees | For every real κ, the closed-form asymmetry in units of α is zero at θ = π/2.
h_pi_sub | Odd reflection of the high-energy Møller angular coefficient | For every real θ, the high-energy angular coefficient satisfies h(π−θ) = −h(θ).
h_pi_div_two | High-energy Møller angular coefficient vanishes at 90 degrees | The high-energy angular coefficient h is zero at θ = π/2.
tan_sq_half | Half-angle ratio for the Møller angular factors | For 0 < θ < π, tan²(θ/2) equals a(θ)/d(θ), where a(θ) = (1−cos(θ))/2 and d(θ) = (1+cos(θ))/2.
G_zero | Massless coefficient of the Møller beam-normal asymmetry | For 0 < θ < π, the prefactor-free form at κ = 0 equals half the high-energy angular coefficient, G(0, θ) = h(θ)/2.
G_continuous | Continuity of the prefactor-free Møller asymmetry at zero mass parameter | For every fixed θ with 0 < θ < π, the function κ ↦ G(κ, θ) is continuous at κ = 0.
asym_div_highEnergy_tendsto | High-energy ratio limit for the Møller beam-normal asymmetry | At every fixed θ with 0 < θ < π and high-energy angular coefficient h(θ) ≠ 0, the ratio of the closed-form asymmetry to √κ h(θ)/(2√(1+κ)) tends to one as κ approaches zero from above.
"""),
    "PlanarTrace": (PLANAR, """
wordTraceReturn_eq | First-return mean of the traced word chain | For m ≥ 2, let C be positive and let every nonempty proper subset of the m labels have slack D(S) with 0 < D(S) ≤ C. The expected first return is 1 plus C raised to m−1 times the root order sum over all m labels.
planar_trace_return_eq_tree_amplitude | The planar cubic tree amplitude from a first-return mean | For m ≥ 2 gap labels and n = m+2 external legs, take positive interval coefficients c and a point y in their slice interior whose coordinates sum to scale(c). The traced word chain mean first return equals 1 plus scale(c) raised to m−1 times the planar scalar tree amplitude evaluated at the slacks of y.
"""),
    "FirstReturn": (RETURN, """
firstReturnMass_hasSum | The finite-chain first-return law has total mass one | In a finite rooted chain, the positive-time first-return probabilities from the root sum to one.
expectedFirstReturn_eq | Mean return formula for a finite rooted chain | The mean positive-time first return from the root equals the total stationary mass divided by the stationary mass of the root.
trace_expectedFirstReturn | Mean return in a finite-chain first-hit trace | For any subset B containing the root, the mean positive-time first return to the root in the first-hit trace on B equals the stationary mass of B divided by the stationary mass of the root.
"""),
    "ParticleWalk": (WALK, """
kernel_pos_iff | Positive transition entries and allowed updates | A transition from x to y has positive probability exactly when some positive-rate involution sends x to y.
kernel_apply_eq_reflection_sum | Weighted reflection formula for one walk update | On a finite state space, one application of the transition kernel to a real observable equals the sum of its values at the reflected states, weighted by the corresponding rates divided by the total rate.
stepProb_succ_pos_iff | Positive multistep transitions split at the last step | On a finite state space, the probability of moving from x to y in n+1 steps is positive exactly when some z can be reached from x with positive probability in n steps and the transition from z to y has positive probability.
reaches_preserves | Invariance along positive-probability walk paths | On a finite state space, a label preserved by each positive-rate update agrees at any two states joined by a positive-probability path.
reaches_append | Extending a walk path by one step | On a finite state space, if y is reachable from x and a transition from y to z has positive probability, z is reachable from x.
reaches_trans | Transitivity of walk reachability | On a finite state space, if y is reachable from x and z is reachable from y, z is reachable from x.
orbit_of_reaches | Walk paths stay in the update orbit | On a finite state space, if y is reachable from x, then y lies in the orbit of x under the group generated by the positive-rate updates.
reaches_of_orbit | Update orbit implies walk reachability | On a finite state space, if y lies in the orbit of x under the group generated by the positive-rate updates, then y is reachable from x in the walk.
reaches_iff_orbit | Walk reachability is membership in the update orbit | On a finite state space, one state is reachable from another by the walk exactly when the two are in the same orbit of the subgroup generated by the positive-rate updates.
communicates_iff_orbit | Communicating classes are positive-rate update orbits | On a finite state space, two states communicate under the normalized walk exactly when they lie in the same orbit of the subgroup generated by the positive-rate updates.
orbit_closed | Walk update orbits are closed under positive transitions | On a finite state space, a positive-probability transition from a state in an update orbit ends in that same orbit.
communicates_iff_reaches | Walk reachability implies mutual communication | On a finite state space, x and y communicate exactly when y is reachable from x.
kernel_zero_of_not_orbit | No transitions between distinct update orbits | On a finite state space, if y lies in the update orbit of x and z does not, the transition probability from y to z is zero.
mem_orbitFinset | Finite orbit enumeration identifies the update orbit | On a finite state space, the finite orbit set of x contains y exactly when y lies in the orbit of x under the group generated by the positive-rate updates.
orbit_row_sum | Unit row sum within an update orbit | On a finite state space, if y lies in the update orbit of x, summing the probabilities of transitions from y to all vertices in that orbit gives one.
uniform_stationary_on_orbit | Uniform stationary law on a finite walk orbit | On a finite state space, the uniform law on any orbit of the positive-rate updates is stationary for the transition kernel restricted to that orbit.
"""),
    "PositiveReturnCertificate": (
        "The input is a finite positive return spectrum. Its readout adds a constant to a "
        "weighted sum of mode responses s/(1−sc). A probe at candidate rate r is a "
        "specific linear combination of the readings at s = 1/4, 1/2, 3/4 and 1.",
        """
probe_mode | Four-setting probe on a single return mode | For real candidate rate r and mode rate c < 1, the probe of the single mode with rate c is (c−r)² divided by (1−c/4)(1−c/2)(1−3c/4)(1−c).
supported_at_of_probe_zero | Vanishing return probe certifies a common rate | For a finite mode sum with all rates below one and nonnegative weights, if the four-setting probe at candidate rate r is zero, every mode with a positive weight has rate r.
same_all_readings_of_four | Four readings determine a single-mode return response | Let a finite sum have nonnegative mode weights and rates below one. If its readout matches a constant plus a multiple of the single response with rate r < 1 at settings 1/4, 1/2, 3/4 and 1, the two readouts agree at every real setting in the formalized formula.
"""),
    "FiniteReturn": (
        "The finite-state evolution removes the mass arriving at the root at each update. "
        "The pre-return law starts from unit mass at the root and includes the time-zero term.",
        """
beforeReturn_nonneg | Nonnegative mass before first return | For a nonnegative transition matrix P on a finite state space and any root r, the mass at any target state and step number before the next return is nonnegative.
sum_push | A unit row-sum matrix preserves total mass | For a finite matrix whose rows sum to one, pushing any vector of real weights through that matrix preserves the sum of those weights.
tendsto_killed_stationary | Stationary mass disappears under the killed evolution | For a finite stochastic matrix with nonnegative stationary mass and a positive-probability path from every state to the root, the mass at each state under the killed evolution started from the stationary mass tends to zero.
hasSum_beforeReturn | Pre-return visit series equals a stationary mass ratio | For a finite stochastic matrix with nonnegative stationary mass μ, μ(r) > 0 and a positive-probability path from every state to the root r, the sum of the pre-return probabilities of being at y over all times equals μ(y)/μ(r).
meanVisits_eq | Mean visits to a subset before first return | In a finite stochastic chain with nonnegative stationary mass μ, μ(r) > 0 and a positive-probability path from every state to r, the expected number of visits to a subset B before the next return equals the stationary mass of B divided by μ(r), counting the initial root visit when r lies in B.
"""),
    "TraceKernel": (
        RETURN + " The visible set B determines the first-hit law, which includes time zero, "
        "and the trace kernel, which makes one transition before seeking its next visible state.",
        """
hitting_visible | The first hit from a visible starting state is immediate | If x is already in the visible set B, the first-hit probability at b is one when b is x and zero otherwise.
hitting_hidden | First-hit probabilities satisfy the hidden-state harmonic equation | If x is outside the visible set B, the first-hit probability of b in B from x is the one-step transition-weighted average of the first-hit probabilities from all possible next states.
hitting_sum | The visible-set first-hit law has total mass one | If B contains the accessible root, the first-hit probabilities from every starting state sum to one over B.
traceKernel_rowSum | Unit row sums of the first-hit trace | If B contains the accessible root, the trace transition probabilities from every visible state sum to one over B.
traceKernel_stationary | Restricted stationary mass for a first-hit trace | For any visible set B, the restriction to B of the original stationary mass is stationary under the first-hit trace kernel.
traceKernel_toRoot | Paths to the root in the first-hit trace | If B contains the accessible root, every visible state reaches the root along a path of positive-probability trace transitions.
trace_meanVisits | Trace mean visits before returning to the root | If B contains the accessible root, the mean number of visits to visible states before the next root return in the traced chain equals the stationary mass of B divided by the stationary mass of the root.
hitWithin_mono | Monotonicity of the finite-horizon first-hit law | For any visible set B, start x and visible destination b, the probability of first reaching B at b within n steps is nondecreasing in n.
tendsto_hitting | Limit of the finite-horizon first-hit law | For any visible set B, start x and visible destination b, the probability of first reaching B at b within n steps tends to the first-hit law at b from x as n tends to infinity.
"""),
    "TraceTower": (
        RETURN + " A harmonic extension averages boundary data against the first-hit law.",
        """
harmonic_unique | Uniqueness of harmonic extension from a visible set | If B contains the accessible root, two real functions that agree on B and satisfy the transition-weighted harmonic equation outside B agree at every state.
extend_visible | First-hit extension agrees with its boundary data | For any B and real boundary data on B, the first-hit extension returns the original data at each visible state.
extend_hidden | First-hit extension is harmonic at hidden states | For any B and real boundary data on B, the first-hit extension at a state outside B equals the transition-weighted average of its values at all one-step successors.
next_extend | One step of the extended observable equals a trace update | For any visible set B and real data on B, applying the original transition operator to its first-hit extension at a visible state gives the same value as applying the trace kernel to the visible data.
nested_hitting | First-hit law on nested visible sets | Take A contained in B and containing the accessible root. From any x in B, the first-hit law on A in the trace on B equals the original chain first-hit law on A.
trace_of_trace | Successive first-hit traces equal the direct trace | Take A contained in B and containing the accessible root. The first-hit trace on B followed by a trace on A agrees entry by entry with the direct trace on A.
common_window_agreement | Traces agree on a common nested visible set | If A contains the accessible root and is contained in both B and C, tracing through B down to A gives the same transition kernel on A as tracing through C down to A.
"""),
    "ChargedSpectrum": (
        "The model assigns real squared-mass readings μ to an additively written "
        "abelian charge group. The four-point condition equates the sum of single-charge "
        "readings with the sum of channel readings for every conserved four-charge tuple.",
        """
zero | A four-point spectrum vanishes at zero charge | If the real squared-mass readings satisfy the four-point condition, the reading at zero charge is zero.
even | A four-point spectrum is even in charge | If the real squared-mass readings satisfy the four-point condition, a charge and its negative have the same reading.
triple | Three-charge polarization identity from four-point data | Under the four-point condition, μ(x+y+z) + μ(x) + μ(y) + μ(z) equals μ(x+y) + μ(x+z) + μ(y+z) for any three charges x, y and z.
polar_comm | The polarization of a charge spectrum is symmetric | For any real readings on the charge group, the polarization (μ(x+y)−μ(x)−μ(y))/2 is symmetric in x and y.
polar_add | Additivity of the polarized four-point spectrum | If the readings satisfy the four-point condition, their polarization is additive in its first argument for all charges.
diagonal | The pairing recovers the four-point readings on its diagonal | If the real readings satisfy the four-point condition, the induced additive pairing B satisfies B(x,x) = μ(x) for every charge x.
diagonal_fourPoint | Pairing diagonals satisfy the four-point condition | The diagonal x ↦ B(x,x) of any real-valued biadditive pairing on the charge group satisfies the four-point condition.
polar_diagonal | Polarization recovers a symmetric charge pairing | For any symmetric real-valued biadditive pairing on the charge group, polarizing its diagonal recovers the pairing.
fourPoint_iff_unique_pairing | Four-point charge spectra are diagonals of unique symmetric pairings | Real readings on an abelian charge group satisfy the four-point condition exactly when they are the diagonal of a unique symmetric real-valued biadditive pairing.
integer_multiple | Charge mass readings scale quadratically under integer multiplication | For a spectrum satisfying the four-point condition, the reading at the integer multiple kx is k² μ(x) for every integer k and every charge x.
torsion_mass_zero | Four-point spectra vanish on torsion charges | In a spectrum satisfying the four-point condition, any charge killed by a nonzero integer has zero squared-mass reading.
quartic_fails | The quartic integer spectrum violates the four-point condition | The real reading k ↦ k⁴ on the additive group of integers fails the four-point condition.
"""),
    "WordGeometry": (
        "The m gap labels form a path in their natural order. An interval is a "
        "consecutive subset, including the empty subset for the recursion.",
        """
interval_univ | The full gap alphabet is an interval | For every natural m, the full set of m ordered gaps is consecutive.
interval_singleton | Every singleton gap set is an interval | For every gap a, the subset containing only a is consecutive.
erase_eq_split | Removing a gap splits the set into its left and right parts | For any set S of gaps and any gap a, removing a from S gives the union of the subsets of S strictly to the left and strictly to the right of a.
split_separated | The two sides of a removed gap are separated | For any set of gaps and any gap a, its parts strictly to the left and right of a are disjoint and have no adjacent vertices in the gap path.
left | The left part of an interval is consecutive | If S is an interval and a is any gap, the subset of S strictly to the left of a is an interval.
right | The right part of an interval is consecutive | If S is an interval and a is any gap, the subset of S strictly to the right of a is an interval.
left_ssubset | The left part at a member is a proper subset | If a belongs to S, its subset of gaps strictly to the left of a is a proper subset of S.
right_ssubset | The right part at a member is a proper subset | If a belongs to S, its subset of gaps strictly to the right of a is a proper subset of S.
interval_subset_split | A consecutive subset lies on one side of a separated split | If an interval I lies in the union of two disjoint gap sets with no cross adjacency, I lies entirely in one of those sets.
"""),
    "WordChain": (
        "The host states are words with no repeated letters and length strictly less "
        "than the size m of the finite gap alphabet. The list head is the latest letter.",
        """
card_letters | Letter-set cardinality of a host word | For every host word, the number of letters in its letter set equals the length of the word.
letters_ne_univ | A host word omits at least one gap label | The letter set of every host word is a proper subset of the full alphabet.
letters_nonempty | A nonempty host word has a nonempty letter set | If the list underlying a host word is nonempty, its letter set is nonempty.
exists_letters | Every proper gap subset is realized by a host word | For every proper subset S of the gap alphabet, there is a host word whose letter set is S.
child_length | One append adds exactly one letter | If v is a child of host word w, v has length one greater than w.
child_ne | A child word differs from its parent | If v is a child of host word w, v and w are distinct.
child_asymm | The host child relation is asymmetric | If v is a child of w, w cannot be a child of v.
parent_child | Nonempty host words are children of their parents | Each nonempty host word is a child of the word obtained from it by removing its head.
root_not_leaf | The empty word is not a leaf for at least two gaps | If m ≥ 2, the empty root word is not of the maximum length m−1 and hence is not a leaf.
kernel_append | Kernel weight of a word append | If v is a child of w, the word kernel entry from w to v is the append rate for the size m of the alphabet, for arbitrary slack data D and scale C.
kernel_erase | Kernel weight of a word erase | If v is the parent of w, the word kernel entry from w to v is the erase rate from w determined by the slack data D and scale C.
kernel_off_edge | Kernel entries away from word edges vanish | If two words are distinct and neither is a child of the other, the kernel entry between them is zero for arbitrary slack data and scale.
kernel_hold | Holding entry of the word kernel | The entry from a word to itself equals one minus the sum of the move weights from that word over all host states.
kernel_sum | The word kernel has unit row sums | For arbitrary slack data D and scale C, the word kernel entries from each initial host word sum to one over all target host words.
mass_child | Stationary weight ratio along a word edge | If v is a child of w, the algebraic word mass of v is the mass of w times the reciprocal of D(S)/C, with S the letter set of v.
mass_stationary | The word mass is invariant under the word kernel | If C and each nonempty proper subset slack D(S) are nonzero, updating the word masses by the word kernel leaves each mass unchanged.
sum_leaf_mass | Leaf masses sum to a scaled ordering sum | For m > 0, the total mass of the leaves is C raised to m−1 times the root ordering sum of D over the full alphabet.
sum_window_mass | Visible word masses sum to one plus the leaf total | For m ≥ 2, the mass in the visible root-and-leaf window is one plus C raised to m−1 times the root ordering sum of D over the full alphabet.
"""),
    "SpacetimeLorentz": (
        "The spatial momentum selects its direction and Euclidean magnitude for the axial "
        "velocity-jump chart. A directional boost mixes energy with the parallel momentum "
        "component and leaves the perpendicular component fixed.",
        """
velocityJump_iff_future_shell | The axial velocity-jump chart gives the 3+1 future mass shell | At positive redraw rate γ, an energy and spatial momentum (E,p) admit a strictly positive eigenfunction in the axial chart exactly when E > 0 and E² − |p|² = γ².
directionalBoost_preserves_square | A unit-direction boost preserves the Minkowski square | For every real rapidity and every unit spatial direction, the Cartesian boost preserves E² − |p|² for every energy and momentum pair.
directionalBoost_preserves_velocityJump | A unit-direction boost preserves the axial shell condition | For positive redraw rate γ, if a pair admits a strictly positive axial velocity-jump eigenfunction, its boost at any real rapidity in any unit spatial direction also admits one at the same γ.
"""),
    "SpacetimeVelocityJump": (
        "The reduced axial velocity-jump model has an axial direction cosine c in [−1,1], "
        "uniform redraw, and two phases. Its spectral parameter is E and its signed spatial tilt is q.",
        """
axialDoppler_pos | The axial denominator is positive above the streaming edge | If E > |q| and c lies in [−1,1], then E − qc is positive.
axialRedraw_reciprocal_square | Uniform axial average of the inverse Doppler square | If E > |q|, the uniform axial average of 1/(E−qc)² over direction cosines c in [−1,1] equals 1/(E²−q²).
axialEigenfunction_isPositive | Explicit positive eigenfunction on the axial shell | For γ > 0 and E > |q| with E²−q² = γ², the model's explicit two-phase axial eigenfunction is strictly positive and satisfies the eigenfunction equation at E.
axialPositiveEigenpair_iff_minkowski_of_above_streaming | Above the streaming edge, a positive eigenfunction is equivalent to the mass shell | At γ > 0 and E > |q|, the axial generator has a strictly positive eigenfunction at E exactly when E²−q² = γ².
axialPositiveEigenpair_above_streaming | Positive axial eigenfunctions lie above the streaming edge | At γ > 0, any strictly positive axial eigenfunction with eigenvalue E requires E > |q|.
axialPositiveEigenpair_iff_minkowski | The axial positive-eigenfunction criterion is the future mass shell | At positive redraw rate γ, a strictly positive eigenfunction exists at energy E and tilt q exactly when E > 0 and E²−q² = γ².
axialVelocityJump_shell | Explicit positive axial energy and eigenfunction | For γ > 0 and any real q, E = √(γ²+q²) satisfies E > |q| and E²−q² = γ², and the axial model has a strictly positive eigenfunction at E.
"""),
    "ParticleSpeciesSameMode": (
        "The finite matrices express measured port vectors as the columns of E. "
        "The compressed reading of a matrix T is E* T E, where E* is the conjugate transpose.",
        """
recover_mark_coordinates | The measured gram matrix recovers an invariant port operator | If T E = E B and an inverse Gram block G satisfies G(E* E) = I, then G E* T E equals B.
compression_square_gap | The square-compression gap equals the Gram matrix of leakage | If E* E = I and T is Hermitian, the difference E* T² E − (E* T E)² is L* L for L = (I − E E*) T E.
compression_square_eq_iff_invariant | Equality of the compressed squares detects invariance | If E* E = I and T is Hermitian, E* T² E equals (E* T E)² exactly when T E equals E(E* T E).
recover_marked_spectral_block | Recovering a marked block between two operator intertwiners | Suppose the left operator L is Hermitian, L E = E B and R E = E C. Then E* L M R E equals B* (E* M E) C for every mark matrix M.
"""),
    "ParticleDiracLineSourceLimit": (RESPONSE, """
finiteResponse_tendsto | Continuity of the finite square-free source response | If every local propagator block and every source block converges along a filter, the finite response matrix converges to the finite response built from the limit blocks.
sourcedInverse_tendsto | Convergence of the square-free sourced inverse | Suppose the local blocks satisfy D·G = 1 eventually along a filter and d·g = 1 for the limit blocks, and each propagator block G and source block W converges to g and w, respectively. Then the inverse of the sourced kinetic matrix converges to the corresponding inverse built from d and w.
sourcedResponse_tendsto_orders | Square-free response limit as an ordered source sum | Suppose D·G = 1 eventually along a filter, d·g = 1 in all limit blocks, and the empty-subset limit kinetic block is the identity. If each propagator block converges to g and each source block converges to the affine source formed from single-photon blocks V, the sourced inverse applied to the boundary spinor converges to the ordered-permutation response built from g, V and that spinor.
"""),
    "ParticleRootMassSpin": (SPIN, """
orbital_mass_flip | Root flip acts by the orbital partner switch | For each root bit, D5 spinor, orbital and pair of family indices, the specified root flip gives the orbital root with the orbital index shifted by two modulo four and the target family index.
hopRow_law | Directional hop rows are probability laws | For each direction and starting orbital, the hop row is nonnegative and sums to one over outgoing orbital and quarter-turn indices.
slopes_eq_spatial | Directional hop slopes give the Weyl spatial matrix | For every momentum, the sum of the three directional slopes weighted by its spatial components equals the Weyl spatial matrix.
spin_lie_bracket | Cyclic commutators of the integral spin matrices | For each direction index a modulo three, the commutator of twice-spin components a and a+1 equals 2i times the twice-spin component a+2.
spin_casimir | Casimir identity of the integral spin matrices | The sum of the squares of the three twice-spin matrices is three times the identity matrix.
rest_eq | Family-mode factorization of the mass row | For every family law and its mode, the rest-action matrix element equals the Weyl beta matrix element times the clock, family-mode gain and initial family-wave amplitude.
"""),
}

CURATED = {
    (module, declaration): (title, statement, context)
    for module, (context, entries) in REVIEWED.items()
    for line in entries.strip().splitlines()
    for declaration, title, statement in [line.split(" | ")]
}


def _prose(text):
    return " ".join(text.split())


def theorem_title(name):
    """Render a Lean identifier as a fallback title for a documented declaration."""
    words = name.replace("_", " ")
    words = re.sub(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", " ", words)
    return words[:1].upper() + words[1:]


REUSE = {
    ("BeamNormalAsymmetry", "sin_pos"): "Real.sin_pos_of_pos_of_lt_pi",
}

# Give Lean applications semantic names before rendering relations. The argument
# count is part of the template and protects the meaning of partial applications.
TERMS = {
    "ParticleWalk": (WALK, {
        "W.kernel": ("the transition probability from {} to {}", 2),
        "W.stepProb": ("the probability of moving from {1} to {2} in {0} steps", 3),
        "W.Reaches": ("{} can reach {}", 2),
        "(W.orbitFinset {})": ("the finite update orbit of {}", 1),
    }),
    "TraceKernel": (
        RETURN + " The first-hit law includes time zero. A trace update first steps "
        "once under the original kernel, then seeks its next state in B.",
        {
            "M.hitWithin B": ("the probability of first hitting B at {2} within {0} steps from {1}", 3),
            "M.hitting B": ("the probability of first hitting B at {1} from {0}", 2),
            "M.traceKernel B": ("the trace transition probability from {} to {}", 2),
        },
    ),
}
_ATOM = r"(?:[^\W\d]\w*|\d+)"
_BINDER = r"\(([^()]*)\)|\{([^{}]*)\}|\[([^\[\]]*)\]"
_RELATIONS = {
    "=": "equals",
    "≠": "differs from",
    "<": "is less than",
    "≤": "is at most",
    "∈": "belongs to",
    "∉": "lies outside",
}


def _render_term(expression, terms):
    if re.fullmatch(_ATOM, expression):
        return expression
    for head, (text, arity) in terms.items():
        # Parenthesized Lean patterns describe an explicitly enclosed term.
        if "{}" in head:
            match = re.fullmatch(re.escape(head).replace(r"\{\}", f"({_ATOM})"), expression)
            if match:
                return text.format(*match.groups())
            continue
        match = re.fullmatch(re.escape(head) + (rf" ({_ATOM})" * arity), expression)
        if match:
            return text.format(*match.groups())
    match = re.fullmatch(rf"\(∑ ({_ATOM}) : B, (.+)\)|∑ ({_ATOM}), (.+)", expression)
    if match:
        within, value, state, other = match.groups()
        term = _render_term(value or other, terms)
        if term:
            scope = f"visible states {within} in B" if within else f"states {state}"
            return f"the sum over {scope} of {term}"
    return None


def _render_relation(expression, terms):
    if expression.endswith(".Nonempty"):
        subject = _render_term(expression.removesuffix(".Nonempty"), terms)
        return f"{subject} is nonempty" if subject else None
    match = re.fullmatch(r"(.+?) (=|≠|<|≤|∈|∉) (.+)", expression)
    if not match:
        return _render_term(expression, terms) if expression.startswith("W.Reaches ") else None
    lhs, operator, rhs = match.groups()
    left, right = _render_term(lhs, terms), _render_term(rhs, terms)
    if left is None or right is None:
        return None
    if lhs == "0" and operator in {"<", "≤"}:
        return f"{right} is {'positive' if operator == '<' else 'nonnegative'}"
    return f"{left} {_RELATIONS[operator]} {right}"


def _signature_metadata(module, name, signature):
    if module not in TERMS:
        return None
    context, terms = TERMS[module]
    variables, assumptions = [], []
    remainder = signature.strip()
    while match := re.match(_BINDER, remainder):
        if match[3] is not None:
            return None
        names, separator, meaning = (match[1] or match[2]).partition(" : ")
        if not separator or not all(re.fullmatch(_ATOM, word) for word in names.split()):
            return None
        kind = {
            "X": ("a walk state", "walk states"),
            "Ω": ("a chain state", "chain states"),
            "B": ("a visible state in B", "visible states in B"),
            "ℕ": ("a natural step count", "natural step counts"),
        }.get(meaning)
        if kind:
            names = names.split()
            variables.append(f"{' and '.join(names)} be {kind[len(names) > 1]}")
        elif condition := _render_relation(meaning, terms):
            assumptions.append(condition)
        else:
            return None
        remainder = remainder[match.end():].lstrip()
    if not remainder.startswith(": "):
        return None
    conclusion = remainder[2:]
    claim = _render_relation(conclusion, terms)
    if not claim or not any(head.strip("()").split()[0] in conclusion for head in terms):
        return None
    if module == "ParticleWalk" and name not in {"kernel_nonneg", "kernel_symm"}:
        context += " The state space is finite."
    lead = f"Let {' and '.join(variables)}. " if variables else ""
    if assumptions:
        lead += f"Assume {' and '.join(assumptions)}. "
    return theorem_title(name), f"{lead}Then {claim}." if lead else claim.capitalize() + ".", context


_TOKEN = re.compile(r"\d+(?:\.\d+)?|[^\W\d]\w*(?:['.][\w']+)*['′]*|∃!|[()+*/{}^,.:\[\]∀∃∈∉≤≥<>≠=∑∏∧∨↔→−⊂⊆¬|-]")
_OPEN = {"(": ")", "[": "]", "{": "}"}
_TYPE_WORDS = {"ℝ": "the real numbers", "ℂ": "the complex numbers",
               "ℤ": "the integers", "ℕ": "the natural numbers", "Bool": "the booleans"}
_BUILTINS = {
    "Real.exp": "exp", "Real.sqrt": "√", "Real.cos": "cos", "Real.sin": "sin",
    "Real.tan": "tan", "Real.sinh": "sinh", "Real.cosh": "cosh", "Real.tanh": "tanh",
    "Real.pi": "π", "Real.log": "log", "abs": "absolute value",
    "Complex.exp": "exp", "Complex.I": "i", "Finset.univ": "the full finite set",
}
_COMPARE = {**_RELATIONS, ">": "is greater than", "≥": "is at least",
            "⊆": "is a subset of", "⊂": "is a proper subset of"}


def _balanced_tokens(source):
    """Tokenize the supported syntax, nesting delimiter groups before parsing."""
    stack = [[]]
    ends = []
    pos = 0
    for match in _TOKEN.finditer(source):
        if source[pos:match.start()].strip():
            return None
        token = match[0]
        pos = match.end()
        if token in _OPEN:
            stack.append([])
            ends.append(token)
        elif token in _OPEN.values():
            if not ends or _OPEN[ends[-1]] != token:
                return None
            group = stack.pop()
            stack[-1].append((ends.pop(), group))
        else:
            stack[-1].append(token)
    if ends or source[pos:].strip():
        return None
    return stack[0]


def _index(tokens, choices, reverse=False):
    indices = range(len(tokens) - 1, -1, -1) if reverse else range(len(tokens))
    return next((i for i in indices if isinstance(tokens[i], str) and tokens[i] in choices), None)


def _domain(tokens, symbols, types):
    if tokens in (["Type", "*"], ["Type"]):
        return "an arbitrary type"
    if len(tokens) == 1 and isinstance(tokens[0], str):
        return _TYPE_WORDS.get(tokens[0]) or (tokens[0] if tokens[0] in types else None)
    if len(tokens) == 2 and all(isinstance(token, str) for token in tokens):
        name, argument = tokens
        domain = _TYPE_WORDS.get(argument, argument if argument in types else None)
        if argument in symbols or argument.isdecimal():
            if name == "Fin":
                return f"the indices from 0 through {argument}−1"
            if name == "ZMod":
                return f"the integers modulo {argument}"
        if name in {"Set", "Finset"} and domain:
            return f"the {'finite ' if name == 'Finset' else ''}subsets of {domain}"
    arrow = _index(tokens, {"→"})
    if arrow is not None:
        start = _domain(tokens[:arrow], symbols, types)
        end = _domain(tokens[arrow + 1:], symbols, types)
        if start and end:
            return f"the functions from {start} to {end}"
    return None


class _Formula:
    """Render a strict subset of Lean propositions as ordinary mathematical prose."""

    def __init__(self, definitions):
        self.definitions = definitions
        self.types = set()
        self.used = set()

    def term(self, tokens, symbols):
        if not tokens:
            return None
        if tokens[0] in ("∑", "∏"):
            comma = _index(tokens, {","})
            if comma is None or comma < 2 or not isinstance(tokens[1], str):
                return None
            var = tokens[1]
            noun = "sum" if tokens[0] == "∑" else "product"
            restriction = self.scope(tokens[2:comma], symbols)
            value = self.term(tokens[comma + 1:], symbols | {var})
            if restriction is not None and value:
                return f"the {noun} over {var}{restriction} of {value}"
            return None
        for operators in ({"+", "-", "−"}, {"*", "/"}, {"^"}):
            i = _index(tokens, operators, reverse=True)
            if i:
                left, right = self.term(tokens[:i], symbols), self.term(tokens[i + 1:], symbols)
                op = {"*": "·", "-": "−", "^": "^"}.get(tokens[i], tokens[i])
                return f"{left} {op} {right}" if left and right else None
        if tokens[0] in ("-", "−"):
            value = self.term(tokens[1:], symbols)
            return f"−{value}" if value else None
        head = tokens[0]
        if isinstance(head, tuple):
            delimiter, inner = head
            if len(tokens) == 1 and delimiter == "(":
                value = self.term(inner, symbols)
                return f"({value})" if value else None
            return None
        if head in self.definitions and head not in symbols:
            self.used.add(head)
        elif not (head in symbols or head in _BUILTINS or re.fullmatch(r"\d+(?:\.\d+)?", head)):
            return None
        symbol = _BUILTINS.get(head, head)
        if len(tokens) == 1:
            return symbol
        arguments = [
            self.term(token[1], symbols) if isinstance(token, tuple) and token[0] == "("
            else self.term([token], symbols)
            for token in tokens[1:]
        ]
        if not all(arguments):
            return None
        return f"{symbol}({', '.join(arguments)})"

    def scope(self, tokens, symbols):
        if not tokens:
            return ""
        if tokens[0] == ":" and (domain := _domain(tokens[1:], symbols, self.types)):
            return f" in {domain}"
        if tokens[0] == "∈" and (set_term := self.term(tokens[1:], symbols)):
            return f" in {set_term}"
        return None

    def proposition(self, tokens, symbols):
        if not tokens:
            return None
        if len(tokens) == 1 and isinstance(tokens[0], tuple) and tokens[0][0] == "(":
            clause = self.proposition(tokens[0][1], symbols)
            return f"({clause})" if clause else None
        if tokens[0] in ("∀", "∃", "∃!"):
            comma = _index(tokens, {","})
            if comma is None:
                return None
            declaration = tokens[1:comma]
            cut = _index(declaration, {":", "∈"})
            names = declaration if cut is None else declaration[:cut]
            if not names or not all(isinstance(var, str) and re.fullmatch(_ATOM, var) for var in names):
                return None
            scope = self.scope([] if cut is None else declaration[cut:], symbols)
            inner = self.proposition(tokens[comma + 1:], symbols | set(names))
            quantifier = {"∀": "for every", "∃": "there exists", "∃!": "there exists a unique"}[tokens[0]]
            if scope is not None and inner:
                return f"{quantifier} {' and '.join(names)}{scope}, {inner}"
            return None
        for operators in ({"↔"}, {"→"}, {"∨"}, {"∧"}):
            i = _index(tokens, operators)
            if i is not None:
                lhs, rhs = self.proposition(tokens[:i], symbols), self.proposition(tokens[i + 1:], symbols)
                if not lhs or not rhs:
                    return None
                if tokens[i] == "→":
                    return f"if {lhs}, then {rhs}"
                conjunction = {"↔": "if and only if", "∨": "or", "∧": "and"}[tokens[i]]
                return f"({lhs}) {conjunction} ({rhs})"
        if tokens[0] == "¬":
            inner = self.proposition(tokens[1:], symbols)
            return f"it is false that {inner}" if inner else None
        i = _index(tokens, _COMPARE)
        if i is not None:
            lhs, rhs = self.term(tokens[:i], symbols), self.term(tokens[i + 1:], symbols)
            if lhs and rhs:
                return f"{lhs} {_COMPARE[tokens[i]]} {rhs}"
            return None
        if isinstance(tokens[0], str) and tokens[0] in self.definitions and tokens[0] not in symbols:
            term = self.term(tokens, symbols)
            return f"{term} holds" if term else None
        return None


def _defined_symbols(source):
    # Documented definitions provide names and meanings without guessing from identifiers.
    definitions, duplicate_names = {}, set()
    for match in re.finditer(
        r"(?ms)^/--\s*((?:(?!-/).)+?)\s*-/\s*"
        r"(?:noncomputable\s+)?(?:def|abbrev)\s+([\w']+)", source
    ):
        if match[2] in definitions:
            duplicate_names.add(match[2])
        definitions[match[2]] = _prose(match[1])
    return {name: doc for name, doc in definitions.items() if name not in duplicate_names}


def _generic_signature_metadata(name, signature, source):
    context = _source_context(source)
    tokens = _balanced_tokens(signature)
    if not tokens or not context:
        return None
    renderer = _Formula(_defined_symbols(source))
    symbols, parameters, assumptions = set(), [], []
    i = 0
    while i < len(tokens) and isinstance(tokens[i], tuple):
        delimiter, binder = tokens[i]
        cut = _index(binder, {":"})
        if delimiter == "[":
            concepts = {
                "Fintype": "is finite", "DecidableEq": "has decidable equality",
                "AddCommGroup": "is an additive abelian group",
                "Field": "is a field",
            }
            if (
                len(binder) != 2 or not all(isinstance(term, str) for term in binder)
                or binder[0] not in concepts or binder[1] not in symbols
            ):
                return None
            assumptions.append(f"{binder[1]} {concepts[binder[0]]}")
            i += 1
            continue
        if cut is None or cut == 0:
            return None
        names, annotation = binder[:cut], binder[cut + 1:]
        if not all(isinstance(var, str) and re.fullmatch(_ATOM, var) for var in names):
            return None
        if domain := _domain(annotation, symbols, renderer.types):
            parameters.append(f"{' and '.join(names)} from {domain}")
            symbols.update(names)
            if domain == "an arbitrary type":
                renderer.types.update(names)
        elif assumption := renderer.proposition(annotation, symbols):
            assumptions.append(assumption)
        else:
            return None
        i += 1
    if i >= len(tokens) or tokens[i] != ":":
        return None
    claim = renderer.proposition(tokens[i + 1:], symbols)
    if not claim:
        return None
    lead = f"Choose {', '.join(parameters)}. " if parameters else ""
    if assumptions:
        lead += " ".join(f"Assume {assumption}." for assumption in assumptions) + " "
    notes = [f"Source definition of {symbol} — {renderer.definitions[symbol]}"
             for symbol in sorted(renderer.used)]
    statement = f"{lead}Then {claim}." if lead else claim[:1].upper() + claim[1:] + "."
    return theorem_title(name), statement, " ".join([context, *notes])


def _source_context(source):
    module_doc = re.search(r"(?ms)^/-!\s*(.*?)\s*-/", source)
    if not module_doc:
        return ""
    body = re.sub(r"(?m)^#+\s+[^\n]+\n?", "", module_doc[1]).strip()
    first = _prose(re.split(r"\n\s*\n|\n\s*[*-]\s+", body, maxsplit=1)[0])
    return first if first.endswith(".") else ""


def _documented_metadata(source, lines, candidate, identifier):
    name = identifier.rsplit(".", 1)[-1]
    start = int(candidate["start_line"])
    selection = int(candidate.get("selection_start_line") or start)
    if not 1 <= start <= selection <= len(lines):
        raise ValueError(f"{name}: refresh the archive source coordinates")
    prefix = "\n".join(lines[:selection])
    doc = re.search(
        r"(?ms)/--\s*((?:(?!-/).)+?)\s*-/\s*"
        r"(?:@\[[^\n]+\]\s*)?(?:(?:protected|noncomputable)\s+)?"
        rf"(?:theorem|lemma)\s+{re.escape(identifier)}(?![\w'])[^\n]*\Z",
        prefix,
    )
    if not doc:
        raise ValueError(f"{name}: write reviewed metadata or supply an original theorem docstring")
    statement = _prose(doc[1])
    context = _source_context(source)
    if not (
        context
        and statement.endswith(".")
        and re.match(r"(?:For (?:any|all|each|every|a|an)\b|If\b|Whenever\b)", statement)
        and re.search(
            r"\b(?:equals?|if and only if|precisely when|is|are|has|have|tends?|converges?)\b",
            statement,
        )
        and not re.search(
            r"(?i)\b(?:above|below|previous|specified|corresponding|sorry|todo)\b",
            statement,
        )
        and not re.search(r"(?i)\b(?:above|below|previous|sorry|todo)\b", context)
        and not re.search(r"(?m)^\s*[*-]\s+", doc[1])
    ):
        raise ValueError(f"{name}: review the theorem docstring and add a self-contained claim and model context")
    return theorem_title(name), statement, context


def metadata(candidate, repo):
    """Return verified-source metadata or raise ValueError for editorial review."""
    declaration = candidate["declaration"]
    name = declaration.rsplit(".", 1)[-1]
    module = candidate["module"].rsplit(".", 1)[-1]
    archive = (Path(repo) / "original-lean-4.24").resolve()
    relative = Path(candidate["source"])
    source_path = (archive / relative).resolve()
    if (
        relative != Path("MarkovScattering") / f"{module}.lean"
        or not source_path.is_relative_to(archive / "MarkovScattering")
        or "foundation" in module.lower()
    ):
        raise ValueError(f"{declaration}: use a source in the original MarkovScattering archive")
    try:
        source = source_path.read_text(encoding="utf-8")
    except OSError as exc:
        raise ValueError(f"{declaration}: restore the original archive source {relative}") from exc
    lines = source.splitlines()
    selection = int(candidate.get("selection_start_line") or candidate["start_line"])
    if not 1 <= selection <= len(lines):
        raise ValueError(f"{declaration}: refresh the archive declaration coordinates")
    header = re.search(r"\b(?:theorem|lemma)\s+([\w.']+)", lines[selection - 1])
    if not header or not (declaration == header[1] or declaration.endswith("." + header[1])):
        raise ValueError(f"{declaration}: refresh the archive declaration coordinates")
    reviewed = CURATED.get((module, name))
    end = int(candidate.get("end_line") or selection)
    declaration_body = _prose("\n".join(lines[selection - 1:end])[header.end():])
    signature, _, proof = declaration_body.partition(":=")
    direct_library = re.fullmatch(
        r"\s*(?:by exact )?((?:Real|Complex|Nat|Int|Finset|List|Matrix|ZMod)\.[\w.']+)"
        r"(?: [^\W\d]\w*['′]*)*\s*",
        proof,
    )
    reuse = REUSE.get((module, name)) or (direct_library[1] if direct_library else None)
    if reuse:
        raise ValueError(f"{declaration}: reuses Mathlib theorem {reuse} directly")
    rendered = (
        reviewed or _signature_metadata(module, name, signature)
        or _generic_signature_metadata(name, signature, "\n".join(lines[:selection - 1]))
    )
    title, statement, context = rendered or _documented_metadata(source, lines, candidate, header[1])
    return {
        "theorem_title": title,
        "natural_language_statement": statement,
        "explanation": context,
    }
