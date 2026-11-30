# Matter-line kernel and permutohedron geometry

`matter_line` implements claims C1, C2, C4 and C5 of
`research/2026-11-qed-line-geometry/BRIEF.md` in exact rational arithmetic
(complex entries are pairs `["re","im"]`). Every claim is **conjectural** until its
tests pass; no novelty is asserted. Conventions: metric (+,-,-,-), components
(t,x,y,z), Dirac representation, `a_slash = a_mu gamma^mu`.

Status of the objects: the skeleton (`matter:"skeleton"`, V=1, W=0) is the canonical function of the permutohedron realization
(valid for all c_ij<0 and p^2=m^2). The scalar and spinor kernels are (Clifford-valued) rational functions with poles on its facets and
multiplicative facet residues; they are not themselves a positive geometry or a canonical form. For real photons on an on-shell line with physical ends the signs are mixed (sum c_ij = (p-p')^2 <= 0), so the polytope is not the right object there: the skeleton is then the canonical function of a signed chain (`geometry` with `chain:true`, below) whose support the physical point rarely meets: for real photons on an on-shell line the point lies in the support in 0 of 2658 (n = 2, proved never), 0 of 2492 (n = 3), 3 of 1183 (n = 4) and 4 of 458 (n = 5) study samples, and in 15 of 300 referee samples at n = 4 (the rate depends on the sampler); at n = 4 the chain has a coefficient of modulus 2 or 3 in 137 of 300 referee samples (`research/2026-11-physical-chain/README.md`). The functions are used by continuation. Scope of C3: p^2=m^2 only; the scalar kernel is the scalar-QED diagram sum by construction.

The kernel is computed **only** by the C2 face-lattice recursion over subsets
(a 2^n dynamic programme): `K_empty=1`,
`K_S = sum_{i in S} V_i(P_{S\i}) K_{S\i}/X~_{S\i} + sum_{i<j in S} W_ij K_{S\{i,j}}/X~_{S\{i,j}}`,
with `X~_empty=1`, `X_T=(p-k_T)^2-m^2`, scalar `V=e.(2P-k)`, spinor
`V=e.(2P-k)-[k_slash,e_slash]/2`, contact `W=-2 e_i.e_j` (`matter:"skeleton"` is V=1, W=0).
The op contains no first-order Feynman rule (no chains of `(P_slash+m)/X`).
A subset of emissions with a zero intermediate `X_T` (T nonempty, proper) is rejected as a pole.

## Request
`{"op":"matter_line","action":A,"matter":"spinor"|"scalar"|"skeleton","mass":"m","p":[4],"emissions":[{"k":[4],"e":[4]},...]}`
Rationals are strings; subsets are 1-based. `p` need not be on shell for `kernel`, `residue`, `ward`, `geometry`, `kinematics`; the per-ordering chain identity with mu^2 (`ordered_chain`) and `vertex` require p^2 = m^2 (off shell the identity gains an extra -(p^2-m^2) e_1 term; both guard it). The identity is a statement about the four-dimensional numerator scheme, not a D-dimensional Clifford identity. Unknown fields rejected.

* `kernel`: spinor returns `matrix` (4x4, `["re","im"]`) for `K_n(p)(p_slash+m)`; scalar and
  skeleton return `value`. Also `X`: all nonempty subsets. Up to **8** emissions.
* `residue` (+`subset`): `K_{S^c}(P_S) K_S(p)` (p_slash+m), the coefficient of `1/X_S` in `K_n` (C4); also `X_subset`.
* `ward` (+`index`): kernel with `e_i := k_i`; zero for physical photons and `p'^2=m^2` (C5).
* `geometry`: `{"n","c":[[...]],"a":[...]}` (c symmetric n x n, only i<j used, **all c_ij<0**) or
  momenta (`p` on shell). Coordinates are `a_1..a_{n-1}`, `a_n` eliminated by `X_[n]=0`.
  Returns halfspaces, sigma-vertices, `inside`, `f_vector` (from the face lattice, expected
  first n!, last 2^n-2), `canonical_function` (vertex sum, the canonical function of the skeleton), `engine` (f-vector, vertex and facet match
  to the general polytope engine `geometry.py`), `engine_canonical_function` with
  `canonical_functions_equal`, and `facet_factorization`: per facet the vertex-sum residue vs
  `Omega_|S| * Omega_{n-|S|}` at an exact facet point and the engine's `X_S*Omega` near the facet
  (`delta`, default 1e-8; relative error is O(delta)). Optional `facet` restricts to one subset,
  `engine:false` skips the engine. **Caps:** n<=6 for geometry; the engine canonical function and
  facet limits only for n<=5 (the engine's 256-vertex output limit; P_6 has 720 vertices).
  Physical emissions on an on-shell line with positive-energy ends do not have all c_ij = 2 k_i.k_j >= 0 (sum c_ij = (p-p')^2 <= 0; for real photons sign c_ij = eps_i eps_j, eps = +1 outgoing, -1 incoming): use `chain:true` for those signs; the polytope claims need all c_ij < 0 (or all > 0 for the reflected region).
* `geometry` with `"chain": true` (additive; study `research/2026-11-physical-chain/`): any signs of c_ij, n<=6. Without `chain` the request,
  its result and its error for c_ij >= 0 are exactly as before (regression test `SignedChainGeometry`). With `chain` and every c_ij < 0 the old
  result gains a `chain` key; otherwise the result has `mode: "signed_chain"` and no `f_vector`, `facet_factorization` or `engine_canonical_function`
  (there is no permutohedron; for every c_ij > 0 an `engine_reflected` check compares with the reflected region {X_S <= 0}, factor (-1)^(n-1)).
  `chain` reports the Lawrence-Varchenko chain of the skeleton: `xi` (optional, n-1 rationals, polarizing vector in a_1..a_{n-1}; default
  deterministic generic; a non-generic xi is an error), per ordering its `orientation` (eps_r = sign of xi on the dual-basis edge) and `sign`
  (prod eps_r), `coefficient_at_point` (chain value at `a` or at the vertex centroid, null on a wall or off X_[n]=0) and `in_support`.
  Definition: f = sum_sigma s_sigma 1[eps_r X_sigma(1..r) > 0], and 1/prod_r X_sigma(1..r) = s_sigma times the positive canonical function of
  that cone, so the skeleton is sum f-weighted canonical functions of arrangement cells. `chain_scan: true` (n<=4) enumerates the cells of the
  arrangement {X_S = 0} that touch an arrangement vertex (exact; all local orthants at simple vertices, random directions at degenerate ones;
  non-generic c with a vanishing cut sum is reported as `skipped`) and returns the coefficient histogram, `max_abs_coefficient`, unbounded cells
  with nonzero coefficient, the nonzero cells, and (unless `engine:false`) the general polytope engine's sum f * Omega(cell) at the point against
  the vertex sum. Status: the all-negative and all-positive chains are proved (P1); for mixed signs the chain is tested, not proved: compact
  support and xi independence held in every test, the coefficient range {-1,0,1} held for n<=3 and FAILS at n=4 (coefficient +-2, magnitude
  dependent), see `research/2026-11-physical-chain/PROPOSITION.md`. Importable core: `scientific/signed_chain.py`.
* `kinematics` (`n`, `mass`, `seed`, flags `final_on_shell`, `off_shell`, `arbitrary_e`,
  `off_shell_p`): seeded rational data. p from the rational hyperboloid
  `p/m=((1+Q)/(1-Q), 2q/(1-Q))`, null `k` from rational stereographic points, spatial-transverse `e`;
  `final_on_shell` solves the last photon's scale (linear) so `p'^2=m^2`. Returns checks.

Results are exact (`exact:true`). Tests (`test_matter_line.py`) compare the recursion with the explicit
ordered-set-partition sum, the Ward identity, residues with exact near-facet limits, geometry with
the engine, and n=1 closed forms.

**Per-ordering chain with mu^2 (importable; not a worker action).** `ordered_chain(m, p, ks, es, mu2)` returns the spinor chain `K_n` for one ordering
(compositions into blocks of size 1 and 2), with `mu2[r]` the extra-dimensional square of line segment r (`mu2[0] = 0`, `mu2[n]` unused), four-dimensional slashes and
`X_r = P_r^2 - mu2[r] - m^2`; the ordered contact term `-eslash_r eslash_{r-1}` carries `(1 + mu2[r-1]/X_{r-1})`. `K_n (pslash+m)` equals the first-order chain exactly.
`ordered_residue(..., j)` is the corrected facet residue at `X_j = 0`: `K_{>j}(P_j) K_{<=j}(p) + nu_j E_{>j}(P_j) eslash_j K_{<j}(p)/X~_{j-1}` (all times `pslash+m`), `nu_j = mu2[j]`;
the BRIEF's "same factor" does not apply to a residue. The subset recursion above is unchanged (its scalar contact `W` is the mu^2 = 0 sum of both orderings).
Proof and tests: `research/2026-11-consolidation/PROPOSITION.md`, `test_matter_line.py::OrderedChainMu2`.

## Action `vertex` (claim F3; numeric, `exact:false`; `scientific/line_loop.py`)
One massive line (mass m), one internal photon (Feynman gauge, loop momentum l, photon mass lambda or dimensional IR regulator) and one external probe of momentum q = p' - p between the photon's two ends.
**Scope: the one-particle-irreducible ordering only (photon emitted, probe, photon absorbed). The external-leg self-energy orderings (photon on an outer leg) are excluded; F1 is the vertex correction delta F1 = F1 - 1, not renormalized** (no wave-function renormalization, no counterterm).
Request: `mass`; `p`, `p_prime` (four components each, exact rational strings, exactly on shell; a component may be `[re,im]`, which turns the second-order chain off because the chain is real-rational); optional `alpha` (default 1/137.035999084), `regulator` (`photon_mass` default, `dim`), `dps` (15..200, default 30), `mu2` (renormalization scale, default 1), `verify` (default true: repeat at dps+10 for `error_estimate`), `second_order` (default true), `mu2_samples`, `tolerance`.
Method: the matrix (p'+m) N (p+m), N^nu = gamma^rho (P2+m) gamma^nu (P1+m) gamma_rho, P1 = p-l, P2 = p'-l, is built (a) from a first-order chain written in `line_loop.py` and (b) from `ordered_chain` with mu^2 on both internal segments, times X1 X2 (p+m); they are compared exactly at sample l and several mu^2 (`agreement`). Three traces give polynomials in l.p, l.p', l.l, fitted exactly and checked at further points; a Passarino-Veltman reduction (D-dimensional, written here) maps them onto `one_loop` A0, B0, C0 (documented `scalar_integral`); it is tested against `one_loop.tensor_integral`. The numerator algebra is four-dimensional (l.l = l^2 + mu^2: the integral of mu^2 is the rational term of one_loop's rule). Decomposition between on-shell spinors: gamma^nu F1 + i sigma^{nu rho} q_rho F2/(2m) = (F1+F2) gamma^nu - F2 (p+p')^nu/(2m); F2 = -(alpha/4pi) 2m B, F1 = (alpha/4pi)(A + 2m B) for T[N^nu] = A gamma^nu + B (p+p')^nu + C q^nu (C must vanish: `q_structure_coefficient`).
Output: `F2` (finite; `F2_divergent_slots` must be zero), `F1` with `uv_pole` (coefficient of 1/eps), `log_lambda2` (IR coefficient) and `finite` for `photon_mass` (`eps_m2`, `eps_m1` = UV+IR, `finite` for `dim`), marked `scheme_dependent: ["finite"]`; `agreement` (first order vs second order), `error_estimate`/`tolerance`/`tolerance_met` (dps vs dps+10 and exact agreement; not an independent check), `timing`, `scalar_integrals`.
Limits: q = 0 (p' = p) is refused (the Pauli term vanishes and the projector is singular): take small q^2 for F2(0). For 0 < q^2 < 4m^2 the momenta are complex (give `[re,im]`), so only the first-order chain runs there. Tests: `scientific/test_line_loop.py`; recipe `recipes/vertex_correction`; study `research/2026-11-consolidation/vertex/`.

## Scheme `fdh` and renormalization (claims G1, G2 of `research/2026-11-moller-nlo-qed/BRIEF.md`; conjectural)
`vertex` takes `scheme`: `four_dim` (default, the scheme above) or `fdh`. In `fdh` a loop-carrying fermion numerator is `Pslash_4 + i mu gamma5 + m` (so `(Pslash - m)(Pslash + m) = P^2 - m^2` in D dimensions), photon indices are contracted in four dimensions, and the numerator `mu^2` is integrated as `l4^2 - l^2` (the loop-integral entry is the `(4-D) C00` rational term; odd powers of `mu` integrate to zero). The numerators are fitted to `{1, x, y, z, x^2, xy, y^2, mu^2, mu}` (x = l.p, y = l.p', z = l.l four-dimensional).
Chains (importable from `line_loop`): `fdh_first_order`, `fdh_ordered_chain(m, p, ks, mus, es)`, `fdh_chain_residual`. Exact statement, checked for n = 2, 3, every ordering, five random Gaussian-rational points with rational `mu`: `prod_{r<n} X_r K_n (pslash+m)` equals the first-order chain, with `X_r = P_r^2 - mu_r^2 - m^2` and **no** `(1 + mu^2/X)` factor, provided each leaf's spin term is `-(1/2)[kslash + i mu_k gamma5, eslash]`. With the plain `kslash` or with the `four_dim` contact factor it fails. The chain is Gaussian-rational, so `fdh` second-order checks also run at complex momenta.
`renormalize: true` (photon mass only) adds `F1_at_q0` (`delta F1(0)` evaluated at `q = 0`, p' = p: the trace `p^nu tr[(p+m) N_nu (p+m)]` is integrated over `1/(D0 D1^2)` as `d/dM^2` of the two-point tensor integrals, using `d B0/dM^2 = (1/2m^2) ln(lambda^2/m^2)` on shell), `delta_Z1 = -delta F1(0)`, and `F1R = F1(q^2) - F1(0)` with `ir_coefficient` (= `log_lambda2` slot) and a vanishing `uv_pole`. `F1R` is the same in both schemes (the schemes differ by the constant -alpha/4pi in `F1`).
Action `self_energy` (`mass`, `alpha`, `dps`, `mu2`, `verify`; photon mass): `Sigma = (alpha/4pi)[pslash S_V + m S_S]`, `S_V = -2(B0 - B1)`, `S_S = 4 B0`, `delta_m = Sigma(m) = m_pole - m_bare`, `delta_Z2 = d Sigma/d pslash` on shell (`dB0/dp^2 = -(1/m^2)(1 + (1/2) ln(lambda^2/m^2))`). The self-energy is the same in both schemes. Results: `research/2026-11-moller-nlo-qed/vertex/` (`results.json`, `NOTES.md`, independent `reference.py`).

