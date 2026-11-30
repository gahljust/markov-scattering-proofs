# Two-line photon exchange (`photon_exchange`)

Implements claims C6 and C7 of `research/2026-11-qed-line-geometry/BRIEF.md` on top of the
`matter_line` kernel ([matter-line.md](matter-line.md)); it imports that kernel and re-implements no
Feynman rule. Every claim is **conjectural** until its tests pass; no novelty is asserted.
Setting: line A (mass `mass_A`, incoming `p_A`) emits `photons[i].q`; line B (`mass_B`, `p_B`) absorbs them
(B's emissions are `-q_i`). Conventions: metric (+,-,-,-), components (t,x,y,z), Dirac representation.

## Exact actions (`exact:true`, rational strings, up to 4 photons)
* `integrand`: `(1/n!) prod_i 1/q_i^2 * K^A{mu..} K^B_{mu..}`, Feynman gauge, metric contraction, no
  couplings or `i`. Returns `skeleton` (`Omega(P_n^A) Omega(P_n^B)/(n! prod q^2)`, V=1, W=0), `X_A`, `X_B`, and
  for `matter` spinor: `matrix`, a 16x16 complex-rational matrix (rows `(a,b)`, columns `(c,d)`, index
  `4a+b`) of `sum_mu eta.. [K^A(pslash_A+m_A)]_{ac}[K^B(pslash_B+m_B)]_{bd}`; with `spinors:{A:{left,right},B:{...}}`
  (4 complex entries each, `[re,im]` or rational) the contraction `[l_A^T K^A r_A][l_B^T K^B r_B]` instead.
  `scalar` returns `value`. The contraction sums over unit-vector polarizations: 4^n kernel evaluations per line.
* `cut` (+`subset` S, 1-based, proper): coefficient of `1/(X^A_S X^B_S)`, `X^A_S=(p_A-q_S)^2-m_A^2`,
  `X^B_S=(p_B+q_S)^2-m_B^2`, i.e. `(1/n!prod q^2) sum_mu [K^A_{S^c}(P_S)K^A_S(p_A)(pslash_A+m_A)] (x) [same B]`.
  `factorized_matrix_equal` compares it with `(C_{S^c} C_S)(proj_A (x) proj_B)/(n! prod q^2)`, `C_T = sum_mu K^A_T (x) K^B_T`
  the lower-exchange operators. `on_cut` reports whether both X vanish (the residue formula holds for any point,
  it is the genuine coefficient only on the cut).

## Numeric action `asymmetry` (`exact:false`)
Leading-order beam-normal single-spin asymmetry of `A(p1,s) B(p2) -> A(p3) B(p4)`, CM frame, `p1 || +z`,
`p3` in the x-z plane, `n = p1 x p3 = +y`, as defined in the BRIEF:
`A_n = [-2 Im(T* Abs)]_{up-down}/[|T|^2]_{up+down}`, `Abs = (|l|/(32 pi^2 sqrt s)) (1/2 if identical) int dOmega_l sum T T*`.
(The BRIEF's `64 pi^2` is the identical-particle value; the extra 1/2 is the identical-final-state factor. The
distinguishable normalization is anchored by the heavy-target Mott limit, see the stage_b notes.)
`T = charge_product * e^2 * ([ubar gamma u][ubar gamma u]/t` minus the u-channel term for identical particles),
`e^2=4 pi alpha`; `charge_product` +1 like charges, -1 opposite (+1 only for `identical`, Moller).
Inputs: `mass_A`, `mass_B`, `theta_cm_deg`, one of `E_beam` (total energy of A on B at rest) or `sqrt_s`,
`identical`, `charge_product`, `alpha` (default `1/137.035999084`), `order`, `method`, `dps`, `tolerance`.
Currents `ubar V u/(2m)` use the `matter_line` n=1 leaf kernels (`leaf_kernels_num`, a floating/mpmath copy of
the C2 recursion; `kernel_matrix_num` is its general-n form and is tested against the exact path).
* The two tree amplitudes under the integral are evaluated with explicit spinors. After the lepton spin sums the
  numerator is a quadratic polynomial in the intermediate direction `n` (each line contributes `lslash+m` once)
  over the linear denominators `1 -+ n.a` (`a` = p1, p3 directions and, for identical particles, their negatives).
  `method:"fitted"` (default) evaluates the numerator in mpmath (`dps` digits), fits its 9 coefficients exactly
  and reports the relative residual at held-out points (`fit_residual`, ~1e-`dps`); `method:"direct"` runs the spin
  sums at every quadrature node in double precision (roundoff-limited to roughly 1e-8..1e-10).
* Quadrature: a smooth partition of unity `w_j ~ d_j^-2` (`d_j = 1-n.a_j`) gives each collinear point a
  polar patch; Gauss-Legendre in the polar angle (`order` nodes) times a periodic trapezoid in azimuth
  (`2*order`). The 1/d_j (Coulomb) divergences cancel in the up-minus-down difference, leaving an integrable
  integrand; the cancellation is numerically exact in the fitted path.
* The action runs `order` and `0.7*order`; `error_estimate` is their difference, `tolerance_met` compares the
  relative estimate with `tolerance`. Cost is about `patches*2*order^2` nodes (patches 2, identical 4); limits keep
  a request below the 60 s worker limit. For long runs import `photon_exchange.asymmetry_value(...)` (takes
  `order` up to any value, `dps`, `power`, `return_details`).
* **Quadrature order.** Low orders (the default 20, the example at 40) give only about 1e-5 to 1e-6 relative accuracy, and worse at small
  angle or large mass ratio (the review saw 2.5e-6 to 2.4e-5 at order 40 to 48). The high orders used in the study (128 and 160, via the importable
  `asymmetry_value`; the request path caps `order` at 120) reach 14 digits at 11 GeV. Always check `tolerance_met` and `error_estimate`; if `tolerance_met` is false, raise `order`.
* The asymmetry uses the n=1 leaf kernels and the two-particle cut only; it does not use the permutohedron or the recursion beyond n=1.
  It is the formal order-alpha quantity, equal in magnitude to hep-ph/0402221 and opposite in sign to that paper under a literal reading of its stated geometry
  (sign fixed by the Mott and Breit limits). The exact actions cover symmetrized integrands of distinguishable lines with pure photon-exchange diagrams only.
* This is a sampled quadrature of a leading-order absorptive part, not a proof, and says nothing about the
  dispersive part or infrared structure of the full two-photon amplitude.

## Action `integrate` (n = 2): the integrated one-loop two-photon exchange

Study `research/2026-11-moller-one-loop-tpe`. Implementation `scientific/photon_exchange_loop.py` (importable:
`tpe_amplitudes(...)`, `TwoLine`, `Alg`), tests `test_photon_exchange_integrate.py`, examples in `examples.json`.
Numeric (mpmath), `exact:false`, status **conjectural**: checked against the evidence listed under "Evidence and limits" below; textbook physics, no novelty.
Lines A (`p1 -> p3`, `mass_A`) and B (`p2 -> p4`, `mass_B`), CM kinematics from `E_beam` (total beam energy on a target at rest) or
`sqrt_s`, with `theta_cm_deg`. Photon 0 has momentum `l`, photon 1 has `Delta - l`, `Delta = p1 - p3`.
* **Faces.** The square `P_2^A x P_2^B` has nine faces: four corners (a matter propagator on each line, numerator degree 4), four edges
  (a contact term on one line: a triangle, degree 2), one face (contact terms on both: a bubble, degree 0). They are built as exact polynomials
  in `l` (matrix valued for spinor matter) from the second-order vertex `V = e.(2P-k) - (1/2)[kslash, eslash]` and contact `W = -2 e1.e2`
  of `matter_line`, in the module's convention `K(pslash+m)`. Spinor matter: the quadratic part of each corner equals `-c_a l^2` with a constant matrix `c_a`;
  `c_0 + c_1 = W (pslash+m)` and `VV_a (pslash+m) + c_a X_a` has degree <= 1 (checked, `degree_check`/`line_identity`); the
  nine faces then combine over common denominators into box and crossed-box numerators of degree <= 2 that equal the first-order chain
  `(p'slash+m) e2 (Pslash+m) e1 (pslash+m)` as exact polynomials (`mode:"first_order"` builds those independently). Scalar matter does not combine
  (box numerators keep degree 4, rank-4 box) and is evaluated face by face.
* **Modes and trusted routes.** `combined` (default, spinor): box and crossed box with the combined numerators; `first_order`: same with the textbook chain;
  `faces`: the nine faces integrated separately, **with the mu^2 terms of the line rule** (below). Spinor matter in any of the three modes is a supported physics route.
  `combined` and `first_order` integrate the same ultraviolet-finite (rank <= 2 box) numerators, so for them D1 makes the agreement with the textbook
  numerators an algebraic identity; it is not an independent test of the integration.
* **mu^2 terms (face by face).** In the four-dimensional numerator scheme (numerators in the four-dimensional loop components, denominators with `l^2 = l4^2 - mu^2`) the
  first-order chain of one line equals, per ordering, the second-order chain whose ordered contact term `-eslash_2 eslash_1` carries the factor
  `(1 + mu^2/X)`, `X = P4^2 - mu^2 - m^2` (`research/2026-11-consolidation/PROPOSITION.md`, tested exactly in `test_matter_line.py`, class `OrderedChainMu2`). The
  per-ordering extra piece `-mu^2 eslash_2 eslash_1 (pslash+m)/X_a` gives 16 further faces (12 with one `mu^2`, 4 with `mu^4`); each `mu^2` is integrated as `l4^2 - l^2`,
  cancelling a matter denominator, with the existing tensor integrals (`mu_reduce`). Result: faces plus mu^2 terms equal the combined amplitude to 33 digits or more at the three study
  points (55 at the first two; `research/2026-11-consolidation/math/`), the mu^2 contribution being 1.2 percent, 0.9 percent and a factor 84 of the largest finite amplitude
  (unequal masses, equal masses, Moller 11 GeV). `tpe_amplitudes(mode="faces", mu_terms=False)` reproduces the old diagnostic without them.
* **Refused route (`matter:"scalar"`).** `integrate` raises an error for it by default. Reason: scalar matter integrates individually
  ultraviolet-divergent pieces (rank-4 box, triangles, bubble; nothing combines) with four-dimensional numerator algebra over D-dimensional
  denominators, which misses a rational term (the extra-dimensional mu^2 pieces, e.g. the standard values `I_3[mu^2] = 1/2`, `I_4[mu^4] = -1/6`); the scalar line rule has no mu^2 terms to add,
  so the missing term would come from the polarization sum and the contraction, which is not implemented. The mechanism is derived in
  `research/2026-11-moller-one-loop-tpe/independent-review/REVIEW.md` section 4; the scalar-matter gauge term does not vanish (0.6 percent of M in the independent review).
  Only `diagnostic_untrusted:true` allows it. The response then carries `trusted:false`, `known_failing_route:true` and a `WARNING_UNTRUSTED` string
  (every response also carries `known_failing_route`, `convention_note` and the limits of `digits_left_estimate` in `precision_note`). Do not quote diagnostic numbers.
  (`tpe_amplitudes(...)`, the importable function used by the study scripts, is not guarded: do not use it for scalar results.)
* **Normalization.** `M_TPE = alpha^2 x` (one_loop-normalized integral) of `(1/2) sum_faces N/denominators`, i.e. `iM = e^4 Int d^4l/(2 pi)^4 ...`,
  consistent with `T = charge_product e^2 [J13.J24/t - J14.J23/u]` (`S = 1 + iT`, `e^2 = 4 pi alpha`, `J = ubar gamma u`). `M` does not depend on the charge
  sign, the interference does. `fold:true` uses `l -> Delta - l` (photons exchanged) to integrate box and crossed box once each.
* **Regulators and conventions (the numbers depend on them).** `M_TPE` is infrared divergent. Always both unless `regulator` is given: `photon_mass`: `M = a ln(lambda^2/mu2) + b`
  (`mu2` defaults to `s`; terms O(lambda) dropped), `dim`: D = 4 - 2 eps, `pole/eps + finite` at the same `mu2`, with the `r_Gamma` normalization of one_loop stripped (a raw convention that keeps
  `Gamma(1+eps)` differs by `-gamma_E x pole` in the finite part, about 6 percent of it at the study's points). By the one_loop dictionary `a = pole` and `b = finite`, so equality of the two
  finite parts is an identity of the backend, not independent evidence; the double pole is 0. All Lorentz and Dirac algebra is four dimensional (adequate for the ultraviolet-finite combined numerators).
  `a`, `b`, pole, finite and `delta_TPE` depend on the regulator, on `mu2` and on this normalization. **They are not an observable on their own**: only the sum with soft bremsstrahlung (not implemented),
  or an infrared-finite output such as `A_n`, is. The heavy-target limit below is convention independent only because `a -> 0` there.
  `delta_TPE = sum_spins 2 Re(T* M)/sum_spins |T|^2` for each slot. With `beam_basis:"y"` (beam spin along +-y) `A_n` is returned from the same
  integrated amplitude, spin-summed over the other three particles; the infrared slots cancel in it.
* **Spin.** `spinor`: the 16 spin amplitudes `(s1,s2,s3,s4)` (beam, target, outgoing A, outgoing B; spins along z in the rest frames unless `beam_basis`), lexicographic.
  `dirac_matrix:true` also returns the 16 x 16 matrix on `spinor_A (x) spinor_B` with `(ubar_A (x) ubar_B) Mat (u_A (x) u_B) = M`. `scalar`: a number.
* **Identical particles** (Moller; spinor, like charges): `M = M_direct - M_exchange` (final particles swapped, with their spins), and the same for `T`.
* **Gauge term** `gauge:{photon:1|2, vector:[r]}`: the propagator numerator of that photon is replaced by `q_mu r_nu + r_mu q_nu` (any `r`), integrated box by box (no fold). It
  must integrate to zero on shell (Ward identity); the result is returned as the gauge-term amplitude.
* **Precision.** The backend's cross-precision check does not see error that is common to both precisions or cancellation between tensor components;
  `digits_left_estimate = dps - log10(sum|terms|/|result|)` is returned, and **heavy targets or extreme mass ratios need `dps` well above the default
  (verify by changing `dps`)**. The worker limit is 60 s: Moller with both regulators at `dps` 20..25 takes about 20 s; the nine-faces mode and `dirac_matrix` take longer;
  for long runs import `tpe_amplitudes`.
* **Not covered.** vertex, self-energy and vacuum-polarization diagrams, bremsstrahlung, electroweak exchanges, two loops, identical scalars. Two-photon exchange alone is not the
  one-loop radiative correction to Moller scattering or to a parity-violating asymmetry. The one_loop caveat stands (see `one-loop.md`, "Evidence by rank").

## Evidence and limits of `integrate` (what each number rests on)
* D1 (nine faces combine into the first-order numerators): exact algebra, rational arithmetic, tested here and by the independent review with its own Dirac algebra, on shell kinematics only.
* Finite parts of the combined amplitude (spinor): agree with one independent reference (pySecDec QMC from textbook Feynman rules, same program and conventions as the study) at five points to 1.5e-9 .. 1.8e-7
  relative, two of them Moller; this is one code. Independent checks of the reviewer: gauge term zero to working precision for spinors (D3), eikonal real part for distinguishable lines to 25 digits (D4),
  heavy-target sign and magnitude at new angle and velocity (D6), `A_n` against the cut-based `asymmetry` action (shares spinors and kinematics with this action). Identical-particle weighting of the infrared pole and the
  Moller finite parts rest on the reference table. Scalar matter has no independent reference.
* `digits_left_estimate` and the backend's cross-precision check cannot see errors common to both precisions or scheme errors; vary `dps` and compare with a closed form.
* Heavy-target limit (the `D6` check): the order-alpha deviation of the Mott ratio from Rutherford for a heavy target is the McKinley-Feshbach result. **Primary reference, not fetched by this study:**
  W. A. McKinley and H. Feshbach, Phys. Rev. 74, 1759 (1948), doi:10.1103/PhysRev.74.1759 (Eq. 7 there, according to the manual below). **Secondary source actually read (local copy, text extracted):**
  Geant4 Physics Reference Manual, Release 11.4 (5 December 2025), Section 9.5 "Electron Screened Single Scattering and NIEL", Eq. (9.39), PDF page 123 (printed page 109), which prints
  `R_McF = 1 - beta^2 sin^2(theta/2) + Z alpha beta pi sin(theta/2) [1 - sin(theta/2)]` (ratio to Rutherford, electrons on a nucleus of charge Z). Identification of `delta_TPE` with the order-alpha part
  relative to the first-Born factor `1 - beta^2 sin^2(theta/2)`, giving `delta_TPE -> -sigma pi alpha beta s(1-s)/(1-beta^2 s^2)` with `s = sin(theta/2)`, is this study's reading; the sign for the opposite charge
  follows from oddness in the charge and is inferred, not confirmed by a source. The reviewer's check at other angles and velocity supports sign and magnitude, textbook physics.

`integrate` output: spinor routes (combined, first_order, faces) carry `trusted:true`. In `faces` mode with the photon-mass regulator `digits_left_estimate.photon_mass` is omitted and `digits_left_estimate_omitted` says why (the sum-of-terms bound reads about -27 although the result agrees with `combined` to all digits, because the large terms cancel algebraically); compare with `combined` or vary `dps` there.
