# Independent adversarial review: consecutive Chebyshev chambers

Review date: 2026-11-07. This review was performed without importing producer code, changing producer files, changing the UI, or treating a numerical sample as proof.

**Verdict:** the corrected all-degree formulas survive this review. The proof has a sound mechanism, and independent exact and numerical calculations found no counterexample. The workbench makes substantive, reproducible checks of the proposed forms. Novelty is a separate, weaker conclusion: the explicit chamber-to-node formula is a plausible small original specialization, but priority is not established. It should not be described as a new interpolation theorem, general existence theorem, basis theorem, or major advance. An unqualified claim of “proven new to the literature” is not supported by this review.

## Mathematical audit

The reviewed statement is formulas (1) and (2), with inverse transform (3), in `original/PROPOSITION.md`, after the sign-convention correction. `reviewed-artifacts.json` records the precise proposition snapshot and the evidence-file hashes. The canonical form has positive orientation in `dx wedge dy`, its real boundary is counterclockwise, and its right residue is

`eta_right = P(T_(n-1)(t),T_n(t)) * x'(t)/F_y dt`.

This is the convention used by Kohn et al. The workbench's transverse-factor-first residue is its negative in dimension two. Either convention works if the boundary orientation is changed consistently. The first draft did not say enough to make that distinction clear; this was reported promptly and is now resolved in the proposition and producer errata. For `n=3`, the definitive check is

`P = 4 sqrt(3)`,
`eta_right = 4 sqrt(3)/(3-4t^2) dt`,
`Res_(t=-sqrt(3)/2) = +1`, `Res_(t=+sqrt(3)/2) = -1`.

The interval is traversed in increasing `t` on the counterclockwise boundary. No factor of two is missing.

I independently checked the following general arguments, rather than inferring them from the finite calculations:

- In angular coordinates, the two diagonal line families divide the open rectangle into unit diamonds. Their centers have odd parity, and their interior corners have even parity. The cosine map preserves orientation on the open rectangle because both coordinate derivatives are negative. Smooth contacts with the rectangle edges do not create endpoints on the normalization.
- At a node, the Hessian has opposite diagonal signs. Factoring its tangent cone gives the local normalization magnitude `sqrt(-F_xx F_yy)`. Thus the stated numerator data are `(-1)^a sqrt(-F_xx F_yy)` at the incident nodes and zero at the others. This agrees with the positively oriented quadrant form, including its factor of two.
- The finite sine orthogonality argument is correct. The parity correction can pair two modes only when `p+p'=n` and `q+q'=n-1`, which is impossible in the stated triangular mode set. It therefore proves the needed interpolation map is invertible for every `n`, including `n=3`.
- No singular point at infinity is omitted. In the chart `Y=1`, the homogenized equation has nonzero derivative `F_Z(0,1,0)=-2^(n-2)`. The degree bound `deg P <= n-3` removes a pole on the line at infinity; the remaining curve is smooth there.
- The normalization denominator admits the more explicit identity

  `Q_n(t) = U_(n(n-1)-1)(t) / (U_(n-1)(t) U_(n-2)(t))`.

  This follows from `U_(n-2)(T_n(t)) U_(n-1)(t) = U_(n(n-1)-1)(t)`. The two denominator polynomials have disjoint simple roots. Consequently `Q_n` is polynomial, has degree `(n-1)(n-2)`, and its simple roots are `cos(k*pi/[n(n-1)])` with `1 <= k < n(n-1)`, `n` not dividing `k`, and `n-1` not dividing `k`. These are exactly the node preimages. The other zero-over-zero points of `x'/F_y` are removable. The maximum numerator degree after normalization is `n(n-3)`, two less than `deg Q_n`, so the one-form is regular at infinity.
- Matching the oriented endpoint residues on `P^1`, with no other poles, determines the boundary one-form uniquely. The absence of holomorphic one-forms on `P^1` closes the residue argument; the absence of holomorphic two-forms on `P^2` closes uniqueness of the two-form.
- Summing the four possible neighbors of a sine mode gives exactly `2 cos(p*pi/n)+2 cos(q*pi/(n-1))`. It is positive because the sum of its two angles is strictly less than `pi`. Thus the two half-grid sine matrices give an invertible two-sided spectral decomposition of the chamber-to-node matrix.
- The final inverse transform (3) has the correct constant: writing the spectral coefficient equation as `c = 8 Lambda S^T D z`, with `D_(ab)=(-1)^a` and `S S^T=n(n-1)/8 I`, gives `z = D S Lambda^-1 c/[n(n-1)]` exactly.

These arguments establish the claimed infinite family independently of the size of the finite tests. The formula remains explicitly limited to consecutive degrees and bounded chambers. I found no warrant for extending it to arbitrary coprime degrees without changing the adjoint space and checking infinity again.

## Independent computation and actual tool use

Run from the repository root:

```sh
rtk proxy .venv-scientific/bin/python research/2026-11-positive-geometry-step/independent-review/check_chebyshev.py
```

The script transcribes the spectral numerator formula, then derives boundary endpoint residues independently from the exact folded angular parametrization. It uses rational arithmetic to identify each boundary segment and its counterclockwise orientation. It does not use interpolated node values to construct that endpoint table. It calls the public offline executable as `rtk proxy target/release/geomlab scientific -`, never an internal worker function.

The complete successful run is saved in `check-results.json`; every public request and response is saved in `requests/` and `responses/`.

| Check | Scope | Result and limitation |
| --- | --- | --- |
| Exact normalization composition, quotient, derivative, squarefreeness | `n=3..15` | Passed; finite exact polynomial checks |
| Exact grid adjacency determinants | `n=3..12` | All nonzero, in fact `+1` or `-1`; this finite observation is not a new all-degree determinant claim |
| Exact Hessian/node constraints | Every chamber for `n=3,4,5` | Passed: 10 forms; all unused nodes vanish |
| Complete exact boundary one-form identities | Every chamber for `n=3,4` | Passed both locally and through public `simplify`; all four identities equal zero |
| Public cubic residues | Both node preimages, `t=0`, infinity | `+1,-1,0,0`, respectively |
| Public quintic residues, chamber `(1,2)` | `t=cos(pi/10)`, `t=0`, infinity | `-1,0,0`; the first raw result is a nested radical, then independently checked by a public real-algebraic certificate |
| Every chamber, every node preimage | `n=3..12`, 220 chambers, 15,884 residues | Passed at 70 decimal digits; worst error below `2.6e-69`; explicitly numerical |

The public quintic algebraic certificate reports the residual as exact zero, minimal polynomial `z`, isolating interval `[0,0]`, and certified sign zero. It is not accepted merely because a general simplifier printed something small or because its string resembled zero. The transcript is `responses/n5_a1_b2_residue_algebraic_certificates.json`.

An early local run was manually interrupted after completing the cubic, quartic and part of the quintic checks; it was slowed by generic expression expansion. The final script uses exact polynomial composition for the normalization checks and completed successfully. This is a checker implementation improvement, not a changed mathematical result.

The tool contributes real symbolic residue, rational-identity, and algebraic-number verification. It does not independently discover the region, supply a general proof, or certify originality. The all-degree proof is mathematical work informed and checked by the computations.

## Prior art and novelty assessment

The local corpus README and COVERAGE were read first. Five corpus-wide searches used `--all`; tables of contents and fourteen complete relevant primary TeX sections were inspected, including their versions and extraction status. `literature-evidence.json` records the queries, metadata, section identifiers, source lines, and hashes. This is a bounded review of relevant arguments, not a claim to have checked every page of every cited paper or a complete bibliography.

| Primary source | What it already supplies | Consequence for this candidate |
| --- | --- | --- |
| [Yoshinaga, 2611.00861v1](https://arxiv.org/abs/2611.00861v1), Chebyshev proposition, genus-zero section, winding relations, further questions | Chebyshev rationality, real nodes and chamber counts; canonical-form isomorphism and all chamber relations. The concluding questions explicitly discuss computing singular-boundary forms from normalization and branch incidence. | Curve construction, existence, dimensions, and the abstract bounded-chamber basis are prior art. The inspected source does not give the candidate's per-chamber kernel/sine formula. |
| [Kohn et al., 2108.11747v2](https://arxiv.org/abs/2108.11747v2), sections 2.1–2.3 | Adjoint numerators, normalization residue calculations, and canonical forms of rational polypols; the single-irreducible-boundary remark already treats some nodal regions. | Interpolation from residual nodes and local residue normalization are established methods. The candidate is a specialization with a closed all-degree formula. |
| [Telen, 2506.05510v1](https://arxiv.org/abs/2506.05510v1), section 3 | Explicit adjoint/normalization construction and its relation to both definitions of positive geometry. | A generic reconstruction or one example would not be new. The scope of its polypol theorem must not be confused with a new theorem for this singular family. |
| [Brown–Dupont, 2501.03202v3](https://arxiv.org/abs/2501.03202v3), signs, residues, and nodal cubic | General genus-zero canonical-form framework and an explicit nodal cubic computation. Their interval/sign conventions need conversion. | Neither the cubic nor the existence mechanism is new; the corrected proposition now avoids mixing the sign conventions. |
| [Arkani-Hamed–Bai–Lam, 1703.04541v2](https://arxiv.org/abs/1703.04541v2), sections 5.3–5.3.1 and residue definition | Non-normal nodal-cubic positive geometry and normalization endpoint residues. | The `n=3` example is a check, not research novelty. |
| [Harris, 2015](https://www.ms.uky.edu/~larry/paper.dir/LRC.pdf), section 6; [Deterding–Harris, 2017](https://www.ms.uky.edu/~larry/paper.dir/Deterding-Harris.pdf), Theorem 1 and equations (3)–(4) | Both parity Morrow–Patterson node sets, all-degree unisolvence, and explicit reproducing-kernel cardinal polynomials. With second-kind Chebyshev parameters, the kernel correction vanishes. | The candidate's cardinal polynomial is exactly established interpolation theory after swapping coordinates and setting interpolation degree `m=n-3`. It is not a new kernel. |
| [Beberok–Białas-Cież–De Marchi, 2412.14595v1](https://arxiv.org/html/2412.14595v1), sections 2–3 | The same second-kind kernel and weights, plus its Lissajous and parity-grid interpretations. | The relation of these nodes to Chebyshev/Lissajous curves is also prior art. Their main theorem concerns the Lebesgue constant, not canonical forms of bounded chambers. |

Additional primary checks covered [Mascarin–Telen, Lissajous Varieties, 2509.06844v1](https://arxiv.org/html/2509.06844v1), especially section 5, and [Fomin–Shustin, Expressive Curves, 2006.14066v4](https://arxiv.org/pdf/2006.14066), Examples 4.6 and 5.12, Corollary 8.1, and the full-text keyword context. The former's positive part concerns stable equilibria and convex optimization. The latter already describes the Chebyshev curves and the critical-point/chamber structure. Neither inspected passage supplies the proposed canonical forms. The Lissajous paper was absent from the local corpus, an explicit example of why corpus no-hits cannot prove novelty.

Current web searches included combinations of `Chebyshev`, `Lissajous`, `canonical form`, `adjoint`, `chamber`, `residue`, `Gelfand-Leray`, `Morrow-Patterson`, and `Deterding Harris`. No exact chamber formula or direct equivalent was found in the retrieved primary sources. Older singularity-theory, interpolation, and unpublished literature were not exhausted. PDF text was inspected from the authors' PDFs; attempted PDF screenshots failed because that web capability was unavailable, so no visual PDF verification is claimed. The kernel constants are additionally justified by the self-contained finite-sine argument.

The defensible possible contribution is therefore specific: **identify the canonical numerator for each bounded consecutive Chebyshev chamber as the known cardinal interpolant of its signed local residue data, supported on its at most four neighboring nodes, and turn this into the displayed explicit spectral formula and inverse transform.** It is an infinite-family formula, not a random new numerical example. Its ingredients are standard and its proof is short once the identification is made; its likely research scale is a modest explicit computation or note. I would support presenting it with that scope and a bounded novelty statement. I would not certify a universal priority claim from the searches above.
