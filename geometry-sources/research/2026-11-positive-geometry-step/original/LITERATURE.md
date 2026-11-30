# Scope, prior art, and novelty assessment

Cutoff: 2026-11-07. This is a bounded research review, not a proof that no equivalent formula exists. The frozen corpus contains 1,202 candidates, 524 curated/automatically likely records, and 517 readable representations among those 524. Seven known relevant sources remain inaccessible and 673 uncertain candidates have not all been screened. Converted HTML has unverified versions; PDF extraction can corrupt formulas. The corpus's COVERAGE.md and QA.md qualify these counts. Searches below include `--all` where relevant.

## Small gaps considered

1. A direct arbitrary-rational-curve normalization/branch-incidence linear solver. Yoshinaga explicitly requests such computations, but simply interpolating residues would mostly repackage classical adjunction/Rosenlicht dualizing differentials and existing polypol theory. Rejected as the novelty claim.
2. One singular tangency/cusp example or one higher-degree nodal example. These are covered by broad existence mechanisms and would be routine instances. Rejected as the target.
3. A uniform explicit computation for every bounded chamber of T_n(x)=T_(n-1)(y). Selected: the angular diamond description reduces chamber incidence to at most four nodes, allowing a fully normalized closed spectral numerator and inverse transform for every degree. The interpolation kernel and abstract basis result are explicitly credited as prior art.

## Decisive positive-geometry sources read

- **M. Yoshinaga, [Regions of totally real arrangements of rational curves](https://arxiv.org/abs/2611.00861), v1, 2026.** Primary TeX `regions11arXiv.tex`: lines 1068ff (Chebyshev proposition), 901ff (canonical-form isomorphism and rank), and 1243ff (further questions). The paper proves rationality, split nodes, region counts and abstract chamber relations. It explicitly asks for canonical-form computation from normalization and branch incidence. It does not give the all-degree chamber numerators proposed here. The basis consequence is already implied by its results and is not claimed as new. Local section IDs: `84c9a3488d6a508802ce`, `9a6767d88eab145b1fb7`, `b8351d9cecdad2bafe8a`. Primary archive SHA-256: `ec4c2fd4c44d85f3513599e839b53fa27e350d4ee7ff0436f55126454dd2f6d5`.

- **Kohn et al., [Adjoints and canonical forms of polypols](https://arxiv.org/abs/2108.11747), v2; Documenta Mathematica 30 (2025), 275–346.** Primary TeX `arxiv.tex`, lines 146ff and 391ff; sections `60627f88207090f57f62`, `4d745f469a12f07f749a`. The conductor/partial-normalization construction gives the adjoint; Theorem 2.15 identifies the adjoint-over-boundary expression with the canonical form for quasi-regular rational polypols. Remark on a single boundary covers a nodal curve with one distinguished boundary node. These supply the method and rule out claiming new general existence. The displayed normalization residue has a plus sign because the paper places dF/F on the right. Our final statement follows that convention.

- **F. Brown and C. Dupont, [Positive geometries and canonical forms via mixed Hodge theory](https://arxiv.org/abs/2501.03202), v3, 2025.** Primary TeX passages `5cdb78d33a5a5943ae63` and `159680c5851873295dd9` treat the nodal cubic and normalization. Their general genus-zero construction already supplies existence, uniqueness and broad functorial structure. The n=3 case of our family is an affine version of a known nodal-cubic calculation and is only a calibration check, never the claimed advance.

- **S. Telen, [Positive Geometry of Polytopes and Polypols](https://arxiv.org/abs/2506.05510), v1, 2025.** Primary TeX `main.tex` line 518ff, section `4f4279b3463349abcf19`, restates adjoint-over-boundary forms and normalization residues. The notes explicitly present known results. They reinforce that a low-degree interpolated adjoint is not itself novel.

- **Arkani-Hamed, Bai and Lam, [Positive Geometries and Canonical Forms](https://arxiv.org/abs/1703.04541), 2017.** Original recursive residues, rational boundary normalization and the nodal cubic are foundational. Equation retrieval was exercised and retained in `literature-audit/abl_equations.json`; the relevant normalization method is also explicitly sourced and displayed in the primary Kohn and Brown–Dupont passages above. No claim is made to have newly discovered the cubic, additivity or the residue principle.

- **B. Shapiro, [Canonical forms and moment-generating functions of plane polypols](https://arxiv.org/abs/2605.10864), v2, 2026.** Primary TeX examples section `332a6d2f63de3e9592ae` fixes canonical normalizations for basic polypols. This nearby current treatment does not contain the Chebyshev chamber formula in the inspected examples. This limited inspection is not an exclusion of all related results elsewhere in the paper.

## Interpolation prior art that prevents overclaiming

- **C. R. Morrow and T. N. L. Patterson, [Construction of Algebraic Cubature Rules Using Polynomial Ideal Theory](https://epubs.siam.org/doi/10.1137/0715062), SIAM J. Numer. Anal. 15 (1978), 953–976.** Publisher metadata/abstract were checked; full text was not acquired in this pass. This is the historical source of Morrow-Patterson nodes/cubature. The specific kernel is checked in later primary sources, not inferred from this abstract.

- **S. Deterding and L. A. Harris, [Interpolation and cubature at the Morrow-Patterson nodes generated by different Geronimus polynomials](https://www.ms.uky.edu/~larry/paper.dir/Deterding-Harris.pdf), author-hosted manuscript.** Read pages 2–4: second-kind alternation points, even/odd half-grids, reproducing kernel (3), and Theorem 1. Setting both polynomial sequences to U, and the interpolation degree to n−3, gives our node kernel after interchanging coordinates. For U the extra Geronimus correction vanishes. Hence the interpolation basis is already known. The full publication date of this author copy was not independently established; no date-sensitive novelty inference uses it.

- **[On the Lebesgue constant of the Morrow-Patterson points](https://arxiv.org/html/2412.14595v1), 2024; [publisher version](https://doi.org/10.1007/s00365-025-09710-x), 2025.** Read §§2–3, especially the second-kind product kernel and cubature/interpolation expression. This independently confirms the exact prior-art overlap. The curve-degree n here must be distinguished from that paper's interpolation-degree notation. Our self-contained sine proof fixes all constants without trusting flattened PDF notation.

- **Bos, De Marchi, Vianello and Xu, [Bivariate Lagrange interpolation at the Padua points: the ideal theory approach](https://arxiv.org/abs/math/0604604), and the [author PDF](https://www.math.unipd.it/~marcov/pdf/PDideal.pdf).** The full Padua set adds square-boundary intersections and supports degree n−1 interpolation on the degree-n generating curve. The interior-node degree n−3 problem is the second-kind Morrow-Patterson specialization. Padua/Lissajous geometry is not new here.

- **[A unifying theory for multivariate polynomial interpolation on general Lissajous-Chebyshev nodes](https://arxiv.org/abs/1711.00557).** Metadata and abstract screened as a broader interpolation near neighbor; no canonical differential-form claim was found in that screening. Related 1503.00895, 1511.04564 and 1411.7589 were identified by the independent search but were not exhaustively read in this pass. They remain an explicit limitation, not dismissed prior art.

Classical adjunction and Rosenlicht/conductor theory predate all these positive-geometry works. The primary Kohn treatment explicitly invokes that lineage. Rectangular-grid sine eigenvectors are also standard; no novelty is claimed for their spectral formula.

## Searches and what they support

`literature_audit.py` records the exact commands and outputs of 19 bounded local queries/reads in `literature-audit/`. Query families included `(Chebyshev OR Lissajous OR Padua) AND (canonical OR adjoint)`, Chebyshev, Morrow-Patterson/Padua/Lissajous terminology, normalization with branch incidence, singular boundaries with canonical forms, and nodal adjoints. Generic `Xu` queries were noisy because formula variables collide with the name; phrase searches were used instead. All relevant source paragraphs were read as raw primary TeX, not HTML conversion.

Current web searches on 2026-11-07 included:

- `Chebyshev curve adjoint canonical forms nodes interpolation`
- `Chebyshev curve singular points Lagrange interpolation degree n-3`
- `Padua interior points fundamental interpolation polynomials Chebyshev nodes`
- `Morrow Patterson Chebyshev second kind cubature interior nodes`
- `"interior Padua" interpolation`
- `"Chebyshev" "canonical forms" curve`
- `"Chebyshev curves" "canonical forms"`
- `"Chebyshev" "chambers" "canonical form"`
- `"Chebyshev" "adjoints" "positive"`
- `"Lissajous" "canonical form" geometry`
- exact titles of the Deterding–Harris and Morrow–Patterson papers.

The searches exposed the interpolation prior art and led to rejecting an overbroad claim. They did not locate the precise chamber-neighbor/Hessian formula (1) or its spectral expansion (2) in the inspected positive-geometry sources. This supports a **candidate new explicit family computation**, not a guaranteed priority claim. It does not rule out an equivalent formula in unindexed literature, lectures, theses, code or unread interpolation papers.

## Precise distinction and remaining uncertainty

The step is not a new theorem saying that nodal rational curves admit canonical forms, not a new Lagrange basis, not a new bounded-chamber basis theorem, and not a numerical instance. It is the identification of this family's chamber-to-normalized-node-residue map with nearest-neighbor grid incidence, and the resulting closed, correctly oriented numerator for every bounded chamber and every n>=3. It eliminates solving a separate adjoint system and fixes all normalizations and boundary cases explicitly. The mathematical claim is subject to the separate adversarial review. Whether this modest explicit computation meets a particular journal's novelty threshold is not asserted.
