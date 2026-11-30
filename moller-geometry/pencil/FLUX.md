# A charge bound and a high-energy edge for the photon spectrum

For any collection of massive or massless external charged particles, the leading soft-photon angular spectrum in its own potential variable has an absolute upper bound fixed by charge alone. With distinct massless directions that spectrum is exactly flat. For finite-mass Møller scattering the same statement gives a ceiling of two, and the electron mass rounds both ends of the plateau with a calculable profile. All coefficients here multiply $(\alpha/\pi)d\omega/\omega$ and the underlying hard differential rate.

## A flux identity for any neutral set of signed charges

Take future-directed hard momenta $p_i$, signed external charges $q_i=\eta_i Q_i$ in units of $e$, and $\sum q_i=0$. $N=(1,n)$ with $n\in S^2$ denotes the ray of the soft photon. Define
$$
 f(n)=\sum_i q_i\log(p_i\cdot N),\qquad
 G(F)=\frac{1}{4\pi}\int_{S^2}\delta(F-f(n))\,|\nabla_{S^2} f(n)|^2\,d\Omega .
$$
Neutrality cancels the arbitrary common dimensional scale inside the logs and any rescaling of the photon four-vector. The event variable can therefore be calculated invariantly. Exactly parallel null legs are to be combined by adding their signed charges and retaining the harmless constant shift in $f$. Assume $f$ is nonconstant. The physical intensity $|\nabla f|^2$ follows from the two conserved helicity currents, which have the relative interval representation. [Soft currents](../soft/moving_fibers.md)

For a timelike $p_i$, introduce the probability measure
$$
 d\mu_i(n)=\frac{p_i^2}{(p_i\cdot N)^2}\frac{d\Omega}{4\pi}.
$$
It is the uniform solid-angle measure of the leg's rest frame pulled back to the observer's sphere. Its normalization also follows by a one-dimensional integral along the leg axis. For a null leg, $\mu_i$ is the unit point mass at the leg direction. The Laplacian identity, in the distributional sense when needed, is
$$
 (\Delta_{S^2}f)\,\frac{d\Omega}{4\pi}=\sum_i q_i\,d\mu_i .
$$
For a timelike leg differentiate $\log(1-\beta_i x)$ with $x$ the cosine from that leg. Its Laplacian is $(1-\beta_i^2)/(1-\beta_i x)^2-1$. The constants cancel by neutrality. At a null leg $\log(1-\cos\vartheta)=2\log\vartheta+O(1)$, giving a point source of strength $4\pi$ in the unnormalized area. These spherical kernels occur already in the literature on massive asymptotic charges. [Campiglia](https://arxiv.org/abs/1509.01408) · [Nande, Pate and Strominger](https://arxiv.org/abs/1705.00608)

Apply the divergence theorem to $\{f<F\}$, for a regular $F$, taking the natural limit at punctures. The outward normal derivative of $f$ along the boundary is $|\nabla f|$. The coarea formula converts this boundary flux into precisely the spectral density. Consequently
$$
 \boxed{G(F)=\sum_i q_i\,\mu_i(\{f<F\}),\qquad
 0\le G(F)\le Q_+,\qquad Q_+=\sum_{q_i>0}q_i.}
$$
For a positive null charge assign its limiting $f=-\infty$ to the sublevel, and for a negative null charge $f=+\infty$ to the complement. The upper bound is strict in the interior of support if all legs are timelike and the sublevel and its complement have nonzero area. The lower bound follows from the radiation weight. The identity also holds weakly across isolated critical values. Additive constants in the potential translate $F$ without changing the result. Geometrically, each massive $d\mu_i$ is $i/(4\pi)$ times the first rapidity derivative of the unit-residue pair form at coincidence. The spectrum can therefore be computed as a signed sum of sublevel periods of these canonically normalized limits. With a mix of masses the limiting spectral heights as $F\to-\infty,+\infty$ equal the total positive null charge and the absolute total negative null charge, respectively. These statements follow by exhaustion of the smooth measures and the point-source prescription.

**If all the legs are null, every finite regular level has $G(F)=Q_+$.** All the positive point sources are enclosed and every negative one lies outside. For integral charges there is a second proof. In stereographic coordinates $f=\log|r(z)|^2+\mathrm{constant}$ for a rational function of degree $Q_+$. On the target circle $r=e^{F/2+i\phi}$ the product $|\nabla f|\,d\ell$ equals $2\,d\phi$ per sheet, by conformal invariance. Counting sheets gives the same result. For real charges the flux proof does not require a single-valued rational map. A flat spectrum over the whole real line has a divergent integral, as expected from massless collinear radiation. A finite bin away from those endpoints has a finite differential coefficient.

For one equal-mass, back-to-back dipole, $f=2\operatorname{atanh}(\beta x)$ with a choice of sign. Then $G(F)=\beta-(1-\beta^2)\sinh^2(F/2)/\beta$ inside $|F|\le2\operatorname{atanh}\beta$, giving a flat limit of one. Half of this dipole variable is the invariant photon rapidity previously used in antenna studies. Uniform massless dipole radiation and the massive suppression near an emitter have direct prior art. The many-leg flux identity makes the charge-only bound precise for the summed coherent current. [Balsiger et al., Eqs. (3.18)–(3.19)](https://arxiv.org/pdf/2006.00014#page=14) · [QED antenna analysis, Section 4](https://arxiv.org/html/2611.07366v1#S4.SS2)

## The Møller plateau and its two edges

For Møller scattering the two positive and two negative unit charges give $Q_+=2$. In elastic kinematics
$$
 F=\log\frac{(p_3\cdot k_\gamma)(p_4\cdot k_\gamma)}
                   {(p_1\cdot k_\gamma)(p_2\cdot k_\gamma)}
 =\log\frac{1-\beta^2(b\cdot n)^2}{1-\beta^2(a\cdot n)^2}.
$$
It is invariant under either interchange of identical electrons. At finite mass its support is bounded by
$$
 |F|\le M,\qquad M=2\operatorname{arsinh}
 \frac{\beta^2\sin\theta}{2\sqrt{1-\beta^2}}.
$$
This follows directly from the reciprocal generalized eigenvalues of the two quadrics. The exact distribution is even, decreases from its central peak, and is a complete elliptic integral on each interior regular level. Its central curvature and its absolute normalization have independent checks. [Exact spectrum and verification](../review/level-spectrum.md)

Let $\epsilon=1-\beta^2$ tend to zero with $0<\theta<\pi$ fixed. The limiting shape **one fixed distance $s$ inside either moving endpoint** is
$$
 \boxed{\displaystyle \lim_{\epsilon\downarrow0}G(M-s)=2(1-e^{-s}),\qquad s>0.}
$$
Here is a local derivation that retains the energy-independent overall coefficient. Near each incoming leg at $\pm a$, put $n=\exp_{\pm a}(\sqrt{\epsilon}\,u)$ in tangent-plane geodesic coordinates, $r=|u|$. Uniformly with derivatives for bounded $u$,
$$
 1-\beta^2(a\cdot n)^2=\epsilon(1+r^2)+O(\epsilon^2),\qquad
 1-\beta^2(b\cdot n)^2=\sin^2\theta+O(\sqrt\epsilon).
$$
Also $M=\log(\sin^2\theta/\epsilon)+o(1)$. Hence $f=M-\log(1+r^2)+o(1)$ there. The measure $d\Omega$ supplies $\epsilon\,d^2u$ while $|\nabla f|^2$ supplies $4r^2/[\epsilon(1+r^2)^2]$ to leading order. Outside these two disks a level with $f=M-s$ is impossible for small $\epsilon$, since its incoming denominator must be $O(\epsilon)$. For fixed $s>0$ the limiting level is the regular circle $r^2=e^s-1$, justifying the limit in the coarea integral. Its contribution from each disk is
$$
 \frac{1}{4\pi}\int_0^\infty 2\pi r\,dr\,
 \frac{4r^2}{(1+r^2)^2}\,\delta\big(s-\log(1+r^2)\big)=1-e^{-s}.
$$
The factor of two counts the two incoming directions. Exchanging the electron axes proves the result at the other edge. This limit requires the soft approximation first, a fixed noncollinear hard angle, and full photon angular coverage. It describes the measured invariant variable. It does not assert angular acceptance down to $m/E_*$ for any particular detector.

An independent integrated check follows from the published full-sky cusp factor. Let $H(X)=\operatorname{arcosh}(X)X/\sqrt{X^2-1}$ and $c=\cos\theta$. The exact four-leg coefficient is
$$
 B=\int G(F)\,dF=4\left[
 H\!\left(\frac{1-\beta^2 c}{\epsilon}\right)+H\!\left(\frac{1+\beta^2 c}{\epsilon}\right)
 -H\!\left(\frac{1+\beta^2}{\epsilon}\right)-1\right].
$$
Since $H(X)=\log(2X)+O(\log X/X^2)$, at fixed noncollinear scattering angle
$$
 \boxed{4M-B\longrightarrow 4.}
$$
The missing area relative to a height-two rectangle of width $2M$ has a finite limit. Expanding the exact formulas one more order gives $4M-B=4-2\epsilon+O_\theta(\epsilon^2\log(1/\epsilon))$. The two limiting profiles exhaust this deficit. Indeed the nonnegative functions $d_\epsilon(s)=[2-G(M-s)]\,1_{0<s<M}$ converge pointwise for $s>0$ to $2e^{-s}$, and their integrals converge to its integral two. Applying dominated convergence to their minima with $2e^{-s}$ proves convergence in $L^1(0,\infty)$. At 11 GeV fixed-target total beam energy and $\theta=60^\circ$, the exact deficit is 3.99981353. A distance $s=1$ inside either edge gives about 63% of the massless plateau. [Rate normalization](../cut/next-order-soft.md) · [Reproducible checks](verify_flux.py)

This is leading single soft-photon QED at fixed hard momenta. The four-electron edge and the charge bound in this observable follow by derivation from known currents and geometry. A targeted literature comparison does not establish publication priority for these exact formulations.
