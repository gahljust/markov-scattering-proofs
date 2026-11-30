# Angular and energy resolution of massive Møller soft-photon zeros

At a nondegenerate soft zero, a centered circular photon bin of angular radius \(\delta\) collects a leading yield proportional to \(\delta^4 d\omega/\omega\). A finite tree remainder at the center adds a term proportional to \(\omega\delta^2 d\omega\). At an explicitly tested planar zero this second contribution survives even after optimally recentering the bin. At the nearby type-I normal zero the corresponding shift can be obtained exactly from equal charged-line denominators.

## Differential rate and a uniform local expansion

Work at fixed elastic CM energy \(E\) per electron and fixed outgoing hard label \(\mathbf b\). Continue that label smoothly to radiative phase space. For the explicit examples use the light-cone recoil in [the spinor validation](spinor_validation.md), applied pointwise at each photon direction. Near the stated points this is a smooth local phase-space chart and \(\omega'(0)>0\). Let \(d\sigma_0\) be the elastic differential in the same hard labels. Keep the incoming-spin average, final-spin sum and two transverse photon polarizations, and set \(\epsilon=\omega/E\). At \(\omega=0\) the electron-pair phase space and hard-label Jacobian reduce to their elastic values. Write their ratio as \(h(\epsilon,n)=1+O(\epsilon)\).

The photon measure is \(\omega\,d\omega\,d\Omega/[2(2\pi)^3]\). Let \(B=\overline{|\mathcal M_0/e^2|^2}\), and equip amplitude vectors with the norm that averages over the two incoming spins on each electron and sums the outgoing spins and photon polarizations. Define

\[
 W(\epsilon,n)=\sqrt{h(\epsilon,n)/B}\,\omega\mathcal M_\gamma/e^3,
 \qquad W=T(n)+\epsilon U(n)+\epsilon^2 V(n)+O(\epsilon^3).
\]

For a massive tree away from hard poles these coefficients are smooth in a local photon polarization frame. The relative differential is \(\omega\,d\sigma_\gamma/(d\omega\,d\Omega\,d\sigma_0)=\alpha\|W\|^2/(4\pi^2)\). The Low coefficient satisfies \(\|T(n)\|^2=|\nabla_{S^2} L(n)|^2\), where \(L=\log[(1-\beta^2(\mathbf b\cdot n)^2)/(1-\beta^2(\mathbf a\cdot n)^2)]\). At a zero \(n_0\), \(T(n_0)=0\). In geodesic normal coordinates \(q\) centered there, \(T=Aq+O(|q|^2)\) and \(\|Aq\|^2=|Hq|^2\) for \(H=\mathrm{Hess}_{S^2} L(n_0)\). These statements use ordinary tree-level soft factorization. [Low, 1958](https://doi.org/10.1103/PhysRev.110.974)

Let \(R_\delta=(\omega/d\sigma_0)\,d\sigma_\gamma(\angle(n,n_0)<\delta)/d\omega\). Integrating the leading polynomials over the geodesic disk gives

\[
 \boxed{R_\delta=\frac{\alpha}{4\pi}\left[K\delta^4+b\epsilon^2\delta^2
       +O(\delta^6+\epsilon\delta^4+\epsilon^3\delta^2)\right]},\qquad
 K=\tfrac14\operatorname{tr}(H^2),\qquad
 b=\|U(n_0)\|^2=E^2\frac{\lim_{\omega\to0}\overline{|\mathcal M_\gamma/e^3|^2}_{n_0}}{B}.
\]

The two small parameters are independent. At fixed mass, hard kinematics and the stated smooth chart, the error bound is uniform in their ratio. The disk second moment is \(\int q_iq_j\,d\Omega=\pi\delta^4\delta_{ij}/4+O(\delta^6)\). Its first and third moments vanish. The center's phase-space conversion requires only \(h(0,n_0)=1\) for the displayed coefficients. A differing hard-variable convention can change the finite remainder at the fixed bin center.

In particular \(C(n)=\mathrm{Re}\langle T(n),U(n)\rangle\) vanishes at the center but is generally linear in displacement. Its term \(2\epsilon C\) integrates to \(\pi\epsilon\delta^4\Delta_{S^2}C(n_0)/4+O(\epsilon\delta^6)\) before the common factor \(\alpha/(4\pi^2)\). An asymmetric aperture with a first moment of order \(\delta^3\) can retain an \(\epsilon\delta^3\) term. Unequal efficiency or displacement must therefore be reflected in the angular moments. Frame changes of the normalized polarizations leave the norm and its expansion invariant.

For a true energy band \(0<\omega_1<\omega_2\) within this local expansion, the leading two terms of its yield divided by \(d\sigma_0\) are

\[
 \frac{\alpha}{4\pi}\left[K\delta^4\log(\omega_2/\omega_1)
 +\frac{b\delta^2}{2E^2}(\omega_2^2-\omega_1^2)\right].
\]

A real-photon count extending to zero energy needs an infrared prescription. When \(b>0\), the local crossover at fixed energy is \(\delta=\sqrt{b/K}\,\epsilon\). A coarse bin mainly samples the rising angular soft pattern. A fine bin resolves the finite-energy contribution at its center.

## Hessian at all six directions

Write \(g=\beta^2\), \(\cos\theta=\mathbf a\cdot\mathbf b\). At either normal \(n_0\), expansion of \(L\) gives \(H=2g(\mathbf a\mathbf a^T-\mathbf b\mathbf b^T)\) on its tangent plane. Its eigenvalues are \(\pm 2g\sin\theta\), hence \(K_{\rm normal}=2g^2\sin^2\theta\).

At each planar zero, use longitude \(\phi\) from \(\mathbf a\) and latitude from the scattering plane. The equator metric is orthonormal in these two directions. Reflection fixes the mixed Hessian entry to zero. Set \(A_0=1-g/2\), \(B_0=g/2\), \(Y=2\phi-\theta\), \(D_\xi=A_0-B_0\cos[2(\phi-\xi)]\). At \(\cos Y=(B_0/A_0)\cos\theta\) direct differentiation gives

\[
 H_{\rm lat}=\frac{4B_0\sin\theta\sin Y}{D_0D_\theta},\qquad
 H_{\rm long}=2A_0H_{\rm lat}.
\]

At a root, \(D_0D_\theta=(1-g)[1-(B_0\cos\theta/A_0)^2]\). Thus

\[
 H_{\rm lat}=\pm\frac{2g\sin\theta}{(1-g)\sqrt{1-[g\cos\theta/(2-g)]^2}},
 \qquad K_{\rm planar}=\tfrac14[1+(2-g)^2]H_{\rm lat}^2.
\]

The sign is that of \(\sin Y\). The two maxima and two minima of \(L\) therefore have the same leading circular-bin yield. For fixed generic \(\theta\), \(K_{\rm planar}\) grows as \((1-\beta^2)^{-2}\) at high energy. Using the Taylor law for cones wider than the collinear scale can give a misleading power estimate.

For clarity, near leg direction \(\hat p_i\) and separation \(\psi_i\), the angular denominator behaves as \(1-\beta_i\cos\psi_i\simeq(1-\beta_i)+\beta_i\psi_i^2/2\). A sufficient local angular hierarchy at high energy is \(\delta\ll\min_i\sqrt{\psi_i^2+(m/E_i)^2}\) for nearby legs, together with a bin small compared with unity and the separation to other features. The implicit constants in the expansion can depend on mass, scattering angle and hard propagator denominators. Energy and recoil changes must be small enough that the hard-label chart is regular, exchange propagators remain away from poles and fractional changes of the soft denominators remain small. There is no mass-uniform estimate here, nor a universal energy-to-angle criterion independent of the recoil convention. At threshold or degenerate scattering axes the Hessian expansion about an isolated zero does not apply.

## Rational tree test and moving the bin center

For the rational event of [the spinor validation](spinor_validation.md) the exact coefficients give

| Photon direction and recoil | \(K\) | \(b\) | \(\sqrt{b/K}\) |
|---|---:|---:|---:|
| Planar \(+z\), fixed minus components | \(4243712/1828125\) | 1.4228132391 | 0.7828957605 |
| Normal \(+y\), equal final energies | \(5018112/28783225\) | 0 | 0 |
| Normal \(+y\), tilted recoil | \(5018112/28783225\) | \(1/16\) | 0.5987417742 |

The exact planar \(b\) is \(8199910618982703297837/5763167219442969529375\). For the equal-energy normal path the amplitude vanishes exactly at the center for all sufficiently small positive \(\omega\). Smoothness then yields \(R_\delta=(\alpha/4\pi)\delta^4[K+O(\epsilon+\delta^2)]\) there. For the other paths a center shift \(q_0=\epsilon s\) replaces the leading coefficient \(b\) by \(b(s)=\|U(n_0)+As\|^2\), since interference is evaluated about a different angular center. The \(K\) term is unchanged to this order.

The accompanying exact check takes four angle–energy rays along the signed orthonormal tangent axes with \(|q|/\epsilon=1\). Their equally weighted average is exact quadrature for degree-two polynomials on a disk of radius \(\sqrt2\epsilon\). It compares the Dirac tree's derivatives directly with \(b+2K\), including the spin-dependent interference. The exact identities hold for all three rows. In the planar case the four individual normalized limits are 3.34637222, 11.55305246, 4.68130108 and 4.68130108. Their mean is 6.065506709. Opposite points remove the large odd part.

The same four evaluations determine the minimizer in this example because the tangent axes diagonalize \(A^*A\) with respect to its real inner product. At the planar point its shift per \(\epsilon\) is \((-7939106869609326045/23321584203649521328,0)\) in \((x,y)\), with strictly positive remainder

\[
 b_{\min}=\frac{151793661464895827795682885666155}{209548010769947292155627460519961}
 =0.724386077\ldots .
\]

Consequently the real linear map \((q_1,q_2,\epsilon)\mapsto Aq+\epsilon U(n_0)\) has full column rank at this point. Smooth higher terms are \(O((|q|+|\epsilon|)^2)\) in the amplitude. This proves a punctured neighborhood without an exact finite-energy angular zero in this fixed hard-event continuation, including shifts that are not assumed in advance to have a prescribed ratio to energy.

For the tilted normal recoil the minimum is zero at \(s=(5075/12672,-145/1056)\) in \((x,z)\). The finite-energy zero can even be located exactly here. Let \(d_3=E-P\mathbf b\cdot n+\ell t\) be the recoil definition, with \(\ell=1\) for the tilted case, and take either unit normal \(n_0\). Then

\[
 n(t)=\sqrt{1-[\ell t/(P\sin\theta)]^2}\,n_0+
 \frac{\ell t}{P}\frac{\mathbf b-\cos\theta\,\mathbf a}{\sin^2\theta}.
\]

This satisfies \(\mathbf a\cdot n=0\) and \(\mathbf b\cdot n=\ell t/P\), hence \(p_i\cdot n=E\) for every charged leg. The exact tree charge-null condition holds and its tangent gives precisely the optimizing shift above. This also accounts for the difference between a fixed bin covering a displaced zero and a bin that follows it. [Brown, Kowalski and Brodsky, Sec. IV.C](https://doi.org/10.1103/PhysRevD.28.624)

Run `python -B verify_resolution.py` with SymPy in this directory to reproduce all three joint-limit checks and the exact angular minimization. The calculation uses the local rational Dirac implementation and the recorded soft-limit coefficients.
