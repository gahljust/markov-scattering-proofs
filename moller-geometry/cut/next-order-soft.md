# Soft angular geometry at the next order in the Møller beam-normal asymmetry

At fixed elastic kinematics the soft angular period gives the energy-resolution slope of both spin-dependent and spin-averaged rates. The entire leading-soft slope cancels in their ratio. For the normalized beam-normal harmonic this predicts a **zero soft-resolution logarithm at absolute order $\alpha^2$**. Finite two-loop spin dynamics, hard real emission, and migration across experimental cuts are separate contributions.

## Which cross sections and orders enter

Use on-shell electron momenta $p_1,p_2\to p_3,p_4$, with $m>0$, at a chosen point of the hard two-body phase space. For opposite transverse spins define $D=(d\sigma_++d\sigma_-)/2$ and $N=(d\sigma_+-d\sigma_-)/2$ at the same point. For an azimuthally symmetric photon measurement the sine coefficient can equivalently be extracted from $N$; for a fixed anisotropic photon mask it is safest to form the local ratio before the azimuthal projection. Denote the absolute cross-section order by a superscript in parentheses. Elastic QED gives $D^{(2)}$ from the tree and $N^{(3)}$ from interference with the absorptive one-loop box. The corresponding leading ratio is $A^{(1)}=N^{(3)}/D^{(2)}$. [Dixon and Schreiber, Eqs. (3)–(10)](https://arxiv.org/pdf/hep-ph/0402221v2)

At the next order,
$$
A^{(2)}=\frac{N^{(4)}}{D^{(2)}}-
\frac{N^{(3)}D^{(3)}}{(D^{(2)})^2}.
$$
The elastic part of $N^{(4)}$ includes the normal-spin projection of tree–two-loop interference and of the one-loop amplitude squared. Its one-real-photon contribution comes from the interference of the radiative tree and one-loop amplitudes. $D^{(3)}$ includes the usual one-loop elastic correction and single real photon at tree level. Any common amplitude-level soft Coulomb phase drops out of the spin density matrix. The finite absorptive box interference that produces $N^{(3)}$ survives. [Dixon and Schreiber, Sec. I](https://arxiv.org/pdf/hep-ph/0402221v2) · [Weinberg](https://doi.org/10.1103/PhysRev.140.B516)

## Full sky and round photon caps

Put $n=(1,\hat n)$, $k_\gamma=\omega n$, $u_i=p_i/m$ and $a_i=\eta_i Q_i$, with $\eta=-1$ incoming and $+1$ outgoing. For electrons in units of positive $e$ the $a_i$ are $(+1,+1,-1,-1)$. The leading soft amplitude multiplies *each* hard spin configuration by $e\,\epsilon^*\cdot J/\omega$, where $J=\sum_i a_i u_i/(u_i\cdot n)$. Charge conservation gives $J\cdot n=0$. The polarization sum therefore gives $-J^2\ge0$. Multiplying by the one-photon phase space supplies
$$
d\sigma_{\rm real,soft}=d\sigma_{\rm hard}\,
\frac{\alpha}{4\pi^2}(-J^2)\,d\Omega\,\frac{d\omega}{\omega}.
$$
For any photon angular region $C$, set $B_C=(4\pi)^{-1}\int_C(-J^2)d\Omega$. Then the leading spectrum per logarithmic energy interval is $(\alpha/\pi)B_C N^{(3)}$ at order $\alpha^4$ for the spin difference, and $(\alpha/\pi)B_C D^{(2)}$ at order $\alpha^3$ for the spin average. Both have the dimensions of the original hard rate and share the identical-particle counting convention. [Soft-current factorization](https://doi.org/10.1103/PhysRev.140.B516) · [Massive pair kernel](https://arxiv.org/pdf/1705.00608)

On the full sphere take $f_{ij}=\chi_{ij}\coth\chi_{ij}$, $\cosh\chi_{ij}=u_i\cdot u_j$, with $f_{ii}=1$. The digon period gives $\chi_{ij}$; the QED contraction supplies $\coth\chi_{ij}$. Thus $B=-\sum_{ij}a_i a_j f_{ij}$. For identical-mass elastic Møller scattering this simplifies to
$$
\boxed{B=4(f_t+f_u-f_s-1)},\qquad
\cosh\chi_t=1-\frac{t}{2m^2},\quad
\cosh\chi_u=1-\frac{u}{2m^2},\quad
\cosh\chi_s=\frac{s}{2m^2}-1 .
$$
It is symmetric under $t\leftrightarrow u$ and vanishes when the sets of initial and final velocities coincide at forward or backward scattering. For fixed nonforward angles at high energy it becomes $4[\ln(tu/(m^2s))-1]+o(1)$. This reproduces directly the coefficient of the energy-cut logarithm in Petriello’s Eq. (7). Near CM threshold, writing $k=|\boldsymbol p_i|$, it is $(8/5)(k/m)^4\sin^2\theta+O((k/m)^6)$. To see the quartic suppression, expand $f$ in $x=\cosh\chi-1$ as $1+2x/3-x^2/5+O(x^3)$ and use $x_s=x_t+x_u$. [Petriello, Eqs. (6)–(7)](https://arxiv.org/pdf/hep-ph/0210259#page=6)

For the round cap $n\cdot V<0$, $V^2=-1$, define $d_i=\operatorname{asinh}(-u_i\cdot V)$, $H_i=(1+\tanh d_i)/2$ and
$$
P_{ij}=\frac{\chi_{ij}}2+\operatorname{atanh}\!\left[
 \tanh(\chi_{ij}/2)\tanh((d_i+d_j)/2)\right].
$$
The exact massive coefficient is $B_C=-\sum_i a_i^2H_i-2\sum_{i<j}a_i a_j\coth\chi_{ij}P_{ij}$. The coincident terms use their continuous limit. A hemisphere bounded by the hard scattering plane has $d_i=0$ for every line, so $B_C=B/2$ exactly. Directional logarithms above refer to photon directions, not to a cut on the outgoing electron. [Cap-period derivation](../review/referee.md)

## Real–virtual subtraction and the normalized logarithm

Use the same soft measurement in both spin states. As an infrared-safe observable, let every direction admit arbitrarily low-energy photons. For definiteness set soft resolution $\Delta_C$ inside the cap and $\Delta_{\bar C}$ in its complement, in a specified frame. These must be small relative to the hard scales for the leading-soft expansion. With a common infrared scale $\lambda$ the real logarithm is $(\alpha/\pi)[B_C\ln(\Delta_C/\lambda)+B_{\bar C}\ln(\Delta_{\bar C}/\lambda)]$. The virtual rate contributes $-(\alpha/\pi)B\ln(Q/\lambda)$ with a hard matching scale $Q$. Here only the coefficients of logarithms are specified. A photon-mass regulator, for example, introduces a conventional factor of two in the real logarithm and additional finite terms. The infrared scale cancels separately in the two spin cross sections because $B_C+B_{\bar C}=B$. The remaining leading resolution dependence in both is multiplication by
$$
S_{\log}=\frac{\alpha}{\pi}
\left[B_C\ln(\Delta_C/Q)+B_{\bar C}\ln(\Delta_{\bar C}/Q)\right].
$$
Equivalently one can vary only $\Delta_C$, holding an infrared-safe measurement elsewhere fixed. Combining a real integral restricted to the cap with a full-sky virtual infrared divergence would leave uncanceled radiation from its complement. A physical photon veto retains a resolution log in each rate. When the resolution is only a slicing parameter for a fully inclusive measurement, the resolved-real contribution also cancels that parameter in each rate. [Petriello, Sec. 3.1](https://arxiv.org/pdf/hep-ph/0210259#page=6)

In the fixed-hard ratio $N^{(4)}_{\log}=S_{\log}N^{(3)}$ and $D^{(3)}_{\log}=S_{\log}D^{(2)}$. They cancel in the expression for $A^{(2)}$ even at a zero of $N^{(3)}$. In particular, each independent derivative $\partial A^{(2)}/\partial\ln\Delta_C$ vanishes at leading soft power. The angular geometry supplies the common real rate coefficient. Virtual infrared factorization and its cancellation with real emission use QED unitarity; the digon period by itself does not determine the finite two-loop hard amplitude or the sign of the leading beam-normal effect.

## Finite bins, collinear matching, and subleading terms

For a finite angular bin with the same weight for both spins, let $\langle\cdot\rangle_D$ denote the normalized average with weight $D^{(2)}$. In the no-recoil soft approximation its normalized cap-resolution slope is
$$
\frac{\partial A^{(2)}_{\rm bin}}{\partial\ln\Delta_C}
=\frac{\alpha}{\pi}\left[
 \langle A^{(1)}B_C\rangle_D-\langle A^{(1)}\rangle_D\langle B_C\rangle_D\right].
$$
Thus a finite bin can retain a resolution logarithm by reweighting. For azimuthally symmetric full-sky soft energy resolution and an exactly mirror-matched elastic polar bin the Born denominator is even, the sine coefficient is odd, and $B(t,u)$ is even. The binned sine numerator remains zero in this sector. A fixed lab cut applied to radiative electrons can migrate through the hard CM acceptance with radiation; it is a different measurement. An anisotropic photon mask can also mix azimuthal harmonics if polarized and unpolarized yields are integrated differently.

At leading collinear power Dixon–Schreiber's kernels satisfy $P_b^T-P=-(1-x)/2$, with identical soft pole and identical endpoint delta terms. Their Eq. (23) subtracts the unpolarized denominator correction from the polarized numerator correction in the ratio; use the additive expansion above at a leading zero. For a constant test function on $1-\varepsilon<x<1$, the difference of the kernels integrates exactly to $-\varepsilon^2/4$ in their $\alpha/\pi$ normalization. Spin dilution from that difference therefore contributes no soft logarithm. Smooth recoil or migration of a test function of order $(1-x)$ against the common soft pole can already give an order-$\varepsilon$ correction. This power check uses their collinear kernels only. It does not determine the full next-to-soft term at finite mass. Their single bare tag treats the partner electron inclusively, and their three electron radiators describe a different measurement from a global four-leg photon veto. [Dixon and Schreiber, Eqs. (11)–(27)](https://arxiv.org/pdf/hep-ph/0402221v2)

Next-to-soft amplitudes can depend on hard derivatives, angular-momentum or spin operators, and one-loop soft terms. Recoil prescriptions and cuts matter at that order, and the soft and small-mass limits are not uniformly interchangeable. An unpolarized next-to-soft theorem cannot simply be substituted for the fixed transverse-spin interference. Universal leading-soft cancellation in the fixed-kinematics normalized asymmetry is established QED factorization, not a new radiative effect. The geometric organization gives explicit full-sky or cap slopes for the **separate** rates and a check on a more complete polarized calculation. [Engel, Signer and Ulrich](https://arxiv.org/abs/2112.07570) · [Engel](https://arxiv.org/abs/2304.11689)
