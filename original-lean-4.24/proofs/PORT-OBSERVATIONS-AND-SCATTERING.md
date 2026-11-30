# When a particle-mode observation predicts a scattering amplitude

A local lossless wave rule is uniquely determined on **every finite probability row** if it respects the merging of indistinguishable labels and transmits a wave unchanged through an equal two-port line. In a network built with that rule, the chance of a parity flip on the visible Markov trace and the distribution of time spent on hidden routes determine the whole one-excitation scattering matrix in a fixed port convention. A separate binary counting experiment supplies an interval in a Markov polytope whose canonical form gives the change in scattering phase. These results address a restricted class in the Trace Institute’s two conjectures. [White paper, Table 1](https://traceinstitute.org/papers/Trace-Whitepaper.pdf#page=8)

In one example the original seven-way walk has no coherent mode of exact period four. An observer who keeps six outcomes and groups them three against three does see such a mode. The same balance predicts complete resonant conversion of a travelling excitation in the open model. Changing the duration assigned to the hidden outcome preserves that particle-mode observation and can change conversion at a second frequency from \(36/37\) to zero. The seven-way walk comes from [Claude’s round twelve construction](../explore/round12-brief.md).

## Which wave rule follows from observer agreement?

Let \(p\) be a strictly positive probability row on a finite set. Give complex functions of the labels the inner product \(\langle f,g\rangle_p=\sum_i p_i\overline{f_i}g_i\). Specify three conditions on a family of local responses \(C_p\).

1. A superposition of inputs gives the same superposition of outputs, and the response preserves this inner product.
2. If \(\pi\) groups fine labels, \(q_j=\sum_{\pi(i)=j}p_i\), and the input is constant within each group, then \(C_p(f\circ\pi)=(C_q f)\circ\pi\). This condition concerns the outgoing wave on those preparations. Agreement on classical label counts alone is weaker.
3. At a two-port junction with equal weights, the wave exits the opposite port with amplitude \(+1\) in a calibrated phase convention. This is freely transmitting propagation in the wave experiment. Equal probabilities in the routing experiment specify the row.

Then there exists exactly one response family,

$$
(C_p f)_i=2\sum_j p_jf_j-f_i .
$$

For necessity, merging to a single label first gives \(C_p1=1\). On a binary observation of an event \(A\) of weight \(x\), its indicator has an output \(a(x)\) inside and \(b(x)\) outside. For \(0<x<1/2\) take three cells of weights \(x,1/2-x,1/2\). Set \(A\) to the first cell and \(B\) to the last. The equal-half test gives \(C1_{B^c}=1_B\). Taking its inner product with \(C1_A\) gives \(b(x)/2=x\). Taking the inner product with \(1\) gives \(xa(x)+(1-x)b(x)=x\). Consequently \(C1_A=2x-1_A\). Complements give \(x>1/2\), and the calibration handles equality. Applying this to each single label and adding the columns proves the formula for every finite row, including irrational weights. Conversely \(2\,\mathbb E_p-I\), with the mean interpreted as a constant function, reflects in the constants. It preserves flux, commutes with every stated grouping and passes the two-port test. [Lean existence and uniqueness proof](../MarkovScattering/PortRefinementRigidity.lean)

In coordinates \(u_i=\sqrt{p_i}f_i\) giving ordinary squared-amplitude flux, this is the known weighted Grover/Szegedy reflection \(2|\sqrt p\rangle\langle\sqrt p|-I\). Choosing the identity at every vertex of degree at least three and the usual reflection at degree two preserves flux, all raw counts and the equal two-port calibration. It fails the grouping \(1/2=1/4+1/4\). The refinement condition therefore has observable content. The result here characterizes an established reflection under explicit observer requirements. Priority for this converse is unestablished. [Szegedy](https://arxiv.org/abs/quant-ph/0401053) · [Wong on weights and merging equal edges](https://arxiv.org/abs/1703.10134) · [Formal change of coordinates](../MarkovScattering/PortReadoutBridge.lean)

## A trace, a closed propagation experiment and an open scattering experiment

At each encounter the ordinary gate draws label \(j\) with probability \(p_j\). Its transition matrix on successive draws has every row equal to \(p\) and satisfies detailed balance. Partition the visible labels into two nonempty groups with masses \(p_0,p_1\) and write \(q=p_0+p_1\). A hidden label with positive integer flight duration \(\ell\) has aggregate weight \(r_\ell\), where \(\sum r_\ell=1-q\). Each flight returns to the same junction. Its length and routing are part of the model. Directed delay tracks are deterministic steps of an ordinary Markov chain. Only the local label kernel needs detailed balance.

* **Ordinary trace.** Observing the draw chain on the visible subset gives the row \(p_j/q\) there, by summing repeated hidden draws. A visible event in group zero flips a parity register. Its one-step sign correlation is \(\lambda=1-2p_0/q\). Recording also the number \(T\) of hidden ticks before the next visible exit gives

$$
H_j(z)=\mathbb E[z^T\,1_{\{\text{exit }j\}}]
       =\frac{p_j}{1-\sum_\ell r_\ell z^\ell}.
$$

In particular \(H_j(0)=p_j\), and \(1-q/\sum_j H_j(z)=\sum_\ell r_\ell z^\ell\). A common travel tick for the external update has been taken out of the clock. Routes of identical duration are recovered in aggregate.

* **Closed propagation.** Put a bit on each visible coordinate and flip the bit indicated by the observed port. This also follows by projecting the original cube onto its visible coordinates and sampling at visible flips. In the sector measuring the parity of group zero, prepare the coherent direction with entries \(\sqrt{p_j/q}\). Signed translation and the selected reflection act on the two grouped directions as a rotation with cosine \(\lambda\). The \(n\)-step overlap is \(T_n(\lambda)=\cos(n\arccos\lambda)\). The ordinary parity correlation is \(\lambda^n\). The rotating pair has eigenvalues \(+i,-i\) precisely at \(\lambda=0\). This diagnoses a four-update oscillation for the coherent observer. The classical labels can be random. [Independent cube calculation](../cube_port_spectrum.py) · [Moore and Russell on hypercube quantum walks](https://arxiv.org/abs/quant-ph/0104137)

* **Open propagation.** Replace the visible returns by external lines with deterministic free travel. The matched external states are \(|j,g_j\rangle\), a travelling mode and a stable target label. An internal flight stores the excitation with no outgoing travelling wave until it returns. Each complete flight of length \(\ell\) gives \(t_\ell=z^\ell\), \(z=e^{i\omega}\). The stable states are degenerate, and the propagation conserves excitation number. The closed and open experiments use the same row and local rule with different external connections. The target labels, routing and coherent flux measurement are physical hypotheses.

For any number of external channels let \(q=\sum_{\rm ext}p_j\), \(b_j=p_j/q\) and \(v_j=\sqrt{b_j}\). Define

$$
J(z)=\sum_\ell r_\ell\frac{1-z^\ell}{1+z^\ell},\qquad
s(z)=\frac{q-J(z)}{q+J(z)},\qquad
S(z)=-I+[1+s(z)]vv^\top .
$$

To derive this, let \(Y\) be the square-root weighted sum of all incoming amplitudes and \(y_\ell\) the outgoing amplitude of delay \(\ell\). The reflection gives \((1+t_\ell)y_\ell=2\sqrt{r_\ell}\,Y\). Substitution in \(Y\) gives \((q+J)Y=\sum_{\rm ext}\sqrt{p_j}\,u_j\). Substituting once more gives \(S\). Identically routed duplicate hidden labels can be merged by the refinement theorem. On the unit circle \(J\) is purely imaginary away from its poles, so \(s\) has unit modulus. A delay at \(t_\ell=-1\) is handled by a rational limit. Its singular term cannot be canceled by other positive routes at the same frequency since their tangent residues have the same sign. The orthogonal external combinations have fixed eigenvalue \(-1\).

For two external groups the conversion curve is

$$
\Pr(0\to1;\omega)=
\frac{1-\lambda^2}
 {1+\left[\sum_\ell (r_\ell/q)\tan(\ell\omega/2)\right]^2}.
$$

At resonance \(\omega=0\), perfect conversion is equivalent to the closed experiment’s quarter cycle. In the two-group wave space the first positive return of the full rotation to the identity then occurs at exactly four updates. With one single-tick return the positive half-width in \(\tan(\omega/2)\) is \(q/(1-q)\). The peak rate is unchanged on interchanging the two weights. A calibrated, signed reflection at resonance distinguishes them. For three or more resolved external channels the pairwise peaks \(M_{ij}=4b_i b_j\) determine every \(b_i=\tfrac12\sqrt{M_{ij}M_{ik}/M_{jk}}\) using distinct labels. [Lean feedback and flux](../MarkovScattering/EmitterPortResponse.lean) · [Normalized-coordinate bridge](../MarkovScattering/PortReadoutBridge.lean) · [Formal period-four equivalence](../MarkovScattering/PortParityMode.lean) · [Exact multichannel calculation](../port_trace_scattering.py)

## How an interval in the Markov polytope gives the scattering phase

Use a separate ordinary binary detector. First calibrate it by returning a fair bit on a hidden route and a bit of adjustable bias \(c\in[0,1]\) on a visible route. Its probability to report one fills the entire interval

$$
I_q=[L,U],\qquad L=(1-q)/2,\quad U=(1+q)/2,\qquad u_{\rm cal}=L+qc.
$$

The rows \((u,1-u)\) form a literal segment in a stochastic row simplex. Both endpoints can be set using the external switch. Next put a fair bit on a visible route. On a hidden route of \(\ell\) ticks, continue independently at each tick with probability \(0\le z<1\). Count complete successful blocks of \(\ell\) ticks before the first failure and report one if that count is odd. This gives \(z^\ell/(1+z^\ell)\) by summing a geometric series. The ordinary probability of reporting one is

$$
u(z)=q/2+\sum_\ell r_\ell\frac{z^\ell}{1+z^\ell}
     =\frac{1-J(z)}2.
$$

The calibrated interval and the clock observation together give the active scattering eigenvalue and its logarithmic derivative,

$$
s(z)=\frac{u(z)-L}{U-u(z)},\qquad
d\log s(z)=u^*\Omega_{I_q},\qquad
\Omega_{I_q}=\frac{(U-L)\,du}{(u-L)(U-u)}.
$$

The form has residues \(+1\) at \(L\) and \(-1\) at \(U\) in that orientation. For real \(z\) sufficiently close to one, \(u(z)\) lies inside the calibration segment. Its limit is the midpoint and gives \(s(1)=1\). If the hidden weight exceeds the external weight, \(u(0)\) can lie below \(L\). These rational identities extend to the physical circle, where \((1/i)d\log s\) is the change of scattering phase. A complex \(z\) is an analytic continuation of the real clock measurement. The normalized phase and the independently measured \(v\) recover the complex matrix \(S\). The same interval can support different amplitudes when the clock map changes. The earlier clock construction assigned intervals to individual amplitude zeros. Here one calibrated interval and one positive counting protocol work for every finite list of return lengths in this model. [Positive geometries and canonical forms](https://arxiv.org/abs/1703.04541) · [Earlier per-resonance intervals](../resonance-clocks.md) · [Formal link from ordinary parity and interval odds to the wave output](../MarkovScattering/PortClockInterval.lean)

There is also a geometry of the adjustable parameters. For one hidden tick, the three weights form a triangle. Let \(v_{\rm r}=2p_0/q-1\) be the signed external reflection at resonance and \(h=q/(1-q)\) the measured half-width. Then \(p_0=(1+v_{\rm r})h/[2(1+h)]\), \(p_1=(1-v_{\rm r})h/[2(1+h)]\), \(r=1/(1+h)\). The triangle's canonical form in these coordinates is \(2\,dv_{\rm r}\wedge dh/[(1-v_{\rm r}^2)h]\), the product of the interval forms. At the vertex \(q=0\) the branch ratio becomes unobservable.

For the balanced seven-way example, turning the visible calibration switch off and on gives endpoint readouts \(1/14\) and \(13/14\). Give each clock tick a one-half chance to continue. The probability to report one is then \(10/21\). Its distances from the two calibrated endpoints are \(17/42\) and \(19/42\). Their ratio \(17/19\) is the active eigenvalue at this real clock setting. Repeating the timing experiment or using its exact first-return law determines the rational function to continue to wave frequencies.

## Recovering hidden durations from a conversion experiment

An exact two-channel intensity curve with a nonzero peak gives \(F(\omega)^2=P(0)/P(\omega)-1\), where \(F=\sum_\ell w_\ell\tan(\ell\omega/2)\), \(w_\ell=r_\ell/q\). Positive weights give \(F'(0)>0\) when any delay is present, fixing the analytic square root near zero. Distinct finite positive integer durations are identifiable. In particular the first positive zero of conversion is at \(\pi/\ell_{\max}\). Equivalently put \(K(z)=J(z)/q\), determined by the analytic germ \(K(e^{i\omega})=-iF(\omega)\). Then

$$
\frac{K(0)-K(z)}2
=\sum_\ell w_\ell\frac{z^\ell}{1+z^\ell},\qquad
[z^n]\,\frac{K(0)-K(z)}2=\sum_{\ell\mid n}(-1)^{n/\ell-1} w_\ell .
$$

The last identity determines \(w_n\) after the smaller divisors. Finally \(q=1/(1+\sum w_\ell)\). This exact-data inverse assumes a calibrated frequency scale, one junction, deterministic return lengths and no extra loss or phases. Its stability with noisy data remains to be determined.

Three coefficients of the shape already test the single-duration hypothesis. The coefficients of \(\omega,\omega^3,\omega^5\) in the signed square root, divided by the corresponding coefficients of \(\tan(\omega/2)\), give \(m_j=\sum_\ell w_\ell\ell^{2j+1}\) for \(j=0,1,2\). Then

$$
m_0m_2-m_1^2=\tfrac12\sum_{\ell,k}w_\ell w_k\,\ell k(\ell^2-k^2)^2.
$$

For nonempty positive support, equality holds exactly when all occupied durations agree. Two hidden labels with identical durations and routing remain indistinguishable. [Lean equality criterion](../MarkovScattering/EmitterDelayMoments.lean) · [Exact recovery from the wave and from the ordinary trace](../port_trace_scattering.py)

## What the examples distinguish

| Preparation or change | Exact model reading |
|---|---|
| Keep all seven uniform coordinate flips | Every parity has \(\cos\theta=1-2m/7\), so no quarter cycle occurs. For \(m=1,\ldots,6\), \(2\cos\theta\) is rational and nonintegral. A root of unity and its inverse have an algebraic-integer sum, so these eigenphases have infinite order. The remaining eigenvalues are \(+1,-1\). |
| Use one hidden tick and group the other six as \(3+3\) | \(q=6/7,\ \lambda=0\). Conversion is \(36/[36+\tan^2(\omega/2)]\). Grouping them \(2+4\) on the same raw row gives peak \(8/9\). |
| Keep the \(3+3\) trace but give the hidden route two ticks | The peak stays at one. At \(\omega=\pi/2\), the original predicts \(36/37\) and the two-tick route gives zero. |
| Keep one measured port frequency \(1/7\) | The anisotropic row \((1/7,5/14,1/10,1/10,1/10,1/10,1/10)\) has a half-sum and a quarter cycle on the full cube. The uniform row does not. Measuring every singleton frequency resolves the difference. |

A second probe tests whether a target label persists in the specified joint-state model. Complete the space by letting a mismatched input \(|0,g_1\rangle\) or \(|1,g_0\rangle\) propagate freely. Prepare \(g_0\) with weights \((1/4,1/4,1/2)\) and one hidden tick. A normalized pulse of \(N\) identical in-phase time bins has outgoing conversion amplitude given by the filter \((1+z)/2\). Counting every outgoing bin gives exactly \(1-1/(2N)\). This finite example accounts for the bandwidth of the incoming pulse.

Two separated four-bin pulses in mode zero therefore produce at most one conversion. The probabilities of zero, one and two converted pulses are \((1,63,0)/64\). In a control that resets the target to \(g_0\) between pulses they are \((1,14,49)/64\). The one-pulse predictions agree, including the first target readout. The two-pulse count tests persistence against this reset control. A classical device with persistent memory can also have zero double conversions. Establishing phase coherence calls for a calibrated interference measurement. [Pulse calculation](../port_trace_scattering.py) · [Experimental passive photon–atom swap](https://arxiv.org/abs/1711.10974)

## A complementary reversible-graph check

An independent construction uses the self-adjoint graph Laplacian of a lazy reversible walk as its wave generator. For two identical half-line leads touching one doorway and a core with at most \(N\) vertices, the first \(2N\) raw probabilities of returning to the doorway (including time zero), the lead step probability, and the two initial lead departure probabilities determine the full open-band two-channel scattering matrix. Subtracting known lead excursions gives a finite spectral measure of rank at most \(N\). Its first \(2N\) moments fix its visible poles and weights. When both contacts match the lead hopping, the complete-conversion energies are the interlacing roots between consecutive visible side poles that fall inside the band. An empty side graph gives perfect conversion across the open band.

For a four-state core, counts through step seven predict complete conversion at \(E=1/4\) and zero at \(3/16\) and \(3/10\). An internal excitation on twin branches can be shifted through \(1/4\) without changing any exterior observation. The graph-Laplacian wave generator and the degenerate channel assignment are additional physical hypotheses in this second construction. [Derivation and exact checks](../reversible_emitter_scattering.py) · [Earlier atomic coupled-channel construction](../induced-force-channel-conversion.md) · [Earlier finite-array inverse problem](../waveguide-inverse.md)

## Scope and reproduction

The project result is the chain of implications from coherent refinement and a two-port calibration, through an ordinary trace, to mode recognition and scattering in this family. Weighted walks, scattering from quantum graphs, and photon–atom transfer have published precedents. Identifying physical electrons or photons, deriving the target levels and routings, and obtaining general QFT amplitudes or their ABHY geometries remain open. No fundamental coupling is predicted by this model. [Weighted walks with external leads](https://arxiv.org/abs/2002.05261) · [Frequency-dependent graph scattering](https://arxiv.org/abs/2211.00920) · [ABHY kinematic scattering forms](https://arxiv.org/abs/1711.09102)

The interval \(I_q\) is a genuine positive geometry for the phase observation. A scattering associahedron would additionally need the physical channel variables and their factorization boundaries. The project's ordered scalar construction supplies those in another family. Here \(\pi\) enters through a half-period of the measured phase. The adjustable routing weights leave the electromagnetic coupling and any golden-ratio assignment undetermined. [Ordered scalar factorization](ACTION-AND-THE-TWO-CONJECTURES.md)

The ports group in the [research toolkit](../research-toolkit.md) runs the exact calculations. Lean covers family existence and uniqueness, three-port feedback and flux, the normalized-coordinate bridge, the real-clock interval odds and derivative, and the delay-moment equality criterion. The arbitrary-delay matrix on the physical circle, frequency inverse, cube application and finite-pulse interpretation have written derivations and exact algebraic checks.
