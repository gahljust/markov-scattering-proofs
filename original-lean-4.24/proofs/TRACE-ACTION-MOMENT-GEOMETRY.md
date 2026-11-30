# A positive geometry for four survival measurements

An observer records the probabilities of returning to the same window at four distinct positive counting settings. On the reversible models of the [return experiment](TRACE-ACTION-POSITIVE-READOUT.md), these data determine three moments of a positive measure. After dividing out the signal strength, the allowed measurements fill a two-dimensional region. Its curved edge is exactly where one visible mode determines every signed return. This geometry describes measurements of a Markov process. Its canonical form has no established identification with a quantum scattering amplitude.

## The region and its physical construction inside the model

Fix the per-step survival probability \(0<z<1\), counting settings \(s_i\in(0,1]\), and a visible spectral interval \(0\le a<b<z\). Write \(d\nu(c)=d\mu(c)/\prod_{i=0}^3(1-s_i c)\) for the reweighted measure recovered from the four readings, with positive total mass. After normalizing it to a probability measure, put \(x=E[c]\), \(y=E[c^2]\). Positivity of the variance and of \(E[(c-a)(b-c)]\) gives
\[
  a\le x\le b,\qquad x^2\le y\le(a+b)x-ab .
\]
Every such point occurs. At a fixed mean \(x\), the point mass at \(x\) gives the lower edge. The mixture on \(a,b\) with mean \(x\) gives the upper edge. Mixtures of these two measures give every vertical intermediate point. On the lower edge every compatible positive measure is concentrated at \(x\). The actual neutral return experiment sits here, at \(x=50023100521/327986233106\). Its electron-visit parity is therefore fixed. On the upper edge only \(a,b\) can carry weight. Both edges have a direct observational interpretation when the specified support bound holds.

These are achievable shapes for finite reversible chains. Given atoms \(c_j\) with positive normalized weights \(w_j\), put \(B_j=\epsilon w_j\prod_i(1-s_i c_j)\). Attach to the observed central state one marked leaf per atom. Give leaf \(j\) hold probability \(c_j/z\), return probability \(1-c_j/z\), and entrance probability from the centre \(p_j=B_j/[z(z-c_j)]\). Choose \(\epsilon>0\) small enough to give the centre the remaining hold probability. Taking stationary leaf-to-centre weight ratio \(p_j/(1-c_j/z)\) proves reversibility. Summing the marked excursions gives the response \(z(1-\sum_jp_j)+\sum_j B_j s/(1-sc_j)\), as required. This construction chooses the absolute signal strength. The full space of unnormalized readings has further constraints.

## Canonical form

Let \(t=(y-x^2)/[(x-a)(b-x)]\). In the interior, \(a<x<b\) and \(0<t<1\). In the orientation \(dx\wedge dy\), the product of the two interval forms gives
\[
 \Omega=\frac{(b-a)\,dx\wedge dt}{(x-a)(b-x)t(1-t)}
        =\frac{(b-a)\,dx\wedge dy}{(y-x^2)((a+b)x-ab-y)} .
\]
In homogeneous coordinates the polar factors are a conic \(YZ-X^2\) and a line \((a+b)X-Y-abZ\). Their degrees sum to three, the degree required for the projective area form. There is no polar divisor at infinity. Taking a boundary normal first gives the negative interval form on the parabola and the positive interval form on the chord. Their endpoint residues are units with opposite orientations. These are the defining residue conditions for this positive geometry. The parabola is affinely equivalent to the graph of the consecutive Chebyshev polynomials \(T_1(t)=t\) and \(T_2(t)=2t^2-1\). The chord comes from the chosen spectral interval. [Arkani-Hamed, Bai and Lam on canonical forms](https://arxiv.org/abs/1703.04541)

The geometry and two-moment inequalities are classical mathematical structures. The project-specific connection is the identification of the variance-zero edge from positive measurements on the seven-port trace, with an exact sign-sensitive consequence for every compatible reversible model. The exact checker reconstructs the moments on 50 reversible stars, including both edges and endpoints, and verifies the form's change of variables. [Run the geometry calculation](../trace_action_moment_geometry.py)
