# What the zeros of soft Møller radiation count

The massive charges determine moving interval endpoints on a projective line. Their relative canonical forms reconstruct the soft current on each fiber. The locus where both physical polarizations vanish can then be found from a pair of quadratic forms. The physical result is six special directions. A complex elliptic surface explains how those directions occur and supplies an observable whose spectrum can be measured in principle.

## One scalar function determines the leading angular intensity

Use the elastic center-of-mass frame, with a fixed incoming electron axis $a$, outgoing axis $b$, $\cos\theta=a\cdot b$, and equal electron speed $0<\beta<1$. The two other momenta point along $-a,-b$. Let $n$ be a photon direction and strip off its energy. Multiplying the four signed linear factors $p_i\cdot(1,n)$ gives the positive function
$$
 R(n)=\frac{1-\beta^2(b\cdot n)^2}{1-\beta^2(a\cdot n)^2},
 \qquad f(n)=\log R(n).
$$
The choice of overall charge sign sends $f$ to $-f$ and leaves the intensity invariant. Charge conservation projects the four-current onto its two tangential components. For unit electron charges the coefficient of soft emission is
$$
 W(n)=-J^2=|\nabla_{S^2} f|^2,\qquad
 \frac{d\sigma_\gamma}{d\sigma_{\rm elastic}}
 =\frac{\alpha}{\pi}\frac{d\omega}{\omega}\,
 W(n)\frac{d\Omega}{4\pi}+\text{terms less singular in }\omega .
$$
This uses minimal QED's leading soft theorem. The relative differentials $d_zf$ and $d_wf$ are sums of the canonical interval forms with endpoints on charged-leg divisors. Their product on $w=\bar z$ gives $W\,d\Omega$, with the sphere metric and physical contour supplied. [Interval derivation](../soft/moving_fibers.md) · [Celestial soft current](https://arxiv.org/abs/1705.00608)

## Exactly six directions for four equal-mass electron legs

Write $k=\beta^2$, $A=I-kaa^T,\ B=I-kbb^T$. Both are positive definite. The homogeneous quotient $R=n^TBn/(n^TAn)$ is stationary exactly when $Bn=tAn$, where $t=R(n)$. Its real symmetric generalized eigenproblem gives
$$
 \det(B-tA)=(1-t)\big[(1-k)(1-t)^2-k^2\sin^2\theta\,t\big].
$$
For $0<\theta<\pi$ there are three simple positive roots, one equal to 1 and the others positive reciprocals on opposite sides of 1. Each gives two antipodal unit vectors. The normal pair $\pm(a\times b)/|a\times b|$ is the saddle. The other four directions, the two extrema and their antipodes, lie in the scattering plane. If $\varphi$ is the signed in-plane photon angle measured from $a$ toward $b$, their locations obey
$$
 \boxed{\ \cos(2\varphi-\theta)=\frac{\beta^2}{2-\beta^2}\cos\theta\ }.
$$
This follows either by differentiating $R(\varphi)$ or by diagonalizing the two in-plane quadratic forms. The scattering plane and its normal have reflection symmetry, so a stationary point on the plane found this way is stationary on the sphere. At a right angle the four planar points coincide with the hard-leg axes even at finite mass. In the high-energy limit their separation from those axes is $|\cot\theta|/\gamma^2+O(\gamma^{-4})$ at fixed generic angle. Thus resolving the planar locations in a highly boosted experiment can be difficult. With zero speed or collinear elastic scattering the entire leading current vanishes, outside the six-point hypothesis.

The normal Møller radiation zero was published in 1982–83, including finite-energy conditions for an exact tree zero. Finite-mass planar zeros of other processes and radiation-zero methods also have precedent. We have not identified a primary source tabulating this entire equal-mass Møller classification. The statement above rests on direct derivation. A nonsymmetric planar example in the full eight-diagram amplitude has zero leading soft factor, yet a nonzero finite amplitude. This distinction determines the photon-energy range in which a dip should be sought. [Original electron bremsstrahlung null](https://doi.org/10.1103/PhysRevD.28.624) · [Massive quark planar zeros](https://arxiv.org/abs/hep-ph/9712314) · [Exact finite-mass spin test](../zeros/spinor_validation.md)

## The elliptic family behind the real zeros

Consider the complex quadric $X=\{K_0^2=\mathbf K\cdot\mathbf K\}\subset\mathbb P^3_{\mathbb C}$, which is a copy of $\mathbb P^1\times\mathbb P^1$. The dot here is the complex bilinear spatial dot product. Sending $[K_0:\mathbf K]$ to $[\mathbf K]$ is a double cover of $\mathbb P^2$ branched on the conic $\mathbf K^2=0$. A level $R=t$ is the inverse image of the plane conic $\mathbf K^T(B-tA)\mathbf K=0$. Generically the conic is smooth, meets the branch conic in four distinct points, and its inverse image has genus one by Riemann–Hurwitz.

The pencil has eight transverse base points on $X$. Downstairs the two base equations imply $(a-b)\cdot\mathbf K=0$ or $(a+b)\cdot\mathbf K=0$. On each line the remaining positive-definite real quadratic has two distinct nonreal projective roots. The intersection of the two lines is a real normal direction, outside the quadratic. No base point lies on the branch conic, since there it would also obey $a\cdot\mathbf K=b\cdot\mathbf K=0$. The preimages therefore double the count. Blowing them up gives a rational elliptic surface with a section from each resolved base point.

In a pencil parameter $u$ for the two quadrics defining the lifted fiber, their determinant quartic factors as
$$
 u(1-t-u)\left[(1-t-u)^2-k(1-t)(1-t-u)-k^2 t\sin^2\theta\right].
$$
Its discriminant in $u$ is
$$
 k^6\sin^4\theta\,t^2(1-t)^2
 \big[(1-k)(1-t)^2-k^2t\sin^2\theta\big]^2
 \big[(1+t)^2-4t\cos^2\theta\big].
$$
For $\theta\ne\pi/2$, the three real positive critical values each have a fiber of two rational curves crossing at the two real photon zeros (Kodaira $I_2$). At 0 and $\infty$ the fiber also splits in two, with nonreal nodes. At $e^{\pm2i\theta}$ a single node forms in an irreducible fiber (Kodaira $I_1$). The local factorizations give five $I_2$ and two $I_1$ fibers, with Euler numbers summing to 12. At $\theta=\pi/2$ the two conjugate singular values coincide at $-1$ and give a sixth $I_2$. A spatial reflection interchanges $a,b$ and sends $t$ to $1/t$. On a regular level a second commuting pair of involutions gives a fixed-point-free involution, hence translation by nonzero two-torsion on the elliptic fiber. [Independent fiber-by-fiber proof](../review/zeros-and-pencil.md) · [Symbolic discriminant and stationarity checks](verify_pencil.py)

Biquadratic pencils and lists of singular elliptic fibers are established mathematics. What is specific here is the physical soft-current ratio, the real photon zeros at nodes, and the differential photon distribution obtained by pushing the squared current onto its levels. Regular real levels are closed curves. An ordinary prescription that only specifies pole residues on an elliptic curve leaves an arbitrary holomorphic one-form. In this application a physical metric, a real contour, and the sewn soft currents determine the measured differential. [Elliptic surface configurations](https://www.math.colostate.edu/~miranda/preprints/Perssonslist.pdf) · [Measured level spectrum](../review/level-spectrum.md)

## Counting zeros for many massive charged legs

Let $H_i=0$ be $N\ge2$ distinct smooth $(1,1)$ divisors on $X$, two meeting transversely at a time with no triple intersections. Let all $q_i\ne0$ with $\sum_i q_i=0$. Assume the logarithmic one-form $\alpha=\sum_i q_i\,d\log H_i$ has isolated zeros away from the divisors. Then the exact **complex** zero count with multiplicities is
$$
 \boxed{\quad N^2-3N+4.\quad}
$$
Neutrality cancels the contribution from changing the common section trivialization. Split the two components of $\alpha$ along the two rulings. Multiplying both by $\prod H_i$ makes regular sections of $\mathcal O(N-2,N)$ and $\mathcal O(N,N-2)$ because the corresponding differential bundles are $\mathcal O(-2,0)$ and $\mathcal O(0,-2)$. Their total intersection number is $(N-2)^2+N^2$. At a smooth point belonging to just one divisor the logarithmic differential has a nonzero residue, so the two sections cannot both vanish there. At a transverse crossing with local equations $u,v$, their common linear term in any local one-form basis is a unit times $q_i v\,du+q_j u\,dv$. They have a simple common zero there after clearing denominators. There are $2\binom{N}{2}=N(N-1)$ such points. Subtracting them proves the count. Equivalently it is the Euler characteristic of the divisor complement. This is a specialization of the well-established theory of logarithmic critical points. [Catanese, Hoşten, Khetan and Sturmfels](https://arxiv.org/abs/math/0406533)

For $N=4$ there are eight complex zeros for the stated Møller kinematics, six on the physical sphere and two off it. The two off the sphere are the nodes at the remaining branch values, with both nodes on the same level in right-angle scattering. For $N=5$ the exact check gives 34 simple intersections, including 20 boundary crossings and 14 zeros off the poles in a strictly timelike example. The five-pole example tests the algebraic theorem with residues $1,1,1,1,-4$ and does not enforce scattering momentum conservation. Future-timelike masses ensure a smooth real soft potential on the physical sphere. For more legs the theorem alone does not tell how many of the complex zeros are physical. Momentum conservation, common velocities, lightlike limits and higher-order coincidences require their own checks. [Exact five-pole certificate](verify_pencil.py)

For a conserved $3e^-\to3e^-$ example with six different timelike momenta of the same mass and signed unit charges, the count predicts $22$ complex zeros. Exact elimination finds $52$ simple intersections and removes $30$ divisor crossings. A separate real-coordinate Sturm count finds **eight physical photon directions** for this event. The result depends on the specified momenta and is a statement about leading soft radiation. [Six-leg kinematics and complex certificate](six_leg.md) · [Physical zero count](six_leg_real.md)
