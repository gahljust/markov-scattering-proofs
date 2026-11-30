# Candidate: canonical forms of all bounded consecutive Chebyshev chambers

Status: derived 2026-11-07; the bounded exact workbench checks passed and the corrected proof survived independent adversarial review. See README.md for the exact scopes and limitations. The proposed new content is the explicit **all-degree chamber formula**, not the interpolation kernel, existence of adjoints, or genus-zero theorem.

## Precise statement

Let n >= 3, F_n(x,y) = T_n(x) - T_{n-1}(y), where T and U are the first- and second-kind Chebyshev polynomials. Orient the affine plane by dx wedge dy and each boundary counterclockwise (outward transverse direction first). We use Kohn et al.’s right-residue convention Res(eta wedge dF/F)=eta. Thus on the normalization the residue is +P*x'(t)/F_y dt. The public workbench uses the first-factor convention and returns its negative; experiment.py compares that negative with the correspondingly clockwise oriented boundary form. Set

N_n = {(j,l): 1 <= j <= n-1, 1 <= l <= n-2, j+l even},

C_n = {(a,b): 1 <= a <= n-1, 1 <= b <= n-2, a+b odd}.

Both sets have delta = (n-1)(n-2)/2 elements. The nodes of the projective curve F_n=0 are

p_(j,l) = (cos(j*pi/n), cos(l*pi/(n-1))), (j,l) in N_n.

For (a,b) in C_n let R_(a,b) be the image of the open diamond

|u-a| + |v-b| < 1

under x=cos(pi*u/n), y=cos(pi*v/(n-1)). These are exactly the bounded chambers. The diamond lies in 0<u<n, 0<v<n-1. Its closure can touch the sides of the closed rectangle; such vertices map to smooth points of the curve and are not pole-bearing boundary vertices.

Let E_(a,b) be the set of grid neighbors (j,l) in N_n with |j-a|+|l-b|=1. Define the **known Morrow-Patterson cardinal polynomials**

L_(j,l)(x,y) = 8 sin^2(j*pi/n) sin^2(l*pi/(n-1)) / [n(n-1)]
  * sum_(r,s >= 0, r+s <= n-3) U_r(p_x) U_s(p_y) U_r(x) U_s(y).

The candidate proposition is that the canonical form of the closure of R_(a,b), in the normalization-based recursive sense, is

Omega_(a,b) = P_(a,b)(x,y) / F_n(x,y) dx wedge dy,

where

P_(a,b) = (-1)^a n(n-1) sum_((j,l) in E_(a,b))
  L_(j,l)(x,y) / [sin(j*pi/n) sin(l*pi/(n-1))].                 (1)

Equivalently, an explicit formula needing no linear solve is

P_(a,b) = 8 (-1)^a sum_(p,q >= 1, p+q <= n-1)
  lambda_(p,q) sin(p*a*pi/n) sin(q*b*pi/(n-1))
  U_(p-1)(x) U_(q-1)(y),                                    (2)

lambda_(p,q) = 2 cos(p*pi/n) + 2 cos(q*pi/(n-1)) > 0.

Only bounded chambers are covered. This does not assert a formula for arbitrary coprime Chebyshev degrees or singular curves in general.

## Proof

### Chambers and singularities

In the angular rectangle,
F_n = cos(pi*u)-cos(pi*v)
    = -2 sin(pi*(u+v)/2) sin(pi*(u-v)/2).
Thus its zero set is the union of the diagonal lines u+v in 2Z and u-v in 2Z. Every full unit diamond centered at an integer pair of odd parity gives a bounded chamber; its boundary is on the curve, and cosine is a diffeomorphism on the open rectangle. The known count of bounded chambers is delta (Yoshinaga, arXiv:2611.00861, Chebyshev proposition). There are delta such diamonds, so they exhaust the bounded chambers. The interior corners are exactly E_(a,b). At the center F_n=2(-1)^a, so F_n has sign sigma=(-1)^a throughout the chamber.

The curve has normalization (x,y)=(T_(n-1)(t),T_n(t)); its delta affine singularities are precisely the ordinary real nodes p_(j,l). These standard facts are proved in the cited Chebyshev proposition. In this consecutive-degree case its sole point at infinity is smooth: homogenization has leading terms 2^(n-1) X^n - 2^(n-2) Y^(n-1) Z, and the derivative with respect to Z is nonzero at [0:1:0]. There are no other singularities.

### Interpolation lemma (known, included to fix constants)

For alpha_j=j*pi/n, beta_l=l*pi/(n-1), the half-grid sine functions
S_(p,q)(j,l)=sin(p*alpha_j)sin(q*beta_l), with p,q>=1, p+q<=n-1,
satisfy

sum_((j,l) in N_n) S_(p,q)(j,l)S_(p',q')(j,l)
  = n(n-1)/8 * delta_(p,p') delta_(q,q').

Indeed, insert (1+(-1)^(j+l))/2 into the full rectangular sum and use ordinary finite sine orthogonality. The alternating part can be nonzero only if p+p'=n and q+q'=n-1. Their sum would be 2n-1, whereas p+q+p'+q' <= 2n-2, which is impossible. The same argument works on C_n with the minus sign. There are delta modes, so the square sine matrix is invertible. Dividing sine values by sin(alpha_j)sin(beta_l) yields precisely the cardinal formula above. This is the second-kind Morrow-Patterson interpolation construction, not a new interpolation theorem.

### Local normalization of residues

At p_(j,l), put alpha=j*pi/n, beta=l*pi/(n-1). The quadratic tangent cone is (A xi^2+B eta^2)/2, where

A = (-1)^(j+1) n^2/sin^2(alpha),
B = (-1)^l (n-1)^2/sin^2(beta).

Because j+l is even, AB<0 and h=sqrt(-AB)=n(n-1)/(sin(alpha)sin(beta)). At an incident sector, the coefficient of the oriented canonical two-form with denominator F_n has numerator sigma*h at the node. To see the sign and factor, analytically choose coordinates L_+, L_- such that the quadratic part is sign(A)*L_+ L_-/2 and |det(dL_+,dL_-)/det(dxi,deta)|=2h. The positively oriented quadrant form has positive coefficient in dxi wedge deta. Multiplying it by F_n gives sign(F_n)*h at the vertex. Equivalently, the right normalization residue of P/F_n dx wedge dy is +P*x'(t)/F_y(x(t),y(t)) dt, and its residues on the two branches are opposite numbers of absolute value |P(p)|/h. The sign sigma selects the sector R_(a,b).

Formula (1), by cardinal interpolation, has exactly these values sigma*h at each incident node and zero at every other node. Thus its normalization residue has the desired oriented endpoint residues at all boundary endpoints and zero at unused nodes. Nodes shared by two bounded chambers cause no conflict: each form is checked against its own incident sector; opposite sectors can give the same scalar numerator value and adjacent sectors give opposite values.

### No missing poles; uniqueness

The rational two-form P/F_n dx wedge dy has a simple pole only on F_n=0, because deg(P)<=n-3. In the chart x=1/z, y=w/z its coefficient in dz wedge dw is -z^(n-3)P(1/z,w/z)/F_n^h(1,w,z); there is no polar divisor z=0.

On the normalization, +P*x'/F_y dt has at worst simple poles at the two preimages of each node. This also follows directly from

+x'/F_y = -U_(n-2)(t)/U_(n-2)(T_n(t)).

The ratio cancels to -1/Q_n(t). More explicitly, writing M=n(n-1),

Q_n(t) = U_(M-1)(t) / [U_(n-1)(t) U_(n-2)(t)].

This follows from U_(n-2)(T_n(t)) U_(n-1)(t)=U_(M-1)(t), which is the sine multiplication identity. Since n and n-1 are coprime, the two denominator root sets are disjoint subsets of the simple roots of the numerator. Hence Q_n is a degree (n-1)(n-2) polynomial with simple roots

t_k=cos(k*pi/M), 1<=k<M, n does not divide k, n-1 does not divide k.

These are exactly the two normalization preimages of each node. The points where x'=F_y=0 but the curve is smooth are removable. At t=infinity, degree counting gives O(t^-2)dt, so there is no pole. In particular, the diamond corners on x=+/-1 or y=+/-1 are smooth, removable points of this residue; they must not be treated as additional interval endpoints.

The canonical one-form of the oriented boundary arcs on P^1 has precisely the same simple endpoint residues. Their difference is a holomorphic one-form on P^1, hence zero. This proves all recursive residue conditions. Uniqueness follows because P^2 has no nonzero holomorphic two-form (or directly from the injective node interpolation map). This establishes (1).

Finally, substitute the kernel expression in (1) and sum the at most four neighbors. The one-dimensional identity sin((a-1)theta)+sin((a+1)theta)=2cos(theta)sin(a*theta), with sine zero at excluded rectangle-edge indices, gives (2). Positivity of lambda follows from p/n+q/(n-1)<1 for p+q<=n-1.

## Structural consequence under consideration

If the node coordinates of a numerator are normalized by h_(j,l), and a chamber form is additionally multiplied by (-1)^a, the chamber-to-node matrix is exactly the 0/1 nearest-neighbor adjacency block A of the (n-1) by (n-2) grid. The two half-grid sine matrices diagonalize it with the positive multipliers lambda_(p,q). In particular the bounded chamber forms form a basis of the full delta-dimensional space of forms P/F_n dx wedge dy with deg(P)<=n-3. The abstract basis fact already follows from Yoshinaga’s chamber relations; it is not a new claim. Here the explicit adjacency/sine realization supplies an inverse transform as well as a construction. Explicitly, if P=sum c_(p,q) U_(p-1)(x) U_(q-1)(y), then P=sum z_(a,b) P_(a,b), where

z_(a,b) = (-1)^a/[n(n-1)] * sum_(p,q>=1,p+q<=n-1)
  [c_(p,q)/lambda_(p,q)] sin(p*a*pi/n) sin(q*b*pi/(n-1)).       (3)

This follows directly from the half-grid sine orthogonality. The grid spectral theorem and Morrow-Patterson orthogonality are established ingredients; the proposed contribution is their identification with this canonical-form map.

## Novelty boundary

General rational-polypol adjoint theory, canonical forms via mixed Hodge theory, the nodal cubic form, Morrow-Patterson interpolation, and rectangular grid eigenvalues are prior art. Merely solving a small adjoint instance would not be a new result. The narrower candidate is formulas (1)-(2) uniformly for every n and every bounded chamber, with explicit branch/sector normalization and at most four-node support, together with the explicit chamber-to-residue transform. A bounded search has not yet located this formula in positive-geometry literature, but absence from that search does not prove novelty. See LITERATURE.md once completed.
