# Signed wall reaches and a common planar projection

Use material coordinates $(s,u,v)$, with $s$ along the entrance tube and the two transverse coordinates in intervals of length one. The two forced diagonal poses of a traversal with $V>\sqrt3$ belong to continuous lower and reversed-upper yaw ranges up to yaw $\pi/4$. The reversed elbow uses $-s$ as its longitudinal coordinate. Its initial yaw may differ from zero. [Compulsory yaw angles](SLAB_REFINEMENT.md#compulsory-yaw-angles-from-a-square-width) · [Longitudinal sign](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns)

## The two signed wall reaches

At a lower yaw $\theta\in[0,\pi/2]$ write the transported longitudinal axis as

$$
w=(\kappa\cos\theta,\kappa\sin\theta,p),
\qquad \kappa=\sqrt{1-p^2}.
$$

Let $h,n$ be the two unit material transverse vectors that map to $(-\sin\theta,\cos\theta,0)$ and $(-p\cos\theta,-p\sin\theta,\kappa)$, respectively. The first is the signed direction of the diagonal span gradient. The second is the normalized transverse component of the slab normal. For a displacement $(t,z)$ in the material coordinates, with $z$ transverse, the two world coordinate differences are

$$
X_\theta(t,z)=\cos\theta\,(\kappa t-p\,n\cdot z)-\sin\theta\,h\cdot z,\qquad
Y_\theta(t,z)=\sin\theta\,(\kappa t-p\,n\cdot z)+\cos\theta\,h\cdot z .
$$

Suppose the three material points $b,b+A,b+C$ belong to a passing body. At a compulsory lower yaw the two inequalities

$$
X_\theta(C-A)>1,\qquad Y_\theta(A)>1
$$

cannot both hold. In that pose the endpoint $b+C$ has $x\le1$ and the endpoint $b$ has $y\ge0$. The point $b+A$ would then have $x<0,y>1$. This uses the signs of two different displacements at the same yaw. Bounds uniform over the supported frames of a compulsory yaw can therefore certify a forbidden triple before finding the translations or the actual yaw frame. 

### A triple whose three distances are below three

Suppose that at the first lower yaw with $\tan(\theta/2)=1/4$ the frame has $|p|\le13/100$, and $h$ has positive dominant coordinate along $u$ and transverse ratio at most $1/2$. These assumptions give

$$
\kappa\ge99/100,\qquad h_u\ge89/100,\qquad |n_u|\le9/20.
$$

Take

$$
A=(177/100,3/10,0),\qquad C=(14/5,0,0).
$$

Both signed comparisons hold uniformly. For the first use

$$
\frac{15}{17}\left(\frac{99}{100}\frac{103}{100}
 -\frac{13}{100}\frac9{20}\frac3{10}\right)
 +\frac8{17}\frac{89}{100}\frac3{10}>1.
$$

For the second use

$$
\frac8{17}\left(\frac{99}{100}\frac{177}{100}
 -\frac{13}{100}\frac9{20}\frac3{10}\right)
 +\frac{15}{17}\frac{89}{100}\frac3{10}>1 .
$$

The three squared distances are $|A|^2$, $|C|^2$ and $|C-A|^2$, each strictly below nine. The yaw lies below $\pi/4$ and is compulsory for $V>\sqrt3$. [Lean scalar checks](JointBands.lean)

There is a positive-volume family of such triples inside a single marked diagonal mask. Suppose that at $\pi/4$ the pitch is zero and the span direction is exactly the positive $u$ direction. Write $u,v\in[0,1]$. After translating the common longitudinal center the mask is described by

$$
\max(0,\rho-c)\le |s|\le\rho,\qquad
\rho=d+u,\qquad c=\sqrt2 .
$$

For any $1\le d\le29/20$, use source points with $29/20\le\rho\le17/10$ and $\rho-72/25\le s\le\rho-14/5$. At $b+C$ the longitudinal interval is $[\rho-2/25,\rho]$, and at $b+A$ it is $[\rho-111/100,\rho-103/100]$ with half-span $\rho+3/10$. All three regions satisfy the mask inequalities, using $c>141/100$ for the middle one. They lie in the transverse square since $u+3/10\le1$. Their longitudinal ranges are disjoint. The source set has volume $(1/4)(2/25)=1/50$, so the translated-triple measure comparison subtracts at least $1/50$ from the volume of this diagonal mask. [Measure comparison](WING_MATCHING.md#translating-a-forbidden-triple)

## Joining the two planar angle ranges

Suppose every compatible unit slab has longitudinal normal magnitude at most $p_*<1/\sqrt3$ and projected transverse ratio at most $r<1$. Assume the two marked span directions have the same **signed** dominant transverse axis $u$, in the lower and reversed-upper elbow conventions. Along each forced yaw range, $h$ stays in that signed sector by continuity. Put

$$
\kappa_*=\sqrt{1-p_*^2},\qquad
\lambda=\frac1{\sqrt{1+r^2}},\qquad
\mu=\frac{r}{\sqrt{1+r^2}},\qquad
\omega=\arcsin(p_*/\kappa_*).
$$

Use the universal diameter bound $D_*\le6$ and define

$$
E_s=6(1-\kappa_*)+p_*(\lambda+\mu),\qquad
E_u=1-\lambda+\mu,\qquad
W_0=1+\sqrt{E_s^2+E_u^2}.
$$

The single compact connected projection $P=\{(s,u):(s,u,v)\in B\}$ admits a continuous planar passage in a corner of width $W=W_0/\cos(\omega/2)$. In particular Baek's planar area bound gives

$$
|B|\le |P|_2\le \frac{111}{50}
\frac{(1+\sqrt{E_s^2+E_u^2})^2}{\cos^2(\omega/2)}.
$$

The first inequality uses the entrance constraint of width one in $v$. At $p_*=r=0$ this is the unit-width planar bound. More generally $p_*\le1/50$, $r\le1/40$ give $|B|<593/250=2.372$ in this branch. The proof uses the two compulsory yaw ranges and permits simultaneous protrusion between them. [Planar area theorem](https://arxiv.org/abs/2411.19826) · [Lean numerical margins](JointBands.lean)

### Placing the projection at a supplied yaw

In the actual sector $h_u\ge\lambda$, $|h_v|\le\mu$, and $|n_u|+|n_v|\le\lambda+\mu$. The last inequality follows because the absolute components of $n$ are those of $h$ interchanged and the sum $(1+t)/\sqrt{1+t^2}$ increases for $0\le t\le1$. For any two material points, the actual longitudinal planar coordinate difference $\kappa t-p\,n\cdot z$ differs from $t$ by at most $E_s$, and $h\cdot z$ differs from its $u$ component by at most $E_u$. These bounds use $|t|\le6$ and the two transverse differences of at most one. After yaw the error in either coordinate difference is at most $\sqrt{E_s^2+E_u^2}$ by Cauchy–Schwarz.

Consequently at the same yaw the ideal rotated projection of $P$ cannot have a triple with both signed reaches above $W_0$. Otherwise choose a lift in $B$ of each of the three projected points and apply the error bounds to their two displacement vectors. The actual reaches would both exceed one. Translate the ideal projection so its maximum $x$ is $W_0$ and minimum $y$ is zero. This fits the planar elbow $x\le W_0$, $y\ge0$, $(x\ge0\ \lor\ y\le W_0)$, as a violating point together with the two attained extremes would give just such a triple.

### Covering the angle range and giving an ordinary planar motion

The lower elbow supplies $\theta\in[0,\pi/4]$. In the reversed elbow the same calculation places the projection in coordinates $(-s,u)$ at its supplied yaw $\phi$. The map $(x,y)\mapsto(W_0-y,W_0-x)$ preserves the width-$W_0$ planar elbow. Applying it to that placement puts $(s,u)$ at yaw $\pi/2-\phi$.

Let $\phi_0$ be the initial reversed yaw. The terminal $y$-slab of the original corridor has longitudinal component at most $p_*$ and the reversed projected longitudinal length is at least $\kappa_*$. The sign of the terminal longitudinal axis makes the reversed starting cosine positive. Thus $|\phi_0|\le\omega<\pi/4$. If $\phi_0\le0$, continuity gives all reversed yaws from zero to $\pi/4$. If $\phi_0>0$, the unreached planar interval is $[\pi/2-\phi_0,\pi/2]$.

At $\alpha_0=\pi/2-\phi_0$ the ideal $x$-width of $P$ is at most $W_0$ because the actual reversed entrance placement has $y$-width at most one and the coordinate-difference estimate applies. At $\pi/2$ the ideal $x$-width is the material $u$-width, at most one. Every unit $x$-normal along the intervening interval is a nonnegative combination of these two endpoint normals with coefficient sum at most $\sec(\phi_0/2)$. To see the sum bound, take the component along their angular bisector. The homogeneous width function of $P$ is subadditive. Therefore $P$ fits the vertical tube of width $W$ throughout this remaining angle interval.

For each $\theta\in[0,\pi/2]$ normalize the ideal rotated copy of the same $P$ by maximum $x=W$ and minimum $y=0$. This placement works at each supplied yaw and on the remaining interval by the vertical-tube argument. These translations depend continuously on $\theta$ because the extrema are taken over one fixed compact $P$. At the initial angle the full shape fits in the horizontal tube, so an axial slide from sufficiently far left reaches the normalized pose. At the terminal angle it fits in the vertical tube, so an axial slide reaches a full terminal placement. This gives the continuous planar motion used in the area bound.

## A common sheared projection

The two angle ranges can also be joined using a single linear projection selected from the actual signed row ranges. In the lower-elbow formula write the two material forms before yaw as $S=\kappa s-p\,n\cdot(u,v)$ and $U=h\cdot(u,v)$. In the reversed formula, after taking the complementary angle, use $S=\kappa s+p\,n\cdot(u,v)$ and the same $U$. These are the forms in the common forward planar coordinates, because reversing the planar elbow negates the reversed longitudinal form and preserves its transverse form.

Choose fixed forms

$$
S_0=\sigma s+\tau v,\qquad U_0=\rho u+\zeta v
$$

with $\sigma,\rho>0$. Suppose $S-S_0,U-U_0$ have absolute displacement bounds $A_s,A_u$ on all differences of points of $B$ at the supplied yaws, including the reversed starting yaw. The same signed-reach proof places $(S_0,U_0)(B)$ throughout the supplied angles in a planar elbow of width $1+\sqrt{A_s^2+A_u^2}$. Its $U_0$ width is bounded by this same number at the forward entrance, where the actual pre-yaw $U$ width is at most one. At the terminal planar angle the ideal $x$-width is again the $U_0$ width. The endpoint interpolation above therefore works for this projection as well.

The linear map $(s,u,v)\mapsto(S_0,U_0,v)$ has determinant $\sigma\rho$. The $v$ width remains at most one, so the volume estimate becomes

$$
|B|\le \frac{111}{50\sigma\rho}
\frac{(1+\sqrt{A_s^2+A_u^2})^2}{\cos^2(\omega/2)}.
$$

For example assume $p_*,r\le1/25$ and that the coefficient of $v$ in each of the two common forms $S,U$ stays on one side of zero throughout the supplied poses and the endpoints. The signs of the two forms can be chosen independently for this assumption. Take $\sigma=\rho=2499/2500$ and $\tau,\zeta$ to be the signed midpoints of their corresponding intervals of length $1/25$ starting at zero. In both ranges we have $\kappa,h_u\ge99919/100000$, the $u$ coefficient of $S$ has magnitude at most $1/625$, and the $v$ coefficients of $S,U$ have magnitudes at most $1/25$. Using the diameter and transverse widths gives

$$
A_s\le 6(41/10^5)+1/625+1/50=2406/10^5,\qquad
A_u\le41/10^5+1/50=2041/10^5 .
$$

Hence $\sqrt{A_s^2+A_u^2}<316/10^4$. Also $p_*/\kappa_*<41/1000$ gives $\cos(\omega/2)>9997/10000$. The resulting width is less than $129/125$ and the volume is below $2367/1000$. This directional test uses the signed displacement ranges of the two bends. [Lean arithmetic](JointBands.lean)
