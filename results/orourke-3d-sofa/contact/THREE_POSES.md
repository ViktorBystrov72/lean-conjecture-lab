# Three planar poses exclude every separated passage without roll

A body that performs both bends by planar turns, with the longitudinal material axis successively aligned with the entrance, middle and exit, and with no axial roll between the turns, satisfies
$$
 V\le 15/8 = 1.875
   < 129297652365/68719476736.
$$
Thus the known $K_4$ witness exceeds the whole class of these two planar sweeps. Each turn may use an arbitrary planar sofa profile, with an arbitrary translation and angular backtracking. This result uses Theorem 1.1.1 of Baek’s preprint, an external input to the computer-assisted inequality below. Pure planar turns joined by a nonzero axial roll require a separate analysis. [The $K_4$ witness](../README.md) · [The two-sweep model](NO_ROLL.md) · [Baek's theorem](https://arxiv.org/html/2411.19826v1#Ch1.S1.Thmtheorem1)

## One projected body and three mandatory poses

Let $P$ be a planar sofa projected from one of the two sweeps in its bending plane, in material coordinates $(s,u)$. The longitudinal variable is $s$ and $0\le u\le1$. Write $h(s)$ for the one-dimensional measure of the fiber in the $u$ direction. The same argument applies to the second projection, with its transverse coordinate along the other material axis. We will prove $\int h^2\le15/8$; Fubini and Cauchy–Schwarz give the displayed three-dimensional conclusion. The proof permits measurable fibers with gaps.

Use the standard lower elbow $L$ of [the reduction](NO_ROLL.md). A continuous lift of the planar turning angle starting at zero and ending with the two longitudinal arms perpendicular must reach $+\pi/2$ or $-\pi/2$. In the latter case the angle $-\pi/4$ is visited. The transported entrance strip then has the form $c\le x+y\le c+\sqrt2$. For $k=x+y\le1$ the level line lies in $L$ exactly when $0\le y\le1$; for $k\ge1$ the condition is exactly $0\le x\le1$. In each case the allowed horizontal length is one in coordinates $(k,x)$, whose Jacobian has magnitude one. Thus the strip intersection has area $\sqrt2$ at every offset. This already bounds $\int h^2\le |P|\le\sqrt2$.

In the positive case the sweep visits each of $\pi/4$, $\alpha=\arcsin(39/89)$ and $\pi/2-\alpha$, with $\cos\alpha=80/89$. For a rotation by $\theta$ among them, put $a=\cot\theta$, $b=\tan\theta$. For suitable intercepts $f,g$ define
$$
 F=as+f,\qquad G=-bs+g.
$$
Substituting $(x,y)=(s\cos\theta-u\sin\theta+X,s\sin\theta+u\cos\theta+Y)$ in the corridor inequalities shows that at each material station the allowed $u$ form the interval
$$
 \max(F-\csc\theta,G-\sec\theta)\le u \le \max(F,G).
$$
Indeed the outer walls are $x\le1,y\ge0$, and the reflex condition is $x\ge0$ or $y\le1$. Here $f=X/\sin\theta$, $g=(1-Y)/\cos\theta$. At any one orientation one may shift the body to the right until $\max x=1$ and down until $\min y=0$: both changes preserve the reflex condition. Consequently both lower affine bounds can be chosen to touch at least one material point. These shifts are used only for the necessary static conditions.

Translate the longitudinal material origin so the two upper lines at $\pi/4$ intersect at $s=0$, with common intercept $d$. The allowed window at that pose becomes
$$
 |s|+d-\sqrt2\le u\le |s|+d,\qquad 0\le u\le1.
$$
If $d<0$ there is an empty open station gap about zero. Connectedness confines $P$ to one lobe. A lobe, before intersection with the additional poses, has area $\sqrt2$, obtained by integrating over $u\in[0,1]$ a permitted $s$ interval of length $\sqrt2$. If $d\ge13/16$, the integral of the squared admissible height is at most
$$
  2\sqrt2-2/3-(2/3)(13/16)^3 < 15/8 .
$$
For this calculation set $v=|s|+d$. The length of $[v-\sqrt2,v]\cap[0,1]$ successively rises from zero to one over $v\in[0,1]$, stays one up to $v=\sqrt2$, and decreases linearly to zero by $v=\sqrt2+1$. Each positive and negative station half integrates from $v=d$ onward, with the result decreasing in $d$. The preceding formula is its value at $d=13/16$.

## Compact certificate parameters

It remains to check $0\le d\le13/16$. All material points then have $|s|\le1+\sqrt2<5/2$. At angle $\alpha$ the slopes of $F,G$ are $80/39,-39/80$. Because the lower lines touch points with $|s|<5/2$ and $0\le u\le1$, their upper intercepts satisfy
$$
 -4\le f\le9,\qquad -1\le g\le4 .
$$
For example $f=u+89/39-(80/39)s$ at the contact for the first line. At $\pi/2-\alpha$ the bounds interchange. These four intervals together with the interval for $d$ cover all configurations needed for the upper estimate.

For fixed parameters let $H(s)$ be the nonnegative height after intersecting the unit material strip and all three pose windows. Then $h\le H$. Moreover $\int h=|P|\le K=111/50$. Baek's Theorem 1.1.1 states that Gerver’s sofa attains the maximum area of a planar moving sofa, and equation (1.1) in that preprint gives its area as $2.2195\ldots<K$. Definition 1.1.2 allows a nonempty closed connected moving sofa and a continuous $\mathrm{SE}(2)$ passage. The theorem is stated without an injectivity hypothesis. The arXiv record checked here is v1 dated 29 November 2024 and lists no journal reference. The following estimate relies on that planar result and does not independently verify its proof. [Definitions, equation (1.1) and Theorem 1.1.1](https://arxiv.org/html/2411.19826v1#Ch1.S1) · [Version record](https://arxiv.org/abs/2411.19826)

With $\lambda=3/10$, the map $h\mapsto (h^2-\lambda h)_+$ is nondecreasing for $h\ge0$, which gives
$$
 \int h^2\le\lambda K+\int_{-5/2}^{5/2}(H(s)^2-\lambda H(s))_+\,ds.
$$
The certificate bounds the right side uniformly over the five listed parameters.

## Reproduce the exact bound

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/contact/no_roll_bound.cpp -o /tmp/no-roll-bound
/tmp/no-roll-bound
```

The [checker](no_roll_bound.cpp) returns `Certified boxes 5482657`. It uses integer coordinates in units of $1/S$ for $S=32768$. Each parameter box is closed. Each longitudinal bin has width $1/n$, where $n$ divides $S$. For every affine line, the two endpoint products enclose its slope term on the entire bin. Add the lower or upper bound of the intercept, as appropriate. To lower-bound the bottoms, subtract $\csc\theta$ or $\sec\theta$ rounded up. At $\pi/4$ the upper integer is 46341, since $46341^2>2S^2$. Floors and ceilings of all other slopes and separations are computed by signed integer division.

Combining these endpoints by the same minima and maxima as the walls gives a bin upper height $H_j/S$ for every parameter vector in the box. A bound on the integral is
$$
 \frac{1}{10S^2 n}\sum_j\max(0,H_j(10H_j-3S)).
$$
The integer test $100\sum_j\max(0,H_j(10H_j-3S))<1209 S^2 n$ proves the right side, plus $\lambda K=333/500$, is below $15/8$. Boxes failing the coarse check are tested at the listed finer spatial resolutions or covered by their two closed halves. An unresolved narrow box causes explicit failure. The largest scaled spatial evaluation and midpoint are within signed 32-bit range, and both sides of the sum comparison are below $10^{17}$ and use signed 64-bit arithmetic. The cells and parameters cover intervals continuously; the tests do not sample their centers.

For an intervening roll $\gamma$ between planar sweeps with their respective longitudinal axes still aligned, the two material transverse coordinates have determinant $|\cos\gamma|$. If both planar footprints have interval fibers, their strip intersection at each $s$ has area at most $h_P(s)h_Q(s)/|\cos\gamma|$. The same change-of-variables bound holds for measurable fibers with gaps by Fubini. Thus a two-planar-sweep body reaching the current $K_4$ lower bound must satisfy $|\cos\gamma|\le(15/8)/(129297652365/68719476736)$ whenever $\cos\gamma\ne0$. For zero cosine the necessary inequality is automatic.

## Stability under spatial perturbations

Here is a version for spatial motions close to the separated model. Let a $K_4$ traversal have a joining pose at which the whole body is in the middle tube $0\le x,z\le1$. Choose a common orthonormal material frame with coordinates $(s,u,v)$. Suppose on each part there is a continuous ideal orientation path for the two planar sweeps above, with their prescribed entrance, joining and exit orientations and no intermediate roll. Suppose the operator-norm distance between the actual rotation and the ideal rotation is at most $\eta$ throughout each respective part. Translations of the actual body are unrestricted. Then
$$
 V\le\frac{15}{8}\big(1+(25/4)\eta\big)^3 .
$$

In its actual entrance frame the body has longitudinal span below six by the [diameter theorem](../upper/SEPARATION.md), and each transverse span is at most one. The center $p_0$ of its bounding box is within distance $\sqrt{38}/2<25/8$ of every material point. Change the rotation at each time to the ideal one and adjust the translation to keep the image of $p_0$ fixed. This moves each point by at most $e=(25/8)\eta$. The new motions are continuous. During the first part, the planar $(s,u)$ footprint therefore passes in $L+[-e,e]^2$. This last set is exactly an L-shaped corridor with width $1+2e$ in both arms, obtained by thickening the two rectangles separately. Its horizontal and vertical arms contain the ideal endpoint placements because the actual body starts in the entrance and reaches the middle tube. The projected second part gives the same argument for $(s,v)$ in the translated upper elbow.

A planar footprint passing after this thickening has $\int h^2\le(1+2e)^3(15/8)$, since scaling a planar profile by a factor $k$ multiplies its squared-section integral by $k^3$. The same bound holds for the other footprint. The Cauchy–Schwarz argument bounding $V$ from the two material projections is unaffected by the translations, yielding the result. In particular
$$
  \frac{15}{8}\left(1+\frac{25}{21600}\right)^3
  < \frac{129297652365}{68719476736}.
$$
Any traversal meeting that lower bound and admitting a middle-tube joining pose must therefore depart from every such pair of ideal planar rotations by more than $1/5400$ in operator norm at some time. The condition on the joining pose matters for the projected end placements. This statement concerns both whole portions of a continuous path.
