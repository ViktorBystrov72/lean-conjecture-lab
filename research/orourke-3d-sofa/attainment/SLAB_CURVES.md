# Growth estimates along a curve of paired contacts

This note and [the strip comparison](CURVE_STRIPS.md) give a
different way to exclude repeated long passages in an isolated
patch of slab normals. There is **no rolling-ball assumption at
any of the approaching normals**. Instead we use first derivatives
of two contact curves on the limit. The direction of the resulting
ball estimate is also different. We derive a ball *containing*
the material, tangent at a limiting contact. The previous
[strip theorem](SLAB_STRIPS.md) assumed a ball inside the hull
at intermediate contacts.

## Setup

Use the chart, moving and fixed tests, and assumptions 1–3 of
[the moving slab argument](MOVING_SLABS.md#the-local-assumptions).
In particular the planar gate at affected source rotations is
strict and there is a common inward direction at affected material
contacts. Write $q=(s,t)$ for slopes, $w(q)=\sqrt{1+|q|^2}$, and
$W$ for the actual moving slopes. An **allowed** slope in this
note need only satisfy $C(q)+D(q)\le w(q)$, where
$$
 C(q)=\max_{(X,z)\in B}(z+q\cdot X),\qquad
 D(q)=\max_{(X,z)\in B}(-z-q\cdot X).
$$
Here $X$ is horizontal in the slope chart, not necessarily in
the original corridor coordinates. We use the conclusions of
the moving slab argument, in particular a common measure $\mu$
of projected areas on $W$, and the equality of conditional
means $a(q)+b(q)=\nabla w(q)$ for $\mu$-almost every $q$.
For $D$ the material samples have reflected horizontal coordinates.

Let
$$
 p(s)=(s,f(s)),\qquad e(s)=(1,f'(s)),\qquad n=(0,1).
$$
Assume that $f$ is $C^1$ on an open interval, $p(s)\in W$ in
the interior of the patch and that there are $C^1$ functions
$u(s),v(s)$ there such that
$$
 \begin{aligned}
 C(p)+D(p)&=w(p),\\
 u(s)\in\partial C(p),\qquad v(s)&\in\partial D(p),\qquad
 u(s)+v(s)=\nabla w(p).
 \end{aligned}                                                   \tag{1}
$$
Assume the corresponding material points are in $B$ and all the
fixed tests are strict there. The first point, for example, is
$(u,C(p)-p\cdot u)$. Denote the two derivatives along the
tangent by
$$
                   a_0=e\cdot u'>0,\qquad b_0=e\cdot v'>0 .       \tag{2}
$$
They add to $e^T\nabla^2w(p)e$. Work on compact intervals in
the interior. All the bounds below can be uniform there.

Assume $\mu$ gives the curve zero measure. This last assumption
is automatic if arbitrarily close **allowed** points lie vertically
above each $p(s)$ on the interval. Indeed at a label with the
conditional mean identity, for independent samples $X,Y$ and any
allowed $r$ one has
$$
     (X+Y-\nabla w(p))\cdot(r-p)\le |r-p|^2/2 .
$$
This is (3) of the moving slab argument and uses only the width
at $r$. The two tangential directions and the positive vertical
direction, with the mean identity, force $X+Y=\nabla w(p)$ almost
surely. Independence forces both laws to be point masses, a
$\mu$-null case by the [disk replacement](MOVING_SLABS.md#the-disk-replacement).
It suffices to have the hypotheses on a slightly longer interval
than any compact one used below.

## A bound on the area of nearby contacts

For a compact subinterval and small $r>0$ we have
$$
                       \mu(B_r(p(s)))\le K r^2 .                \tag{3}
$$

To prove this take $q$ in that ball off the graph, having the
conditional mean property. Put $s_*=q_1$, $\Delta=q_2-f(s_*)$.
Let $X\in\partial C(q)$ and $Y\in\partial D(q)$ be the samples.
By monotonicity of subgradients, both
$$
 n\cdot(X-u(s_*)),\qquad n\cdot(Y-v(s_*))
$$
have the sign of $\Delta$, allowing zero. Their conditional means
sum to $n\cdot(\nabla w(q)-\nabla w(p(s_*)))$. Thus the conditional
mean of each absolute value is at most $|\Delta|\le K_1r$.

For the first coordinate compare $X$ by monotonicity with
$u(s_*\pm r)$. The corresponding differences $p(s_*\pm r)-q$
have first coordinates $\pm r$ and second coordinates $O(r)$.
Since $u$ is Lipschitz, the two comparisons give
$$
             |X_1-u_1(s_*)|\le K_2(r+|X_2-u_2(s_*)|).
$$
The same argument applies to $Y$. In particular at least half
the conditional upper area lies in $|X-u(s)|\le K_3r$ with a
fixed $K_3$, by Markov's inequality. Integrate in $q$. Each
projected upper sample is counted just once since the samples
are from the regular upper graph with its unique slope.
The planar area of the indicated disk proves (3). This step
does not require a bound on each conditional sample.

## A quadratic upper support estimate

There are constants $K,\rho>0$ on each compact subinterval such that
for $|l|\le\rho$
$$
 \begin{aligned}
 C(p+l)&\le C(p)+u\cdot l+K|l|^2,\\
 D(p+l)&\le D(p)+v\cdot l+K|l|^2 .                              \tag{4}
 \end{aligned}
$$
In particular the two faces are singletons. In proving this
we need only the indicated regularity of the selected contact
curves. We do not assume a priori that the convex hull is smooth
at the selected points.

We give the argument for $C$. Let $H=\operatorname{conv}B$ and
use coordinates
$$
       \xi=X-u,\qquad d=C(p)-(z+p\cdot X)
$$
depending on the base point $p=p(s)$. In $H$ we have $d\ge0$.
In a fixed small neighborhood of the selected point all of $H$
is in $B$. Indeed the moving support planes hold on $H$ and
the fixed tests are strict in the neighborhood by hypothesis.
The local convex piece attaches to the selected point. Any
missing point there gives a positive volume enlargement, since
$H$ is full dimensional, the feasible set is closed and the
neighborhood can be taken open. Equivalently take the convex
intersection with a small closed ball containing both points
in its interior. Such enlargements preserve the marked trace.
The neighborhood can be chosen uniformly along a compact
subinterval by strictness and compactness.

We prove the uniform estimate
$$
                    d\ge c|\xi|^2 \quad\text{on }H.             \tag{5}
$$
Otherwise there are base parameters $s_j$ on the compact interval
and points with $R_j=|\xi_j|>0$ and $d_j=o(R_j^2)$. We can require
$R_j\to0$. If necessary shorten the segments from the base points
in $H$ by factors tending to zero sufficiently slowly that the
ratios $d_j/R_j^2$ still tend to zero. Pass to a subsequence
with $s_j\to s_0$, $\xi_j/R_j\to b$, $|b|=1$.

For clarity, along the curve
$$
             \frac{d}{ds} C(p(s))=u(s)\cdot e(s).               \tag{6}
$$
The supporting inequalities at the two ends of a small interval
give this identity by continuity of the selection. Thus for a
parameter increment $r$, uniformly on our compact interval,
$$
 \begin{aligned}
 C(p(s+r))-C(p(s))-u(s)\cdot(p(s+r)-p(s))
     &=\tfrac12 a_0(s) r^2+o(r^2),\\
 C(p(s))-C(p(s+r))+u(s+r)\cdot(p(s+r)-p(s))
     &=\tfrac12 a_0(s) r^2+o(r^2).
 \end{aligned}                                                   \tag{7}
$$
For example integrate $(u(s+t)-u(s))\cdot e(s+t)$ for the first.
No second derivative of the graph is used.

Testing our points against the normals with parameter increments
$\pm\epsilon R_j$ and using the first line of (7) gives
$|e(s_0)\cdot b|\le a_0(s_0)\epsilon/2$ for every fixed small
$\epsilon>0$. Consequently $e(s_0)\cdot b=0$. By (2),
$b$ and $u'(s_0)$ are linearly independent, with a uniform lower
bound on the absolute determinant for the possible limits.

Fix a small $0<\lambda<1$. In the $\xi$ plane take the triangle
with vertices $\xi_j$ and the two projections of the selected
contacts at parameter increments $\pm\lambda R_j$. The latter
vertices are
$$
       \pm\lambda R_j u'(s_j)+o(\lambda R_j)
$$
and have depths $O(\lambda^2 R_j^2)$ by the second line of (7).
For all sufficiently late $j$ at fixed $\lambda$, the area is
at least $c_1\lambda R_j^2$ and the inradius at least
$c_2\lambda R_j$. These constants are independent of $\lambda$,
using the determinant bound and the $O(R_j)$ bound on the perimeter.

Let $D_j(\xi)$ be the least depth at projection $\xi$ in $H$.
It is convex on the projection. On the triangle
$$
                   0\le D_j(\xi)\le K_4\lambda^2 R_j^2
$$
by convexity, after taking $j$ large for this $\lambda$.
Contract the triangle by factor $1/2$ about its incenter.
Every point in the smaller triangle is at distance at least
$c_2\lambda R_j/2$ from the outer boundary of the original
triangle. Comparing in both signs of each direction bounds
every subgradient there by $K_5\lambda R_j$ in norm.
Thus at almost every point of this smaller triangle the upper
graph has a unique supporting slope $q$ with
$$
                          |q-p(s_j)|\le K_5\lambda R_j.
$$
Indeed the slope difference is the gradient of $D_j$. At an
interior projection of the full-dimensional convex body there
is room below the upper graph and there is no vertical supporting
plane. We use almost everywhere differentiability of a locally
Lipschitz convex function.

These regular samples lie near the selected contact and in $B$.
They are carried by the moving planes. To check this last point,
the fixed tests are strict in the neighborhood, and if every
moving test were strict at such a point there would be a whole
feasible small ball by compactness. Attaching it would contradict
maximality. An active moving test there is a supporting plane of
$H$, hence has exactly the unique slope just obtained. In
particular these projections contribute to $\mu$ on the small
ball in (3). We have proved
$$
           c_1\lambda R_j^2/4\le K K_5^2\lambda^2R_j^2 .
$$
First fixing sufficiently small $\lambda$ and then taking $j$
large is impossible. This proves (5).

Maximizing $l\cdot\xi-c|\xi|^2$ now gives (4). In spatial
coordinates the full depth $d$ is bounded, so (5) also bounds
the square of the spatial displacement by a constant times $d$.
Equivalently a ball of fixed sufficiently large radius tangent
at the selected point contains $H$. Reflection proves the lower
estimate. Notice the role of a strip of *interior material* in
this argument. The supporting inequalities by themselves do not
give (5).

## What this gives in the missing transverse direction

Fix the following coefficients at $p(s_0)$, writing
$e=e(s_0)$:
$$
 a_C=e\cdot u',\quad l_C=n\cdot u',\qquad
 a_D=e\cdot v',\quad l_D=n\cdot v',\qquad
 \Delta=n^T\nabla^2 w(p)n-\frac{l_C^2}{a_C}-\frac{l_D^2}{a_D}.      \tag{8}
$$
At scale $r$ for $C$ use
$$
 C_r(U,V)=\frac{C(p+r(Ue+Vn))-C(p)-r u\cdot(Ue+Vn)}{r^2}.
$$
For $D_r$ use $v$ in place of $u$. On every bounded set both
functions are uniformly Lipschitz for small $r$, by (4),
nonnegativity and convexity on a slightly larger set. Supporting
planes at $p(s_0+r\tau)$ for bounded $\tau$ yield
$$
         C_r(U,V)\ \ge\ J_C(U,V)-o(1),\qquad
       J_C(U,V)=\frac{(a_C U+l_C V)^2}{2a_C},                    \tag{9}
$$
uniformly for bounded $U,V$, and the analogous inequality for $D$.
Indeed (7) gives the lower bound
$(a_C U+l_C V)\tau-a_C\tau^2/2+o(1)$, and one maximizes in $\tau$.
All errors can be uniform on compact subintervals of the curve.
Since $u'+v'=\nabla^2 w(p)e$, the rescaled width deficit is
$$
 \frac{(w-C-D)(p+r(Ue+Vn))}{r^2}
 =\tfrac12\Delta V^2-(C_r-J_C)-(D_r-J_D)+o(1).                   \tag{10}
$$
Vertical allowed slopes approaching $p$ imply $\Delta\ge0$,
by setting $(U,V)=(0,1)$ along the sequence. The next
[comparison](CURVE_STRIPS.md) uses the strict case $\Delta>0$.
Neither that strictness nor (1)–(2) is automatic for a general
limiting continuum of orientations.
