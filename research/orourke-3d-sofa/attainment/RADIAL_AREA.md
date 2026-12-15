# Radial integration of the two projected area measures

There is an estimate at one free contact pair that does not
require a parametrization of nearby used slopes. It gives a
condition for all the magnifications at this pair to have
homogeneous limits. The condition is on a signed integral
of **conditional means**. The estimate controls the defects
of the individual samples, including their conditional variances.

## Setup

Use the [isolated slab setting](MOVING_SLABS.md#the-local-assumptions)
at a used unit normal $N_*$ with material contacts $P_*,-Q_*$,
$P_*+Q_*=N_*$ and all fixed tests strict at both. Assume
[quadratic depth](TURN_WITH_JUMPS.md#geometry-in-small-cones)
there on the whole hull and its reflection. Namely with
$H_1=\operatorname{conv} B-P_*$ and $H_2=-\operatorname{conv} B-Q_*$
assume $N_*\cdot z\le-k|z|^2$ for all $z$ in either set,
with $k>0$. Both sets contain zero.

Use $N_*$ as last axis. Write
$$
 C_i(q)=\sup_{(p,u)\in H_i}(p\cdot q+u),\qquad F_i=C_i^*,\qquad
                       w(q)=\sqrt{1+|q|^2}-1 .
$$
Here $F_i$ is minus the upper graph over the compact convex
horizontal projection $K_i$, with value $+\infty$ outside.
This follows by closed convex duality. In particular
$$
   F_i(p)\ge k|p|^2,\qquad 0\le C_i(q)\le |q|^2/(4k),
   \qquad |p|\le |q|/k\quad(p\in\partial C_i(q)).               \tag{1}
$$
For the last bound use $k|p|^2\le F_i(p)=p\cdot q-C_i(q)$.

On a small fixed open disk $G$ about zero in the slope chart
the whole two faces are free material by the singleton faces,
strict fixed tests and [local attachment](MOVING_SLABS.md#local-changes-preserve-the-material-component).
Write $\mu$ for the common projected area measure there, with
conditional expectations $\mathbb E_{i,q}$ of material samples
$p$. Thus for each side the joint law over $G$ is planar
Lebesgue measure on the interior of $K_i$ marked by
$q=\nabla F_i(p)\in G$. With
$$
              A_i=C_i(q),\qquad d_i=F_i(p)-A_i,\qquad
                       m_i=\mathbb E_{i,q}d_i
$$
the [paired identities](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures)
give, almost everywhere for $\mu$,
$$
 A_1+A_2=w,\qquad
 m_1+m_2=q\cdot\nabla w-2w=-w^2/(1+w).                         \tag{2}
$$
Indeed the conditional means of $p$ add to $\nabla w$ and
$d_i=p\cdot q-2A_i$. The subtraction of the base points
has removed the constant one from the width function.

## The estimate

For $\epsilon>0$ put
$$
 B_\epsilon=\frac12\int_G
   \left((A_1+\epsilon)^{-2}-(A_2+\epsilon)^{-2}\right)
                        (m_1-m_2)\,d\mu .
$$
There is a constant $K$ independent of $0<\epsilon\le1$ such that
$$
 \boxed{\displaystyle
 \sum_i\int_G\mathbb E_{i,q}
 \frac{d_i^2(F_i+A_i+2\epsilon)}
      {(F_i+\epsilon)^2(A_i+\epsilon)^2}\,d\mu
                          \ \le\ K+B_\epsilon .}                \tag{3}
$$

For a single side omit $i$. On the interior of $K_i$ one has
almost everywhere
$$
 \operatorname{div}_p\frac{p}{F+\epsilon}
    =\frac{2F-p\cdot\nabla F+2\epsilon}{(F+\epsilon)^2}.
$$
Integrate over the projection by rays from zero. Along almost
every ray meeting the interior the radial integral is the
increment of $r^2/(F(r\omega)+\epsilon)$ from zero to the end
of the ray. The contribution at zero is zero even if zero is
on the boundary. The endpoint limit exists by convexity and
is nonnegative. All integrals for fixed $\epsilon$ are
absolutely convergent. Indeed $F$ is bounded on the projection,
and its gradient is integrable on the interior by slicing in
the two coordinate directions, since on each interval the
total variation of a bounded convex function is at most twice
its oscillation. Also
$$
  \int_{\mathbb R^2}\frac{\epsilon\,dp}{(k|p|^2+\epsilon)^2}=\pi/k .
$$
Thus the integral of $(2F-p\cdot\nabla F)/(F+\epsilon)^2$
over the whole projection is at least $-2\pi/k$.

The positive part omitted when restricting to $\nabla F\in G$
has bounded integral uniformly in $\epsilon$. In fact
$2F-p\cdot\nabla F\le F$ by convexity and $F(0)=0$.
Off $G$ some signed coordinate derivative $F_e$ is at least
a fixed $\eta>0$. On a line in direction $e$ at perpendicular
offset $v$, the part with $F_e\ge\eta$ is a terminal interval
up to null sets. There
$$
   \int \frac{dr}{F+\epsilon}
      \le \eta^{-1}\int\frac{F_e\,dr}{F+\epsilon}
      \le \eta^{-1}\log\frac{L+\epsilon}{k v^2+\epsilon}
$$
when the interval is nonempty and $L$ bounds $F$ on the
projection. Take $L$ also larger than $k$ times the squared
radius of a containing disk centered at zero. The logarithm
is bounded by an integrable function of $v$ on this disk,
uniformly in $\epsilon$. Sum over the four choices of $e$.

This proves a uniform lower bound for the sum over $G$ of
the two integrals of $d_i/(F_i+\epsilon)^2$. On the other hand,
$$
 \frac{d_i}{(A_i+\epsilon)^2}-\frac{d_i}{(F_i+\epsilon)^2}
    =\frac{d_i^2(F_i+A_i+2\epsilon)}
             {(F_i+\epsilon)^2(A_i+\epsilon)^2}.
$$
The first fractions on the left integrate in sum to at most
$B_\epsilon$, by splitting the two weights into their average
and half difference and using (2). This gives (3).

## Homogeneity criterion

Assume
$$
                    \liminf_{\epsilon\downarrow0}B_\epsilon<\infty .
                                                                    \tag{4}
$$
For example it suffices that $(A_1-A_2)(m_1-m_2)\ge0$
almost everywhere. Under (4), for any $r_j\downarrow0$ with
locally uniform support limits
$$
                   C_{i,j}(q)=C_i(r_jq)/r_j^2\longrightarrow U_i(q),
$$
**each $U_i$ whose conjugate has domain with nonempty interior
is positively homogeneous of degree two**. Such subsequential
limits exist by (1) and convexity. We prove the assertion on
one side, working in the material projection. It is important
here to exclude a possible finite endpoint of a ray of the
limiting conjugate domain.

By (3), (4) and Fatou the following integral is finite, where
$a=p\cdot\nabla F-F\ge0$,
$$
 \int_{\{\nabla F\in G\}}
       \frac{(F-a)^2(F+a)}{F^2a^2}\,dp <\infty .                 \tag{5}
$$
At $a=0<F$ the integrand is infinite, and the origin can
be discarded. Let $\omega$ range over unit directions. Set
$g(r)=r^2/F(r\omega)$, with the value zero outside the domain.
We claim that for almost every direction and every $0<c<C<\infty$,
$$
             \operatorname{osc}_{[cr,Cr]}g\longrightarrow0
                              \qquad(r\downarrow0).              \tag{6}
$$

A ray missing the projection except at zero is immediate.
On the others $F(r\omega)/r$ has a nonnegative limit at zero
by convexity. A positive limit gives $g\to0$. The vectors
with a finite initial segment in the domain and zero directional
derivative form a convex cone, including zero. Indeed take
positive multiples and use the convexity inequality on two
segments of twice the length for closure under addition. Up to
a set of directions of length zero it suffices to consider
directions interior to this cone. Then $r\omega$ is interior to
the projection for all sufficiently small $r>0$ by using two
neighboring segments and their convex hull with zero.

For such an interior direction, all upper graph slopes at
$r\omega$ tend to zero. Otherwise a limiting unit normal
$(n,h)$ with $h\ge0$ has nonzero horizontal component, supports
at the origin, and satisfies $n\cdot\omega\ge0$ by comparison
with the origin at the points on the ray. Testing at small
radii in every nearby direction $\omega'$ of the cone gives
$n\cdot\omega'\le0$ after division by the radius and passage
to the limit. This forces $n=0$, a contradiction.

Hence (5) applies down to zero on almost every such ray.
Use a dot for differentiation in $\log r$ and write $b=a/F$.
Then $0<g\le1/k$ on the open initial segment and
$$
 \dot g=g(1-b),\qquad
 r^2\frac{(F-a)^2(F+a)}{F^2a^2}=g(1-b)^2(1+b)/b^2.
$$
The last quantity is at least $k|\dot g|^2/2$ for $0<b\le2$
and at least $|\dot g|/2$ for $b>2$. It is integrable near
$-\infty$ in $\log r$ by polar integration. On each interval of
fixed logarithmic length, Cauchy–Schwarz on the first part
and direct integration on the second bound the variation by
a quantity tending to zero. This proves (6).

Let $V=U_i^*$ with domain of nonempty interior. In that interior,
$$
            F(r_jp)/r_j^2=C_{i,j}^*(p)\longrightarrow V(p).
$$
For clarity, the objective $U_i(q)-p\cdot q$ grows at least
linearly up to an additive constant by testing with a small
disk of material coordinates about $p$ in the domain of $V$.
On a sufficiently large fixed slope circle it exceeds its value
at zero strictly, and by compact convergence and convexity the
minima for all large indices are attained inside the circle.
This proves the convergence. At any other $p$ the lower limit
is at least $V(p)$, by testing at each fixed slope.

Now take a nonzero interior $p$ whose direction satisfies (6).
The reciprocal ratios converge to a strictly positive number
$|p|^2/V(p)$ at radii $r_j|p|$. By (6) the same is true at
$\lambda r_j|p|$ for every $\lambda>0$. The lower limit bound
gives $V(\lambda p)\le\lambda^2V(p)$. Extend to all interior
points by density, lower semicontinuity and interior continuity.
For a finite boundary point first take points on the segment
to a fixed interior point. Their values converge by convexity
and lower semicontinuity. Thus the same inequality holds
throughout the domain. Applying it with the reciprocal factor
gives equality and proves that the domain is a cone. Conjugacy
gives $U_i(\lambda q)=\lambda^2 U_i(q)$, as asserted.

## Consequence along a separated arc

Use the [one-sided limit setting](HALF_RAY.md#application-with-a-speed-ratio-at-one-point)
at a base with a two-sided Lebesgue value $\rho>0$ of the
speed ratio. Under (4) every magnification has a subsequence
on which the selected planar increments are linear and the
true supports are the split quadratics in suitably rotated
axes. This need not give the same axes for different sequences.

In fact take the limiting first curve $p(s)=(s,f_0(s))$,
where $f_0$ is Lipschitz and $f_0(0)=0$. The second curve
is $\rho R p(s)$, where $R(X,Y)=(-Y,X)$, and the slope curve
is $q(s)=p(s)+\rho R p(s)$. The subdifferential of $U_1$
at $q(s)$ is the singleton $p(s)$, as proved in the one-sided
argument. If the domain of $U_1^*$ has empty interior, it is
contained in a line through zero, so $p$ is linear. Otherwise
homogeneity gives
$$
           2U_1(q(s))=q(s)\cdot p(s)=|p(s)|^2 .
$$
Differentiate almost everywhere. The chain rule gives
$p\cdot(p'+\rho R p')=p\cdot p'$, so $s f_0'=f_0$.
Absolute continuity away from zero makes $f_0(s)/s$ constant
on the positive half-line. The [one-sided conclusion](HALF_RAY.md)
gives linearity on both sides and the asserted splitting.

At a base with $f\ge0=f(0)$ in the centered chart, the only
possible limiting line is $f_0=0$. Consequently (4) gives
$f(s)=o(|s|)$ and unique split quadratic limits at this base.
In particular, if this small displacement fails there, then
$B_\epsilon\to+\infty$. The argument leaves open whether such
divergence can occur. Neither (3) by itself nor even the split
quadratic limits imply ordinary attainment.

## The sign does not follow from the paired identities

Here is a local model with the actual spherical width function.
It satisfies the projected area and mean identities but has
strictly positive integrand in $B_\epsilon$ almost everywhere
for the common measure. It tests an inference from the identities
alone. No optimality or accumulating arc is claimed for this model.

Take the slope ray $q=(s,0)$, $0<s<s_0=1/\sqrt8$. Set
$$
 t=\frac{s}{\sqrt{1+s^2}},\qquad
 X=X(t)=(t+t^2)/4,\qquad U=t-X,\qquad h=X'(t)=(1+2t)/4.
$$
The material coordinates on side 1 run over the closed strip
$0\le X\le X(1/3)$, $|Y|\le l_1(X)/2$. On side 2 use
$0\le U\le U(1/3)$, $|V|\le l_2(U)/2$, where
$$
               l_1(X(t))=U(t)(1-h)/h,\qquad l_2(U)=U.
$$
These are convex domains. In fact
$$
          l_1''(X)=-\frac{3}{2h^5}\left(h(1-h)-U/2\right)<0
$$
since $1/4\le h\le5/12$ and $U\le1/4$.
On each domain let $F_i$ vanish at zero and be independent
of the transverse coordinate. Prescribe its longitudinal
derivative as $s$ at coordinate $X(t)$ or $U(t)$, respectively.
These are increasing derivatives. Both closed convex functions,
extended by $+\infty$ off the domains, have quadratic depth by
the bounded width ratios $l_1(X)/X,l_2(U)/U$ and the positive
lower bounds on the derivatives of $s$ in the two coordinates.

With $C_i=F_i^*$, the two projected area laws are exactly
$l_1\,dX=l_2\,dU$ along the ray and vanish off it. At each
interior ray parameter the two conditional laws are uniform
on the transverse intervals. Their means sum to $(t,0)$.
The sum of the supports on the ray has derivative $X+U=t$
in $s$ and value zero at the origin, so it equals $w(s,0)$.
One can use the closed ray segment for the used set.

Since $X<U$ we have $A_1<A_2$ for $s>0$. On the other hand,
$m_1-m_2=s(2X-t)-2(A_1-A_2)$ vanishes at zero and has derivative
$$
             s(2h-1)t'(s)-(2X-t)
                     =\tfrac12 t^3+\tfrac12 t^2(1-2t^2)>0 .
$$
Thus the sufficient pointwise sign for (4) fails. The integral
is still bounded in this model. Near zero the difference of
means is $O(s^3)$, both supports are bounded below by a positive
multiple of $s^2$, and the area density is $O(s)$.

[Lean](RadialArea.lean) checks the scalar steps in (2), (3),
(5)–(6) and the argument on the selected curve.
Run `python3 -B radial_area_check.py` for independent checks by
exact rational arithmetic, including the derivatives and signs
in this example.
