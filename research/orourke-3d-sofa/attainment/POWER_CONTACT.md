# Displacement orders at a single contact

The [parabola test](PARABOLA_CONTACTS.md) gives a necessary large
displacement at a lower contact. Here we test a range of
displacement orders at one point. A lower estimate is needed on
just one side. There is no continuity assumption on the tangents.

## Hypotheses and conclusion

Use a [separated accumulating arc](LIPSCHITZ_CONTACTS.md) under
the [local slab hypotheses](MOVING_SLABS.md#the-local-assumptions),
with strict fixed tests at both selected contacts. On an open
interval assume the [small cones and positive speed bounds](TURN_WITH_JUMPS.md#geometry-in-small-cones)
$$
 N=P+Q,\quad P'=aT,\quad Q'=bU,\quad 0<c\le a,b\le C_*
$$
almost everywhere in a bi-Lipschitz parameter. The points on the
body are $P,-Q$ and $T,U,N$ form an orthonormal frame almost
everywhere. Fix an interior base. Choose orthonormal axes
$T_*,U_*,N_*$ with the first two in the cones and $N_*$ the
base normal. Use the first component $X$ of the displacement
of $P$ as increasing parameter. In the first two axes let the
increments of $P,Q$ from the base be
$$
                    (X,Y(X)),\qquad (-J(X),h(X)).
$$
Both $X$ and $h$ are increasing bi-Lipschitz coordinates.
Assume
$$
 0<\alpha\le\beta<1,\qquad \beta-\alpha\le\alpha^3/10000.
$$
For all sufficiently small $|X|$ require
$$
             |Y(X)|+|J(X)|\le K |X|^{1+\alpha}.                 \tag{1}
$$
For all sufficiently small $X>0$ require
$$
 J(X)\ge c_0 X^{1+\beta},\qquad
 \int_0^X Y(s) h'(s)\,ds
             \le (1+\alpha/2)\int_0^X J(s)\,ds                 \tag{2}
$$
with $c_0>0$.

**Proposition.** Some plane of normal $N_*+sU_*$ with $s>0$
supports the first hull at $P(0)$. Thus $Y(X)\le K_0 X^2$ on
both sides by the [diagonal depth bound](TURN_WITH_JUMPS.md#geometry-in-small-cones).
In particular (1) and (2) are impossible if
$\limsup_{X\to0}Y(X)/X^2=+\infty$.

If the speed ratio $b/a$ has a Lipschitz representative, the
integral test is automatic given the lower estimate on $J$.
Indeed for its base value $\rho$ we have $h'=\rho+O(|X|)$ and
$J=\rho Y+O(X^2)$ by the [centered calculation](PARABOLA_CONTACTS.md#centered-statement).
Then $Yh'=J+O(X^2)$ and $J(X)/X^2\to+\infty$ on the right.
In this case the conclusion already contradicts the lower
estimate on $J$.

The integral test can apply to discontinuous ratios as well.
For example let $Y'\ge0$ almost everywhere on the right and
let $b/a$ lie between two positive constants with quotient
strictly less than $1+\alpha/2$. In the parameter $X$ both
velocities have $N_*$ component $O(|X|)$ by orthogonality
to $N(X)$. Hence $J'=h'Y'+O(X^2)$ by mutual orthogonality.
Taking norms gives $h'=(b/a)(1+O(X^2))$, since the ratio
of the squared lengths is
$(J'^2+h'^2+O(X^2))/(1+Y'^2+O(X^2))$.
Integrating the estimate on $J'$ bounds $J$ above and below
by the corresponding multiples of $Y$ up to $O(X^3)$.
Thus the lower bound in (2) implies the integral test and
$Y(X)/X^2\to+\infty$ on the right in this example too.

## Choice of scales

Let
$$
 d=L^{\alpha^2/10000},\qquad e=L^\alpha=d^{10000/\alpha},
 \qquad W=d^{40/\alpha},\qquad \tau=d^5,\qquad L\downarrow0.
$$
Use [scaled supports](GRAPH_SCALES.md#statement) $C,D$, with
base origins $P(0),Q(0)$, and put
$$
             w(x,t)=\frac{\sqrt{1+L^2(x^2+t^2)}-1}{L^2}.
$$
Until we return to physical units divide all horizontal
increments by $L$ and vertical increments by $L^2$. Reuse
$X,Y,J,h$ for the scaled coordinates and put $Y=e p,\ J=e j$.
On every bounded parameter interval, for small $L$,
$$
 \begin{aligned}
 |p(X)|+|j(X)| &\le K |X|^{1+\alpha},\\
 j(X)&\ge c_0 d^\alpha X^{1+\beta}\quad (X>0),\\
 \int_0^X p h' &\le (1+\alpha/2)\int_0^X j\quad (X>0).
 \end{aligned}                                                   \tag{3}
$$
Here $L^{\beta-\alpha}\ge d^\alpha$. The slope of the paired
samples on the arc is
$$
 (a_1,b_1)=(X-J,h+Y)+O(L^2|X|^3)                               \tag{4}
$$
since their horizontal sum equals $\nabla w(a_1,b_1)$. Each
slope coordinate is increasing bi-Lipschitzly by the cones
and the speed bounds. Indeed the sum has both derivatives
bounded below by positive constants, and conversion from
$\nabla w$ to slope has derivative $I+O(L^2|X|^2)$.

On fixed squares $C=x^2/2+O(e)$ and $D=t^2/2+O(e)$.
Use (1) in the [uniform estimate](ANISOTROPIC_LIMIT.md#a-uniform-estimate-in-terms-of-the-curves)
with weight exponent one at a fixed sufficiently small upper
scale. At factors $R\ge1$ it gives $E(RL)\le K R e$ through
that scale, with $E$ as in the [averaged cut](AVERAGED_CUT.md).
Consequently the first support $C_0$ using just the selected
curve on a short closed parameter interval about the base satisfies
$$
                     0\le C-C_0\le K e^{1+1/45}                 \tag{5}
$$
on fixed squares by the [power estimate](AVERAGED_CUT.md#consequences).
The required physical radii through any fixed multiple of
$L e^{-1/15}$ tend to zero. Constants in this proof may depend
on the fixed exponents and the bounds at this base.

## Bounds on a narrow rectangle

On $|x|\le W,\ d^{10}\le t\le1/2$ write
$$
 (w-C-D)/e=F+u,\qquad F=(w-x^2/2-D)/e,\qquad u=(x^2/2-C)/e .
$$
We claim
$$
 \begin{aligned}
    \|u\|_\infty+\operatorname{Lip}_t u &\le K W d^{40},\\
 c_1 d^{22}(x'-x)\le F(x',t)-F(x,t)&\le K(x'-x)
                                     \qquad(x'>x).              \tag{6}
 \end{aligned}
$$
As in the [narrow rectangle calculation](PARABOLA_CONTACTS.md#a-narrow-rectangle-with-a-monotone-comparison),
first take $|t|\le2$. A maximizing sample of $C_0$ lies at
bounded $X$ by the quadratic diagonal bound. Along the arc,
$dC=X\,da_1+Y\,db_1$ almost everywhere, and
$|X-a_1|+|Y|\le K e |X|^{1+\alpha}$ by (3) and (4).
So $|C(a_1,b_1)-a_1^2/2|\le K e |X|^{2+\alpha}$. The value of
the sample less $x^2/2$ is
$$
 C(a_1,b_1)-a_1^2/2+(t-b_1)Y
                 +(x-a_1)(X-a_1)-(x-a_1)^2/2 .
$$
Testing also at $a_1=x$ gives $|x-a_1|\le K\sqrt e$ at the
maximum. Hence $|X|\le K W$ there and at the test point.
The sharper comparison on this window gives
$|C_0-x^2/2|\le K e W^{1+\alpha}$. Use (5),
$e^{1/45}\le Wd^{40}$ and $W^\alpha=d^{40}$. Convexity on
vertical lines gives the same bound for the seminorm of $u$
on $|t|\le1$ using secants of fixed length.

For the second inequality in (6), take the sample with $b_1=t$.
Here $X$ is comparable to $t$ and $a_1\ge c_2 t>W$.
Its horizontal component $-J$ is an $x$ subgradient of $D$
at $(a_1,t)$. Therefore each $x$ derivative of $D$ on our
rectangle is at most $-c_3 e d^\alpha t^{1+\beta}$. Its
absolute value is $O(e)$ by convexity and the split estimate
on a larger square. Since $\alpha+10(1+\beta)<21$ and
$|w_x-x|=O(L^2)=o(e d^{22})$, integration gives (6).

## Two forbidden levels

There is a height with $F(0,t)<-d^{32}$ in each interval
$$
              [d^{10},\tau/2],\qquad [2\tau,1/2].               \tag{7}
$$
In particular the entire horizontal there is forbidden by
(6) and $W=o(d^{32})$.

To see this let $Z$ be the scaled third coordinate on the
second curve. The supporting inequalities in both directions
give $Z'=a_1J'-b_1 h'$ almost everywhere. At height $h(X)$
test the second support on its own sample to get
$$
 \begin{aligned}
 D(0,h(X))-h(X)^2/2
 &\ge Z(X)+h(X)^2/2\\
 &=XJ(X)-\int_0^X J-\int_0^X Y h'-J(X)^2/2+O(L^2)\\
 &\ge e(X j(X)-\kappa I(X))-K e^2,\qquad
 I(X)=\int_0^X j,\quad \kappa=2+\alpha/2.
 \end{aligned}                                                   \tag{8}
$$
Here $X>0$ is bounded. We used (4), the uniform Lipschitz
bounds on $J,h$, integration by parts and the last inequality
of (3). As $w(0,t)\le t^2/2$, failure on either interval
would give on its inverse $[a,b]$ under $h$
$$
                    Xj(X)-\kappa I(X)\le K d^{32}.
$$
Divide by $X^{\kappa+1}$ and integrate the derivative of
$I(X)/X^\kappa$. Since $I(a)\le K a^{2+\alpha}$,
$$
 I(b)/b^\kappa\le K a^{\alpha/2}+K d^{32}/(\kappa a^\kappa).
$$
Apply the inequality again at $b$ and use (3) to deduce
$$
 c_0 d^\alpha b^{\beta-\alpha/2}
     \le j(b)/b^{\kappa-1}
     \le K'(a^{\alpha/2}+d^{32}/a^\kappa).                      \tag{9}
$$
For the first interval $a,b$ are comparable to $d^{10},d^5$.
The exponent on the left is
$\alpha+5(\beta-\alpha/2)<5\alpha$ and $32-10\kappa>7$.
For the second interval $a,b$ are comparable to $d^5,1$.
Here $\alpha<5\alpha/2$ and $32-5\kappa>\alpha$.
In each case the right side is of smaller order. This
contradiction proves (7).

## Excluding area and obtaining the support

For small $L$ the support of the common projected area measure
misses
$$
                       t=\tau,\qquad |x|\le W/16 .              \tag{10}
$$
Indeed at such an area point the true slack vanishes. By (6)
there is a unique root $x=r(\tau)$ of $F(x,\tau)=0$ with
$|r(\tau)|\le W/8$, since the ratio of the error to the
lower slope bound is $O(Wd^{18})$. Continue the root in $t$
within $(-W/2,W/2)$ in both directions. The component of
$F(-W/2,t)<0<F(W/2,t)$ through $\tau$ has two ends within
the rectangle by (7). At either end the continuous root
reaches $-W/2$ or $W/2$. On this whole closed interval of
heights the left edge $x=-W$ is forbidden and the right
edge $x=W$ is allowed, strictly in both cases.

Use the [alternating steps](STAIRCASE.md#proof) with axes
interchanged. On each side of $\tau$ take the first successive
hits of $1/4,1/2,3/4$ of the signed change in the root from
$\tau$ to the end. The first and third delimit an auxiliary strip
and the second gives a horizontal cut. In such a strip, a continuum
in the allowed set disconnected there from the right edge stays
within $K W d^{18}$ of the root. Points farther away are forbidden
or join that edge by a straight segment. If it crosses from the
cut to either end of the strip, the alternating steps have total
positive $x$ distance at least $c_4 W$. On these steps the sum of
the increments of $F+u$ is nonpositive, whereas that of $F$ is
at least $c_1 c_4 W d^{22}$. Telescoping all the steps and
subtracting the transverse increments bounds the contribution
of $u$ in absolute value by $2\|u\|_\infty+\operatorname{Lip}_t u$.
This contradicts (6).

Thus every used point on either cut connects to the right
edge within its auxiliary strip by boundary bumping and
restriction of crossings. Use the [two-cut replacement](STAIRCASE.md#removing-all-the-area-on-an-open-patch)
consisting of the two allowed components of the right edges
in these strips and the right edge between them. This keeps
the used boundary points and misses a neighborhood of the
proposed area point. The angular freedom and both signs are
handled as in that replacement. The required
[free material localization](GRAPH_SCALES.md#localizing-finite-changes)
holds on these bounded squares. The resulting strict gain
contradicts maximality, proving (10).

At that height all minimizing abscissas of $C(\cdot,\tau)$
satisfy $|x|\le K\sqrt e<W/16$ by comparison with zero and
convexity. In physical units $s=L\tau$ runs through an
interval $(0,s_0)$. Write $C_{\rm ph}$ for the physical
support with origin $P(0)$. By the [section argument](ROUGH_EXTREME.md#a-missing-cone-implies-two-actual-supporting-planes),
$\min_x C_{\rm ph}(x,s)$ is locally affine in $s$ throughout
this interval. In detail, at each such height there is a
product neighborhood in horizontal material coordinate and
height on which all minimizing slopes are off the closed
area support. The sections there have zero swept length
for almost every horizontal coordinate. Affinity passes
to coordinate zero by continuity. This uses only the open
gap near each minimizing set, with no fixed cone aperture.
The minimum lies between zero and $C_{\rm ph}(0,s)=o(s^2)$,
so vanishes identically on the interval. The two limiting
unit secants of the first curve are $\pm T_*$ by (1) and
the quadratic depth bound. A minimizing label supports
at the base and must annihilate $T_*$, forcing $x=0$.
This proves the proposition.

## A consequence for lower contacts

In the setting of the [lower parabola theorem](PARABOLA_CONTACTS.md)
including the Lipschitz speed ratio, let $f$ be the projected
first contact in the fixed chart. Take any sufficiently large
$A$ and $g(x)=f(x)-Ax^2/2$. On every open subinterval there
is a lower contact $(v,l)$ of $g$ with a line of slope $l$
such that **at least one** of the two one-sided orders
$$
 \lim_{z\to0^\pm}
  \frac{\log\big(f(v+z)-f(v)-(l+Av)z\big)}{\log|z|}              \tag{11}
$$
fails to exist or equals one.

Indeed take the contact given by (1) of that theorem.
The positive quantity inside the logarithm is bounded below
by $Az^2/2$ and above by a constant times $|z|$. If both
limits exist and exceed one, write their minimum as $1+\eta$.
Then $0<\eta\le719/720$ by the infinite upper ratio at that
contact. Choose $0<\alpha<\eta<\beta<1$ with
$\beta-\alpha\le\alpha^3/10000$. This gives an upper bound
by $|z|^{1+\alpha}$ on both sides and a lower bound by
$|z|^{1+\beta}$ on the side of the smaller order.
In particular $f'(v)=l+Av$. In centered axes (12) of the
[coordinate change](PARABOLA_CONTACTS.md#applying-a-lower-parabola)
transfers the two estimates to $Y$ up to positive constants,
since the quadratic errors are smaller. They hold also for
$J$ by $J=\rho Y+O(X^2)$.

If the lower bound is on the right, the proposition gives
a contradiction. For the left, interchange the two contact
curves, reflecting the material, reverse the parameter and
take first and second axes $-U_*,-T_*$. The new coordinates
are $X_{\rm new}=-h(X)$, $Y_{\rm new}=J(X)$,
$J_{\rm new}=Y(X)$ and $h_{\rm new}=-X$. The ratio is now
the reciprocal, still Lipschitz. The local proof works for
either side of approach. This reduces the left case to the
right and proves the assertion.

The argument gives no one-sided order for an arbitrary lower
contact. Both the displacement assumptions and the local slab
hypotheses matter.

[Lean](PowerContact.lean) checks scalar steps in the sample
estimate, integral comparison, exponent choices and cut. The
geometric, measure and limiting arguments are given above.
