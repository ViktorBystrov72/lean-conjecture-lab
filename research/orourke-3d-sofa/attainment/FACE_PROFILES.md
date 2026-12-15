# The second-order profile at a pair of straight faces

Use the [moving slab setting](MOVING_SLABS.md#the-local-assumptions).
This calculation has just **one** full slab. It gives an actual
one-sided limit as the scale decreases. It allows several used
normals above the same parameter. It does not assume a smooth
motion or a smooth boundary.

Suppose the used normal $e_z$ is in the open patch, the width
is one, and the fixed tests are strict on its two entire support
faces. In Cartesian coordinates $(X,Y,z)$ suppose that these
faces of the convex hull $H$ are
$$
        (X,0,0)\quad (X\in I),\qquad
        (X,0,-1)\quad (X\in J).                                \tag{1}
$$
The compact intervals $I,J$ may have different lengths. Require
that the differences $I-J$ have both strict signs. Allow an
interval of length zero. Use slopes $(x,t)$ in the normal
$(x,t,1)$ and the true supports $C,D$ of $H,-H$ respectively.
Assume there are used slopes approaching zero with $t>0$.
Work near zero throughout. Reflection handles the other side.

Define the sectional supports by
$$
 \begin{aligned}
 A(X,t)&=\max_{(X,Y,z)\in H} (z+tY),\\
 B(X,t)&=\max_{(X,Y,z)\in H} (-1-z-tY).
 \end{aligned}
$$
Use $A$ on $I$, $B$ on $J$. Let $\mu$ be the common projected
area measure. Call the positive side loaded up to the origin
if $\mu$ gives positive mass to $t>0$ in every neighborhood
of zero.

**Theorem.** Suppose both intervals have positive length.
If the positive side is loaded up to the origin, there is a unique affine
function $a$ determined by
$$
  \int_I (1,X)a(X)\,dX=\int_J(1,X)(1-a(X))\,dX .                 \tag{2}
$$
It satisfies $a\ge0$ on $I$, $1-a\ge0$ on $J$, both strictly
positive in the corresponding interiors. As $t\downarrow0$,
$$
        2A(X,t)/t^2\longrightarrow a(X),\qquad
        2B(X,t)/t^2\longrightarrow 1-a(X)                       \tag{3}
$$
locally uniformly in these interiors. Moreover, for **every**
used $(x,t)$ approaching the origin from this side,
$$
       \frac{2C(x,t)}{t^2}\longrightarrow a(0),\qquad
       \frac{2x}{t^2}\longrightarrow -a'.                       \tag{4}
$$
If the side is not loaded up to the origin, the limits in (3)
are zero in both interiors. That assertion concerns sections on
intervals of positive length.

The two coordinates of (2) are area and first moment. The
linear system is nonsingular because the integral of the
square of a nonzero affine function over the two intervals
is positive.

## Bounds on slopes and on sections

Write $w(x,t)=\sqrt{1+x^2+t^2}$. At any allowed slope, testing
the differences in (1) gives
$$
        x(I-J)\le w(x,t)-1\le(x^2+t^2)/2.
$$
Consequently $|x|\le Kt^2$ near zero. For small $t>0$ the set
of used slopes has at least one such $x$ at **every** $t$.
Indeed, in a small closed disk every component of the used
set meets the rim by [boundary bumping](MOVING_SLABS.md#two-geometric-facts-about-the-conditional-samples).
An approaching point at small positive height thus belongs to
a continuum reaching either height zero or a positive height
bounded away from zero. In the first case even one such point
suffices, and in the second use points tending to zero.

Both $C(x,t)$ and $D(x,t)-1$ are $O(t^2)$ on these slopes.
Use the lower bounds from (1) and their sum bound.
The functions $A,B$ are concave in $X$, convex in $t$, and
on their respective intervals
$$
  0\le A(X,t)\le C(x,t)-xX,\qquad
  0\le B(X,t)\le D(x,t)-1+xX .                                 \tag{5}
$$
The upper bounds apply throughout the projection of $H$.
Every sample on the upper or lower face of such a used
slope satisfies $|Y|\le K_1 t$. In fact on the first face
$z+tY=C(x,t)-xX=O(t^2)$, while $z\le0$ and
$z+2tY\le O(t^2)$ by a used slope at $2t$. The other face
has the same bound after reflection. Their $X$ coordinates
approach $I,J$ respectively in distance by compactness.

## Rescaled area and the equalities in the limit

Let $r\downarrow0$ along any sequence. Set
$$
      f_r(X,s)=r^{-2} A(X,rs)\quad\text{on }I,\qquad
      f_r(X,s)=r^{-2} B(X,rs)\quad\text{on }J
$$
using a disjoint union for the two copies. Ignore null
intervals in integrals. Pass to a subsequence converging to
$f$ locally uniformly for interior $X$ and $s\ge0$. Indeed
$0\le f_r\le K_2 s^2$ on compact time intervals for late $r$,
and the two one-variable convexity bounds give equicontinuity
on inner rectangles. The estimates hold for the limit as well.

On each compact time interval inside $(0,\infty)$ take the
two sample measures at used slopes near zero, recording only
$(X,s)$ with $s=t/r$, and dividing area by $r$. On the second
side record the physical coordinate $X$ of (1), reversing the
sign of the first reflected coordinate. The limiting measures
on the disjoint union are
$$
                        dX\, k_X(ds),\qquad k_X=f(X,\cdot)''.    \tag{6}
$$
The derivatives here are nonnegative measures. We justify
this identification.

For a fixed inner interval of $X$ on the upper side, a
maximizing section point at $rs$ has a full supporting slope
$(x,rs)$ with $|x|=O(r^2)$. Take $-x$ to be a supergradient
of $A(\cdot,rs)$ there, using (5) on a slightly larger interval.
This gives the support inequality for the whole hull by concavity.
Every such contact lies near the original face. Here the
hull is material, and at regular graph points a moving plane
is active by [attachment](SLAB_CURVES.md#a-quadratic-upper-support-estimate).
The entire interval of maximizing $Y$ at a given $X,rs$
is the subdifferential in $rs$ of $A(X,\cdot)$, by convexity
of the section. Dividing these coordinates by $r$ gives the
subdifferential in $s$ of $f_r(X,\cdot)$. Almost every projected
point on the resulting graph has a unique supporting slope,
by the usual null rim and differentiability of the upper graph.
Thus, up to a set of projected area zero, the samples are
exactly this one-dimensional subgradient measure integrated
in $X$. The converse uses that an actual support point
maximizes on its section. The same proof uses $-Y$ for the
second side.

Convergence of these measures on inner intervals follows by
testing second derivatives against smooth compactly supported
functions, with uniform mass bounds by convexity. Endpoints
cause no extra measure. The bound $|Y|\le K_1 t$ gives a
uniform $O(\delta)$ bound on the rescaled projected area over
any interval of length $\delta$, including the shrinking
excess over the ends of $I,J$. This proves (6), including
the case of a null interval.

The projections to $s$ of the two limiting measures agree,
say with common measure $\lambda$. Also their $X$ moments
agree as measures in $s$. Indeed the mean difference at
$(x,t)$ in the unscaled chart is $w_x=x/w=O(t^2)$ by the
[paired mean identity](MOVING_SLABS.md#support-coordinates-and-the-paired-area-measures).
Denote the total measure in (6) by $k$. For the disintegration
over $\lambda$ write $k_s$ for the conditional measure in $X$
with mass one on **each** interval.

At $\lambda$-almost every $s$ one has
$$
 \int f(X,s)\,dk_s(X)=s^2/2,\qquad
 \int f(X,u)\,dk_s(X)\le u^2/2\quad (u\ge0).                    \tag{7}
$$
For the inequality, at every $u>0$ take any used slope
$(x,ru)$ and pass to a further limit at that $u$ in (5).
There are constants $c,d$ with
$$
   f(X,u)\le c-dX\quad(X\in I^\circ),\qquad
   f(X,u)\le u^2/2-c+dX\quad(X\in J^\circ).                    \tag{8}
$$
The expansion of $w$ uses $x=O(r^2)$. Integrate (8) using
the common mass and moment. For the equality in (7) use
the actual samples at each original label. The bounds in
(5) are equalities there, $C+D=w$ almost everywhere in the
label measure, and the averaged sum of the two section
values before division by $r^2$ is
$$
                         w-1-x^2/w.
$$
After division this tends to $s^2/2$ uniformly on compact
time intervals. The endpoint argument applies to these
integrals too, since the values at actual samples are
uniformly bounded after division, including just beyond the
original intervals. Test against continuous functions of $s$
to obtain the equality. This step imposes no single-valued
choice of a label at $t$.

## A scalar monotonicity formula

The moment bound (7) implies
$$
            \int_I k_X(ds)\,dX=\int_J k_X(ds)\,dX
                    =m(s)\,ds,\qquad
               \int_{I\sqcup J} k(X,s)^2\,dX\le m(s)             \tag{9}
$$
where $k(X,s)$ is the density of (6) with respect to $dX\,ds$.
Here and below density statements hold almost everywhere.

To prove existence of the density, let $L=[a,b]$ have length
$h>0$ with $a>2h$. At $s\in L$ take the second difference
in (7) from $s-2h$ to $s+2h$. Before integration in $X$,
the second difference of $f$ is
$$
                  \int (2h-|u-s|)_+\,k_X(du)\ge h\,k_X(L).
$$
Integrate first against $k_s$ and then over $L$ against
$\lambda$. By (6) and (7),
$$
              h\int k_X(L)^2\,dX\le4h^2\lambda(L).
$$
In particular $\lambda(L)\le4|J|h$ by Cauchy–Schwarz.
The averages $k_X(L)/h$ are bounded in $L^2(I\sqcup J)$
uniformly. On any fixed compact interval of positive times,
using successive equal subdivisions, the associated step
densities are bounded in space-time $L^2$ and converge
weakly as measures to (6). Weak compactness proves absolute
continuity with the asserted type of density. If an interval
is null, (6) already gives $\lambda=0$.

For the sharp coefficient, use second differences of step
$\eta$ in (7), divide by $\eta^2$, and use the density.
Their values for $f$ converge in $L^2(dX)$ to $k(\cdot,s)$
at almost every $s$, by differentiation of the $L^2$-valued
integral with the triangular averaging kernel. This also
follows by space-time $L^2$ convergence on compact inner
intervals and extraction. Pair with $k(\cdot,s)$ to get (9).

Set $M(s)=\int_J f(X,s)\,dX$. Its second derivative is $m$,
bounded by (9) and Cauchy–Schwarz. Both initial data at zero
vanish. Using (7) once more gives
$$
 \begin{aligned}
       \tfrac12 s^2 m(s)
          &= \int_0^s (s-u)\langle k(\cdot,u),k(\cdot,s)\rangle\,du\\
          &\le \tfrac12 M(s)+\tfrac14 s^2 m(s).
 \end{aligned}                                                   \tag{10}
$$
Here the inner product uses both copies, and the inequality
uses $2\langle p,q\rangle\le\|p\|^2+\|q\|^2$ and (9).
It follows that $(s^2M'-2sM)'=s^2m-2M\le0$. The expression
in parentheses vanishes at zero, proving
$$
                     M(s)/s^2\ \text{is nonincreasing}.          \tag{11}
$$
This argument also gives rigidity. If the quotient is constant
on any interval $(a,b)$, equality holds in (10) there almost
everywhere. Thus $k(\cdot,u)=k(\cdot,s)$ for almost every
$0<u<s$ for almost every $s$ in that interval, by the squared
norm of the difference. Consequently
$$
                 f(X,s)=s^2 k_0(X)/2 \qquad(0<s<b).             \tag{12}
$$
For example take a sequence of good $s$ tending to $b$ and
use the overlap of the intervals from zero. Concavity in $X$
extends (12) to interior points with the continuous interior
representatives of $k_0$.

If the common mass of $k_0$ is positive, it is positive in each
interior by concavity and nonnegativity. At a good $s$ the
inequalities (8) must be equalities throughout those interiors
by (7). Therefore $k_0$ equals $a$ on $I$ and $1-a$ on $J$ for
the unique solution (2). Otherwise $f$ vanishes in (12).
In particular the constant value of the quotient in (11) on
such an interval belongs to a set of at most two numbers
determined by $I,J$.

## Returning to all scales

Consider the actual continuous scalar function
$$
                         L(t)=t^{-2}\int_J B(X,t)\,dX .
$$
It is bounded near zero. Every sequence of rescalings
$L(rs)$ as $r\downarrow0$ has a subsequence converging
locally uniformly for positive $s$ to a function in (11).
This follows from the compactness of the section functions
and their uniform bounds including near endpoints.

Suppose $L$ has unequal lower and upper limits at zero. Choose
a number strictly between them different from both possible
constant values above. There are arbitrarily small intervals
with $L$ below that number at the left end and above it at
the right end. Let $r$ be the first time it reaches the
number on such an interval, choosing the left endpoint with
a fixed strictly smaller value. Pass to a sequence with
$r\downarrow0$ and a limiting profile. The ratios of the
left endpoints to $r$ are bounded away from one by the local
uniform convergence and continuity at $s=1$. Thus on a
fixed interval immediately to the left of one the limiting
quotient is at most its value at one. By (11) it must be
constant there, a contradiction.

All limits therefore have constant quotient and satisfy (12)
throughout. A positive limit gives (3). Moreover every choice
of coefficients in (8) gives equality on both intervals,
so the limits of the coefficients at $u=1$ are unique.
Using the first constant $C(x,t)$ and coefficient $x$ in
(5) proves (4) for arbitrary used slopes.

Finally, if both intervals have positive length and all limiting
profiles vanish there can be no positive-side load up to zero.
Otherwise choose good labels
$(x,t)$ tending to zero with $t>0$, having width one and
the exact mean identity. On a sequence of actual samples the values
of $A(X,t)/t^2$ have upper limit at most zero, even for
$X$ approaching an endpoint from outside. Indeed interpolate
halfway to a fixed interior $X_0$ and apply concavity of
$A(\cdot,t)$ on the whole projection. The midway coordinates
remain in a compact interior interval, where the rescaled
limit vanishes, and $A(X_0,t)\ge0$. The same argument works
for $B$. This contradicts the averaged sum tending to $1/2$.

## A singleton with an extreme normal

Suppose instead that $I$ is a singleton and the positive side
is loaded up to the origin. Translate along the first axis
to take $I=\{0\}$. Then $0$ is interior to $J$.
The preceding proof up to (6) still applies, with zero limiting
mass on the first interval, hence on both. The limiting second
section has zero second derivative and is $O(s^2)$, so it is
zero. In particular $B(X,t)=o(t^2)$ uniformly on compact inner
intervals of $J$.

At every good label of the paired area measure tending to zero
from this side one has
$$
       C(x,t)=t^2/2+o(t^2),\qquad x=o(t^2).                      \tag{13}
$$
Indeed the average first coordinate $X$ on the reflected
side, recorded in the physical sign, tends to zero
by the first moment and $I=\{0\}$. The mean of the face
points lies in the face. At its first coordinate $X_*$,
$D(x,t)-1+xX_*=B(X_*,t)=o(t^2)$. Thus $D(x,t)-1=o(t^2)$.
Use both signs of $X$ in (5) to get $x=o(t^2)$, and the
unit width gives (13). These statements hold on the closure
of good labels at positive height, by the sequential form
of the estimates.

Assume in addition that $e_z$ generates an **extreme ray** of
the normal cone at $P=0$ of $H$. Then (13) holds for **all**
used slopes approaching zero from the positive side, and
$$
                        C(0,t)=t^2/2+o(t^2).                    \tag{14}
$$
In fact there is no supporting vector $(0,b,c)$ at $P$ with
$b>0$. If one existed, positive combinations with $e_z$ would
give $C(0,t)=0$ for all sufficiently small $t>0$. Since the
hull is bounded this contradicts (13) along a loaded sequence.

Take the closed set of unit normals of $H$ obtained by taking
the closure of regular graph normals, excluding a surface-null
set. The supports at these directions still define $H$, by
the [normal cone observation](SECOND_PLANES.md#every-neighborhood-receives-area).
The excluded set can be taken so that near $e_z$ these
directions are in the closure of the good used normals. Indeed
the limiting face is a singleton with strict fixed tests.
Near that point regular graph samples have moving labels,
and the projected sample measure is precisely the one used
for the mean identity. The normal-dependent area multiplier
is bounded there.

Among these closed directions supporting at $P$, the ones
near $e_z$ other than $e_z$ have $t'<0$ and $|x'|\le K(t')^2$.
This uses (13) to exclude positive height. There is a vector
$V=(v,1,0)$ strictly inward on all the selected directions
supporting at $P$ other than $e_z$. To see this, a direction
$(a,b,c)$ with $a>0$ requires $v<-b/a$, one with $a<0$
requires $v>-b/a$. The most restrictive bounds are attained
if the respective sets are nonempty. An approach to $a=0$
at a direction other than $e_z$ has $b<0$, and near $e_z$
the quadratic bound also sends the bounds to the unrestricted
ends. If the bounds met or crossed, a positive combination
of two directions with opposite first components would be
$(0,b_0,c_0)$ with $b_0\ge0$. Strict positivity is impossible
as above. Equality would contradict extremality, since a
negative multiple of $e_z$ or a nontrivial zero combination
is impossible for the normal cone of a full-dimensional hull.

For any $\delta>0$ and all sufficiently small $t>0$ we claim
$$
                   tV-(1/2+\delta)t^2 e_z\in H.                 \tag{15}
$$
Away from a small neighborhood of $e_z$ the strict inward
sign at active directions and compactness suffice. For near
directions with $t'\le0$ use $t'+v x'\le0$ and $C\ge0$.
For $t'>0$ and any sufficiently small fixed $\eta>0$ the
tested value is at most
$$
    (1+\eta)tt'-(1/2+\delta)t^2
       \le (1/2-\eta)(t')^2\le C(x',t').
$$
Here choose $\eta$ so that
$(1+\eta)^2\le 4(1/2+\delta)(1/2-\eta)$ and then use (13)
on a sufficiently small neighborhood. This proves (15).
At an arbitrary used $(x,t)$ testing (15) contributes an
extra $tvx=O(t^3)$ compared with $(0,t)$. Hence
$C(x,t)\ge t^2/2-o(t^2)$. Since $0\in J$, $D\ge1$, giving
the opposite bound. Both signs in $J$ again give $x=o(t^2)$.
The same limits at $(0,t)$ now follow by boundedness of $H$
and availability of a used slope at every small $t$.
Interchange the faces by reflection for a singleton on the
second side.

The argument gives no assertion of extreme-ray generation for
an arbitrary singleton, and it uses isolation and strict fixed
tests on both faces. The case of two singletons does not
satisfy strict straddling.


## A transverse graph at the end of the profiles

Here is one consequence for the topology. Suppose the two
intervals in (1) have positive length. There cannot be a
graph $(g(t),t)$ of used normals for every small $t>0$
approaching zero, with all three of the following properties.

* The graph has zero paired area measure.
* It has pairs of points on the two faces with difference
  equal to the unit normal. Their first coordinates converge
  at zero.
* At each such $t$ the graph point is approached by other
  allowed slopes which cannot be connected to it locally
  through allowed slopes, with the approach coming from
  sets crossing the same interval of $t$.

The last property means in particular a failure of connection
in a common neighborhood of zero. The first two properties
are available for a [limiting Lipschitz graph](LIPSCHITZ_CONTACTS.md)
under the hypotheses there. They are imposed separately here.

To see this, at a label $(x,t)$ off the graph with the paired
law, compare the projected faces with the two specified points
at $(g(t),t)$. For $x>g(t)$ each first coordinate of an upper
sample is at least the first coordinate $X_*(t)$ of the first
point. On the lower side the reflected coordinate has the
same order relative to the reflected second point. The two
nonnegative mean differences sum to $w_x(x,t)-w_x(g(t),t)$,
at most $|x-g(t)|\le K t^2$. For $x<g(t)$ both orders reverse.
Thus
$$
                    \mathbb E_{x,t}|X-X_*(t)|\le Kt^2 .
$$
All slopes sufficiently near zero with positive $t$ can be
used in this estimate up to null sets. This is where the
zero mass of the graph matters. For $0<t<r$ all samples have
$|Y|\le K_1 r$. Over a fixed interval of length $2\delta$
about $\lim X_*(t)$ the total projected upper area is at
most $4K_1r\delta$. For small $r$ this accounts for at least
half the sample mass, by the expectation bound and convergence
of $X_*$. Consequently the area is $o(r)$. By (6), (3) and
the strict positivity in the interiors, the positive side
cannot be loaded up to zero.

For clarity, absence of load implies an actual vertical
connection here. On any compact interval in the interior
of either face, the argument identifying (6) before taking
limits shows that the second derivative in $t$ of the section
support vanishes for all sufficiently small $t>0$ for almost
every $X$ in that interval. The affine function obtained is
zero by (5). On a nondegenerate inner interval concavity
extends this to every interior $X$ there. A concave function
zero on an interval is nonpositive everywhere on its domain.
Using (5) at a point of the interval thus gives
$C(0,t)=0,\ D(0,t)=1$ for all small $t>0$. At $x=0$ the
sum bound has slack at least $t^2/3$. Any allowed $(x,t)$
nearby joins $(0,t)$ by interpolation. Indeed $|x|\le Kt^2$
and the deficit of $w$ under interpolation is at most
$\theta(1-\theta)x^2/2$ at fraction $\theta$ towards zero,
while convexity gives at least $\theta t^2/3$ of endpoint
slack. All such positive heights now join along the vertical
axis. This contradicts the required separation.

[FaceProfiles.lean](FaceProfiles.lean) checks the scalar pairing
identity, the triangular-kernel and mass inequalities, the
rigidity bound in (10), invertibility in (2) and the quadratic
estimate in (15). The measure arguments and the geometric
consequences are written proofs.
