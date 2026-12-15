# A test using the displacements at lower parabola contacts

Use an [accumulating Lipschitz arc](LIPSCHITZ_CONTACTS.md) in the
[isolated slab setting](MOVING_SLABS.md#the-local-assumptions)
with strict fixed tests at the two selected contacts. On an open
subarc take the [small cones and speed bounds](TURN_WITH_JUMPS.md#geometry-in-small-cones)
$$
 N=P+Q,\qquad P'=aT,\qquad Q'=bU,\qquad 0<c\le a,b\le C
$$
almost everywhere in a bi-Lipschitz parameter. The points on the
body are $P,-Q$. The frame $T,U,N$ is orthonormal almost everywhere.
Both tangent fields are allowed to be merely measurable.

Order the contacts so that the approaching continua are on the
side $s<t$ in the chart
$$
               \nu(s,t)=\frac{P(s)+Q(t)}{|P(s)+Q(t)|}.
$$
One can interchange the contacts, reflecting the material. Work
in a fixed orthonormal frame $T_0,U_0,N_0$ in the cones. Write the
projection of $P$ as $(x,f(x))$ in the first two coordinates.
The parameter $x$ increases bi-Lipschitzly. Assume $b/a$ has a
Lipschitz representative. This is independent of the increasing
bi-Lipschitz parameter.

**Theorem.** Let $\alpha=719/720$. For every sufficiently large
constant $A$ put $g(x)=f(x)-Ax^2/2$. There must be an interior
point $v$ and a line supporting $g$ from below locally there, say
$g(v)+l(x-v)$, such that
$$
    \limsup_{x\to v}\frac{g(x)-g(v)-l(x-v)}{|x-v|^{1+\alpha}}
                                                       =+\infty . \tag{1}
$$
The same holds on every smaller open interval. In particular it
suffices for exclusion to have a finite upper bound at each
such lower contact, with unrelated constants and neighborhoods.
No modulus of continuity of the tangent directions on a neighborhood
is required. The speed ratio hypothesis differs from the one in
[the running minimum argument](RUNNING_MINIMUM.md).

We first prove a local statement in centered coordinates. Two
features of the proof are useful for rough curves. The derivative
of one **true** support has the required sign by convexity, so
there is no need to approximate that derivative. A single point of
the second curve at each height gives a one-sided bound for the
width. Testing a range of heights then uses just an integral of a
displacement.

## Centered statement

Fix an interior base and orthonormal axes $T_*,U_*,N_*$ there,
where $N_*$ is the base normal and the first two axes are in
the small cones. Use physical longitudinal coordinate $X$ along
$T_*$ on $P$, zero at the base. Write the first two components
of the increments of $P,Q$ in these axes as
$$
                       (X,Y(X)),\qquad (U(X),h(X)).
$$
Here $U(X)$ denotes a scalar coordinate. Both longitudinal
coordinates $X,h(X)$ increase bi-Lipschitzly. Suppose
$$
   |Y(X)|\le K_* |X|^{1+\alpha}\quad\text{near }0,\qquad
   Y(X)\ge A_* X^2\quad\text{for small }X>0 .                    \tag{2}
$$
For $A_*$ sufficiently large there is a physical slope $s>0$
such that $N_*+sU_*$ supports the first hull at $P(0)$.
In particular $Y(X)\le K_0 X^2$ on **both** sides of zero by
[the diagonal depth bound](TURN_WITH_JUMPS.md#geometry-in-small-cones).
The required lower threshold on $A_*$ depends on the cone and
speed bounds and the Lipschitz bound for the ratio. It does not
depend on $K_*$. The resulting $K_0$ can depend on the base.

Write $\rho$ for the value of $b/a$ at zero. In physical units,
almost everywhere,
$$
      h'(X)=\rho+O(|X|),\qquad
      U'(X)=-\rho Y'(X)+O(|X|).                                 \tag{3}
$$
Indeed the second tangent is the corresponding right-angle
rotation in the plane perpendicular to $N(X)$, multiplied by
the speed ratio. Replacing $N(X)$ by $N_*$ and the ratio by
$\rho$ costs $O(|X|)$ by Lipschitz continuity and the speed
bounds. The signs follow from the cones. No continuity of
$Y'$ enters here. Consequently
$U(X)=-\rho Y(X)+O(X^2)$.

## Scaled curves and supports

Take a physical scale $L\downarrow0$ and set
$$
          d=L^{1/2880},\qquad e=L^\alpha=d^{2876},\qquad L=d^4e .
$$
From now through the end of the cut, divide the four horizontal
increments by $L$ and the two increments along $N_*$ by $L^2$.
Use the same letters for the rescaled coordinates. Write $C,D$
for the two [scaled supports](GRAPH_SCALES.md#statement) and
$$
          w(x,t)=\frac{\sqrt{1+L^2(x^2+t^2)}-1}{L^2}.
$$
The variable $x$ in this calculation is a slope, distinct from
the original parameter of the theorem. On each fixed bounded
parameter range,
$$
 \begin{aligned}
       Y(X)&=e p(X), & |p(X)|&\le K_* |X|^{1+\alpha},\\
       p(X)&\ge A_*d^4 X^2\quad(X>0),\\
       U(X)&=-\rho e p(X)+O(L X^2),&
       h'(X)&=\rho+O(L|X|),\qquad U'=-\rho Y'+O(L|X|).
 \end{aligned}                                                   \tag{4}
$$
The slope $(a_1,b_1)$ of the paired samples satisfies
$$
    a_1=X+U+O(L^2|X|^3),\qquad b_1=h(X)+Y+O(L^2|X|^3).            \tag{5}
$$
In fact the sum of the horizontal coordinates is $\nabla w$ at
that slope. Both slope coordinates increase bi-Lipschitzly by
the small cones, after shortening the interval. All unscaled
comparisons from (3) and (5) use uniform bounds independently
of $K_*$.

For either true support the error from the corresponding split
quadratic $x^2/2,t^2/2$ on each fixed square is $O(e)$. Indeed
(2) and (3) bound the transverse displacements on physical
windows of radius $r$ by $O(r^{1+\alpha})$. Apply the
[displacement estimate](ANISOTROPIC_LIMIT.md#a-uniform-estimate-in-terms-of-the-curves)
with weight exponent one. At factors $T\ge1$ this gives
$E(TL)\le K T e$ in the notation of the
[averaged cut](AVERAGED_CUT.md). Hence the first support
$C_0$ of the selected curve alone satisfies
$$
                    0\le C-C_0\le K e^{1+1/45}                 \tag{6}
$$
on each fixed square by [its power bound](AVERAGED_CUT.md#consequences).
The required scales through any fixed multiple of $Le^{-1/15}$
tend to zero. Constants in these upper estimates may depend
on $K_*$.

## A narrow rectangle with a monotone comparison

Put $W=d^{36}$ and work on
$$
              |x|\le W,\qquad d^{10}\le t\le 1/2.
$$
Split the normalized slack as
$$
 \frac{w-C-D}{e}=F+u,\qquad
 F=\frac{w-x^2/2-D}{e},\qquad u=\frac{x^2/2-C}{e}.
$$
We claim
$$
 \begin{aligned}
   \|u\|_\infty+\operatorname{Lip}_t u&\le K d^{63},\\
   c_1d^{24}(x'-x)\ \le\ F(x',t)-F(x,t)&\le K(x'-x)
                                          \qquad(x'>x).          \tag{7}
 \end{aligned}
$$
For the first estimate take $|t|\le2$ first. On the curve
$dC=X\,da_1+Y\,db_1$ almost everywhere, by the two supporting
inequalities. By (4) and (5), for $|X|\le K W$,
$$
           |C(a_1,b_1)-a_1^2/2|\le K e W^{2+\alpha}.
$$
In fact both slopes are uniformly Lipschitz, and
$|X-a_1|+|Y|\le K e W^{1+\alpha}$ there. A curve sample
maximizing at $(x,t)$ has $|X|$ bounded independently of $L$
by the quadratic diagonal bound. On that bounded window the
same calculation gives an $O(e)$ error in the on-curve formula.
Its contribution to $C_0(x,t)-x^2/2$ is exactly
$$
       C(a_1,b_1)-a_1^2/2+(t-b_1)Y+
                            (x-a_1)(X-a_1)-(x-a_1)^2/2 .
$$
Testing also at $a_1=x$ shows $|x-a_1|\le K\sqrt e$ at
the maximum. Thus $|X|\le K W$ there and at the test point.
The sharper estimates now give an absolute error at most
$K e W^{1+\alpha}$. Combine with (6) and divide by $e$.
Both $36(1+\alpha)$ and $2876/45$ exceed $63$. The same
bound for the transverse seminorm follows on $|t|\le1$ by
convexity of $C$ on each vertical and secants of fixed length.

For the second line of (7), use a paired label with $b_1=t$.
Its parameter $X$ is positive and comparable with $t$, and
$a_1\ge c t> W$. Its second sample has
$$
                         U\le -c L t^2
$$
by (4), once $A_*$ exceeds a uniform constant. Since this
is an $x$ subgradient of $D$ restricted to that horizontal,
every $x$ derivative on the rectangle is at most $-c L t^2$.
Also $w_x-x=O(L^2)$ and all $x$ derivatives of $D$ there
are $O(e)$, by the split bound on a larger square and convexity.
Use $L t^2/e\ge d^{24}$ and integrate. This argument obtains
monotonicity of $F$ even if the longitudinal derivatives of
the first support vary rapidly.

## Two strictly forbidden heights

Put $\tau=d^5$. We show that each of
$$
             [d^{10},\tau/2],\qquad [2\tau,1/2]                 \tag{8}
$$
has a height with $F(0,t)<-d^{32}$. In particular the entire
horizontal there is forbidden by (7).

Let $Z(X)$ be the scaled last coordinate of the second sample.
On the curve $Z'=-a_1 U'-b_1h'$ almost everywhere by support.
At height $t=h(X)$ use the sample itself, giving
$$
 \begin{split}
   D(0,h(X))-\tfrac12 h(X)^2
    &\ge Z(X)+\tfrac12 h(X)^2\\
    &=-\int_0^X (s U'(s)+Y(s)h'(s))\,ds
                        -U(X)^2/2+O(L^2 X^4)\\
    &=\rho e\left(Xp(X)-2\int_0^X p(s)\,ds\right)
                           +O(LX^3)+O_{K_*}(e^2) .              \tag{9}
 \end{split}
$$
Here $X>0$ lies in a fixed bounded interval. The first error
in the last line has a constant independent of $K_*,A_*$,
using the uniform bound $|Y(s)|\le K s$, (4) and integration
by parts. Since $w(0,t)\le t^2/2$, the absence of the stated
height on either interval implies on its inverse $[a,b]$
under $h$ that
$$
         Xp(X)-2I(X)\le K d^4 X^3+K' d^{32},
                      \qquad I(X)=\int_0^X p(s)\,ds .          \tag{10}
$$
The constant $K$ is uniform. Divide by $X^3$ and integrate
the derivative of $I(X)/X^2$. Applying (10) once more at $b$
yields
$$
                p(b)\le K_*' b a^\alpha
                        +K_1 d^4 b^2+K_2 b d^{32}/a^2,         \tag{11}
$$
with $K_1$ independent of $K_*,A_*$. For the first interval
$a,b$ are comparable to $d^{10},d^5$, respectively, and for
the second to $d^5,1$. In both cases
$$
                   a^\alpha+d^{32}/a^2=o(d^4 b).
$$
Thus (11) contradicts (4) for $A_*>K_1+1$ and small $d$.
This proves the assertion about (8).

## An open gap in the area at every small height

There is no point of the support of the common projected area
at $t=\tau$ with $|x|\le W/16$ for small $L$. Otherwise the
normalized slack vanishes there, by the paired area law.
By (7) the unique root $x=r(t)$ of $F(x,t)=0$ at $t=\tau$
then exists and has $|r(\tau)|\le W/8$, since
$d^{63}=o(d^{24}W)$. Extend this root continuously in both
directions of $t$ until its first hits of $|x|=W/2$.
Both hits exist by (8), the strict increase and continuity.
More explicitly take the component about $\tau$ of the open
condition $F(-W/2,t)<0<F(W/2,t)$. At each end there is equality
at one of the two abscissas. Throughout its closure the left
side $x=-W$ is strictly forbidden and the right side $x=W$
strictly allowed for the actual slack.

Apply [the alternating step argument](STAIRCASE.md#proof)
with axes interchanged. On each side of $\tau$, take the first
successive hits of $1/4,1/2,3/4$ of the signed change of $r$
from $\tau$ to the corresponding end. Use the first and third
to delimit an auxiliary strip and the middle hit as a cut.
A continuum disconnected from the right edge there satisfies
$|x-r(t)|\le K d^{39}$ throughout by (7). If it crosses from
the cut to either end of that strip, the total distance of the
positive $x$ steps in the step argument is at least $c_2 W$,
since $d^{39}=o(W)$. On those steps the total slack increment
is nonpositive. The increments of $F$ sum to at least
$c_1 c_2 d^{24} W$. The sum for $u$ is bounded in absolute
value by $2\|u\|_\infty+\operatorname{Lip}_t u$ by telescoping.
This contradicts (7).

As in [the two-cut replacement](STAIRCASE.md#removing-all-the-area-on-an-open-patch),
every used point on either cut connects to the right edge
inside its auxiliary strip by boundary bumping. The two allowed
components of those right edges together with the intervening
right edge replace the family over the rectangle between the
cuts. They contain all its used boundary points and miss a
neighborhood of the asserted area point. The free angle and
the two signs are kept on the replacement. The original supports
there retain all material. Removing the neighborhood of a point
of the area support would then allow a strict volume gain.
All the faces on these bounded slope squares are free material
for small $L$ by [the localization argument](GRAPH_SCALES.md#localizing-finite-changes).
This proves the open gap.

At the physical height $s=L d^5$ all minimizing abscissas of
the first support at horizontal material coordinate zero are
in $|x|\le K\sqrt e<W/16$ in the scaled chart. This follows by
comparison to zero with the split bound. Every sufficiently
small $s>0$ occurs. The [section argument](ROUGH_EXTREME.md#a-missing-cone-implies-two-actual-supporting-planes)
therefore gives a supporting plane $N_*+sU_*$ at the base
for every sufficiently small $s>0$. Indeed each height separately
has a product neighborhood of its minimizing sections off the
closed area support. Their partial dual at horizontal coordinate
zero is locally affine in $s$ and is $o(s^2)$ at zero, so is
zero on the whole interval. Any minimizing label must annihilate
the two limiting secants $\pm T_*$ given by (2), forcing
abscissa zero. This finishes the centered statement.

## Applying a lower parabola

Return to $P=(x,f(x),\ldots)$ in the original chart. Suppose
(1) fails for all the lower contacts, for some sufficiently
large $A$. At any such contact the upper bound gives
differentiability of $f$ with derivative $k=l+Av$ there.
The component of $P(x)-P(v)$ along $N(v)$ is $O(|x-v|^2)$
by the diagonal bound. Thus $P$ is differentiable at $v$,
since the projection on the first two coordinates is invertible
on $N(v)^\perp$. Take $T_*$ along its derivative and the
corresponding $U_*$ in the other cone. For $N_*=N(v)$ we have
$$
 \begin{aligned}
   X&=T_*\cdot(P(x)-P(v)),\\
   Y&=U_*\cdot(P(x)-P(v))
       =c_v\big(f(x)-f(v)-k(x-v)\big)+O(|x-v|^2),
                         \qquad 0<c_3\le c_v\le C_3 .           \tag{12}
 \end{aligned}
$$
Indeed $U_0-kT_0$ annihilates $T_*$, has uniformly positive
pairing with $U_*$ and its remaining component is along $N_*$.
All error constants here are uniform, and $X$ is comparable
in absolute value with $x-v$. Consequently the assumed finite
upper bound and the lower support give (2), with $A_*$ as
large as required by taking $A$ sufficiently large. Applying
the centered conclusion and (12) proves
$$
      0\le g(x)-g(v)-l(x-v)\le K_v |x-v|^2                     \tag{13}
$$
near every lower contact.

## A set of tangencies of positive length

On the interval $g$ cannot be concave. Otherwise $f'$ has a
locally BV representative. Lifting the tangent with $N$ and
taking the perpendicular in the other cone makes both fields
locally BV, contradicting [finite turning](TURN_WITH_JUMPS.md).
Choose a closed subinterval on which $g$ is strictly below its
chord somewhere inside. For an open interval of slopes around
the chord slope, $g(x)-l x$ takes its minimum inside. Use a
nondegenerate compact interval of these slopes and all the
minimizers on the chosen subinterval. This gives a compact set
of pairs $(v,l)$ away from the ends. At each such $v$ the
slope $l$ is unique by differentiability.

Restrict to the compact subsets on which the upper estimate
in (13) holds with $K_v=n$ for $|x-v|\le1/n$ inside the
chosen subinterval. These cover all the pairs. On the projected
set $E_n$ of parameters the slopes are nondecreasing by the
minimizing inequalities, and Lipschitz by adding (13) at
the two bases, using boundedness for longer distances.
For some $n$ the image in slope has positive length. Thus
$E_n$ has positive length too.

Extend the slopes on that $E_n$ by a nondecreasing Lipschitz
function $m$ using affine interpolation on gaps and constant
tails. Take an interior density point $v$ of $E_n$ at which
$m$ is differentiable. Then
$$
 f(v+z)=f(v)+(m(v)+Av)z+\tfrac12(m'(v)+A)z^2+o(z^2).             \tag{14}
$$
Indeed the difference between $g$ and a primitive of $m$
has derivative zero almost everywhere on $E_n$. On any
interval of length $h\le 1/n$ starting at a point of $E_n$
in either direction its increment is $O_n(h^2)$ by (13).
Apply this on all intervening gaps and the possible final
partial gap. Their total length is $o(|z|)$, so the sum of
the squared lengths is $o(z^2)$. Absolute continuity and
differentiability of $m$ at $v$ give (14).

## The sign of the chord in the chosen order

Write $k(x)=f'(x)$ almost everywhere. In the original
parameter $x$, freeze $N$ and the speed ratio at $v$. On
$[v-r,v+r]$ we obtain almost everywhere
$$
 P'(x)\cdot Q'(y)=c_v'(k(x)-k(y))+O(r),\qquad
              c_v'=\frac{(b/a)(v)}{N_0\cdot N(v)}>c_4>0.        \tag{15}
$$
To see this, project each first velocity onto $N(v)^\perp$
along $N_0$, which costs $O(r)$ because it was perpendicular
to $N(x)$ or $N(y)$. The oriented area of the two lifted
vectors is $(k(y)-k(x))/(N_0\cdot N(v))$ with the orientations
of $T_0,U_0$ and their lifts. Pairing the first with the positive
quarter-turn of the second negates this area. The ratio and
normal errors are $O(r)$ with constants independent of $A$.

Integrating over $v-r<x<y<v+r$ gives for the slope difference
alone
$$
 \begin{split}
      \int\!\!\int (k(x)-k(y))\,dx\,dy
      &=-2\int_{-r}^r z f'(v+z)\,dz\\
      &=2\int_{-r}^r f(v+z)\,dz
                      -2r(f(v-r)+f(v+r))\\
      &=-\tfrac43 (m'(v)+A) r^3+o(r^3).
 \end{split}
$$
Since $m'(v)\ge0$, choosing $A$ large enough makes the
integral of (15) strictly negative for every small $r$.
By the [mixed chord identity](PAIRED_CHORDS.md#an-intrinsic-observation)
this integral equals
$$
                     \frac{1-|P(v-r)+Q(v+r)|^2}{2}.
$$
For this order one can differentiate in the second parameter
and use $N(y)\cdot Q'(y)=0$ before integrating in the first.
The chord thus exceeds one and forbids its own direction.
But the approaching continua supply allowed $\nu(v-r,v+r)$
for arbitrarily small $r>0$, since the increasing bi-Lipschitz
coordinate $x$ can be used in both chart variables. This is
the contradiction proving (1).

The argument does not produce the finite upper growth in (1)
for general curves. It also uses the speed ratio and the common
cones, in addition to the hypotheses about separated normals
and free contacts.

[Lean](ParabolaContacts.lean) checks the scalar identities and
inequalities indicated in the [verification guide](README.md#verification).
The geometric and analytic arguments are written proofs.
