# A variational obstruction to infinitely many transfers during a roll

A compact connected trace of a relaxed maximizer may use both
turns many times. In a particular situation its rotations are a
simple arc, but lifting the arc to actual poses could still fail
because the body would have to travel the length of the middle tube
infinitely often. This note treats a fixed-axis roll with contact
assumptions. The proof uses the optimality of the body with respect
to *tilts out of the roll family*. A kinematic argument about a
fixed body would miss those variations.

The conclusion is that near the specified roll angle, at least one
of the two labels works on the entire one-sided interval. There is
no assumption that the intervals on which only one label works
have comparable lengths, or that the switches have isolated angles.

## Geometry and hypotheses

Take a relaxed maximizer $B$ with a compact marked rotation trace $S$.
Suppose a relatively open unmarked part of the trace is a pure
roll about the middle axis, with signed slope $-T<t<T$. The arc
extends to the closed parameter interval. The rotation at zero
is a switch. Normalize material coordinates at zero so that
$0\le x,z\le1$ on $B$, the $x,z$ widths are one, and the
height extremes are $0,H$ with $H>1$. The rows at slope $t$ are
$$
     \frac{(1,0,t)}{w(t)},\qquad (0,1,0),\qquad
     \frac{(-t,0,1)}{w(t)},\qquad w(t)=\sqrt{1+t^2}.
$$
Take $T$ small enough, for instance less than $1/8$. Use the
[normalized gate tests](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
and write
$$
 C(t)=\max_B(x+tz),\qquad P(t)=\max_B(-z+tx).
$$
At every slope impose the upper bounds $C(t),P(t)$ on these
linear forms, respectively. The corresponding lower bounds are
$C(t)-w(t)$ and $P(t)-w(t)$.

* In the lower label the first lower bound is required when $y>1$,
  and the second everywhere.
* In the upper label the first lower bound is required everywhere,
  and the second when $y<H-1$.
* At a switch impose both full widths.

Use every label that holds. Denote the closed sets of lower and
upper slopes by $A,D$. Their union is the whole interval. Let
$I_x$ be the open set where the first full width fails and $I_z$
the open set where the second fails. Thus $D$ is the complement
of $I_x$ and $A$ the complement of $I_z$, relative to the arc.
The open sets are disjoint. Keep all the normalized clauses outside
the open arc, including the marked tests, fixed. Add $0\le y\le H$
as fixed material bounds. Include the endpoints of the arc in the
fixed family as well. Use the following hypotheses.

1. At every material contact with $x=0,1$ or $z=0,1$ there is
   a strictly inward direction common to all active tests in this
   system. Use both active normals at a tied gate as in
   [the local component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component).
2. There is $0<v<1$ such that the following height sets have
   positive length:
   $$
   \begin{split}
   J_o&=\{y:(1,y,v)\in B\},\\
   J_l&=\{y<1:(0,y,v)\in B\},\\
   J_h&=\{y>1:(0,y,v)\in B\}.
   \end{split}                                                   \tag{1}
   $$
   For almost every height in each of them the fixed tests are
   strict there. So are all the tests from the **second** linear
   form in the roll family. It suffices that all of these tests
   are strict in a neighborhood for each such height. For a test
   available only on a closed part of the arc, take the whole
   compact family where it is imposed. Write $l_i=|J_i|$ and
   $m_i=l_i^{-1}\int_{J_i}y\,dy$. Require
   $m_o\ne m_l$ and $m_o\ne m_h$.
3. Assume the same statement in coordinates
   $X=-z+1,\ Y=H-y,\ Z=x$, with its own $0<v'<1$ in place of $v$.
   These are coordinates for writing the inequalities, with
   $X+tZ=1-z+tx$. The row being varied is now the negative
   of the old third row, the companion is the old first row and
   the two height windows are exchanged. The tilted frames below
   are always completed to proper rotations in the original
   coordinates.

**Theorem.** Under these assumptions, for some $r>0$ either
$[0,r]\subset A$ or $[0,r]\subset D$. The conclusion also holds
on the negative side, possibly with the other label. In particular
the roll has an ordinary local lift with at most one change of
label across zero.

For example the mean conditions hold when the outer heights cover
the full height range, and the two parts of the inner line each
fill their height window. We allow the height sets to be disconnected.
Strict tests at almost every such height are important. Merely having
some material on both lines is a weaker hypothesis.

## Three convex functions for the first row

Suppose for a contradiction that both $I_x,I_z$ accumulate at zero
from the positive side. There are positive switch slopes tending to
zero. In particular there are positive slopes of $D$ tending to zero.
The two lines in (1) imply
$$
              1+tv\le C(t)\le w(t)+tv
                   \qquad(-T\le t\le T).                       \tag{2}
$$
Indeed the high point of the inner line must satisfy the first
lower bound throughout the arc. Thus $C(0)=1$, $C'(0)=v$.

Let $U$ be the lower convex envelope of $w-C$ on the whole arc
and $V$ its lower convex envelope using only the prescribed values
on $D$. Here $V$ denotes a scalar profile in this note. Explicitly,
take the largest convex function below the specified values on
the convex hull of their locations. Equivalently take the minimum
of the linearly interpolated values over pairs of specified locations
bracketing the argument, permitting equality. Use the interiors
of the respective domains for their second derivative measures.
Both profiles are defined on a fixed interval $[0,r_0]$, where
$r_0>0$ is smaller than a positive point of $D$. We have
$$
 U\le V,\quad C+U\le w,\quad
 \{C+V>w\}=I_x\quad\text{near }0\text{ on the positive side}.       \tag{3}
$$
For the last equality, the convex function
$\max_B(-x-tz)$ is at most $w-C$ on $D$, hence at most $V$.
Off $D$ it exceeds $w-C$. On $D$ the defining bound on $V$
applies. By (2) the affine function $-tv$ is below both profiles.
On $D$ the upper bound on both is $-tv+O(t^2)$. It follows that
$U(0)=V(0)=0$ and their right derivatives are $-v$.

Write $\mu_o=C''$, $\mu_h=U''$, $\mu_l=V''$ for the nonnegative
second derivative measures, and $\tau=\mu_o+\mu_h+\mu_l$.
These measures are finite near zero from the right by the derivative
bounds just obtained. We use
$$
      \mu_h\{C+U<w\}=0,\qquad \mu_l(I_x)=0.                      \tag{4}
$$
In fact a convex envelope is affine on each open interval away
from its contact with the prescribed data. At every interior contact
$C+U=w$, the convex function $C+U$ is differentiable with derivative
$w'$ by comparison with the smooth upper bound. In particular neither
$\mu_o$ nor $\mu_h$ has an atom there.

We spell out the link between these measures and volume. For fixed
$y,z$, the roll bounds from the first row give the upper endpoint
$\min_t(C(t)-tz)$ for $x$, and the upper endpoint for $-x$ is
$\min_t(w(t)-C(t)+tz)$, using the full interval for $y>1$ and
$D$ for $y<1$. Other constraints can cut these intervals. In
each formula the minimizing label is unique for almost every $z$,
by differentiability of a concave function of $z$. The pushforward
of $dz$ to the unique labels in any compact subinterval of $(0,r_0)$
is respectively $\mu_o,\mu_h,\mu_l$. Indeed one can replace each
cost by its convex envelope without changing the minimum. The
possible values of $z$ for the first minimum at $t$ are the
subgradients of $C$ there. The other minima similarly give $-z$
in $\partial U(t)$ or $\partial V(t)$. For a convex function
the lengths of such subgradient intervals over Borel sets give
its second derivative measure. This last fact follows first for
open intervals by one-sided derivatives and then by uniqueness
of measures. Points outside the prescribed data on a linear
interpolation do not contribute a positive length of slopes.
All samples with minimizing label tending to $0+$ have $z\to v$.
The corresponding endpoints have $x\to1$ or $x\to0$.

## A small total area for the protrusions

Let $0<r<r_0$ be any switch and put
$$
         M(r)=|(I_x\cup I_z)\cap(0,r)|.
$$
All component intervals of the open sets within $(0,r)$ have
switches as both endpoints. The set of transverse pairs $(x,z)$
of points of $B$ that violate at least one full inner bound
somewhere in $(0,r)$ has area at most
$$
                          C_1 r^2 M(r).                         \tag{5}
$$
Here and below constants in estimates do not depend on the number
or lengths of the intervals.

Consider one gap $(a,b)$ of $I_x$, of length $d$. A violating point
at $t=(1-\theta)a+\theta b$ has an opposite witness in $B$ whose
difference $(\Delta x,\Delta z)$ from the point gives
$\Delta x+t\Delta z>w(t)$. At each endpoint $t_i=a,b$,
$u_i=w(t_i)-\Delta x-t_i\Delta z\ge0$. Since $w''\le1$,
$$
          (1-\theta)u_0+\theta u_1
            <\tfrac12\theta(1-\theta)d^2 .
$$
Each $u_i$ is thus at most $d^2/2$. The point lies within $d^2/2$
of the minimum of $x+t_i z$ at **both** endpoints. This is one
parallelogram of area at most $d^3/4$, by the determinant $d$.
Use $-z+tx$ for the other gaps and sum $d^3\le r^2d$.
This is the two-endpoint version of the
[connection estimate](SLAB_STRIPS.md#a-transverse-connection).

## Two independent tests from the same tilt

Define the signed measures
$$
 \lambda=l_o\mu_o-l_h\mu_h-l_l\mu_l,\qquad
 \xi=l_o m_o\mu_o-l_h m_h\mu_h-l_l m_l\mu_l .
$$
For any continuous real $f,g$ of compact support in $(0,r)$ with
$|f|,|g|\le1$, the following inequality holds with a quantity
$\epsilon(r)\to0$ uniformly in the choices of fields:
$$
 \left|\int f\,d\lambda-\int g\,d\xi\right|
 \le \epsilon(r)\int (|f|+|g|)\,d\tau + C_2 r^2 M(r).             \tag{6}
$$
The tilt is essential for the second measure. A translation of the
two planes gives only the first one.

Extend $f,g$ by zero. For a small parameter $\delta>0$ replace the
first row by the normalization of $(1,\delta g(t),t)$, keep the
third row fixed, and take the middle row by the cross product.
The two specified rows are perpendicular. Impose the changed upper
and lower bounds
$$
 C(t)+\delta f(t)-w(t)
 \ \le\ x+tz+\delta g(t)y\ \le\
 C(t)+\delta f(t).                                              \tag{7}
$$
The upper bound is always imposed. Use the lower one wherever
required as specified below. Since the new normalizing factor
is at least $w(t)$, (7) is sufficient for unit width wherever
both bounds are present. It is also sufficient for the corresponding
planar test if the upper end is put against the outer wall.

Keep the old transverse bounds for $-z+tx$. For the lower label
require the lower bound in (7) for
$y>1-C_3\delta |g(t)|$. For the upper label keep the full (7) and
require the lower bound for $-z+tx$ when
$y<H-1+C_3\delta |g(t)|$. As previously, impose both full widths
on a switch. A fixed $C_3$ suffices on a bounded neighborhood of
$B$ because the new middle coordinate differs from $y$ by at
most $C_3\delta |g(t)|/2$ there. The fixed bounds $0\le y\le H$
now guarantee the required normalized gates after recomputing the
middle extrema. The replacement of the trace is continuous since
the field has compact support in the open roll arc. The labels
and marks of the source are preserved.

We justify computing the gain in volume near the contacts. As
$r\downarrow0$ all affected active points of $B$ can limit only
to contacts at $x=0,1$ or $z=0,1$. For an active middle branch
its other branch is failing or tight, so the same conclusion holds
by the full widths at zero. Thus for small fixed $r$ the inward
direction condition holds in boxes covering all affected contacts,
by compactness and the strict slopes at the limiting contacts.
The [component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
applies to these boxes. The old test intersection is filled there.
The changed tests differ uniformly by $O(\delta)$, with indices
kept, including changes to the two middle branches of the disjunctions.
One compact connected competitor retains all surviving old material
and includes the nearby gains. Its diameter remains below the
distance between the turns. In particular it suffices to give a
lower bound for local gains minus all losses, which cannot be positive.

### Cost of the changes at the two height thresholds

Temporarily leave the two height thresholds at $1,H-1$, still using
(7), and call these the auxiliary tests. Reinstating the tighter
thresholds can only lose material in two horizontal strips of
thickness $C_3\delta$. In estimating this loss we only count old
material and auxiliary gains tending to $B$. Divide the loss by
$\delta$ and take a limsup. The result is bounded by a constant
times (5). To check this, pass to limits of transverse coordinates
and of responsible labels in the compact support of $g$. A limiting
point belongs to $B$ and violates or touches one of the relevant
inner bounds at some slope of the support. Strict violations are
counted by (5). If there is no strict violation on that support
then the transverse pair lies on the boundary of the intersection
of the corresponding closed half-planes in the $(x,z)$ plane.
A point of equality cannot be an interior point of that intersection;
the boundary of a planar convex set has area zero. Thus the compact
set of possible limits has area at most (5) for each of the two
thresholds. Equivalently take the compact projection of all points
of $B$ with such a weak violation on the compact support. All late
losses lie over any prescribed open neighborhood of that projection.
This proves the limsup estimate by outer regularity. It does not
sum a separate error for each angle of a fixed height wall.

### Volume for the auxiliary tests

At fixed $y$ other than the exceptional threshold heights, the two
endpoint formulas for $x$ change by at most $(1+H)\delta$. At a
unique minimizing slope $t$ the derivative of the upper endpoint
is $f(t)-g(t)y$. For the lower endpoint of $x$ the same derivative
formula applies with its own minimizing slope. This follows by
comparison with the old minimizer and compactness of new minimizers.
The two derivatives enter the volume with opposite signs.
The linear bounds are uniform. Dominated convergence is applicable on
a fixed bounded domain of $(y,z)$. The projections of tied minimizers
have measure zero even for the lower endpoint with its two different
domains of slopes.

Here are details of the coefficients in the presence of the fixed
tests. Given any small $\eta>0$, take compact subsets of the three
sets (1) of strict heights, missing length less than $\eta$ each and
separated from the threshold heights. For the inner line use the
respective windows. On these compact subsets the moving endpoint at
any sufficiently small positive minimizing slope is free of all
other restrictions. Indeed its $(x,z)$ tend uniformly to the
corresponding line. The fixed tests and the tests for the other
transverse row are strict by compactness. The opposite bound of the
first row has room by (2) and small $T$. Local filling by the
component argument therefore gives the full signed contribution of
each such endpoint, including its outward gains. For other heights,
losses are bounded by the magnitude of the endpoint displacement.
Only heights in arbitrarily small neighborhoods of the closed
height sets on the two lines can contribute in the limit $r\to0$.
This follows by compactness of $B$ and convergence of the endpoint
positions. For the inner windows one may add the single separating
height when taking closures. The bounded ambient height range lets
us bound the resulting error by
$$
               C_4\eta\int (|f|+|g|)\,d\tau
$$
for all sufficiently small $r$ depending on $\eta$. More explicitly,
integrate the absolute endpoint derivative in $y$ outside the chosen
compact sets but inside open neighborhoods of the height sets of
excess length at most $\eta$. Outside these neighborhoods no lost
material can approach an affected endpoint. These assertions use
the limiting derivative at the old minimizing label. For a fixed
choice of the fields, endpoints with zero derivative have zero
first-order contribution, even if the minimizing label changes.
One may bound all discarded gains by zero from below.

Using the three pushforwards of $dz$ computed above now gives
the left side of (6) without the absolute value as the signed
first variation up to the indicated errors. Maximality, the cost
of tightening the height thresholds, and repetition with $-f,-g$
give (6). The argument first takes $\delta\downarrow0$ with the
tests fixed, then uses the estimates uniform over fields. No
derivative bound in $t$ is needed.


## From the two measures to an estimate for the length of the gaps

Let
$$
       Q=\{t\in(0,r): C(t)+U(t)<w(t)\}\ \cup\ (I_x\cap(0,r)).
$$
At $\tau$-almost every point of $Q$, at most one of the two inner
measures has nonzero density relative to $\tau$, by (4).
The $2\times 2$ matrices with columns
$(l_o,l_o m_o)^T$ and $(-l_i,-l_i m_i)^T$, for $i=l,h$,
are both invertible by the assumptions on the means. Hence for
some constant $C_5$,
$$
           \tau|_Q\le C_5 (|\lambda|+|\xi|)|_Q .                \tag{8}
$$
This also holds on the countable set of positive left endpoints of
the component intervals of $Q$. Indeed there $C+U=w$, so the only
possible atoms are from $\mu_l$, and (8) holds for that single
column. Call the union with these endpoints $Q^*$.

For any Borel subset $E$ of $(0,r)$, inequality (6) gives
$$
   (|\lambda|+|\xi|)(E)\le
              2\epsilon(r)\tau(E)+C_2 r^2 M(r).
$$
Use continuous compactly supported approximations in $L^1(\tau)$
to the respective signs of the densities on $E$, with the minus
sign on the second test and with absolute values bounded by one.
The measures are finite and regular and their densities relative to
$\tau$ are bounded. Applying this to $Q^*$, and taking $r$ small
enough to absorb the first term by (8), yields
$$
                    \tau(Q^*)\le C_6 r^2 M(r).                  \tag{9}
$$

For a component interval $(a,b)$ of $Q$, let $t\in(a,b)\cap I_x$.
Write $F=C+V$. At a positive left endpoint $a$ one has
$C(a)+U(a)=w(a)$ and $F(a)=w(a)$ by (3) and $a\notin I_x$.
Since $F\ge C+U$ and $C+U$ is differentiable at $a$, we have
$F'_-(a)\le w'(a)$. At zero use $F(0)=w(0)$ and $F'_+(0)=w'(0)$
as already proved. With $\kappa=\min_{[0,T]}w''>0$, convexity and
integration of the derivative measure give
$$
 \begin{split}
    \tfrac\kappa2(t-a)^2
       &< F(t)-w(a)-w'(a)(t-a)\\
       &\le (t-a)(\mu_o+\mu_l)([a,t]\cap(0,r)).
 \end{split}                                                     \tag{10}
$$
The strict inequality uses $F(t)>w(t)$. The second uses the left
derivative at $a$ and includes a possible atom there, or uses the
right derivative at zero and excludes zero. The bound follows
also by bounding the derivative increase up to $t$ by the total
measure in (10).

Take the supremum over such $t$ in each component and sum. The
half-open intervals with their left endpoints are disjoint, and
their parts in $(0,r)$ belong to $Q^*$. Thus
$$
               |I_x\cap(0,r)|\le 2 C_6 r^2 M(r)/\kappa .        \tag{11}
$$
No assumption on which gap is the last one before $r$ was used.

Apply the argument to the third row using condition 3, varying
the negative of that row by a multiple of the middle row with the
first row held fixed. In the coordinates of condition 3 the varied
linear form is $1-z+tx+\delta g(t)(H-y)$. Its constant terms are
absorbed in the two plane positions. The other transverse form is
the old $x+tz$, and the middle coordinate is measured in reverse.
Completing the two perpendicular unit rows by the cross product
in the original frame again changes the middle coordinate by at
most $O(\delta |g|)$. We obtain (11) for $I_z$ as well, with a
possibly different constant. Adding the estimates gives
$$
                         M(r)\le C_7 r^2 M(r).
$$
Every sufficiently small positive switch $r$ then has $M(r)=0$.
This contradicts accumulation of both open sets at zero. Reversing
the sign of the parameter proves the assertion on the negative
side. On each side a single label now lifts the actual arc. At
zero the translation interval at the switch joins the two sides.

## Limitations

The argument needs the fixed-axis roll and the stated material
contact assumptions. In particular it uses two distinct comparisons
of first moments of the heights. For a general three-parameter
rotation the inner support profiles can vary with height even
before any tilt variation. Neither the axial exclusion nor the
[local completion of a row](TRANSFER_LIFT.md) proves an ordinary
maximizing passage in general.
