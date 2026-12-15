# Replacing an interval with two positive width margins

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$ and $\kappa_2=0$. Use its wall positions and
[the centered margins](SMALL_MARGIN.md#the-two-profiles), with a fixed
sign $\sigma$ and $u=\sigma v>0$. Thus $e=a$, $d=c+kt$ and
$t=v-ac$. Neither threshold needs an inward direction.

Fix $\eta>0$. For all sufficiently small fixed $\tau>0$, consider
any interval $[p_-,p_+]$ sufficiently close to zero, $0<p_-<p_+$,
such that
$$
 \begin{aligned}
 W_1(u)&\ge\eta u^2,\\
 W_2(u)&\ge\tau u^2,\qquad
 W_2(p_-)=\tau p_-^2,\qquad W_2(p_+)=\tau p_+^2.
 \end{aligned} \tag{1}
$$
The inequalities hold throughout the interval. There is no lower
bound on $p_-/p_+$, or on the relative length of the interval.

**Claim.** We may replace all the old local poses with
$p_-<u<p_+$ by a continuous arc of poses with both widths strictly
less than one, together with joins at the two cuts. The new compact
connected trace still carries the entire body. All transverse outer
planes on the joins that meet the body are old planes at the cuts.

Consequently at a differentiability point of the free second outer
graph its realizing slope cannot have $p_-<\sigma v<p_+$.
On the first graph a differentiability point cannot have **all**
its realizing poses in that open band. In particular this excludes
a first slope $t$ with $\sigma t$ inside the band at distance
$>C|t|^3$ from the ends, for a sufficiently large uniform $C$.
The assertion concerns the original trace. It does not require
choosing a minimal trace or assuming that an individual balanced
packet occurs with positive probability.

## The central arc

At $v=\sigma u$ take $a=d=0$, so $t=v$ and $c=-kv$.
In each row choose the midpoint of the interval of allowed full
outer positions. The length of this interval is
$W_i(u)-\Psi_i(\sigma u)$. It is positive by (1) and the two-sided
little-oh estimates for the inner supports. The midpoint positions
vary continuously. Both labels are allowed. At either endpoint
$h=p_\pm$, the same construction works for $|u-h|\le C_0 h^2$
for any fixed $C_0$ and all sufficiently small $h$. Indeed the
centered supports have Lipschitz constants $O(h)$ there by convexity
and their quadratic bounds. This also justifies replacing $v$ by
$t=v+O(h^3)$ in the first margin estimate at a cut.

We join every old labeled pose at $u=h$ to this arc. In checking
height clauses always use the actual extrema of the fixed body in
the changing frame. As in [the construction of a source](ANGULAR_CUTS.md#coordinates-and-the-source),
wall positions are in unnormalized coordinates. A full row can
always keep its redundant partial clause.

## Starting with the lower label

The second row is full. At fixed $(v,e)$ interpolate the first
row to $d=0$ and its position to the midpoint there. This is the
[direct interpolation](ANGULAR_CUTS.md#coordinates-and-the-source).
Every originally satisfied first plane has slack at least
$c_1\theta h^2$ at weight $\theta>0$, and for $\theta\ge\theta_0$
with a fixed $\theta_0<1$ sufficiently close to one this holds
on the whole body, decreasing $c_1$ if necessary. The original
first slacks are bounded below by $-C h^2$. If $d\le c_2 h^2$
for a small fixed $c_2>0$, the first row already holds in full.
Indeed an omitted point would have $Y_1\le1+O(h)$ and inner
datum at least $c_3h^2>\Psi_1(t)$ there. No correction is needed.

For $d\ge c_2 h^2$ write $\ell=\theta d/(1-ke)$ and
$c_\theta=c-\ell$. Use the [second row chord](CURVATURE_CUTS.md#chords-in-the-second-row)
from $(h,e)$ to
$$
              (h-W/h,(1-\epsilon)e),\qquad W=\tau h^2 .
$$
Choose $\epsilon>0$ small, then $\tau$ sufficiently small. The
slope in $e$ is bounded by $C\epsilon h$ since $|e|\le CW$.
The endpoint has full width margin $\ge c\epsilon W$.
Indeed moving $e$ toward zero at fixed $h$ gives this margin
by convexity of the width before normalization, the $O(W^2)$
normalization error and $\Psi_2(\sigma h)=o(W)$. Moving next by
$W/h$ costs $O(\sqrt W\,W/h+(W/h)^2)+o(W)$ by the supergradient
bound for $W_2$, uniqueness of the outer point, and $q_2=o(h)$
at inner extremizers, as in that chord calculation. At the endpoint
use midpoint walls and interpolate the inner position affinely.
The chord error $O(\lambda(1-\lambda)(W/h)^2)$ at fraction $\lambda$
is absorbed by the endpoint margin times $\lambda$. In particular
both second walls are strict when $\lambda>0$.

Use just the decrease $J h\ell\chi(\theta)$ along the chord,
where $\chi$ equals one through $\theta_0$ and tapers linearly to
zero at one. It fits since $\ell=O(h^2)$ and $\tau$ is fixed.
Keep $c_\theta$ and the direct first outer position, and recompute
$t$ from the new second row. First slacks change by $O(h\ell)$,
absorbed by the direct margin. A remaining transverse failure
was already strict at the start. At a possible height failure
for its point $b$ and a bottom witness $m$, $y_b\to1$, $x_b\to0$
and $y_m\to0$. The direct height increase is at most $Ch^2\ell$
by [the lower join estimate](CURVATURE_CUTS.md#the-lower-join-at-fixed-second-tilt).
If $x_m$ has a positive limit, the direct improvement of order
$\ell$ dominates the correction. Otherwise $b-m\to(0,1,k)$.
At fixed $c_\theta$ the derivative of this height difference
along the chord with respect to increasing $u$ is
$k^2 h+o(h)+O(\epsilon h)$ over the part used. Take $\epsilon$
small enough and $J$ large enough. The decrease then covers the
direct cost through $\theta_0$, and after that point the first
row holds in full. This argument uses the entire correction up
to $\theta_0$, so no selection of the cut level is needed.

At $\theta=1$ the second row is back at its original data and
both rows hold in full. Keep $v$ fixed, take $e$ linearly to zero
with second outer position interpolated to the midpoint, and keep
$d=0$ with midpoint first walls. The second interpolation error
is absorbed as above, and the first slope stays within $O(h^3)$
of $v$. This reaches the central arc. Whenever the second row
is unchanged its old supporting planes are permitted.

## Starting with the upper label

Here the first row is full. Write $t,c,e,d$ for the initial data.
Fix a large constant $J_1$ and use the following affine path in
$(c,t,a)$ for $0\le\theta\le1$,
$$
 \begin{aligned}
 c_\theta&=c-\theta J_1 kt e, & a_\theta&=(1-\theta)e,\\
 t_\theta&=t+\theta(J_1t e-d/k), & d_\theta&=(1-\theta)d .
 \end{aligned} \tag{2}
$$
In particular $d_\theta=c_\theta+kt_\theta$. Its endpoint is on
the extended central arc at signed slope $h+O(h^2)$. Interpolate
both outer positions affinely to the midpoints there. The first
row and every originally satisfied second transverse test have
slack $\ge c_\tau\theta h^2$ for $\theta>0$. In fact the changes
of the unnormalized row vectors are $O(h^2)$ and the square root
interpolation error is $O(\theta(1-\theta)h^4)$. In the second
row the deviation of $v_\theta=t_\theta+a_\theta c_\theta$ from
its endpoint interpolation is bounded by
$\theta(1-\theta)J_1|kt|e^2=O(\theta(1-\theta)h^5)$.
These errors are absorbed even for the smaller second margin.

Suppose an upper gate fails at some weight along a sequence of
such paths. Its point $b$ failed the original transverse test and
passed the old height test against every $m\in B$. Use a final
top witness $m$ for the failure. Thus $m-b=(x',y',z')$ has
$y'=1+o(1)$ and $Y_2(b)\to1$. The old transverse failure gives
$e(Y_{02}-Y_2(b))\ge\Delta_2-\Psi_2(v)$, hence $e\ge c_\tau h^2$.
With $X_b=1-z_b$, $X_m=1-z_m$, we have
$$
     X_b=O(h^2),\qquad z'=X_b-X_m,\qquad
     h|x'|\le X_m/K+o_K(h^2)
$$
for every large fixed $K$, by [the two inner probes](ONE_ZERO.md#a-strict-second-order-margin).
Those probes require only the original transverse failure and
$y'\to1$.

Divide the velocity in (2) by $e$. It is
$(-J_1kt,J_1t-d/(ke),-1)$ with middle entry bounded independently
of $J_1$ once $h$ is small enough. Throughout the path
$c_\theta=-kt+O(h^2)$, $a_\theta=O(h^2)$ and $t_\theta=t+O(h^2)$.
The same [middle row derivatives](ONE_ZERO.md#a-strict-second-order-margin)
therefore give, uniformly along the entire path,
$$
 \frac1e\frac{d}{d\theta}\,n_y(\theta)\cdot(m-b)
 \le -J_1 k^2 t^2+C_4h^2+C_{J_1}h|x'|
                -(1-O_{J_1}(h))X_m+o_{J_1}(h^2).
$$
Here $C_4$ can be fixed before $J_1$. Choose $J_1$ large and then
$K$ large to make this strictly negative. This contradicts a height
increase. The proof applies to a witness at the alleged failure,
without assuming it was a height extremizer at the start. Finally
follow the extended central arc back to $u=h$.

## Connectivity and the free graphs

Keep the compact part of the old trace outside the open local band,
including both cuts. Attach all the joins just constructed and the
central arc, including both choices at a common cutoff or a switch.
The families of joins are compact by the closed label conditions,
continuity on each closed family and the use of fixed positive cut
levels. All their images meet the central arc. In a separation, the
piece away from the arc would be a compact part of the retained
old poses missing the cuts. Its inverse image there would be clopen
also in the old trace, since the only relative boundary of the
removed open band is on the cuts. This contradicts connectedness.
One can retain wall positions as coordinates or project to rotations
with the closed images of the two required label sets. The marks
are unchanged.

In a free outer box, a point where every old realizing plane was
removed now satisfies all outer tests strictly. This follows from
the strict margins on the new arc and joins, with the only exceptions
being old cut planes. The other tests stay strict by freeness and
convergence to the switch. Compactness gives a small ball around
this point satisfying all tests, and it adds positive volume on the
exterior side of the old graph while meeting the old body. This
contradicts maximality. At a differentiability point every old
realizing plane has the prescribed slope in that row. For row one
use $|t-v|=|ac|=O(|t|^3)$, and for row two the slope is exactly $v$.

For example in an open first-margin interval, consider a component
of $W_2(u)>\tau u^2$ whose two ends lie in the interval. No positive
area of the second outer graph has slopes in that component. The
argument does not discard components reaching an end of the
first-margin interval.
