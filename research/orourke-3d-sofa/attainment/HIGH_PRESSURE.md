# A second obstruction strictly above the gate height

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md) with
$\kappa_1\kappa_2\ne0$. In either material chart let $\mathcal D$
be the set of heights on the inner contact line where there is
**no single strictly inward direction** for all active branches of
the original trace. Include both alternatives at a tie, and use
the two full transverse tests at a switch. Use the
[normalized support placements](LINE_DIRECTIONS.md#active-branches)
including the outer walls and the marked tests. Restrict
$\mathcal D$ to points of the material.

**Theorem.** In each row $Y_0$ belongs to the closed convex hull
of $\mathcal D$. In particular some point with
$$
               X=0,\qquad Y\ge Y_0>1,\qquad Z=\alpha+\kappa Y
$$
has no such direction. An obstruction only at the height
threshold is insufficient. The conclusion does not require a
minimal choice of material.

The two selected heights bracketing $Y_0$ can coincide at $Y_0$.
The proof uses positive mass at each of a sequence of scales. It
does not assert any force atom or positive limiting weight at a
specified inner point.

## The scale between the two slope ranges

To make the assertion for row $j$, use the first row $i$ of
[the opposite plateau](PAIRED_PLATEAU.md). Use its $P,m,B$,
writing $\mathcal B$ for the material body to distinguish it
from the positive length $B$. Put
$$
                 h=P^2m B,\qquad u=\sqrt{h P B}.
$$
Thus $h/u\to0$, $u/(P B)\to0$, and row $i$ satisfies
$$
              \Phi_i(s)\le\gamma_i s^2/4
                    \qquad(C h\le |s|\le cP).                  \tag{1}
$$
Use the slope sign $\sigma$ for which $\Lambda_\sigma>0$
in this order. For $s$ comparable to $u$ on this sign we have
$$
      \Psi_j(s)\le C u h B,\qquad
                      \omega_j(C' h)\le C'' B.                 \tag{2}
$$
Indeed (5) of [the height comparison](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
at $c'P$ in the plateau gives the second bound, since
$h/P=o(B)$. The first follows from
[the inner profile estimate](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support)
on (1), starting at $C h$, with the modulus of row $j$ alone.
We can use any fixed multiples of $u$, including the larger
ones needed in comparing inner inequalities.

## An area of order $u B$ on the opposite outer graph

Use $Q=\sigma q_j$ and measure height $l$ on the side realizing
$B=L_j(c'P)$, taking positive $l$ on this side. The opposite
outer graph is $X_j=1-f(Q,l)$. By the plateau,
$$
           0\le f(0,l)\le C h^2 l\quad (0\le l\le B).
$$
Indeed the same side realizes inverse height $B$ at $C' h$
with a sufficiently large fixed multiplier. On the rectangle
$$
                u\le Q\le 2u,\qquad B/4\le l\le B/2
$$
we have $f(Q,l)\ge c_0u^2$ by
[the quadratic lower bound](OUTER_FLUX.md#the-scale-and-the-two-graphs).
By convexity every realizing plane has signed slope
$s=\sigma s_j\ge c_1u$, since $h=o(u)$.

At almost every point of this rectangle there is a realizing
plane in a balanced packet, with inner endpoint. We claim
$s\le C_1u$ for such planes. Otherwise pass to a sequence
$s/u\to\infty$. Its intercept satisfies
$$
               A\le 2s u+C s^2 B=o(s^2).
$$
The inner equality gives tilt of magnitude at least $c_2s^2$.
If this tilt is negative in the chosen height coordinate,
positivity on the rectangle gives $c_2s^2 B/4\le2s u$.
If positive, test also at $(0,B)$ to get
$c_2s^2 B/2\le C h^2 B+2s u$. In either case
$s\le C u/B=o(P)$. The corresponding slope of row $i$ has
the same asymptotic magnitude as $s$, so lies in (1).
Both centered margins are bounded below by a positive constant
times $s^2$. This contradicts
[the necessary condition for a packet](PAIRED_PLATEAU.md#a-necessary-condition-at-every-balanced-rotation),
since both centered inner supports are $o(s^2)$.

Use the [packet law](FORCES.md) on the original trace with
both labels where available. Select all packets on the fixed
local patch with $c_1u\le\sigma s_j\le C_1u$. Write
$X,Z,L,U$ for the four branch types in
[the torque calculation](SWITCH_TORQUE.md#the-full-moment-equations),
so that $Z$ denotes a transverse pair of row $j$. In the free
box the outward component of the perimeter measure is projected
area. All its contributing endpoints are outer points in
row $j$, and at differentiability points their slope is the
unique derivative. Thus, writing $\mu$ for the packet law and
$t_Z$ for the total $Z$ weight,
$$
                  \int_{\rm selected} t_Z\,d\mu\ge c_3 u B .     \tag{3}
$$
This is the same application of the vector measure identity as
in [the pressure strip estimate](PRESSURE_STRIPS.md#from-the-strips-to-pressure).
The lower bound uses area on the whole rectangle. A single
limiting branch with zero weight would not give (3).

## Where the opposite inner forces must go

Uniformly on the selected packets,
$$
        t_Z\longrightarrow1,\qquad
        \sum_Z t_k(Y_j(b_k)-Y_{0j})\longrightarrow0,             \tag{4}
$$
where $b_k$ is the inner endpoint of a transverse pair of
weight $t_k$. To prove (4), take a subsequence with limits
of every endpoint, type and weight. Row $i$ has
$\Delta_i\ge c u^2$. As in the proof of (2) of the opposite
plateau, all first transverse pairs have a common sign and a
uniform gap in their $d_1$ derivatives, after taking a fixed
sign of $d_1$. The $v$ derivative of each transverse pair tends
to zero in coordinates $(v,d_1,d_2)$. If $L$ occurs, the
first row is not full, so $U$ is absent. The first tilt
equation gives zero limiting $X$ weight, and any positive
limiting $L$ weight requires a bottom witness with abscissa
zero. At these pairs the limiting $v$ derivative is
$\kappa_1\kappa_2\ne0$, so the $L$ weight also vanishes.
If $L$ is absent, each $U$ pair has limiting $v$ derivative
$\sigma\Lambda_\sigma\ne0$ by
[end selection](END_CORRECTION.md#selecting-the-ends).
The $v$ equation first gives zero limiting $U$ weight and
the $d_1$ equation gives zero limiting $X$ weight. In either
case the $d_2$ equation now gives the mean identity in (4).

In particular almost all the packet weight in this band is
on the opposite transverse pairs. Their inner points all have
$$
                 0\le X_j\le C u h B,\qquad |q_j|\le C h B .     \tag{5}
$$
Indeed by (1), the necessary packet condition and (2),
$|d_2|+\Delta_j\le C u h B$. At an inner equality
$-X_j-s_j q_j=\Delta_j+d_2(Y_j-Y_{0j})$. Use $X_j\ge0$
and the inner support at $2s_j$ in (2) to get (5).

## A material test supported near the line

Fix any $\delta>0$. Equation (4) and bounded heights give a
positive lower bound depending only on $\delta$ for the total
weight of $Z$ pairs with $Y_j(b_k)\ge Y_{0j}-\delta$, for all
late indices. Otherwise a subsequence would have limiting
weighted mean at most $Y_{0j}-\delta$. The same argument works
for $Y_j(b_k)\le Y_{0j}+\delta$. By (3), the integral of either
of these weights over the selected packets is at least
$c_\delta u B$.

Suppose first that every inner contact with $Y_j\ge Y_{0j}$
has a strict inward direction. By compactness and closedness
of activity, finitely many open balls cover these contacts
with a fixed strictly inward unit direction on each ball and
a uniform positive lower bound on the inward derivatives of
active tests there. Use smaller balls still covering these
contacts and take smooth cutoffs inside the original balls,
one on the smaller balls, with values between zero and one.
Their sum weighted by the respective directions is a smooth
field $Z_0$. It has nonnegative inward derivative on all
active tests everywhere and a uniform strictly positive
derivative on the union of the smaller balls. By compactness
there is a fixed $\delta>0$ such that every point of $\mathcal B$
satisfying (5) and $Y_j\ge Y_{0j}-\delta$ belongs to this
union for all late indices.

Multiply $Z_0$ by a smooth cutoff equal to one in (5) and
supported in $|X_j|,|q_j|\le C' h B$, with gradient bounded
by $C''/(h B)$. Such a cutoff is obtained by rescaling a
fixed one in the two affine coordinates. Its support inside
the body has volume $O((h B)^2)$ by bounded height. Call
the resulting field $Z_1$. The [variation identity](FORCES.md#a-common-probability-on-balanced-packets)
gives
$$
      c'_\delta u B\ \le\ -\int_{\mathcal B}
             \operatorname{div}Z_1\ \le\ C h B .
$$
For the first inequality use both endpoints of every branch
with their inward signs. Each contributes nonnegatively and
the counted inner endpoints contribute at least a fixed
positive amount per unit weight. The second inequality uses
the volume and gradient bounds alone. This contradicts $h=o(u)$.
The proof with the reversed height inequality is identical,
using the other weight lower bound. Compactness of the failed
direction set now proves the theorem.

## A foreign corner above the threshold

For [inclusion-minimal material](LINE_DIRECTIONS.md#removing-a-terminal-segment),
each row has a point of height at least $Y_0$ on its inner
line that is also on an inner corner at a different rotation.
Indeed take the high point in the theorem and apply
[the local dependence lemma](LINE_DIRECTIONS.md#locally-required-inequalities-on-an-inner-line).
Every positive dependence at that point uses a branch of such a
corner that fails on material arbitrarily close to the point.
Here $Y_0>1$ excludes the exception for the height alternative
at the switch itself. The point differs from the
[threshold contact](THRESHOLD_APPROACH.md) in the same row.
The two conclusions do not require the threshold itself to be
a corner of another rotation.
