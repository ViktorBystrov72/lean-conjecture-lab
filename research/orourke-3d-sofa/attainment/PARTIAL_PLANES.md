# Area charged through a partial first row

The bottom condition in the [ordered pressure estimate](ORDERED_PRESSURE.md)
can be dropped. More precisely, in its notation and under hypotheses
1 and 2 of [the gap estimate](GAP_AREA.md), suppose
$\kappa_1\kappa_2\ne0$ and take the same gap (1). No end conditions
are needed for the following assertion.

Consider the first free outer graph. Restrict to differentiability
points with $aT\le\sigma t\le bT$ which have a realizing plane
from a lower pose together with a first inner point at which its
transverse gate branch is active. Thus the inner point has current
height at least one above the bottom. The base area of these points
is at most
$$
                C R^{3/2}/T=o(R),\qquad
                 R=Tr\omega(C_*r),                              \tag{1}
$$
where $C_*$ can be increased. This result concerns the transverse
branch in the partial test. An active full pair at a switch with
inner point strictly below the threshold is not counted here.

## A cut at each end with a cubic cost

The [bound on the opposite support](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support)
uses no end conditions. Use [signed cuts](SIGNED_CUTS.md)
with the upper window strictly above $bT$ and strictly below
the upper endpoint of that support bound. Make the following
refinement to the lower join.

If the window $[2r,5r/2]$ has a level missing the lower label,
cut there as before. Otherwise apply the
[level selection](SIGNED_CUTS.md#choosing-a-level-for-the-upper-cut)
and [chord construction](SIGNED_CUTS.md#upper-chords-and-the-remaining-open-interval)
of the **upper** cut also in this window at scale $h=r$.
Those arguments only require the gap on the window with room
for the error in the first slope, and the full lower-label
projection onto that window. The join at its level connects
the old lower pose to the centered one. The same interval
can be used at either end of a replacement. The selected
level lies strictly inside the window. The chord direction
still corrects the lower height, irrespective of which side
of the cut is replaced. The full second planes on the join
have slopes within $O(h^3W_0)$ of its level, hence are below
$3r$ here. Neither this choice nor the other join changes
the construction between the cuts.

The old body satisfies every new first comparison required
on the corresponding label copies, including all the lower
gates. The only possible losses are at the free second outer
point. At a cut where the construction can lose material,
$W_0\le4\Psi_2(\sigma u_0)$ and the loss is at most $C W_0^3$.
The opposite support bound now gives total cost at most $CR^3$.
The [local displacement](MOVING_SLABS.md#local-changes-preserve-the-material-component)
at the second singleton retains all survivors in one component,
as in the signed cuts. Its box is disjoint from the first
singleton.

## Separation of the slopes

Write the original and new first free graphs over a small
fixed rectangle of $(q,l)=(q_1,Y_1-Y_{01})$ as $1-f$ and
$1-g$. These are the upper endpoints of the normalized tests
in that box, using the prescribed positions in the changed
trace. The box can be fixed because every changed clause tends
to one at the switch. Only the first outer family can bind
there. Both $f$ and $g$ are convex maxima of affine functions.
The rectangle may be chosen small enough to keep the graphs
strictly between the box ends in $X_1$, since the switch
plane is retained and all slopes are bounded. Every old graph
point survives. The new segments attach to it, so maximality
gives
$$
                         0\le f-g,\qquad
                         \int(f-g)\le C R^3.                     \tag{2}
$$
The walls outside this box are handled by the connected source
and survivor argument above.

For a point in the assertion let $(t,d)=\nabla f$. Its active
inner point satisfies
$$
       \Delta_1+d(Y_b-Y_{01})\le\Psi_1(t)=o(T^2),\qquad
           Y_b\ge1-o(1),\qquad \Delta_1\ge c T^2 .
$$
Consequently $d>0$ and
$$
              d\ge \frac{\Delta_1-o(T^2)}{Y_{01}-1+o(1)}.
$$
At an old pose with first width full and slope $t'$ within
$\epsilon T$ of $t$, the fixed low inner point at height
$m_1<1$ gives
$$
                  d'\le\frac{\Delta_1'}{Y_{01}-m_1}.
$$
The two values of $\Delta_1$ differ by at most
$C\epsilon T^2+o(T^2)$, since they equal the centered
margin to within $o(T^2)$ and its Lipschitz constant here
is $O(T)$.

These last full poses are the only possible **original**
sources of noncentered planes with nearby slopes on the
new graph, apart from the interpolation issue addressed next.
The new first planes with nearby slopes are old upper-label
planes, centered planes, or interpolations at switches.
Indeed the two cut joins stay a fixed fraction of $T$
away. The interpolations change $t$ by $O(T^3)$ and $d$
linearly towards zero. Their original switch planes have
full width, so the upper bound on positive $d'$ applies
to them as well with the same errors. Freeness excludes
any plane from outside the local patch in a sufficiently
small box. We obtain, for small fixed $\epsilon>0$ and
$\eta>0$ and all sufficiently small $T$,
$$
           |f_q-g_q|\ge\epsilon T
              \quad\text{or}\quad f_l-g_l\ge\eta T^2               \tag{3}
$$
where both derivatives exist, up to a null set of base points.
The gap between the two denominators is fixed and positive.

## Passing from volume back to area

On an interval take Lipschitz convex functions $F\ge G$.
For fixed $C_1,\delta>0$ and $h>0$ let $E$ consist of any
measurable subset of the differentiability points with
$|F'|\le C_1h$ and $|F'-G'|\ge\delta h$. Then
$$
                   |E|^2\le C h^{-1}\int(F-G).                 \tag{4}
$$
Split by the sign of the derivative difference and place $F'$
in bins of length $\delta h/2$. There are a bounded number
of classes. Between any two points of one class both derivatives
are between their respective endpoint values almost everywhere
by monotonicity. The signed difference is therefore at least
$\delta h/2$ on this interval almost everywhere. Starting
at the end with smaller $F-G$ and integrating the resulting
linear lower bound gives integral at least $\delta h/4$
times the squared distance between the points. Take the
diameter in each class and sum their length bounds.

Apply (4) on the horizontal lines with $h=T$ and on the
vertical lines with $h=T^2$, using $|d|\le CT^2$.
The other coordinate ranges over a bounded interval in
each case. Fubini, Cauchy–Schwarz, (3) and (2) give area
at most $C(R^{3/2}/\sqrt T+R^{3/2}/T)$. This proves (1)
since $R=o(T^2)$.

For the [ordered pressure calculation](ORDERED_PRESSURE.md#which-packets-can-charge-the-first-graph)
one may now restrict to packets with $D$ present. The projected
area of all points charged only by the remaining packets is
bounded by (1). With $D$ present there is no $L$ branch by
the fixed low witness or the negative tilt. Thus the entire
bottom assumption in that calculation can be omitted.
