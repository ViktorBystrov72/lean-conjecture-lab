# Arbitrary crossings above a smooth pair of moving contacts

Consider the setting of [the two additional planes](SECOND_PLANES.md).
The limiting normal arc belongs to the actual moving family.
Both selected material curves $P,Q$ are $C^2$ with positive
speeds, and the fixed tests are strict on both. The isolated
slab hypotheses and the local separation from the approaching
continua are as in [the selection theorem](LIPSCHITZ_CONTACTS.md).
We use those hypotheses throughout, including in the comparison
that gives (3) of [the open strip argument](OPEN_BOTTOM.md#a-quantitative-density-of-obstructions).

**Theorem.** These hypotheses are incompatible. No regularity
or spacing of the approaching continua is needed.

By the selection theorem and continuity, the velocities are
orthogonal on the arc. As in the additional plane argument we
may restrict to $\omega>0$, reversing the parameter if necessary.
The case of $\omega=0$ on an interval is already excluded by
[the mixed chords](PAIRED_CHORDS.md). Shorten the patch as in
[the material coordinates](MATERIAL_STRIPS.md#material-coordinates),
keeping some room on both sides. We have the normal chart
$M(t,s)$ with height $h=t-s$ and base $x=(t+s)/2$. The
diagonal $h=0$ is used, $h<0$ is forbidden, and each interior
vertical has forbidden points arbitrarily close to zero.
Indeed a short vertical segment of allowed points would join
the approaching continua to the limiting arc. We may work
on a fixed closed interval $I$ of positive length. As in
[the earlier strip comparison](CUBIC_CONTACTS.md#the-strip-comparison-to-be-proved),
the approaching continua still supply compact connected sets
$F$ of allowed normals crossing $I$ from left to right in
$$
                        x\in I,\qquad 0<h\le U
$$
for arbitrarily small $U$. We will show that
$$
                    |I|\le C U^{1/4}(1+|\log U|)^{13/2}.         \tag{1}
$$
Every individual $F$ has a strictly positive minimum height.
There will be no bound involving its ratio to $U$.

## An oblique side of the replacement

Write $g=X+Y-\Phi$ as in [the chart](SECOND_PLANES.md#directions-adapted-to-the-two-contacts).
Fix a scale $R\le U$ and a constant $K_0$, say $100$.
For a point $(t_0,s_0)$ of $F$ let $r=t_0-s_0\le R$.
In this section assume that for every
$t'\in[s_0-R^{3/2},t_0]$ there is an allowed normal of
first parameter $t'$ with
$$
                r-\tfrac12(t_0-t')\le h'\le K_0 R .             \tag{2}
$$
We take an oblique side from the diagonal to this point,
keeping $s=s_0$ and letting $t$ go from $s_0$ to $t_0$.
Use the assigned pair of excesses (2) of
[the cut construction](AVERAGED_CUTS.md#the-upper-graph).
We prove that the volume lost from old material on the
**whole** side is at most
$$
                                C R^{23/4}.                     \tag{3}
$$
The reflected version has $t$ constant and applies under (2)
in coordinates $(-s,-t)$.

Set $l=R^{3/2}$, $\delta=t_0-t=r-h$. A loss in either
plane gives a pair $z,z'$ as in (7) of
[the two-contact bound](OPEN_BOTTOM.md#bounding-a-cut-from-a-pair-of-old-contacts),
using an old maximizer for the plane opposite the loss.
Use the same notation
$$
 \begin{aligned}
     w&=z-P(t),& p&=w\cdot T(t),& B_1&=-w\cdot U(t),\\
     w'&=z'-Q(s),& q&=w'\cdot U(s),& B_2&=w'\cdot T(s).
 \end{aligned}
$$
Thus $m=M(t,s)$ satisfies $m\cdot w,m\cdot w'\ge0$ and
$m\cdot(z+z')>1$, and both transverse coordinates are
nonnegative. We need only $0<h<r$, since the endpoints are
allowed. Taking $t'=t$ in (2) gives $h'\ge h+\delta/2$.
For the other side use the allowed endpoint with $s=s_0$.
With $t'=t-l$ we have
$s'=t'-h'\le s-(\delta+l)/2$. Consequently the first
three relevant comparisons in (8), (9) of the two-contact
bound give
$$
    X,Y\le C R^3,\qquad \delta(B_1+B_2)\le C R^3,\qquad
                            p\ge c B_1-C l .                     \tag{4}
$$
In detail, the tests at constant $t$ and at constant $s$
have transverse coefficient increasing at rates bounded
below once divided by the respective diagonal components.
The old nonnegative excess and the bound $C h'^3$ at
allowed points give the first two inequalities. The test
at $t-l$ has upper excess over $P(t)$ at most $C(R^3+l^2)$.
Subtract the old nonnegative excess and use the frame
directions of $M_t,M_s$ to obtain the third, exactly as
in the proof of (9) there. There is no comparison at $s+l$.

Test $z+z'$ at $m_1=M(t_0,s_0)$. Since only $t$ varies,
$$
  0>(m_1-m)\cdot(z+z')
       \ge -C\delta^2+\delta\big(a_*(p+B_2)-C R^2\big),
                         \qquad 0<c\le a_*\le C .
$$
Indeed $P(t)+Q(s)=m+O(R^2)$, the pairing of $m_1-m$
with $m$ is $-|m_1-m|^2/2$, and the normalized direction
of $M_t$ differs from $T(t)$ and $T(s)$ by $O(R)$ along
the segment. Both displacements have norm $O(R)$ by the
containing balls. Combining with (4) gives
$$
             |p|+B_1+B_2\le C(\delta+l),\qquad
                               B_2\le C l .                      \tag{5}
$$
For the last bound split at $\delta=l$ and use (4) for
$\delta\ge l$.

On the $P$ side use the same dyadic ranges and thickness
argument as (11) of the two-contact bound. For $\delta\le l$
the material intervals for $\tau$ and $B$ have lengths
$O(l),O(l)$ by (5). For $J<\delta\le 2J$ with $J\ge l$
their lengths are $O(J),O(R^3/J)$ by (4), (5) and
$t=t_0-\delta$. The depth thickness on every fiber is
$O(R^3)$ by $X\le C R^3$. Hence the cost is at most
$C R^6(1+|\log R|)$ on this side.

On the $Q$ side $s=s_0$ is fixed. The containing ball and
nonnegative excess give $|w'|^2\le C h B_2\le C R l$.
The material parameter lies within $C R^{5/4}$ of $s_0$
in the reflected chart and the transverse coordinate differs
up to sign convention from $B_2$ by $O(R^2)$, since
$Q'(s_0)$ is orthogonal to $T(s_0)$. The depth thickness
on each fiber is again $O(R^3)$ by $Y\le C R^3$. Thus
the whole cost on this side is at most
$$
                     C R^{5/4+3/2+3}=C R^{23/4}.
$$
This proves (3) since $R^{1/4}(1+|\log R|)$ stays bounded.

## Finding a side from three low points

Call a base position $x$ a center at scale $R$ if $F$ has a
point over $x$ of height at most $R$, and two more points of
height at most $R$ at base positions $x_-,x_+$ satisfying
$$
                10R\le x-x_-\le12R,\qquad
                10R\le x_+-x\le12R .                            \tag{6}
$$
The set of such centers is compact by projection of compact
conditions. If $|I|>300 U$, a center gives an oblique side
of cost (3) to a point of $F$, contained horizontally within
$20R$ of the center.

Put $u=t,v=-s$, so $h=u+v$. The set $F\cap\{h\le100R\}$
either projects onto all of $[x+R,x+49R]$ in $u$, or onto
all of $[-x+R,-x+49R]$ in $v$. Otherwise choose missing
values $a,b$ in these respective intervals. On $F$ the function
$\max(u-a,v-b)$ is negative at the central point and positive
at a point over the farther endpoint of $I$, at distance
greater than $150R$ in the base. Its zero set must meet $F$
by connectedness. There $h\le a+b\le98R$ and one missing
value is attained, a contradiction.

In the first case write $t_+$ for the first parameter of the
point at $x_+$. We have $x+10R\le t_+\le x+12.5R$.
Minimize
$$
                        h+\tfrac12|t-t_+|
$$
over **all** of $F$, obtaining $(t_0,s_0)$ with height
$r\le R$ and $|t_0-t_+|\le 2R$. Its cone
$h\ge r-|t-t_0|/2$ bounds all of $F$ from below by the
triangle inequality. The interval $[s_0-R^{3/2},t_0]$
lies in the projection just found. Its points
therefore supply (2) with $K_0=100$. Both ends and all of
the oblique side lie within $20R$ of $x$. In the second
case repeat with $(-s,-t)$ and the point at $x_-$.
There is no need for a section of either projection.

## The region removed between two sides

Take two centers at scale $R$, ordered from left to right,
at distance greater than $50R$. The corresponding sides
$L_1,L_2$ are disjoint, and meet the diagonal at parameters
$a<b$. Work in the closed half-plane $h\ge0$. Set
$$
                     K=F\cup L_1\cup L_2 .
$$
This is an allowed connected network for the material tests
using the assigned planes. On $F$ we impose both true old
supports, which cost no old material. The assignments agree
at its intersections with the sides, since (2) of the
averaging argument leaves the supports unchanged at every
allowed point.

Let $G$ be the component of the relative open complement of
$K$ containing $(a,b)\times\{0\}$. It is relatively open,
with relative boundary in $K$, and lies in the rectangle
of the horizontal extent of $K$ and heights $0\le h\le U$.
Here is a justification of the last assertion without
assuming any arc in $F$. The open $\delta$-neighborhood of
$F$ is connected as a union of disks meeting the connected
set $F$, hence polygonally connected. Take $\delta<\min_F h/2$.
Join the two upper ends of the sides in this neighborhood
and keep the part between a last visit to $L_1$ and a
first subsequent visit to $L_2$. Erase polygonal loops.
The resulting simple arc lies at positive height and only
meets the sides at its ends. With the lower portions of
the two sides and the segment $[a,b]$ on the diagonal it
forms a Jordan curve. In the half-plane the two sides and
the arc separate $(a,b)\times\{0\}$ from the exterior of
the rectangle enlarged by $\delta$. Indeed the bounded
Jordan domain with the open bottom segment adjoined is
relatively open in the half-plane and has relative boundary
in the two sides and the arc. A path in the complement
of $K$ from this segment to a point outside the original
rectangle would have positive distance from $K$ and work
against this separation for all sufficiently small $\delta$.
Such a path would exist if $G$ reached that point since
components of relatively open subsets of the half-plane
are path connected. This proves the assertion.

Erase the old moving planes in $G$ and replace every affected
source rotation over its closure by the whole network with
the old free angle and sign. All used boundary normals are
included. The same argument as in
[the open strip replacement](OPEN_BOTTOM.md#removing-the-diagonal)
applies because no used normals are just below the diagonal.
The network and the erased planes are close in the required
sense. In fact $F$ projects onto $I$, and any extension of
the horizontal interval by the two sides has length at most
$20R$ at either end. Every removed plane is within $O(U)$
in coefficients of a true support on $F$ by the Lipschitz
bounds for the chart and support functions. Added planes
approach diagonal supports of the old trace as $U\to0$.
Thus the local component argument applies uniformly. No
assumption that the old trace visits a point of $F$ is
necessary. This operation imposes the two side costs (3).

In particular a vertical strip between the sides with
$0\le h<H$ is in $G$ wherever $F$ has no points below $H$
on those verticals. One just joins each point down to the
diagonal. This local observation suffices for the gains.

## Gains where no center is available

Suppose a subinterval of length $20R$ well between the
cuts contains no center at scale $R/2$. It contains a
closed interval of length $R$ over which $F$ has no point
of height at most $R/2$. In fact, measure from the left
endpoint in units of $R$. Test first the interval
$[9.5,10.5]$. If it has a point at height at most $R/2$,
with base $x$, one of $[x-6R,x-5R]$ and $[x+5R,x+6R]$
must have no such point, by (6) at scale $R/2$. Both lie
inside the subinterval.

In the middle half of this free interval (3) of
[the quantitative density estimate](OPEN_BOTTOM.md#a-quantitative-density-of-obstructions)
at scale
$$
                         S=\frac{\gamma R}{1+|\log R|}
$$
supplies a point with $g\ge0$ and height between
$S/(1+\eta)$ and $S$, for a sufficiently small fixed
$\gamma>0$. Indeed $C S(1+|\log S|)<R/2$ with this choice
at small $R$. All planes of heights less than $R/2$ in
the free interval are removed. We get volume gain at least
$c S^{6.5}$ there.

For detail use [the box estimate](OPEN_BOTTOM.md#gain-at-a-scale-below-the-upper-crossing)
with its scale equal to $S/c_2$ and $c_3=c_2/(1+\eta)$.
The witness lies within $O(S)$ of the selected parameter.
The high tests are controlled by (13) there. Any low test
capable of rejecting the box is within $O(S)$ of its base
and has height $O(S)$, hence was removed. The two oblique
sides have heights at most $R$, so even a plane with zero
excess on one of them could interfere only within $C R$ in
the base, by (2) there with $B=O(S^2)$, $d=O(S^3)$.
Take the subinterval at least $K_1R$ from both centers
of the cuts with fixed sufficiently large $K_1$. The
actual sides are then harmless too. This verifies all
bounds independently of the shape of $F$. The gains are
disjoint for subintervals with horizontal separations of
at least $20R$ for all sufficiently small $U$.

## A nested choice of endpoints

Assume $|I|>300U$, since otherwise (1) already follows.
At scale $U$ every base in $I$ with room $12U$ on both
sides is a center. Take the interval between the first
and last such centers, including any other centers farther
out. At a general scale $R=2^{-j}U$ let $I_R$ be the
current closed interval with center endpoints. For the
next step take $I_{R/2}$ between the first and last centers
at scale $R/2$ **within $I_R$**. A single point or empty
interval ends the length argument. The process is finite
for each $F$ because $\min_F h>0$.

The difference $I_R\setminus I_{R/2}$ has at most two
intervals without centers at scale $R/2$. If
$|I_R|\le 2 K_1 R$ use this bound directly. Otherwise use
the two centers of $I_R$ to construct the comparison above.
After excluding $K_1 R$ at either end, pack subintervals
of length $20R$ with gaps $20R$ consecutively in the two
intervals. If their total number is $n$ then
$$
       |I_R\setminus I_{R/2}|\le C(n+1)R,\qquad
       c n\left(\frac{R}{1+|\log R|}\right)^{13/2}
                                      \le C R^{23/4}.
$$
The last inequality follows from the disjoint gains, the
two side costs and maximality. Thus the difference has
length at most $C' R^{1/4}(1+|\log R|)^{13/2}$. The sum
over $j\ge0$ is bounded by the same expression at $U$
times a constant, since
$\sum_{j\ge0}2^{-j/4}(1+j)^{13/2}<\infty$. Restoring the
outer margins proves (1), a contradiction as $U$ tends
to zero.

Only the limiting pair is required to be smooth. The
argument does not give that smoothness for an arbitrary
accumulation set. It also relies on the free slab setting.
The active gate and transfer problems are separate.

## Formal checks

[ObliqueCuts.lean](ObliqueCuts.lean) checks the projection
alternative by the intermediate value theorem on a connected
set. It also checks the compact minimization, the full interval
of test values in (2) and the choice between the two directions
from the three low points. [StripNumbers.lean](StripNumbers.lean)
checks the wall allocation, two estimates in the comparison
retaining the diagonal, the bounds obtained by combining the
two signs in (4), (5), and the powers in the final comparison.
The geometry, volume estimates and replacement of the trace
remain written proofs. Use [the combined verifier](README.md#verification).
