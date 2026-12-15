# Positive contact mass at two threshold points

Let $B$ be a relaxed maximizer and $B'$ an inclusion-minimal
compact connected subset of equal volume. Use the supports of $B$.
Use the notation of [the ordered edge results](ORDERED_EDGES.md),
including an unmarked switch $p$ of unit widths, a free low
point of row $i$, the one-sided approach in its full label $F$,
and the nonempty bounded interval $I$ of full tilts. Write $P$
for the other label. Use $X,Y,U$ in row $j$. Take either
ordering with its hypotheses there. In particular for
$Y(o)\le 1\le Y(b)$ without the other ordering we use the
[selection](SWITCH_SELECTION.md) and (8) of the ordered edge results.

**Theorem.** One can choose a [common contact law](FORCES.md)
with a positive atom on a transverse comparison of row $j$ at $p$,
between two points of $B'$
$$
           o=(1,1,z),\quad b=(0,1,w),\qquad z>w.                \tag{1}
$$
The endpoints are extreme along their respective threshold lines
in $B$. At each point there is an outward certificate as in
[the foreign tie result](EDGE_TIES.md) using at most three
**actual** active normals besides the inward transverse normal.
The partial height of row $j$ at $p$ is absent. In each certificate
some normal is an inner branch tied at a different rotation.
Each selected branch can be taken from a positive term in an
angular balance at its own pose. The law gives positive mass
to foreign ties at each of the two points. It need not give
positive mass to any one foreign rotation.

The comparison atom is obtained by allowing the rotation to
change independently on the two parts of the trace. This avoids
a cancellation in the angular balance at a switch.

## Two copies of an angular test

Use the original trace in the order
$$
                    Y(o)\ge1\ge Y(b)                           \tag{2}
$$
on the whole faces. In the reverse order when (2) fails take
$S'$ as in the selection and retain $S'\cap P$ and
$\overline{S'\setminus P}\cup\{p\}$ as the two copies.
In either case let $C_P,C_F$ denote these closed parts, using
the two label restrictions in the first case. They cover the
chosen continuum and both contain $p$. Their intersection consists
of switches. Neither mark can be a switch, since three unit widths
would bound the volume by one.

Use the usual [restricted contacts](END_PRESSURE.md#restricting-the-endpoints-while-keeping-the-old-supports)
on the two copies separately, with material endpoints in $B'$.
At their intersection add the full transverse test of row $j$
on $C_F$. It is already a full test on $C_P$. On $C_P$
row $i$ remains partial, even at an intersection. On $C_F$
retain the partial gate of row $j$ as well. There is one
restriction in the reverse order without (2). At $p$ on $C_F$
a height comparison of row $j$ may use only an end point $m$
at which $X$ is largest among $B\cap\{Y=0\}$.

These contact data have closed graph on the disjoint union of
the two compact copies. For the only restriction requiring a check,
in the reverse order the punctured $C_F$ locally has
$$
                x>0,\quad u=o(x),\quad v=O(u)                   \tag{3}
$$
by [the ratio estimate](ORDERED_EDGES.md#the-reverse-ordering).
The estimate extends to the punctured closure. Indeed on a
small ball $x\ge ku$ on the closure for every fixed large $k$
with the ball chosen accordingly. If $x=0$ there, then $u=v=0$
and the point is $p$. The height row is $Y-xX+o(x)$ up to an
additive constant uniformly on $B$, by
[the chart derivatives](WEAK_HEIGHTS.md#coordinates-and-the-usable-directions).
An old minimizing end point must therefore have every limit
among the stipulated maximizers of $X$.

We claim the [variation inequality](PRESSURE.md#a-local-alternative-for-every-volume-variation)
holds on these data, with a balance on just one copy. Otherwise
for a smooth material field $Z$ we have a real number
$c<(3V)^{-1}\int_B\operatorname{div}Z$ and continuous angular
fields on the two copies with
$$
        n\cdot(Z(a)-Z(b))+((a-b)\times n)\cdot L<c               \tag{4}
$$
at every retained contact, where $L$ is the field of that copy.
This is the same strict separation and partition of unity
argument on a disjoint union. Apply $Z-c\,\mathrm{id}$ to $B'$
as an infinitesimal displacement of size $r>0$ and apply the
two angular fields by right exponentials.

For each original intersection rotation join the two images
by exponentiating the straight interpolation of the fields,
with the same factor $r$. Use label $P$ on this interpolation.
The full comparison of row $j$ works by (4) at both ends
and linearity of the first derivative. For row $i$ a failure
of its gate would give a limiting transverse pair tight at
the original switch with the height test weakly failing.
Indeed the original transverse difference is at most one
for every pair. At the limit its outer witness is a true
support point, and both material endpoints belong to $B'$.
It is therefore an active transverse comparison on the $P$
copy and a full comparison on the $F$ copy. Again (4) at both
ends excludes failure. These checks include both endpoints
of the interpolation. In particular no comparison involving
the low inner face of row $i$ was added to $C_P$.

On the two copies themselves use the usual first-order argument.
Here is the extra check for failures tending to $p$ on $C_F$
in the reverse order without (2). At a hypothetical gate failure
use a deformed transverse extremizer and a deformed height
extremizer. In the original coordinates their preimages and the
tested material point are in $B'$. Pass to subsequences.

* If $x/r$ stays bounded, test the entire transverse difference
  from its value at $p$. A limiting tight pair is on the two
  transverse faces there. In units of $r$ the extra angular
  contribution from the original source is
  $(\lim x/r)(Y(o)-Y(b))\le0$ by (3) and the reverse order.
  The full comparison in (4) at $p$ gives strict decrease
  after scaling.
* If $x/r\to\infty$, use a branch originally satisfied against
  all of $B$. A failing transverse comparison leads to (4)
  as usual. For a height comparison tending to equality,
  the preimage $m_r$ of the deformed end extremizer satisfies
  $J(m_r)\le\min_B J+O(r)$, because the original height
  test held against $B$ and the new one fails. Here $J$ is
  the old height form at the source. Since $r=o(x)$, (3)
  forces exactly the required extremality of $X$ in the
  limit. This comparison also contradicts (4).

The deformed trace with the interpolations is compact and
connected by projection to the original continuum with connected
fibers. The material is connected and its volume has strictly
positive first variation, a contradiction. This proves the
claim. The [common law argument](FORCES.md#a-common-probability-on-balanced-packets)
now gives a probability on balanced packets and its weighted
single-contact law $\lambda$ for the two copies. Forgetting
the copies gives ordinary packets, since each added full test
is at a switch. The same vector identity and
[end estimate](END_PRESSURE.md#localizing-the-vector-identity)
apply, with both endpoints in $B'$.

## Angular balance on the full copy

Consider just the packets at $p$ on $C_F$. The derivative in
$x$ of a row $i$ comparison is zero. On the other row the
transverse and height derivatives are respectively
$$
                    Y(o)-Y(b),\qquad X(m).
$$
The latter uses $X(b)=0$ at any active height comparison.
In order (2) both are nonnegative, hence all positive terms
of these packets have derivative zero. Height terms are then
confined to the line $Y(m)=X(m)=0$, of zero endpoint mass by
the end estimate. In the other case the restriction on $m$
already confines the end points to a line, also of zero mass.
With all height terms gone, all transverse derivatives of
row $j$ have one weak sign and must vanish almost surely.
Thus on this copy at $p$ all positive row $j$ terms, up to
a null set of packets, are transverse with both heights one.

Take $c_0\in I$ and test in the direction
$(du,dv,dx)=(1,c_0,0)$. The row $i$ derivatives are nonpositive.
They are uniformly strictly negative on a disk of positive
area inside the [free sector](WEAK_HEIGHTS.md#coordinates-and-the-usable-directions)
on the inner low face of row $i$. Compare to the original
free point in the definition of $I$. Each point of that disk
has an inward thickening in $B$, so it is also present in
$B'$. The vector identity gives positive endpoint mass there.
Only full row $i$ on $C_F$ at $p$ can carry it, by strictness
at all other rotations and the low alternative on $C_P$.
Consequently, integrating angular balance over these packets
gives
$$
             \int_{p,C_F,\,j\ \mathrm{transverse}} (z-w)
                          \,d\lambda>0 .                        \tag{5}
$$
Here $z,w$ refer to the two $U$ coordinates of the comparison.
The estimate even bounds the integral below by the area of
the disk times its uniform derivative margin divided by $3V$.

## From mass to actual certificates

Let $\eta$ be the sum of the endpoint laws of $\lambda$, with
their inward normals retained as marks. The resultant on the
two threshold lines vanishes as a vector measure. In fact the
left side of the [vector identity](FORCES.md#surface-area-and-force-transmission)
is the derivative of a bounded function and does not charge
these lines. Directly, multiply any smooth field by smooth
cutoffs equal to one on the bounded line segments and supported
in their $2\delta$ neighborhoods, with gradient $O(1/\delta)$.
The divergence integral is $O(\delta)$ and bounded convergence
applies on the right.

Disintegrate $\eta$ over the endpoint in material space. These
are finite Borel measures on compact metric spaces. At almost
every sampled endpoint on the lines the conditional mean inward
normal is zero. When the endpoint is drawn from the positive
part $z>w$ in (5), its conditional distribution gives positive
mass to the corresponding inward transverse normal at $p$,
almost surely. This follows by conditioning the indicator of
that marked event. No height test of row $j$ at $p$ contributes
by the previous step. The other partial height at $p$ cannot
be tight there by the [length bound](SHORT_TUBE.md).

Remove that positive transverse contribution. Its negative
is a positive multiple of the mean of the remaining normals.
The latter mean lies in the convex hull of the actual sampled
set after deleting any null set. In finite dimension this
follows by taking the relative interior of the closed convex
hull, or restricting to a supporting hyperplane containing the
mean, which must carry the whole law, and inducting on dimension.
Thus we may keep only branches occurring with positive weight
in a packet, and the conic form of Carathéodory's theorem
retains at most three normals. This gives the asserted
certificate without any limit normal.

The [weak witness theorem](WIDE_GATE.md) now forces the endpoint
to be extreme along its threshold line. Each line has at most
two such points, so (5) gives a positive atom on some pair (1).
If the conditional mass of foreign ties were zero there, the
certificate could be made entirely of locally compulsory tests.
Together with the inward transverse normal this contradicts
[the rank and terminal segment argument](EDGE_TIES.md#consequences-of-a-certificate-at-one-point).
This proves the theorem at both ends of the same pair.
