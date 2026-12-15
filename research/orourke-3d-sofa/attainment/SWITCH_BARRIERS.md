# Replacing a band component by component

Work on the whole [marked component](COMPONENT_TRACE.md) $S_0$ of
a relaxed maximizer $B$. Assume that in each label only finitely
many components have diameter at least any given positive number,
and that no finite chain of connected sets in the labels joins the
marks. Take $p,F,P,S'$ from [the selection theorem](SWITCH_SELECTION.md).
At $p$ both transverse widths are one by
[the transfer contacts](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#contacts-on-opposite-faces).
The point is unmarked since a mark there would put the body in a
unit cube.

Use the [row notation and first-order tests](SWITCH_SECTION.md).
Let $i$ be the row that is full in $F$, and $j$ the row that is
partial there. Suppose that

* in **each** row the differences $Y(o)-Y(b)$, for outer contacts
  $o$ and strictly high inner contacts $b$, have both strict signs,
* in row $i$ there is a [free low point](FREE_SECTOR.md) relative
  to $S_0$, and
* all of $S_0$ sufficiently near $p$, except $p$, has one slope
  sign $\sigma$.

Put $u=\sigma s_i$, $w=k_i$, $x=k_j$. The last variable is a tilt,
not a material coordinate. The high pairs give $|w|+|x|\le C u$
on $S_0$ locally, and $s_j=\sigma u+O(u^2)$. Define
$$
 D_l=\{d:\ d(Y(o)-Y(b))+\sigma(Z(o)-Z(b))\le0
                     \text{ for all }(o,b)\in O_l\times I_l\}.
$$
These are nonempty compact intervals by the approaching switches
and the strict signs. The limit set of $w/u$ on the punctured
$F$ near $p$ is a nonempty compact subset of $D_i$.

**Theorem.** This limit set contains at least two distinct points.
In particular a singleton $D_i$ is impossible. The result needs no
area or regularity assumption at either height threshold or end.

## Replacement rule

Suppose to the contrary that $w=Ku+o(u)$ uniformly on this part
of $F$. Fix $d\in D_j$. In a small closed chart ball missing the
marks take
$$
             L_r=S'\cap F\cap\{0\le u\le r\},
       \qquad G_r=L_r\cap\{u=r\}.
$$
The ball boundary on $S_0$ has $u$ bounded away from zero, so it
creates no extra edge for small $r>0$. Retain $S'\cap P$ and all
of $S'\cap F$ outside the relatively open local band $u<r$.
The intersection of the retained set with $L_r$ is precisely
$G_r\cup(L_r\cap P)$.

For every component $C$ of $L_r$ use the following joins in the
coordinates $(u,w,x)$. Write $z_r=(r,rK,rd)$.

1. Join every two points of $C\cap G_r$ by their segment in $F$.
2. If $C$ contains a switch, join each point of $C\cap G_r$ to
   $z_r$ by a segment in $F$. Join each switch of $C$ to $p$,
   and $p$ to $z_r$, by radial segments in $P$.

Here the labels on new segments specify which tests we will check,
allowing an excess $o(r)$. The two sets of segments are compact
unions. Indeed the relation of belonging to the same component of
a compact metric space is closed, by taking a Hausdorff limit of
the components along a convergent sequence of pairs. The condition
that a component meets the closed switch set is also closed, by
projection. All segment parameters range over a compact interval.

Every $C$ meets the retained set, since otherwise a relatively
clopen part of $L_r$ containing $C$ and missing that intersection
would separate $S'$. The joins for $C$ together with its retained
points form a nonempty connected set $N_C$, including when only
a single point is retained. The relation $q\in L_r,\ y\in N_{C(q)}$
is closed by the same compactness argument. A separation of the
modified trace assigns each $N_C$ to one side. Projecting the
closed relation restricted to each side gives two disjoint closed
parts of $L_r$. Together with the two parts on the retained set
these would separate $S'$. Both sides would occur since every
added point is joined to a retained point. Thus the modified
trace is compact, connected and marked.

## A failure on a segment

We claim that the partial test of row $j$ on the segments in $F$
holds on $B$ up to a uniform $o(r)$. Otherwise for some fixed
$\epsilon>0$ and $r\downarrow0$ take a segment and a point on it
with the two excesses
$$
       N_j(o'-b')-1\ge\epsilon r,\qquad
       J_j(b'-m')-1\ge\epsilon r                                  \tag{1}
$$
for $o',b',m'\in B$. Here $N_j$ and $J_j$ denote the normalized
transverse and height forms of row $j$. At a possible endpoint
$z_r$ the transverse test holds up to $o(r)$, by the full
first-order inequalities. At every other endpoint one of the
two alternatives holds exactly. Because each excess interpolates
with error $O(r^2)$, one endpoint must fail the transverse test
by at least $\epsilon r-O(r^2)$, and the other must fail the height
test by at least this much. Only an actual boundary point can be
the first endpoint.

Pass to material limits $o,b,m$. In row $j$ they have
$X(o)=1,\ X(b)=0,\ Y(b)=1,\ Y(m)=0$. Indeed at the transversely
failing endpoint the height test holds against **every** point,
so $Y(b)\le1$. The second excess forces equality and $Y(m)=0$.
Both endpoints have $w=rK+o(r)$. The linear coefficient of $x$
in the height difference tends to $\beta=X(m)\ge0$. Thus $\beta>0$
and the height-failing endpoint is the one with larger $x$.
Call the endpoints $q_1,q_2$ in order of increasing $x$.
The transverse coefficient tends to $Y(o)-1$, so $a=1-Y(o)>0$.
In particular $q_1\in S'\setminus P$, since row $j$ fails its
full test there.

Use $\nu=-1$ for $j=1$ and $\nu=1$ for $j=2$. Define
$$
 A=\sigma(Z(o)-Z(b))/a,\qquad
 D=-\nu K(Z(b)-Z(m))/\beta,
$$
$$
 Q_r=1-X(o')+X(b')\ge0,\qquad B_r=Y(b')-Y(m')-1,
 \qquad T(u)=Au-Q_r/a,\qquad H(u)=Du-B_r/\beta.
$$
Throughout $L_r$, and on the segment in (1), the excesses in (1)
are respectively
$$
          a(T(u)-x)+o(r),\qquad \beta(x-H(u))+o(r).                \tag{2}
$$
This follows by differentiating the two forms, using
$w=Ku+o(u)$ at old poses and $w=Kr+o(r)$ on the segment.
Replacing the coefficients by their limits costs $o(r)$ uniformly.
The constants $Q_r,B_r$ retain the actual material offsets.
At $u=r$ equation (1) gives $T(r)-H(r)\ge c r$ for some $c>0$.
At $q_1$ one has $x\le H(r)+o(r)$, and at $q_2$ one has
$x\ge T(r)-o(r)$.

## Two separating tests

If $A>D$, use the **fixed limiting triple** $o,b,m$.
The offsets are now zero and the errors in (2) are $o(u)$ on
the punctured $F$ of $S_0$. No sufficiently near point there
can have $x/u=(A+D)/2$, since both excesses would be positive.
At $q_1$ the transverse excess for this fixed triple is at least
$\epsilon r-o(r)$ by $Q_r\ge0$ and the endpoint failure. Its
height test must hold, so $x/u\le D+o(1)$ there. At every
sufficiently near switch $x/u\ge A-o(1)$ by the full test.
By [selection](SWITCH_SELECTION.md) the $F$-component of $q_1$
is contained in this punctured neighborhood for small $r$ and
contains a switch. Its connected image under $x/u$ cannot miss
the separating value.

If $A\le D$, use the **actual moving triple**. The difference
$T(u)-H(u)$ is at least $cr$ throughout $0\le u\le r$.
By (2) no point of $L_r$ can have
$x=(T(u)+H(u))/2$. The point $q_1$ is below this graph.
For a join of type 1, $q_2$ lies above the graph in the same
component $C$. For a join of type 2, $C$ contains a switch, and
at any such switch the full transverse inequality forces
$x\ge T(u)-o(r)$, also above the graph. Both cases contradict
connectedness. This proves the uniform claim, including $A=D$.

The use of different joins for different components matters.
A component returning to the same level without meeting a switch
only needs its own boundary points joined to each other. It need
not be joined to any full direction at that level.

## Volume comparison

Use [the disk construction](SWITCH_SECTION.md#the-material-to-be-gained)
at the free low point of row $i$, with all strictness away from $p$
checked on $S_0$. Add a slab of thickness $\gamma' r$ on a fixed
disk of positive area, with $\gamma'>0$ sufficiently small. The
retained tests hold on the enlarged body. For the new $F$ segments,
row $i$ is full to $o(r)$ on old material by $w=Kr+o(r)$ and
$K\in D_i$. The disk has inner slack proportional to $r$ relative
to the old low point, which pays for the added thickness. In row
$j$ the added material lies strictly between the transverse faces
and away from the height extremes. It cannot give a new failure.
On the radial segments in $P$ both widths on the old body are at
most $1+o(r)$ by interpolation to $p$ or by $K\in D_i,d\in D_j$.
The new points use the strict low alternative of row $i$ there.
At $z_r$ both tests are available.

Thus a single nonnegative error $e_r=o(r)$ suffices. The enlarged
body is compact and connected and its volume is $V+c_0 r$ with
$c_0>0$. Its dilation by $1/(1+e_r)$ has a connected marked
[normalized trace](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
and volume greater than $V$ for small $r$, impossible.
This contradiction proves the theorem. The comparison does not
produce a passage by scaling the maximizer.
