# The area that can pay for a displacement at a switch

Let $B,S,p$ be a relaxed maximizer, its compact connected marked
rotation trace and an unmarked switch on it, with both transverse
widths one. Include every available label. Use the two
[material charts](TILTED_ROWS.md#statement-and-coordinates)
$$
 (X_1,Y_1,Z_1)=(x,y,z),\qquad
 (X_2,Y_2,Z_2)=(1-z,H-y,x).
$$
At $p$ all three coordinates start at zero, the transverse ranges
have length one and $H\ge V>1$. In a row write $I,O$ for the material
faces at $X=0,1$ and call the label imposing both walls the full
label of that row. The other label imposes its partial gate.
A free point on either face lies strictly between the end planes
and the other transverse planes, with a strict alternative in every
normalized clause from any other rotation, including the marks and
unconditional bounds. Omit $Y=1$ from the free sets.

Choose a [minimal connected compact subset](LINE_DIRECTIONS.md#removing-a-terminal-segment)
$B'\subset B$ of volume $V$. Keep all the supports of $B$. In row
$j$ let $E_j=\{m\in B':Y_j(m)=0\}$. Define $T_j$ to consist of the
limits $b$ of sequences $b_n\in B'$ with $Y_j(b_n)\to1$ for which
some rotations tending to $p$ in the partial label of row $j$ have
$$
            N_{j,n}(o_n-b_n)>1\qquad(o_n\in B).
$$
Here $N_{j,n}$ is the unit transverse form increasing toward the
outer wall. Thus $T_j$ is a compact subset of $X_j=0,Y_j=1$ by
diagonal selection and the full width at $p$. It can be empty.
An equality in the transverse test alone does not put a point in
this set.

## Two inequalities

Take **any** triple $(s,d_1,d_2)$ of real numbers satisfying
$$
 L_i=d_i Y_i+s Z_i,\qquad
 h_i=\max_{O_i} L_i\le\min_{I_i} L_i=l_i\quad(i=1,2).           \tag{1}
$$
In particular a tangent of actual switches satisfies (1), but we
only use these inequalities. For each row set $\nu_1=-1$, $\nu_2=1$,
$i=3-j$, and define the nonnegative Lipschitz function
$$
 C_j(X,Z)=\max\left(\{0\}\cup
    \{d_j X+\nu_j d_i(Z_j(b)-Z): b\in T_j\}\right).
$$
Write $P_j=\int_{E_j} C_j\,dA$, with planar Lebesgue area in the
transverse plane. Both integrals use the actual material on the ends.

**One label.** In either order $i,j$ we have
$$
     \int_{I_i^{\rm free}\cap\{Y_i<1\}}(L_i-h_i)\,dA
                             \ \le\ P_j.                       \tag{2}
$$
Only the end of the other row appears. In particular $P_j=0$
when either $T_j$ is empty or $E_j$ has area zero.

**Both labels.** For any $c_i\in[h_i,l_i]$ we have
$$
 \sum_i\left(\int_{I_i^{\rm free}}(L_i-c_i)\,dA
          + \int_{O_i^{\rm free}}(c_i-L_i)\,dA\right)
                           \ \le\ P_1+P_2 .                    \tag{3}
$$
No direction condition on either threshold or on the transverse
faces is needed. There is no assumption on the signs of height
differences. All free sets are Borel by exhausting the other
rotations by compact sets away from $p$.

## The change of rotations

Use the local chart of unnormalized rows
$(1,c,t),(-v,a,1)$ where $v=t+ac$. Normalize both and take the
middle row as the third crossed with the first. Use independent
coordinates $(t,c,a)$. Add $\delta\chi(s,d_1,d_2)$, where
$\chi$ is a continuous scalar cutoff between zero and one, equal
to one near $p$ and supported inside a small chart ball of radius
$\rho$ missing the marks. The notation means multiplication of
the fixed vector by $\delta\chi$. Take $\rho$ tending to zero,
and $\delta>0$ sufficiently small for each fixed $\rho$.
Differences in the transverse forms have derivatives at $p$
given by the differences in $L_i$. Let $J_j$ denote the unit
height form increasing from the low end of row $j$. Its derivative
up to an additive constant is
$$
                -d_j X_j+\nu_j d_i Z_j.                         \tag{4}
$$
Indeed the original middle row has derivative $(-d_1,0,-d_2)$.
In the second chart the height changes sign and $Z_2=x$.
All Taylor bounds below are uniform on the compact body. We write
$o(\delta)$ for errors with ratio to $\delta$ tending to zero in
this choice of scales.

For (3) change the entire trace. For (2) change just the full
label $F$ of row $i$, keeping the other copy fixed. At all original
switches include the interpolation with coefficients
$\lambda\delta\chi$ for $0\le\lambda\le1$, using just the fixed
label on the interpolation. The far endpoint belongs also to the
changed copy. This gives a compact connected system. A separation
would give a separation of the original trace by taking projections
of the two closed parts, since all the images over each old rotation
are joined. The same argument works after attaching the physical
translation intervals at the joins. Alternatively the new rotation
sets have a compact labeled cover, with both tests valid at any
intersection, to the error stated below.

A transverse difference initially at most one is at most
$1+o(\delta)$ after this change. In a contrary sequence its limiting
material pair would be in $O_i\times I_i$ or $O_j\times I_j$,
where (1) forbids a positive derivative. In particular both
transverse tests hold to this accuracy along all interpolations on
the old body. For (3) we will also use the separate planes with
the old outer support increased by $\delta\chi c_i$ and the
inner bound increased by the same amount. On old points initially
satisfying the respective inequality these planes have at most
$o(\delta)$ error, by the same argument with one point. The
initial full supports use a pair of planes at distance one, also
when the width is smaller.

## An end cut with variable depth

For each changed partial row $j$ (only the row $j$ in (2)) impose
on $m\in B'$ the following conditions for **all original** rotations
$R$ of that partial label within the closed ball:
$$
          J_{j,R}(m)\ge \min_B J_{j,R}
                         +\delta C_j(X_j(m),Z_j(m)).             \tag{5}
$$
The old minimum is used before any change of frame. The fixed
copy in (2) needs no cut. The conditions are closed.

On the surviving old material the changed gates hold to
$o(\delta)$. For a failure larger than $\epsilon\delta$ the
transverse difference must have been strictly above one originally.
The old height alternative held against every point of $B$.
Along a sequence of failures at points $b'$ against height
witnesses $m$, the height difference must tend to one, so
$Y_j(b')\to1$, $Y_j(m)\to0$ by the old minimum. Every limit of
$b'$ belongs to $T_j$. The old height difference is at most
$1-\delta C_j(X_j(m),Z_j(m))$ by (5). Its increase is at most
$\delta C_j(X_j(m),Z_j(m))+o(\delta)$ by (4), the definition
of $C_j$ and $0\le\chi\le1$. This contradicts the failure.
The check also works with prescribed transverse planes in (3):
a point failing the new plane beyond the error had failed the
old inner plane.

The volume removed by (5) is at most $\delta P_j+o(\delta)$.
On a line of fixed $X_j,Z_j$ every form in (5) increases at
rate $1-O(\rho^2)$ with $Y_j$. All old points were above the
old bounds, so the total length lost is at most
$\delta C_j/(1-O(\rho^2))$, even for disconnected sections.
Indeed this shift moves every old point above all the new bounds
on the line. Any limit of lost points lies on $E_j$ by compactness.
Thus the projections of the lost sets eventually lie in any fixed
open neighborhood of the projection of $E_j$. Integrating and
shrinking the neighborhood proves the estimate.

The survivors form a connected compact set for small parameters.
Here are details for the tilted, variable-depth cut. Use the
[end directions](END_PRESSURE.md#directions-on-the-end-plane)
on $E_j$, including strict increase of $Y_j$. With a finite cover
and a partition of unity obtain a continuous bounded field on
$B'$ improving all locally active old inequalities on the end
neighborhood, uniformly on a smaller neighborhood. Taper it to
zero away from the end. It can be supported away from any fixed
compact free patches being used below. The two ends have disjoint
neighborhoods. Before tapering, every direction used in the cover
increases $Y_j$ at a uniform positive rate and so improves all
left sides minus right sides of (5): the tilt error is $O(\rho)$
and the Lipschitz error is $O(\delta)$. Tapering preserves this
monotonicity. Old points travel along straight segments in the
field evaluated at their starting points. For a common sufficiently
small fixed time the segments stay in the old material, by the
[local epigraph argument](MOVING_SLABS.md#local-changes-preserve-the-material-component).
Indeed the strict local directions give an open feasible side.
These attached neighborhoods belong to $B$ by maximality, and
their closures to $B'$ by equality of volumes. The field is zero
off these neighborhoods. At the fixed time the entire image
satisfies (5), since all possible losses approach the ends and
the displacement there has a uniform positive height component.
On the way each survivor stays above its own end cuts and far
from any opposite cut. The image is connected, and each survivor
joins it in the retained set. Empty ends require no field.

## Adding the free patches

Take compact subsets of the displayed free faces separated from
their edges and the thresholds, and choose continuous nonnegative
thickness coefficients strictly below the corresponding integrands
where we add material. It suffices to use integrands bounded below
by a fixed positive constant there and subtract a smaller positive
constant. Every such patch lies in $B'$: each of its points has
a small inward thickening with interior feasible for the old
tests. For the nearby rotations this follows by the strictly
inward transverse derivative and the strict alternative on low
partial contacts. Away from $p$ use freeness and compactness.
Maximality puts the thickening in $B$ and closedness puts its
base in $B'$.

Attach the outward normal segments of length $\delta$ times
the chosen coefficients. Their bases survive (5). The finitely
many patches can be taken disjoint with a positive separation.
On a fixed compact family of rotations outside $\chi=1$ freeness
protects the addition by taking $\delta$ small enough for each
$\rho$. More precisely use the complement of an open neighborhood
of $p$ on which $\chi=1$. Near $p$ all other transverse inequalities
and both height extremes have uniform slack on these patches.
At a low inner point a partial clause can always use height.

For (2) the new full difference against any original outer
point improves at unit cutoff by at least $\delta(L_i-h_i)$
to $o(\delta)$ before the addition. This follows by taking
limits of near-tight outer witnesses. New points are away from
the outer face and cannot supply an adverse outer witness.
The stationary partial copy and the interpolations use the low
alternative there. For (3) the two prescribed transverse planes
give exactly the improvements $\delta(L_i-c_i)$ and
$\delta(c_i-L_i)$ to $o(\delta)$. This checks additions at
both ends of one width without counting the available improvement
twice. In both cases new points stay strictly inside the local
height extremes, and the surviving or added points still satisfy
all required pair and triple tests to $o(\delta)$.

The competitor is connected and compact. Its diameter has the
strict margin from the [distant bound](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
A homothety of factor $1/(1+o(\delta))$ using nonnegative error
removes the residual violations and costs $o(\delta)$ in volume.
The two support placements give a relaxed passage. The
[relaxed maximum](../../../results/orourke-3d-sofa/upper/REMOTE_LIMIT.md)
bounds the added volume by the cut costs to first order. Divide
by $\delta$, exhaust the free sets using inner regularity and let
the subtracted constants tend to zero. This proves (2) and (3).

## A sign test in the one-sided case

Suppose a row $i$ has a free low point and the distinct full
approaches are confined to an open semicircle of limiting
directions in its two row coordinates. The
[sector](FREE_SECTOR.md#a-one-sided-approach-would-give-a-disk-on-the-low-face)
supplies a free low disk of positive area. Every nonconstant $L_i$
in (1) has strictly positive integral in (2), since its equality
line has area zero. Thus for **every** such triple there must be
a positive-area set of points $m$ on $E_j$ with
$$
       d_j X_j(m)+\nu_j d_i(Z_j(b)-Z_j(m))>0
                            \quad\text{for some }b\in T_j .    \tag{6}
$$
One may use the same extremal $b$ throughout. If $d_i=0$ then
$d_j>0$ is necessary. If $d_j\le0$ and $d_i\ne0$, the end must
extend strictly beyond the threshold in the indicated transverse
direction.

In particular consider [the one-sided switch](SWITCH_SECTION.md)
with free low points in both rows and strict high straddling.
For the common sign $s=\sigma$ let $D_i$ be the nonempty compact
interval of $d_i$ satisfying (1) in row $i$. If $0\in D_i$ then
$\min D_j>0$. In particular both intervals cannot contain zero.
In original coordinates with $G(x,z)=d_1x+d_2z$, (6) requires
a positive-area part of the bottom with $G(m)>\min_{T_1}G$
and a positive-area part of the top with $G(m)<\max_{T_2}G$.
This holds for every pair in $D_1\times D_2$. It does not yet
exclude all end and threshold configurations.
