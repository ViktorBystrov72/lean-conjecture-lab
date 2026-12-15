# A cut with no bound on the positive tilt of the partial row

Use the [selection theorem](SWITCH_SELECTION.md) on the
[whole marked component](COMPONENT_TRACE.md) of a relaxed
maximizer. Thus the two labels have only finitely many components
of diameter at least any fixed positive number, there is no finite
chain of connected label pieces between the marks, and the theorem
gives $p,F,P,S'$. Let $i$ be full in $F$ and $j$ partial in $F$.
Use the [row charts](TILTED_ROWS.md#statement-and-coordinates)
and take all tests of $S_0$ for the definition of freeness.

**Reduction.** Assume the following three conditions.

1. In each row there are both strict signs among
   $Y(o)-Y(b)$ for $o$ on the outer face and $b$ on the **whole**
   inner face.
2. Row $i$ has a [free low point](FREE_SECTOR.md).
3. Near $p$ in $S_0$, the distinct points of $F$ have just one
   sign $\sigma$ of $s_i$.

Then the end $E=\{Y_j=0\}\cap B$ has positive area. There is a
point with $X_j=0,Y_j=1$ and there is an outer point of row $j$
strictly below height one. Moreover at least one of the following
holds.

* There is **no** point with $X_j=0,Y_j>1$, and the ratios
  $k_j/(\sigma s_i)$ are unbounded below as $F$ approaches $p$.
* The two lower contacts of the [normal certificate theorem](THRESHOLD_NORMALS.md)
  and the upper contact of the [profile theorem](THRESHOLD_PROFILES.md)
  exist, with the full-direction and end inequalities of
  [the interval argument](SWITCH_FIBERS.md). In particular the
  [two gate tests](THRESHOLD_GATE.md) and [second calculation](PAIRED_GATE.md)
  apply.

There is no hypothesis on the slope sign on $P\setminus F$,
on the heights of the strictly high contacts of row $i$, or
on the area or freedom of any outer face.

## What the whole faces control

Put $u=\sigma s_i$, $w=k_i$, $x=k_j$, with $p$ the origin.
In row $j$ write $X,Y,Z$ and $U=\sigma Z+(1-\sigma)/2$.
Use $D_i,D_j$ as in [the band argument](SWITCH_BARRIERS.md).
For every full row its two fixed differences of opposite height
signs give $|k_l|\le C|s_l|$ by the normalized width test, after
absorbing $k_l^2/2$. Thus $|w|\le Cu$ on $F$ and $|x|\le C'u$
at switches, by $s_j=\sigma u\pm wx$. Both $D_l$ are nonempty
compact intervals, by the switches approaching $p$. All limits
of $w/u$ on $F$ lie in $D_i$, and all switch limits of $x/u$
lie in $D_j$. The transverse and height differences in row $j$
have first variations
$$
  (U(o)-U(b))\,du+(Y(o)-Y(b))\,dx,\qquad
  (X(m)-X(b))\,dx+\sigma\nu_j (U(b)-U(m))\,dw                 \tag{1}
$$
at $p$, where $\nu_1=-1,\nu_2=1$. Here the height difference
is taken between $b$ and $m$. In particular, given **any** old
points tending to $p$, increments of size $O(r)$ have error
$o(r)$ in (1). This estimate does not assert that the starting
values have linear expansions with that error.

At any other nearby $F$ point the full row $i$ differs from its
row at $p$, by freeness. Thus $u>0$ and the minimum of $u$ on
the $F$ part of a small chart sphere is positive if that part
is nonempty. The local band $0\le u\le r$ in $F$ shrinks
uniformly to $p$, even when $|x|/u$ is unbounded. The free
[disk and its thickening](SWITCH_SECTION.md#the-material-to-be-gained)
in row $i$ still exist. Only the full row bound $|w|\le Cu$ is
needed for that sector. On $P$ the low alternative is uniformly
strict near the disk, regardless of its slope sign. An inserted
$F$ pose with $u\ge c r$, $w/u$ in or tending to $D_i$, and
$x=o(1)$ admits the same linear thickness for small fixed $c>0$.
Indeed row $i$ depends just on $u,w$ and its limiting full test
improves on the disk by a uniform positive multiple of $u$.
All the other relevant tests at the disk have uniform room.
For such poses below we use $u=O(r)$.

## The end and the threshold

Choose $K\in D_i,d\in D_j$. Replace the compact local band in
$S'\cap F$ by its continuous image
$$
    (u,w,x)\longmapsto (r,w+K(r-u),x+d(r-u)).                   \tag{2}
$$
Keep $S'\cap P$ and the rest of $S'\cap F$ including the rim.
Join each switch in the band to its image by a segment in $P$.
The rim is fixed. The graph with these connected fibers is compact
and projects onto $S'$, so its image is connected. In forming a
fiber include the original point only on retained parts. All
switches involved have size $O(r)$ and both full tests hold on
their joins to $o(r)$, by interpolation and the full directions.
The same bound for the full row of (2) follows by convexity of
$D_i$ and the first-order inequalities.

Whenever the old partial transverse test held at a material
point it still holds to $o(r)$, by (1) and $d\in D_j$. Indeed
a violating sequence must limit to an outer and an inner contact.
For a new gate failure of order $r$ the old height alternative
must therefore have held, and the limiting inner and height
witnesses satisfy
$$
                  X(b)=0,\quad Y(b)=1,\quad Y(m)=0.              \tag{3}
$$
If no such $b$ exists this is already impossible. If $E$ has
area zero, restrict to minimal material of the original volume
and make an end cut of depth $C_0 r$ as in
[the one-label comparison](SWITCH_SECTION.md#the-excess-that-must-occur).
Here one needs to raise the minimum of the **old** height form
at each source of (2), even if $|x|\gg r$. For this use the
simultaneous cuts of [the end variation](END_VARIATION.md#an-end-cut-with-variable-depth)
with constant depth. Explicitly impose
$$
                  J_q(m)\ge \min_B J_q+C_0r
$$
for every old band point $q$, where $J_q$ is the height form
of row $j$. The loss is $o(r)$. Each axial line loses at most
$2C_0r$ since all the forms increase along it at rate at least
$1/2$, and the projections of the cut material approach the
projection of the null end. The [inward directions](END_PRESSURE.md#directions-on-the-end-plane)
there preserve connectedness exactly as in the end variation,
since the cutting forms converge uniformly in direction to $Y$.
The disk is away from these cuts. The change of height differences
in (2) is $O(r)$ by (1), so large fixed $C_0$ suffices.

In either case attach the disk slab, keeping the original supports
in all the estimates before taking actual extrema. A common
$o(r)$ error removed by scaling loses $o(r)$ in volume against a
fixed positive multiple of $r$ gained. This contradicts maximality
and proves (3) for some $b$ as well as positive end area.
In particular
$$
               M_0=\max_E X>0 .
$$
The [restricted height overlap](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#contacts-on-opposite-faces)
also gives $\max_O Y\ge1$.

## Large positive tilts

Suppose $x/u\to+\infty$ along a sequence in $F$ tending to
$p$. If some $o\in O$ has $Y(o)>1$, use (3) for $b$ and take
$m$ with $X(m)=M_0$. Dividing the two excesses by $x$ gives
positive limits $Y(o)-1$ and $M_0$, impossible. Hence
$$
                             \max_O Y=1.                         \tag{4}
$$
Write $\theta=\sigma\nu_j$. Fix $D>0$ with
$D M_0/2>|K|+1$. Choose $L$ sufficiently large, in particular
$L-D>d$ and $L$ larger than the absolute switch ratio bound.
On the part $0\le u\le r,\ x\ge Lr$ of the old band replace
(2) by
$$
     (r,w+K(r-u),x-D(r-u)).                                    \tag{5}
$$
Its partial gate holds to $o(r)$ for a fixed sufficiently large
$L$. To see this, take a contrary sequence with both new excesses
at least $\epsilon r$. Use a new outer maximizer and a new height
minimizer. Then $X(b)\to0$ and the limiting $Y(b)\ge1$.
If the limiting $Y(o)-Y(b)<0$, the new transverse test cannot
fail when $x/r\to\infty$, by dividing by $x$. For bounded $x/r$
use the new ratio $\xi\ge L-D>d$ and
$$
           U(o)-U(b)+\xi(Y(o)-Y(b))\le0
$$
at the limit, by $d\in D_j$ and (4). The initial transverse
excess at $p$ is nonpositive. The only case left has
$Y(o)=Y(b)=1$, whence $U(o)-U(b)\le0$. By (1) the transverse
test already failed at the source of (5). Thus the old height
test held against every point.

For every limit of the selected minimizing witnesses $m$ one
has $m\in E$ and $X(m)\ge M_0/2$ if $L$ is large enough.
Indeed compare the new form with its value at a point of $E$
with $X=M_0$. Its coefficients, up to a constant, give
$Y-x'X+\theta w'U+O((x')^2+r^2)$ with
$x'\ge(L-D)r$, $|w'|\le(C+|K|)r$. Drop the nonnegative $Y(m)$
and divide by $x'$. The limiting deficit below $M_0$ is at most
$(C+|K|)/(L-D)$. Now (1) bounds the increase of the height
difference by
$$
          (r-u)(-D X(m)+\theta K(U(b)-U(m)))+o(r)\le o(r),
$$
a contradiction.

On the seam $x=Lr$ the images have ratios $\xi\in[L-D,L]$.
Join all of them to $z_r=(r,rK,rd)$ by segments with first
coordinate $r$. Along these segments $w/r$ approaches $D_i$
uniformly. Every pair with $Y(b)\ge1$ at a limiting transverse
contact satisfies the last transverse comparison, now with
$\xi\ge d$. Hence the gate holds to $o(r)$ there too.
If positive ratios are bounded near $p$, choose $L$ larger
than their bound and omit (5).

## Why an outer point must be low

First suppose negative ratios are unbounded and that some inner
point is strictly high. Testing each fixed strictly high pair
along $x/u\to-\infty$ gives $Y(o)\ge Y(b)$ for every such
pair. In particular $\min_O Y>1$. In this case one can also
treat $x\le-Lr$ by (2) itself. A new failure of order $r$ must
limit to (3), with $Y(o)>1$. For $x/r\to-\infty$ this precludes
transverse failure by division by $|x|$. For bounded $x/r$ the
new ratio is below $d$ and the limiting transverse test holds
by $d\in D_j$. Join the seam images to $z_r$ as above, now
using $\xi\le d$ and $Y(o)\ge Y(b)$ for all inner contacts
at or above the threshold.

Suppose now there is no low outer point. By the strict negative
sign in condition 1 there is a strictly high inner point. Thus
both tails have been dealt with, omitting either with bounded
ratio by enlarging $L$. On the central part $|x|\le Lr$ join
every old point on $u=r$ to $z_r$, first by changing $x$ to
$rd$ at fixed $w$, then by changing $w$. The first segment
satisfies the partial gate to $o(r)$. Indeed a failure in both
alternatives by $\epsilon r$ requires the actual starting point
to fail the transverse test, since that test holds at the other
end to $o(r)$ and interpolates with error $O(r^2)$. The height
test must therefore worsen by order $r$. At the limit (3) holds.
The coefficient of $x$ in the height difference tends to
$X(m)\ge0$, so $x$ has increased by order $r$. The transverse
excess must decrease by order $r$ to reach the far end of the
segment. This requires $Y(o)<1$, a contradiction. On the
second segment the transverse test suffices by $d\in D_j$.

Join the old switches and $z_r$ to $p$ in $P$ as in the
[one-label change](SWITCH_SECTION.md#a-connected-replacement).
These segments meet both transverse requirements on old material
to $o(r)$. The disk uses the strict low alternative in $P$.
All new points in $F$ have $u=r$, with the disk margin proved
above. The union is connected. Explicitly replace the whole
central part by the common connected network just described,
including the segments to the seam images, and each closed tail
by its continuous image. Use both replacements at a seam,
where they meet. Use the original point on all retained parts.
On overlaps with the retained part the replacements contain the
old point. This gives a compact relation with connected fibers
over $S'$. Any possible tail is chosen disjoint from all switches.
Again scaling away $o(r)$ contradicts the disk gain.

Thus $\min_O Y<1$. Consequently unbounded negative ratios imply
there is no strictly high inner point, which is the first
alternative of the reduction.

## The remaining central part

Assume negative ratios bounded below. We specify how to apply the
component and threshold arguments when the positive tail is
present. If it is absent these changes are unnecessary.
Use $L$ above also larger than the absolute bounds for negative
ratios and every $d\in D_j$. In each band take the old **central**
part $x\le Lr$ for the component argument. In the curved cut
the band is $p_1\le R$ with $r=R/(H_0-L_0)$, where $L_0$
denotes the chosen lower contact. Since the extra term in $p_1$
vanishes at nonnegative ratios, the omitted positive tail is
exactly the same as for the horizontal cut. In particular
the full-label disk estimate on retained points still works.
For negative ratios the lower bound on $u$ at the curved rim
uses the assumed lower bound on those ratios.

Use (5) on the tail. On the central part follow the
[component rule](SWITCH_BARRIERS.md#replacement-rule) with
one addition. A component meeting $x=Lr$ is treated as meeting
a switch for the purpose of joining rim points to $z_r$.
Join its seam images to $z_r$ as above. No original seam
point needs to be retained there unless $u=r$. The relation
of meeting the seam is closed, exactly as for meeting the
switch set. Hence the component networks are compact with
closed incidence, and their intersection with the tail
images contains all images of the common seam. Include $p$
and the segment to $z_r$ whenever a component uses that node.
Every central component meets a seam, a rim or the retained
$P$ by compact clopen separation. As in the component rule,
this constructs a compact connected replacement whenever the
required joins pass the tests.

Here are the checks for the successive arguments in this rule.

* On the central part $|x|\le Lr$, so the linearization errors
  are $O(r^2)$ throughout. Ratios $x/u$ need not be bounded
  there, but they are bounded on the actual rim. In the
  [two-test comparison](SWITCH_FIBERS.md) the fixed-test
  separation uses the old punctured $F$ components, on which
  $u>0$. At a fixed intermediate value of $x/u$ the errors are
  $O(u^2)$, and the actual switch ratios are bounded. This
  proves the fixed-test separation on those components without
  estimates at their other ratios.
* In the moving-test separation a seam point substitutes for
  a switch on the upper side of the graph. Indeed
  $T(u)\le d u\le |d|r<Lr$ by the full direction and
  nonnegative offsets, also for the single test. At any
  claimed separation $T(u)>H(u)$ throughout the band. The
  left endpoint with a strict transverse failure is always an
  actual endpoint, never the artificial node. The same
  alternatives therefore give the two thresholds, the low
  outer witness and $\min D_j>0$. Use $J$ spanned by the
  limiting full tilt ratios on all of $F$, as before. The
  existence of the end point with positive $X$ used in that
  comparison follows from the positive end area.
* In [the profile argument](THRESHOLD_PROFILES.md), a crossing
  at a prescribed ratio still takes place on the original
  shrinking component between the failing point and a switch.
  All uses of bounded ratios are at such crossings, at actual
  rims, or at positive $q_H$. Positive $q_H$ requires a negative
  ratio. At a seam $q_H=0$ just as at a switch. In the
  [quadrant separation](LOW_THRESHOLD.md#two-upper-points)
  the seam is outside the excluded quadrant since $x=Lr>0$
  there. The moving-test separation on the straight part uses
  the same inequality $T(u)\le du$ as above.
* In [the displacement proof](THRESHOLD_NORMALS.md) the extra
  tail images are feasible on the modified material to the
  same tolerances. For fixed displacement cutoff and field,
  the change at an inner point increases $X$ and decreases $Y$
  with size $O_n(R)$. The corresponding excesses at the new
  rotations can increase by only $o_n(R)$ since all rotations
  of the tail images tend uniformly to $p$. For outer and
  full bounds use the active normal estimate of that proof at
  $p$, with the original supports. The estimates thus also
  hold by its slow diagonal choice of cutoffs. The displacement
  is used to remove failures on the central joins only, where
  the $O(R)$ bound on all three rotation coordinates holds.
  The two-test and separation checks there are unchanged.

This proves the second alternative including its two distinct
lower contacts. For the use of the subsequent geometric tests
there are two small points. First, an unconditional inward
normal at the larger lower contact has the form $(A,B,0)$
in $(X,y=Y-1,U)$ since there are contacts on both sides.
It has $A\ge0$ by the outer convex combination at $y=0$.
If $B>0$, testing any point with $y=-1$ gives
$A\ge A X(m)\ge B$. Thus it pairs nonnegatively with
$(1,-1,1/2-U)$ even if there is no strictly high inner contact.
Second, the outer witness at $y\ge0$ may have equality. In
the unreflected backward gate the bound $U+ky\le w$ with
$k>0$ forces $U\le w$ there, so the second branch fails
and $y$ satisfies the strictly positive first-branch bound.
In the reflected case the separate hypothesis forcing the
first branch in the [planar test](OBLIQUE_GATE.md#enclosing-the-three-supports)
or [second test](PAIRED_GATE.md#eight-witnesses) also works
at equality. The remaining tests only use $y\ge0$.
