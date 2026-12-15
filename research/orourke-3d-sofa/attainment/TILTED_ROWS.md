# Accumulating switches with a varying rotation axis

The [pure roll calculation](ROLL_LIMIT.md) has an extension in which
the rotation trace can have several rotations over a single angle.
This note derives the estimates needed before passing to the limit.
[The comparison after rescaling](TILTED_COMPARISON.md) completes the
argument. The result is conditional on the indicated line contacts
and regularity of the material there.

## Statement and coordinates

Let $B$ be a relaxed maximizer and $S$ a compact connected marked
rotation trace. Use every one of the [two labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
that holds on $S$. Suppose $p$ is an unmarked switch with both
transverse widths one. Use coordinates at $p$ with
$0\le x,z\le1$, $0\le y\le H$, the bounds being sharp, and $H>1$.
Use two row charts for *material points*,
$$
      (X,Y,Z)=(x,y,z),\qquad (X,Y,Z)=(1-z,H-y,x).
$$
Write $i=1,2$ for these charts. In each one the outer side is
$X=1$. The full inner side $X=0$ is required in the upper label
for row 1 and in the lower label for row 2. In the other label the
inner side is required in the high window $Y>1$ at $p$.

Use the following exact tests for the trace. At each rotation keep
the two transverse outer support planes, the inner planes one unit
away where full, and the disjunction with the height bound for
a partial row. In the lower label the height is measured from its
minimum and in the upper from its maximum in the reverse direction.
Keep their corresponding outer height supports as well. At a switch
keep both full planes and optionally the two redundant disjunctions,
which we include at $p$. Include the marked tests, and close the
families of clauses. All the constants refer to $B$.

Assume the following.

* At each material point touching $x=0,1$ or $z=0,1$ there is a
  direction strictly inward for all active tests, with both normals
  used at a tied gate. Include the two redundant disjunctions at
  $p$ in this assumption.
* For each row there are real $\alpha_i,\kappa_i$. Write
  $q=Z-\alpha_i-\kappa_iY$. The following height sets have positive
  Lebesgue length in that chart:
  $$
     J_o=\{Y:(1,Y,\alpha_i+\kappa_iY)\in B\},\qquad
     J_l=\{Y<1:(0,Y,\alpha_i+\kappa_iY)\in B\},\qquad
     J_h=\{Y>1:(0,Y,\alpha_i+\kappa_iY)\in B\}.                   \tag{1}
  $$
  Membership in $B$ is written in the row chart. Among
  $Y_o-Y_h$ for $Y_o\in J_o,\ Y_h\in J_h$ there are both strictly
  positive and strictly negative values.
* At almost every height of each set (1), the indicated point is
  strictly inside the other transverse pair at $p$, has
  $0<Y<H$, and satisfies every test from rotations other than $p$
  strictly. In a disjunction this means at least one strict branch.
  Only pointwise strictness is assumed. A uniform margin is
  available after restricting to a compact set of rotations away
  from $p$ at a fixed such height.

**Theorem.** Under these assumptions, on any one sufficiently small
side of $p$ in $S$ there cannot be switches other than $p$
accumulating at $p$. In particular a switch at which the two colors
of [finite reachability](LOCAL_GEOMETRY.md) accumulate cannot satisfy
these assumptions. The assertion uses no assumption of regular
components of the two labels.

Here a side is defined by the sign of $t$ in the following rotation
coordinates, with $p$ the origin. The unnormalized first and third
rows in the frame at $p$ are
$$
     (1,c,t),\qquad (-v,a,1),\qquad v=t+ac.                       \tag{2}
$$
Normalize each and take the middle row by the cross product.
In the two material charts the outer tests have linear forms
$X+kY+sZ$, up to additive constants, with $(s,k)=(t,c),(v,a)$
respectively. For the second chart take the negative of the third
row. Define for each pose
$$
 \begin{aligned}
   d&=k+\kappa_i s,\quad
   h_R(Y)=\max_B(X+kY+sZ)-1-s\alpha_i-dY,\\
   F_R&=\sqrt{1+k^2+s^2}-1,\qquad P_R(Y)=F_R-h_R(Y).
 \end{aligned}
$$
The outer and, where required, inner tests become
$$
         X+s q\le1+h_R(Y),\qquad -X-s q\le P_R(Y).                \tag{3}
$$
These are exact. We will also use prescribed outer positions
independent of the support of the new body.

Every sufficiently close rotation of $S$ satisfies
$$
   |d|\le C s^2,\qquad |h_R(Y)|+|P_R(Y)|\le C s^2\ (0\le Y\le H),
   \qquad F_R=\gamma_i s^2+O(|s|^3),\qquad
             \gamma_i=(1+\kappa_i^2)/2 .                          \tag{4}
$$
Indeed fix two pairs of opposite height signs in the hypothesis.
For the high witnesses the other branch of the gate still fails.
The two pairs give $d(Y_o-Y_h)\le F_R\le (k^2+s^2)/2$.
Substitute $k=d-\kappa_i s$ and absorb a constant times $d^2$
near zero. The outer and high inner witnesses give $h_R(Y_o)\ge0$
and $h_R(Y_h)\le F_R$, proving the other bounds by affinity.
In particular $v=t+O(t^2)$ since $|c|\le C|t|$ and $|a|\le C|v|$.
Either slope vanishes only at $p$ locally.

Suppose switches in $S$ accumulate on the positive side. The negative
case uses $(-t,-v)$ and replaces $q$ by $-q$ in each chart.
For each row, the slopes of the local trace cover a positive interval
starting at zero. Indeed intersect $S$ with a small closed chart ball
at $p$ not containing all of $S$. Each component meets its sphere
by boundary bumping. The slope has a positive lower bound in absolute
value on this sphere within $S$, by (4). Components through sufficiently
small positive switches therefore cover all sufficiently small positive
slopes, using the intermediate value property and switches arbitrarily
close to zero. If a component goes only to the negative sphere, it
contains $p$ and covers the interval from zero to that switch.
One such interval suffices in this case. All local poses with slope
tending to zero converge to $p$. All later references to the local
trace use this closed ball. Truncation at a sufficiently small positive
slope has no unintended boundary on the sphere.

## Convex envelopes at a height

In one row take positive slopes through a small cutoff $T$, including
zero. Use three families of affine data in $Y$,
$$
 \begin{array}{c|c|c}
     \text{profile}&\text{data at }s&\text{poses used}\\ \hline
     c_Y& h_R(Y)&\text{all}\\
     u_Y& P_R(Y)&\text{all}\\
     b_Y& P_R(Y)&\text{full for this row}.
 \end{array}                                                     \tag{5}
$$
The profile $c_Y$ is distinct from the coordinate $c$ in (2).
In each case take the lower convex envelope in $s$ on the convex
hull of the available slopes. If several poses have the same slope,
use all their data, equivalently their minimum. The sets of poses
used are compact. A profile value is the infimum of interpolations
between two data bracketing the argument, allowing a single datum.
This gives concavity in $Y$. The profiles start at zero. In the low
case positive full slopes approach zero by hypothesis.

For $c_Y$ on $J_o$ and $b_Y$ on $J_l$ all data are nonnegative.
For $u_Y$ on $J_h$ restrict to a cutoff small enough for the high
branch to be required, depending on the distance of $Y$ from one.
The same signs then hold on the convex hull of any set of such
heights. On these sets the profiles have zero right derivative at
zero by (4) along available slopes. In particular $c_Y,u_Y\le Cs^2$
on the respective height sets. Uniform estimates for $b_Y$ require
more work.

Here are the conventions when using (5) on compact sets of heights.

* Discard the null exceptional heights of the hypotheses and the
  threshold height. We can work on countably many compact patches
  of the remaining heights exhausting each set up to a null set.
  This uses inner regularity. We may also discard endpoints of
  the convex hull of each height set. Each patch can be taken
  strictly between two heights of the same set, and separated from
  $0,1,H$. Choose the cutoff small enough for the high or low
  classification to be uniform on the patch and for the high
  signs to hold also at the two bracketing heights in that case.
  The other row, height supports and opposite endpoint are strict
  near the indicated line on the patch for all sufficiently small
  slopes. The tests from all remaining rotations, including those
  outside the chart ball, are strict there by compactness. In
  particular the part of the same row outside the cutoff, on either
  side, causes no restriction locally. This last neighborhood can
  depend on the cutoff.
* On such a patch reducing a fixed cutoff further does not change
  the profile sufficiently close to zero, uniformly on the patch.
  Indeed the omitted data are uniformly positive by strictness
  and the uniform window classification for (5). The reduced
  envelope has right slopes tending to zero uniformly at zero:
  compare to a common small available slope $\sigma$ with data
  at most $C\sigma^2$, at arguments below $\sigma/2$.
  A supporting line at a sufficiently small argument is thus
  below all omitted data. This proves independence. Negative
  slopes are handled separately when computing area.
* For a profile $G=c_Y,u_Y,b_Y$, the minimum of $G(s)-sQ$
  gives the same value as the minimum over its data. Here $Q=q$
  for the outer endpoint and $Q=-q$ for the inner one.
  At almost every $Q$ there is a unique minimizing **slope**,
  even when the minimizing pose is not unique. This follows
  from differentiability almost everywhere of the concave minimum.
  Restricted to interior slopes, the pushforward of $dQ$ under
  this choice is the measure $G''$. Indeed the slopes $Q$ selecting
  $s$ are precisely its subgradients in the convex envelope,
  up to ties. Taking lengths first over intervals proves the
  assertion. If the minimizing positive slope tends to zero the
  selected $Q$ tend uniformly to zero on the patch by the same
  derivative bound. They are nonnegative. On this side the
  negative-slope data give bounds at least zero after the
  subtraction $sQ$, and the datum at zero is zero. Thus these
  endpoints count in the actual body, by strictness and local
  filling as explained below.

## Translation tests

Fix a row. Choose one compact patch $K_l$ of positive length in $J_l$
and one $K_o$ in $J_o$ as above. Use a common small cutoff $T$.
For the low envelope let $y_0$ be a good height in $K_l$ strictly
inside the convex hull of $J_l$ and put $B_0(s)=b_{y_0}(s)$.
Concavity in height and the signs give
$$
 \begin{aligned}
   b_Y(s)&\le C B_0(s) \quad(0\le Y\le H),&
     \int_{K_l} b_Y(s)\,dY&\ge c_1 B_0(s),\\
   c_Y(s)&\le C\int_{K_o} c_{Y'}(s)\,dY'\quad(0\le Y\le H).
 \end{aligned}                                                   \tag{6}
$$
For example, in a nondegenerate interval of nonnegativity, a point
of a compact interior subinterval is a convex combination of any
$Y\in[0,H]$ and a suitable endpoint with the coefficient of $Y$
bounded below whenever needed. Apply the concavity inequality.
All envelopes outside the good height sets in (6) merely denote
the same interpolation formulas. Their signs there are immaterial.
In addition $-X-sq\le b_Y(s)$ for every material point and every
$s$ in the low domain, by interpolation of the full tests. The
analogous outer bound holds for $c_Y$.

In a first variation translate both transverse walls of the chosen
row, replacing $h_R$ by $h_R+\delta f(s)$, hence $P_R$ by
$P_R-\delta f(s)$. Use continuous fields with compact support in
the small positive slope interval and $0\le f\le1$, and also the
opposite displacement. Keep rotations, height tests and labels
unchanged. The signs refer to the unnormalized bounds (3).
We use the following two facts.

1. On a good patch expansion of the chosen endpoint counts at least
   $\int_K\int f\,dG''\,dY$ in first-order gain, with $G=c_Y$
   on $K_o$ or $G=b_Y$ on $K_l$, for all sufficiently small supports
   near zero. Indeed all other tests are strict locally except the
   same endpoint family. Its derivative in the expanding direction
   is $f$ at the minimizing slope by comparison at old and new
   minimizers. Uniqueness of the slope suffices. The endpoint
   displacement is bounded by $\delta$, permitting dominated
   convergence on the bounded $(Y,q)$ domain. The linear shear
   $(Y,Z)\mapsto(Y,q)$ has Jacobian one. The opposite endpoint
   stays separated in these boxes.
2. Tightening the outer endpoint costs at most $\delta$ per $(Y,q)$
   where a loss occurs, by comparison with the old extreme.
   For the inner endpoint the height condition in a disjunction
   may depend on $X$. Instead use lines of fixed $(X+Y,q)$.
   Increasing $X$ at unit speed while decreasing $Y$ at unit speed
   and keeping $q$ fixed improves the inner inequality and the
   alternative height inequality at rates at least $1/2$ for all
   small slopes. This follows at zero and then by continuity,
   including the term $dY$ in the plane position. Along every
   such line the affected inner clauses together define an upper
   ray in $X$, and their tightening raises its lower endpoint by
   at most $2\delta$. This bounds losses even if other tests cut
   the ray. The change to coordinates $(X,X+Y,q)$ preserves volume.

All local gain assertions use the [inward displacement argument](MOVING_SLABS.md#local-changes-preserve-the-material-component).
Briefly, the original body fills the feasible intersection near
the contacts: in boxes oriented by the strictly inward directions
the intersection is a Lipschitz epigraph and attaching a missing
part would increase volume. Under the variation the boxes have
the same property, and a small displacement of $B$ by a continuous
average of the inward directions joins all surviving material
and the nearby gains in one compact component. For disjunctions
both branches at a tie have positive inward slope. The directions
work for all sufficiently small supports by compactness since
possible affected contacts limit to the four transverse faces at $p$.
The height supports of the old rotations are retained. As usual
the diameter margin is positive. No deformation of the trace or
of material elsewhere is needed in the translation tests.

## Quadratic growth and spacing

First,
$$
                         B_0(r)\le C r^2.                         \tag{7}
$$
Use an inner expansion supported in $(0,r)$ and tighten the outer
side. Any old point at risk has $X+s q\ge 1+h_R(Y)-\delta$ at
some $s$ in the support. Compare to $X\le1$ and one outer plane
at slope $2r$, available by the interval property. By (4) the
possible limiting $q$ as $\delta\downarrow0$ lie in $[-Cr,Cr]$.
For the lower bound on $q$ use $s q\ge h_R(Y)-\delta$ and the
positive minimum of $s$ on the fixed support before taking the
limit. Thus the limsup cost divided by $\delta$ is at most $Cr$.
The bound is independent of the support within $(0,r)$.
Maximality and exhaustion by continuous fields give
$$
             \int_{K_l} b_Y''((0,r))\,dY\le Cr .
$$
One can exhaust by increasing continuous cutoffs and use monotone
convergence. Integrate twice using the zero initial values and
right derivatives, or use $b_Y(r)\le r b_Y''((0,r))$.
Now apply (6). This proves (7).

We next claim a **lower bound on every full datum** at $y_0$,
$$
             P_R(y_0)\ge c_2 s^2\qquad
       (s>0\text{ small and the row full at }R).                 \tag{8}
$$
Suppose there are full poses $R_j$ of slopes $r_j\downarrow0$ with
$P_{R_j}(y_0)=o(r_j^2)$. We have $B_0(r_j)=o(r_j^2)$ and thus
$b_Y(r_j)\le o(r_j^2)$ uniformly on $[0,H]$, by (6).
Also $P_{R_j}(Y)\ge0$ on the whole convex hull of $J_l$.
Since it is affine and $y_0$ is interior, the small bound at $y_0$
holds in absolute value on the whole bounded height range. Thus
$$
           h_{R_j}(Y)=\gamma_i r_j^2+o(r_j^2)
                       \quad\text{uniformly in }Y.                \tag{9}
$$

Fix $0<\theta<1$. For $r=r_j$ use an outer expansion on $(0,\theta r)$
and tighten the inner endpoints. We show that its limsup cost
divided by $\delta$ is $o_\theta(r)$ as $j\to\infty$, uniformly in
the fields as above. To estimate the projection of possible losses,
take $\delta\downarrow0$ for each field. Any limiting lost point
belongs to $B$ and satisfies
$$
       -X-sq=P_R(Y),\qquad -X\le0,\qquad -X-rq\le b_Y(r)          \tag{10}
$$
at a slope $s$ in the support, with the companion height branch
weakly failing if not full. This uses the closed families of
labels. At a fixed support all limits lie in the compact set
described by (10) and the weak height condition. Hence the area
of arbitrarily small open neighborhoods of its projection bounds
the cost up to the factor two above.

First (4) and (10) give $q\le Cs$ and $-q\le C_\theta r$.
It follows that $X=O_\theta(r^2)$ and that the limiting heights
as $j\to\infty$ lie on the line $X=q=0$ in $B$. In fact
$$
                        P_R(Y)\ge-o_\theta(1)s^2 .                \tag{11}
$$
For full poses this follows from nonnegativity at the limiting
line point and the $O(s^2)$ bound for the slope of the affine
function $P_R$. For partial poses a limiting line point of height
strictly above one gives the same conclusion. At height exactly
one there may be no high line points tending to it, so in this
case the following split is needed. Discard a strip $|Y-1|<\eta$
first. Outside that strip (11) holds uniformly by the preceding
compactness argument. Inside, keep just the crude bounds
$|q|\le C_\theta r,\ |X|\le C_\theta r^2$.

Outside the strip (10) and (11) now give
$|q|=o_{\theta,\eta}(r)$ by comparison to zero and to $r-s\ge(1-\theta)r$.
The strip projects in $(X+Y,q)$ to area at most
$C_\theta(\eta+r^2)r$. Thus the projected area is $o_\theta(r)$
by sending $\eta$ to zero after the limit in $j$. The estimates
apply to the union over all positive supports since the limiting
bounds (10) only require $0<s\le\theta r$. This proves the
cost assertion, with (11) used only away from height one.

The first variation on $K_o$ and maximality now yield
$$
        \int_{K_o} c_Y''((0,\theta r))\,dY=o_\theta(r),\qquad
        \int_{K_o} c_Y(\theta r)\,dY=o_\theta(r^2).
$$
Since $c_Y(2r)\le Cr^2$ and $c_Y\ge0$ on $K_o$, its slopes on
$[0,r]$ are at most $Cr$ with a constant independent of $\theta$.
Consequently (6) gives
$$
                 \sup_{[0,H]} c_Y(r)\le
                   o_\theta(r^2)+C(1-\theta)r^2 .
$$
But at any material maximizer for the outer plane of $R_j$, with
height $Y_j$, one has
$$
             c_{Y_j}(r)=h_{R_j}(Y_j).
$$
Indeed the datum gives the upper bound, while interpolation of
the outer inequalities of that very material point gives the lower
bound. This contradicts (9) by first choosing $\theta$ sufficiently
close to one. We have proved (8).

By strictness of the tests for the good height $y_0$ and compactness,
(8) extends to all full data in the chosen cutoff by decreasing
$c_2>0$. The convex minorant $c_2s^2$ therefore gives
$$
                   c_2 s^2\le B_0(s)\le C s^2.                   \tag{12}
$$
These bounds hold, with new constants if necessary, on the whole
patch $K_l$ for $b_Y$, by the interior comparisons in (6).
They also give the upper bound for $b_Y$ on any other compact
good patch in $J_l$ with its own cutoff, by (6) and cutoff
independence. For the latter, if needed first use the common
minimum of two cutoffs. The low data are nonnegative at every
height of $J_l$ for every full pose and positive at good heights
at positive slopes, so the same independence proof works
without any threshold restriction on the larger cutoff.
All upper bounds near zero can use the same constant in (6);
the neighborhood may depend on the patch. Similarly the bounds
hold on compact interior height intervals around the patches
for a sufficiently small cutoff. On such intervals use the
two bracketing good heights for the signs and for strictness of
omitted affine data.

Let $E$ be the compact set of full slopes through the cutoff.
Between two successive full slopes $a,d$ the low envelope is
affine. Thus the ratio $d/a$ is bounded near zero: for $d\ge2a$,
$$
           4Ca^2\ge B_0(2a)\ge a B_0(d)/(d-a)\ge c_2 ad .
$$
Here the slopes accumulate at zero and only small gaps are used.
It follows that every sufficiently small $r>0$ has a full slope
in $[r,C' r]$ and one in $[r/C',r]$. Nothing requires a slope
to have a unique pose or a specified label at every pose.

## What remains for the comparison

These estimates apply separately to each of the two slope
coordinates $t,v$. They differ by $O(t^2)$, so give the same
time coordinate to first order under rescaling. In particular
one can bracket a fixed positive rescaled interval by full slopes
on both rows with bounded rescaled separation from that interval.
This is what will localize all changes of volume, even at the
discarded height thresholds. The [next step](TILTED_COMPARISON.md)
uses this fact to obtain both variations in the
[scale identity](SCALE_IDENTITY.md).
