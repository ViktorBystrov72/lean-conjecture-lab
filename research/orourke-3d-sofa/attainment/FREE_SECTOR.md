# A free low contact tests the opposite face

Use a relaxed maximizer $B$ and its compact connected marked rotation
trace, with all available labels. Let $p$ be an unmarked switch of
unit transverse widths. Work in either of the two material
[charts](TILTED_ROWS.md#statement-and-coordinates) with $0\le X,Z\le1$,
$0\le Y\le H$. Write $I,O$ for the contacts on $X=0,1$ and project
them to the $(Y,Z)$ plane by $\pi$. Assume the following in this row.

* Some $b_0\in I$ has $0<Y(b_0)<1$, is strict for the other
  transverse pair and has a strictly satisfied alternative in each
  test from every other rotation, including the marks.
* The area of $\pi O$ is zero. At each point of $O$ the active inward
  wall normals have a common strictly improving direction. Include
  both alternatives at a tied gate.

The second condition holds in particular for a single free outer
point. These conditions concern one row. They require no inward
direction on a threshold away from $O$.

**Claim.** At nearby full poses write the unnormalized row as
$X+kY+sZ$ up to a constant. The limiting directions
$(k,s)/\sqrt{k^2+s^2}$ along distinct full poses approaching $p$
are not contained in any open semicircle. Consequently the projected
contacts $\pi(I\cup O)$ lie on an affine line. If at least two of
their heights differ, the line has equation $Z=\alpha+\kappa Y$,
and full poses approach with **both** signs of $s$.

## Endpoint weight on the outer face

Use [the common law](FORCES.md) and its endpoint identity. The
vector measure equals the sum of outward unit normals at the two
ends of each branch, integrated with their individual weights,
times $3V$. For every $o\in O$ choose the negative of the improving
direction there. It has uniformly positive pairing with the outward
normals at $o$, by compactness of the active data. The same holds
in a neighborhood, with a smaller positive bound. If there are no
active endpoints at a point, the law vanishes near it by compactness.
Testing with this direction times a nonnegative smooth cutoff equal
to one on a ball of radius $r$ and supported in the doubled ball
bounds the endpoint weight of the ball by $Cr^2$. Indeed the
divergence is $O(1/r)$ and the volume of the doubled ball is $O(r^3)$.
A finite cover of $O$ makes the constants uniform for small balls
centered there. The zero planar area now implies zero endpoint
weight on $O$ by coverings with arbitrarily small sum of squared
radii. For a free singleton only the single shrinking ball is needed.

## A one-sided approach would give a disk on the low face

At full poses near $p$ other than $p$ the slope pair cannot vanish.
Otherwise the full wall at $b_0$ would be active at another rotation.
Suppose the limiting directions lie in an open semicircle. By
compactness there are an open arc of unit vectors $w$ and $c>0$
such that
$$
           (k,s)\cdot w\ge c\sqrt{k^2+s^2}
$$
for every sufficiently close distinct full pose and every $w$ in
that arc. An empty limit set means there are no such poses in a
sufficiently small punctured neighborhood and the estimate is vacuous.

In $X=0$ move from $b_0$ by small positive multiples of these $w$.
The full inner inequalities at the distinct local poses become
strict. Nearby partial inner tests have strict height slack by the
low height, and the other local tests have strict slack as well.
Away from a fixed neighborhood of $p$ use compactness and freeness
at $b_0$. Thus the planar sector is feasible. The same is true for
a small thickening towards positive $X$, since all local full inner
rows have positive $X$ coefficient. This solid sector attaches to
$b_0$. It can be kept within the strict diameter margin and the
marked tests. By [maximality and closedness](FORCES.md#which-constraints-are-needed-for-the-volume)
its closure belongs to $B$.

Take a closed disk of positive area in the relative interior of
the planar sector away from $b_0$. There the only active test is
the full inner wall at $p$. The vector measure on the disk is the
outward normal times its area, since the body agrees locally with a
half-space. But every contact carrying this weight must pair with
an endpoint in $O$ at $p$, which has zero weight. This contradiction
proves the semicircle assertion.

## The two signs and the line

For each limiting direction $u$ and every $o\in O$, $b\in I$,
$$
                       u\cdot(\pi o-\pi b)\le0 .
$$
This follows by dividing the full-width inequality
$1+(k,s)\cdot(\pi o-\pi b)\le\sqrt{1+k^2+s^2}$ by the slope
norm after subtracting one. If two of the projected differences
were independent, their sum would have strictly negative dot
product with every $u$, since the two dot products cannot both
vanish. This gives a forbidden open semicircle. Thus the differences
span at most one dimension. Fixing first $o$ and then $b$ puts
all projected points on the same line.

If two heights differ, some difference $v$ has nonzero height
component. The limiting directions lie in the closed semicircle
$u\cdot v\le0$. They must include **both** endpoints. Indeed if
one endpoint is missing, the compact set lies in an angular interval
of length strictly less than $\pi$. The two perpendicular unit
vectors to $v$ have opposite nonzero $s$ components. This proves
both assertions.

## Consequence for a pair of singletons

At an unmarked switch with unit transverse widths it is impossible
that in **each** row

1. the outer face consists of a single free point,
2. the inner face has a free point strictly below height one, and
3. the outer height lies strictly between two inner heights both
   above one.

Indeed apply the claim in each row. It supplies the line equations
and the two signs of full approach missing from
[hypotheses 1 and 2](GAP_AREA.md#hypotheses-and-statement). The
[nonzero](HEIGHT_CHARGE.md), [mixed](FLAT_EXCLUSION.md) and
[horizontal](HORIZONTAL_EXCLUSION.md) exclusions exhaust the slopes.
No assumption on a limiting angular velocity or on the behavior of
other contacts at the thresholds appears in this consequence.
