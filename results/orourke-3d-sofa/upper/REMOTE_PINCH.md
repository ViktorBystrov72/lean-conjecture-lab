# A single cut point at maximum diameter

Let $D=\sqrt{33}$. For the [closed corridor](../SOURCES.md) suppose
$M>\sqrt{41}/2$ and let $B$ be a compact connected body with a passage.
A compact connected trace of legal poses suffices. Use any placement
of $B$ in a straight unit square tube. For example the initial pose
provides one. Write $x$ for the axial coordinate and $y,z$ for the
two transverse coordinates in this placement.

**Equality case.** If $B$ has diameter $D$, it has just one unordered
diametral pair $P,Q$. In every such tube the chord is axial, over one
vertex of the square. Its perpendicular bisector meets $B$ in exactly
one point $R$, over the opposite vertex. We have
$$
 |P-R|^2=|Q-R|^2=41/4 .
$$
The point $R$ lies on the boundary of $B$ and removing it disconnects
$B$. If the interior of $B$ is dense in $B$, it is disconnected.

For $M\ge D-2$ the [bent bar](REMOTE_DIAMETER.md) shows that equality
occurs even at positive volume. In contrast, among bodies with
connected dense interior, $D$ is a **supremum only**. This remains
true at any fixed volume $0<v<\pi/1536$. The approximating bodies
can be finite unions of closed cubes. They have continuous passages
with positive clearance, simultaneously at all $M\ge D-2$.

## Quantitative estimates

For any $P,Q\in B$ put $d=|P-Q|$, $H=(P+Q)/2$. Write
$(\tau,\eta,\zeta)$ for the coordinates of $b-H$ for $b\in B$.
If $|P-b|,|Q-b|<M$, the [weighted corner test](REMOTE_SEPARATION.md)
at $l=k=3$ gives
$$
 d^2-\frac{17}3\le\frac43\big(|P-b|^2+|Q-b|^2\big).
$$
The two distances give
$$
 2-\eta^2-\zeta^2\le E(\tau),\qquad
 E(\tau)=\frac{33-d^2}{8}+\tau^2.                              \tag{1}
$$
At $\tau=0$ the distance hypotheses follow from
$|P-b|^2,|Q-b|^2\le d^2/4+2\le41/4<M^2$. Connectedness gives at
least one such point. Put $s=|y_Q-y_P|\le1$. Then
$|\eta|\le1-s/2$ and $1-\eta^2\ge 3s/4$. Using both directions in
(1) yields the linear estimate
$$
          6\big(|y_Q-y_P|+|z_Q-z_P|\big)\le33-d^2.              \tag{2}
$$

At $d=D$, both ends thus have the same transverse projection. Every
point in the middle section has $|\eta|=|\zeta|=1$. The unit widths
force each sign, so the section is a singleton. This is a statement
in material coordinates since the section is the locus $|P-b|=|Q-b|$.
No connected subset of $B$ missing $R$ can contain both tips.

Any second chord of length $D$ would be axial in this same tube,
with the same two end stations since the total axial span cannot
exceed $D$. Each station contains just one point, since a nonzero
transverse difference to the opposite tip would exceed the diameter.
This proves uniqueness.

For nearby stations (1) implies
$$
           |y_b-y_R|+|z_b-z_R|\le \tau^2.                       \tag{3}
$$
Indeed the left hand side is $(1-|\eta|)+(1-|\zeta|)$. The transverse
displacements are restricted to one quadrant. The point $R$ cannot be
interior. More precisely, for $b=(1-t)R+tP$ the sum of the squared
distances to the two tips is $41/2-8t+(41/2)t^2$. For small positive
$t$ both distances are below $M$ but this sum violates the corner
test. If the interior were dense and connected, every intermediate
set between it and its closure would be connected. This would apply
to $B\setminus\{R\}$.

[RemotePinch.lean](RemotePinch.lean) proves the estimates through (3),
the two uniqueness statements, the cut and the obstruction for dense
interior. The following section and volume estimates are written
consequences.

## Volume in a central slice

Take $\epsilon>0$ with $(d/2+\epsilon)^2+2<M^2$ and
$E(\epsilon)<3/4$. These ensure (1) throughout $|\tau|\le\epsilon$
and $|\eta|,|\zeta|>1/2$. The signs are constant over the whole
slice by the unit widths. Put $u=1-|\eta|$, $v=1-|\zeta|$. Then
$u,v\ge0$, $u+v<1$ and
$$
 2(u+v)-(u+v)^2\le 2(u+v)-u^2-v^2\le E(\tau).
$$
Thus each section fits in a right triangle with legs
$1-\sqrt{1-E(\tau)}$. At equality $d=D$, (3) alone gives
$$
 |B\cap\{|\tau|\le\epsilon\}|
 \le \int_{-\epsilon}^{\epsilon}\frac{\tau^4}{2}\,d\tau
 =\frac{\epsilon^5}5.
$$
The sharper triangle gives an upper bound
$\epsilon^5/20+O(\epsilon^7)$ as $\epsilon\downarrow0$. In particular
the cut point has zero three-dimensional density, even for a body
with substantial volume on both sides.

## Approaching the supremum with solid material

Fix $0<v<|B_*|$, where $B_*$ is the bent bar. Choose $w<1$ close
enough to one that $w^3|B_*|>v$. At all $M\ge D-2$ the copy $wB_*$
has passages with common coordinate allowance $r=(1-w)/2$ by the
[erosion identity](REMOTE_MARGINS.md). Apply the
[solid approximation theorem](REMOTE_SOLID.md) to this copy, marking
both tips. The new body has volume exactly $v$ and contains the tips
in its interior, so its diameter is at least $wD$. It works at all
the same lengths with allowance $r/2$. Let $w$ tend to one. The
strict upper bound already applies to connected traces, so the
ordinary and relaxed suprema agree in this class.

[RemoteSolidPass.lean](RemoteSolidPass.lean) proves `strict` and
`approach`, using the volume of the bar as the upper endpoint
of the open range. The [formal lower bound](RemoteRailMaterial.lean)
on that volume is $\pi/1536$.

One can also compute $|B_*|$ directly. Each attachment is the convex
hull of its apex and the ball at $e=1/16$. Scaling by 16 puts the
ball center at distance $D$ from the apex and gives it radius one.
The tangent circle has radius $\sqrt{1-1/D^2}$ at axial distance
$D-1/D$. The cone up to this circle and the spherical cap of height
$1+1/D$ have total volume
$$
 \frac{\pi}{3}\big((D-1/D)(1-1/D^2)+(1+1/D)^2(2-1/D)\big)
 =\frac{\pi}{3}(D+2+1/D).
$$
The two attachments are disjoint by their axial ranges and the spine
has zero volume. This gives $|B_*|=\pi(D+2+1/D)/6144$. This last
evaluation is a written calculation.
