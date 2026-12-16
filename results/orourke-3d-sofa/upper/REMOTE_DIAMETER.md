# The maximum diameter is exactly $\sqrt{33}$

Let $D=\sqrt{33}$. Use the [closed corridor](../SOURCES.md) with
free orientations at both ends and clear length $M$.

**Theorem.** For every $M\ge D-2$, the maximum Euclidean diameter
of a passing compact connected body is $D$. A single body of volume
at least $\pi/1536$ attains this maximum by a continuous motion at
all those lengths. Allowing compact connected traces of poses gives
the same maximum. In particular this settles the diameter question
at four and at six.

[Equality forces a cut point](REMOTE_PINCH.md). The two tips are
unique and the transverse section at their mean station is a single
point. For bodies with connected dense interior, $D$ is a supremum
only, even at a prescribed small positive volume.

The [upper bound](REMOTE_SEPARATION.md) holds even when $M>\sqrt{41}/2$.
Here we construct an example attaining it. This is a diameter theorem.
The [question of ordinary volume attainment](REMOTE_ATTAINMENT.md)
remains open.

## The body

Put $\alpha=5/16$ and use material coordinates
$$
 A(a,h)=(Da,-h,h).
$$
Join the four points
$$
 P=A(0,0),\quad B=A(\alpha,1),\quad C=A(1-\alpha,1),\quad Q=A(1,0)
$$
in order by straight segments. The chord $PQ$ has length $D$.
At the quarter height of each sloping segment attach a solid cone
with a rounded end. More precisely, for $0\le e\le1/16$ include
the two closed Euclidean balls of radius $e$ centered at
$$
 A(5/64+e,1/4),\qquad A(1-5/64-e,1/4).
$$
At $e=0$ they meet the spine. Each attachment is the continuous
image of a compact interval times the closed unit ball. The two
largest balls are disjoint and each has volume $\pi/3072$.
The complete body is compact and connected. It has nonempty interior,
although parts of its spine have no thickness. It lies in
$[0,D]\times[-1,0]\times[0,1]$.

## Turning in one elbow

Work first at $M=6$. For the lower turn use the truncated elbow
$$
 -7\le x\le1,\quad 0\le y\le8,\quad 0\le z\le1,\quad
 x\ge0\ \text{or}\ y\le1.
$$
In the first half of the turn, $t$ is the tangent of the yaw angle,
$p$ is the downward drop along the diameter and $q$ is the vertical
component of the rotated vector $(0,-1,1)$. Use the following path,
varying one parameter linearly in each row.

| Phase | $t$ | $p$ | $q$ |
| --- | --- | --- | --- |
| I | $0\to2/9$ | $0$ | $1$ |
| II | $2/9$ | $0\to1$ | $1-11p/16$ |
| III | $2/9\to4/5$ | $1$ | $5/16$ |
| IV | $4/5$ | $1$ | $5/16\to0$ |
| V | $4/5\to1$ | $1$ | $0$ |

Define
$$
\begin{aligned}
 s&=\sqrt{1+t^2}, & L&=\sqrt{33-p^2}, &
 u&=pq/L, & d&=\sqrt{2-q^2-u^2},\\
 \ell&=\alpha L+u, & b&=\alpha L-u, &
 F&=\max(0,d-\ell t).
\end{aligned}
$$
In these poses the point $A(a,h)$ is at $(1-X/s,Y/s,Z)$, where
$$
 X=(1-a)L-h(u+dt),\quad
 Y=F+(aL+hu)t-hd,\quad Z=(1-a)p+hq.                  \tag{1}
$$

To see the rigid motion on all of space put $j=Dq/L$. First rotate
about the material $x$ axis with cosine $(d+j)/2$ and sine $(d-j)/2$.
Indeed $d^2+j^2=2$. This sends $(0,-1,1)$ to $(0,-d,j)$.
Pitch about $y$ with cosine $L/D$ and sine $p/D$, then yaw about $z$
with cosine $1/s$ and sine $t/s$. Finish with the translation
$(1-L/s,F/s,p)$. This gives (1) by multiplication. The rotations are
proper and the whole pose varies continuously, including at $F=0$.

At the diagonal the tips reach $(-3,0,1)$ and $(1,4,0)$. The central
point $A(1/2,1)$ reaches $(0,1,1/2)$ exactly on the reentrant edge.
Thus preserving the wall disjunction at equality matters.

## Checking every point

The spine satisfies $0\le h\le1$ and $\alpha h\le a\le1-\alpha h$,
with equality on one side or $h=1$. Throughout the five phases
$0\le p,q,t\le1$, $q+11p/16\le1$, $1\le d\le1.42$,
$5.656\le L\le5.745$, $0\le u\le0.18$, $b-dt>0$ and
$\ell t-d\le1$. Equation (1) gives $0\le X\le6$, $0\le Y\le8$
and $0\le Z\le1$. Three scalar inequalities suffice at the inner corner.
$$
\begin{aligned}
 F&\le s,\\
 F+Lt&\le (1+t)s+d(1+t^2),\\
 (F+Lt)(b-dt)&\le s\big(b(1+t)+d(1-t)\big).
\end{aligned}                                                   \tag{2}
$$

* On $PB$, $Y=F+h(\ell t-d)$, so the two endpoint bounds give $Y\le s$.
* On $BC$ we have $Y+tX=F+Lt-d(1+t^2)$. If $X>s$ then $Y\le s$.
* On $CQ$, $X=h(b-dt)$ and $Y=F+Lt-h(bt+d)$. If $X>s$, substituting
  $h>s/(b-dt)$ in the latter formula gives $Y\le s$ by (2).

[RemoteWing.lean](RemoteWing.lean) proves (2) in the five ranges by
quadratic comparisons. For instance, on phase V, $F=0$, $L=4d$ and
$d^2=2$. In the middle inequality use $ds\ge1+t$, which follows
by squaring and using $(1-t)^2\ge0$. In phase III, lower bounds
$s\ge u_0+v_0 t$ with $u_0^2+v_0^2\le1$ leave quadratic inequalities
on the whole interval. [RemoteRail.lean](RemoteRail.lean) supplies
their hypotheses, including the change of pitch at fixed yaw.
[RemoteRailWalls.lean](RemoteRailWalls.lean) carries out the three
segment checks.

For each attachment center the stronger tests are
$$
 es\le X,Y\le(8-e)s,\qquad e\le Z\le1-e,\qquad
 X\le(1-e)s\ \text{or}\ Y\le(1-e)s.                          \tag{3}
$$
For example, at the left attachment
$Y=F+(\ell t-d)/4+eLt$. The proof splits at $t=2/5$ for the floor
and uses the sign of $\ell t-d$ for the ceiling. At the right attachment
the $X$ alternative applies. The vertical bounds use
$1\le p+q$ and $q+11p/16\le1$.
[RemoteRailBall.lean](RemoteRailBall.lean) proves (3) for every $e$.
Each rotated Euclidean ball lies in the coordinate box allowed by (3).

## Finishing both turns

Let $g$ be a pose in the first half. Send it to the pose
$\phi\circ g\circ\psi$, with
$$
 \phi(x,y,z)=(1-y,1-x,1-z),\qquad
 \psi(x,y,z)=(D-x,-z,-y).
$$
Both linear parts are proper rotations. The first affine map preserves
the elbow and the second preserves the body, interchanging $a$ with
$1-a$. At the diagonal the new pose equals the old pose, including
its translation. Run the transformed path backwards. The full turn
starts with $(x,y,z)\mapsto(x+1-D,y+1,z)$ and ends with
$(x,y,z)\mapsto(z,x,1+y)$.

Precede it by a unit slide from the inlet. For the upper turn apply
$(x,y,z)\mapsto(z,x+7,y)$ to every pose of the lower turn.
The two placements in the middle tube have the same rotation and
can be joined by translation. In fact they differ only by a height
shift of $8-D$. The final pose sends $(x,y,z)$ to $(1+y,7+z,x)$,
which puts the whole body in the outlet.
The [transfer lemma](REMOTE_SEPARATION.md#from-distant-turns-to-a-shorter-corridor)
now gives the very same body at any $M\ge D-2$.

[RemoteRailFrame.lean](RemoteRailFrame.lean) proves the rotation
and continuity formulas. [RemoteRailPath.lean](RemoteRailPath.lean)
and [RemoteRailMirror.lean](RemoteRailMirror.lean) construct the turn.
[RemoteRailBody.lean](RemoteRailBody.lean) and
[RemoteRailMaterial.lean](RemoteRailMaterial.lean) construct the body
and prove the volume and containment assertions.
The theorem `sharp` in [RemoteRailTravel.lean](RemoteRailTravel.lean)
combines them with the transfer.

## Diameter, clearance and prescribed volume

For a uniform coordinate allowance $0\le r<1/2$, put
$w=1-2r$ and $L=(M+2r)/w$. If $M>0$ and $L\ge D-2$, the maximum
diameter under that allowance is **$wD$**. Indeed the
[erosion identity](REMOTE_MARGINS.md) rescales the protected problem
to ordinary passage at $L$. This gives both the bound and its
attainment. The same maximum holds at each prescribed volume
$0\le v\le w^3\pi/1536$.

More precisely, given $0<w\le1$ and such a $v$, there is one body of
volume $v$ and diameter $wD$ for which, simultaneously at all $M\ge D-2$,
the set of nonnegative feasible allowances is
$$
 [0,(1-w)/2].
$$
The endpoint is attained. To adjust the volume, keep both diameter
tips when applying the [pose class reduction](REMOTE_VOLUME_SETS.md).
In general a closed marked subset of a compact connected body can
be retained together with all legal poses at all positive lengths,
for any target volume between that of the marks and the original
volume. Complete the body to a saturated representative, then
protect the union of the marks and the new null boundary during
reduction. The representative can contain material outside the
original body. Two points cost zero volume.

[RemoteMarkVolume.lean](RemoteMarkVolume.lean) and
[RemoteSharpDiameter.lean](RemoteSharpDiameter.lean) prove these claims.
All the diameter constructions and bounds in this note are included
in the [combined verifier](verify_exposure.py). They use no external
numerical certificates.
