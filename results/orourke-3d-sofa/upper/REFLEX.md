# An upper bound for convex bodies and two compulsory chords for large sofas

Let $K_M$ have unit square cross-section and clear middle length $M\ge2$. Every **convex** body that passes the first elbow and reaches height $y=3$ has volume at most $11/6$. The initial pose must fit the entrance square tube. Rigid motions may have arbitrary roll and pitch. In particular, no convex body attains the [certified lower bound for $K_4$](../README.md).

There is a quantitative obstruction for general compact bodies as well. Suppose a body of volume $V$ traverses both elbows and
$$
0\le r<1/2,\qquad V>\frac{11}{6}(1+r)^2.
$$
At a time before or at the first crossing of height 3, a chord of the body has a point in $x<-r,\ y>1+r$. During the reversed passage there is a chord with a point in $z>1+r,\ y<M+1-r$ at the exit elbow. The chord joins two material points. Its interior can leave the body. In particular any body matching or beating our certified $K_4$ volume has such chords for $r=1/70$. The conditions describe both elbows in their own bending planes.

## A moving separator

Extend the entrance placement a finite distance back along the entrance arm, until $x<-4$ for every point. Let $\tau$ be the first time that the maximum $y$ coordinate of the body reaches 3. Up to that time its points lie in the lower elbow, where $x\le1$, $y\ge0$ and $0\le z\le1$. When $M=2$ the last assertion at time $\tau$ follows by closedness from earlier times. The maximum coordinate of a compact moving body is continuous, so this first crossing exists.

Write $P_t$ for the convex hull of the body's horizontal projection. Suppose $P_t$ avoids the open quadrant $x<-r,\ y>1+r$ for every $0\le t\le\tau$. Separating a compact convex set from that open convex quadrant yields some $a,b\ge0$, $a+b=1$, such that
$$
-a(x+r)+b(y-1-r)\le0 \quad\text{on }P_t.
$$
Indeed the normal must have the indicated signs to be bounded on the quadrant's two rays; its separating half-plane can be extended up to its vertex. The set of admissible $b\in[0,1]$ is a nonempty closed interval, since the left sides are affine in $b$. Its graph over $t$ is closed by continuity of rigid motions. The times allowing $b\le1/2$ and those allowing $b\ge1/2$ are compact projections of closed subsets of the graph. Together they cover $[0,\tau]$. At the initial pose only $b>1/2$ is possible: $-x-r>4-r>1+r$ and $y\ge0$. At time $\tau$ a point has $y=3$ and $x\le1$. Since $2-r>1+r$, only $b<1/2$ is possible. Connectedness of the time interval forces a time allowing both alternatives, hence $b=1/2$.

At that pose the body belongs to a triangular prism. Its base is
$$
x\le1,\quad y\ge0,\quad y-x\le1+2r
$$
and its height is one. Both perpendicular legs have length $2(1+r)$; the base has area $2(1+r)^2$. The moving copy of the entrance square tube still contains the entire body.

## How much of the prism fits a unit slab?

Choose one of the two orthonormal transverse side normals of the entrance tube with vertical component of absolute value $b\le1/\sqrt2$. Such a normal exists by Bessel's inequality. It defines a unit-width slab containing the body. Give the triangular prism uniform probability measure. The projection in this direction of a random point has the distribution of $X+Z$, where $X$ is the horizontal triangle's projection and $Z$ is uniform on an interval of width $b$, independently. Width zero means a constant. If the support of $X$ has width $W$, then
$$
W\ge (1+r)\sqrt{2}\sqrt{1-b^2}\ge W_0=\sqrt{2-2b^2}.
$$
Indeed the minimum width of the right isosceles triangle of leg 2 is its smallest altitude $\sqrt2$ (the minimum width of a triangle occurs at a side normal). The horizontal component of the slab normal has length $\sqrt{1-b^2}$.

The density of $X$ is a triangular tent of height $2/W$. Slicing the base parallel to the level lines gives two linear pieces meeting at the projected middle vertex. If two vertex projections coincide one piece degenerates. Its superlevel sets are intervals of the same lengths as those of the **centered symmetric** tent of width $W$. For any fixed unit interval $I$, the kernel $x\mapsto\Pr(x+Z\in I)$ is a symmetric decreasing trapezoid about some center (an indicator for $b=0$). The integral of this kernel over any interval is maximal when the centers coincide. Integrating over density superlevels proves that centering and symmetrizing the tent gives an upper bound for the slab probability. The centered tent is the law of $WU$ for a fixed symmetric unit-width tent variable $U$. Enlarging $W$ moves each $WU$ farther from zero, so integrating against the centered kernel decreases the probability. We may thus use $W=W_0$.

For $W=W_0\ge1$, and $0\le b\le1/\sqrt2$, the centered tent convolved with the centered uniform interval loses at least $1/12$ outside the centered interval of length one. To check this, use the tent's right-tail probability $(W-2t)_+^2/(2W^2)$ for $t\ge0$. At a displacement $v\in[-b/2,b/2]$ the two cutoffs $1/2\pm v$ are nonnegative. Averaging gives the missing fraction
$$
L=\frac{(W-1+b)^3-(W-1-b)_+^3}{6bW^2}
$$
for $b>0$, with limiting value $(W-1)^2/W^2$ at zero.

* For $0\le b\le1/3$, one has $W-1\ge b$. Expansion gives $L=((W-1)^2+b^2/3)/W^2$. The identity $W^2+2b^2=2$ reduces $12W^2(L-1/12)$ to $(3W-4)^2$.
* For $1/3\le b\le1/\sqrt2$ put $s=(W-1)/b\in[0,1]$. The same quadratic identity gives $W/b=2s+\sqrt{2+2s^2}$. The assertion $L\ge1/12$ becomes $(\sqrt2 s+\sqrt{1+s^2})^2\le(1+s)^3$. After expansion it suffices that $2\sqrt2\sqrt{1+s^2}\le3+s^2$. Both sides are nonnegative and the difference of their squares is $(1-s^2)^2$.

Consequently the slab holds at most $11/12$ of the prism's volume, giving $V\le(11/6)(1+r)^2$. For convex bodies the avoidance hypothesis holds at $r=0$ since the projected body is convex and lies in the lower elbow. This proves the convex upper bound.

## Extracting the two chords

If $V>(11/6)(1+r)^2$, the moving-separator argument forces $P_t$ into the open forbidden quadrant at some $t\le\tau$. From a point in their intersection move in the direction $(-1,1)$ until reaching the boundary of the compact hull. A supporting line there cuts the hull in a point or segment with extremal endpoints. These endpoints are in the original compact projection; each extreme point of a finite-dimensional compact convex hull belongs to the generating compact set. Thus a chord of two projected body points meets the open quadrant. Neither point can itself be in that quadrant. Since each arm of the lower elbow is convex, the endpoints must reach into opposite arms. Lifting both endpoints to the body gives the required material chord.

Run the same argument backwards using the rigid symmetry
$$
(x',y',z')=(1-z,M+2-y,1-x)
$$
of the full corridor. An axial translation in the exit arm provides the deep entrance for this reversed passage. Any hull penetration in the two added axial tails is impossible because each projected body stays in a single convex arm there. For $K_4$ the first chord appears while the whole body is at $y\le3$, before its first top crossing of 3. The reversed chord appears after its last bottom crossing of 3, while the whole body is at $y\ge3$. Positive volume makes these two events strictly ordered. For general $M\ge4$ the same ordering follows from $M+2-3\ge3$. For $2\le M<4$ the two individual chord conclusions hold with their respective first-crossing and reverse-first-crossing times; those times have no asserted order.

The constant is uniform in the motion and the body's boundary regularity. The witness comparison is exact:
$$
\frac{11}{6}\left(\frac{71}{70}\right)^2
=\frac{55451}{29400}
<\frac{1037178769323}{549755813888}.
$$

## Volume missing from the convex hull

Let $H$ be the three-dimensional convex hull in the first witness pose and let $q\in H$ be a chord point with $q_x<-r, q_y>1+r$. Every point of $H$ has $x\le1,y\ge0$. At scale $\lambda=r/(1+r)$ the homothetic copy $(1-\lambda)q+\lambda H$ therefore has $x<0,y>1$ throughout. It lies in $H$ and misses the body, so $\operatorname{vol}(H\setminus B)\ge\lambda^3\operatorname{vol}(H)$. Here $B$ is expressed in its witness pose. At the record volume the choice $r=1/70$ excludes at least $1/71^3$ of the convex hull by volume. The three scalar comparisons used in the slab and recorded-volume estimates are checked in [Reflex.lean](Reflex.lean).
