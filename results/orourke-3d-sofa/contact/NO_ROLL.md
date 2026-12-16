# An exact planar reduction for two separated bends without roll

Let $L=(({-\infty},1]\times[0,1])\cup([0,1]\times[0,\infty))$. Let $\mathcal P$ consist of compact connected planar sofas $P\subset\mathbb R\times[0,1]$ admitting a continuous passage in $L$ from the horizontal entrance to the vertical arm. Their entrance orientation is the identity, their exit orientation is counterclockwise $\pi/2$, and the continuous lifted angle stays in $[0,\pi/2]$. Backtracking within this range is allowed. Denote material coordinates by $(s,u)$ and define
$$
 h_P(s)=\big|\{u:(s,u)\in P\}\big|.
$$

In $K_4$, restrict to bodies having a passage made of a planar turn in $xy$, a transfer without roll in the middle arm, and a planar turn in $yz$. Each turn obeys the same angle restrictions as $\mathcal P$, with the longitudinal material direction successively aligned with $x,y,z$ at the three ends of the two turns. Reflections of material transverse coordinates give the corresponding variants. The supremum in this class is exactly
$$
 S_0=\sup_{P\in\mathcal P}\int_{\mathbb R} h_P(s)^2\,ds.
$$
This is a variational statement over ordinary planar sofas for a different objective than planar area. It covers the original model of intersecting two orthogonal extrusions. Finding $S_0$, or showing it equals the unrestricted three-dimensional supremum, remains open. [O'Rourke's original construction](https://mathoverflow.net/questions/246914)

## Upper bound from projections

For a participating body write material coordinates $(s,u,v)$, with $s$ longitudinal. Its projections on $(s,u)$ and $(s,v)$ give planar sofas $P,Q\in\mathcal P$, after translations or the permitted coordinate reflections. During the first turn $K_4$ projects to a subset of $L$ in $xy$, and during the second its projection in $yz$ is a subset of the translated upper elbow. The end placements in the three arms give the required planar entrance and exit placements. If any placement is only in the corresponding full tube, an axial translation from within that arm places the projection past its corner. Each transverse fiber of the original body lies in $P_s\times Q_s$. Thus its volume is at most
$$
 \int h_P h_Q
 \le \left(\int h_P^2\int h_Q^2\right)^{1/2}\le S_0 .
$$

## Filling transverse intervals along the entire motion

At a planar pose of angle $\theta\in[0,\pi/2]$, increasing $u$ at fixed $s$ changes the world coordinates in direction $(-\sin\theta,\cos\theta)$. The preimage of the open reflex quadrant $x<0, y>1$ along this line is an upper ray, empty, or the whole line. Its complement on the line is an interval. The two outer walls $x\le1$, $y\ge0$ also cut intervals. Thus every material line at fixed $s$ intersects the inverse image of $L$ in an interval. The same observation holds for the prescribed end placements.

It follows that filling each nonempty fiber of $P$ from its minimum to its maximum leaves the passage feasible. This filled set $P^v$ is compact: every point in it lies between two points of the same fiber of $P$, and limits of these endpoint witnesses can be taken inside the compact set $P$. It is connected as the union of $P$ and segments meeting $P$. Its objective is at least that of $P$. We may take the supremum over sofas whose transverse fibers are compact intervals.

## Why clear length four suffices for the converse

Every planar sofa in this class has diameter at most $2+2\sqrt2<5$. Indeed at a pose of angle $\pi/4$, its transported entrance strip bounds the span of $x-y$ by $\sqrt2$. If the sofa is contained in a single arm then the span of one coordinate is at most 1 and the other is at most $1+\sqrt2$. Otherwise its two closed pieces in the horizontal and vertical arms meet at a point $q\in[0,1]^2$ by connectedness. A point $p$ in the horizontal arm has $x_p\ge x_q-(y_q-y_p)-\sqrt2\ge-1-\sqrt2$. A point in the vertical arm has $y_p\le y_q+(x_p-x_q)+\sqrt2\le2+\sqrt2$. Since the whole elbow lies in $x\le1$, $y\ge0$, each coordinate span is at most $2+\sqrt2$, giving the diameter bound. This argument also applies to $P^v$ along its passage.

Modify a chosen planar passage by two continuous corrections to its translations. If the current minimum $x$ is below $-5$, raise it to $-5$ by a horizontal shift. Because the diameter is below five, all points have negative $x$ before and after this shift, and lie in the horizontal arm. If the maximum $y$ exceeds 6, lower it to 6. All points then have $y>1$ before and after the shift, and lie in the vertical arm. The two corrections cannot be simultaneously active. These operations keep the moving set in $L$ and ensure $x\ge-5$ and $y\le6$ throughout. Write the corrected path as $(X_t(s,u),Y_t(s,u))$. Choose the initial material framing so that $Y_0(s,u)=u$ and the terminal pose has $X_1(s,u)=c-u$, $Y_1(s,u)=s+b$. An axial extension at the entrance ensures $X_0\le0$.

Now take the solid
$$
 B=\{(s,u,v):(s,u)\in P^v,\ (s,v)\in P^v\}.
$$
Its fibers are squares of side $h_{P^v}(s)$, giving exactly the desired squared integral. It is compact and connected. For the latter, its projection onto the longitudinal axis is an interval and every fiber is connected. A disconnection into two compact sets would project to two disjoint nonempty compact sets covering that interval.

First move $B$ by $(X_t(s,u),Y_t(s,u),v)$. This stays inside $K_4$ because $0\le v\le1$ and the clipped lower elbow is available up to $y=6$. At the end the body is entirely in $0\le x,z\le1$, $0\le y\le6$. Translate its transverse $x$ coordinate from $c-u$ to $1-u$ within that square tube. For the second turn replay the path as
$$
 (s,u,v)\longmapsto (1-u,5+X_t(s,v),Y_t(s,v)).
$$
Its starting $z$ coordinate is $v$ and its $y$ coordinate is $s$ plus a constant in the admissible range. A straight longitudinal translation along the square tube joins the two stages, since the coordinate intervals throughout this translation interpolate between two intervals in $[0,6]$. The replay is a proper rigid motion: at its start the material axes map to $e_y,-e_x,e_z$, followed by the planar rotation in $yz$. The bound $X_t\ge-5$ gives $y\ge0$. Whenever the replay has $z>1$, the planar elbow gives $X_t\ge0$ and hence $y\ge5$. All points have $x\in[0,1]$, $z\ge0$ and $y\le6$. The terminal pose has its whole $y$ range in $[5,6]$, and an outward translation gives strong traversal. This proves the converse for every $P^v$ and therefore the equality of suprema.

For the subfamily of Hammersley profiles, the integral can be maximized in closed form, giving 1.7187170952…. That value is specific to the chosen planar profiles. [Solution for Hammersley sweeps](PARTIAL_ROLL.md)

## A universal bound from the area of a vertically trimmed sofa

For a filled planar profile use material $u$ as vertical and put
$$
 A(t)=|P\cap(P+(0,t))|=\int(h_P(s)-t)_+\,ds,\qquad 0\le t\le1.
$$
The function is convex as an integral of convex functions of $t$, and $\int h_P^2=2\int_0^1 A(t)\,dt$. Baek's planar optimality theorem bounds $A(0)$ by Gerver's area $2.2195\ldots$, so we may use $K=111/50$. [Baek, *Optimality of Gerver's Sofa*](https://arxiv.org/abs/2411.19826)

At the compulsory pose $\theta=\pi/4$, a point of this overlap is the upper endpoint of a material vertical segment of length $t$ whose two ends belong to the sofa. In world coordinates the displacement from lower to upper is $(-t/\sqrt2,t/\sqrt2)$. If the upper endpoint is in the horizontal part of $L$, its world $y$ lies in $[t/\sqrt2,1]$; if in the vertical part, its world $x$ lies in $[0,1-t/\sqrt2]$. Moreover the upper endpoint's material $u$ belongs to an interval of width $1-t$. Intersecting its transported material strip with either of the two world strips gives a parallelogram of area $\sqrt2(1-t)(1-t/\sqrt2)$. This proves
$$
 A(t)\le F(t)=(1-t)(2\sqrt2-2t).
$$
Disconnected overlap sets cause no problem in this area estimate.

Put $c=\sqrt{(2\sqrt2-K)/2}$. The tangent to $F$ at $c$ has intercept $F(c)-cF'(c)=K$. On $[0,c]$ convexity of $A$ places it below the chord joining $(0,K)$ to $(c,F(c))$, hence below this tangent. Subtracting $F(t)-[F(c)+(t-c)F'(c)]=2(t-c)^2$ on this interval and integrating gives
$$
 S_0\le 2\sqrt2-\frac23-\frac43\left(\frac{2\sqrt2-111/50}{2}\right)^{3/2}
 <1.939 .
$$
For the strict comparison one may use $1.414213<\sqrt2<1.414214$ and consequently $c>0.55155$; the inequalities follow by squaring rational numbers. The current unrestricted lower bound is below this ceiling, so the argument leaves open whether planar sweeps of another profile could match it.

A [three-pose certificate](THREE_POSES.md) improves this analytic bound to $15/8$, below the established $K_4$ lower bound. It also handles planar sweeps with arbitrary angular backtracking.
