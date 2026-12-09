# A forbidden ellipsoid around a long chord

Let a compact connected body pass continuously through $K_M$ with $M\ge4$. If two material points have distance $D\ge4$, the closed ellipsoid about their midpoint with semiaxes $7D/40$ along the chord and $D/8,D/8$ across it contains no material. This remains true after adding the closed Euclidean ball of radius $D/4-1$ to the ellipsoid. In particular the following radius suffices for an empty closed ball.
$$
r_*(D)=\frac{3D}{8}-1
$$
At $D=4$ this gives radius $1/2$, compared with $\sqrt{15/8}-1$ in the [previous midpoint estimate](LONG_CHORD.md#the-empty-ball). The argument uses the order of the two endpoints throughout part of the motion. The rest of the body need not stay in the first elbow during that part. This yaw argument also bounds the diameter by $\sqrt{33}$.

## The yaw of the marked chord

In fact, the yaw assertion below holds for any marked chord of length $D>3$. Order its endpoints $p,q$ by increasing entrance $x$. Write $\Delta=q-p$ in world coordinates at each pose, and let $t_0$ be the first time the greater of the two endpoint heights $y$ reaches $M+1$. Throughout $[0,t_0]$ both endpoints have $0\le z\le1$, including $t_0$ by continuity. Their projections into the $xy$ plane lie in the lower L-shaped hallway. Two points of that hallway with $|\Delta_x|,|\Delta_y|>1$ have their $x$ and $y$ differences of the same sign. The smaller $x$ is negative and therefore has $y\le1$. The greater $y$ exceeds one and therefore has $x\ge0$.

The quantity $\Delta_x+\Delta_y$ is positive at the entrance and cannot vanish on $[0,t_0]$. A zero would give $|\Delta_x|=|\Delta_y|\ge\sqrt{(D^2-1)/2}>2$, with opposite signs. The continuous projected yaw can therefore be taken in $(-\pi/4,3\pi/4)$. Initially its cosine is positive and $|\Delta_y|/\Delta_x\le 1/\sqrt{D^2-2}<3/4$.

At $t_0$ put $X=|\Delta_x|$, $Y=|\Delta_y|$. If both endpoints have $x\ge0$ then $X\le1$ and $Y\ge\sqrt{D^2-2}$, so $X<3Y/4$. Otherwise the endpoint with $x<0$ has height $1-a$ with $0\le a\le1$, and the other endpoint has height $M+1$. There is a material point at height one with $x,z\in[0,1]$. Indeed connectedness gives points at heights decreasing to one from within the clear middle section, and compactness gives a limit. This point and the endpoint at height $M+1$ have horizontal separation at most $\sqrt2$. Both belong to the transported entrance tube. The [inclination calculation](WING_SPAN.md#inclination-at-a-bridge) thus gives $|w_y|\ge(M^2-2)/(M^2+2)\ge7/9$ for its axis $w$.

The linear functional $x-(w_x/w_y)y$ annihilates $w$. Its oscillation in that tube is at most $\sqrt2\sqrt{1+(w_x/w_y)^2}$. Comparing the lower endpoint with the point at height one bounds its $x$ coordinate below by $-9\sqrt2/7-4\sqrt2\,a/7$, since $|w_x/w_y|\le4\sqrt2/7$. The other endpoint has $x\le1$. Hence
$$
X\le 1+\frac{9\sqrt2}{7}+\frac{4\sqrt2}{7}a<\frac34(4+a)\le\frac34Y.
$$
The strict inequality is affine in $a$ and holds at both endpoints. Positivity of $\Delta_x+\Delta_y$ now gives $\Delta_y>0$ at $t_0$. The yaw exceeds $\arctan(4/3)$ there. Every yaw in the closed interval $[\arctan(3/4),\arctan(4/3)]$ thus occurs before $t_0$, with $|\Delta_z|\le1$ throughout. For $D\ge4$ the start yaw is also at most $\arcsin(1/\sqrt{15})$, since its sine is at most $1/\sqrt{D^2-1}$. The whole interval from $\arcsin(1/\sqrt{15})$ to $\pi/4$ is therefore compulsory.

The endpoint ordering at the exit is $\Delta_z>0$. To see this, let $A$ consist of the times when both endpoints are in the unit $z$ slab and $C$ the times when both are in the unit $x$ slab. Let $H$ be the closure of the times in neither. On $A$, $\Delta_x+\Delta_y$ is nonzero by the same wrong-slope argument as above. On $C$, $\Delta_y+\Delta_z$ is nonzero by the reflected argument. On $A\cap C$ both sums have the sign of $\Delta_y$, since $|\Delta_y|\ge\sqrt{D^2-2}>1$. Outside $A\cup C$ the two endpoints occupy opposite wings. Their three coordinate differences have the same sign and $|\Delta_y|\ge M$. On $H$ the transverse differences can also vanish in the limit, while both sums still have the sign of $\Delta_y$. These three closed sets cover the time interval. Pasting the sign of $\Delta_x+\Delta_y$ on $A$, $\Delta_y+\Delta_z$ on $C$, and $\Delta_y$ on $H$ gives a constant sign. The entrance sign is positive. At the exit $|\Delta_y|\le1$ and $|\Delta_z|\ge\sqrt{D^2-2}>1$, so $\Delta_z>0$.

The isometry $(x,y,z)\mapsto(1-z,M+2-y,1-x)$ reverses the corridor and gives the same compulsory yaw range starting at the other end. A weak exit placement can first be slid along the exit arm until it clears its corner cube. By the endpoint ordering just proved, the positive chord direction for this reversed passage is $p-q$ in material space.

The same yaw interval is compulsory at lengths just below four. Set $\mu=(M^2-2)/(M^2+2)$ in the height calculation. The resulting bound is $X\le 1+\sqrt2/\mu+a\sqrt{1-\mu^2}/\mu$. Its strict comparison with $3(M+a)/4$ holds at $a=0,1$ for $M=4$, so it holds at both endpoints for $M$ in a neighborhood of four by continuity. Affineness then gives it for all $0\le a\le1$ on the same neighborhood.

## A diameter bound from the corner contact

Suppose a marked chord has $D>\sqrt{33}$. Take its compulsory yaw $\pi/4$, and write $H=\Delta_x=\Delta_y$. Since $|\Delta_z|\le1$, we have $H>4$. The outer walls give $p_x\le1-H<0$ and $q_y\ge H>1$. The two closed arms in the horizontal projection cover the projected body. Their intersections with it are nonempty and by connectedness have a shared point. Thus some material point $b$ has $0\le b_x,b_y\le1$. Its height is below the upper elbow.

Let $s$ denote material longitudinal position in the transported entrance tube. In either world coordinate, a transverse difference contributes at most $\sqrt2$. Since $s_q>s_p$ and both $\Delta_x,\Delta_y>\sqrt2$, we have $w_x,w_y>0$. If $s_b\le s_p$, then $b_x-p_x\le\sqrt2$, contradicting $b_x-p_x\ge H-1>3$. Similarly $s_b\ge s_q$ contradicts $q_y-b_y\ge H-1>3$. At the unique point $f$ of the chord with longitudinal position $s_b$, the vector $f-b$ is transverse and has norm at most $\sqrt2$. But the functional $y-x$ has constant value along the chord, so
$$
H-2\ \le\ (f_y-f_x)-(b_y-b_x)\ \le\ \sqrt2\,|f-b|\ \le\ 2.
$$
This contradicts $H>4$ and proves $\operatorname{diam} B\le\sqrt{33}$. It holds for $M\ge4$ and at lengths in the same neighborhood just below four. The [length-transfer formula and endpoint argument](SEPARATION.md) give identical traversable classes at every $M\ge\sqrt{33}$.

### Both marked diagonals of a shorter diameter chord fit in their own slabs

Let $M\ge16/5$ and let the diameter $D>3$ satisfy

$$
D\le\sqrt{1+2(\sqrt{1+M^2}-1)^2}.
$$

At the first compulsory diagonal of a diametral pair, the entire body lies in the unit $z$ slab. At the reverse compulsory diagonal it lies in the unit $x$ slab. In particular both conclusions hold for $D\le9/2$ and $M\ge3999/1000$. The two marked poses here use the same material diameter pair. [Compulsory diagonals at shorter lengths](AXIAL_CHORD.md#the-compulsory-diagonal-down-to-clear-length-165)

At the lower mark the endpoints have projected differences $(H,H)$ and perpendicular difference of magnitude at most one. Set $h=\sqrt{(D^2-1)/2}$ so that $H\ge h>2$. The earlier endpoint satisfies $p_x\le1-H<0$ and $p_y\le1$. If another point $r$ protruded into the upper exterior wing, it would have $r_x\ge0$, $r_y\ge M+1$ and $r_z>1\ge p_z$. The diameter assumption would then fail because

$$
|r-p|^2>M^2+(H-1)^2
\ge M^2+(h-1)^2\ge D^2.
$$

For the last inequality use $D^2-(h-1)^2=h^2+2h\le M^2$. At $D\le9/2$, $h^2\le77/8$ and $h<25/8$ give $h^2+2h<127/8<(3999/1000)^2$. The strict perpendicular displacement covers the endpoint case of the displayed diameter criterion. Reversal gives the upper slab statement. [Lean scalar comparison](ChordHole.lean)

For a diameter in this range both marks can therefore be imposed in a common chord frame with their complete elbow masks. In addition to the two absolute masks, retain the diameter lens $B\subseteq\overline{B}(p,D)\cap\overline{B}(q,D)$ and the radially symmetric forbidden chord profile. This comparison uses two actual occurrences of the same chord.

### Both full slabs for every marked diameter above three

For $M\ge39/10$, let a compact connected body pass $K_M$ with diameter $D>3$. At either compulsory projected diagonal of the same diametral pair, the entire body lies in the corresponding perpendicular unit slab. In fact when $D\ge4$ the whole body stays strictly below the next elbow's height $M+1$ in the local corridor coordinates. [Compulsory diagonals at the shorter lengths](AXIAL_CHORD.md#the-compulsory-diagonal-down-to-clear-length-165)

For $3<D\le4$ the preceding short-diameter test applies. Its quantity $h=\sqrt{(D^2-1)/2}$ satisfies $h<11/4$, so $h^2+2h<13<(39/10)^2$. For $D\ge4$ write the local marked chord difference as $(H,H,Z)$ with $|Z|\le1$. Then $H\ge\sqrt{15/2}>5/2$. At this marked pose $p_x\le1-H<0$ and $q_y\ge H>1$. The closed pieces of the body given by $x\ge0$ and $y\le1$ cover it and are both present. Connectedness gives a corner point $b$ in their intersection. The global walls give $0\le b_x,b_y\le1$.

Orient the carried material tube axis $w$ so $s_q>s_p$. Both $w_x$ and $w_y$ are positive since the chord's two equal projected reaches exceed the transverse diameter $\sqrt2$. As $b_x-p_x$ and $q_y-b_y$ are both at least $H-1>\sqrt2$, the corner's material station $s_b$ lies between those of $p,q$. The point $f$ of the chord at that station has $|b-f|\le\sqrt2$. Its $y-x$ coordinate is the chord's constant $p_y-p_x$, and $b_y-b_x\le1$. Hence $p_y-p_x\le3$ and $p_y\le4-H$. In particular $H\le4$.

Any material point $r$ of height at least $M+1$ would have $r_x\ge0$, and thus
$$
|r-p|^2\ge(H-1)^2+(H+M-3)^2
\ge(H-1)^2+(H+9/10)^2\ge2H^2+101/100>D^2.
$$
The last step uses $D^2=2H^2+Z^2$. This contradicts diametrality. The local argument in the reversed corridor uses the same material pair with its order reversed. It applies to both compulsory diagonals, including when the actual motion has simultaneous protrusions elsewhere. [Scalar comparison in Lean](ChordHole.lean)

### Two full yaw arcs of one diametral chord

Suppose $M\ge3999/1000$ and $D\ge4$. Before the first chord endpoint reaches the upper elbow, there is a continuous portion of the motion of the diametral pair covering the projected yaws with $4/5\le\tan\alpha\le21/20$. The whole body stays strictly below height $M+1$ throughout this portion, in the lower perpendicular unit slab. The reversed motion gives another such portion with the same material chord. For $D\ge49/10$ the lower endpoint $4/5$ can be replaced by $2/3$.

Before the first endpoint reaches height $M+1$, both marked endpoints are in the perpendicular slab. The projected yaw starts below the lower endpoint and ends above $\arctan(4/3)$. For the shorter lengths here, the bounds $\mu>777/1000$, $\sqrt2<1415/1000$, and $\sqrt{1-\mu^2}<631/1000$ give the same strict endpoint estimate at $a=0,1$ in the [yaw proof](#the-yaw-of-the-marked-chord). Taking the first hit of the upper yaw and the last preceding hit of the lower yaw gives a portion remaining in the indicated closed angular interval. This applies with arbitrary angular backtracking.

At a time in that interval write the positive projected chord reaches as $X,Y$ and its perpendicular component as $Z$. We have $X,Y>1+\sqrt2$. In the $D\ge4$ case their squared lower bounds are $6000/841$ and $240/41$. For the extended lower yaw with $D\ge49/10$, use $Y^2\ge9204/1300$ and the previous lower bound on $X$. Thus a corner point $b$ has a material station between those of the endpoints by the same comparison as for the full marked diagonal. At that station take the point $f$ of the chord. Use the unit functional $y\cos\alpha-x\sin\alpha$, constant along the chord, and $|b-f|\le\sqrt2$. Since the functional at $b$ is at most $\cos\alpha$ and $p_x\le1-X$, we get
$$
p_y\le1+d-Y,\qquad d=(\sqrt2+\sin\alpha)/\cos\alpha .
$$

Writing $r=\tan\alpha$, the sum $d+\cot\alpha=\sqrt{2(1+r^2)}+r+1/r$ is at most four for $2/3\le r\le1$. Indeed $\sqrt{2(1+r^2)}\le(3+r^2)/2$, and $r+1/r-2=(1-r)^2/r\le(1-r^2)/2$ there. For $1\le r\le21/20$, it is less than $2051/1000+21/20+20/21<4.054$. Thus $G=M-d>\cot\alpha-55/1000$ and $G>89/100$. A material point of height at least $M+1$ would have distance from $p$ squared at least $(X-1)^2+(Y+G)^2$. Subtracting $D^2=X^2+Y^2+Z^2$ leaves at least $G^2+2YG-2X> (89/100)^2-(11/100)Y>0$, using $Y\le D<6$. This contradicts diametrality at every time in the selected portion. [Exact numeric comparisons in Lean](ChordHole.lean)

### A long diameter centered in a slightly wider square tube

Suppose $M\ge3999/1000$, $D\ge87/20$, and the body is contained in an infinite square tube of width $101/100$ whose axis is a diametral line. Then the passing volume is at most $1792315/10^6<9/5$.

Use the first marked diagonal of that pair. Write the positive projected differences as $(H,H)$, and set $\epsilon=p_y$, $d=1-q_x$. The transverse unit direction along $(1,-1,0)$ pulls back to a unit direction in the material square. Denote the transverse coordinate relative to the chord in that direction by $u$. Connectedness supplies a corner point with $x\ge0,y\le1$, so the difference $y-x$ at that point gives

$$
H-2+\epsilon+d\le\sqrt2\,u\le\frac{101}{100}\cos\delta,
$$

where $\delta$ is the angle from the nearest square diagonal to the pulled-back direction. The last bound is the support of the width-$101/100$ square. Thus $H\le301/100$, giving $D<4373/1000<9/2$. The full body is in the perpendicular unit slab at this pose by the preceding diameter theorem. Choose the sign of $z$ inside that slab so its difference $Z$ between the endpoints is nonnegative. The range $D\ge87/20$, together with $2H^2+Z^2=D^2$ and $Z\le1$, gives

$$
H\ge2993/1000,\qquad Z\ge895/1000,\qquad 0\le p_z\le1-Z .
$$

We also have $0\le\epsilon,d\le17/1000$, $\cos\delta\ge983/1000$, and $|\sin\delta|\le184/1000$. All endpoints are rounded outward. [Lean constants](ChordHole.lean)

In the common chord frame put $t=s/D$ and let $(u,v)$ be the perpendicular coordinates relative to $p$. The world coordinates at the mark are

$$
x=1-d-H+Ht+(u-Zv/D)/\sqrt2,\qquad
y=\epsilon+Ht-(u+Zv/D)/\sqrt2,\qquad
z=p_z+Zt+\sqrt{1-(Z/D)^2}\,v .
$$

The material reference square has width $101/100$ and is centered on the chord. Rotate its transverse coordinates by $\delta$ from the two square diagonals. The interval for $\sin\delta$ includes both signs. A reflection in the transverse diagonal swaps these signs and reverses the choice of perpendicular axis, so the same interval cover includes both orientations.

For each transverse grid cell the six world walls yield the two outward $t$ intervals of the lower elbow. They also intersect the diameter lens, which requires $1-\sqrt{1-(r/D)^2}\le t\le\sqrt{1-(r/D)^2}$ at transverse radius $r$. Remove the certified common chord gap using the upper bound on $r$ in that cell. The table of inward radii uses $D=87/20$ and offsets $i/320$ for $1\le i\le80$. Increasing $D$ preserves the disk condition at the same chord fraction by the inverse reach inequalities. The interval theorem extends each radius to all closer fractions. The transverse area times the remaining fraction length times the upper diameter bounds the volume for that cell. [Inverse disk and interval proof](AXIAL_CHORD.md#the-interval-at-a-fixed-transverse-radius)

Partition $Z$ into intervals and use $p_z\le1-Z$ to restrict the translation interval in each of them. The primary transverse grid $101^2$ gives cap $1806836/10^6$. The independent grid $127^2$ with different angular and translation partitions gives $1792315/10^6$. [Exact integer cover](poses/centered_diameter.cpp)

~~~sh
python3 results/orourke-3d-sofa/upper/poses/chord_ellipsoid.py --diameter-radii
c++ -O3 -std=c++17 results/orourke-3d-sofa/upper/poses/centered_diameter.cpp -o /tmp/sofa-centered-diameter
/tmp/sofa-centered-diameter
/tmp/sofa-centered-diameter --alternate
~~~

This tube hypothesis holds if the diameter is parallel to the entrance axis and its transverse coordinate is within $1/200$ of the entrance square center in each coordinate. It also holds if the sine of the angle to that axis is at most $1/1000$, and the two diameter endpoints have mean transverse coordinate within $1/500$ of the center in each coordinate. Indeed $D\le\sqrt{33}<23/4$, and the diameter lens confines each chord fraction to $[0,1]$. At any such fraction, the projected chord position in the entrance square is within $1/500+(23/4)(1/1000)/2=4875/10^6$ of the center in each coordinate. Thus projection into the entrance plane of the point's chord-perpendicular displacement has coordinates of magnitude at most $504875/10^6$, and norm below one. After the rotation aligning the two plane normals, the map from the chord plane into the entrance plane is a contraction with singular values one and $\cos\vartheta$, where $\vartheta$ is the angle of the axes. Its inverse differs from the identity in norm by $1/\cos\vartheta-1<2/10^6$. The transported chord-perpendicular coordinates consequently lie within $505/1000$ of zero in each coordinate. [Diameter and plane geometry](CORNER_COUPLING.md#exact-slices-in-a-frame-shared-by-the-marked-poses) · [Lean constants](ChordHole.lean)

## Choosing an angle for a point near the midpoint

Let $m$ be the material midpoint and $e=(q-p)/D$ the unit chord direction. At a compulsory yaw $\theta$ in the preceding interval, let $P$ and $Q$ be the positive $x$ and $y$ components of the transported $e$. Then
$$
 P\ge \frac{\sqrt{15}}4\cos\theta,\qquad Q\ge \frac{\sqrt{15}}4\sin\theta
$$
because $D\ge4$ and $|\Delta_z|\le1$. For a material offset $te+v$ with $v\perp e$, its $x$ contribution from $v$ is at most $|v|\sqrt{1-P^2}$, and its $y$ contribution from $v$ is at least $-|v|\sqrt{1-Q^2}$. These bounds use the projections of the two wall normals on $e^\perp$. The endpoint walls give $q_x\le1$ and $p_y\ge0$. Therefore $m+te+v$ is outside the corridor whenever
$$
 (D/2-t)P-|v|\sqrt{1-P^2}>1,\qquad
 (D/2+t)Q-|v|\sqrt{1-Q^2}>1. \tag{1}
$$
The point then has $x<0,y>1$, which is forbidden throughout $K_4$ regardless of $z$.

The following scalar assertion supplies the yaw needed in (1). For $s,u\ge0$ with $s^2=(49/100)(1-4u^2)$, one can choose $p_0=\sqrt{15}\cos\theta/4$, $q_0=\sqrt{15}\sin\theta/4$, with $\arcsin(1/\sqrt{15})\le\theta\le\pi/4$, so that
$$
 (2-s)p_0-u\sqrt{1-p_0^2}>1,\qquad
 (2+s)q_0-u\sqrt{1-q_0^2}>1. \tag{2}
$$
Let $c=20/29$, $d=21/29$, $n=u/d$ and $B=2+cn$. Cauchy–Schwarz gives $d\sqrt{1-p_0^2}+cp_0\le1$, and the same inequality for $q_0$. It suffices to choose $p_0>b_-=(1+n)/(B-s)$ and $q_0>b_+=(1+n)/(B+s)$. The denominators are positive.

First, $b_-^2+b_+^2<15/16$. On clearing denominators this is
$$
15(B^2-s^2)^2-32(1+n)^2(B^2+s^2)>0.
$$
With $T=2u\in[0,1]$ use $s^2=(49/100)(1-T^2)$, $B=2+10T/21$ and $1+n=1+29T/42$. The polynomial on the left has the following degree-four Bernstein coefficients after an affine change of variable on each interval.

| Interval | Coefficients in increasing order |
| --- | --- |
| $[0,3/4]$ | $82243/2000,\ 421361/14000,\ 83389493/4704000,\ 10182129/1568000,\ 3180238547/1229312000$ |
| $[3/4,1]$ | $3180238547/1229312000,\ 1184541263/921984000,\ 826308547/1037232000,\ 8764057/6482700,\ 627328/194481$ |

All are strictly positive. Second, $b_-<9/10$. After multiplying out this comparison it suffices to show
$$
\frac{9}{10}s+\frac{11}{21}u<\frac45.
$$
The squared left side is at most $(63/100)^2+(11/42)^2<(4/5)^2$ by Cauchy–Schwarz, using $(10s/7)^2+(2u)^2=1$.

Since $b_+\le b_-$, also $b_+^2<15/32$. Choose $p_0$ strictly between $\max(b_-,\sqrt{15/32})$ and $\min(9/10,\sqrt{15/16-b_+^2})$. The interval is nonempty by the two strict comparisons. Then $q_0=\sqrt{15/16-p_0^2}>b_+$. The resulting angle lies between $\arcsin(1/\sqrt{15})$ and $\pi/4$ since $p_0>\sqrt{15/32}$ and $p_0<9/10<\sqrt{14}/4$. This proves (2).

For any offset $te+v$ in the stated ellipsoid, set $s=4|t|/D$ and enlarge $4|v|/D$ to $u=\tfrac12\sqrt{1-(10s/7)^2}$. Use the yaw from (2) in the original passage for $t\ge0$ and in the reversed passage for $t<0$. Increasing the relevant direction component and decreasing the transverse offset can only increase each left side of (1). Thus each left side is strictly greater than $D/4$. At the selected pose the two forbidden inequalities have slack greater than $D/4-1$. Add any offset of norm at most $D/4-1$ to the chosen material point. Each Cartesian coordinate changes by at most that norm, so both strict inequalities persist at the same pose. The ellipsoid contains the ball of radius $D/8$, giving the stated midpoint ball after adding the padding.

## Consequences for opposite wings

At a pose with material in both exterior arms, every pair of points in opposite wings has distance greater than four. The union of the half-unit neighborhoods of all their midpoints is therefore missing from the body. If each wing has volume at least $a>0$, then by Brunn–Minkowski this union has volume at least
$$
\left[a^{1/3}+\tfrac12(4\pi/3)^{1/3}\right]^3.
$$
The midpoint set is in the transported entrance tube. Folding its half-unit neighborhood into that tube by reflection in each transverse coordinate preserves membership in the neighborhood and has multiplicity at most four almost everywhere. Hence at least one quarter of this missing volume is inside the material tube. For example, the earlier [wing mass estimate](TWO_ELBOWS.md#positive-mass-in-both-exterior-wings) at the trial volume $53/20$ implies more than $21/40$ of missing volume inside that tube. This geometric deduction can overlap other exclusions from the separate poses. Subtracting their full volume caps and this missing volume would require a bound on that overlap.

### A common ellipsoid for cross-wing chords

At a pose with simultaneous protrusions in $K_4$, every cross-wing chord has $y$ component at least four. Its ellipsoid contains a fixed world-aligned ellipsoid with $x,z$ semiaxes $1/2$ and $y$ semiaxis $\sqrt{73}/14$. The orientation of the chord may vary with the pair.

For a chord of unit direction $e$, its ellipsoid has equation
$$
\frac{64}{D^2}\left(|v|^2-\rho(v\cdot e)^2\right)\le1,\qquad \rho=\frac{24}{49}.
$$
Let $c$ and $s$ be the cosine and sine of the angle from the positive world $y$ direction to $e$, oriented toward the higher endpoint. Then $Dc\ge4$. Write the transverse part of $v$ as $(X,Z)$, with $X$ along the transverse projection of $e$, and let $Y$ be its world $y$ component. If that projection vanishes choose any transverse axes. With $\kappa=1/(1+\rho)=49/73$, the required comparison is
$$
c^2\left(X^2+Y^2+Z^2-\rho(sX+cY)^2\right)\le X^2+Z^2+\kappa Y^2.
$$
The $Z^2$ comparison follows from $c^2\le1$. Multiply the remaining difference by $1+\rho c^2$. It equals $(s(1+\rho c^2)X+\rho c^3Y)^2+\kappa s^2Y^2$, so it is nonnegative. The chord quadratic form is nonnegative since $0<\rho<1$ and $|e|=1$. Applying $64/D^2\le4c^2$ proves containment.

Consequently for opposite wing sets each of volume at least $a>0$, the union of these fixed world-aligned neighborhoods of their midpoints has missing volume at least
$$
\left[a^{1/3}+\left(\frac{\pi\sqrt{73}}{42}\right)^{1/3}\right]^3 .
$$
This is a three-dimensional bound before restricting to the material tube. A separate consequence holds inside the straight part. At a bridge, connectedness and compactness give points of the body at heights one and five with $x,z\in[0,1]$. Their chord also has $y$ component four. Its midpoint has world height three and belongs to the central transverse square. Reflecting the world-aligned ellipsoid into that square preserves membership in the ellipsoid and has multiplicity at most four. Its full $y$ range lies within the clear middle section. Hence the body omits at least $\pi\sqrt{73}/168$ of volume from the clear straight section at that pose.

The diameter and closed-ellipsoid bounds also hold for relaxed passages, by [shortening and covering](../extremal/RELAXATION.md#gaining-clearance-by-shortening-the-corridor). These ordinary passages carry a scaled copy of every marked material point, at clear lengths approaching the original length from below. The same upper end of the yaw range is available. For the ellipsoid bound, fix a putative point in the forbidden set and use the yaw chosen for its ellipsoid component before padding. At that specific yaw, the lower bounds on both wall margins, including the padding step, were strict. The chosen yaw also strictly exceeds $\arcsin(1/\sqrt{15})$, so it remains compulsory when the scaled chord length is slightly below four. Replace $D$ by the scaled length and every displacement by its scaled version. The projected component lower bounds $\sqrt{1-D^{-2}}\cos\theta$ and $\sqrt{1-D^{-2}}\sin\theta$ and the margin expressions vary continuously, so both violations persist for contractions sufficiently close to one.

The exact scalar estimates for the yaw, diameter and ellipsoids are checked in [ChordHole.lean](ChordHole.lean).
