# Longitudinal exclusion from the compulsory yaw of a chord

Let a compact connected body pass through $K_M$, where $M\ge16/5$. Mark any two material points $p,q$ at distance $D>3$. Use $t\in[0,1]$ for the coordinate on the segment from $p$ to $q$, ordered from the entrance, and measure transverse displacement in the plane perpendicular to that chord. Then

$$
\left\{(1-t)p+tq:\ |t-1/2|<\tfrac12\sqrt{\frac{D-3}{D+1}}\right\}
\cap B=\varnothing .
$$

The exclusion applies to individual chords regardless of the inclination of the entrance tube at any pose. In $K_4$ at a pose with material in both outside arms, every line containing material in **both** arms has total occupied length strictly less than $4(1-1/\sqrt5)$. The statement includes arbitrary gaps in the section and bounds the material in the central tube on that line together with the material in the two wings.

## The compulsory diagonal down to clear length $16/5$

For the disk argument it suffices that the projected chord yaw has passed $\pi/4$ at the first endpoint height $M+1$. Use the signed yaw and endpoint order from the [marked-chord proof](CHORD_YAW.md#the-yaw-of-the-marked-chord). At that first height both endpoints remain in the unit perpendicular slab. If both have nonnegative $x$, their horizontal $x$ difference is at most one and their $y$ difference has magnitude at least $\sqrt{D^2-2}>1$. Otherwise the point in the lower exterior wing has height $1-a$ with $0\le a\le1$. The same height and tube comparison in the marked-chord proof gives

$$
X\le1+\frac{\sqrt2}{\mu}+a\frac{\sqrt{1-\mu^2}}{\mu},
\qquad Y=M+a,\qquad
\mu=\frac{M^2-2}{M^2+2}.
$$

The upper bound on $X$ decreases with $M$, and $Y$ increases. At $M=16/5$ the upper bound is $1+(153+80a)\sqrt2/103$. It is strictly below $16/5+a$ at $a=0,1$, using $\sqrt2<14143/10000$, and hence throughout that interval. Thus $X<Y$, and the positive signed sum of the two projected components puts the chord yaw above $\pi/4$. The endpoint-order argument used to reverse the passage applies here because opposite exterior wings have height separation at least $M>1$. The starting yaw bound at each end supplies every angle below the diagonal whose two positive reach bounds exceed one. [Lean endpoint comparisons](ChordHole.lean)

## Excluded disks in the planes of the chord

For $0<\alpha<\pi/2$, write

$$
X=\sqrt{D^2-1}\cos\alpha,\qquad Y=\sqrt{D^2-1}\sin\alpha,
\qquad
A=\sqrt{1-X^2/D^2},\quad C=\sqrt{1-Y^2/D^2}.
$$

If $X,Y>1$, then the entire closed disk of transverse radius $r\ge0$ about $(1-t)p+tq$ is empty whenever

$$
(1-t)X>1+rA,\qquad tY>1+rC. \tag{1}
$$

The compulsory yaw theorem for $D>3$ supplies continuous projected directions from the entrance to the positive diagonal. In the entrance placement the two endpoint coordinates perpendicular to the entrance axis differ by at most one each. The initial yaw has sine at most $1/\sqrt{D^2-1}$, since the length of the projected chord is at least $\sqrt{D^2-1}$. This gives every $\alpha\le\pi/4$ satisfying $Y>1$, with both marked endpoints in the unit perpendicular slab. If $\alpha>\pi/4$, use the reversed passage and the angle $\pi/2-\alpha$. The same theorem orders the endpoints oppositely in this passage and the inequalities in (1) exchange roles. [Compulsory yaw theorem](CHORD_YAW.md#the-yaw-of-the-marked-chord)

At the selected pose the two positive horizontal components of the chord are at least $X,Y$ in the indicated order, since the perpendicular endpoint separation is at most one. Their normalized values are at least $X/D,Y/D$. The norms of the projections of the two wall normals to the chord plane are at most $A,C$, respectively. Write $x,y$ for the horizontal coordinates in the lower-elbow frame. The outer walls give $q_x\le1$ and $p_y\ge0$. At every point of the disk, $x\le1-(1-t)X+rA<0$ and $y\ge tY-rC>1$. This is the forbidden lower wedge, irrespective of the third coordinate. Pull it back to the material frame to obtain the exclusion.

At the midpoint take $\alpha=\pi/4$. This excludes the open disk in the midpoint plane with radius

$$
r(D)=\frac{D(\sqrt{D^2-1}-2\sqrt2)}{2\sqrt{D^2+1}}
$$

### Eliminating the yaw from the disk test

Let $a=(1-t)D$ and $b=tD$ be the axial distances from the test plane to the two ends of the chord. For $c>1$ and $r\ge0$ put

$$
F(c,r)=\frac{c+r\sqrt{c^2+r^2-1}}{c^2+r^2}.
$$

With $a,b>1$, the disk test (1) has a yaw with both strict wall margins exactly when

$$
F(a,r)^2+F(b,r)^2<1-D^{-2}. \tag{2}
$$

In fact $F(c,r)$ is the unique $p\in(0,1)$ with $cp-r\sqrt{1-p^2}=1$. To see this, put $d=c^2+r^2$ and $v=\sqrt{d-1}$. The two numbers $(c+rv)/d$ and $(cv-r)/d$ have squared sum one. Both are positive, since $c^2v^2-r^2=(c^2-1)d>0$. Substitution gives $c(c+rv)/d-r(cv-r)/d=1$. The signed reach is strictly increasing in $p$, so $F$ decreases in $c$ and increases weakly in $r$. If $a\le1$ or $b\le1$, the corresponding strict wall margin is impossible. [Lean checks the inverse and strict monotonicity](ChordHole.lean)

The two normalized projected reaches $P=X/D$ and $Q=Y/D$ lie on the circle $P^2+Q^2=1-D^{-2}$. To obtain both strict margins they must exceed $F(a,r),F(b,r)$, respectively. When (2) holds, add half its positive surplus to each squared threshold and take positive square roots. This gives the desired yaw. Its projected reaches $X,Y$ exceed one, as required for the compulsory-angle argument. Thus (2) tests the family of disk inequalities over the full available yaw range.

### The interval at a fixed transverse radius

The disk test has one interval of excluded stations at each fixed radius. Write $k^2=1-D^{-2}$ and, for $u>0$, put $\phi(u)=(1+r\sqrt{1-u})/\sqrt u$. At $u=P^2$ the test excludes the axial stations $s$ measured from the first endpoint with

$$
\phi(k^2-u)<s<D-\phi(u).
$$

The interval is nonempty exactly when $G(u)=\phi(u)+\phi(k^2-u)<D$. The function $G$ is symmetric about $k^2/2$ and strictly increases on $[k^2/2,k^2)$. Indeed for $0<v\le u$ and $u+v\le1$ one has $u(1-u)\ge v(1-v)$ by factoring their difference. Multiplying by the comparable squares gives $u^3(1-u)\ge v^3(1-v)$. In

$$
\phi'(u)=-\frac{1}{2u^{3/2}}-\frac{r}{2\sqrt{u^3(1-u)}}
$$

the first summand therefore strictly increases from $v$ to $u$ when $v<u$, and the second weakly increases. Apply this with $v=k^2-u$ to get $G'(u)>0$ above the midpoint. [Lean checks the comparison under the two squared reaches](ChordHole.lean)

If $G(k^2/2)\ge D$ the section is empty. Otherwise let $u_+$ be the unique upper root of $G(u)=D$. All angles giving nonempty intervals are parametrized by $k^2-u_+<u<u_+$. Their intervals form a connected union, since their endpoints depend continuously on $u$ and their interiors have a continuous parametrization by affine interpolation. The endpoints of the union are $\phi(u_+)$ and $D-\phi(u_+)$. Thus a monotone scalar root determines the entire radially symmetric exclusion profile from (1).

At $D=4$ this region has ambient volume greater than $41/50$. For each annulus with radii $(i-1)/2048$ and $i/2048$, certify an axial half-length $h_i$ at the larger radius by (2). This certifies the entire symmetric axial segment by the interval result, and decreasing the radius preserves exclusion. The sum of the annular volumes is $2\pi\sum_i h_i(2i-1)/2048^2$. Taking $h_i$ in multiples of $1/10000$ and using $\pi>157/50$ gives the lower bound $860043622549/1048576000000>41/50$. A missing-volume estimate for a particular candidate uses the intersection of this region with its pose mask.

~~~sh
python3 results/orourke-3d-sofa/upper/poses/chord_ellipsoid.py --profile-volume
~~~

### Scaling a certified disk over an interval of stations

Suppose the disk test at length $D_0$ certifies radius $r_0$ at axial fraction $1/2+a$. Its symmetric interval property gives the same radius for all $|t-1/2|\le a$. For every $D\ge D_0$ the radius
$$
\frac{D}{D_0}(r_0+1)-1
$$
is forbidden throughout this same fractional range. First scale the source disk by $D/D_0$ and keep its certified yaw at each fraction. The normalized reaches increase with $D$ and the projected normal lengths decrease. The strict wall margins permit an additional Euclidean displacement of radius $D/D_0-1$ on the scaled disk. This makes it possible to reuse a row of certified disk radii for all larger chord lengths.

For a world cell, write $q-p=d$, $C=(p+q)/2$, $X$ for a point of the cell and $D=|d|$. Its axial fraction from the midpoint is $d\cdot(X-C)/D^2$. Bounds $D_-^2\le D^2\le D_+^2$, $L\le |d\cdot(X-C)|\le U$, and $N\ge|X-C|^2$ put the whole cell inside the forbidden profile if $U/D_-^2\le a$ and
$$
(N-r^2)D_+^2\le L^2,\qquad r=\frac{D_-}{D_0}(r_0+1)-1,
$$
with $D_-\ge D_0$. The first inequality controls the axial offset and the second the perpendicular distance on the entire cell. This test complements the ellipsoid cell test when following actual support points through a range of placements.

### A larger forbidden ellipsoid

For $D\ge D_*=3999/1000$, define $\delta=D/D_*-1$. The closed chord-aligned ellipsoid with semiaxes

$$
\frac{3D}{16}+\delta,\qquad \frac D8+\delta,\qquad \frac D8+\delta
$$

about the chord midpoint is empty of material. The result uses the compulsory chord yaws for clear lengths $M\ge16/5$.

At $D=D_*$, check the rim of the unpadded ellipsoid by writing the absolute axial offset as $x=(3D_*/16)z$, $0\le z\le1$. Here the distance to the near end is $D_*/2-x$, the distance to the far end is $D_*/2+x$, and the transverse radius is $(D_*/8)\sqrt{1-z^2}$. On each closed subinterval in $z$, evaluate the near distance at the upper endpoint, and the far distance and the radius at the lower endpoint. By the monotonicity of $F$, these choices yield an upper bound in (2). Round the radicals in that bound outwards with integer square roots. On 24,576 intervals the check gives an upper bound of $93745/100000<14992001/15992001=1-D_*^{-2}$. The independent check uses 32,771 intervals and a rational half-angle tangent on each interval, verifying the two signed wall inequalities by exact squaring. The interior is included by monotonicity in the radius.

For larger $D$ use the same yaw for each corresponding scaled point. The normalized projected reaches weakly increase and the projected normal lengths weakly decrease. The two signed reaches before subtracting the wall unit are therefore strictly greater than $D/D_*$. Adding any Euclidean displacement of norm at most $\delta$ preserves both strict wall violations at that same yaw. The ellipsoid with augmented semiaxes is contained in this sum, by writing its point as the original ellipsoid point plus $\delta$ times the same unit-ball parameter vector.

~~~sh
python3 results/orourke-3d-sofa/upper/poses/chord_ellipsoid.py
python3 results/orourke-3d-sofa/upper/poses/chord_ellipsoid.py --alternate
~~~

### Stronger radii at chord length at least 4.9

For every marked chord of length $D\ge49/10$, the closed forbidden ellipsoid centered at its midpoint can be taken with axial and transverse semiaxes
$$
A(D)=D/4+10D/49-1,\qquad R(D)=19D/100+10D/49-1 .
$$
At $D=49/10$ these are $49/40$ and $931/1000$. The squared-threshold check in (2) on the whole rim has cap $951/1000<2301/2401=1-D^{-2}$. This check uses 8,192 closed axial intervals. The separate check of the two signed wall inequalities uses 11,003 intervals and a rational yaw parameter on each. For larger $D$, scale with the chord and then add clearance $10D/49-1$ by the padding argument above. Both new radii exceed the previous ones throughout $D\ge49/10$. The mandatory yaws come from the continuous passage and the test covers each complete cross-section of the ellipsoid. [Scalar comparison in Lean](ChordHole.lean)

There is also an algebraic certificate at the reference diameter. For normalized axial offset $z\in[0,1]$ take the squared yaw reaches
$$
P^2=\frac{2301}{4802}+\frac7{20}z,\qquad
Q^2=\frac{2301}{4802}-\frac7{20}z .
$$
They are positive and sum to $1-D^{-2}$. With $a=49/20-(49/40)z$, $b=49/20+(49/40)z$ and $r^2=(931/1000)^2(1-z^2)$, the two signed wall inequalities follow from $c^2p>1$ and $[(c^2+r^2)p+1-r^2]^2>4c^2p$, using $(c,p)=(a,P^2)$ and $(b,Q^2)$. The first inequality fixes the sign of the reach margin. The second has a positive left bracket since $r^2<1$. Lean proves all four polynomial margins by positive Bernstein coefficients on the two half-intervals and derives the strict signed comparisons for every $z$, including the join. [Algebraic yaw certificate in Lean](LongChord.lean)

### A convex forbidden profile with positive end radii

The same choice of squared yaw reaches gives a convex forbidden solid at $D=49/10$. Put $B=2301/2401$ and $c_0=49/20+7B/4$. For $0<p<1$ define
$$
g(p)=\frac{(c_0-7p/2)\sqrt p-1}{\sqrt{1-p}}.
$$
At normalized axial position $z\in[-1,1]$ the two wall reaches certify every radius strictly below $\rho(z)=\min(g(B/2+7z/20),g(B/2-7z/20))$. The identity $c_0-(7/2)(B/2+7z/20)=49/20-(49/40)z$ gives the first margin, and replacing $z$ by $-z$ gives the second.

The function $g$ is concave. Multiplying its second derivative by the positive factor $4p^{3/2}(1-p)^{5/2}$ gives
$$
(4c_0-21/2)p-c_0-3p^{3/2}.
$$
This expression is increasing on $[0,1]$ since its derivative is at least $4c_0-15>0$. Its value at one is $3(c_0-9/2)<0$. The minimum of the two concave radius functions is concave, so the solid of revolution with $|z|\le1$ and radius strictly below $\rho(z)$ is convex.

The following radii can be used with linear interpolation and reflection in $z=0$.

| $z$ | $0$ | $1/4$ | $1/2$ | $3/4$ | $1$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Radius | $24/25$ | $37/40$ | $41/50$ | $31/50$ | $27/100$ |

Each node has strict wall margins by exact polynomial comparisons in Lean. Concavity gives a strict margin between nodes. At every $D\ge D_0=49/10$, scale the reference solid and add the Euclidean ball of radius $D/D_0-1$ as above. The result is a convex forbidden region that contains both the padded ellipsoid and the scaled piecewise-linear profile with the radial padding. Thus a cell can use either of these tests at each vertex, provided all tests refer to the same actual chord. Convexity uses the common region containing the certified pieces. [Node reach checks in Lean](LongChord.lean)

### Controlling chord direction from its material midpoint

Write $w$ for the axis of the carried entrance tube. A chord with material midpoint transverse coordinates $(u_c,v_c)$ in $[-1/2,1/2]^2$ has transverse endpoint differences satisfying
$$
|u_q-u_p|\le1-2|u_c|,\qquad |v_q-v_p|\le1-2|v_c|.
$$
For either coordinate the two endpoints are its midpoint plus and minus half their separation. Both are in $[-1/2,1/2]$, which gives the displayed bound. Therefore the acute angle $\gamma$ between the chord and the tube axis satisfies
$$
D\sin\gamma\le\sqrt{(1-2|u_c|)^2+(1-2|v_c|)^2} .
$$
For a test displacement from the chord midpoint, write $a$ for its absolute component along the tube and $b$ for its transverse norm. Its absolute component along the chord is at least $(a\cos\gamma-b\sin\gamma)_+$ and at most $a+b\sin\gamma$. These inequalities give ellipsoid and radial-profile membership bounds uniform over the endpoint choices for that midpoint. In a height-extrema comparison, the midpoint height is $(m+H)/2$, so one can partition only $m,u_c,v_c$ to control those bounds. This keeps the relation between the chord's tilt and its position in the material square.

### Long chords stay near a corner of the material tube

For any passing body and any chord of length at least $11/2$, its material midpoint satisfies $|u_c|,|v_c|>6/25$. At every fractional station $9/20\le t\le11/20$, its transverse coordinates satisfy $|u(t)|,|v(t)|>19/100$, and they stay in the same signed quadrant over this whole band.

Let $c=\cos\gamma>0$. The affine plane perpendicular to the chord at fraction $t$ contains a point of the body, since the chord's two endpoints belong to a connected set. In the tube, a displacement in that plane with material transverse difference $v$ has longitudinal component $-e_\perp\cdot v/c$, where $e_\perp$ is the transverse component of the chord's unit direction. Its squared length is at most $|v|^2/c^2$. The farthest transverse vertex of the unit square from $(u(t),v(t))$ therefore gives the necessary inequality
$$
c^2r(t)^2 < (1/2+|u(t)|)^2+(1/2+|v(t)|)^2
$$
whenever a closed forbidden disk of radius $r(t)$ is available at this plane. The inequality is strict because the actual body section contains a point outside that closed disk.

At $D_0=11/2$, the exact diagonal certifies radius $63/50$ at $t=1/2$. The two normalized reaches are at least $695/1000$, and with this lower reach the strict squared wall comparison is checked in Lean. The rational yaw with half-angle tangent $3/8$ certifies radius $123/100$ at $t=9/20$. The cosine and sine are $55/73$ and $48/73$, and $983/1000$ is a lower bound for $\sqrt{1-D_0^{-2}}$. Both reaches satisfy the strict wall margins at these rational lower values. Symmetry and the single-interval property cover $9/20\le t\le11/20$. The scaling argument keeps both radii for larger $D$.

Starting with $|u_c|,|v_c|\ge0$, use $c^2\ge1-2/D_0^2$ and the midpoint radius. Since the other transverse square coordinate contributes at most one to the farthest-distance sum, this gives $|u_c|,|v_c|>19/100$. Each improvement to a lower coordinate bound $b$ improves the chord cosine bound to $c^2\ge1-2(1-2b)^2/D_0^2$. Two further applications give $23/100$ and then $6/25$. With that last cosine bound and the radius $123/100$, the fractional band gives both coordinates above $19/100$ in magnitude. Their affine interpolation is continuous and therefore keeps their signs. [Wall margins and numerical comparisons in Lean](LongChord.lean)

~~~sh
python3 results/orourke-3d-sofa/upper/poses/chord_ellipsoid.py --long
python3 results/orourke-3d-sofa/upper/poses/chord_ellipsoid.py --long-alternate
~~~

## The exact axial interval from (1)

At $r=0$, some $X,Y>1$ on the prescribed circle satisfy (1) precisely when

$$
\frac1{(1-t)^2}+\frac1{t^2}<D^2-1,\qquad 0<t<1 .
$$

Necessity follows by squaring the strict lower bounds for $X,Y$. For sufficiency add half the positive surplus to each of their squared lower bounds, then take positive square roots. Multiply the displayed inequality by $z^2$, where $z=t(1-t)>0$. Its difference factors as

$$
(D^2-1)z^2+2z-1=\big((D+1)z-1\big)\big((D-1)z+1\big).
$$

The second factor is positive. The condition is therefore $t(1-t)>1/(D+1)$, which gives the stated interval. The endpoints of the interval are outside this strict test.

If a section on a fixed line has extremes a distance $D>3$ apart, its occupied length is at most

$$
L(D)=D\left(1-\sqrt{\frac{D-3}{D+1}}\right)
=\frac{4}{1+D^{-1}+\sqrt{1-2D^{-1}-3D^{-2}}}.
$$

It is strictly decreasing for $D>3$. For $u=D^{-1}\in(0,1/3)$, the derivative of $u+\sqrt{1-2u-3u^2}$ is $1-(1+3u)/\sqrt{1-2u-3u^2}<0$. When a line contains a point with $x<0$ and a point with $z>1$ at the same pose, the corresponding heights satisfy $y\le1$ and $y\ge M+1$. The two points have different $x$ coordinates, since the upper-wing point has $x\ge0$. Thus the extreme span on the line exceeds $M\ge4$, giving $L(D)<L(4)$ as claimed. [Lean scalar interval proof](ChordHole.lean)

For the converse form, let a section have occupied length greater than $u$, with $2<u<3$. Its span is less than

$$
\frac{u}{4}\left(1+\sqrt{\frac{u+6}{u-2}}\right).
$$

For span $D>3$, the inequality $u<L(D)$ gives $D-u>D\sqrt{(D-3)/(D+1)}$. Square the positive left side and rearrange to obtain $2(u-2)D^2-u(u-2)D-u^2<0$. The displayed span cap is the positive root. The polynomial is negative at $D=3$, so smaller spans satisfy the cap as well.

In $K_4$, every segment joining two such points misses all body material on that segment at heights

$$
\frac{7-\sqrt5}{2}<y<\frac{5+\sqrt5}{2}.
$$

Indeed, the omitted chord fractions include $(a,1-a)$ for $a=(1-1/\sqrt5)/2$. The lower and upper endpoint heights lie in $[0,1]$ and $[5,6]$. The height at fraction $a$ is at most $(1-a)+6a=1+5a$, and the height at fraction $1-a$ is at least $5(1-a)$. On a line that carries material in both wings, this removes the entire indicated middle band from that same line.

### A volume deficit in the convex hull of a passing body

Let $K=\operatorname{conv} B$ and $D=\operatorname{diam}B>3$. The universal midpoint exclusion gives
$$
|K|-|B|\ge \min\!\left(1,\frac{3}{2(D-3)}\right)\left(1-\frac3D\right)^3|K| .
$$
For $D=4$ the lost fraction of the convex hull is at least $1/64$. This bound applies without a symmetry assumption.

Choose diameter endpoints $p,q$ and a length $3<\ell<D$. Let $v=(\ell/D)(q-p)$ and $A=(1-\ell/D)K+(\ell/D)p$. Every $x$ in $A$ has $x+v$ in $K$, by replacing $p$ by $q$ in that convex combination. Its midpoint $x+v/2$ is also in $K$. A passing body cannot contain all three points. The width of $A$ in the direction of $v$ is $D-\ell$.

Choose a part $A'$ of $A$ in a slab of width $\ell/2$ perpendicular to $v$ with volume at least $\min(1,\ell/(2(D-\ell)))|A|$. Such a slab exists because the superlevel sets of the slice-area function of $A$ are intervals, by planar Brunn–Minkowski. If the desired width is smaller than $D-\ell$, select an interval of that width containing the greatest slice areas. Its average slice area is at least the overall average. The three sets $A'$, $A'+v/2$ and $A'+v$ are disjoint up to their common boundary planes. For every $x\in A'$ at least one of $x,x+v/2,x+v$ belongs to $K\setminus B$. Integrating this condition gives $|K|-|B|\ge|A'|$. The homothety gives $|A|=(1-\ell/D)^3|K|$, and taking $\ell\downarrow3$ proves the bound.

## A volume bound for large diameters

If $D=\operatorname{diam}B\ge567/100$, then $|B|<15/8$. Use the first marked diagonal of a diameter chord together with (1). The missing disks are imposed within the same spatial mask as the corridor walls.

At that diagonal use the frame with chord difference $(H,H,Z)$, $Z\ge0$, reflecting the perpendicular coordinate about $1/2$ if needed. The entire body is in the perpendicular slab because $D\ge45/8$. Take $p$ first in the entrance order and put $\epsilon=4-H$. The two planar walls and the corner comparison yield

$$
0\le p_y\le p_x+3\le\epsilon,\qquad
0\le p_z\le1-Z,\qquad
D^2=2H^2+Z^2,\quad H\le4,\quad D^2\le33.
$$

In the carried entrance square choose signs so that the pulled-back diagonal normal $n=(1,-1,0)/\sqrt2$ has positive transverse components. Let $n_*$ be a common positive lower bound for those components. At a corner point $b$ take the point $f=(1-\lambda)p+\lambda q$ of the chord sharing its entrance longitudinal station. The corner comparison gives

$$
\begin{aligned}
\min(n_1,n_2)&\ge\tfrac12\big(\sqrt2-\epsilon/\sqrt2-\sqrt{2\epsilon}\big),\\
\lambda&\ge(2-2\epsilon-\sqrt{2\epsilon})/4,\qquad
\lambda\le (2+\sqrt{2\epsilon})/(4-\epsilon).
\end{aligned}
$$

Here one can set $n_*$ equal to the indicated lower bound, or use a smaller outward rounded value. Let $w_*>0$ be a common lower bound for $\lambda,1-\lambda$. The same comparison bounds the weighted transverse square coordinates of $f$ by $\epsilon/\sqrt2$ in the direction $n$. Thus for the two endpoints, with square coordinates $v_p,v_q\in[0,1]^2$,

$$
(1-\lambda)\|v_p\|_1+\lambda\|v_q\|_1
\le\frac{\epsilon}{\sqrt2\,n_*}.
$$

It follows that $\|v_p\|_1+\|v_q\|_1\le E=\epsilon/(\sqrt2\,n_*w_*)$. In particular, $\|v_q-v_p\|_2\le E$. At every station $t$, the interpolated shift $v(t)=(1-t)v_p+t v_q$ satisfies $\|v(t)\|_1\le E\max(t,1-t)$. [Corner and full-slab proof](CORNER_COUPLING.md#a-corner-estimate-at-either-diagonal) · [Lean shift inequality](ChordHole.lean)

Let $c$ be the positive cosine between the entrance axis and the chord, so $c^2\ge1-E^2/D^2$. The exact transverse section of the infinite entrance tube in the chord plane is an affine image of the square shifted by $-v(t)$. Rotate the chord plane back to the entrance plane by the rotation between their normals. By the exact tube formula, the map after this rotation differs from the identity by operator norm $1/c-1$. The error on a shifted square vector is thus at most $\delta=\sqrt2(1/c-1)$. In diagonal coordinates $(u,v)$ of this reference plane let the two side coordinates of the transverse displacement be $u+v,u-v$. Then

$$
-E-\delta\le u\pm v\le1+\delta,\qquad
(-u-v-\delta)_++(-u+v-\delta)_+\le E\max(t,1-t).
$$

For the second bound, each negative deficit needs at least that much shift from the corresponding coordinate of $v(t)$. A positive lower bound $d_*$ on the sum of the deficits with $E>0$ thus removes the central interval of half-width $\max(0,d_*/E-1/2)$ in $t$. If $d_*>E$ the entire line is excluded. [Exact chord-plane tube section](CORNER_COUPLING.md#exact-slices-in-a-frame-shared-by-the-marked-poses)

The positive square diagonal makes angle $\phi$ with the chord-plane normal $n$ after transport by the rotation between the axes. Its dot product with $n$ is at least $1-\epsilon/2-(1-c)$. The term $1-c$ accounts for the difference between orthogonal projection and this rotation. Hence $\cos\phi>0$ and $\sin^2\phi\le\epsilon+2(1-c)$. Order the square sides to align the bases and rotate $(u,v)$ by $\phi$ to obtain $(U,V)$ in the marked frame. The spatial coordinates are

$$
X=p_x+Ht+U-(Z/D)V,\quad
Y=p_y+Ht-U-(Z/D)V,\quad
Z_{\mathrm{world}}=p_z+Zt+(2H/D)V .
$$

The two planar intervals correspond to $0\le Y\le1$ and $0\le X\le1$. Both share the outer limits $Y\ge0,X\le1$. In particular $p_y\le4-H$ and $p_x\le1-H$ can be used without losing the shared factor $H$ in the lower interval endpoints. Both intervals also have $0\le Z_{\mathrm{world}}\le1$. Diametrality bounds distances from both $p$ and $q$ by $D$. At transverse radius $r=\sqrt{2(u^2+v^2)}$ this requires

$$
1-\sqrt{1-r^2/D^2}\le t\le\sqrt{1-r^2/D^2}.
$$

These are joint conditions in the same $(t,u,v)$ coordinates as the missing disks.

### Exact enclosure

The checker covers intervals for $D,Z,p_z/(1-Z)$ and $\sin\phi$, using any offset fraction at $Z=1$ where $p_z=0$. It uses $Z^2\ge D^2-32$ and updates the intervals for $H,D$ from the displayed relations. After fixing one such parameter box, it covers the expanded transverse square by closed grid boxes in $(u,v)$. All positions and parameters in a box are enclosed by integer bounds at scale $10^6$. The chord circle lengths and the geometric errors use integer square roots. Coordinates with negative numerators are divided with the denominator endpoints in the appropriate order.

For a radius upper bound $r_*$ on a transverse grid box, use (1) at that radius. At fixed rational half-angle tangent in $[0,\sqrt2-1]$, cosine and sine are rational. Round the two reaches down at the smallest diameter of the box, and round the projected normal lengths up. The true reaches grow with $D$ and the projected normal lengths decrease with $D$. Keep a yaw when both rounded reaches exceed one. Include the exact diagonal via an outward square-root bound. Compute the excluded open interval by rounding its lower endpoint up and its upper endpoint down, and add its reflection in $t=1/2$. Merge overlapping intervals and keep the centered component. Merging at a shared endpoint may leave finitely many permitted points on the line, of zero length.

Intersect the outward planar intervals with the common slab, the diameter constraint and both outer walls. Remove the greater of the two certified centered gaps from the yaw and shift arguments. Count the union of the resulting two windows by subtracting their overlap once. The sum of the upper lengths times transverse box areas, multiplied by the upper bound on the Jacobian $2D$, gives the cap for the entire parameter box. Take the largest such integral over the parameter boxes. [Integer enclosure](poses/chord_yaw_cap.cpp)

    c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/chord_yaw_cap.cpp -o /tmp/sofa-chord-yaw-cap
    /tmp/sofa-chord-yaw-cap
    /tmp/sofa-chord-yaw-cap --alternate

The two partitions give $1867967/10^6$ and $1840866/10^6$. Each is below $15/8$.

### A smaller diameter ceiling at volume 2.30

For $M\ge39/10$ and $D\ge141/25$ the volume is at most $2277894/10^6<23/10$. Thus every passing body of volume at least $23/10$ has diameter less than $141/25$. The [full-slab theorem](CHORD_YAW.md#both-full-slabs-for-every-marked-diameter-above-three) supplies the marked pose throughout this diameter range. The [common corner at diameter $5.5$](CORNER_COUPLING.md#extending-the-common-corner-to-diameter-55) gives an endpoint transverse sum bound $26/25$, a transverse difference bound $92/125$, and each station coordinate bounded by $(13/25)\max(t,1-t)$. Use the first bound for the tube shift and the second for the cosine of the chord-to-tube angle.

For outward lower bounds $d_1,d_2$ on the individual negative transverse deficits, the two station-coordinate bounds give a further excluded centered gap of half-width $(25/13)\max(d_1,d_2)-1/2$ when it is positive. This gap and the earlier sum-deficit gap can both be used in the same chord-plane integral. The wider diameter range includes boxes for which the perpendicular chord component $Z$ has lower bound zero. In such a box a positive lower bound $L$ on the required value of $Zt$ forces $t\ge L/Z_{\max}$ when $Z_{\max}>0$. A required value above zero at $Z_{\max}=0$, or a negative upper bound on the required value, excludes the line. These cases keep the division outward even at zero perpendicular slope.

The two exact partitions give $2277894/10^6$ and $2275239/10^6$.

~~~sh
/tmp/sofa-chord-yaw-cap --high-volume
/tmp/sofa-chord-yaw-cap --high-volume --alternate
~~~

### Scope and transfer

The same compulsory yaw proof works for $M\ge3999/1000$. At the first endpoint height $M+1$, the lower bound $(M^2-2)/(M^2+2)$ on the tube-axis component is at least $777/1000$. In the yaw comparison with $(3/4)(M+a)$, an upper bound on the horizontal separation is $1+(283/200)/(777/1000)+a(63/100)/(777/1000)$. The strict comparison holds at $a=0,1$ for $M=3999/1000$ and therefore throughout the interval and at greater lengths. The marked slab argument bounds the greatest height at the diagonal below $9/2$ as before. [Yaw endpoint comparison](CHORD_YAW.md#the-yaw-of-the-marked-chord)

For a relaxed body at $M\ge4$, approximate with connected polycubes carrying passages at shorter lengths tending to $M$. Their diameters converge to the original diameter. Diametral pairs and their marked diagonal poses have a convergent subsequence, since the rotations are compact and the marked positions of the first endpoint are bounded. The limiting pose retains the closed slab and wall constraints. The strict inequalities in (1) persist for approximating points and corresponding chord fractions, so the excluded open intervals apply to the limit. The same geometric enclosure therefore bounds the relaxed body. [Relaxed passage approximation](../extremal/RELAXATION.md#gaining-clearance-by-shortening-the-corridor)

The certified lower construction carries volume above $15/8$ at every length considered here. When comparing any two lengths at least $567/100$, near-maximizing bodies can therefore be chosen to have diameter strictly below $567/100$. The length-transfer formula carries these bodies between the two corridors with continuity at every pose. Taking suprema gives the same stabilized value for all such lengths. The equivalence of the full traversable classes at all lengths at least $\sqrt{33}$ is a separate result. [Length transfer](SEPARATION.md#transferring-every-pose)
