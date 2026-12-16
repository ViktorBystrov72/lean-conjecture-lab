# A common material corner for the two turns of a long chord

Let $B$ be a compact connected passing body in $K_M$ with $M\ge4$ and diameter $D\ge45/8$. Fix a diameter chord $p,q$ and the square cross-section of the material entrance tube. Select a compulsory projected diagonal of the chord at each end, observing the upper turn in reversed corridor coordinates. The two diagonals impose restrictions in the **same** material square.

* Both chord endpoints lie within transverse $\ell^1$ distance $3/7$ of one common vertex of the material square.
* At both diagonals every material point in the world corner cube has transverse $\ell^1$ distance less than $1/7$ from the opposite vertex.
* The projections to the material square of the two signed unit corner normals have dot product at least $81/100$. The whole body is in the unit slab perpendicular to the bending plane at each of these chord diagonals.
* Any two of the marked corner points, including a pair from different bends, are less than $1/2$ apart in material space.

The square and its vertices are fixed in the material, even if the roll and translations differ between the two poses. These restrictions apply whether or not the body visits both exterior wings at a common time.

## A corner estimate at either diagonal

The [marked-yaw theorem](CHORD_YAW.md#the-yaw-of-the-marked-chord) and its endpoint ordering give the two poses. Work in the local lower-elbow coordinates at one of them, writing the chord in incoming order as $p',q'$. Thus the difference is $(H,H,Z)$, with $|Z|\le1$. The diameter assumption gives $H>391/100$. The [corner comparison](CHORD_YAW.md#a-diameter-bound-from-the-corner-contact), using the fixed entrance square carried along with the body, gives $H\le4$. Put $\epsilon=4-H<9/100$.

At the local pose use $n=(1,-1,0)/\sqrt2$. For any body point $b$ in the local corner cube, let $f=(1-\lambda)p'+\lambda q'$ share its material longitudinal level. The existence and order of this interpolation are as in the diameter proof. In particular the transported entrance tube's axial component along each local horizontal direction is positive with respect to the order of $p',q'$. A material point in the corner cube has $x\ge0,y\le1$, while $p'_x\le1-H$ and $q'_y\ge H$. Since $H-1>\sqrt2$, it has a longitudinal level strictly between the two chord endpoints.

The transverse vector $b-f$ satisfies
$$
|b-f|\le\sqrt2,\qquad n\cdot(b-f)\ge\sqrt2-\epsilon/\sqrt2,\qquad
|b-f-\sqrt2 n|\le\sqrt{2\epsilon}.
$$
Also $p'_y\le\epsilon$ and $b_y\ge1-\epsilon$, from comparing $y-x$ on the chord and in the corner cube. As in the [near-diameter calculation](DIAMETER_CAP.md#locating-the-diameter-chord-and-the-corner),
$$
\frac{2-2\epsilon-\sqrt{2\epsilon}}4
\le\lambda\le
\frac{2+\sqrt{2\epsilon}}{4-\epsilon}.
$$
At $\epsilon\le9/100$ these bounds imply $1/3\le\lambda\le2/3$.

Write $n_i$ for the two absolute components of the pulled-back corner normal on the entrance square. Choose temporarily the transverse signs so both are nonnegative, and use coordinates $v_i\in[0,1]$ with those signs. Then
$$
n_1+n_2\ge\sqrt2-\epsilon/\sqrt2>27/20,\qquad
|n_1-n_2|\le\sqrt{2\epsilon}<43/100.
$$
In particular $n_i>9/20$. The signed inequality on $b-f$ now gives
$$
\sum_{i=1}^2 n_i(f_i+1-b_i)\le\epsilon/\sqrt2 .
$$
All the terms in parentheses are nonnegative. Using $\lambda,1-\lambda\ge1/3$ and $n_i>9/20$ yields an $\ell^1$ distance from $(0,0)$ of less than $3/7$ for each chord endpoint, by the rational comparison $3(9/100)/[(9/20)\sqrt2]<3/7$. The same inequality gives an $\ell^1$ distance from $(1,1)$ of less than $1/7$ for $b$. This holds for every corner point at the pose.

## Comparison of the two poses

Each pose initially selected its own signs for the same square. Distinct vertices of a unit square have $\ell^1$ distance at least one, greater than twice $3/7$. A common chord endpoint cannot satisfy the estimate near two distinct vertices. Thus the signs chosen at the two poses agree, and their signed transverse normals lie in the same quadrant.

For each normal its components in that quadrant are at least $9/20$ and sum to at least $27/20$. The dot product of any two such pairs is at least $81/100$. Subtract $(9/20,9/20)$ from each pair. The remaining coordinates are nonnegative and their sum is at least $9/20$. Expanding the dot product and discarding the nonnegative product of the remainders gives the comparison.

## The entire unit slab is available

The diameter chord's transverse component in the fixed square has norm at most $3\sqrt2/7$, because both endpoints belong to the same corner triangle of radius $3/7$ in $\ell^1$. Let $e$ be its unit world direction in the local incoming order and $w$ the transported direction of the fixed material tube, with the corresponding sign. If $L$ is the positive longitudinal chord span, then $D^2=L^2+|d_\perp|^2$. Consequently
$$
|e-w|^2=2(1-L/D)\le 2|d_\perp|^2/D^2,\qquad |e-w|<4/25.
$$
The horizontal diagonal $m=(1,1,0)/\sqrt2$ has $|e-m|<19/100$. Indeed $e\cdot m=\sqrt{1-Z^2/D^2}>9/10$, so $|e-m|^2=2(Z/D)^2/(1+e\cdot m)<(19/100)^2$. Each transverse unit side vector $a_i$ has $|m\cdot a_i|\le|m-e|+|e-w|<35/100$. Meanwhile $n\cdot a_i>9/20$ in the chosen signs. Since $e_y=(m-n)/\sqrt2$, both $a_{i,y}$ are negative.

All material longitudinal levels are at most $s_{p'}+D$, by the diameter bound. For any point at this pose, compare its height with $q'_y=p'_y+H\le4$. The excess height is at most $D-L$ from the axial coordinate and $3/7$ from the transverse coordinates, since their $y$ slopes are negative and $q'$ has transverse $\ell^1$ distance less than $3/7$ from the chosen lower vertex. Also $D-L\le |d_\perp|^2/D<1/14$. The resulting height is below $9/2$. The second elbow begins at height at least five in these local coordinates. Thus the entire body is in the local unit perpendicular slab.

The same estimates can be made in the square of an exit tube carried back with the body. At these diameters the two terminal tube axes make small angles with the same chord. Their signed outward square diagonals are also constrained by the same world corner normal at either marked turn. The restrictions supply joint input for the section-window estimates with a common marked chord.

### Extending the common corner to diameter 5.5

For $D\ge11/2$ and $M\ge39/10$, both marks have their full unit slabs by the [general marked-diameter theorem](CHORD_YAW.md#both-full-slabs-for-every-marked-diameter-above-three). Choose the transverse signs to make the two coefficients of the marked corner normal positive. Use coordinates $v_i\in[0,1]$ in that signed square. Then the chord's midpoint has both coordinates less than $13/50$ at both bends. In particular the choice of low corner is the same in the material square at the two poses.

Indeed $H>3823/1000$ and $\epsilon=4-H<177/1000$. The estimates on the signed coefficients and the corner-point interpolation from the first part give $n_i>34/100$ and $\min(\lambda,1-\lambda)>26/100$. They use $\sqrt2>1414/1000$ and $\sqrt{2\epsilon}<596/1000$. If an unsigned coordinate of the midpoint were above $74/100$, the same coordinate of $f$ would exceed $2(26/100)(74/100)$. Its contribution to $\sum_i n_i(f_i+1-b_i)$ would exceed $\epsilon/\sqrt2$. The [corner constraint from the forbidden midpoint disk](AXIAL_CHORD.md#long-chords-stay-near-a-corner-of-the-material-tube) requires each midpoint coordinate to be below $26/100$ or above $74/100$. This proves the claimed common corner. [Numerical comparisons in Lean](ChordHole.lean)

The two endpoints have sum of transverse $\ell^1$ distances from that corner less than $26/25$. Their transverse difference has norm less than $92/125$, since each coordinate difference is bounded by the corresponding coordinate sum, which is less than $13/25$. On the entire chord the individual coordinate bounds are
$$
v_i(t) < \frac{13}{25}\max(t,1-t).
$$
These bounds keep the displacement, its direction, and the two individual transverse coordinates in the same material frame.

### A common directional restriction at length 4.9

Let $D\ge49/10$ be the length of a marked material chord, and let $n_1,n_2$ be the signed unit corner normals at its two compulsory diagonals, pulled back into the common material frame. Then
$$
n_1\cdot n_2>2(12/25)^2-1=-337/625 .
$$
In particular the projections of $n_1,n_2$ into the entrance square cannot occupy opposite signed sectors of the same square axis with transverse ratios at most $2/5$.

In the plane through the chord midpoint perpendicular to the chord, choose an actual material point by connectedness. Write $z$ for its displacement from the midpoint and $s=|z|>0$. The exact tube slice bounds $s\le\sqrt2/c$ with $c^2\ge1-2/D^2$ as above. At either mark the projected chord differences are $(H,H,Z)$ with $H\ge\sqrt{(D^2-1)/2}$ and $|Z|\le1$. Use $n=(1,-1,0)/\sqrt2$ and $j=n\times e$ in local world coordinates. The point's $x$ and $y$ coordinates are those of the chord midpoint plus $(n\cdot z-(Z/D)j\cdot z)/\sqrt2$ and $(-n\cdot z-(Z/D)j\cdot z)/\sqrt2$, respectively. At least one of $x\ge0$ and $y\le1$ holds. The endpoint bounds $p_x\le1-H$, $p_y\ge0$ therefore give
$$
n\cdot z+(|Z|/D)|j\cdot z|\ge\sqrt2(H/2-1).
$$
For $u=n\cdot z/s$, this implies $u+D^{-1}\sqrt{1-u^2}\ge c(H/2-1)$. The right side is greater than $(19/20)(339/200-1)$. On $-1\le u\le12/25$ the left side is at most $12/25+(10/49)(439/500)$, which is strictly smaller. For this comparison, use the tangent upper bound of $\sqrt{1-u^2}$ at $12/25$. The affine upper bound of $u+D^{-1}\sqrt{1-u^2}$ has positive slope there, and $439/500$ bounds the square root at that point. Thus $n_i\cdot(z/s)>12/25$ for both marks. Applying Cauchy–Schwarz to their sum gives the claimed dot-product bound.

Each $n_i$ is perpendicular to the chord, so the component along the entrance tube has squared magnitude at most $2/D^2$. Opposite signed sectors of transverse ratio at most $2/5$ would give transverse unit directions with dot product at most $-21/29$. It would follow that $n_1\cdot n_2\le200/2401-(2201/2401)(21/29)<-337/625$. This proves the sector exclusion for the marked chord. [Exact scalar margins in Lean](ChordHole.lean)

### One transverse direction common to both full yaw arcs

For a diametral chord with $D\ge49/10$ and $M\ge3999/1000$, the signed corner normals throughout the two [full-slab yaw arcs](CHORD_YAW.md#two-full-yaw-arcs-of-one-diametral-chord) with $4/5\le\tan\alpha\le21/20$ lie in a common open half-plane of the material chord's perpendicular plane. More precisely there is a single transverse unit vector $\nu$ with $n_\alpha\cdot\nu>17/100$ at every time on either arc. If $D\ge11/2$, the margin can be taken as $19/50$.

Use the same actual material point in the perpendicular plane of the chord's midpoint as in the preceding argument, and put $\nu=z/|z|$. At yaw $\alpha$, write $U=n_\alpha\cdot z$ and $V=j_\alpha\cdot z$, with $n_\alpha=(\sin\alpha,-\cos\alpha,0)$ and $j_\alpha=n_\alpha\times e$ in the local pose. Put $r=\tan\alpha$ and $L=\sqrt{D^2-Z^2}$. The x-coordinate of the point is $p_x+X/2+\sin\alpha\,U-\cos\alpha\,(Z/D)V$, and the y-coordinate is $p_y+Y/2-\cos\alpha\,U-\sin\alpha\,(Z/D)V$. With $p_x\le1-X$, $p_y\ge0$, and at least one of $x\ge0$ and $y\le1$, these give
$$
U\ge\min\left\{\frac L2r-\sqrt{1+r^2},\ \frac L{2r}-\sqrt{1+r^{-2}}\right\}
    -\max(r,r^{-1})\frac{|V|}{D} .
$$
The function $(L/2)s-\sqrt{1+s^2}$ increases for $s>0$, since the difference of the square roots over two arguments is at most their difference and $L/2>1$. Both $r$ and $r^{-1}$ are at least $4/5$, and their maximum is at most $5/4$. For $D\ge49/10$ we have $L/2>2398/1000$, so the minimum above exceeds $637/1000$. Also $|z|\le\sqrt2/c$, with $c>19/20$ from the chord-to-tube angle. Dividing by $|z|$ gives $n_\alpha\cdot\nu>17/100$. For $D\ge11/2$, use $L/2>2704/1000$ and $c>99/100$ from the [midpoint corner bound](AXIAL_CHORD.md#long-chords-stay-near-a-corner-of-the-material-tube). The same comparison gives $n_\alpha\cdot\nu>19/50$. The material point is fixed, so the bound holds over the two entire continuous time portions. [Exact scalar comparisons in Lean](ChordHole.lean)

### A connected test body for the two marked masks

The relaxation retaining both full diagonal masks of a single diametral pair and the complete forbidden-disk profile of that pair permits volume $20971883/9000000>233/100$. The following example has diameter four and is compact and connected. Its two marked masks actually coincide in material coordinates. A different chord in the example prevents a continuous passage.

Use material coordinates $(s,u,v)$ with $(u,v)\in[0,1]^2$ and define $a=141/100$, $b=11/10$, $r=51/100$ and $l(u,v)=\max(u,(u+v)/4)$. Let $B$ be the part of
$$
l(u,v)\le s\le4-l(u,v),\qquad (s\le a+u)\ \lor\ (s\ge4-a-u)
$$
that satisfies at least one of $s\le b$, $s\ge4-b$, $u\ge r$, and $v\ge r$. The pair $p=(0,0,0)$ and $q=(4,0,0)$ belongs to $B$. For any two points of $B$, let $q_0$ be the sum of the squared norms of their transverse coordinates. Those coordinates are nonnegative, so their transverse separation squared is at most $q_0$. Since $l(u,v)\ge(u^2+v^2)/4$, their longitudinal separation is at most $4-q_0/4$. Their squared distance is at most $(4-q_0/4)^2+q_0\le16$ for $0\le q_0\le4$. Thus the marked pair is diametral.

Place the body by the rigid map
$$
X=1+(s+u-4)/\sqrt2,\quad Y=(s-u)/\sqrt2,\quad Z=1-v.
$$
The outer walls hold by $u\le s\le4-u$ and $0\le v\le1$. The two interval alternatives imply $Y\le1$ or $X\ge0$ because $a<\sqrt2$. The covered body has $Y\le2\sqrt2<5$. In the reversed local corridor frame use $(X,Y,Z)\mapsto(1-Y,1-X,1-Z)$ after this placement. This is a proper rigid map preserving the lower L-shaped corridor and exchanging the endpoint order of the chord. Both full elbow masks impose the same pointwise restrictions in these material coordinates.

The disk profile for the chord $p,q$ is contained in $|s-2|<9/10$ and $u^2+v^2<(51/100)^2$. The axial claim uses the half-gap $2/\sqrt5$. For the radial claim, the [single-interval property](AXIAL_CHORD.md#the-interval-at-a-fixed-transverse-radius) says any nonempty forbidden band for a fixed radius includes the chord midpoint. The maximum available midpoint radius is $2(\sqrt{15}-2\sqrt2)/\sqrt{17}$, attained in the diagonal test as a supremum. It is below $51/100$ by $\sqrt{15}<3873/1000$, $\sqrt2>1414/1000$ and $\sqrt{17}>4123/1000$. The extra alternative in the definition of $B$ removes that whole cylinder. The two lobes of $B$ are connected. Every point in the left lobe can descend in $s$ to its convex portion with $s\le b$, since $l(u,v)\le1<b$ and the transverse alternatives stay satisfied along the descent when needed. Reflection in $s=2$ gives the right lobe. They meet at $(2,1,0)$.

For fixed $u,v$ outside the square $[0,r)^2$, the union length is $2(a+u-l)-2(a+u-2)_+$. In $[0,r)^2$ the removed length is $2(a+u-b)$ and the two intervals were disjoint there. The integral of $l$ over the unit square is $1/2+1/72$ by integrating $(v-3u)_+/4$. The resulting volume is
$$
|B|=2a-1/36-(a-1)^2-2(a-b)r^2-r^3=20971883/9000000 .
$$
For a quantitative family of additional chords, put $d=(139/50,4/5,4/5)$ and take the transverse prism with sloping longitudinal bounds
$$
A=\{11/100\le u\le1/5,\quad 0\le v\le1/5,\quad u\le s\le21/50-u\}.
$$
The disjoint sets $A$, $A+d/2$ and $A+d$ lie in $B$. On $A$ one has $v\le3u$ and $s\le b$. On $A+d/2$ the new u-coordinate is at least $r$ and the new s-coordinate is at most $181/100-u\le a+(u+2/5)$. On $A+d$ the upper bound on $s$ becomes $4-(u+4/5)$ and the right interval applies. The other longitudinal inequalities follow from the coordinate ranges. The common chord has $|d|^2=22521/2500>9$. By the [universal axial gap](AXIAL_CHORD.md#the-exact-axial-interval-from-1), a passing subset of $B$ must omit at least one point of every triple $x,x+d/2,x+d$ with $x\in A$. The three sets of missing translations cover $A$. This forces a volume loss of at least
$$
|A|=\frac15\int_{11/100}^{1/5}(21/50-2u)\,du=99/50000 .
$$
Thus every passing subset of this particular mask has volume at most $20954063/9000000<233/100$. This identifies a dynamical constraint missed by the single-chord relaxation. [Exact arithmetic in Lean](ChordHole.lean)

## An arc of slab directions forced before a slab switch

Suppose in addition that every pose is covered by at least one of the two [unit slabs](TWO_ELBOWS.md#transporting-the-material-axis-label). The projected slab normals in the material plane perpendicular to the diameter chord sweep a continuous arc of length at least
$$
\arccos\!\bigl(1/(D^2-1)\bigr)
-\arcsin(100\sqrt2/191)-\arccos(191/200)
$$
already between the first marked diagonal and the first subsequent time when the entire body fits in the upper slab. At $D=45/8$ the expression is about $23.1^\circ$ and increases with $D$. The reversed argument supplies such an arc starting from the other end.

To prove the claim, use a fixed corner point $b$ from the first marked diagonal. In material coordinates take $e$ along the diameter chord and let $c=(p+q)/2$. Decompose $b-c=t e+u$, $u\perp e$. At the marked pose $n\perp e$ and $f-c$ is parallel to $e$. Thus
$$
191/(100\sqrt2)\le n\cdot u\le |u|\le|b-f|\le\sqrt2 .
$$
The interpolation bounds give $|f-c|\le D/6$. Also $|(b-f)\cdot e|=|(b-f)\cdot(e-w)|\le\sqrt2(4/25)$. Consequently $D/2-|t|\ge D/3-\sqrt2(4/25)>8/5$.

For any unit slab containing the material, write its normal as $N=a e+\sqrt{1-a^2}\,h$, with $h$ a unit vector in $e^\perp$. The diametral endpoints give $|a|\le1/D$. Comparing the slab coordinates of $b$ to both endpoints yields
$$
|N\cdot(b-c)|+(D/2)|a|\le1
\quad\Longrightarrow\quad
\sqrt{1-a^2}\,|h\cdot u|+(D/2-|t|)|a|\le1 .
$$
In fact $|h\cdot u|\le1$, because
$(1-\sqrt{1-a^2})|h\cdot u|\le\sqrt2(8/45)|a|<(8/5)|a|$ for $a\ne0$, with equality of the first two expressions at $a=0$. Therefore every compatible projected direction lies in an interval on the unoriented direction circle centered at the perpendicular to $u$, of half-length at most $\arcsin(100\sqrt2/191)$.

At the marked first diagonal the projected lower slab normal is perpendicular to $n$. Its distance from the center of the interval is at most $\arccos(191/200)$ by the bound on $n\cdot u$. This marked pose is outside the upper slab because $p'_x<0$. By closedness and the cover hypothesis the first subsequent pose in the upper slab is in both, with the full preceding portion in the lower slab. The two material normals there are orthogonal. Their absolute projected dot product is at most $1/(D^2-1)$ after normalization, since each longitudinal component has magnitude at most $1/D$. In interval coordinates their separation is at least their unoriented angle. Hence the lower projected normal at the overlap has distance from the interval center at least that angle minus the interval half-length. It depends continuously on the poses in the entire preceding portion and traverses the claimed arc.

The lower bound on the length of this arc is positive by elementary strict comparisons. The first angle exceeds $17\pi/36$ using $\sin(\pi/36)\ge1/18$. The second is smaller than $\pi/4+\pi/30$ by the concavity lower bound for sine between $\pi/4$ and $\pi/2$. The third is smaller than $\pi/8$ by the half-angle formula. At each fixed longitudinal level the whole transverse section fits in a strip of width at most $D/\sqrt{D^2-1}$ for every direction of the arc. This follows by comparing two points at that level in the original unit slab. The arc constraint draws on all the times in the relevant portion of the passage.

## Exact slices in a frame shared by the marked poses

The same diameter chord gives an exact description of the containing tube in every plane perpendicular to the chord. Put $e=(q-p)/D$ in material coordinates and orient the material tube axis $w$ so $c=e\cdot w>0$. For normalized chord coordinate $t=(x-p)\cdot e/D$, diametrality implies $0\le t\le1$ for every material point. Its displacement $z=x-[(1-t)p+tq]$ belongs to $e^\perp$. Let $v_p,v_q\in Q$ be the square coordinates of the marked endpoints in the entrance tube, and put $v(t)=(1-t)v_p+t v_q$. Then the exact section of the infinite entrance tube in this plane, measured as a set of $z$, is the parallelogram
$$
A(Q-v(t)),\qquad A v=v-\frac{e\cdot v}{c}w\quad (v\in w^\perp).
$$
Indeed the orthogonal projection of $z$ to $w^\perp$ is the square coordinate of $x$ minus $v(t)$. The inverse of this projection on $e^\perp$ is $A$. The singular values of $A$ are $1$ and $1/c$. If the axes differ, the common perpendicular is fixed, and a unit vector in the plane of the two axes and perpendicular to $w$ is sent to a perpendicular unit vector to $e$ divided by $c$. For equal axes $A$ is the identity. The area of the parallelogram is $1/c$ for every $t$.

In the long-chord range above, $v(t)$ stays in the corner triangle of radius $3/7$ about the same vertex and $c^2\ge1-18/(49D^2)$. Thus every slice is in an affine translate of **one** parallelogram whose linear stretch of the material square is at most $(1-18/(49D^2))^{-1/2}$. The common marked endpoints give the translation $v(t)$ throughout the entire integral.

At a chosen marked diagonal write its local chord difference as $(H,H,Z)$, with either sign of $Z$. The two transverse axes in its chord frame may be taken as $n=(1,-1,0)/\sqrt2$ and $j=n\times e$. With transverse displacement $\sqrt2(u n+v j)$ and world position of the lower endpoint $p'$ the exact admissibility conditions use the coordinates
$$
\begin{aligned}
X&=p'_x+Ht+u-(Z/D)v,\\
Y&=p'_y+Ht-u-(Z/D)v,\\
Z_{\rm world}&=p'_z+Zt+(2H/D)v .
\end{aligned}
$$
The upper marked pose uses $1-t$ and its own pair $n,j$ in the same chord plane. The same parallelogram must satisfy both masks. Their corners have $-3\le p'_x\le1-H$, $0\le p'_y\le4-H$, and $p'_z,p'_z+Z\in[0,1]$. The body also omits the [ellipsoid around the chord](CHORD_YAW.md), which cuts a disk in each of these planes when that plane meets it. This reduces the large-diameter part of the volume bound to intersecting two affine corridor masks, one parallelogram, and a disk at each common $t$. It is a necessary condition on every trajectory, including those with overlapping wings.

For a corner point $b$, the transverse displacement from the point of the chord at the same **chord** coordinate is the projection of $b-f$ to $e^\perp$. In the normalized $(u,v)$ coordinates this yields $u\ge(H-2)/2$ and $u^2+v^2\le1$, since $n\cdot(b-f)\ge(H-2)/\sqrt2$ and $|b-f|\le\sqrt2$. Thus $|v|<3/10$ for $H>391/100$. Also $b_y-b_x\ge1-\epsilon$ in the corner cube, so $1-\epsilon\le X+Y\le1+\epsilon$. The endpoint obeys $-3\le p'_x+p'_y\le-3+2\epsilon$. Adding the two coordinate equations gives
$$
|t-1/2|\le\frac{\epsilon+(|Z|/D)|v|}{H}<3/80 .
$$
This bound is invariant under reversing the chord. Hence the longitudinal difference of any two marked corner points is at most $3\sqrt{33}/40$ in material length.

Their transverse square coordinates both lie in the corner triangle of $\ell^1$ radius $1/7$, so the norm of their difference is at most $\sqrt2/7$. The difference of the two interpolated square shifts is at most $(3/40)(3\sqrt2/7)$. Applying the same map $A$ with $c>99/100$ gives a transverse separation in the chord plane of less than $(35/198)\sqrt2$. Orthogonality to the chord now gives squared distance at most $297/1600+2(35/198)^2<1/4$. Thus both bends require corner contacts in a single small part of the material body.

The same frame separates the possible outer-wall contacts at both marks. For any material point of chord coordinate $t$, the displacement from its reference point on the chord has length at most $\sqrt2/c$ by the tube formula. Its horizontal coordinate contributions have magnitude at most
$$
\frac{\sqrt2}{c}\sqrt{1-(H/D)^2}
\le \frac{\sqrt{1+1/D^2}}{c}<26/25 .
$$
Here $c>99/100$ and $D\ge45/8$. Since $p'_y\ge0$ and $q'_x\le1$, this gives $Y\ge Ht-26/25$ and $X\le1-H(1-t)+26/25$. Thus every contact with $Y=0$ occurs at local $t<27/100$ and every contact with $X=1$ at local $t>73/100$. In the reversed pose exchange $t$ with $1-t$. The common central material band $3/10\le t\le7/10$ has clearance greater than $13/100$ from both of these outer planar walls at both marked poses. This restricts the possible material support points when the two pose masks are optimized together.

## Restriction at any square-tube pose

For $D\ge45/8$, any unit-square tube containing the body makes an acute or right axis angle $\alpha$ with the diameter chord satisfying $\sin\alpha<1/20$. This holds in particular for both terminal tubes and for a pose where the two unit slabs overlap.

Choose a fixed material corner point from a marked diagonal and decompose its displacement from the chord midpoint as $\tau e+R h$, with $e,h$ orthonormal. The preceding bounds give $R\ge191/(100\sqrt2)$ and $L=D/2-|\tau|\ge37D/80$. For the two orthogonal tube normals $N_i$ put $a_i=N_i\cdot e$, $b_i=N_i\cdot h$, and use index three for the tube axis. Comparing the three marked points in each unit slab gives
$$
|a_i|\le1/D,\qquad R|b_i|+L|a_i|\le1\quad(i=1,2).
$$
Indeed the two endpoint differences from the corner point give the larger absolute value $|R b_i+\tau a_i|+(D/2)|a_i|$. Squaring and using $L/D\le1/2$, with $S=|a_1|+|a_2|$, gives
$$
R^2(1-b_3^2)=R^2(b_1^2+b_2^2)\le 2-(3/2)L S.
$$
Since $e,h$ are orthogonal, $a_3 b_3=-(a_1 b_1+a_2 b_2)$. With $a_3^2\ge1-2/D^2$ and $R|b_i|\le1$, we get $R^2 b_3^2\le S^2/(1-2/D^2)$. Combining and using $S\le2/D$ proves
$$
\left(\frac{111D}{160}-\frac{2/D}{1-2/D^2}\right)S
\le 2-\frac{191^2}{20000}.
$$
The coefficient increases with $D$ on this range. At $D=45/8$ its product with $1/20$ is strictly greater than the right side, by rational comparison. Thus $S<1/20$ and $\sin\alpha=\sqrt{a_1^2+a_2^2}\le S$. The same computation for a triangle with $R=\sqrt2$ gives $S=0$ directly.

## A volume obstruction at diameter $287/50$

Already the first marked diagonal combined with this exact section formula and the forbidden ellipsoid gives
$$
 D\ge287/50=5.74\quad\Longrightarrow\quad |B|<15/8 .
$$
Assume this diameter range and reflect the local $z$ axis about $1/2$ if needed to make $Z$ positive in the marked-pose calculation. The entire body is in the local unit perpendicular slab by the earlier argument. The squared diameter and $H\le4$ give the outward intervals
$$
 3.9967\le H\le4,\qquad 0.9734\le Z\le1,\qquad
 5.74\le D\le5.74457 .
$$
Now $\epsilon\le0.0033$ in the marked corner calculation. It yields $\min(\lambda,1-\lambda)\ge47/100$ and $\min(n_1,n_2)>33/50$. For example, use $\sqrt{2\epsilon}<82/1000$ and $\sqrt2>1414/1000$ in the previous inequalities. Thus each endpoint has transverse $\ell^1$ distance at most $19/2500$ from the selected corner of $Q$. Consequently $c\ge499999/500000$, by $c^2=1-|d_\perp|^2/D^2$ and $|d_\perp|\le\sqrt2(19/2500)$.

Let $S_0$ be the smaller plane rotation from $w$ to $e$. The map $S_0^{-1}A$ stretches at most $1/c$ from the identity along its single stretch direction, so it changes each coordinate of a vector in $Q-v(t)$ by at most $\sqrt2(1/c-1)<3\cdot10^{-6}$. In the plane rotated back by $S_0^{-1}$ we may therefore replace the shifted square by the expanded square with both sides ranging over $[-0.007603,1.000003]$. Put $h=(a_1+a_2)/\sqrt2$ for its signed outward diagonal before rotation. The angle $\phi$ from $n$ to $S_0 h$ satisfies $\cos\phi\ge1-\epsilon/2-(1-c)$. The bound on $n\cdot h$ gives the first two terms. Projecting $h$ onto $e^\perp$ and rotating it by $S_0$ differ in norm by at most $1-c$, because they respectively contract and preserve the component in the two-axis plane. This proves the last term. In particular $|\sin\phi|\le0.058$ and $\cos\phi>0$. Swap the names of the two side vectors if needed to align the plane orientations.

Write the square's diagonal coordinates as $(u_0,v_0)$, so $u_0+v_0,u_0-v_0\in[-0.007603,1.000003]$. In the world chord frame the earlier coordinates $(u,v)$ are obtained from $(u_0,v_0)$ by the plane rotation of angle $\phi$. The incoming condition $0\le Y\le1$ and the outgoing condition $0\le X\le1$ give two affine intervals for $t$ with denominator $H$. Enclose them with the inequalities $-3\le p'_x\le1-H$, $0\le p'_y\le4-H$. Intersect each with $0\le t\le1$ and the interval from $0\le Z_{\rm world}\le1$, using $0\le p'_z\le1-Z$. Count overlap of the two resulting intervals twice. Finally delete the common interval about $t=1/2$ of half-width
$$
\left(\frac{17}{40}-\frac1{5.74}\right)
\sqrt{\max\left(0,1-\frac{2(u_0^2+v_0^2)}{(3(5.74)/8-1)^2}\right)} .
$$
This interval is in the excluded ellipsoid for every allowed diameter. The two coordinate systems differ only by a rotation, so their transverse squared distances from the chord agree.

The [verifier](poses/chord_slice_cap.cpp) encloses the expanded diamond in rational coordinate boxes and tests closed bins for $\sin\phi$. It maximizes over those bins **after** integrating. Each calculation uses the same orientation bin throughout its integral. It expands the remaining two intervals of $t$ outward and rounds the deleted radius downward. The volume factor relative to $dt\,du_0\,dv_0$ is $2D$, from the diagonal square coordinates. The reported bounds use integer arithmetic and outward rounding at $10^{-6}$.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/chord_slice_cap.cpp -o /tmp/sofa-chord-slice-cap
/tmp/sofa-chord-slice-cap 1000 32
/tmp/sofa-chord-slice-cap 1250 48
```

The calculations give $1871057/1000000$ and $1867387/1000000$, both below $15/8$. The rotation moves the transverse parallelogram, and the world wall estimates retain the actual chord and its longitudinal coordinate.

The common supremum for distant turns already applies at every clear length $M\ge287/50$. The [certified body](../README.md) gives volume greater than $15/8$ at each such length. Every near-maximizing sequence can therefore be chosen above $15/8$, so its diameters are strictly less than $287/50$. The [length transfer](SEPARATION.md#transferring-every-pose) applies to each member between any two such lengths. Taking suprema proves the equality. The separate [class statement](SEPARATION.md#the-endpoint-of-the-class-equivalence) holds for $M\ge\sqrt{33}$.
