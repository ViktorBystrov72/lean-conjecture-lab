# Upper volume bounds at a bridge with small inclination

Let a compact connected body have an ordinary or relaxed passage through $K_4$. At a pose in the closure of the times with both exterior wings occupied, let $k$ be the absolute $y$ component of the transported entrance-tube axis. The following bounds hold.

| Inclination at that pose | Upper bound on the volume |
| --- | --- |
| $k\le4/5$ | $V<47/25=1.88$ |
| $k\le203/250$ | $V<119/50=2.38$ |
| $k\le1637/2000$ | $V<236/125=1.888$ |
| $k\le331/400$ | $V<237/100=2.37$ |

In particular every such pose of a body matching the certified lower bound has $k>1637/2000$. A body of volume at least $2.37$ has $k>331/400$. These tests use no angular sector assumption for either bend. The long-chord hole used in the estimate follows from the whole passage.

## Horizontal coordinates and the shared displacement

Take the orientation of the tube axis with positive $y$ component. Put $\eta=\sqrt{1-k^2}$ and let $n=(n_x,n_z)$ be its horizontal direction, so $w=k e_y+\eta n$. The [bridge geometry](WING_SPAN.md#inclination-at-a-bridge) gives $k\ge7/9$. Connectedness supplies points $p,q$ at heights one and five in the closed middle square tube. These facts persist at a limiting bridge by compactness of the body. At a bridge, lower-wing points have $0\le y\le1$ and $0\le z\le1$. Upper-wing points have $5\le y\le6$ and $0\le x\le1$. For a limiting bridge at least one point satisfies each of these closed layer restrictions.

Let the material transverse square be $Q=[-1/2,1/2]^2$. For fixed world height $y$, write the horizontal coordinates of a point of the carried tube as
$$
X(y,v)=b+y\,\frac{\eta}{k}n+A v,\qquad
A_x=n_x h/k-n_z j,\qquad A_z=n_z h/k+n_x j ,
$$
where $h,j$ are perpendicular unit vectors in material transverse coordinates. To derive this, resolve the transported transverse vector in the directions $kn-\eta e_y$ and the horizontal vector $(-n_z,n_x)$. Holding $y$ fixed induces an additional shift along $w$ and multiplies the $n$ component by $1/k$. Thus the map from the material coordinates $(s,v)$ to $(y,v)$ has volume factor $k$. The volume element in the latter coordinates is $dy\,dv/k$.

Reflect the horizontal coordinates about the midplanes of the world square if necessary to make both components of $n$ nonnegative. The bounds below depend on the core square and each wing's transverse unit interval, which the reflections preserve. The long-chord hole is invariant under these horizontal reflections as well. By the symmetries of $Q$ take $h=(u,v_0)$ with $u\ge v_0\ge0$. Then $j=\pm(-v_0,u)$.

Let $v_- =(-1/2,-1/2)$ and $v_+=(1/2,1/2)$. Write $v(q)=v_-+\xi$ and $v(p)=v_+-\zeta$ with $\xi,\zeta\in[0,1]^2$. Taking the $n$ component of the separation of the two core points gives
$$
h\cdot(\xi+\zeta)\le E,\qquad
E=u+v_0+k(n_x+n_z)-4\eta.
\tag{1}
$$
In fact $k\,n\cdot(X(5,v(q))-X(1,v(p)))=4\eta-(u+v_0)+h\cdot(\xi+\zeta)$, while the horizontal separation in the square has $n$ component at most $n_x+n_z$.

Both ranges in the theorem have $\eta>583/1000$ and $k\le203/250$. Using $\sqrt2<283/200$ in (1) gives $u+v_0>9/8$ and $n_x+n_z>9/8$. Since each component is at most one, all four components exceed $1/8$. This supplies positive divisors for the next estimates.

## A joint requirement for the two wings

Write $\lambda_i=\eta n_i/k$ for $i=x,z$, and put $e_z=h\cdot\xi$, $e_x=h\cdot\zeta$. Define
$$
R_i=\max\!\left(0,-A_{i1}/u,-A_{i2}/v_0\right),
\qquad
D_i=\left(4\lambda_i-1-\sum_{j=1}^2(A_{ij})_+\right)_+ .
$$
The wing conditions give an estimate for each $e_i$ from below. In the lower wing put $y=1-t$ with $0\le t\le1$ and write the transverse coordinates as $v_-+w'$, $w'\in[0,1]^2$. Comparison with $q$ at height five, using $z_q\le1$ and $z\ge0$, gives
$$
A_z\cdot w'+1-4\lambda_z+R_z e_z\ge\lambda_z t.
\tag{2}
$$
Here $-A_z\cdot\xi\le R_z e_z$. For the upper wing use $y=5+t$ and coordinates $v_+-w'$. Comparison with $p$ at height one, using $x_p\ge0$ and $x\le1$, gives exactly (2) with index $x$. The height restrictions and a single transverse wall suffice for these upper bounds.

Nonemptiness of the corresponding closed layer implies $D_i\le R_i e_i$. If $R_i=0<D_i$ the pose is impossible. Otherwise use $N_i=D_i/R_i$ when $R_i>0$, and $N_i=0$ when $D_i=R_i=0$. Then $e_i\ge N_i$. In particular $N_x+N_z\le E$. To bound the lower wing's volume, (2) can use $e_z\le E-N_x$ and, for the upper wing, $e_x\le E-N_z$. This uses the same displacement budget for both estimates. It still applies when an exterior protrusion has zero volume.

If the chosen row has coefficients $a,b$ and a constant $H_0=1-4\lambda_i+R_i(E-N_{\mathrm{other}})$, the resulting wing cap is $1/k$ times
$$
\mathbb E\!\left[\min\left(1,\max\!\left(0,\frac{aW_1+bW_2+H_0}{\lambda_i}\right)\right)\right] ,
\tag{3}
$$
with independent uniform $W_1,W_2$ on $[0,1]$. The expectation follows by integrating the available $t\in[0,1]$ at each transverse coordinate. Centering the two uniforms replaces $H_0$ by $H_0+(a+b)/2$. The expectation is the difference of two positive-part moments separated by $\lambda_i$, divided by $\lambda_i$. The [two-uniform moment formula](BRIDGE_ROLL.md#wing-volumes-constrain-the-same-absolute-end-windows) evaluates each moment as an alternating sum of cubes. For a zero width it reduces to the integral with one uniform, or to a positive part when both widths vanish.

## Removing part of the middle-tube intersection

Let $P$ be the intersection of the carried tube with the infinite world tube $[0,1]\times\mathbb R\times[0,1]$. It is convex and contains $p,q$ and their midpoint $m$. The difference between the heights of any two of its points is at most
$$
\frac{k(n_x+n_z)+u+v_0}{\eta},
$$
by the same horizontal projection used in (1). Since $P$ meets both heights one and five, this bounds $|y-3|$ by the displayed quantity minus two. For $k\le4/5$ it gives $|y-3|\le9/4$, using $\sqrt2<17/12$. For $k\le203/250$ it gives $|y-3|\le12/5$, using $\sqrt2<283/200$ and $\eta>583/1000$.

The chord $p,q$ has height difference four. Its midpoint has the [known empty world ellipsoid](CHORD_YAW.md#a-common-ellipsoid-for-cross-wing-chords) with $x,z$ semiaxes $1/2$ and $y$ semiaxis $\sqrt{73}/14$. The same argument applies to a chord between the two core heights, since it only uses this height difference. The horizontal coordinates of $m$ are in the unit square, as are those of every point of $P$. Thus for $k\le4/5$, scaling $P$ about $m$ by $3/14$ puts the entire image in the ellipsoid. The normalized squared radius is bounded by
$$
(3/14)^2\big(8+(9/4)^2\,196/73\big)<1.
$$
For the larger tilt range use scale $1/5$ and replace $9/4$ by $12/5$. The image lies in $P$ by convexity. The material volume in the middle square tube is therefore at most $(1-(3/14)^3)|P|$, or $(1-(1/5)^3)|P|$ in the wider range.

The two marked points can increase this removed fraction. For either horizontal coordinate put
$$
B_i=\max\bigl(0,4\lambda_i-A_{i1}-A_{i2}-R_i E\bigr).
$$
The signed separation there is $4\lambda_i-A_{i1}-A_{i2}+A_i\cdot(\xi+\zeta)$ and is at least the expression before taking the positive part. In particular $B_i>1$ excludes the parameter choice. Otherwise the absolute separation is at least $B_i$, so each horizontal coordinate of $m$ is within $[B_i/2,1-B_i/2]$. Every point of $P$ is therefore at most $1-B_i/2$ away in that coordinate. The height range gives $|y-3|\le2+E/\eta$. We can scale about $m$ by the larger of the previous fixed factor and
$$
\left(4(1-B_x/2)^2+4(1-B_z/2)^2+(196/73)(2+E/\eta)^2\right)^{-1/2}.
$$
This accounts for the location of the forbidden ellipsoid within the same tube intersection as the upper bound.

By the [four-uniform intersection formula](POSES.md#translated-tubes-and-a-one-dimensional-density), $|P|$ is bounded by the peak density with widths $\eta n_x,\eta n_z,\eta u,\eta v_0$. Indeed the common normal of the two tube axes is the horizontal perpendicular of $n$, with absolute components $n_z,n_x$ in the world transverse square and $v_0,u$ in the material square. Summing the two wing caps and the remaining core cap bounds the original volume at this pose.

## Exact finite enclosure

The verifier uses three real parameters $k$ and the two half-angle tangents for $n$ and $h$. Interchanging $n_x,n_z$ and changing the sign of $j$ exchanges the two wing bounds and preserves (1) and the core volume cap. Hence it suffices to take $n_x\ge n_z\ge0$ when bounding their sum. The two half-angle parameters then lie in $[1/16,5/12]$, using the component bounds above and $\tan(\pi/8)=\sqrt2-1<5/12$. Both signs of $j$ are tested.

In each box, the intervals for sine and cosine are evaluated at rational endpoints. Use an outward square root for $\eta$, and an upper bound for $E$. Equation (1) excludes boxes with negative upper bound. In the wing test, use upper enclosures of $R_i$ and lower enclosures of $D_i$ to get lower bounds for $N_i$. These bounds preserve the exclusion when both are required to have sum at most $E$. For (3), the coordinates $W_1,W_2$ are nonnegative, so each coefficient can be replaced by its upper endpoint. An upper intercept and a lower slope then enlarge the available height interval. The positive-part moment differences for these fixed coefficients use integers with exact signs and round the fraction up. For the core density, each width is replaced by its lower endpoint. The peak decreases when any single width increases. For the ellipsoid contraction, replace $B_i$ by a lower enclosure and $2+E/\eta$ by an upper enclosure. The reciprocal of the resulting outward square root is a lower bound on the contracted fraction's linear scale. The code rounds the resulting volume cap up. Any box whose cap does not already certify the target is split along another parameter interval.

    c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/bridge_inclination.cpp -o /tmp/sofa-bridge-inclination
    /tmp/sofa-bridge-inclination
    /tmp/sofa-bridge-inclination --alternate
    /tmp/sofa-bridge-inclination --wide-tilt
    /tmp/sofa-bridge-inclination --wide-tilt --alternate

The two partitions for $k\le4/5$ visit 7,080 and 4,826 boxes. Their largest retained caps are $1879991/10^6$ and $1879994/10^6$. For $k\le203/250$, the two partitions visit 13,702 and 12,650 boxes and give $2379995/10^6$ and $2379999/10^6$. All caps are below the corresponding stated thresholds. These are volume bounds on the two low-inclination branches.

The independent [Python check](poses/bridge_inclination_check.py) uses ordinary tangent parameters, rational arithmetic throughout with explicitly bracketed square roots, and the three-uniform cumulative distribution for each wing. It visits 5,214 and 13,804 boxes, giving upper enclosures $3759961/2000000$ and $14874997/6250000$, respectively.

    python3 results/orourke-3d-sofa/upper/poses/bridge_inclination_check.py
    python3 results/orourke-3d-sofa/upper/poses/bridge_inclination_check.py --wide-tilt

The scalar bounds for the angle ranges, the two ellipsoid scalings, and the shared displacement budget are checked in [ChordHole.lean](ChordHole.lean).

## Inclination at the first height-five crossing

The static proof only needs two points in the closed wing layers and two points in the core at heights one and five. In particular it applies at the first time the top reaches height five if any point still lies in the lower exterior wing. The top point supplies both the upper closed-layer point and the upper core point, since the entire body is still in $0\le z\le1$. Connectedness supplies the lower core point. For $V\ge119/50$ this makes $k>203/250$ at that time. If there is no point in the lower exterior wing, the whole body is in the square middle tube and the two-tube bound gives the stronger $k\ge\sqrt{1-(50/119)^2}$. The argument after reflecting the corridor gives the corresponding result at the reverse first crossing.

Using the [signed yaw convention](SLAB_REFINEMENT.md#compulsory-yaw-angles-from-a-square-width), an upper enclosure $\beta\le\pi/2$ for the projected first-crossing yaw gives
$$
|w_z|^2 < 1-\left(\frac{203/250}{\sin\beta}\right)^2
$$
in this volume range when $\sin\beta>203/250$. If $\sin\beta\le203/250$, that yaw bound is impossible. This supplements the square-width test at the end of the first compulsory yaw interval. It concerns the height-crossing pose, where the whole body is confined to the lower elbow.

For the [whole-body deformation test](../extremal/AXIAL_DEFORMATION.md), a candidate above the current lower bound now has $m>4/5$. All its opposite-wing height contacts are limits of genuine simultaneous-wing configurations, so the same inclination bound applies. Its necessary interval cover under a putative relaxation gap therefore uses at most four ordinary contacts, of total cost at most $4/m<5$.

## Cutting the forbidden ellipsoid by the four tube slabs

The last two bounds in the table use the ellipsoid of the *same* core chord $p,q$ together with all four slab constraints of the intersection $P$. They also retain the contribution of the shared displacement budget to each of the two tubes separately.

In the reflected frame used above, let the signed displacements be

$$
d_x=x(q)-x(p),\quad d_z=z(q)-z(p),\quad
d_1=v_1(p)-v_1(q),\quad d_2=v_2(p)-v_2(q).
$$

All four lie in $[-1,1]$. Writing $w=(k n_x,k n_z,u,v_0)$ for the four weights, the horizontal projection identity before (1) gives

$$
\sum_i w_i(1-d_i)=E .
$$

Measure the coordinates of the midpoint $m$ in the four slabs with each interval normalized to $[0,1]$. If $\delta_i$ is twice the absolute displacement of its coordinate from $1/2$, then $0\le\delta_i\le1$ and $\delta_i\le1-d_i$. In fact for $a,b\in[0,1]$ the midpoint inequality is $|a+b-1|\le1-(b-a)$, with their order chosen to give the signed displacement. Consequently $\sum_i w_i\delta_i\le E$. [Lean midpoint inequality](ChordHole.lean)

The chord has length $D\ge D_0$, where

$$
D_0^2=16+\left[\max\left(0,\frac{4\eta-u-v_0}{k}\right)\right]^2.
$$

This follows from $k\,n\cdot(q-p)_{\rm horizontal}\ge 4\eta-u-v_0$. Also $D\le\sqrt{18}$. The padded [chord ellipsoid](CHORD_YAW.md#choosing-an-angle-for-a-point-near-the-midpoint) contains an ellipsoid with its same axis $e=(q-p)/D$ and semiaxes

$$
a=17D_0/40-1,\qquad r=3D_0/8-1,\qquad r .
$$

Indeed a point of the ellipsoid with the summed semiaxes is the sum of the original ellipsoid point and a ball point with the same unit-ball parameters. Both semiaxes are increasing in the chord length. The new ellipsoid is centered at $m$, wholly at heights between one and five, since $a<1$. For each of the four unit slab normals $\nu_i$, its support radius is

$$
R_i=\sqrt{r^2+(a^2-r^2)(e\cdot\nu_i)^2}
\le R=\sqrt{r^2+(a^2-r^2)/D_0^2}.
$$

Here $|D e\cdot\nu_i|\le1$ because both chord endpoints lie in that unit slab. The same argument allows smaller certified values of $a,r$ and an upper enclosure of the corresponding $R$.

On pulling the ellipsoid back to a sphere of radius $R$, the two excluded caps for slab $i$ have heights bounded above by $(R-\tfrac12+\delta_i/2)_+$ and $(R-\tfrac12-\delta_i/2)_+$. Indeed the actual coordinate supports have extent at most $R$, so increasing their radius to $R$ in the spherical calculation brings the two cutting planes no farther from the center. The spherical cap of height $h$ at radius $R$ has volume $(\pi/3)f_R(h)$ for $f_R(h)=h^2(3R-h)$. Thus the volume missing *inside* $P$ is at least

$$
\frac{\pi}{3}\frac{a r^2}{R^3}
\left[4R^3-\sum_i G_R(\delta_i)\right]_+,\qquad
G_R(t)=f_R\!\left((R-\tfrac12+t/2)_+\right)
       +f_R\!\left((R-\tfrac12-t/2)_+\right).
$$

This uses subadditivity for the volume of the union of the outer caps. The missing volume is an absolute amount subtracted from the earlier upper bound on $|P|$. The argument applies to relaxed passage by the same closed ellipsoid exclusion.

### Maximizing the outside volume with one budget

The function $f_R$ is convex and nondecreasing on $[0,R]$. Hence $G_R$ is even and convex for $|t|\le1$, and nondecreasing for $0\le t\le1$. To bound its sum under $\sum_i w_i\delta_i\le E$, sort the weights in increasing order. Fill the smallest first by assigning one to each until the first weight that does not fit. Assign that coordinate the fraction of its weight left in the budget and assign zero thereafter. This maximizes the sum of the cap bounds.

For a proof, let $j$ be the last filled integer coordinate, and $w_{j+1}>0$ the first weight that does not fit. If all weights fit, monotonicity suffices. Otherwise

$$
\sum_i w_i\delta_i
\ge w_{j+1}\sum_i\delta_i+\sum_{i\le j}(w_i-w_{j+1})
$$

since $\delta_i\le1$. Thus the proposed assignment also maximizes the possible total deficit. For a fixed total, a convex sum of equal functions on $[0,1]$ is maximized when at most one coordinate is fractional. This follows by fixing the sum of two fractional coordinates and moving them to an endpoint of the resulting segment. With monotonicity in the total, the stated assignment follows. [Lean cap convexity](ChordHole.lean)

### Keeping the same budget in the wings

The material part of the signed displacement budget is exactly $b=e_x+e_z$ from the preceding wing proof. The world part is $E-b$. Each remains an upper bound for the corresponding sum of midpoint deficits. On a closed range $L\le b\le U$, use budget $U$ for the two material slabs and $E-L$ for the two world slabs. Keep the better hole bound from the all-slab and separated-budget comparisons.

For the same range the two wing headrooms satisfy $e_x+e_z\le U$. To bound their sum of volumes, split $[N_x,U-N_z]$ into closed ranges for $e_x$. On a range $[l,h]$ use $e_x\le h$ and $e_z\le U-l$ in the two monotone wing-cap formulas. Take the maximum over those ranges, then add the core bound from the *same* range of $b$. Take the maximum over the ranges of $b$. This retains the link between the midpoint location and the amount of volume possible in the wings.

### Exact replay

The ranges of half-angle tangents start at $1/32$ for the first new bound and at $122/10^6$ for the second. Indeed $u+v_0\ge4\eta-k\sqrt2$ and $n_x+n_z\ge(4\eta-\sqrt2)/k$. At $k\le1637/2000$ both sums exceed $17/16$. At $k\le331/400$ both exceed $1+1/4096$. Each component is at most one and $\tan(\phi/2)\ge\sin\phi/2$. The rational comparisons, including lower bounds for $\eta$, are in [ChordHole.lean](ChordHole.lean).

The code uses interval lower weight bounds, an upper bound for $E$, a lower diameter and semiaxis pair, and an upper slab support radius computed for those particular axes. It rounds the fractional deficit upwards and the missing volume downwards. For the factor $\pi/3$, it uses $\pi>157/50$. The tangent addition formula gives $\pi=16\arctan(1/5)-4\arctan(1/239)$, and the alternating series yields the lower comparison $16(1/5-(1/5)^3/3)-4/239>157/50$. The sum of core and wing volumes is an outward bound throughout each parameter box. [Exact integer verifier](poses/bridge_inclination.cpp)

    c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/bridge_inclination.cpp -o /tmp/sofa-bridge-inclination
    /tmp/sofa-bridge-inclination --midpoint-caps
    /tmp/sofa-bridge-inclination --midpoint-caps --alternate
    /tmp/sofa-bridge-inclination --midpoint-caps --wide-tilt
    /tmp/sofa-bridge-inclination --midpoint-caps --wide-tilt --alternate

The two covers at $k\le1637/2000$ visit 6,672 and 6,190 boxes, giving $1887985/10^6$ and $1887986/10^6$. The two at $k\le331/400$ visit 27,908 and 28,172 boxes, giving $2369999/10^6$ and $2369997/10^6$.

The independent rational implementation uses ordinary tangents, enumerates all vertices of the cap budget polytope, and computes the wing volumes from the three-uniform cumulative distribution. It gives $47199779/25000000$ and $118499993/50000000$ for the two new bounds, in 7,194 and 26,784 boxes, respectively. [Rational verifier](poses/bridge_inclination_check.py)

    python3 results/orourke-3d-sofa/upper/poses/bridge_inclination_check.py --midpoint-caps
    python3 results/orourke-3d-sofa/upper/poses/bridge_inclination_check.py --midpoint-caps --wide-tilt

The first-height argument above uses only the stated closed-layer and core points, so its high-volume estimate now holds with $k>331/400$ at $V\ge237/100$. An exploratory estimate on the larger range $k\le207/250$ omitted the zero-mass wing at the height crossing and still left unresolved parameters. The remaining wing or the core exclusion needs a tighter estimate there.
