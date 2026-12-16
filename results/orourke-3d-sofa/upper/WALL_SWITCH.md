# A larger forbidden ball from changing sides at the inner corner

Let a compact connected body pass continuously through $K_M$, where $M\ge3999/1000$. Take any two material points $p,q$ at distance $D>3$. For $a,b>0$ with $a+b=1$, put
$$
m=\min(a,b),\qquad L=\sqrt{D^2-1},\qquad C=\sqrt{a^{-2}+b^{-2}}.
$$
If $L>C$, then the open ball about $ap+bq$ of radius
$$
\rho(D,b)=m(L-C)
$$
contains no material. In particular the midpoint ball has radius $\sqrt{D^2-1}/2-\sqrt2$. At $D=4$ this is $0.522278\ldots$, strictly greater even than the largest midpoint-plane disk from the [single-yaw test](AXIAL_CHORD.md#the-interval-at-a-fixed-transverse-radius).

## The interval of motion

Order the points by the entrance coordinate and use the projected yaw of $q-p$. Before the first endpoint reaches height $M+1$, the endpoints stay in the unit perpendicular slab and the signed projected yaw is continuous. At the entrance the yaw is at most $\arcsin(1/L)$, since the projected chord has length at least $L$ and its entrance transverse component in the projection is at most one in magnitude. At the first endpoint height $M+1$ the yaw is greater than $\arctan(4/3)$. These statements concern the two endpoints. The whole body need not stay in the unit slab during this portion. [Compulsory chord yaw](CHORD_YAW.md#the-yaw-of-the-marked-chord)

For the stated length range, the endpoint estimate in that proof uses $\mu=(M^2-2)/(M^2+2)>777/1000$. When one endpoint has $x<0$, its height is $1-h$ for $0\le h\le1$. The absolute horizontal difference is at most $1+\sqrt2/\mu+h\sqrt{1-\mu^2}/\mu$ and the vertical difference is $M+h$. Using $\sqrt2<283/200$ and $\sqrt{1-\mu^2}<63/100$ gives horizontal difference less than $3(M+h)/4$ by checking $h=0,1$. When both endpoints have $x\ge0$, their horizontal difference is at most one and their vertical difference has magnitude at least $\sqrt{D^2-2}$. The same conclusion follows in that case. The ordering result in the chord yaw proof applies under reversal because the opposite wings are separated by more than one. Thus we can choose either order of the two material endpoints by choosing which elbow to analyze.

Let $t_+$ be the first time the yaw reaches $\theta_+=\arctan(4/3)$ and let $t_-$ be the last time before $t_+$ with yaw $\theta_-=\arcsin(1/L)$. Continuity puts all intervening yaws in $[\theta_-,\theta_+]$. In that whole interval the components $X,Y$ of $q-p$ in the elbow plane are positive and $X^2+Y^2\ge L^2$.

## The two wall allowances

Suppose a third material point has the form $r=ap+bq+v$ with $|v|<\rho(D,b)$. At each pose, use $v_x,v_y$ for the rotated displacement and set
$$
 A=x(q)-x(r)=aX-v_x,\qquad B=y(r)-y(p)=bY+v_y.
$$
If $A>1$ and $B>1$, the outer walls $x(q)\le1$ and $y(p)\ge0$ put $r$ in the forbidden wedge $x<0$, $y>1$. Thus at least one of $A\le1$, $B\le1$ must hold. If both hold at a time in $[t_-,t_+]$, componentwise comparison and the Euclidean triangle inequality give
$$
 L\le \sqrt{X^2+Y^2}
 \le \left|\left(\frac{1+v_x}{a},\frac{1-v_y}{b}\right)\right|
 \le C+\frac{|v|}{m}<L .
$$
The positivity of $X,Y$ makes the second comparison valid, including for signed $v_x,v_y$.

At $t_-$ the cosine of the yaw gives $X\ge\sqrt{L^2-1}$. Write $n=\max(a,b)<1$. Then $m^2(C^2-1)=1+(m/n)^2-m^2>1$. The function $z-\sqrt{z^2-1}=1/(z+\sqrt{z^2-1})$ decreases for $z>1$, so
$$
 A\ge m\sqrt{L^2-1}-|v|>m\sqrt{C^2-1}>1 .
$$

At $t_+$ we have $Y\ge4L/5$. If $m\le4/9$, choose the order with $b=n$. Then $4b/5\ge m$, which gives $B\ge mL-|v|>mC>1$. If $m>4/9$, choose the order with $v\cdot(q-p)\ge0$. The component of $v$ along the chord contributes nonnegatively to $v_y$. The projection of the $y$-axis onto the chord's perpendicular plane has norm less than $2/3$. Indeed $Y^2/D^2\ge(16/25)(1-D^{-2})>128/225>5/9$. Therefore
$$
 B\ge \tfrac45 mL-\tfrac23 |v|
 > m\bigl(\tfrac{2}{15}L+\tfrac23 C\bigr)
 > \tfrac45 mC>1.
$$
The last step uses $(mC)^2=1+(m/n)^2>41/25>25/16$.

It follows that $A-B$ is positive at $t_-$ and negative at $t_+$. At a zero of this continuous function the allowed alternative forces both $A\le1$ and $B\le1$, which was impossible. This proves the exclusion for the entire open ball. Every smaller closed ball is also excluded.

## Retaining the two weights in the projected norm

At unequal weights the same argument excludes a strictly larger open ball. Set $n=\max(a,b)$, $\gamma=m/n$, $x=mL$, $G=\sqrt{1+\gamma^2}$ and $E=\sqrt{1+\gamma^4}$. The improved radius for $x>G$ is
$$
\rho_2=\sqrt{x^2-G^2+E^2}-E.
$$
If both wall allowances hold, the squared norm comparison, multiplied by $m^2$, gives
$$
x^2\le (m/a)^2(1+v_x)^2+(m/b)^2(1-v_y)^2
\le G^2+2E|v|+|v|^2.
$$
The two squared coefficients before expansion are $1$ and $\gamma^2$. Their Euclidean norm is $E$, which bounds the linear term by Cauchy–Schwarz. This proves that both allowances cannot hold with $|v|<\rho_2$.

The endpoint tests still hold for the larger radius. For the early yaw use $r_-=m\sqrt{L^2-1}-1>0$. The quadratic on the right at $r=r_-$ is at least
$$
(1+r_-)^2+\gamma^2=x^2-m^2+\gamma^2>x^2,
$$
since $E\ge1$ and $n<1$. Hence $\rho_2<r_-$, giving $A(t_-)>1$. The same comparison with $r=x-1$ gives $\rho_2<x-1$. This suffices at the late yaw when $m\le4/9$ and $b=n$.

For $m>4/9$, retain the order with $v\cdot(q-p)\ge0$. The identity
$$
5E^2-4G^2=(1-2\gamma^2)^2+\gamma^4
$$
gives $G/E\le6/5$. Also $G\ge E$ and $x\ge G$ imply $\sqrt{x^2-G^2+E^2}\ge xE/G$. Therefore
$$
\rho_2=(x-G)\frac{x+G}{\sqrt{x^2-G^2+E^2}+E}
\le\tfrac65(x-G).
$$
The late reach is greater than $\tfrac45 x-\tfrac23\rho_2\ge\tfrac45G>1$. The continuous change of allowances excludes the larger ball. The same quotient is greater than one for unequal positive weights, because $G>E$. Thus $\rho_2>x-G=\rho(D,b)$ in that case. At the midpoint the two radii agree.

### A scalar equation for the ball radius

The full two-coordinate norm gives a further improvement. Put $A_0=a^2 L^2$, $B_0=b^2 L^2$. Let $\lambda\in(0,\min(A_0,B_0))$ be the unique root of
$$
\frac{A_0}{(A_0-\lambda)^2}+\frac{B_0}{(B_0-\lambda)^2}=1.
$$
The open ball of radius
$$
R_e=\sqrt{\left(\frac{\lambda}{A_0-\lambda}\right)^2+
           \left(\frac{\lambda}{B_0-\lambda}\right)^2}
$$
about $ap+bq$ is forbidden. The root exists because the left side is strictly increasing, starts below one by $L>C$ and tends to infinity.

In fact both allowances require $|v|^2\ge(aX-1)_+^2+(bY-1)_+^2$. The lower bound on this expression uses projected length $L$ and minimizes over the first quadrant of the ellipse with semiaxes $aL,bL$. A minimizer lies strictly beyond one in both coordinates. If the first coordinate is at most one, the other exceeds one because $(1,1)$ lies inside the ellipse. Increasing the first coordinate up to one decreases the other coordinate, and increasing it slightly past one still decreases the squared distance. The other case is symmetric. Lagrange multipliers for the squared distance to $(1,1)$ then give the displayed equation and radius. The quadratic comparison gives $R_e\ge\rho_2$. For unequal positive weights equality would require the shift vector both to be parallel to $(1,\gamma^2)$ and to have zero component in the second coordinate, by the linear and quadratic bounds used there. Since $R_e>0$, this makes $R_e>\rho_2$.

At the early yaw the candidate ellipse point has first coordinate $a\sqrt{L^2-1}$ and second coordinate $b<1$. Increasing the yaw slightly decreases its positive-part distance, so $R_e<a\sqrt{L^2-1}-1$, which ensures the early reach. When $m\le4/9$ use the order $a=m$, $b=n$ and use the ellipse's horizontal axis intercept to bound $R_e\le mL-1$. This ensures the late reach. When $m>4/9$, use the order with $v\cdot(q-p)\ge0$. The two equal coordinates of the ellipse are $L/C$, so $R_e\le\sqrt2(L/C-1)=(\sqrt2/G)(x-G)\le(6/5)(x-G)$. The same late projection estimate applies. Continuity therefore excludes the full ball.

For $D=4$, $b=3/5$, $\lambda>5/8$ by substitution in the increasing equation. This certifies $R_e>3/8>\rho_2$ by rational arithmetic. A rational certificate for other inputs can also avoid solving for $\lambda$. With $\eta>1$ and radius $r$, completing squares in the two weighted coordinates gives the upper bound $G^2+\eta r^2+1/(\eta-1)+\gamma^4/(\eta-\gamma^2)$ on the squared scaled displacement comparison. If this is below $x^2$, the radius is certified. [Exact comparison at fraction $3/5$](WallSwitch.lean)

### Perpendicular disks with both wall directions retained

Suppose the test displacement at fraction $b$ is perpendicular to the chord. For a fixed yaw set $P=v_x$, $Q=-v_y$, $A=aX-1$, $B=bY-1$. When both allowances hold, $P\ge A$ and $Q\ge B$. If the perpendicular chord component is $Z\ne0$, then
$$
|v|^2=P^2+Q^2+(XP-YQ)^2/Z^2.
$$
At fixed yaw the least norm compatible with both allowances occurs at $|Z|=1$. Increasing $|Z|$ decreases the projected length, so it decreases $A,B$ and lowers the coefficient $(D^2-Z^2)/Z^2$ of $(P\cos\theta-Q\sin\theta)^2$. At $Z=0$, orthogonality forces this last term's numerator to vanish. Thus the full-pitch problem gives a lower bound also in that case. It remains a two-variable positive definite quadratic on $P\ge A$, $Q\ge B$, at each yaw in a single interval.

A direct certificate for a radius $r$ uses any two weights $\lambda,\mu\ge0$. If both allowances held, Cauchy–Schwarz in the plane perpendicular to the chord would give
$$
\lambda A+\mu B
\le\lambda P+\mu Q
\le r\sqrt{\lambda^2+\mu^2-(\lambda X-\mu Y)^2/D^2}.
$$
So a strict reverse comparison rules out that yaw. Cover the yaw interval by closed rational intervals in $\tan(\theta/2)$. The checker tries each individual wall normal and one combined direction derived from the midpoint of the parameter interval. The combined direction comes from the nonnegative parts of the two derivatives of the full-pitch quadratic at $(P,Q)=(A,B)$. Its validity over an interval follows from the comparison itself. The cosine and sine are rational in the half-angle tangent and monotone on the covered range. A lower bound on $|\lambda X-\mu Y|$ and a lower bound on the left reach therefore certify the strict comparison for the whole interval.

At $D=4$ and $b=3/5$ this excludes the closed perpendicular disk of radius $43/100$. The early and late reaches exceed $1+43/100$, using $X\ge\sqrt{14}$ and $Y\ge(4/5)\sqrt{15}$ at the respective ends. The code covers the full yaw interval with 128 and 203 intervals. For this disk the exact inverse inequality of the earlier single-yaw test has threshold sum above $15/16$, so that test gives a strictly smaller radius at the same station. For $D\ge4$ the same comparisons give radius $(D/4)(1+43/100)-1$ at fraction $3/5$. The chord reaches grow at least by $D/4$, the projected dual-normal bounds decrease, and $\lambda+\mu$ bounds the length of the dual normal. This leaves the stated additional radius when scaling both the reach margins and the two endpoint comparisons. [Previous inverse test](AXIAL_CHORD.md#eliminating-the-yaw-from-the-disk-test) · [Exact yaw covers](poses/chord_ellipsoid.py)

## Comparison with the earlier chord envelopes

The [earlier weighted ball](THICKENED_SECTIONS.md#a-forbidden-ball-contained-in-the-section-estimate) has radius $L/C-1$. The new radius is larger by the factor $mC=\sqrt{1+(m/n)^2}>1$. At the midpoint, the prior single-yaw disk radius is $D/\sqrt{D^2+1}$ times the new ball radius. The new argument uses both ends of a continuous yaw interval even when the two different wall inequalities cannot be forced together at one prescribed yaw independently of the roll.

For example, at $D=4$ the axial and perpendicular offset lengths $9/100$ and $51/100$ have squared sum $1341/5000<\rho(4,1/2)^2$. Such an offset is excluded by the new ball. Its transverse radius exceeds the maximum available anywhere along the same chord in the old disk profile. This distinguishes the two tests using a single material point.

In a simultaneous-wing pose for $K_4$, any pair of actual material points at heights one and five has length at least four. The closed ball of radius $13/25$ at the midpoint of such a pair is therefore forbidden. The height-anchor theorem supplies at least one such pair even when the sections at the two heights have zero area. To bound missing volume, the ball must be intersected with the same pose mask as the volume comparison. [Compulsory height anchors](BRIDGE_ABSOLUTE.md#the-corner-witness-and-the-height-anchors-constrain-the-same-mask)

## Contacts at the boundary of the midpoint ball

Let $v$ be perpendicular to $q-p$ with $|v|=L/2-\sqrt2>0$, and suppose its translated midpoint is a material point. The early and late reach bounds remain strict at this radius in either elbow. At some time in each yaw interval both wall allowances hold. Equality must then hold throughout the projected norm comparison. It forces $|Z|=1$, $X=Y=L/\sqrt2$ and $(v_x,v_y,v_z)=(|v|/\sqrt2,-|v|/\sqrt2,0)$. The chord endpoints occupy opposite faces of the perpendicular slab. The marked midpoint offset has height in that slab equal to $1/2$. The reach equalities $A=B=1$ put this third point on at least one reentrant face, since $x(r)=x(q)-1\le0$ and $y(r)=y(p)+1\ge1$.

In material coordinates each of the two perpendicular slab normals is orthogonal to $v$ and has absolute dot product $1/D$ with the unit chord direction. Up to sign there are just two such directions in the plane orthogonal to $v$. The acute angle between the two observed unoriented normals is either zero or $2\arcsin(1/D)$. If $p,q$ are diametral, the full body fits in each of these slabs by the [full marked-slab theorem](CHORD_YAW.md#both-full-slabs-for-every-marked-diameter-above-three).

## A missing disk in a material projection

Suppose $p,q$ are diametral and $3<D\le17/4$. The whole body stays strictly below the next elbow during the complete yaw arc $[t_-,t_+]$ defined above, in each elbow's local coordinates. Indeed $X\ge3L/5>1$, so $p_x\le1-X<0$ and $p_y\le1$. If a material point had height at least $M+1$, its $x$ coordinate would be nonnegative. Its distance from $p$ would have square at least $(X-1)^2+M^2>D^2$. The strict comparison follows from
$$
D^2-(3L/5-1)^2=\tfrac{16}{25}L^2+\tfrac65 L
<\tfrac{16}{25}\tfrac{273}{16}+\tfrac65\tfrac{207}{50}<(3999/1000)^2.
$$
Thus the unit perpendicular slab contains the whole body over this full yaw arc, including yaws between the compulsory angles. The same holds on the reverse arc.

Let $n(t)$ be the unit normal of that slab in material coordinates. If $r=(p+q)/2+v$ were material, the horizontal displacement of $r$ from the chord midpoint would have length $\sqrt{|v|^2-(n(t)\cdot v)^2}$ at time $t$. If this length stays strictly below $R=L/2-\sqrt2$ over the whole arc, both allowances are impossible there. The early and late reach bounds in this case are $X(t_-)/2>1+R$ and $Y(t_+)/2>1+R$. For the first use $L-\sqrt{L^2-1}<1/L$ and $L>2\sqrt2$. For the second use $L<207/50<10(\sqrt2-1)$. The allowed branch changes between the ends, so the displacement criterion excludes $r$.

In the entrance square tube, suppose every unit slab containing the body has longitudinal normal magnitude at most $p_0<1$ and transverse ratio at most $r_0<1$. The dominant transverse material axis $e_i$ of $n(t)$ is fixed along each arc by continuity. The length of the projection of $e_i$ into the elbow plane is at most
$$
\beta=\sqrt{(p_0^2+r_0^2)/(1+r_0^2)}.
$$
Write $c_i$ for the midpoint's $i$ coordinate in the centered entrance square. Every point of the body differs from the midpoint by at most $1/2+|c_i|$ in that coordinate. Projecting the body orthogonally off $e_i$ therefore leaves an open missing disk of radius $R-\beta(1/2+|c_i|)$ about the projected midpoint, whenever that radius is positive. To see this, decompose a displacement into its component along $e_i$ and its component in the projected plane. The sum of the two bounds on their horizontal lengths is less than $R$ for any putative material point above that disk.

For $4\le D\le17/4$, $p_0=1001/10000$ and $r_0=4001/10000$, one has $\beta<39/100$ and $R>13/25$. The whole closed disk of radius $13/100$ is missing from the material projection. If the two yaw arcs have different dominant material axes, the corresponding disks are missing from both projections. The example uses the same slab bounds as the [conditional bridge estimate](BRIDGE_ABSOLUTE.md#conditional-upper-bound-233100-near-clear-length-four).

In the same range put $R_0=13/25$, $b=39/100$ and $h_0=13/100$. At absolute longitudinal distance $s$ from the chord midpoint, let $u,v$ be the absolute differences of the two transverse coordinates from that midpoint. If the dominant slab axis is the $v$ direction, then $s+u+bv<R_0$ would force the horizontal displacement strictly below $R$, so the point is missing. When both axes occur, the inequality $s+v+bu<R_0$ independently excludes the point.

For $0\le s\le h_0$ set $r=R_0-s\ge b$. The smallest missing area in a unit material section is bounded below by taking both midpoint coordinates at a corner of the square. In one coordinate this follows from the fact that the interval within any fixed distance of a point in a unit interval is shortest at an endpoint. The two absolute-difference coordinates are independent under uniform area, and the omitted domains decrease in each coordinate. At the corner use $0\le u,v\le1$. The area of $u+bv<r$ is $r-b/2$. Its intersection with $v+bu<r$ has vertices $(0,0),(r,0),(r/(1+b),r/(1+b)),(0,r)$ and area $r^2/(1+b)$. Integrating the single-axis loss over the centered material slab of half-width $h_0$ excludes at least $169/2500$ volume from the entrance tube. When both dominant axes occur the union excludes at least $200603/2085000$ from the same slab. These quantities refer to the containing entrance tube. A comparison with a smaller pose mask uses its intersection with the two omitted regions.

### A projected disk at larger diameters

For every diametral pair with $D\ge4$, the [narrower full-body yaw arc](CHORD_YAW.md#two-full-yaw-arcs-of-one-diametral-chord) runs from $\tan\theta=4/5$ to $\tan\theta=21/20$. Throughout it the yaw is positive and the body stays in the unit perpendicular slab. Use
$$
R_1(D)=\tfrac{21}{58}\sqrt{D^2-1}-1
$$
in the horizontal displacement test. At the first yaw $X/2\ge(5/(2\sqrt{41}))L>(21/58)L$, while at the last yaw $Y/2\ge(21/58)L$. A horizontal displacement below $R_1(D)$ therefore forces different allowances at the two ends. Also $R_1(D)<R$ since $(4/29)L>\sqrt2-1$ for $D\ge4$. The two allowances cannot hold together anywhere in the arc, so such a displacement is forbidden.

The same argument with $\beta$ and the material square then gives a missing disk of radius $R_1(D)-\beta(1/2+|c_i|)$ in the projection off the dominant axis of either arc. Under $p_0=1001/10000$ and $r_0=4001/10000$, the projected disk can be taken closed with radius $1/100$ for $D\ge4$, and closed with radius $17/50$ for $D\ge49/10$. The two numerical comparisons are $R_1(4)>2/5$ and $R_1(49/10)>73/100$. Thus the projection argument gives a uniform material constraint over a longer diameter range as well. [Exact margins in Lean](WallSwitch.lean)

### A common projection for all opposite-wing pairs at short diameter

Suppose a passing body in $K_4$ has diameter at most $17/4$ and the same narrow slab bounds $p_0=1001/10000$, $r_0=4001/10000$. Fix a simultaneous-wing pose, and let $B_-$ and $B_+$ be its two strict wings, pulled back to material coordinates. There is a single transverse material axis $e_i$ such that the projection off $e_i$ of the entire body omits the closed disk of radius $9/100$ about the projected midpoint of **every** pair in $B_-\times B_+$.

For each such pair the distance is at least four. In the forward passage let $t_*$ be the first time the maximum body height reaches five. All material stays in the lower unit perpendicular slab up to and including $t_*$, so its dominant material slab axis is constant on this time interval. Each marked pair has projected length at least $\sqrt{15}$ and a continuous signed yaw in $(-\pi/4,3\pi/4)$ by the wrong-slope exclusion of the marked chord proof.

If the yaw of any pair were at most $\arctan(6/5)$ at $t_*$, its positive reach $X$ would be at least $5\sqrt{15}/\sqrt{61}>247/100$. Its earlier $x$ endpoint would have negative $x$ and height at most one. Any point of the body at height five has nonnegative $x$. Its squared distance from that endpoint would be at least $(X-1)^2+16>(17/4)^2$, a contradiction. Hence every pair has a yaw interval from $\arcsin(1/\sqrt{D^2-1})$ to $\arctan(6/5)$ within this common full-body slab portion. The early $X/2-1$ exceeds $12/25$. At the late yaw the same holds for $Y/2-1$, since $3\sqrt{15}/\sqrt{61}-1>12/25$. Throughout the interval the horizontal displacement test applies with $12/25<R(D)$, and $(39/100)+(9/100)=12/25$. This proves the simultaneous disk exclusion in the same projection. [Exact margins in Lean](WallSwitch.lean)

If the two wing volumes are at least $m_-$ and $m_+$, the area of the union of these excluded disks is at least
$$
\left(\tfrac12(\sqrt{m_-}+\sqrt{m_+})+\tfrac9{100}\sqrt\pi\right)^2 .
$$
Each wing projects to area at least its volume, since the material fibers in the erased coordinate have length at most one. Apply planar Brunn–Minkowski to their midpoint set and then to adding the disk. Compact subsets of the wings approximate their volumes and suffice for both applications. To measure the loss inside the material projection rectangle, fold the disks into the remaining transverse unit interval by reflection in its endpoints. This preserves exclusion and has multiplicity at most two. The disks already lie in the longitudinal range. The material longitudinal separation of each pair is at least $\sqrt{14}$, so each center is at least $\sqrt{14}/2$ from both extreme material stations. The whole body therefore misses in the enclosing material box at least half the displayed area times the erased width one. If both wing volumes are at least $7/400$, this exceeds $(132/1000+159/1000)^2/2>21/500$, using $\pi>157/50$.

For a comparison in a smaller pose mask $W$, let $G$ contain the projected excluded set $F$ and let $A_*$ bound its measured area from below. Write $\ell_W(z)$ for the occupied length of $W$ above projected point $z$ in the erased coordinate. Fubini gives the missing volume in $W$ as at least
$$
t\bigl(A_*-|\{z\in G:\ell_W(z)<t\}|_2\bigr)_+
\qquad(t>0).
$$
Indeed $F$ has at least the stated area where the mask length is $t$ or greater. One can use for $G$ the enlarged Minkowski average of the projected wing enclosures, including its reflected part. This form keeps the projection loss in the same mask as the upper volume integral.

## Shorter chords with interior endpoints

Suppose $p$ and $q$ center closed material balls of radii $e_p,e_q\in[0,1/16]$. Radius zero permits a marked point of any depth. Define
$$
w=1-e_p-e_q,qquad
S=\sqrt{(1-e_p)^2+(1-e_q)^2},\qquad
L=\sqrt{D^2-w^2}.
$$
If $D^2>w^2+4S^2$, then the open ball of radius $L/2-S$ about their midpoint is disjoint from the entire passing body, including its boundary. With two radii $1/16$ and $D\ge29/10$ this excludes even the closed ball of radius $1/20$. With just one radius $1/16$ and $D\ge59/20$ it excludes the closed ball of radius $1/40$.

Follow the endpoints until the first time either uppermost height $y(p)+e_p$, $y(q)+e_q$ reaches $M+1$. Until that time, both marked balls are in the unit perpendicular slab, including at the first time by closedness. Thus $|Z|\le w$ for the chord, and its projected length is at least $L$. At the entrance $|Y|\le w$, so the starting yaw is at most $\arcsin(w/L)$. The endpoint ordering argument of the compulsory yaw proof works as soon as $D>\sqrt3$. The two projected components cannot be equal in magnitude with opposite signs in a perpendicular unit slab, since their magnitudes would then exceed one. In the intersection of the two unit slabs the longitudinal component has magnitude greater than one. These are the inequalities used for the sign pasting, and the opposite wings still have height separation at least $M$. Here $D>2S\ge15\sqrt2/8>\sqrt3$, so reversal again allows either material order.

At the crossing, if both centers have $x\ge0$, then $|X|\le1$, $Y^2\ge L^2-1>16/9$, and the yaw is greater than $\arctan(4/3)$. Otherwise the negative-$x$ center has height $1-h$ for $0\le h\le1$, and the high center has height at least $M+1-1/16$. Connectedness still supplies a body point in the middle square at height one. Use the high center and that anchor to bound the carried tube inclination by
$$
\mu\ge\frac{(M-1/16)^2-2}{(M-1/16)^2+2}>\frac{77}{100}.
$$
The chord yaw proof then gives
$$
|X|\le 1+\frac{\sqrt2+h\sqrt{1-\mu^2}}{\mu}
<\frac34(7873/2000+h)\le\frac34 |Y|.
$$
The strict comparison uses $\sqrt2<283/200$, $\sqrt{1-\mu^2}<16/25$ and checks both endpoints of $0\le h\le1$. The same signed sum as before keeps $Y>0$ at this crossing. We obtain a continuous yaw interval from $\arcsin(w/L)$ to $\arctan(4/3)$.

For a point $r=(p+q)/2+v$, choose the order with $v\cdot(q-p)\ge0$. The outer walls now give $q_x\le1-e_q$, $p_y\ge e_p$. Hence at each time at least one of $A=X/2-v_x\le1-e_q$ and $B=Y/2+v_y\le1-e_p$ must hold. If both hold at positive yaw,
$$
L/2\le |(1-e_q+v_x,1-e_p-v_y)|\le S+|v|.
$$
This is impossible when $|v|<L/2-S$. At the early yaw $X\ge\sqrt{L^2-w^2}$ and
$$
A> S-\frac{L-\sqrt{L^2-w^2}}2
\ge S-\frac{w^2}{2L}>\frac54-\frac15>1.
$$
At the late yaw $Y\ge4L/5$. Since $S^2\ge2w^2$, the hypothesis implies $D^2>9w^2$. The projection of the $y$-axis off the chord has length below $2/3$ as before. The chosen order gives $B\ge2L/5-(2/3)|v|>4S/5>1$. The continuous difference $(A-(1-e_q))-(B-(1-e_p))$ has opposite signs at the two ends. At a zero of that difference both allowances would hold. This proves the claim.

## Reproduction

```sh
lake env lean results/orourke-3d-sofa/upper/WallSwitch.lean
python3 results/orourke-3d-sofa/upper/poses/chord_ellipsoid.py --wall-overlap
```

[Lean](WallSwitch.lean) checks the continuous change of wall allowances, the linear and quadratic projected norm inequalities, the scalar reach comparisons, and the numerical short-chord margins. The yaw and rigid-motion arguments are the written geometric proofs above and in the chord yaw note.
