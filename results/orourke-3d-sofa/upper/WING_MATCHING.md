# Counting forbidden core material using opposite-wing pairs

At a specified bridge pose, work in the material frame. Suppose $W_-,W_+,W_0$ are finite-volume envelopes for the lower wing, the upper wing and the part inside the middle tube, respectively. Their union $W$ contains the body $B$. The envelopes are disjoint up to measure zero. They may already incorporate restrictions from other poses.

Let $A\subset W_-$ be measurable and let $T$ be a volume-preserving isometry with $T(A)\subset W_+$. Suppose every possible chord from $p$ to $T(p)$ for $p\in A$ would exclude the same measurable set $C\subset W_0$ from a passing body containing its endpoints. Then

$$
|B|\le |W|-\min(|A|,|C|). \tag{1}
$$

Indeed, if an actual pair survives, all of $C$ is absent. If there is no such pair, then

$$
A\subset (W_-\setminus B)\cup T^{-1}(W_+\setminus B).
$$

Consequently the volume missing from the two wings is at least $|A|$. Both alternatives give (1). This compares missing regions within the actual envelopes, so the deduction remains valid when other pose inequalities already remove part of the chord neighborhood. [Lean measure comparison](JointWings.lean)

For reflection $T(p)=2c-p$, one can take $A=W_-\cap(2c-W_+)$. Every pair has midpoint $c$. At a bridge in $K_4$, each pair has vertical displacement at least four, so a common world-aligned forbidden ellipsoid is available. Intersect that ellipsoid with $W_0$ to obtain $C$. Restricting $A$ to a smaller region can also constrain chord directions, enlarging the region in $W_0$ that every chord excludes. This is the choice in the example below. [Common world-aligned ellipsoid](CHORD_YAW.md#a-common-ellipsoid-for-cross-wing-chords) · [Excluded disks along each chord](AXIAL_CHORD.md#excluded-disks-in-the-planes-of-the-chord)

When $W_-$ and $W_+$ are convex, the cube root of $|W_-\cap(2c-W_+)|$ is concave on the Minkowski average of the two sets. Indeed the Minkowski combination of the overlaps at $c_1,c_2$ lies in the overlap at the combined center. Apply Brunn–Minkowski to their volumes. Thus a strict threshold on the overlap at finitely many centers gives the same threshold throughout their convex hull. The union of the ellipsoids of those centers can be retained inside $W_0$.

There is also a finite box version. Take disjoint potential source boxes in $W_-$ and disjoint target boxes in $W_+$. Join a source to a target if every chord between the two boxes excludes the same chosen set $C\subset W_0$. Assign an amount to each edge, with the sum at every vertex at most the volume of its box. If even one point of $C$ belongs to the body, the empty boxes cover every edge. Their total volume is at least the sum of the assigned amounts, since each edge amount is accounted for at an empty endpoint. Replace $|A|$ in (1) by the sum of those amounts. This permits arbitrary endpoint matching across the two wings.

## Combining several core exclusions

For each of finitely many tests choose a matched set of volume at least $j_i$ and a corresponding forbidden core set $C_i$. Let $\tau$ be the total volume missing from the two wings. Whenever $\tau<j_i$ the matched set contains an actual pair, so all of $C_i$ is absent. The total deficit satisfies

$$
|W|-|B|\ \ge\
\min_{\tau\in\{0,j_1,\ldots,j_n\}}
\left(\tau+\left|\bigcup_{i:j_i>\tau}C_i\right|\right).
$$

The right-hand expression before minimization is a lower bound using the actual wing deficit. Between consecutive thresholds its union term is constant and the expression increases. At a threshold the tests with that value cease to contribute. The union uses the true spatial overlap of the forbidden sets.

For example, take a large core set $C_1$ at threshold $j_1$ and a smaller core set $C_2\subset C_1$ at threshold $j_2>j_1$. The missing volume is at least $\min(|C_1|,j_1+|C_2|,j_2)$. The second term counts the smaller core loss when the wings are missing enough material to evade the first test. [Lean threshold comparison](JointWings.lean)

## Translating a forbidden triple

Fix vectors $a,b$ such that the chord from $0$ to $b$ excludes $a$ by the disk test. A passing body cannot contain all three points $p,p+b,p+a$ for any $p$. The matched region is now

$$
A=W_-\cap(W_+-b)\cap(W_0-a).
$$

For each $p\in A$, at least one of the three points is missing from its envelope. Thus

$$
A\subset (W_-\setminus B)\ \cup\
((W_+\setminus B)-b)\ \cup\
((W_0\setminus B)-a).
$$

Measure preservation under translation gives $|B|\le|W|-|A|$. The core point varies with the pair, so the volume comparison uses all translated triples, even when their forbidden regions have a small common intersection. [Disk test](AXIAL_CHORD.md#excluded-disks-in-the-planes-of-the-chord) · [Lean measure comparison](JointWings.lean)

For convex pieces of the three envelopes, $|A|^{1/3}$ is concave in the two shifts on the domain of nonempty overlap, again by Brunn–Minkowski. Fix a direction $e$ and a yaw, let $b=De$, and retain lower bounds $P,Q$ on the two normalized reaches and upper bounds $A_x,A_y$ on the projected wall normal lengths from a minimum diameter. Write $a=s e+v$ with $v\perp e$. The sufficient conditions

$$
(D-s)P>1+A_x|v|,\qquad sQ>1+A_y|v|
$$

define a convex domain in $(D,a)$. Thus for this fixed direction and yaw, maximizing the cube root of the matched volume over the corresponding shifts and chord lengths is a convex optimization. One can use any feasible shifts with a certified positive overlap to obtain a volume loss.

## An exact example with common absolute windows

The following closed geometric conditions are local to two poses. Use body coordinates $(s,u,v)$, with $|s|\le3$ and $u,v\in[-1/2,1/2]$. The bridge is at the polar diagonal with

$$
d=900/5081,\qquad k=4919/5081,\qquad 2d^2+k^2=1,
$$

and its world coordinates are

$$
x=\tfrac25+ds+(u+kv)/\sqrt2,\quad
y=3+ks-\sqrt2\,dv,\quad
z=\tfrac35+ds+(-u+kv)/\sqrt2.
$$

At the marked elbow diagonal suppose the normalized outer span is $15/4-2u$ and its midpoint is $s=0$. The two longitudinal windows are

$$
[-15/8+u,-15/8+u+\sqrt2]\ \cup\
[15/8-u-\sqrt2,15/8-u].
$$

Each envelope takes the relevant bridge region intersected with both-pose material restrictions. The certificate also permits a perturbation of at most $10^{-6}$ in each signed wall function on the material block, provided the functions describe the corresponding regions at actual poses. The total volume in the static envelopes is between $1.88841$ and $1.88845$. The chord argument gives passing volume below $1.887$ throughout this neighborhood.

Use reflection through $c=(0,-17/50,0)$ and keep source points of $W_-$ whose reflection also belongs to $W_+$. Restrict these sources to

$$
-2.3\le s\le-2.12,\qquad |u+17/50|\le1/10,\qquad |v|\le7/50.
$$

The verified subset $A$ has volume greater than $1/400$. The positive part of $C$ uses

$$
0.650\le s\le0.713,\qquad -0.188\le u\le-0.103,\qquad |v|\le0.110.
$$

For its other part negate $s$ and keep the same transverse rectangle. The boxes both lie in $W_0$, and their total volume is $11781/5000000$.

Every reflected chord from the source has half-length at least $2.12$. Its direction has sine at most $0.082$ from the positive longitudinal direction and cosine at least $0.996$. For a point of either core box its displacement from $c$ along that chord has absolute value between $0.625$ and $0.735$. Its distance perpendicular to the chord is at most $0.321$. To see this, its entrance-transverse distance from $c$ is below $0.262$. The axial contribution of this transverse displacement is bounded by $0.262(0.082)$, and the transverse contribution of the station is bounded by $0.713(0.082)$.

Take the yaw of half-angle tangent $13/50$ or its complement according to the axial sign. The two normalized positive chord reaches are at least $0.848$ and $0.472$. The projected wall normal lengths are at most $0.531$ and $0.882$. The two strict inequalities for the disk test follow from

$$
(2.12-0.735)(0.848)-0.321(0.531)>1,\qquad
(2.12+0.625)(0.472)-0.321(0.882)>1.
$$

Thus every chord with endpoints in a reflected match excludes both boxes. The smaller loss in (1) is their volume, so the result follows by subtracting it from the static upper $1.88845$.

### Two tests that are needed together

Keep the same bridge coordinates and center and change the marked diagonal span intercept from $15/4$ to $93/25$. Thus replace $15/8$ by $93/50$ in the diagonal windows. The static volume lies between $1.88989$ and $1.88994$, with the same perturbation tolerance.

For the first test keep the original reflected source restriction and use positive core stations $0.635\le s\le0.713$ with the original transverse rectangle. The negative box again uses the opposite stations. The certified source set has volume between $0.0017$ and $0.0018$. The core boxes have volume $0.0029172$.

For the second test expand the source longitudinal range to $-2.3\le s\le-2.105$ and keep its transverse bounds. The positive core box is $0.650\le s\le0.680$, $-0.175\le u\le-0.110$, $|v|\le0.100$. With the opposite longitudinal box, the volume is $0.00078$. The matched volume exceeds $0.0025$.

The same yaw works for both tests with the bounds on half-length, axial displacement and projected radius evaluated separately. The combined deficit is at least

$$
\min(0.0029172,\ 0.0017+0.00078,\ 0.0025)=0.00248 .
$$

Hence the passing volume is below $1.8875$. Each certified matched set used alone permits a cap above the established lower volume, since the first set has volume below $0.0018$ and the second core loss is $0.00078$.

### One translated triple on an interval of spans

Keep the same bridge coordinates and replace $15/4$ in the marked diagonal span by any $D_0\in[18/5,39/10]$. Use

$$
b=(213/50,0,-1/25),\qquad a=(143/50,19/100,0).
$$

The chord direction is $b/|b|$. To check that the chord excludes $a$, use the fraction $t=a\cdot b/|b|^2$, transverse radius $\sqrt{|a|^2-|b|^2t^2}$ and yaw of half-angle tangent $13/50$. The verifier checks both strict disk inequalities with outward rational square roots.

For each span interval $[l,h]$, evaluate the middle span and add $(h-l)/4$ to the diagonal wall errors because only the half-span enters the two windows. Use the enlarged masks to bound $|W|$ and the shrunken masks to bound $|A|$ from below. The source uses the lower wing and left diagonal window. Its two translates lie in the upper wing and the core, respectively, both using the right diagonal window. The same $10^{-6}$ signed-wall perturbations are allowed. The certificate covers the full interval with 72 closed subintervals and gives a uniform volume upper bound of $1887983758/10^9$, below the explicit passing volume.

## Reproduction

    python3 results/orourke-3d-sofa/upper/poses/wing_matching.py

The verifier uses rational arithmetic. It encloses the two square-root coefficients, expands or contracts the signed walls, and evaluates the resulting rational polytopes by slicing in $s$. Each pair of active lower and upper affine bounds has a transverse polygon defined by their comparisons with the other bounds and by nonnegative section length. Integrate the affine length on the polygon by triangulating from a vertex. This gives exact volume for the enclosed polytope. For a union of two windows count their intersection once. For the positive-volume matched set, use the inner source and reflected target masks. The scalar sine, reach and radius comparisons and the whole-box inclusions are rational checks in the same script.

The examples rule out the indicated neighborhoods and interval of spans for any body reaching the certified lower volume. The size of the deduction over all compatible bridge and marked elbow parameters remains open.

## Deficit from two positive-volume source sets

Let a compact passing body $B$ lie in a common material mask $W$. Choose disjoint compact subsets $P,Q$ of $W$ and a number $0<t<1$. Suppose all $p\in P,q\in Q$ satisfy

$$
t(1-t)>\frac{1}{1+|p-q|},
$$

and the sum set $T=(1-t)P+tQ$ lies in $W\setminus(P\cup Q)$. Then

$$
|B|\le |W|-\min(|P|,|Q|).
$$

Indeed, put $x=|B\cap P|$, $y=|B\cap Q|$. The weighted sum set of these two actual material subsets is disjoint from $B$ by the [universal axial chord exclusion](AXIAL_CHORD.md#the-exact-axial-interval-from-1). It lies in $T$ and has volume at least $\min(x,y)$ by Brunn–Minkowski. This bound also holds when one of the subsets has zero volume. The three disjoint regions $P,Q,T$ then contribute a total deficit at least $(|P|-x)+(|Q|-y)+\min(x,y)\ge\min(|P|,|Q|)$. The comparison uses both source volumes and remains valid when the actual material occupies arbitrary subsets of the two source sets.

For an exact configuration take the vertical bridge of [the absolute mask model](BRIDGE_ABSOLUTE.md#a-large-static-mask-without-the-compulsory-point), with $(x,y,z)=(a+1/2,s+3,b+1/2)$ and the entrance diamond $|a|+|b|\le1/\sqrt2$. Use diagonal span $D_0=19/5$ here, so its endpoints are $-19/10+a$ and $19/10-a$ with window length $\sqrt2$. The common mask admits a point in the overlap of the diagonal windows at $a=1/2$, $b=s=0$. In coordinates $(s,a,b)$ take

$$
\begin{split}
P&=[-49/20,-121/50]\times[-29/50,-11/20]\times[-2/25,2/25],\\
Q&=[401/200,81/40]\times[-17/100,-7/50]\times[51/100,53/100].
\end{split}
$$

The two boxes lie in the lower and upper wings and in the left and right diagonal windows, respectively. Their height separation is at least $177/40>7/2$, so take $t=1/3$. All points of $T$ lie in the core and inside the left diagonal window. To check the last claim, their greatest $s$ is $-563/600$, and their least $a$ is $-133/300$. Thus $s$ is strictly below $-19/10+a+\sqrt2$ by $\sqrt2>707/500$. The lower wall and the other square constraints follow from the same affine bounds on the two source boxes. The three height ranges are disjoint. Their volumes give $\min(|P|,|Q|)=12/10^6$, an exact deficit inside the common mask. The affine inclusion test can use larger source polytopes wherever the two observed poses permit them.

### A thickened sum set when both masses are forced

The chord exclusion supplies a uniform Euclidean ball about $(1-t)p+tq$. If $|p-q|\ge D_*>3$, any radius $r\ge0$ with

$$
(1+r)^2\left((1-t)^{-2}+t^{-2}\right)<D_*^2-1
$$

works for every such pair. To see this, choose a compulsory chord yaw for which the two positive projected reaches $X,Y$ satisfy $(1-t)X>1+r$ and $tY>1+r$. Such reaches exist on the circle $X^2+Y^2=D_*^2-1$ by the strict squared comparison. At the actual pose the reaches are at least these values, as in the axial chord proof. The center has $x<-r$ and $y>1+r$ in the lower-elbow convention. Displacement of length at most $r$ preserves both strict forbidden signs. The reversed passage supplies the angles above the diagonal with the roles exchanged. [Compulsory chord yaws](AXIAL_CHORD.md#excluded-disks-in-the-planes-of-the-chord)

If $T+B_r\subset W\setminus(P\cup Q)$ for the closed radius-$r$ ball $B_r$, then positive lower bounds $x_0,y_0$ on the two actual source masses give the rigorous missing volume

$$
\left((1-t)x_0^{1/3}+t y_0^{1/3}+|B_r|^{1/3}\right)^3
$$

inside $T+B_r$. This is Brunn–Minkowski applied twice. For the displayed rational boxes take $r=1/200$. Their affine margin on the inner window end is greater than $9/1000$, and a displacement of radius $r$ changes that signed row by at most $\sqrt2/200<9/1000$. The other square, entrance diamond and window inequalities also keep positive margin. Thus the thickened sum remains in the common mask, away from the source boxes. The radius condition follows on substituting $D_*=177/40$ and $t=1/3$.

For a trial volume $V\ge T_0$, one can obtain source masses from $|B\cap P|\ge T_0-|W\setminus P|$ and its counterpart for $Q$. The two wing mass tests offer another such bound by replacing $W$ with the corresponding wing mask and $T_0$ with the guaranteed wing mass. Positivity is checked after each subtraction. The thickened deficit is counted inside the same $W$.

To select source polytopes, let the target piece have signed rows $a_j\cdot x+b_j\ge0$. Clip two convex source regions by $a_j\cdot p\ge l_j$ and $a_j\cdot q\ge m_j$. The thickened inclusion follows from the linear inequalities $(1-t)l_j+t m_j+b_j\ge r\|a_j\|$ for every row. The cube roots of the two source volumes are concave functions of their respective thresholds on their nonempty domains. This follows because the Minkowski average of two clipped sources lies in the source with averaged thresholds. Consequently maximizing the smaller source volume at fixed $t,r$ can use a concave objective in the cube-root volumes under these linear constraints. Feasible thresholds and exact polytope volumes suffice for the final deficit test.

### A chord interval inside the marked window from actual outer slack

Suppose actual material points $p,q$ lie in the bridge core and their distance $D$ is at least $39/10$. At the marked lower elbow suppose $p$ belongs exclusively to the incoming window and $q$ exclusively to the outgoing one. Write $(x,y)$ for the coordinates at that mark, with outer walls $x\le1$ and $y\ge0$. If $y(p)\le1/5$ and $1-x(q)\le1/5$, then part of the universal axial chord exclusion lies inside the common mask of these two poses.

Both projected differences $\Delta x=x(q)-x(p)$ and $\Delta y=y(q)-y(p)$ are positive by the exclusive assignments. At least one is at most $D/\sqrt2$. If this is $\Delta y$, the fraction of the chord for which $y\le1$ is $(1-y(p))/\Delta y\ge(4/5)\sqrt2/D$. If it is $\Delta x$, the fraction adjacent to $q$ for which $x\ge0$ is at least $x(q)/\Delta x\ge(4/5)\sqrt2/D$. The remaining outer and perpendicular slab constraints at the mark hold on the chord by convexity. The bridge core also contains the chord by convexity. The omitted chord interval begins a distance $e(D)$ from either end, with $e$ from the universal chord envelope. Since $e(D)\le e(39/10)=39/35<(4/5)\sqrt2$, the corresponding marked window contains an open part of that omitted interval. A point of this part with strict margins in both masks yields a positive-radius excluded ball in the common mask by the preceding yaw inequality. [Axial end length](BRIDGE_ABSOLUTE.md#a-universal-chord-version-of-the-one-line-comparison)

## An inequality on three material lines

Fix two material transverse coordinates $v_1,v_2$. In their longitudinal sections take nonempty compact source sets $X_1\subset I_1$ and $X_2\subset I_2$ with $I_1,I_2$ closed intervals. Suppose the Euclidean distance between any two source points is at least $d_0>3$, and choose weights $a,b>0$, $a+b=1$. Let $r>0$ be a uniform closed forbidden-ball radius at the fraction $b$, for instance any radius strictly below the [weighted wall bound at $d_0$](WALL_SWITCH.md). This bound remains available at longer distances. Set
$$
v_3=av_1+bv_2,\qquad J=aI_1+bI_2+[-r,r].
$$
If the target material section lies in a one-dimensional mask $W_3$, then
$$
\ell(v_3)+a|X_1|+b|X_2|+2r\le|W_3\cup J|.
$$
Indeed the ball exclusion makes $aX_1+bX_2+[-r,r]$ disjoint from the target section. All of those forbidden points lie in $J$. One-dimensional Brunn–Minkowski bounds its length below by the three terms on the left. The row only requires that each source set contain a point, and its right side charges the forbidden lengths inside the same absolute windows. Integrating a family of such rows allows the transverse lines to vary together. An empty source gives a separate direct deficit in that source interval.

To illustrate in the [diameter-four test mask](CORNER_COUPLING.md#a-connected-test-body-for-the-two-marked-masks), take $a=3/5$, $b=2/5$ and let $v_1=(u,v)$ vary in $[0,1/10]\times[7/20,1/2]$. Set $v_2=v_1+(1/2,1/2)$ and use longitudinal intervals $I_1=[3/20,1/5]$, $I_2=[67/20,17/5]$. Their squared distance is at least $4169/400$ from the axial gap $63/20$ and the transverse difference $(1/2,1/2)$. At that reference distance the weighted wall ball radius is greater than $1/40$. In fact $\sqrt{3769/400}>3069/1000$ and $\sqrt{325/36}<3005/1000$. The earlier single-yaw full-ball comparison at radius $1/40$ has squared reach requirement $(41/40)^2(325/36)>3769/400$.

Both source intervals are contained in the test mask for all $v_1$ in this rectangle. The target line has coordinate $v_3=v_1+(1/5,1/5)$ and $J=[281/200,301/200]$, entirely in its incoming window. The target transverse second coordinate is at least $11/20$, so the cylinder cut in the test mask leaves this interval available. In any passing subset of the test mask, either a source interval is empty or at least $1/20$ of longitudinal length is missing in $J$ by the closed ball of one actual source pair. The three transverse rectangles are disjoint. Integration therefore forces a missing volume of at least $(1/10)(3/20)(1/20)=3/4000$ in these three groups of columns. [Exact scalar margins in Lean](WallSwitch.lean)
