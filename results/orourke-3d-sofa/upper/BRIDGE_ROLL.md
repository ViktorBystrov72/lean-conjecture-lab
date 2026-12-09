# A compulsory roll inside the two-wing case

Let a compact connected body pass $K_4$. Fix the original material entrance axis and its perpendicular square. Suppose every unit slab containing the material has a longitudinal normal component of magnitude at most $1/6$, and its projected transverse normal makes angle at most $\arctan(2/5)$ with a square axis. The volume hypothesis used by the section estimates can certify such restrictions.

If the projected outward directions at a marked lower and reverse upper elbow belong to the same material-axis sector, the motion has a pose simultaneously protruding into both exterior wings at which **both** projected world $x,z$ normals have smaller-to-larger absolute coordinate ratio at least
$$
\frac{\sqrt{63}-1}{\sqrt{63}+1}.
$$
This is stronger than forcing a bridge pose alone. At that pose the normal of either slab that covers the material after deleting one wing is far from the full-body sectors.

## Polar coordinates for the two transverse normals

Let $w$ be the carried material entrance axis. On the closure $H$ of the simultaneous-wing times, $|w_y|\ge7/9$ by the [bridge inclination bound](WING_SPAN.md#inclination-at-a-bridge). Pull back the world $x,z$ normals to the material frame and project to the material transverse plane. The resulting columns form a real two-by-two matrix $P$. Its singular values are one and $|w_y|$. Indeed orthogonal projection from the world $xz$ plane onto $w^\perp$ fixes the common line and contracts the perpendicular direction by $|w_y|$.

Use the polar decomposition $P=O S$ where $O$ is orthogonal and $S$ is positive definite. These factors depend continuously on the pose since $P$ is invertible on $H$. The two projected normal directions differ from the corresponding columns of $O$ by at most $\arcsin(1/8)$. In fact, for a positive matrix of eigenvalues $k,1$, its direction change on any unit vector $v$ obeys
$$
\cos^2\angle(v,Sv)=\frac{[kt+(1-t)]^2}{k^2t+(1-t)}
\ge \frac{4k}{(1+k)^2},
$$
where $t$ is the squared eigen-coordinate in direction $k$. After clearing denominators the difference is $(1-k)^2[1-(1+k)t]^2$. Thus the sine of the angle is at most $(1-k)/(1+k)\le1/8$ for $k\ge7/9$.

If either column of $O$ points along a square bisector, so does the other. The actual projected normals then make angle at least $\pi/4-\arcsin(1/8)$ with either material coordinate axis. The tangent of this lower angle is the ratio in the theorem. It exceeds $2/5$. Such a pose cannot lie in either of the two full slabs by the assumed restriction on full-body slab normals.

## Why the polar bisector is attained

Let $A$ consist of the times when the body is in the unit $z$ slab and $C$ of the times when it is in the unit $x$ slab. On $A$, label by the nearest material square axis of the projected $z$ normal. On $C$, label by the **other** axis from the nearest material square axis of the projected $x$ normal. These labels are continuous on the respective time sets.

They agree on $A\cap C$. There the two longitudinal components are each at most $1/6$, so $|w_y|\ge\sqrt{1-2/36}>7/9$. The polar estimate applies, and each polar axis has the same nearest material square axis as its actual projection because $\arctan(2/5)+\arcsin(1/8)<\pi/4$. Orthogonality of the polar axes gives agreement of the two label rules.

If no polar column on $H$ points along a square bisector, label on $H$ by the nearest material square axis to the polar column corresponding to $z$. It is continuous on $H$. On $H\cap A$ it agrees with the $z$ label by the same angular margin, and on $H\cap C$ it agrees with the opposite $x$ label. Pasting on this closed cover gives a constant label of the entire time interval. The projected outward direction at a marked elbow is perpendicular to its slab normal's projected direction. Thus two marked elbows with the same material sector have the same nearest axis for their projected slab normals, and the opposite rule on $C$ gives different labels at those times. This contradiction forces the polar bisector on $H$. By the earlier exclusion from either full slab, the pose has both strict protrusions.

The closed-cover label contradiction is now formalized under these continuity and overlap-label hypotheses in [`PolarLabel.lean`](PolarLabel.lean). The same file verifies the $1/8$ polar direction error, the $9/58$ squared determinant gap between opposite dominant-axis sectors at ratio $2/5$, and their strict separation from $1/64$. The volume-dependent estimates must still supply the slab labels and overlap agreements for each actual passage.

### A signed constraint at the first polar bisector

For $V>\sqrt3$ choose the first polar bisector pose. Its two coordinates can be written in the fixed material square using
$$
O^\top(v_1,v_2)=((v_1+v_2)/\sqrt2,\,(-v_1+v_2)/\sqrt2).
$$
In these coordinates the gradient of the outer span at the marked **lower** diagonal lies near either negative material axis. More precisely, its dominant coordinate is negative and its smaller-to-larger absolute ratio is at most $2/5$.

Use the directed normals in the preceding label argument, with labels in the four signed square axes. In a right-handed material frame the determinant sign of $P$ on $H$ is negative because $w_y>0$. At $A\cap C$ the same sign follows from the [longitudinal sign argument](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns). The two directed polar columns are orthogonal, so the $x$ label on $C$ is converted to the $z$ label by the corresponding signed quarter-turn. On $A$ use the directed $z$ label directly. On $H$ away from the bisectors use the directed nearest material axis to the $z$ polar column. The angular margin proves agreement at all overlaps just as for the unoriented labels.

On every initial closed subinterval before the first polar bisector these labels paste to a constant. The lower marked diagonal lies in this portion, because its compulsory yaw occurs before the body enters the upper turn. At the first polar bisector there are two strict protrusions. Approaching it from earlier simultaneous poses shows that its $z$ polar column is adjacent to the directed axis of that constant label. With the displayed convention the adjacent axes are $-e_1$ and $e_2$ in the transverse coordinate pair, since the $z$ polar column is $(-1,1)/\sqrt2$.

The displayed polar convention makes the ordered material frame $(\text{entrance axis},e_1,e_2)$ left-handed. At the lower marked diagonal the unit gradient of $R-L$ is the pullback of the normalized vector $e_z\times w$. This is the **positive** transverse quarter-turn of the directed material $z$ projection in the left-handed convention. It sends the two adjacent axes $-e_1,e_2$ to $-e_2,-e_1$, respectively. The rotation preserves the absolute component ratio. Thus it suffices to cover two signed diagonal sectors in a parameter search at the first forced polar pose.

### A variable separating angle

The bisector can be replaced by a separating angle depending continuously on the tilt. Let $\alpha=\arctan(2/5)$ and let $\delta(k)=\arcsin((1-k)/(1+k))$. On the bridge tilt range choose any continuous $\gamma$ with
$$
\alpha+\delta(k)<\gamma<\pi/2-\alpha-\delta(k).
$$
Then a same-sector transition must contain a two-wing pose where the signed angle of the $z$ polar column is $\gamma$ modulo $\pi/2$.

Indeed on $H$ the four proposed separating directions divide the directed polar circle into four intervals, each containing one signed material axis. If the path avoids all four directions, the index of this interval labels $H$ continuously. At an overlap with a full slab the polar and actual directions agree in this label, since the directed nearest-axis margin leaves them inside the same interval. The rest of the label-pasting argument applies. At a crossing, both actual projected normals are farther than $\alpha$ from a material axis by the strict margins, so neither full slab covers the body. Thus a parameter-dependent angle can serve as the compulsory bridge condition.

At the resulting pose the material remaining after deleting the upper wing lies in the $z$ slab, and the material remaining after deleting the lower wing lies in the $x$ slab. A volume cap for subsets in slabs with the displayed angular ratio therefore bounds each wing mass from below at the **same** pose. This deduction can be combined with the [common forbidden ellipsoid for opposite-wing chords](CHORD_YAW.md#a-common-ellipsoid-for-cross-wing-chords).

### A wider sector at volume at least $237/100$

For a passing body of volume at least $237/100$ in $K_4$, suppose the two marked span directions have the same material-axis sector. The polar bisector conclusion then holds with compatible transverse ratio at most $33/40$ and the same longitudinal bound $1/6$. At such a bisector both projected world slab normals have ratio greater than $33/40$.

On the closed simultaneous-wing set the inclination inequality gives $k>331/400$, so the polar direction error has sine at most $69/731$. On the intersection of the two full-body slab sets we also have $k\ge\sqrt{1-2(1/6)^2}>331/400$. The angle from a material sector of ratio $r$ to the nearest bisector is $\pi/4-\arctan r$, whose sine is $(1-r)/\sqrt{2(1+r^2)}$. At $r=33/40$ this is strictly above $69/731$. Thus the labels still agree on every overlap of the closed sets. The pasting proof forces a bisector in the simultaneous-wing branch with the same material sector at both marks. At the bisector each actual normal remains at angular distance greater than $\arctan(33/40)$ from its nearest material axis. [Inclination bound](BRIDGE_INCLINATION.md#cutting-the-forbidden-ellipsoid-by-the-four-tube-slabs) · [Lean scalar comparison](JointBands.lean)

The end-band bound extends the conclusion to $V\ge59/25=2.36$ and compatible transverse ratio at most $171/200$, keeping the pitch limit $1/6$. Now $k>43/50$ holds throughout the closed simultaneous-wing set, and $\sqrt{1-2(1/6)^2}>43/50$ holds on the overlap of the full slabs. The polar error sine is at most $7/93$, below $(1-r)/\sqrt{2(1+r^2)}$ for $r=171/200$. The closed-set label argument then gives a simultaneous-wing bisector at which both projected normal ratios exceed $171/200$. [End-band bound](END_BANDS.md#exact-replay) · [Lean scalar comparison](JointBands.lean)

## A whole arc of bridge poses on the same material sections

Under the sector assumptions above, take the two ordered marked elbow poses whose projected window directions have the same material-axis sector. Suppose that the volume is at least the current certified lower bound. Then an interval between those marks is a single component of simultaneous-wing times. On its closure the polar axes realize every angle, modulo $\pi/2$, from
$$
\theta_0=\arctan(2/5)+\arcsin\left(\frac{1-k_0}{1+k_0}\right)
\quad\text{to}\quad \pi/2-\theta_0,
$$
with $k_0=4/5$. When $V\ge119/50$, one may use $k_0=203/250$. These are the lower inclinations on the closed bridge set from the [branch estimates](BRIDGE_INCLINATION.md). At either value, $\theta_0<\arccos k_0$.

Indeed let $K$ be the set of times between the two marks where the full body lies in at least one of the two unit slabs. It is closed. The material-axis label from the [polar bisector argument](#why-the-polar-bisector-is-attained) is continuous on $K$, and it has different values at the two marked ends. If each component interval of the complement of $K$ had the same label at both endpoints, extend this label constantly on that interval. The result would be continuous even at an accumulation of complementary intervals. For a sequence of times in the intervals tending to a point of $K$, take the endpoint on the side of the limit point. Those endpoints converge to the same limit and have the labels assigned inside. A continuous discrete label on the entire interval between the marks would be constant, a contradiction.

Thus one complementary interval has different axis labels at its endpoints. The polar angle has a continuous lift on this closed interval. At either endpoint it is within $\theta_0$ of the corresponding material axis, where on the $x$ slab the $z$ polar direction is assigned the opposite material-axis label. Any continuous lift between these two different axes realizes the displayed range modulo $\pi/2$. Its interior is entirely in the simultaneous-wing case.

Write $L,U$ for the full material longitudinal range. For every station in
$$
J=(U-\sqrt{14},\,L+\sqrt{14})
$$
all points on that material section belong to the world middle square tube at every pose in the closure of the chosen bridge interval. To see this at an interior pose, compare a lower-wing point with any upper-wing point. Their world height separation is at least four and their material transverse difference is at most $\sqrt2$. Their material longitudinal separation is therefore at least $\sqrt{14}$, with the lower-wing point first in the signed material order. The opposite comparison confines every upper-wing point to its own end. Membership of the core is closed, so the conclusion extends to the two endpoint poses. The interval $J$ has length at least $2\sqrt{14}-\sqrt{33}$.

In particular every transverse section at a station in $J$ has diameter at most $1/k_0$. For any two points in that section consider their half difference $v$ in the material transverse plane. It belongs to the centered unit square. If $|v|>1/(2k_0)$, its direction modulo $\pi/2$ lies strictly between $\arccos k_0$ and $\pi/2-\arccos k_0$, by the bounds $|v_i|\le1/2$. This angular range lies in the forced polar arc. At a pose where the polar frame aligns $v$ with one of its axes, the half difference of the world $x,z$ coordinates is $S O^T v$, where $S$ is the positive factor with eigenvalues $1,k$. Its coordinate on the selected axis has magnitude at least $k|v|>1/2$. This contradicts membership of both points in the unit square tube at that pose. To verify the angle comparison, use $\cos(\arctan(2/5))>9/10$, $\sin(\arctan(2/5))<2/5$, the sine of the polar error at most $1/9$, and its cosine greater than $89/90$. They give $\cos\theta_0>89/100-2/45>203/250$.

### Using the pitch of the particular containing slab

At a polar-frame pose write $d=(w_x,w_z)$ and $k=|w_y|>0$. The positive polar factor is $S=I-dd^{\mathsf T}/(1+k)$. For column $i$, with $j$ the other coordinate, the tangent of the direction error from its polar axis is exactly

$$
\frac{|d_i d_j|}{1+k-d_i^2}.
$$

The two terms come from the off-axis component and the component along the axis of $S e_i$. If the whole body fits the unit slab for that column, its longitudinal normal component satisfies $|d_i|\le p_*$ by the compatible slab pitch bound. On the closed bridge set, or on a slab overlap with $k\ge k_*$, the direction error of this particular column is therefore bounded by the angle with tangent

$$
\frac{p_*\sqrt{1-k_*^2}}{1+k_*-p_*^2}.
$$

For $p_*\le4/25$ and $k_*\ge43/50$ the latter is below $9/191$. That number is the tangent of $\pi/4-\arctan(91/100)$. Consequently compatible slab ratios at most $91/100$ suffice for the polar label to agree at every overlap involving a containing slab. At a polar bisector any containing slab would itself have projected ratio greater than $91/100$ by the same column estimate. Thus the same-sector transition forces a strict simultaneous-wing polar bisector under these wider hypotheses. On $A\cap C$ the two pitch bounds give $k\ge\sqrt{1-2(4/25)^2}>43/50$, as required for pasting the two slab labels.

The pitch bound $4/25$ is available at volume above $23/10$ from the first angular refinement. The closed simultaneous-wing inclination at that same volume is above $43/50$. The column formula uses the small longitudinal component precisely at a containing slab. The two projected normals at an actual bisector inside the bridge still use the ordinary polar comparison to bound wing masses. [Inclination at this volume](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310) · [Lean constants](JointBands.lean)

The same label proof works with a pitch-dependent exclusion. Write $p=|d_i|$ for the particular containing slab, $r$ for the smaller-to-larger ratio of its transverse normal, and assume $p\le4/25$, $k\ge43/50$. Then $|d_j|\le\sqrt{1-k^2}<511/1000$ and $|d_j|/(1+k-p^2)\le7/25$. The angular error has tangent at most $(7/25)p$. The margin to the closest bisector has tangent $(1-r)/(1+r)$. The condition
$$
r+(14/25)p<1
$$
therefore places the actual and polar directions strictly in the same sector. It suffices that every compatible slab satisfy this condition, with its own pitch. At a polar bisector on the overlap of the closed bridge set and a full slab, the resulting strict comparison is impossible. The overlap of the two full slabs still satisfies $k\ge\sqrt{1-2(4/25)^2}>43/50$. This condition supplies the labels and the forced bisector. The absolute bridge calculation at $58/25$ uses the narrower angular hypotheses stated in its own comparison. [Pitch-dependent margin in Lean](JointBands.lean) · [Conditional trial](BRIDGE_ABSOLUTE.md#a-lower-conditional-trial-with-the-pitch-dependent-wing-bounds)

### What can replace a strict two-wing bisector

Suppose a passage through $K_4$ has volume greater than $23/10$, and the two ordered marked span directions have the same nearest material axis, with each nearest axis unique. Then at least one of the following events occurs between the marks.

1. A strict simultaneous-wing pose has a polar bisector.
2. At a boundary point of the simultaneous-wing times with one full containing slab, that slab has $r+(14/25)p\ge1$.
3. On a closed time interval the body stays in one full slab and its projected normal changes nearest material axis between the endpoints. The interior of the interval has just that one full slab and lies off the closure of the simultaneous-wing times. The endpoints lie at the marks, at the closure of the simultaneous-wing times, or at an overlap of both full slabs.

In event 2, the other slab cannot be full. In fact the [orthogonal-pair theorem](JOINT_TURNS.md#orthogonal-containing-slabs-constrain-the-same-tail) gives $r<4/5$ for both normals at every overlap, and the pitch bound gives $p\le4/25$.

To prove the list, restrict the closed sets $A,C,H$ to the time interval between the marks. Suppose events 1 and 2 are absent. The polar label is defined and continuous on $H$. On its strict simultaneous-wing times this follows from the absence of event 1. At a remaining point at least one slab contains the body. When exactly one contains it, the absence of event 2 gives the strict pitch-dependent margin above. When both slabs contain it, the orthogonal-pair theorem supplies that margin for both. The [closed simultaneous-wing inclination](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310) is at least $43/50$, so the margin compares the labels throughout $H$.

At times in $A\cap C$ the orthogonal-pair theorem and the stricter inclination bound from the two full slabs give agreement of the two slab labels as well. The nearest-axis labels at the marked poses are defined by hypothesis. As in the original argument, use the perpendicular axis for the $x$ slab. It follows that the set
$$
F=H\cup(A\cap C)\cup\{t_{\rm lower},t_{\rm upper}\}
$$
is closed and has a continuous discrete label with different values at the two marks. The definitions agree on its intersections. At a mark in one slab, the other slab can give a second rule only if it also contains the body there.

Each component of the complement of $F$ has all its interior times in exactly one of the closed slab sets. Otherwise the disjoint closed intersections with the component would separate that interval. Its endpoints are in the same containing slab by closedness. The label at each endpoint is the nearest-axis label for that slab, using the fixed perpendicular convention on $C$. If the two endpoint labels agree for every component, extend the label constantly across each interval. This extension is continuous, including at accumulations of the complementary intervals, by comparison with the nearest endpoint on the side of the limit point. The two marks have different labels, a contradiction. A component with differing labels supplies event 3.

This reduces the required angular control for forcing a strict bridge bisector to two types of actual events. At a slab overlap the relative labels already follow from the two-slab section comparison. On an interval of type 3 the projected normal sweeps the intervening directions in the same full slab, so the [swept-tail inequalities](JOINT_TURNS.md#all-slab-directions-swept-before-the-marked-diagonal) apply to that whole arc.

For a type 3 interval with endpoint ratios at most $4/5$, a continuous angle lift of its projected normal crosses an entire interval from $\arctan(4/5)$ to $\arctan(5/4)$ after choosing a quadrant and applying a square symmetry. This follows from the two different nearest axes at the endpoints. The intermediate value theorem applies equally if the original motion takes a longer route. In particular a bisector at an interior time is compatible, and the same tail also satisfies every swept strip in that angular interval. At an endpoint where both full slabs contain the body, the ratio hypothesis is already supplied by the orthogonal-pair theorem. The exact polygon test uses the unit directions proportional to $(253,204)$, $(55,48)$, $(72,65)$ and $(21,20)$ and their exchanges. All eight directions lie strictly within the required interval.

The centered calculation alone leaves an angular box at trial $58/25$. The marked window bound is $143265/10^5$ and its ordered intervals are $[5962,6000]$, $[99984,99986]$, $[-1740,-1713]$, $[70710,70711]$, $[70710,70711]$ and $[-972,-941]$ at scale $10^5$. The running integral reaches $23200126000/10^{10}$ there. This is an enclosure for the test. In the absolute placement check, use the swept area caps at every height. Sum the layer bounds within each group and take the minimum with the absolute mask's integral over the same group. This couples the arc restrictions with the two absolute slab offsets.

The coupled cover at trial $58/25$ closes the full pitch range $0\le p\le15976/10^5$. It visits 1,155,194 orientation boxes, with the absolute placements resolving 272,418 of them. The largest cap in the trial is $23199999948/10^{10}$. This proves that a passage of volume greater than $58/25$ has no type 3 interval with both endpoint ratios at most $4/5$. In particular, such an interval cannot start and end at overlaps of the two full slabs, since the orthogonal-pair argument bounds both ratios there. A remaining interval of type 3 must reach either a mark or the closed simultaneous-wing set with endpoint ratio greater than $4/5$.

The one-sided cover closes the case with **any low-ratio direction and a bisector in the same containing-slab interval**. Up to a signed symmetry, take the subarc from that low-ratio direction to the first adjacent bisector. Continuity supplies the half interval of angles from $\arctan(4/5)$ through $\pi/4$, including the four rational directions above in one order. The same absolute comparison visits 2,328,542 slab boxes and uses absolute placements on 548,594 of them. Its cap is $23199999996/10^{10}$. This also excludes attainment of a bisector without crossing it on such an interval.

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --sector-transition
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --sector-half-transition
~~~

The remaining component of the full-slab times can be localized further. Take a type 3 interval and enlarge it to its maximal closed interval in the same containing slab. Its different endpoint labels force a bisector, so the one-sided cover excludes any ratio at most $4/5$ anywhere in this component. This rules out a component reaching the entrance in the lower slab, the exit in the upper slab, or an overlap of both full slabs. The entrance has ratio zero and the exit and overlap use the orthogonal-pair bound. A component attached to a marked pose in its corresponding elbow also reaches the entrance or exit along that elbow's full-slab segment. For a slab-covered passage, every maximal full-slab interval meets an end of the passage or an overlap. Thus no full-slab normal can attain a bisector at $V>58/25$ in that class, and the pasted labels force the two marked directions to use different nearest axes.

Otherwise the entire maximal interval has ratio greater than $4/5$. Its two endpoints are in the closed simultaneous-wing set. Indeed it misses the opposite full slab, which is closed, so times outside its own slab sufficiently near either endpoint lie in neither full slab. Such times approach each endpoint by maximality. The projected normal stays in one directed arc of angular radius $\arctan(1/9)$ about a square bisector, since these four arcs are disjoint. For $V>58/25$, the positive-tilt theorem below then applies throughout this entire near-bisector interval. This localizes the two-high-endpoint case even when the original angular path backtracks.

There is also a signed restriction throughout any full-slab interval at volume greater than $23/10$. Let $N_0$ be its oriented material normal at a time when the projected ratio is at least $4/5$. The orthogonal-pair theorem rules out $N(t)\cdot N_0=0$ anywhere on the interval, because all the normals there are compatible with the same body. The dot product starts at one at the reference time and stays positive by continuity on either side. Write $p_0,p$ for the signed pitches, $\kappa_0,\kappa$ for the lengths of the projected normals, and $h_0,h$ for their unit directions. Then
$$
0<p_0p+\kappa_0\kappa(h_0\cdot h),\qquad h_0\cdot h>-1/38.
$$
The numerical margin uses $|p_0|,|p|\le4/25$, $\kappa_0,\kappa\ge987/1000$, and $(4/25)^2<(987/1000)^2/38$. An angular lift of the slab normal starting at the reference time therefore stays within $\pi/2+\arcsin(1/38)$ of its reference angle throughout the interval. If the projection reaches a direction orthogonal to $h_0$ or farther around the circle, its signed pitch and the reference pitch must be nonzero with the same sign. In particular this constrains an arc that visits two perpendicular projected bisectors, even when one of its endpoint ratios exceeds $4/5$. [Continuity and scalar margin in Lean](JointBands.lean)

For a fixed body, its oriented compatible unit normals form a compact subset of the sphere, because the width of a compact body is continuous in the unit normal. A high-ratio normal $N_0$ partitions this set into two disjoint compact parts with opposite signs of $N\cdot N_0$. The minimum absolute dot product on their union is positive. This gives a sign label for a connected full-slab interval even if its image in the sphere passes through several of the material-axis sectors. If the interval reaches the entrance pose and the slab is the world $z$ slab, a high-ratio normal on it has positive component along the entrance material $z$ axis, since the oriented normal there is the entrance $z$ axis itself.

#### Pitch restrictions from a fixed chord on the full interval

Take an ordered wall chord $(\sigma,\delta)$ at a time of the closed simultaneous-wing set and keep its two material points fixed. Its material longitudinal displacement satisfies $\sigma\ge\sqrt{14}$. For any compatible oriented slab normal write $N=\kappa(q,h)$, where $h$ is its unit transverse direction and $q=p/\kappa$. The width of the slab gives
$$
(\sigma q+h\cdot\delta)^2\le1+q^2.
$$
For fixed $h$ this is exactly a pitch interval. With $d=h\cdot\delta$ its endpoints are
$$
\frac{-\sigma d-\sqrt{\sigma^2+d^2-1}}{\sigma^2-1},\qquad
\frac{-\sigma d+\sqrt{\sigma^2+d^2-1}}{\sigma^2-1}.
$$
Indeed, completing the square gives the numerator test $|(\sigma^2-1)q+\sigma d|\le\sqrt{\sigma^2+d^2-1}$. Every slab in the same interval must satisfy this test for the same material chord. If the interval contains a reference normal $N_0$ of projected ratio at least $4/5$, the hemisphere comparison further requires $q_0q+h_0\cdot h>0$. At a given $h$ one can intersect this half-line with the chord's pitch interval and the global pitch bound. [Exact pitch interval in Lean](JointBands.lean)

In particular, on the projected perpendicular to $h_0$, the nonzero pitch must have the reference sign. If $q_0>0$ and $h\cdot\delta\ge1$, that direction is excluded, since $\sigma q+d\ge1+q>\sqrt{1+q^2}$ for $q>0$. The reflected signs give the same conclusion when $q_0<0$ and $h\cdot\delta\le-1$. When $q_0=0$, both projected perpendiculars are excluded by three-dimensional orthogonality itself.

At a one-slab boundary covered by $A$, take $N_0=(p_0,\kappa_0 h_0)$ to be the actual full $z$-slab normal, and let $d_x=w_x$, $k=w_y>0$. With $h_0^\perp$ a fixed positive quarter-turn of $h_0$, the transverse $x$ and $y$ rows have components $\epsilon k/\kappa_0$ and $-\epsilon d_x/\kappa_0$ along $h_0^\perp$, for the same sign $\epsilon$. The ordered wall chord has world displacement $(X,Y,Z)$ with $X,Z\in[0,1]$ and $Y\ge4$. It therefore satisfies
$$
h_0^\perp\cdot\delta=\epsilon\,\frac{kX-d_xY}{\kappa_0}.
$$
If $4d_x-k\ge\kappa_0$ and $p_0\ne0$, the direction $-\operatorname{sgn}(p_0)\epsilon h_0^\perp$ is excluded on the entire full-slab interval containing this endpoint. If $-4d_x\ge\kappa_0$, the excluded perpendicular is $\operatorname{sgn}(p_0)\epsilon h_0^\perp$. The relevant signed quarter-turn cannot occur even when the endpoint ratios exceed $4/5$: an angular lift exceeding that quarter-turn on that side would realize the excluded direction by continuity. For example, the reference $p_0=600/10009$, $\kappa_0=9991/10009$, $h_0=(8319,8200)/11681$ and $(d_x,k)=\kappa_0(8,15)/17$ meets the first condition with equality, so the conclusion holds for every allowed wall chord at that frame. [Signed pitch obstruction in Lean](JointBands.lean)

A further restriction follows from the two continuous scalar functions giving angle and pitch. For a chosen endpoint angle on one side of the bisector, take its first occurrence after a bisector and then take the last bisector before that occurrence. The intervening angle stays between the two chosen values. Given a proposed pitch ceiling on this segment, either the segment supplies every intervening angle within the ceiling, or it supplies a bisector already above the ceiling or a pose at the ceiling within the angular interval. This uses the intermediate value theorem again when the initial pitch is within the ceiling and a later pitch exceeds it. It allows a narrower swept width to be tested together with an actual high-pitch alternative.

#### A quantitative restriction near the projected perpendicular

Suppose $V>58/25$. For a full-slab interval with a reference normal $N_0$ of transverse ratio at least $4/5$, put $m=1/132$. The [quantitative slab comparison](JOINT_TURNS.md#a-quantitative-separation-from-perpendicular-slabs) gives $|N(t)\cdot N_0|>m$ at every time; the sign is positive on the whole interval by continuity and the value one at the reference. This gives a uniform margin depending only on the trial volume. In particular, at a projected perpendicular the signed pitches satisfy $p_0p>m$. Since $|p_0|,|p|\le4/25$, each has magnitude greater than $25/528$. A high-ratio reference of pitch at most $25/528$ in magnitude therefore prevents either projected quarter-turn on that interval.

There is a stronger directional restriction when the reference is a one-slab endpoint on the closed bridge set and $r_0+(14/25)|p_0|<1$. If $r_0\ge991/1000$, the full-slab interval cannot visit the other projective bisector. Indeed the angle $\delta$ from $h_0$ to its nearest directed bisector satisfies $\sin\delta=(1-r_0)/\sqrt{2(1+r_0^2)}\le(5/9)(1-r_0)$. The endpoint pitch gives $|p_0|\,|p|<(2/7)(1-r_0)$. Thus $\kappa_0\kappa(h_0\cdot h)>m-(2/7)(1-r_0)>\sin\delta$, using $(2/7+5/9)(9/1000)<1/132$. This places every projected direction strictly within angle $\pi/2-\delta$ of $h_0$ and therefore within angle $\pi/2$ of the nearer directed bisector. A sector change on this interval can pass through that bisector only. [Exact angle margins in Lean](JointBands.lean)

For a signed restriction with an arbitrary fixed ordered wall chord $(\sigma,\delta)$, orient all normals on the interval so that $q_0=p_0/\kappa_0>0$. Write $N=\kappa(q,h)$ and $t=h_0\cdot h$. The dot product gives $q_0q+t>m$, since $\kappa_0\kappa\le1$. At any direction with $t\le m$ we have $q>(m-t)/q_0\ge0$. The slab pitch bound gives $q\le1/6$. The chord test then implies
$$
h\cdot\delta \le \sqrt{1+q^2}-\sigma q
\le 1-(\sigma-1/12)q.
$$
Here $\sqrt{1+q^2}\le1+q^2/2\le1+q/12$. Every projected direction with $t\le m$ must therefore obey the single linear inequality
$$
h\cdot \bigl(q_0\delta-(\sigma-1/12)h_0\bigr)< q_0-(\sigma-1/12)m. \tag{4}
$$
The interval excludes each forbidden direction for the same fixed chord. Its continuous angular lift cannot pass through an excluded direction. This is also a test for an arc whose end ratio exceeds $4/5$.

At the one-slab boundary frame with $p_0=600/10009$, $\kappa_0=9991/10009$, $h_0=(8319,8200)/11681$ and $(w_x,k)/\kappa_0=(5,12)/13$, take $\epsilon=1$ in the wall-chord formula above. At $h=-h_0^\perp$ every ordered wall chord obeys $h\cdot\delta\ge8/13$. At $t=0$, (4) requires
$$
h\cdot\delta < 1-\frac{217}{60}\frac{9991}{132\cdot600}
=\frac{2583953}{4752000}<\frac8{13},
$$
using $\sigma\ge\sqrt{14}>37/10$. Thus this oriented quarter-turn is impossible. For the admissible world displacement $(1,4,0)$ we have $\sigma=529523/130117$ and $h\cdot\delta=8/13$. The two-point width inequality alone allows $q=1/100$ with the same sign as $q_0$. [Signed chord comparison and example in Lean](JointBands.lean)

#### A bisector comparison from two endpoint normals

At $V>58/25$, suppose two compatible normals have their projected directions on opposite sides of the same directed square bisector, within its high-ratio arc of ratios at least $4/5$. If both satisfy $r_i+(14/25)|p_i|<1$, the pair is impossible when **at least one ratio is at least $199/200$**, or when both ratios are at least $989/1000$. This excludes those endpoint regimes in the type 3 case whose maximal full-slab interval stays above ratio $4/5$ and whose two boundary endpoints satisfy the gate.

Resolve $N_i$ in the material longitudinal direction, the selected transverse bisector and its transverse perpendicular. Denote these components by $(p_i,C_i,\pm b_i)$. Here $C_i>0$, $b_i>0$ and the signs are opposite. The arctangent margin gives $b_i\le(5/9)(1-r_i)\le1/9$. The endpoint gate gives $|p_i|<(25/7)\sin\delta_i<(11/3)b_i$, using $1-r_i\le2\sin\delta_i$ and $\kappa_i\ge987/1000$. Also $C_i>49/50$ from $|p_i|\le4/25$ and $b_i\le1/9$.

Take the convex combination $N=\lambda_1N_1+\lambda_2N_2$ with $\lambda_1=b_2/(b_1+b_2)$ and $\lambda_2=b_1/(b_1+b_2)$. Its transverse component is exactly along the bisector. The width of the whole body in this unnormalized vector is at most one, by subadditivity and homogeneity of width. Put $\nu=\|N\|$. The unit normal $N/\nu$ therefore fits a slab of width at most $1/\nu$.

The end layer cut can retain the two original slabs during its volume estimate. Shift their scalar coordinates $a_i$ so each is in $[0,1]$. Keep the points with $\lambda_1 a_1+\lambda_2 a_2\le\nu$, giving a compact subset $S$ in a unit bisector slab. In the discarded part put $s=1-\lambda_1 a_1-\lambda_2 a_2$. At fixed $0\le s<1-\nu$, the coordinate $1-a_1$ ranges over a length at most $s/\lambda_1$. The volume Jacobian of the coordinates $(s,1-a_1,\xi)$, where $\xi$ increases along a unit cross product direction, is $1/(\lambda_2\sin\gamma)$ for the angle $\gamma$ between $N_1,N_2$. The range of $\xi$ is at most the diameter $D<23/4$. Thus
$$
|B\setminus S|\le\frac{D(1-\nu)^2}{2\lambda_1\lambda_2\sin\gamma}
=\frac{D(1-\nu)\tan(\gamma/2)}{1+\nu},
$$
where the equality uses $1-\nu^2=2\lambda_1\lambda_2(1-\cos\gamma)$. This estimates the triangular cross-section of the end layer using both original unit widths.

For the first regime take $r_1\ge199/200$. Then $b_1\le1/360$ and $|p_1|<1/112$. The longitudinal component of $N$ is at most $1/112+(11/3)b_1$ in magnitude. The loss of its bisector component from one is at most
$$
\frac{50}{99}\bigl((130/9)b_1^2+(7/10)b_1\bigr)\le e_*,\qquad
e_* =\frac{50}{99}\left(\frac{130}{9\cdot360^2}+\frac{7}{10\cdot360}\right).
$$
Indeed $1-C_i=(p_i^2+b_i^2)/(1+C_i)$, the first term uses $|p_1|\le(11/3)b_1$, and the second uses $\lambda_2\le b_1/b_2$ and $(p_2^2+b_2^2)/b_2\le(4/25)(11/3)+1/9<7/10$. The normalized pitch is less than $1/50$. Since each $C_i>49/50$, the angle between them satisfies $\tan(\gamma/2)<1/4$. The $1/50$-pitch bisector cap and the end-layer bound give
$$
V<\frac{23184}{10000}+\frac{23}{4}\frac{e_*}{2-e_*}\frac14<58/25.
$$

Two conditions on small endpoint pitches also suffice. In these cases the gate is unnecessary. If both ratios are at least $41/50$ and $|p_i|\le197/10000$, the sine formula gives $b_i<99/1000$ and hence $C_i>9948/10000$. The normalized pitch is less than $1/50$ and $\tan(\gamma/2)<13/125$, so the same cap plus the layer bound is below $58/25$. This includes the gated case of both ratios at least $989/1000$, since then $|p_i|<11/560<197/10000$. If both ratios are at least $4/5$ and $|p_i|\le9/1000$, use $C_i>99/100$, normalized pitch below $1/100$ and $\tan(\gamma/2)<3/20$. The smaller-pitch cap plus the layer bound is again below $58/25$.

An endpoint that is itself a bisector at the required pitch already gives a tested slab. [Small-pitch bisector caps](JOINT_TURNS.md#a-small-pitch-bisector-slab-cap-for-subsets) · [Exact constants in Lean](JointBands.lean)

In the remaining two-high-endpoint case the projected normal sweeps at least angle $\arctan(1/399)$ on each side of its bisector, and at least $\arctan(11/1989)$ on one side. Indeed both endpoint ratios are below $199/200$ and at least one is below $989/1000$. The margin formula $\tan\delta=(1-r)/(1+r)$ and the intermediate value theorem give the stated arcs on the full-slab interval. This supplies a uniform positive angular interval for the swept-strip comparison.

On the part of this arc with ratio at least $199/200$ connected to the bisector, the absolute pitch stays above $1/100$. Indeed the final two intervals of the small-pitch cap exclude every compatible normal with ratio at least $199/200$ and $6/1000\le |p|\le1/100$. At the bisector the exact-direction cap gives $|p|>1/50$. Continuity supplies the magnitude bound throughout the connected part. At any direction of this arc the swept full width at tail level $t\ge c$ can use
$$
\max_{q\in\{1/100,P_0\}}\frac{1+q(2c+p_d-2t)}{\sqrt{1-q^2}},
\qquad P_0=15976/10^5 .
$$
The endpoint comparison follows from concavity of $\sqrt{1-q^2}$ in the existing swept-strip estimate, now on $[1/100,P_0]$. At every $t\ge c+p_d/2+P_0/2$ this width is at most the value at $1/100$, since its derivative has the sign of $q+p_d+2c-2t$. [Small-pitch caps](JOINT_TURNS.md#a-small-pitch-bisector-slab-cap-for-subsets) · [Swept-strip estimate](JOINT_TURNS.md#all-slab-directions-swept-before-the-marked-diagonal)

#### End-layer bounds for several containing slabs

Let $N_1,N_2,N_3$ be linearly independent compatible normals, and take positive weights $\lambda_i$ summing to one. Write $N=\sum_i\lambda_i N_i$ and $\nu=\|N\|>0$. Shifting the three slab coordinates gives $a_i\in[0,1]$. Keeping $\sum_i\lambda_i a_i\le\nu$ puts the retained material in a unit slab of normal $N/\nu$. In the omitted part the three nonnegative deficits $1-a_i$ satisfy $\sum_i\lambda_i(1-a_i)<1-\nu$. Their coordinate map has absolute determinant $|\det(N_1,N_2,N_3)|$. The volume of the enclosing tetrahedron gives
$$
|B\setminus S|\le\frac{(1-\nu)^3}{6\lambda_1\lambda_2\lambda_3 |\det(N_1,N_2,N_3)|}.
$$
Any two of the deficits alone give the alternative bound $D(1-\nu)^2/(2\lambda_i\lambda_j\|N_i\times N_j\|)$. Use their triangular region and the diameter bound on the third coordinate in the cross product direction. This also gives the corresponding estimate for a mixture of more than three compatible normals.

#### Compatible normals in a bisector cap lie on one side in their tangent projection

Fix a directed material square bisector $e$ in the transverse plane. If $V>58/25$, the projections onto $e^\perp$ of all compatible unit normals with $N_i\cdot e\ge199/200$ satisfy a common inequality $j\cdot v>1/200000$ for some unit $j\in e^\perp$. In particular the compatible normals with projected direction exactly $e$ and absolute pitch at most $99/1000$ have one common nonzero pitch sign.

Suppose the tangent convex hull contains $v$ with $\|v\|\le\epsilon=1/200000$. By Carathéodory in the plane, choose at most three normals with positive weights whose convex combination $N$ projects to $v$. Its norm $\nu$ is at least $\rho=199/200$. If $\nu=1$ it already gives a unit slab. If $\nu<1$, set $s_*=101/1000$. Every pair has $\tan(\gamma_{ij}/2)<s_*$ by the spherical cap bound $\gamma_{ij}\le2\arccos\rho$. The variance identity gives
$$
1-\nu^2=\sum_{i<j}\lambda_i\lambda_j\|N_i-N_j\|^2
\le 2s_*\sum_{i<j}\lambda_i\lambda_j\sin\gamma_{ij}.
$$
There are at most three pairs, so some $\lambda_i\lambda_j\sin\gamma_{ij}$ is at least $(1-\nu^2)/(6s_*)$. Use those two deficits in the end-layer estimate. The omitted volume is at most
$$
\frac{3D(1-\nu)s_*}{1+\nu}\le\frac{3(23/4)(1-\rho)s_*}{1+\rho}.
$$
The retained material fits a unit slab of normal $N/\nu$. Its width along $e$ is at most $1+2D\epsilon/\rho$, since $\|N/\nu-e\|\le2\|v\|/\rho$. The inequality follows by decomposing $N$ along $e$ and using $\nu-N\cdot e=\|v\|^2/(\nu+N\cdot e)\le\|v\|$. Cut the second end layer using the tilted-line bound in the [small-pitch cap](JOINT_TURNS.md#a-small-pitch-bisector-slab-cap-for-subsets), here with pitch zero. The sum of the unit bisector cap and the two omitted layers is at most
$$
\frac{23153456644}{10^{10}}+\frac{3(23/4)(1-\rho)s_*}{1+\rho}
+\frac{60(23/4)\epsilon}{7\rho}<58/25.
$$
Thus the tangent convex hull excludes the closed ball of radius $\epsilon$. If the cap of normals is nonempty, this hull is compact because the width of a compact body is continuous. The unit vector toward its closest point to zero gives the asserted strict inequality. When two projected directions in the cap lie at perpendicular signed displacements $b_1,-b_2$ from the bisector direction, the inequality also forces $p_1/b_1+p_2/b_2$ to have the sign of the longitudinal component of $j$. This follows by adding the two inequalities after division by $b_1,b_2$. The sign agrees with the pitch of any exact-bisector normal in the same cap. [Exact constants in Lean](JointBands.lean)

#### A common pitch sign across an entire high-ratio sector

Let $B$ pass $K_4$ with volume greater than $2312/1000$. In any one directed transverse sector of ratios at least $4/5$ around a square bisector, all compatible normals projecting to that sector have the same nonzero pitch sign. This compares directions across separate times or separate full-slab intervals. At a fixed projected direction in that sector the same conclusion holds at volume greater than $231/100$.

If two pitches had opposite signs, average the two normals with positive weights cancelling the longitudinal component. Its projected direction $h$ stays in the same sector by convexity of the planar wedge. Put $\rho=19617/20000$. Both normals have component along the sector bisector at least $(987/1000)\sqrt{1-(1/9)^2}>\rho$, so the mixture has length $\nu>\rho$ and $\tan(\gamma/2)<1/5$.

For a sharper layer estimate write the two normals as $C_1 h+T_1 v$ and $C_2 h-T_2 v$, where $v\perp h$ is unit and $T_i\ge0$. The weights satisfy $\lambda_1 T_1=\lambda_2 T_2$. Put $P=|v\cdot e_s|$ for the material longitudinal axis $e_s$. A chord parallel to their cross product has a transverse component of length $P$ times its own length. Such chords have length at most $\sqrt2/P$ for $P>0$, by the square tube. This replaces the diameter in the layer estimate, which needs the chord length at fixed values of the two slab coordinates.

The projected angle deviations $\theta_i$ from $h$ have sum at most $2\arctan(1/9)$. Since $\tan\theta_i=T_i\sqrt{1-P^2}/C_i$, their tangent sum is at most $\tan(2\arctan(1/9))=9/40$ and hence $(T_1+T_2)\sqrt{1-P^2}\le9/40$. If $T_1+T_2\le M_0$, the bounds $C_i,\cos\gamma\ge\sqrt{1-M_0^2}$ follow from $\gamma<\pi/2$ and $\sin\gamma\le T_1+T_2$. The equality of weighted tangent magnitudes gives $1-\nu\le T_1T_2/(1+\min C_i)$. Thus the following rational inputs bound the layer in the three ranges.

| Range of $P$ | Cross-product line length | $1-\nu$ | $\tan(\gamma/2)$ |
| --- | --- | --- | --- |
| $P\le2/5$ | $23/4$ | $1/125$ | $13/100$ |
| $2/5\le P\le7/10$ | $25/7$ | $27/2000$ | $1/6$ |
| $7/10\le P$ | $100/49$ | $1-\rho$ | $1/5$ |

In the first two rows use $M_0=1/4,9/28$ respectively. The last uses the original sector bound. Each row gives an omitted volume below $41/10000$. Adding the [zero-pitch cap](JOINT_TURNS.md#zero-pitch-slabs-in-the-high-ratio-sector) gives a total below $2312/1000$ in the primary comparison and below $58/25$ independently on the alternate partition.

When the projected direction is common to the two normals, the cross-product lines are transverse. Use their length bound $\sqrt2<10/7$ along with $\nu\ge987/1000$ and $\tan(\gamma/2)<1/6$. In that case the primary cap gives volume below $231/100$. A compatible normal of zero pitch is excluded by the zero-pitch cap itself. [Rational margins in Lean](JointBands.lean)

At $V>58/25$ this sector also has a uniform lower bound $|p|>1/2000$ for every compatible normal. If $N=(p,\kappa h)$ satisfied $|p|\le1/2000$, subadditivity of width gives width at most $(1+(23/4)|p|)/\kappa<1+29/10000$ in the pure transverse direction $h$. An end layer of thickness $d$ in that direction has volume at most $4d/\kappa_*$. To see this fix its slab coordinate and the other transverse coordinate, obtaining an original material line of occupied length at most $2\sqrt2/\kappa_*$. The coordinate change has Jacobian at most $\sqrt2$ since one component of $h$ is at least $1/\sqrt2$ in magnitude. Trim to a unit slab and use the zero-pitch cap. The result is less than $58/25$ at $d=29/10000$. [Exact constants in Lean](JointBands.lean)

The sign comparison also controls portions of the body at a bridge. Let two unit slabs have normals projecting into the same high-ratio directed sector, and let $a_1,a_2$ be the volumes of $B$ outside the respective slabs. If the pitches have opposite signs, then at $V>58/25$
$$
a_1+a_2\ge V-23078586244/10^{10}-41/10000>1/125.
$$
If either slab contains volume at most $23/10$, the inequality follows from that omission alone. Otherwise both pitches are at most $P_0$ in magnitude by the [subset pitch argument](JOINT_TURNS.md#a-volume-cap-inside-any-orthogonal-pair-of-slabs). Apply the two-slab layer cut to the intersection of the two portions. Its volume is at least $V-a_1-a_2$, and its geometry lies in the original material tube and the same moving marked windows. The zero-pitch comparison bounds the retained part, and the same diameter and transverse chord bounds give layer volume below $41/10000$. A single slab of zero pitch in the sector must omit at least $V-23078586244/10^{10}$.

For the normalized world $z$ slab the omitted material is precisely the upper wing, and for the world $x$ slab it is the lower wing. In particular a near-full slab missing at most $1/250$ volume shares the common pitch sign with every such near-full slab in the same sector. If the sign differs from a whole-body slab observed earlier in that sector, the corresponding wing now has volume greater than $1/125$. [Exact mass margins in Lean](JointBands.lean)

#### Centered trimming of the two containing slabs

In an ordinary passage through $K_4$, the occupied length on **every** fixed material line is at most three. If its occupied span $D$ is at most three, this follows from containment in that span. Otherwise choose its two extremal material points, which exist by compactness on the line. The [compulsory chord gap](AXIAL_CHORD.md) bounds the occupied length by

$$
D\left(1-\sqrt{\frac{D-3}{D+1}}\right)<3 .
$$

For the strict comparison, square $(D-3)/D$ and the square root. After cancelling the positive factor $D-3$, the comparison reduces to $(D-3)(D+1)<D^2$. This bound allows disconnected line sections and applies in particular along the cross product of any two slab normals.

Suppose a measurable subset $S$ of the body lies in two unit slabs. Write $a_i\in[0,1]$ for their translated coordinates with unit normals $N_i$. For weights $\lambda_i>0$ summing to one put $N=\lambda_1 N_1+\lambda_2 N_2$ and $\nu=\|N\|>0$. Retain the central interval

$$
(1-\nu)/2\ \le\ \lambda_1 a_1+\lambda_2 a_2\ \le\ (1+\nu)/2.
$$

The retained set is in a unit slab perpendicular to $N$. Each end cut is inside a triangle of area $(1-\nu)^2/(8\lambda_1\lambda_2)$ in the two slab coordinates. For the upper cut use deficits $1-a_1,1-a_2$. If $\gamma$ is the angle between the two normals and $L$ bounds the length on the cross-product lines, Fubini's theorem in the two slab coordinates and the cross-product coordinate gives total lost volume at most

$$
\frac{L(1-\nu)^2}{4\lambda_1\lambda_2\sin\gamma}
=\frac{L(1-\nu)}{2(1+\nu)}\tan(\gamma/2). \tag{7}
$$

The identity uses $1-\nu^2=2\lambda_1\lambda_2(1-\cos\gamma)$. The line bound allows $L=3$, or the smaller transverse-width bound if available. In particular the sum of the two end losses is bounded by half the corresponding one-end estimate with the same line bound. For three independent normals the same choice replaces the one-end tetrahedron coefficient $1/6$ by $1/24$ since there are two tetrahedra of half the depth.

Apply (7) to the intersection of the two slabs in the preceding opposite-pitch comparison. The normal combination cancelling the pitches still has $\nu>19617/20000$. In the three rows of its angular table use $L=3,3,100/49$, respectively. The three resulting loss bounds are $156/198085$, $135/79234$ and $3830/1941233$, all below $1/500$. For equal projected directions use $\nu\ge987/1000$, $\tan(\gamma/2)<1/6$ and $L<10/7$, giving loss below $4/5000$.

Consequently two unit slabs of opposite pitch in a common directed high-ratio sector have intersection with the body of volume at most $23098586244/10^{10}$, using the primary zero-pitch subset cap. The bound for equal projected directions is $23086586244/10^{10}$. If the intersection initially has volume at most $23/10$, both bounds already hold. Otherwise the subset pitch restrictions and the angular table apply to its two containing slabs. In particular at $V>231/100$ every compatible normal in a given directed high-ratio sector has the same nonzero pitch sign. At $V>58/25$, the sum of masses outside two opposite-pitch slabs in such a sector exceeds $1/100$. For equal projected directions it exceeds $11/1000$. If one slab contains the whole body, the lower bound applies to the single other omission. [Subset pitch restriction and zero-pitch cap](JOINT_TURNS.md#a-volume-cap-inside-any-orthogonal-pair-of-slabs) · [Line and rational bounds in Lean](JointBands.lean)

#### Wider compulsory angles for a gated full-slab transition

The [extended bisector subset comparison](JOINT_TURNS.md#a-small-pitch-bisector-slab-cap-for-subsets) bounds the volume in an exact bisector slab of pitch at most $7/125$ by less than $9279/4000$. Combining this cap with (7) excludes two compatible normals on opposite sides of a directed bisector at $V>58/25$ if both satisfy the gate and either

- at least one of their projected ratios is at least $981/1000$, or
- both projected ratios are at least $1211/1250$.

Here the sector still has ratios at least $4/5$. Resolve the normals as $(p_i,C_i,\pm b_i)$ as in the earlier endpoint comparison. Put $x_i=b_i/C_i$ and $y_i=|p_i|/C_i$. The gate is $|p_i|<(25/7)x_i/(1+x_i)$. The sign result above makes the pitches agree in sign. The mixture cancelling the two $b$ components has absolute longitudinal-to-bisector ratio

$$
\frac{x_2 y_1+x_1 y_2}{x_1+x_2}.
$$

If $r_1\ge981/1000$, then $x_1\le\beta=19/1981$, $|p_1|\le19/560$ and $C_1>999/1000$. Put $A=(19/560)/(999/1000)$ and $B(x)=(50/49)\min\{(25/7)x/(1+x),4/25\}$. If $B(x_2)\le A$, the mixed ratio is at most $A$. Otherwise the bound obtained by replacing $y_1,y_2$ by $A,B(x_2)$ increases with $x_1$, so substitute $\beta$. The function

$$
\frac{A x+\beta B(x)}{\beta+x}
$$

increases until the saturation point $x_*=28/597$ and decreases afterwards. Before saturation write $B(x)=c x/(1+x)$. For $0\le x\le y\le x_*$ the cross multiplication difference is

$$
\beta(y-x)\left(A+\frac{c(\beta-xy)}{(1+x)(1+y)}\right)\ge0
$$

since $x_*^2<\beta$. After saturation $B$ is constant and larger than $A$. The value at $x_*$ is below $7/125$, which bounds the actual pitch of the mixed unit normal as well.

The following loss estimate also applies when the first normal is ungated and $b_1\le1/100$. With $s=\sin(\gamma/2)$ and $c_0=\cos(\gamma/2)$, the right side of (7) is $2L\lambda_1\lambda_2s^3/((1+\nu)^2c_0)$. Because the two pitches have the same sign, their difference is at most $4/25$. The bisector components differ by at most $1/50$. If $b_2\le1/20$, then $s<431/5000$ and $\lambda_1\lambda_2\le1/4$. Otherwise $s<101/1000$ and $\lambda_1\lambda_2\le5/36$, since $b_1/b_2\le1/5$. Both cases use $L=3$, $\nu>49/50$ and $c_0>99/100$. Thus the loss is less than $1/4000$. In the first endpoint regime $b_1\le x_1<1/100$ and combining this loss with the bisector cap contradicts $V>58/25$.

In the second regime $x_i\le39/2461$, $|p_i|\le39/700$, and $C_i>499/500$. Thus $\nu>499/500$, the normalized pitch is below $(39/700)/(499/500)<7/125$ and $\tan(\gamma/2)<1/12$. Equation (7) again gives loss below $1/4000$.

It follows that the remaining gated type 3 arc extends from its directed bisector to a projected deviation with tangent greater than $19/1981$ on each side and greater than $39/2461$ on at least one side. This uses the continuous projected angle on one containing-slab interval. The earlier bounds were $1/399$ and $11/1989$.

There is also a pitch floor inside this angular patch. Suppose a compatible normal has $0<b_1\le 1/100$ and there is a gated compatible normal on the opposite side of the same bisector. Then at $V>58/25$,

$$
|p_1|+(11/3)b_1>137/2500 .
$$

Otherwise the cancelling mixture has absolute longitudinal component at most $|p_1|+(b_1/b_2)|p_2|\le137/2500$, with $\nu>49/50$, so its normalized pitch is less than $7/125$. The ungated small-side loss estimate gives the same contradiction. At $b_1=0$ the extended bisector cap applies directly. In the gated type 3 interval an opposite-side endpoint is available on each side. Since $b_1\le|\tan\theta|$ for projected deviation $\theta$, every compatible normal with $|\tan\theta|\le1/250$ there has pitch magnitude greater than $1/25$, and every one with $|\tan\theta|\le1/800$ has pitch magnitude greater than $1/20$. [Exact scalar comparisons in Lean](JointBands.lean)

The exact gated-arc test uses the Pythagorean directions $(697,696)/985$, $(7809,7760)/11009$ and $(10528,10335)/14753$ on both sides of the bisector. Their pitch floors are $1/20$, $1/25$ and $1/50$, respectively. For the last direction the tangent of its deviation from the bisector is $193/20863$, and the pitch floor follows directly from the linear bound above. The direction $(572,555)/797$ has tangent deviation $17/1127$ and is used on the longer side with pitch floor zero. At tail level $u$ the swept full-width bound is the maximum at the two endpoints of each allowed absolute pitch interval, by concavity of the transverse factor as in the [swept-strip estimate](JOINT_TURNS.md#all-slab-directions-swept-before-the-marked-diagonal). The bisector itself is tested at pitches above $7/125$. The angular orders of the marked direction account for either choice of longer side. The primary cover visits 2,276,274 slab boxes and uses absolute placements on 557,238 of them; its cap is $23199999996/10^{10}$, strictly below $58/25$. The alternate partition visits 3,666,370 slab boxes and uses absolute placements on 1,035,105 of them; its cap is $23199999930/10^{10}$, also strictly below $58/25$. Both partitions therefore close the residual gated arc at trial $58/25$. [Rational direction comparisons in Lean](JointBands.lean)

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --gated-slab-transition
~~~

#### A high-ratio slab forces longitudinal width asymmetry

At $V>58/25$, if $N=(p,\kappa h)$ is compatible and the ratio of $h$ is at least $4/5$, then the width of $B$ in the reflected unit normal $(-p,\kappa h)$ exceeds $1+1/200$. In particular $B$ has Hausdorff distance greater than $1/400$ from its reflection across any transverse material plane. Indeed the widths of two bodies at Hausdorff distance $e$ differ by at most $2e$ in every unit direction, and the reflection reverses just the longitudinal normal component.

Suppose the reflected width is at most $1+\delta$ with $\delta=1/200$. If $|p|\le1/100$, averaging the two normals gives width at most $(1+\delta/2)/\kappa<1+27/10000$ along $h$. The pure transverse layer bound of $4d/\kappa_*$ and the zero-pitch cap give a contradiction. For $1/100\le |p|\le4/25$ shift the two slab coordinates into $a_1\in[0,1]$ and $a_2\in[0,1+\delta]$. Keep $(a_1+a_2)/2\le\kappa$. The discarded part has deficits with sum at most $2(1-\kappa)+\delta$, whose triangular area is $2(1-\kappa+\delta/2)^2$. The Jacobian of the two slab coordinates with a unit perpendicular coordinate is $2|p|\kappa$, and the cross-product lines have length at most $\sqrt2<10/7$. Hence the lost volume is at most
$$
\frac{10}{7\kappa_*}\frac{\bigl(|p|^2/(1+\kappa_*)+\delta/2\bigr)^2}{|p|}.
$$
The positive function $(a t^2+b)^2/t=a^2t^3+2ab t+b^2/t$ is convex for $t>0$ when $a,b\ge0$. Its upper bound on the stated interval follows from the endpoint values, giving loss below $1/400$. Adding the zero-pitch cap for the retained material again gives less than $58/25$. [Rational margins in Lean](JointBands.lean)

#### A positive wing depth along the short transition

Normalize the passage so the rightmost $x$ coordinate is one and the smallest $z$ coordinate is zero. At an $A$ pose with projected slab ratio at least $4/5$, set $N_1=R^{-1}e_z$ and $N_2=R^{-1}e_x$. If $|w_x|\le15976/10^5$ and $V>58/25$, the [quantitative slab comparison](JOINT_TURNS.md#a-quantitative-separation-from-perpendicular-slabs) gives $\min x<-1/120$. Indeed the two normals are orthogonal, the first fits a unit slab, and the width in the second normal is $1-\min x$. In the $C$ case the same comparison gives $\max z>1+1/120$ when $|w_z|\le15976/10^5$. The primary cover permits $1/100$ in both conclusions.

Every continuous sector change staying in a full slab includes a projected bisector. At that pose, even if both end normals approach the same bisector, the axis must have lateral tilt above $15976/10^5$ in the other normal or the remaining wing must have the stated depth. For a short arc lying entirely in ratios at least $4/5$, the alternative holds at every time. The depth refers to the outer-wall normalization, which is continuous along the entire motion. [Translation normalization](../extremal/ORIENTATIONS.md#removing-the-translations)

The [volume bound for subsets](JOINT_TURNS.md#a-volume-cap-inside-any-orthogonal-pair-of-slabs) removes the lateral tilt hypothesis for the actual exterior wing. In an $A$ pose of transverse ratio at least $4/5$, apply that bound to the material in the two slabs $0\le x,z\le1$. Since the entire body is in the $z$ slab, the omitted material is exactly the lower exterior wing. Its volume is at least $V-23/10$. At $V>58/25$ this exceeds $1/50$, and its normalized depth $-\min x$ exceeds $1/50$ as well, since every $x$ section of the wing lies in a unit square. In the reflected $C$ case the upper wing has the same mass floor and $\max z-1>1/50$. These bounds hold at every such time in the full-slab interval, including a projected bisector of a transition with arbitrarily close end directions. At a strict bridge with either projected normal of ratio at least $4/5$, the same core comparison requires the **sum** of the two exterior wing volumes to be at least $V-23/10$.

The bound also applies after translating the companion slab. In the $A$ case of a high-ratio full $z$ slab, for $s\ge0$ use the companion $-s\le x\le1-s$. With $d=-\min x$, this gives the paired inequality
$$
\operatorname{vol}(B_t\cap\{x<-s\})+\operatorname{vol}(B_t\cap\{x>1-s\})\ge V-23/10.
$$
The first term is at most $(d-s)_+$ from the unit cross-section of the wing. Thus for each $s\ge0$ the material within $s$ of the outer wall $x=1$ has volume at least $[V-23/10-(d-s)_+]_+$. This can constrain the outer-wall mass in an absolute mask of a shallow one-wing pose.

#### A fixed portion of the wing through a short rotation

Normalize the horizontal translations throughout the motion. For a fixed material point $a$, its normalized lower depth is
$$
-x_t(a)=\max_{q\in B} N_x(t)\cdot(q-a)-1,
\qquad N_x(t)=R_t^{-1}e_x.
$$
The absolute change in this depth is at most $D\|N_x(t)-N_x(t_0)\|$, where $D$ is the body diameter. This follows by comparing the same linear forms inside the two maxima and using $|q-a|\le D$. The analogous estimate holds for the normalized upper depth $z_t(a)-1$. Each material point lost from the lower wing between two poses was in a slab of this thickness next to $x=0$ in the first pose. The wing has unit transverse cross-section, so the volume lost is at most the same thickness.

On any time interval $I$ containing $t_0$, if $\|N_x(t)-N_x(t_0)\|\le\epsilon_x$ throughout $I$, the subset
$$
E=\{a\in B:x_{t_0}(a)<-D\epsilon_x\}
$$
stays in the lower wing at every time of $I$. Its volume is at least the initial wing mass minus $D\epsilon_x$. At a high-ratio $A$ pose with $V>58/25$, this leaves more than $1/100$ volume in the same wing for the whole interval whenever $\epsilon_x\le1/575$, since $D<23/4$. The angular comparison depends on the world $x$ normal pulled back to material coordinates, even when the containing $z$ slab changes its direction.

If $t_0$ is an $A$ boundary, keep a fixed upper support $b$ there with $x\ge0$, $y\ge5$, $z=1$. Let $\epsilon_y,\epsilon_z$ bound the changes of the corresponding two unit normals from $t_0$ across $I$. At each such time, $x_t(b)\ge-D\epsilon_x$, $z_t(b)\ge1-D\epsilon_z$, and $y_t(b)-y_t(a)\ge4-D\epsilon_y$ for every $a\in E$. The last estimate uses the material displacement $b-a$ directly, so the vertical translation cancels. In the tetrahedron estimate below, set $h(a)=y_t(b)-y_t(a)-(4-D\epsilon_y)$. The three nonnegative deficits $(-x_t(a),h(a),1-z_t(a))$ now have budget at most
$$
\|v\|_1-4F_y+D(F_x\epsilon_x+F_y\epsilon_y+F_z\epsilon_z).
$$
Hence the same tetrahedron volume formula applies to $E$ using this budget at every time of $I$. This retains a common support and a common positive portion of material when the full-slab arc reaches a tested transverse direction near a boundary.

#### A longer chord forced by wing mass

In $K_4$ at a strict two-wing pose, let $m_-,m_+$ be the wing masses. The argument below also allows one wing of mass zero at a one-slab boundary if its wall support is present. If $m=m_-+m_+>1/50$, there are points $P_-,P_+$ in the respective closed exterior arms of the same pose, including their boundary faces, whose chord length is **greater than $40437/10000$**.

For $a_->0$ define $J_-$ as the maximum of $1-y+a_-(-x)$ on the closure of the lower wing. Its projection to the two deficit coordinates $1-y,-x$ lies in the triangle of area $J_-^2/(2a_-)$. Since the omitted $z$ coordinate ranges over a unit interval, $m_-\le J_-^2/(2a_-)$. The same argument on the other wing with coordinates $y-5,z-1$ gives $J_+\ge\sqrt{2a_+m_+}$. The maxima are attained in the closures. When the weight is zero choose any point in that closed wing or its wall support. Its height deficit is nonnegative.

For a free parameter $\lambda>0$ allocate $a_-=\lambda m_-/m$ and $a_+=\lambda m_+/m$. Choose $P_-,P_+$ by the two maxima, and write $(X,Y,Z)=P_+-P_-$. The two horizontal displacements are nonnegative, with $X\ge-x(P_-)$ and $Z\ge z(P_+)-1$. Their height displacement is $4+(1-y(P_-))+(y(P_+)-5)$. Hence
$$
Y+a_-X+a_+Z\ge4+\sqrt{2a_-m_-}+\sqrt{2a_+m_+}=4+\sqrt{2\lambda m}.
$$
Since $a_-^2+a_+^2\le\lambda^2$, Cauchy–Schwarz gives the chord length bound $(4+\sqrt{2\lambda m})/\sqrt{1+\lambda^2}$. For $\lambda=(7/24)^2$ and $m>1/50$, its numerator exceeds $4+7/120$. Squaring proves the stated rational bound. In the one-wing case covered by $A$, any selected upper wall support $b$ gives the extra term $(y(b)-5)+\lambda x(b)$ in the numerator. The opposite case follows by reflection.

Thus the core and wing estimates at volume greater than $58/25$ yield a longer chord at both the high-ratio strict bridge poses and the high-ratio one-slab boundary poses. Its ends have height separation at least four and hence belong to the exclusive left and right marked windows by the existing span argument. Its own midpoint and direction give a forbidden ellipsoid with axial semiaxis $164091563/213280000$ and both transverse semiaxes $55094521/106640000$. An absolute volume comparison can retain this chord as an additional constraint alongside the connected core's wall chord. [Exclusive marked windows](BRIDGE_ABSOLUTE.md#the-same-connected-core-component-meets-a-whole-arc-of-corner-cubes) · [Ellipsoid radii](AXIAL_CHORD.md#a-larger-forbidden-ellipsoid) · [Exact chord inequalities in Lean](JointBands.lean)

#### A signed bound from the opposite wall support

At a one-slab boundary covered by $A$, let $b$ be any upper support with $x(b)\in[0,1]$, $y(b)\in[5,6]$, and $z(b)=1$. For $w_x<0$ put $u=-w_x$, let $k=w_y$, and write $\kappa=\sqrt{1-w_z^2}$ with $n$ the unit transverse projection of the $z$ normal. For every point $a$ in the lower wing, use the fixed component perpendicular to $n$ of the material displacement from $a$ to $b$. The cofactor identity above gives
$$
k(x(b)-x(a))+u(y(b)-y(a))\le\kappa\|n\|_1.
$$
Consequently the two deficits $d=-x(a)$, $h=1-y(a)$ lie in the triangle $d,h\ge0$, $kd+uh\le G$, where
$$
G=\kappa\|n\|_1-4u-kx(b)-u(y(b)-5).
$$
The other coordinate has width one, so the lower wing mass is at most $[G]_+^2/(2ku)$. The estimate also applies in a strict two-wing pose using any point in the upper wing in place of $b$. The reversed estimate treats negative $w_z$ and an upper wing.

If $V>58/25$ and the containing slab has ratio at least $4/5$, the lower wing mass exceeds $1/50$. The component bound already implies $u\le\sqrt2/4$, since $y(b)-y(a)\ge4$. The containing slab gives $|w_z|\le4/25$ and hence $k>23/25$. If $u\ge261/800$, then $G\le14143/10000-4(261/800)=1093/10000$, and its square is below $2(23/25)(261/800)/50$. This contradicts the mass floor. Thus **$w_x>-261/800$** in this boundary case. Even at $u\ge8/25$, the inequality requires $G>108/1000$ and gives the support constraint
$$
(23/25)x(b)+(8/25)(y(b)-5)<263/10000.
$$
It holds for every upper wall support at that pose and couples the remaining wing mass with the position of the opposite wall contact.

At a strict two-wing pose with $V>58/25$ and at least one projected ratio at least $4/5$, the two lateral components cannot both be at most $-8/25$. If they were, in each estimate the factor $\kappa\|n\|_1$ would be at most $67/50$, since $2(1-(8/25)^2)<(67/50)^2$. Each triangle would have $G\le3/50$. The inclination $k\ge43/50$ then gives a combined wing mass at most $2(3/50)^2/(2(43/50)(8/25))<1/50$, contrary to the orthogonal core bound. [Exact comparisons in Lean](JointBands.lean)

#### Orthogonal slabs on the long sections force a positive tilt

Suppose $V>58/25$ and the whole body fits the world $z$ slab, whose projected ratio is at least $4/5$. If the pose contains an upper wall support, then **$w_x>1/160$**. More generally the ranges $-261/800\le w_x\le0$ and $0\le w_x\le1/160$ are excluded under the same volume and slab hypotheses without requiring the upper support. Consequently a full-slab time interval at ratios at least $4/5$ that includes a one-slab boundary keeps $w_x>1/160$ throughout. The statements with the other wall and $w_z$ follow by reversal.

For the nonpositive part with $|w_x|\le Q=261/800$, put $p=|w_z|$, $q=|w_x|$. Since $p\le P_0=15976/10^5$, the absolute height component exceeds $1/\sqrt2$. The signed-axis argument on the full $z$ slab gives $w_y>0$ in this range. Any material line meeting the lower wing then has its whole occupied length in $0\le y\le1$. In fact later points still have negative $x$, and earlier points have smaller height. Its length is at most $1/w_y<\sqrt2$. Thus for every layer $t\ge c$, where $c$ is the marked diagonal window length, all occupied sections of length greater than $t$ lie entirely in the two orthogonal unit slabs. The joint centered half-difference calculation can use them at every layer where it uses the companion slab. The primary slab still contains the entire body.

For the upper bound on the volume, the [primary orthogonal cover](JOINT_TURNS.md#orthogonal-containing-slabs-constrain-the-same-tail) has cap $C=22960816903/10^{10}$ when $q\le P_0$. If $q>P_0$, compare the true companion width with the width at $P_0$, at the same $t,c,p$. Write $A_0=t-c-p_d/2$ with $p_d$ the marked absolute pitch, and $k_1=\sqrt{1-p^2}$. The perpendicular companion strip has width at most
$$
W(q)=\frac{k_1^2+q(p-2A_0)}{k_1\sqrt{k_1^2-q^2}},\qquad
W'(q)=\frac{k_1(p-2A_0+q)}{(k_1^2-q^2)^{3/2}}.
$$
Using $P=4/25$ for $p,p_d$ and $q\le Q$, the increase over $W(P_0)$ is at most
$$
e(t)=(5/4)(Q-P_0)[2P+Q-2(t-c)]_+\qquad (t\ge c).
$$
Indeed $(1-P^2-Q^2)^3>(4/5)^2$ and $k_1\le1$. For $t<c$ set $e(t)=0$.

In each layer of the orthogonal cover the widths used for the perpendicular companion are at least one. Both the polygon width and the independent scalar width bound the virtual companion at $q=P_0$. At an actual layer $t$ in a group, all nominal strip constraints from its left endpoint still apply, since the tail shrinks. The nominal perpendicular width at that endpoint bounds $W(P_0)$ at $t$ by monotonicity. The [linear growth of a centered strip](JOINT_TURNS.md#a-quantitative-separation-from-perpendicular-slabs) therefore adds at most $e(t)$ to the tail area cap at that group. This uses the actual layer for the error, so its integral is bounded by the exact area of the triangle under $e(t)$. All other layer bounds remain valid. Consequently
$$
V\le C+\int_c^\infty e(t)\,dt
=C+\frac{(5/4)(Q-P_0)(2P+Q)^2}{4}<58/25.
$$
This rules out the entire interval $-Q\le w_x\le0$. If $w_x<-Q$ and the upper support is present, the preceding signed wing-mass bound excludes it. That argument allows any point of height at least five in the $z$ slab, since its $x$ coordinate is nonnegative and the $z$ displacement drops out of the cofactor.

For $0<d=w_x\le1/160$ the height component satisfies $w_y>49/50$. Put $U=1/w_y\le50/49$. At threshold $t\ge c$, the [one-wing strip](#a-companion-strip-when-exactly-one-wing-is-available) bounds twice the half-difference projection along $r_x+d\nabla J+(d/\kappa_d)h_d$ by $1+d(2c+U-2t)$. The corrections satisfy $2|\nabla J\cdot z|\le p_d$ and $2|h_d\cdot z|/\kappa_d\le\sqrt2/\kappa_d=c$. Thus the raw $r_x$ width is at most $1+d(2c+p_d-2t)+d(U+c)$. The first term is exactly the raw width allowance used for a full companion slab of pitch $d$. In the perpendicular-strip calculation the extra $d(U+c)$ costs at most $(50/49)d(U+c)$, since the conversion factor is the transverse length of the primary $z$ normal divided by $w_y$.

As above, add this width only to the area caps on layers $t\ge c$. The occupied length range above $c$ is shorter than $73/50$, and $c<1434/1000$. Thus the total cap is at most
$$
C+(50/49)(50/49+1434/1000)(1/160)(73/50)<58/25.
$$
This excludes the positive interval up to $1/160$. [Exact comparisons in Lean](JointBands.lean)

The height component also avoids $[-261/800,1/160]$ throughout the high-ratio full $z$ slab. In this range $w_x>1/\sqrt2$ by the pitch bound on $w_z$ and the sign of $w_x+w_y$. A line of length greater than $c$ has a point in the lower wing, since otherwise the $x$ slab limits its length to $1/w_x<c$. If $w_y\le0$, points before that wing point are still in the wing, and points after it have smaller height. Thus the line fits the orthogonal companion slab $0\le y\le1$ and the integrated pitch correction applies with companion pitch $|w_y|$.

For $0<d=w_y\le1/160$, the norm and pitch bounds give $w_x>49/50$. Put $U=1/w_x\le50/49$. A high section has lower-wing length greater than $t-U$. At its first occupied station $m$ we have $0\le y(m)\le1-d(t-U)$, since the lower-wing points are the first portion of the material line. The marked left endpoint $L$ satisfies $0\le m-L\le2c-t$. Hence $-d(2c-t)\le y(L)\le1-d(t-U)$. Half differences give the companion width $1+d(2c+U-2t)$ in direction $r_y+d\nabla J-(d/\kappa_d)h_d$. The same two corrections give the preceding volume contradiction. Therefore **both $w_x$ and $w_y$ exceed $1/160$ throughout a high-ratio full $z$-slab interval that meets a one-slab boundary**. The boundary has the positive signs, and continuity prevents crossing either excluded range. The reversal gives the analogous result for $w_z,w_y$ in the other slab.

#### A common placement constraint through the high-ratio interval

Once $w_x,w_y>0$, the affine intercepts in the absolute line comparison have one combination independent of vertical translation. Put $u=w_x$, $k=w_y$, $p=w_z$, $A=k/u$, $q=p/k$, and take $H_B(N)=\max_{a\in B}N\cdot a$ in material coordinates. For an actual pose with translation $(b_x,b_y,b_z)$ we have $\tau(0)=b_y-1-A b_x$, $\zeta(0)=b_z-q(b_y-3)$. Under the horizontal normalization $b_x=1-H_B(N_x)$ and $b_z=H_B(-N_z)$, so
$$
I(R)=\zeta(0)+q\tau(0)=H_B(-N_z)+\frac pu\bigl(H_B(N_x)-1\bigr)+\frac{2p}{k}.
$$
Here $N_x,N_z$ are the pulled-back world normals for the current rotation. This relation keeps the same support function at all times, even as the body is translated vertically. [Translation normalization](../extremal/ORIENTATIONS.md#removing-the-translations) · [Scalar identity in Lean](JointBands.lean)

For a second rotation write primes on the measured quantities. Center the original material square and the longitudinal range. Translating this longitudinal origin leaves $I$ unchanged, because the two horizontal support shifts cancel in its formula. For a material normal $(a,r)$ the support difference between two such normals is at most $(D|a-a'|+\|r-r'\|_1)/2$, by the containing material box. Also $|H_B(N_x')|\le(D|u'|+\|r_x'\|_1)/2$. Writing $r_x,r_z$ for the transverse rows gives
$$
\begin{aligned}
|I(R)-I(R')|\le{}&\tfrac12(D|p-p'|+\|r_z-r_z'\|_1)
+\tfrac{|p/u|}{2}(D|u-u'|+\|r_x-r_x'\|_1)\\
&+\left(1+\tfrac12(D|u'|+\|r_x'\|_1)\right)|p/u-p'/u'|
+2|p/k-p'/k'|.
\end{aligned}
$$
This can join the placement boxes at the two ends of a short high-ratio arc or at an intermediate bisector. It remains valid while the upper wall point is absent because it uses the actual outer-wall normalization. The positive component bounds keep the denominators away from zero on the interval.

The same interval supplies a joint length test for the material remaining in the wing. If its $x$ normal stays within $\epsilon_x$ of a reference high-ratio $A$ pose, the fixed portion $E$ of the lower wing has volume greater than $1/50-D\epsilon_x$. At any chosen time $t_i$ let $L_i(v)$ be the available material length of the lower interval in the absolute line comparison. For each material line the length of $E$ is at most every $L_i(v)$, using its original transverse coordinate. Thus for any finite set of times of the interval,
$$
\int_Q \min_i L_i(v)\,dv > 1/50-D\epsilon_x.
$$
This compares the same wing material through several orientations. The support invariant above constrains the corresponding placement intercepts. [Fixed portion of the wing](#a-fixed-portion-of-the-wing-through-a-short-rotation) · [Available line intervals](#an-absolute-comparison-using-the-gap-at-the-lower-wall)

When the signed pitch $p$ stays nonzero and of fixed sign, as it does for the remaining high-ratio arc at this trial, one can transport the invariant using only transverse support changes. Set $\alpha=r_x/u$, $\beta=r_z/p$ and

$$
J(R)=I(R)/p-2/k+1/u .
$$

For $F(\xi)=\max_{(s,v)\in B}(s+\xi\cdot v)$ and $G(\xi)=\min_{(s,v)\in B}(s+\xi\cdot v)$, the normalization gives

$$
J(R)=
\begin{cases}
F(\alpha)-G(\beta),&p>0,\\
F(\alpha)-F(\beta),&p<0.
\end{cases}
$$

Both $F$ and $G$ have Lipschitz constant $1/2$ for the transverse $\ell^1$ norm. In particular $|J(R)-J(R')|\le(\|\alpha-\alpha'\|_1+\|\beta-\beta'\|_1)/2$ on a common signed arc. For negative pitch the same support function occurs twice, so $|J(R)|\le\|\alpha-\beta\|_1/2$ for every placement. Positive pitch gives $J(R)\ge \max_{(s,v)\in B}(\alpha-\beta)\cdot v$, by bounding the two support values using the same point. This form of the constraint has no longitudinal range factor. The transported outer support also bounds the change of the lower wing threshold on each line. A point whose membership changes must reach the open part of the lower wall. [Support functions for several outer endpoints](JOINT_TURNS.md#common-support-values-across-different-yaw-angles) · [Material at the wing opening](WING_APERTURE.md)

#### Interpolating the placement invariant across a roll

For $p>0$ the expression $J=F(\alpha)-G(\beta)$ is jointly convex in its two slope vectors. Suppose three actual poses have the same carried entrance-axis direction $(u,k,p)$, and the outer two roll angles relative to the middle are $-\theta_-$ and $\theta_+$, with $0<\theta_\pm\le\theta_*<\pi/2$. Their slope pairs arise by the same planar rotations of both middle vectors. Use weight $t=\sin\theta_+/(\sin\theta_-+\sin\theta_+)$ on the first pose. The sine terms cancel, so the two mixed slopes are $\rho\alpha_0,\rho\beta_0$ with $\rho=t\cos\theta_-+(1-t)\cos\theta_+\ge\cos\theta_*$. Jensen's inequality and the transverse Lipschitz estimate give

$$
I_0\le tI_-+(1-t)I_+
+\frac{1-\rho}{2}\bigl(p\|\alpha_0\|_1+\|r_{z,0}\|_1\bigr).
$$

The fixed offsets in $J=I/p-2/k+1/u$ cancel. If $\tan\theta_*\le1/9$, $u\ge1/4$ and $p\le4/25$, then $1-\rho<31/5000$ and $p\|\alpha_0\|_1+\|r_{z,0}\|_1\le(41/25)\sqrt2$. Thus the added term is below $9/1250$. This relates three absolute placements in the remaining high sector with a quadratic angular error.

For $p<0$, apply the same argument to both occurrences of $F$. Its Jensen deficit at slopes $a,b$ is nonnegative and is at most $t(1-t)\|a-b\|_1$ by the $1/2$-Lipschitz bound at their mean. Thus $J(\rho\alpha_0,\rho\beta_0)$ is between the mixed endpoint value of $J$ minus $t(1-t)\|\alpha_- -\alpha_+\|_1$ and that value plus $t(1-t)\|\beta_- -\beta_+\|_1$. The radial error from $\rho$ to one is at most $(1-\rho)(\|\alpha_0\|_1+\|\beta_0\|_1)/2$. Multiplication by the negative pitch reverses these inequalities for $I$. For varying tilt the same Jensen argument uses the actual distances of the middle slopes from the two mixed slopes. The fixed-tilt calculation supplies the angular part of those distances. [Exact scalar margin in Lean](WingAperture.lean)

#### Fixing the vertical translation on a full-slab arc

On an interval in the full world $z$ slab, also normalize the minimum of $y$ to zero. Moving each pose down by its minimum height preserves the corridor inequalities throughout the move. The $x$ and $z$ coordinates and the lower-wing membership are fixed, and the lower wing's height stays at most one. The new poses depend continuously on the rotations. Endpoint vertical moves within the full slab join this choice to the prescribed endpoint poses. This gives an explicit lift on this interval using all three normalized supports of the same body.

Write $\alpha_y=r_y/k$, and let $\tau_{\rm floor}(0)$ denote the crossing intercept in these coordinates. The support values give the identity

$$
\frac{\tau_{\rm floor}(0)+1}{k}+\frac1u
=F(\alpha)-G(\alpha_y).
$$

Indeed the minimum of $y$ fixes $b_y=-kG(\alpha_y)$ and the maximum of $x$ fixes $b_x=1-uF(\alpha)$. Use $\tau(0)=b_y-1-(k/u)b_x$. The right side is jointly convex in its two slopes irrespective of the sign of $p$. For three poses with the same $u,k,p$ as in the roll interpolation, the same sine weights give an upper bound on $\tau_{\rm floor}(0)$ at the middle pose by the weighted endpoint floor intercepts plus $k(1-\rho)(\|\alpha\|_1+\|\alpha_y\|_1)/2$. This supplements the $I$ comparison with a constraint on the actual lower-wall gap under the floor normalization.

At an original endpoint with an upper wall witness, let $\delta$ be the amount of the downward normalization. If the lower wing has mass $m>0$, it lies between heights $\delta$ and one. Each horizontal slice of the carried entrance tube has area $1/k$, so $m\le(1-\delta)/k$. The same upper witness therefore has height at least $4+km$ after the normalization. Its $x$ and $z$ coordinates are unchanged. This allows the floor-normalized comparison to retain a quantitative height anchor at the endpoint. [Outer support normalization](../extremal/ORIENTATIONS.md#removing-the-translations) · [Horizontal slice formula](BRIDGE_LAYERS.md)

#### Matching a later bridge direction to the preceding arc

Consider a remaining full $z$-slab transition above the $58/25$ trial whose endpoints satisfy the strict pitch-dependent gate. Its two endpoints sweep at least $\arctan(1/399)$ on each side of a directed bisector. If a later bridge pose has projected $z$ direction in this patch, some pose of the earlier full-slab interval has exactly that projected direction. Starting at the intervening bisector, follow the lifted angle toward the appropriate endpoint and use its first hit of the specified target angle. Equivalently, one can restrict between the last bisector before that hit and the hit itself. The resulting subarc lies at ratios at least $199/200$, so its pitch has magnitude above $1/100$ by the excluded middle pitch range there. At the bisector itself the pitch magnitude exceeds $1/50$. Its sign is the common signed-sector sign.

In the positive earlier sector this provides the full containing slab in the [signed bridge comparison](WING_APERTURE.md#a-signed-current-pitch) with zero transverse mismatch. It guarantees earlier pitch in $(1/100,4/25]$, or $(1/50,4/25]$ for a matching bisector. The current checked volume comparison assumes earlier pitch at least $1/20$. Thus the remaining interval of smaller positive earlier pitches is a concrete additional range arising from the trajectory, and the transverse error in that range is zero. [Endpoint angle and pitch restrictions](#a-bisector-comparison-from-two-endpoint-normals)

#### A direct volume condition on the placement invariant

At positive $u$, let $s_x(v)$ be the material station of the outer wall $x=1$. The affine value of $z$ at that station is $K+G\cdot v$, where

$$
K=I-2p/k+p/u,\qquad G=r_z-(p/u)r_x .
$$

In fact the same affine expression along the whole line is $z+(p/u)(1-x)$. If $p>0$, the outer walls $x\le1$ and $z\ge0$ give the occupied length bound $[K+G\cdot v]_+/p$. If $p<0$ and the full $z$ slab contains the body, use $z\le1$ to get $[1-K-G\cdot v]_+/|p|$. These comparisons use the actual outer wall station even if that point lies outside the occupied segment.

For $V>23/10$ take $L=287/100>2\sqrt2/(987/1000)$ as a uniform line cap from the paired-yaw envelope. Put $M_G(h)=\int_Q[h+G\cdot v]_+\,dv$. In the positive-pitch case a necessary condition is

$$
V\le \frac{M_G(K)-M_G(K-pL)}{p}.
$$

In the full-slab negative case replace $(K,G,p)$ by $(1-K,-G,|p|)$. This follows by writing the truncated positive part as the difference of two positive parts. Several poses impose the pointwise minimum of their bounds on the same material line. The earlier interpolation controls their coefficients $K$ through the common support data. [Positive-part integral](BRIDGE_LAYERS.md#wing-volumes-constrain-the-same-absolute-end-windows) · [Support interpolation](#interpolating-the-placement-invariant-across-a-roll)

In the rational frame $p=600/10009$, $\kappa=9991/10009$, $(u,k)=\kappa(5,12)/13$, and $n=(20,21)/29$, the condition $K\le9/25$ gives cap $118120819628237289391157/51062096842150290000000<2314/1000$. Both ordered wall witnesses and a third point on $z=0$ can be placed inside the same carried square at $K=9/25$. For the upper witness choose $x=1$, $y=5$, $z=1$, and $v=(r,r)$ with $r=(1-K)/(G_1+G_2)$. This determines $\tau(0),\zeta(0)$. The lower wall witness has $v=(-49/100,49/100)$ and $x=0$. A point with $z=0$ is available at height three on a third line with equal transverse coordinates. The rational checks verify all three. The scalar volume condition therefore strengthens the two wall-support tests even at an admissible static placement. [Rational replay](poses/wing_aperture.py) · [Station inequalities in Lean](WingAperture.lean)

#### All three wall deficits at the one-slab boundary

Stay in the $A$ case and keep the same upper support $b$. Let $r_x,r_y,r_z$ be the transverse material rows of the rotation. For any transverse vector $v$ with $F_i=r_i\cdot v>0$ for all three coordinates, every lower-wing point $a$ satisfies
$$
F_x(-x(a))+F_y(1-y(a))+F_z(1-z(a))
\le G=\|v\|_1-F_x x(b)-F_y(y(b)-1).
$$
Indeed the left side plus the two subtracted terms is $v$ applied to the material transverse displacement $b-a$, which belongs to $[-1,1]^2$. The equality $z(b)=1$ is used here. The deficit coordinates have unit volume Jacobian, so the entire lower wing lies in an octant tetrahedron of volume $[G]_+^3/(6F_xF_yF_z)$. An upper bound uniform in the support position is obtained by replacing $G$ with $\|v\|_1-4F_y$. This estimate uses the third deficit as well as the depth and height of the wing.

For a rational frame take $p=-600/10009$, $\kappa=9991/10009$, $n=(8319,8200)/11681$, and $(w_x,k)/\kappa=(-7,24)/25$. With $e=(\kappa,-p n)$ and $f=(0,n^\perp)$ the rows are $R_x=(-7e+24f)/25$, $R_y=(24e+7f)/25$, $R_z=(p,\kappa n)$. Use $v=(117n^\perp+44n)/125$. The four quantities $(F_x,F_y,F_z,\|v\|_1)$ are
$$
\left(\frac{27920472}{31278125},\frac{8830971}{31278125},\frac{439604}{1251125},\frac{1927487}{1460125}\right).
$$
Even with an error of $1/200$ in each quantity, the tetrahedron's volume is below $1/50$. This excludes the entire coefficient neighborhood at a high-ratio $A$ boundary with $V>58/25$. The abstract ordered displacement $(0,4,0)$ lies within the material transverse square of differences at the reference frame. Its two components are $-72755680/116915129$ and $2803736388/2922878225$. Requiring the full wing mass supplies the additional exclusion. [Exact interval replay](poses/check_bridge_displacement.cpp) · [Rational constants in Lean](JointBands.lean)

The same direction choice yields a uniform signed restriction at an $A$ boundary with $V>58/25$, transverse ratio at least $4/5$ and $w_x<0$. Let $u=-w_x$, $p=w_z$, $a=u/\kappa$, $b_0=k/\kappa$, and orient $f=n^\perp$ so $r_x\cdot f=b_0$, $r_y\cdot f=a$. The cofactor estimate gives $a\le\sqrt2/4<9/25$, $b_0>23/25$. Use $v=c f+s n$ with $c=117/125$, $s=44/125$. The rows give
$$
F_x=b_0c+a p s,\quad F_y=ac-b_0p s,\quad F_z=\kappa s.
$$
With $|p|\le4/25$ and $\kappa\ge987/1000$, the first and third quantities exceed $21/25$ and $347/1000$.

If $m_1\ge m_2$ are the absolute components of $n$, then $m_2\ge4m_1/5$. The two signs for the perpendicular give $\|v\|_1\le c(m_1+m_2)+s(m_1-m_2)$. This follows by expanding the components after a signed permutation, since $c m_2>s m_1$. Put $r=(m_1-m_2)/(m_1+m_2)\in[0,1/9]$. The expression is $\sqrt2(c+s r)/\sqrt{1+r^2}$ and increases up to $r=1/9$ since $s-c r>0$. It is at most $(9c+s)/\sqrt{41}<343/250$. If $F_y\ge29/100$, the tetrahedron volume is bounded by $(343/250-4(29/100))^3/(6(21/25)(29/100)(347/1000))<1/50$. Thus $F_y<29/100$, or in terms of the lateral components,
$$
\begin{cases}
cu+(23/25)s|p|<29/100 & \text{if }p\le0,\\
cu-s p<29/100 & \text{if }p\ge0.
\end{cases}
$$
In particular **$w_x>-147/500$ if $w_z\le-1/20$**. The inequality with the measured $m_1,m_2$ can use their exact coefficient sum in place of $343/250$. [Exact constants in Lean](JointBands.lean)

#### Positive lateral tilt and the largest wing displacement

At an $A$ boundary with $u=w_x>0$, fix an upper wall support $b$. For a lower-wing point $a$ put $X=x(b)-x(a)$ and $h=1-y(a)$. The same cofactor comparison gives
$$
u h\le \kappa\|n\|_1-u(y(b)-1)+kX.
$$
Let $X_*$ be the largest $X$ in the lower-wing closure. The projection onto the $(X,h)$ plane lies under this line, above $h=0$, and to the left of $X=X_*$. Its area is at most the area of the triangle obtained by extending to where the line intersects $h=0$. Including the unit thickness in $z$, the mass bound rearranges to
$$
k X_*\ge u(y(b)-1)-\kappa\|n\|_1+\sqrt{2ku m_-}.
$$
This keeps the same upper support while the lower point is selected by greatest depth. It gives a horizontal separation in addition to the height gap of four.

One can also use all three deficits at this positive tilt. Take a transverse test direction with $F_x=-P<0$, $F_y>0$, and $F_z>0$. In the comparison of $b$ to every lower-wing point use the nonnegative coordinates $(X_*-X,1-y(a),1-z(a))$. Their unit-Jacobian image lies in a tetrahedron with coefficients $P,F_y,F_z$ and budget $[\|v\|_1+P X_*-F_y(y(b)-1)]_+$. In particular,
$$
P X_*\ge F_y(y(b)-1)-\|v\|_1+(6P F_yF_z m_-)^{1/3}.
$$

For the boundary frame $p=600/10009$, $\kappa=9991/10009$, $n=(8319,8200)/11681$, and $(w_x,k)/\kappa=(8,15)/17$, take $v=(-35n^\perp+12n)/37$ with the perpendicular sign used in $R_x=(8e+15f)/17$. Then
$$
(P,F_y,F_z,\|v\|_1)=\left(\frac{5312325}{6295661},\frac{2694520}{6295661},\frac{119892}{370333},\frac{579593}{432197}\right).
$$
The tetrahedron at $X_*=3627/5000$ has volume below $1/50$, even with $y(b)=5$. Thus at volume above $58/25$ every upper wall support in this frame has a lower-wing point whose chord length exceeds $40652/10000$. Allowing error $1/10000$ in each of the four quantities still forces $X_*>181/250$, hence chord length greater than $40649/10000$. These comparisons apply even when the upper support is arbitrarily close to the side wall. [Exact rational inequalities in Lean](JointBands.lean)

This excludes a boundary neighborhood when the two marked half-span gradients are nearly opposite along the same material axis. Take the four coefficient errors above at most $1/10000$ and let $k,w_x$ be within $1/1000$ of $149865/170153,79928/170153$, respectively, with $w_z\ge0$. In common material coordinates let $g_1,g_2$ be within $1/500$ of $(1,0),(-1,0)$ entry by entry, and both midpoint gradients $j_i$ have absolute components at most $1/500$. The chord from the deepest lower wing to $b$ belongs to the left and right windows in both marks because its height difference is at least four. Its station displacement is
$$
\sigma=w_x X_*+kY+w_z Z>
4(149865/170153-1/1000)+(79928/170153-1/1000)(181/250).
$$
On the other hand the common midpoint comparison (5) gives $\sigma\le\bar D+\|\bar j\|_1+\|\bar g\|_1$, where bars denote the averages of the two marked quantities. The corner witness gives $D_i\le2c_i+\|g_i\|_1$ with $c_i=\sqrt2\|g_i\|$. The upper bound on $\sigma$ is therefore at most $(2(14143/10000)+1)(1+2/500)+4/500$, strictly below the lower bound above. The comparison uses the measured direction of the largest wing displacement and joins the wing mass with both marked windows. [Common midpoint comparison](#one-transverse-midpoint-for-both-marked-windows) · [Rational margin in Lean](JointBands.lean)

#### An absolute comparison using the gap at the lower wall

The same positive-tilt frame can be excluded at volume above $23/10$, with no restrictions on the signs or transverse directions of the two marked diagonals. The proof retains the actual height of the missing interval on each material line and the same placement for all lines. It uses the wall points $a\in\{0\}\times[0,1]\times[0,1]$ and $b\in[0,1]\times[5,6]\times\{1\}$. The connected core supplies these points at a simultaneous-wing pose and their limits supply them at a one-slab boundary. The upper wing is permitted in the calculation. [Wall chord](#an-ordered-wall-chord-at-the-boundary)

Normalize the horizontal translations along the passage. At an $A$ boundary write $u=w_x>0$, $k=w_y>0$, $p=w_z$, $A=k/u$ and $q=p/k$. For material transverse coordinate $v$ the world height on that line where $x=0$ is $1+\tau(v)$. The value of $z$ on the same line at $y=3$ is $\zeta(v)$. Thus
$$
x=(y-1-\tau(v))/A,\qquad z=\zeta(v)+q(y-3).
$$
Both $\tau$ and $\zeta$ are affine in $v$. With $\kappa=\sqrt{1-p^2}$, the unit transverse projection $n$ of the world $z$ normal and its oriented perpendicular $f$, their gradients are $-\kappa f/u$ and $n/\kappa+(pu/(k\kappa))f$, respectively. This follows by eliminating the material longitudinal coordinate from the three affine wall rows.

In the allowable height range $0\le y\le6$, intersect both intervals
$$
[0,\min(1,1+\tau(v))],\qquad
[1+\tau(v),1+\tau(v)+A]
$$
with $0\le\zeta(v)+q(y-3)\le1$. Each interval may become empty. If a line occupies both parts, its total material length $\ell$ and span $\sigma$ satisfy $\sigma\ge\ell+g$ with $g=[\tau(v)]_+/k$. A single part has material length at most its height length divided by $k$. For volume greater than $23/10$ the [paired yaw envelope](JOINT_TURNS.md#completing-the-yaw-range-with-the-other-bend) is valid with $\kappa_*=987/1000$. In particular $\ell\le2\sqrt2/\kappa_*$ on every line. If $t=\kappa_*\ell/2>1$ and both parts are used, the inverse span bound gives
$$
t+\kappa_*g\le t/\sqrt{t^2-1},
\qquad (t+\kappa_*g)^2(t^2-1)\le t^2.
$$
The first right-hand side decreases with $t>1$, so the last comparison has a single upper cutoff. Bisection at rational $t$ and outward rounding give a length cap as a function of the lower bound on $g$. This still bounds lengths at most $2/\kappa_*$. Take the maximum of the two single-interval choices and the two-part choice capped by the gap inequality. [Scalar transfer in Lean](JointBands.lean)

If the upper wing is allowed, the third interval has $5\le y\le6$, $1+\tau(v)\le y\le1+\tau(v)+A$, and $\zeta(v)+q(y-3)\ge1$. Keep the preceding bound for lines with zero occupied upper length. If the lower wing has zero occupied length, the whole occupied material line lies in the $x$ slab up to sets of length zero. Its length is bounded by $1/u$ as well as by the sum of the two right intervals. If both wings contribute, their height gap is at least four and the universal chord bound gives length below $4(1-1/\sqrt5)<2212/1000$. The lower-wall gap $g$ also applies to this line because the upper wing is entirely on the $x\ge0$ side. These three possibilities give one common length cap. [Universal chord bound](AXIAL_CHORD.md)

Write $r_\tau=\|\nabla\tau\|_1/2$ and $r_\zeta=\|\nabla\zeta\|_1/2$. The lower wall point at $x=0,y\le1$ and the upper wall point at $z=1,y\ge5,x\le1$ give
$$
4-A-r_\tau\le\tau(0)\le r_\tau.
$$
The normalized $z=0$ support and the upper wall point on $z=1$, both within $0\le y\le6$, give
$$
1-r_\zeta-3|q|\le\zeta(0)\le r_\zeta+3|q|.
$$
The upper wall point realizes the two affine forms together. At that point $\tau=y-1-Ax$, $\zeta=1-q(y-3)$, and $y\ge5$, $x\le1$. For a weight $\lambda\ge0$ with $\lambda q\le1$ it follows that
$$
\tau(0)+\lambda\zeta(0)\ge4-A+\lambda(1-2q)-\|\nabla\tau+\lambda\nabla\zeta\|_1/2.
$$
The exact comparison keeps these joint conditions for $\lambda=3/2,2,5/2,3$ throughout the placement cover.

For a box of the two intercepts and a transverse cell, bound both affine forms with outward integer intervals. Enlarge each height interval outwards, divide its length by a lower bound on $k$, and evaluate the two-part cap at a lower bound on $g$ rounded down to a grid of step $1/1000$. Sum the per-cell caps with the actual transverse cell areas. When $p$ is strictly negative the same world $z$ clipping uses $1-\zeta$ and $-p$. A pitch interval containing zero can test whether the transverse cell can meet the slab at any height and keep the full height range for surviving cells. Every placement discarded by the support condition has no upper wall point. Bisect the remaining placement boxes until their volume caps are below the trial.

At the stated reference frame, allow errors $1/500$ in each of $u,k,p$ and the four components of the two gradients. The two integer covers give caps $2199729/10^6$ and $2199895/10^6$ after 117 and 109 placement boxes, respectively, under the paired yaw hypothesis. Thus a passing body of volume above $23/10$ cannot realize such a normalized frame with the two wall supports. Both covers allow an upper wing and treat every translation of the same frame neighborhood. [Integer placement check](poses/one_slab_gap.cpp) · [Pitch inputs](JOINT_TURNS.md#the-first-pitch-bound-at-trial-2310)

The orientation cover gives a further uniform exclusion at trial $58/25$. With the two wall supports, $k\ge43/50$, and projected ratio of the world $z$ normal at least $4/5$, it rules out **$w_x\ge12/25$**. The cover uses $u=w_x$, signed $p=w_z$, and the ratio of the transverse components of $n$ as its three orientation variables. The formula $k^2=1-u^2-p^2$ restricts $|p|\le\sqrt{3/100}$ on this domain. By signed symmetries of the material square take $n=(1,r)/\sqrt{1+r^2}$, $4/5\le r\le1$, and include both perpendicular signs. Each orientation box supplies outward bounds for the same seven coefficients as above. A box is accepted only if its placement cover closes. The two covers visit 2,186 and 1,744 orientation boxes and give cap $2319998/10^6$. Since both projected ratios exceed $4/5$ at a polar bisector with $k\ge43/50$, the exclusion there also applies to positive $w_z\ge12/25$ by reversal. [Polar angle margin](#a-wider-sector-at-volume-at-least-237100)

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/one_slab_gap.cpp -o /tmp/sofa-one-slab-gap
/tmp/sofa-one-slab-gap
/tmp/sofa-one-slab-gap --alternate
/tmp/sofa-one-slab-gap --min-advance 480000
/tmp/sofa-one-slab-gap --min-advance 480000 --alternate
~~~

#### The low-inclination polar orientation domain

At a strict polar bisector of a passage with $V>58/25$, take $43/50\le k\le22/25$. The signed bridge comparison gives $w_x+w_z>0$ and any negative lateral component has magnitude less than $3/25$. Reversal allows the positive component $u=w_x$ to be at least $|p|$ for $p=w_z$. Since both projected normal ratios exceed $4/5$, the absolute comparison gives $u<12/25$. Together with $k^2+u^2+p^2=1$ this yields $335/1000<u<12/25$ and $-3/25<p<361/1000$. [Signed polar constraints](BRIDGE_WING_SIGNS.md#exact-signed-conditions-from-the-two-wings-alone)

At a polar bisector one signed symmetry of the material square gives the orthogonal horizontal factor $v\mapsto(v_1+v_2,-v_1+v_2)/\sqrt2$. The positive factor is $I-(u,p)(u,p)^{\mathsf T}/(1+k)$. Their product gives the two horizontal material rows, and the height row is $-(u,p)$ composed with the same orthogonal factor. Thus these orientation boxes need only the two lateral components. The two affine gradients $\nabla\tau,\nabla\zeta$ are obtained from those three rows as in the absolute comparison.

For the upper support, the lower bound on $\tau+\lambda\zeta$ can use the lesser value at heights five and six, allowing all these pitches. At the lower wall support, $\tau=y-1$ and $\zeta=z-q(y-3)$. Thus $\tau+\lambda\zeta\le\max(-1+\lambda(1+3q),\lambda(1+2q))$, from $0\le y,z\le1$. Subtracting and adding the corresponding transverse excursion gives both placement bounds for the same affine coordinate.

The exact placement test for the two supports in the carried square tube has a planar form. Let $L(v)=(\nabla\tau\cdot v,\nabla\zeta\cdot v)$. The two parallelograms of support coordinates are
$$
P_a=\{(y-1,z+q(3-y)):0\le y,z\le1\},\qquad
P_b=\{(y-1-Ax,1-q(y-3)):0\le x\le1,\ 5\le y\le6\}.
$$
The possible intercept pairs are exactly $(P_a-L(Q))\cap(P_b-L(Q))$. Indeed a support in the tube must have its pair of coordinates equal to $(\tau(0),\zeta(0))+L(v)$ for some $v\in Q$, and the affine line equations recover its remaining material coordinate from its height. Each of the two summands $P_i-L(Q)$ is a planar zonotope. Its sides are parallel to four generators, the two of $P_i$ and the two material generators of $L(Q)$. Therefore it suffices to test the perpendiculars to those generators and their opposites. This includes the two material-generator perpendiculars, $(q,1)$ and the two coordinate directions across both zonotopes.

For a box of orientations, the checker selects rational versions of the generator perpendiculars from the coefficient midpoints. It evaluates the ranges of each test direction on the four vertices of each $P_i$ using outward intervals. The maximum of the two lower bounds and the minimum of the two upper bounds, enlarged by the material support radius, constrain the intercept box. The `--low-polar` check applies these additional placement strips together with the three line intervals and the fixed missing box. [Exact coordinate bounds in Lean](JointBands.lean) · [Polar cover implementation](poses/one_slab_gap.cpp)

The primary low-polar comparison has completed the entire coefficient domain. It visits 16,093 polar tilts and 2,832,949 placement boxes and gives $2319999/10^6$. Thus a strict polar pose of a passing body with volume greater than $58/25$ has $k>22/25$. The earlier inclination and positive-lateral exclusions supply the two endpoints of the tested tilt range. This uses the two wall witnesses and the fixed missing box at the current pose. The alternate partition visits 17,453 polar tilts and 2,991,421 placement boxes and gives the same cap $2319999/10^6$.

~~~sh
/tmp/sofa-one-slab-gap --low-polar
/tmp/sofa-one-slab-gap --low-polar --alternate
~~~

#### Combining the lower-wall gap with a marked gap

At a marked diagonal write the outer span as $D(v)=D_0+2g\cdot v$ with $c=\sqrt2\|g\|$, the common window length. Each line has occupied length at most $[D(v)]_+$ and at most $2c$. If it uses only one window its length is at most $c$. If it uses both windows, its internal gap has length at least $[D(v)-2c]_+$, so apply the same paired-yaw gap cap used in the absolute bridge calculation. The minimum of this diagonal length cap and the absolute bridge length cap applies on the same transverse cell. At volume above $58/25$ the marked intercept satisfies $58/25<D_0\le3c$. The upper bound uses the marked corner. For the lower bound integrate $[D(v)]_+$ over the square and use $\|g\|_1\le c<58/25$. [Marked intercept bound](JOINT_TURNS.md#retaining-both-absolute-slab-offsets)

This closes an intermediate positive-tilt example at the same trial. Take $w_x\in[0.4398,0.4402]$, $w_z\in[0.1198,0.1202]$, $n=(1,r)/\sqrt{1+r^2}$ with $r\in[0.8,0.802]$, and $f=(-n_2,n_1)$. At one observed diagonal assume $g_1\in[0.5995,0.6085]$ and $g_2\in[-0.8111,-0.7995]$ in those material coordinates. The two exact covers use the full intercept interval throughout, visiting 7,295 and 5,805 joint placement boxes, and both give cap $2319999/10^6$. The geometric cover permits both exterior wings. [Integer replay](poses/one_slab_gap.cpp)

~~~sh
/tmp/sofa-one-slab-gap --marked-reference
/tmp/sofa-one-slab-gap --marked-reference --alternate
~~~

At the positive-tilt pose let $L_B(v)$ and $R_B(v)$ be the material stations of $y=1$ and $x=0$, respectively. Their difference is $\tau(v)/k$. At a marked diagonal let $L_D(v),R_D(v)$ be its two outer endpoints and $c$ its common window length. For a length threshold $t>\max(1/w_x,1/k,c,2/\kappa_*)$ and a line of occupied length greater than $t$, both sides of the bridge gap are used. Indeed the right-hand material fits in the $x$ unit slab and can contribute at most $1/w_x$, and the left wing can contribute at most $1/k$. The two marked windows are likewise both used, since either alone has length at most $c$.

Consequently the open intervals $(L_B,R_B)$ and $(L_D+c,R_D-c)$, when nonempty, lie inside the same occupied span and contain no material. Write their nonnegative lengths as $g_B,g_D$. The inverse yaw envelope bounds the total length of their union by
$$
G(t)=P(\kappa_*t/2)/\kappa_*-t,
\qquad P(s)=s+s/\sqrt{s^2-1}.
$$
If $g_B+g_D>G(t)$ the two gaps overlap. In that case their union is an interval of length at most $G(t)$. If $J_B=(L_B+R_B)/2$ and $J_D=(L_D+R_D)/2$, comparing each right endpoint with the other left endpoint gives
$$
|J_B(v)-J_D(v)|\le G(t)-(g_B+g_D)/2.
$$
In particular the two gaps constrain one common affine center on the high tail, up to the one relative placement intercept. This supplies an additional strip for the intermediate positive tilts in which the absolute one-pose intervals still admit too much material. [Inverse yaw envelope](JOINT_TURNS.md#completing-the-yaw-range-with-the-other-bend) · [Center comparison in Lean](JointBands.lean)

The paired-yaw gap cap also has a useful uniform modulus. Put $H(s)=s/\sqrt{s^2-1}-s$ on $1<s\le\sqrt2$ and $U(g)=2H^{-1}(\kappa_*g)/\kappa_*$. Since $H'(s)=-1-(s^2-1)^{-3/2}\le-2$ and $H''(s)=3s/(s^2-1)^{5/2}>0$, $U$ is decreasing, convex and $1$-Lipschitz. This bounds it above by rational secants through outward endpoint values. For the marked cap, changing the half-span gradient by $\delta g$ at fixed window length and intercept changes the integrated minimum with the bridge cap by at most $\int_Q |2\delta g\cdot v|\,dv\le\|\delta g\|/\sqrt3$. The last estimate uses the second moment of the centered unit square. It controls changes of the marked direction over an angular box while keeping the same absolute bridge mask.

### A support witness at the one-slab boundary

At a pose of type 2 covered by $A$, strict upper-wing points at nearby simultaneous-wing times have a convergent material subsequence. Its point at the boundary pose lies in
$$
0\le x\le1,\qquad 5\le y\le6,\qquad z=1.
$$
Indeed the upper wing forces $x\in[0,1]$, $y\in[5,6]$ and $z>1$ at every one of those nearby times. Compactness and continuity retain the closed inequalities, and the containing slab imposes $z\le1$. The other wing remains strict at the boundary pose, since $C$ cannot also contain the body. The reflected statement for a boundary covered by $C$ puts a supporting point on $x=0$ at $y\in[0,1]$, $z\in[0,1]$. These are support witnesses even when the boundary rotation has backtracking.

For the reflected case use $(x,y,z)\mapsto(1-z,6-y,1-x)$ and reverse the material longitudinal coordinate. The same transverse material square is retained. The marked endpoints become $-R,-L$ and the marked midpoint becomes $-J$. The bounds use that one fixed marked pose and allow it on either side of the boundary time. The sweep up to the original marked diagonal is available in the reflected description with its time order reversed.

When type 2 occurs, the polar direction lies within angle $\arctan(1/10)$ of a square bisector. The tangent of the actual normal's distance to its nearest bisector is at most $(14p/25)/(2-14p/25)$, and the tangent of the polar correction is at most $(7/25)p$. The sum of the two angles has tangent strictly below $1/10$ on $0\le p\le4/25$, by the addition formula with positive denominator. The boundary test thus has a specific wall support and a restricted angular range.

For example, in the $A$ case write the vertical coordinate on horizontal sections of the carried tube as
$$
z=b_z+(d_z/k)(y-3)+a_z\cdot v
\qquad\bigl(v\in[-1/2,1/2]^2\bigr).
$$
The upper support yields the necessary placement inequality
$$
b_z+\max(2d_z/k,3d_z/k)+\|a_z\|_1/2\ge1.
$$
The upper tip may extend beyond height five in the full slab. The top-height-crossing mask with maximum height exactly five therefore needs an enlarged top range for this boundary case. [Horizontal coordinates and top-height comparison](FIRST_CROSSING.md#geometry-of-the-crossing)

### An ordered wall chord at the boundary

The upper wall support can be chosen on a connected part of the core that also touches the lower wall $x=0$. At every nearby strict two-wing pose, take a connected core component meeting both wing closures using the [core component argument](BRIDGE_ABSOLUTE.md#the-same-connected-core-component-meets-a-whole-arc-of-corner-cubes). In material coordinates these are compact subsets of a common compact body. Take a Hausdorff-convergent subsequence and convergent subsequences of its two marked points. The limit is connected and lies in the core at the boundary pose by closedness of the square tube and continuity of the motion. It contains points
$$
a\in\{0\}\times[0,1]\times[0,1],
\qquad b\in[0,1]\times[5,6]\times\{1\}.
$$
Indeed the intersections of the core with the closures of the two wings have precisely the stated wall coordinates. The lower and upper points belong to the left and right marked windows, respectively, by the exclusive assignments at the nearby strict poses and closedness of the marked windows.

In particular the world displacement $\Delta=b-a$ has $\Delta_x,\Delta_z\in[0,1]$ and $\Delta_y\ge4$. For the transverse material rows $r_x,r_y,r_z$, its inverse image under the rotation has transverse displacement $\Delta_xr_x+\Delta_y r_y+\Delta_zr_z\in[-1,1]^2$. For each transverse coordinate $i$, it follows that
$$
4|r_{y,i}|\le
1+[-\operatorname{sgn}(r_{y,i})r_{x,i}]_+
 +[-\operatorname{sgn}(r_{y,i})r_{z,i}]_+ .
$$
Multiply that coordinate identity by $\operatorname{sgn}(r_{y,i})$ and use the positive ranges of the three world displacements. The signs of the two horizontal differences here come from the support witnesses.

This pair also reduces the absolute placement test. Omit the common height translation from the affine coordinate $\widetilde y$. In the material mask for the two marked windows intersected with the full slab and the outer $x$ wall, the highest possible $\widetilde y$ in the right window on $z=1$, $0\le x\le1$ must exceed the lowest possible $\widetilde y$ in the left window on $x=0$ by at least four. Each extremum is a linear program on a compact polyhedron for a fixed placement. The test needs only the two horizontal placement offsets, since the height translation cancels.

One can also retain the marked windows in a test without either placement offset. Write $\Delta s$ for the material longitudinal displacement, $\Delta v$ for the transverse displacement, and $D_0=R(0)-L(0)$. At the transverse midpoint $m$ of the two witnesses,
$$
R(v_b)-L(v_a)=D_0+\nabla J\cdot\Delta v+
\frac{2}{\kappa_d}h_d\cdot m,\qquad
|m_i|\le(1-|\Delta v_i|)/2.
$$
The left and right window conditions give $R(v_b)-L(v_a)-2c\le\Delta s\le R(v_b)-L(v_a)$. Eliminating the midpoint gives
$$
D_0-2c-\Phi(\Delta v)\le\Delta s-\nabla J\cdot\Delta v\le D_0+\Phi(\Delta v),
\qquad
\Phi(\Delta v)=\frac1{\kappa_d}\sum_i |h_{d,i}|(1-|\Delta v_i|).
$$
The range of the midpoint term is exactly $[-\Phi,\Phi]$ when only the material square bounds the midpoint. The test therefore characterizes the separation permitted by the two untrimmed windows and the square for a prescribed $\Delta v$. For the actual body the inequalities are necessary. They can be combined with the ordered displacement in a linear program using variables $b_i\in[0,1]$ above both $\Delta v_i$ and $-\Delta v_i$, and the actual height interval $\Delta_y\in[4,6]$. Choosing $b_i=|\Delta v_i|$ gives the largest allowed interval in the displayed comparison.

For an exact example, take $p=600/10009$, $\kappa_1=9991/10009$ and $n=(8319,8200)/11681$. In the ordered material frame put
$$
e=(\kappa_1,-p n),\qquad f=(0,-n_2,n_1),\qquad
R_x=(8e+15f)/17,\quad R_y=(15e-8f)/17,\quad R_z=(p,\kappa_1n).
$$
These are the three rows of the boundary rotation. The orthonormality follows from $p^2+\kappa_1^2=1$ and $|n|^2=1$. This frame has $k=149865/170153>43/50$ and $r+(14/25)p>1$. At the marked diagonal take $\kappa_d=621/629$, $h_d=(1,0)$ and $\nabla J=(0,100/621)$. Set $F=(1,629/621,-100/621)$ in material coordinates. Since $|\Delta v_1|\ge\Delta v_1$, the upper-window inequality gives
$$
D_0\ge (R_x\cdot F)\Delta_x+(R_y\cdot F)\Delta_y
       +(R_z\cdot F)\Delta_z-629/621 .
$$
The three row products have signs $-,+,+$. The minimum on the ordered world box is at $(1,4,0)$ and is $11552862101/3156708483>18/5$. This displacement satisfies both material transverse bounds and has $\Delta v_1>0$, so it also attains the minimum of the relaxed window test. Hence a one-wing boundary with this frame and these marked directions requires $D_0>18/5$. [Exact arithmetic in Lean](JointBands.lean)

#### One transverse midpoint for both marked windows

The same ordered pair belongs to the left and right windows, respectively, at both marked diagonals after reflection into the entrance order. This follows by taking limits from the strict two-wing poses, with both pairs of windows held fixed. Denote their span intercepts by $D_i$, midpoint gradients by $j_i$, half-span gradients by $g_i$, and the sum of the two window lengths at mark $i$ by $C_i$. Write $\sigma=\Delta s$, $\delta=\Delta v$ and $r_a=(1-|\delta_a|)/2$ for the transverse midpoint half-widths. For fixed displacement, both marks require one midpoint $m$ satisfying
$$
\sigma-D_i-j_i\cdot\delta=2g_i\cdot m-E_i,\qquad
|m_a|\le r_a,\qquad 0\le E_i\le C_i .
$$
Here $E_i$ is the sum of the two distances of the ordered stations from the corresponding outer endpoints. Consequently every real pair of weights $\lambda$ gives
$$
\sum_i\lambda_i(\sigma-D_i-j_i\cdot\delta)\le
\sum_a(1-|\delta_a|)\left|\sum_i\lambda_i g_{i,a}\right|
+\sum_i C_i(-\lambda_i)_+. \tag{5}
$$
In particular, the width bound uses the norm of the combined row for the two marks. The actual ordered displacement in the boundary pose is used in both terms.

For a fixed $\sigma,\delta$ this elimination of $m$ and the two unused lengths is exact for untrimmed windows with independent center intercepts. The attainable pairs on the left form a planar sum of segments. The two midpoint segments have generators $(2g_{1,a},2g_{2,a})$ and half-widths $r_a$, and the other two segments run from $-C_i e_i$ to zero along the axes. An edge normal is perpendicular to one of the generators, since otherwise each summand has a unique maximizer. It suffices to check the two coordinate normals, the perpendiculars to the two midpoint generators and all their opposites. For a fixed center offset between marks there is a further exact test. Use $t=(s_a+s_b)/2$ and require it to lie in all four intervals
$$
\begin{split}
&[L_i(m-\delta/2)+\sigma/2,\ L_i(m-\delta/2)+c_i^-+\sigma/2],\\
&[R_i(m+\delta/2)-c_i^+-\sigma/2,\ R_i(m+\delta/2)-\sigma/2],
\end{split}
$$
where $c_i^-,c_i^+$ are the respective window lengths. The maximum lower endpoint must be at most the minimum upper endpoint. For fixed displacement this gives affine inequalities in the same rectangle for $m$. The unused outer wall of each window can be included as one more lower or upper endpoint.

For an exact example, keep $p,\kappa_1,n,e,f,R_z$ from the preceding example, and use $R_x=(5e+12f)/13$, $R_y=(12e-5f)/13$. Take zero pitch at both marks and $g_i=(24,\pm7)/25$. Their transverse ratios are $7/24$. Give each mark span intercept $10/3$. The world chord displacement $(1,4,0)$ has material displacement
$$
(\sigma_*,\delta_{*,1},\delta_{*,2})
=\left(\frac{529523}{130117},\frac{30157400}{116915129},
-\frac{926878968}{1519896677}\right).
$$
Each mark separately admits that displacement. Choose the transverse midpoint $m=(r_1,\pm r_2)$ with the sign in its span gradient. The sum of the two unused lengths is $9730913258/113992250775$. Split it equally between the ends. Each unused length is between zero and one, both outer spans at the chosen transverse positions exceed one, and the window length is $\sqrt2$. Thus the two points satisfy the trimmed windows for the mark. Their perpendicular separation is less than one at both marks.

To apply (5) with equal weights, write $a=24/25$. For every admissible wall chord,
$$
\frac{D_1+D_2}{2}
\ \ge\ \sigma-a(1-|\delta_1|)
\ \ge\ \sigma+a\delta_1-a .
$$
The coefficients of $\Delta_x,\Delta_y,\Delta_z$ in $\sigma+a\delta_1$ have signs $-,+,+$. Its lower bound on the entire ordered world box is attained at $(1,4,0)$. After subtracting $a$ this gives $127565542627/37997416925>10/3$. The exclusion persists if every entry in the three boundary rows and every component of the mean midpoint and span gradients changes by at most $1/1000$. Indeed each of $\sigma,\delta_1$ moves by at most $8/1000$ on the world box, and the two mean-gradient errors each cost at most $2/1000$ on their respective material boxes. The total loss is at most $(12+8a)/1000$, still smaller than the strict margin above. This proves a local exclusion whenever the mean intercept is at most $10/3$. [Scalar sum and rational comparison in Lean](JointBands.lean)

For a passage of volume at least $15/8$, suppose the absolute pitches and the absolute second components of the unit span directions at the two marks are at most $1/50$, and their first components have opposite signs. Then an ordered wall chord is impossible at any bridge boundary with $k\ge39/40$ and $w_x,w_z\ge0$. Here $\sigma\ge4k$ by the signed world displacements. The corner witnesses at the marks give $D_i\le2c_i+\|g_i\|_1$. Their longitudinal factors exceed $999/1000$, so
$$
\begin{aligned}
\bar D&\le(2\sqrt2+51/50)(1000/999),\\
\|\bar j\|_1&\le(51/50)(1/50)(1000/999),\\
\|\bar g\|_1&\le \tfrac12(1000/999-999/1000)+(1/50)(1000/999).
\end{aligned}
$$
The first coordinate of $\bar g$ uses opposite signs, with both absolute components in $[999/1000,1000/999]$. Equation (5) with equal weights bounds $\sigma$ by the sum of the three right sides, less than $39/10$ using $\sqrt2<14143/10000$. The same argument applies at a strict two-wing pose, since an opposite-wing pair has nonnegative horizontal displacements and a height gap of at least four. This comparison takes the two observed orientations as inputs. [Corner-intercept bound](BRIDGE_ABSOLUTE.md#a-compulsory-material-point-in-the-overlap-of-the-diagonal-windows) · [Rational margins in Lean](JointBands.lean)

#### Absolute volume near the minimum mean intercept

Keep the reference rotation and the two marks with $g_1^0=(a,b)$, $g_2^0=(a,-b)$, $j_i^0=0$, $a=24/25$ and $b=7/25$ from the preceding two-mark example. Let $F=(F_x,F_y,F_z)$ be the three reference coefficients of $\sigma+a\delta_1$ and $D_*=F_x+4F_y-a$. Suppose the body has volume at least $15/8$, the rotation at a pose in the closed set of simultaneous-wing times is within $\eta=1/4000$ entry by entry of the reference rotation, and both observed $g_i,j_i$ are within $\eta$ of their reference values in each entry. Then this pose cannot occur if
$$
\bar D=\frac{D_1+D_2}{2}\le D_*+\frac1{50}.
$$
The two individual intercepts may differ.

Set $X=\Delta_x$, $Y=\Delta_y$, $Z=\Delta_z$, $u=\delta_1$, and write $\epsilon=1/50$. The common midpoint equations give
$$
\bar D-D_*
=(-F_x)(1-X)+F_y(Y-4)+F_z Z+
  a(1-u-2m_1)+(E_1+E_2)/2+\xi,\qquad
|\xi|\le(12+8a)\eta .
$$
The error is that of $\sigma+a u$ against the reference linear form, plus those of $\bar j\cdot\delta$ and $2(\bar g-(a,0))\cdot m$. The terms other than $\xi$ are nonnegative by the ordered world box, the material midpoint rectangle and the three coefficient signs. Thus each is at most $\tau=\epsilon+(12+8a)\eta$. This bounds the world displacement and $m_1$ close to the equality data. The second transverse coordinate retains the intercept difference $d=(D_2-D_1)/2$:
$$
\left|d-2b m_2\right|\le 4\eta+\tau .
$$
This follows by subtracting the two midpoint equations and using $|E_2-E_1|\le2\tau$. The material bound $|m_2|\le(1-|\delta_2|)/2$ encloses the full range of $d$. Its subdivision into closed intervals retains the correlation between the two intercepts and the same lower witness in each interval. [Defect bounds in Lean](JointBands.lean)

Take $J_1(0)=0$ by a material station translation. The lower witness has $v_a=m-\delta/2$ and $s_a=-D_1/2+(j_1-g_1)\cdot v_a+\ell_1$, with $0\le\ell_i\le E_i$ the unused left length at mark $i$. Its world coordinates are $(0,y_a,1-Z)$ and $1-\tau/F_y\le y_a\le1$. This bounds all three translations in the boundary frame. The second center intercept satisfies
$$
J_2(0)=d+\big[(j_1-g_1)-(j_2-g_2)\big]\cdot v_a+\ell_1-\ell_2,
\qquad |\ell_1-\ell_2|\le2\tau.
$$
All offsets therefore come from one pair of supports. The same two supports exist at every strict simultaneous-wing pose, by choosing the core component meeting both wing closures. Closed limits give them throughout the closed set of those times. The three masks for the volume test are the core at $1\le y\le5$, the lower end at $0\le y\le1$, and the upper end at $5\le y\le6$. The core has $x,z\in[0,1]$. The lower end has $x\le1$, $z\in[0,1]$ and the upper end has $x\in[0,1]$, $z\ge0$. Every point of either end is separated in height by at least four from the opposite wall witness. Applying the marked-window assignment to this pair puts the lower end in both left windows and the upper end in both right windows. The core keeps both choices at each mark. The same enclosure applies at any pose with the stated wall supports even when it is outside the closed set of simultaneous-wing times.

To retain the shared budget, split $F_y(Y-4)$ into $F_y(1-y_a)$ and $F_y(y_b-5)$. Split $E_i/2$ into half of its unused left length and half of its unused right length. These pieces and the three other nonnegative terms give nine nonnegative variables with sum at most $\tau$. In each interval for $d$, the three translations and $J_2(0)$ are affine in these variables with interval coefficients. This follows by expressing $X,Y,Z$ and $y_a$ through the displacement terms, $m_1$ through its term, and $m_2$ through $d$ and $(E_2-E_1)/2$ with error at most $4\eta$ in $d-2b m_2-(E_2-E_1)/2$. The span $D_1$ in $s_a$ can also be expressed through their sum and $\xi$. For an affine expression, the largest possible increase from its constant term is at most $\tau$ times the largest nonnegative coefficient endpoint. The smallest possible change uses the smallest nonpositive endpoint. This retains the common budget while varying the rotation and marks over their intervals. [Support inequality in Lean](JointBands.lean)

The exact verifier bounds each material transverse cell by the union of longitudinal intervals permitted by both marks and the three height bands. For an uncertain affine coefficient of the station, it uses the midpoint coefficient and increases the necessary wall limit by its radius times three, using $|s|\le3$ from the first mark. For every cell the longitudinal measure is bounded by the length of the union of the enlarged intervals. Sum those lengths times the cell area and maximize over the closed intervals for $d$. With the shared budget, mesh 32 and 29 intercept-difference intervals give $1819288/10^6<15/8$. The alternate cover with mesh 37 and 35 intervals gives $1797372/10^6$. This excludes the stated neighborhood for bodies of volume at least $15/8$. For a boundary with a full $z$ slab, the simpler one-wing mask gives $1819220/10^6$ with the shared budget and mesh 32. The separate-defect calculation for the same one-wing mask with $\epsilon=1/100$, mesh 47 and 32 intervals gives $1846318/10^6$.

~~~sh
python3 results/orourke-3d-sofa/upper/poses/ordered_boundary_mask.py --end-bands
python3 results/orourke-3d-sofa/upper/poses/ordered_boundary_mask.py --end-bands --mesh 37 --balance-step 1/120
python3 results/orourke-3d-sofa/upper/poses/ordered_boundary_mask.py
python3 results/orourke-3d-sofa/upper/poses/ordered_boundary_mask.py --independent-defects
~~~

#### Absolute volume with arbitrary marked spans

Use the same coefficient neighborhood of radius $1/4000$ in the preceding example. For every pose in the closed simultaneous-wing set and every pair of marked intercepts, an outward cover gives $V\le2319999/10^6$ in this neighborhood. The proof can assume $V\ge15/8$ and uses the core component meeting the two wing closures and both marked windows.

Set the station of the lower wall witness to zero. Write $a=(0,y_a,1-Z)$, $b=(X,y_a+Y,1)$ in world coordinates, with $X,Z\in[0,1]$, $Y\in[4,6]$, and use $\sigma,\delta$ for their material displacement. The unknown lower transverse position $v_a$ is in the entrance square with $v_b=v_a+\delta$ in the same square. Given $Y$, the remaining height offset satisfies
$$
\max(0,5-Y)\le y_a\le\min(1,6-Y).
$$
The upper and lower support points fix the world $x$ and $z$ offsets. Thus the cover uses five coordinates $(X,Y,Z,v_{a,1},v_{a,2})$ and the displayed interval for $y_a$.

At mark $i$, put $\ell_i=j_i-g_i$, $r_i=j_i+g_i$, and denote the true centerline outer intercepts by $L_i(0),R_i(0)$. The lower and upper witness inequalities give
$$
\begin{aligned}
A_i-c_i&\le L_i(0)\le A_i,& A_i&=-\ell_i\cdot v_a,\\
B_i&\le R_i(0)\le B_i+c_i,& B_i&=\sigma-r_i\cdot v_b.
\end{aligned}
$$
If $D_i\le U_i$, combine both equations to get
$$
\max(A_i-c_i,B_i-U_i)\le L_i(0),\qquad
R_i(0)\le\min(B_i+c_i,A_i+U_i).
$$
The inner walls use $L_i(0)+c_i\le A_i+c_i$ and $R_i(0)-c_i\ge B_i-c_i$. These inequalities retain the two anchor endpoints and the span ceiling together. They also allow $B_i$ and $B_i-A_i$ to be evaluated by combining their displacement coefficients before interval evaluation. [Outer envelope in Lean](JointBands.lean)

The corner point at mark $i$ in the same core component gives $D_i+2g_i\cdot v_c\le2c_i$. It belongs to both marked windows, so its station is in
$$
[\sigma-c_i-\|r_i\|_1,\ c_i+\|\ell_i\|_1].
$$
The bound on each end follows by comparing two stations in the respective window, with material transverse separation at most one per coordinate. Its world coordinates have $x,z\in[0,1]$. Substituting the station interval into a signed horizontal wall gives a necessary row $\xi\cdot v_c\ge\beta$. For any $t\ge0$, this gives
$$
D_i\le2c_i-2t\beta+\|g_i-t\xi\|_1 .
$$
The term with the norm is the square's support bound. The program takes the minimum over chosen nonnegative weights and the direct bound $2c_i+\|g_i\|_1$. The same proof applies through the boundary of the simultaneous-wing times by the connected core component limit. [Corner span comparison in Lean](JointBands.lean)

Each observed perpendicular slab bounds coordinate differences from both anchors. In terms of the mark gradients its transverse row is $\kappa_i^2(-g_{i,2},g_{i,1})$, with $\kappa_i^2=1/\|g_i\|^2$. Its signed longitudinal component in that convention is $\kappa_i^2 j_i\cdot(-g_{i,2},g_{i,1})$. The absolute displacement bounds in these slab coordinates are one. The outer interval at either mark bounds every station in $[-6,6]$ relative to $a$. On a transverse cell, intersect all outer and slab inequalities with the world walls. The lower and upper height bands use both left and both right windows, respectively. The core uses all four choices of windows from the two marks. Union the station intervals before integrating, and use a section length cap of $2\min_i c_i$. Every successful cell integral bounds one entire closed box of the five witness coordinates.

The static check visits 44,229 boxes and integrates 16,519 accepted boxes at trial $58/25$. In the optional ellipsoid test, the same ordered chord has length $D\ge4$. Use the [forbidden chord ellipsoid](AXIAL_CHORD.md#a-larger-forbidden-ellipsoid) with both semiaxes rounded down from a lower bound for $D$. Its normalized quadratic on a material column is
$$
A(s-s_c)^2+2B(s-s_c)+C
  =A(s-s_c+B/A)^2+C-B^2/A,\qquad A>0.
$$
Interval evaluation encloses the center $s_c-B/A$ and gives an upper bound for the minimum $C-B^2/A$ throughout the transverse cell. If this upper bound is below one, divide its deficit from one by the upper bound on $A$ and round the square root down. The interval about the uncertain center that remains inside this radius for every allowed center is universally forbidden. Subtract only its intersection with the enlarged station mask. [Interval calculation in Lean](JointBands.lean)

With the ellipsoid subtraction, one observed mark in the neighborhood of $(g_1^0,j_1^0)$ suffices for $V\le2249997/10^6$ at the same reference rotation neighborhood. This uses the same marked mask twice and the same two wall witnesses. It covers arbitrary spans at the observed mark. The primary cover at trial $58/25$ visits 50,121 boxes and gives $2319994/10^6$. The alternate cover at trial $9/4$ visits 57,079 boxes and gives $2249997/10^6$.

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/ordered_chord_cover.cpp -o /tmp/sofa-ordered-chord-cover
/tmp/sofa-ordered-chord-cover
/tmp/sofa-ordered-chord-cover --single-mark --ellipsoid
/tmp/sofa-ordered-chord-cover --single-mark --ellipsoid --target 2250000 --alternate
~~~

#### Contracting the rotation from the upper witness

The interval for the rotation can depend on the witness box. Let $r_{k,j}$ be the entry in world row $k$ for material transverse coordinate $j$. The upper witness imposes
$$
-1/2-v_{a,j}\le Xr_{x,j}+Yr_{y,j}+Zr_{z,j}\le 1/2-v_{a,j}.
$$
When a displacement has a positive lower bound, isolate its coefficient and divide by that displacement interval. The unit-norm equations for every row and every column also give each squared entry as one minus the other two squares. Intersecting these bounds in succession preserves every actual rotation in the witness box. The height coefficient is always available for the division because $Y\ge4$. [Scalar contraction in Lean](JointBands.lean)

With coefficient radius $1/100$ and one observed mark, the uncontracted cover has an unresolved box at trial $58/25$. Its ordered intervals for $(X,Y,Z,v_{a,1},v_{a,2})$ are
$$
[999023,1000000],\ [4440429,4441406],\ [0,976],\
[194623,194917],\ [499511,500000]
$$
at scale $10^6$. At mesh 128 the volume enclosure there is $2320136/10^6$. Using both the witness constraints and the unit norms reduces the enclosure for this same box to $1945088/10^6$ at the same mesh. This resolves the recorded box with the widened coefficient intervals.

The rotation contraction alone leaves a further box with intervals
$$
[999023,1000000],\ [4250000,4250976],\ [0,976],\
[223528,224086],\ [499511,500000].
$$
The observed diagonal also gives $g\cdot j=0$ and $\|g\|^2=1+\|j\|^2$. These identities contract the gradients and bound the window length $c=\sqrt2\|g\|$ together. For the volume integral, split each column at $s=0$. In an affine wall's upper bound the largest uncertain station coefficient applies on $s\ge0$ and the smallest on $s\le0$. On each half-column the other two coefficients and the constant term have ordinary interval-product bounds. Thus the station uncertainty uses its actual sign throughout the half-column. Together with the witness contraction these two refinements give cap $2081193/10^6$ at mesh 128 for the second box. [Diagonal normalization and station inequality in Lean](JointBands.lean)

~~~sh
/tmp/sofa-ordered-chord-cover --residual-example
~~~

#### A shared unused-length budget in each column

The two window placements at mark $i$ share an upper bound on their unused lengths. With the witness intercepts $A_i,B_i$ and a span ceiling $U_i$, write $L_i(0)=A_i-e_i^-$, $R_i(0)=B_i+e_i^+$. Then each $e_i^\pm$ lies in $[0,c_i]$ and
$$
e_i^-+e_i^+\le U_i-(B_i-A_i).
$$
For each transverse cell use an outward upper bound $E$ for this right-hand side. Let $S$ denote the enlarged union of stations from all the preceding walls and any common forbidden interval subtraction. At mark $i$, let $L^0$ and $R^0$ enclose the two affine endpoints at the cell when both unused lengths are zero. For fixed values of the unused lengths, the actual left and right windows lie inside
$$
[L^0_{\rm lo},L^0_{\rm hi}+\bar c]-e_i^-,\qquad
[R^0_{\rm lo}-\bar c,R^0_{\rm hi}]+e_i^+ ,
$$
where $\bar c$ is the upper window length. The sum of the two lengths intercepted on $S$ bounds the actual occupied length. Maximize this sum subject to $0\le e_i^\pm\le\bar c$ and $e_i^-+e_i^+\le E$. This lets the two shifts vary from column to column while retaining their common budget in each column. The two marks each give such a bound on the same union $S$. [Unused-length identity in Lean](JointBands.lean)

Each intercepted length is a continuous piecewise affine function of its shift. Its breakpoints occur when a window edge coincides with a stationary interval endpoint in $S$, together with the two allowed shift limits. The joint objective is affine on each rectangle between adjacent breakpoints. Intersect a rectangle with the budget triangle. Its vertices either use two breakpoints or lie on the budget line with one shift a breakpoint. The verifier tests these possibilities, using a prefix maximum and a value at the clipped shift limit for the second window. The inputs are fixed-point integers and the candidate shifts are exact subtractions of these integers.

For the reference rotation and both marks at coefficient radius $1/4000$, a recorded box from the lower-volume ellipsoid cover has intervals
$$
[991210,992187],\ [4000000,4000976],\ [250000,250976],\
[59720,60464],\ [453613,454101]
$$
for the five witness coordinates at scale $10^6$. At mesh 16 the cap for this box with separate window enclosures is $2011032/10^6$. The shared budget at the same mesh gives $1744504/10^6$, below $15/8$.

~~~sh
/tmp/sofa-ordered-chord-cover --budget-example
~~~

The interval test can use the signed displacement before introducing placement variables. It retains both signs of each horizontal row when testing the two coordinate inequalities. The sign of the tested slab row is free because the slab is unoriented. Reversing the marked span direction while retaining $\nabla J$ is covered by reversing the lateral component and the companion row. This negates the companion strip's gradient and leaves the height row fixed. Allowing either sign of the companion row in the displacement test covers this normalization. A choice of the two row signs passes only if both transverse coordinate inequalities can hold. [Scalar displacement bound in Lean](JointBands.lean)

Two further directions give signed bounds for the tilt. Take determinants of the transverse displacement with the rows $r_z$ and $r_x$. The cofactor identities for the orthogonal frame, with overall determinant sign $\epsilon$, give
$$
\det(r_z,\Delta v)=\epsilon(k\Delta_x-w_x\Delta_y),\qquad
\det(r_x,\Delta v)=\epsilon(w_z\Delta_y-k\Delta_z).
$$
Since $\Delta v\in[-1,1]^2$, the respective absolute values are at most $\|r_z\|_1$ and $\|r_x\|_1$. Using the displacement ranges gives
$$
-\|r_z\|_1\le4w_x\le k+\|r_z\|_1,\qquad
-\|r_x\|_1\le4w_z\le k+\|r_x\|_1 .
$$
In particular $w_x,w_z\ge-\sqrt2/4$ at the boundary. The lower inequalities also hold in a strict two-wing pose, where the two horizontal differences are positive but may exceed one. The numerical test uses the interval bounds for the same horizontal row sign choices as above. [Scalar tilt comparison in Lean](JointBands.lean)

At a fixed frame these four directional tests characterize feasibility of the abstract displacement. Rescale any displacement with $\Delta_y\ge4$ to $\Delta_y=4$, which keeps its two horizontal differences in $[0,1]$ and its transverse displacement in $[-1,1]^2$. Existence of the resulting displacement is equivalent to
$$
4r_y+\tfrac12(r_x+r_z)
\ \in\ [-1,1]^2+[-r_x/2,r_x/2]+[-r_z/2,r_z/2].
$$
The right side is a planar zonotope. Each edge of a sum of segments is parallel to at least one of its generating segments, since a linear functional that is nonconstant on every summand has a single maximizing point. The facet normals are therefore among the two material axes and the perpendiculars to $r_x,r_z$. The first two cases give the coordinate inequalities, and the perpendicular cases give the cofactor inequalities. This test determines whether such a wall displacement can be placed in the material tube. The marked windows and the volume test impose further constraints on the body.

### A fixed missing region from the two wall supports

The ball of radius $73/500$ about the world point $(1/4,3,3/4)$ is empty of material in any pose with these two wall points. So is the box
$$
[17/100,33/100]\times[279/100,321/100]\times[67/100,83/100].
$$
The centers and dimensions of these regions depend only on the wall coordinates. They apply also at a strict simultaneous-wing pose by choosing the same two wall supports from its connected core.

To prove this, write $Y=y(b)-y(a)\ge4$ and $m=(a+b)/2$. The horizontal midpoint is in $[0,1/2]\times[1/2,1]$, and $|m_y-3|\le\min(1/2,(Y-4)/2)$. The latter follows from $0\le y(a)\le1$ and $5\le y(b)\le6$. The inscribed ball of the forbidden chord ellipsoid has radius at least $3Y/8-1$ about $m$, since the chord length is at least $Y$ and $3999/1000<4$. For $Y=4+h$ with $0\le h\le1$, the distance from the fixed center to $m$ is at most $\sqrt{1/8+h^2/4}$. Adding $73/500$ stays below $1/2+3h/8$, by the two endpoint comparisons and convexity of the norm of an affine vector. For $Y\ge5$ use the estimate at $h=1$.

For the box use the vector $(33/100,21/100+h/2,33/100)$. When $0\le h\le2/25$, the world-aligned chord ellipsoid contains the ellipsoid centered at $m$ with semiaxes $(1+h/4)(1/2,61/100,1/2)$. This follows from the [world-aligned comparison](CHORD_YAW.md#a-common-ellipsoid-for-cross-wing-chords) with the actual height gap $4+h$ in place of four. Divide the three entries of the vector by $1/2,61/100,1/2$ and compare its norm with $1+h/4$. The checks at $h=0,2/25$ prove containment on this interval. For $2/25\le h\le1$, use the inscribed ball of radius $1/2+3h/8$ and check the two endpoints. At $Y\ge5$ the estimate for $h=1$ still applies. Thus the entire box is empty. Its use in an absolute mask removes only a guaranteed inner interval of the box on each material line. [Chord ellipsoid](AXIAL_CHORD.md#a-larger-forbidden-ellipsoid) · [Midpoint and box inequalities in Lean](JointBands.lean)

In the absolute interval checker, `--wall-box` clips the core interval by this fixed box. For every transverse cell and placement box, the upper rounded lower endpoints and the lower rounded upper endpoints of the six box constraints enclose an interval guaranteed to lie in the forbidden box. The checker splits the outward core interval at this inner interval and sums the two remaining lengths. It leaves the wings available. The option closes the positive-tilt reference after 113 placement boxes and the intermediate marked example after 5,665 placement boxes. The latter gives cap $2319998/10^6$. [Interval implementation](poses/one_slab_gap.cpp)

~~~sh
/tmp/sofa-one-slab-gap --wall-box
/tmp/sofa-one-slab-gap --marked-reference --wall-box
~~~

### A companion strip when exactly one wing is available

Stay in the $A$ boundary case. Write $q=|w_x|$, $k=|w_y|$, and $U=1/k$. There is no strict upper wing. On any material line the portion in the remaining wing has length at most $U$ because its world height lies in an interval of length one. For a tail level $u\ge c$ with $u>U$ the core material on that line thus has length greater than $u-U$. The affine world $x$ coordinate on the line has slope of magnitude $q$ and its greatest occupied value is at the endpoint $N$ if $w_x\ge0$, or at $m$ if $w_x<0$. Call that endpoint $E$. The core portion is in $x\ge0$, so its length gives $q(u-U)\le x(E)\le1$. The last inequality is a global outer wall. This argument puts no convexity assumption on the occupied line.

In the marked diagonal let $E_d=R$ when $E=N$, and $E_d=L$ when $E=m$. The occupied length exceeds $u\ge c$, so both marked windows contribute and the missed endpoint on either side has length at most $2c-u$. Replacing $E$ by $E_d$ moves in the increasing $x$ direction on the material line. At every transverse location in the tail this gives
$$
q(u-U)\le x(E_d(v),v)\le1+q(2c-u).
$$
In particular, if $z$ is a half difference of tail locations and $r_x$ is the transverse row of world $x$ at the boundary pose, then
$$
2\left|\left(r_x+w_x\nabla J+\frac{q}{\kappa_d}h_d\right)\cdot z\right|
\le1+q(2c+U-2u).
$$
The strip uses the outer endpoint of the marked window. The sign of the $h_d$ term is positive for either sign of $w_x$. The whole body also lies in the $z$ slab, so the companion strip can be intersected with the slab diamond using that same mark. [First slab diamond](JOINT_TURNS.md#retaining-both-endpoints-in-a-slab) · [Scalar width and angle checks](JointBands.lean)

For a concrete parametrization use the signed longitudinal component $d_z=w_z$ and the projected unit direction $n$ of the full $z$ slab, so $r_z=\sqrt{1-d_z^2}\,n$. Orthogonality of the two world rows gives
$$
r_x=-\frac{w_xd_z}{\sqrt{1-d_z^2}}\,n
  \ \pm\frac{k}{\sqrt{1-d_z^2}}\,n^\perp .
$$
Thus the companion direction is determined by the full slab direction, the bridge tilt and a sign. The simultaneous-wing comparison at a strict polar bisector has different wing hypotheses. The companion-strip argument applies at a one-wing boundary with the upper support witness above.

The same argument can retain the total available wing volume. Write $m(v)$ for the length of the wing portion of the material line and $a(u)=|\{\ell>u\}|$. For the part of this tail with $m(v)\le\lambda\le U$, replace $U$ by $\lambda$ in the lower bound on $x(E_d(v),v)$, so the corresponding strip has width $1+q(2c+\lambda-2u)$. Let $A_\lambda(u)$ bound the area of that part after intersecting its half-difference restrictions. Then the wing volume satisfies
$$
V_{\rm wing}\ge\int_0^U [a(u)-A_\lambda(u)]_+\,d\lambda.
$$
Indeed, at least $[a(u)-A_\lambda(u)]_+$ of the tail has wing length greater than $\lambda$. The layer formula for $m$ proves the inequality. The same wing volume is used at every threshold $u$.

The centered angular cover at trial $58/25$ with the marked sweep excludes the pitch interval $[5000,5300]/10^5$ when $r+(14/25)p\ge1$, with cap $23199999520/10^{10}$. The next interval has a surviving box with marked window bound $143265/10^5$ and the six coordinates $[5562,5600]$, $[99999,100000]$, $[-26,0]$, $[71668,71692]$, $[69716,69741]$ and $[-908,-879]$ at scale $10^5$. For that box the full integral of the centered bounds is $23201451688/10^{10}$. In the one-wing boundary case the companion strip reduces it to $23093488100/10^{10}$. The local calculation covers both transverse signs and every lateral tilt in $[-511/1000,511/1000]$, discarding tilts incompatible with $k\ge43/50$. Pair intersections and cyclic clipping agree.

At the same trial the companion-strip cover closes the whole pitch interval $[5300,5600]/10^5$ in the one-wing boundary case. It starts from all transverse ratios at least $3027/3125$, which include every ratio with $r+(14/25)p\ge1$ in this interval. The cover visits 337,766 slab boxes and 44,814 signed lateral-tilt boxes before giving cap $23199999968/10^{10}$. The support point on the opposite elbow wall supplies an additional placement constraint.

The next interval $[5600,5900]/10^5$ is also closed in the one-wing boundary case. Its transverse ratios start at $12087/12500$. The accepted cap is $23199999964/10^{10}$ after 1,441,040 slab boxes and 3,317,300 signed lateral-tilt boxes. These counts refer to the original companion-strip cover before the early-check option.

~~~sh
python3 results/orourke-3d-sofa/upper/poses/swept_slab_check.py
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --pitch-sector 5000 5300
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --pitch-sector 5300 5600 --one-wing-boundary
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --pitch-sector 5600 5900 --one-wing-boundary
~~~

## Transverse area of the core at that pose

At the polar bisector pose, take the core given by $0\le x,z\le1$. At every material longitudinal level, its transverse area is at most
$$
1-2\left(1-\frac{\sqrt2}{1+|w_y|}\right)^2<\frac{23}{25}.
$$
This estimate applies to the whole section without a choice of translation or of a wing point.

Use the centered material square of area one. At a fixed longitudinal level the two world slab tests are affine functions with linear part $P^\top=S O^\top$. Centering their intersection with the square increases its area, by the half-difference form of Brunn–Minkowski. The orthogonal factor takes the four material vertices to the two world coordinate axes at distance $1/\sqrt2$. With $k=|w_y|$ write $S=I-(1-k)d d^\top$ for a unit vector $d$, with either choice of $d$ if $k=1$. Denote its diagonal entries by $a_1,a_2$, and its off-diagonal entry by $b$. Thus $a_i\ge k$, $a_1+a_2=1+k$, and $|b|\le(1-k)/2$.

The respective world slab coordinates attain positive extreme values $a_i/\sqrt2$ at two distinct material corners. Their gradients have absolute components $(a_i+b)/\sqrt2$ and $(a_i-b)/\sqrt2$, up to signs and order. The deficit beyond the positive slab wall is $\tau_i=a_i/\sqrt2-1/2>0$. The excluded corner is a triangle with area $\tau_i^2/(a_i^2-b^2)$, by the two affine intercepts. Indeed $\tau_i\le1/\sqrt2-1/2$, and each gradient component is at least $(3k-1)/(2\sqrt2)$. The ratio of these bounds is less than $1/2$ for $k\ge7/9$, so the triangle lies in its own quadrant of the material square. The opposite corner is excluded by the negative slab wall. All four triangles have disjoint interiors.

Consequently the total excluded area is at least
$$
\sum_{i=1}^2\frac{2\tau_i^2}{a_i^2-b^2}
\ge\sum_{i=1}^2\left(1-\frac{1}{\sqrt2\,a_i}\right)^2
\ge 2\left(1-\frac{\sqrt2}{1+k}\right)^2 .
$$
For the last inequality use convexity of $(1-c/a)^2$ on $[7/9,1]$ with $c=1/\sqrt2$. Its second derivative is $2c(3c-2a)/a^4>0$. Finally $1-9\sqrt2/16>1/5$, giving the stated $23/25$ area bound. This area restriction and the longitudinal section bounds constrain the same core.

## Tail loss when the axis is nearly parallel to the middle

Let $L$ be the full material longitudinal span and put $d=(w_x,w_z)$, $k=|w_y|$. At the polar bridge, a material line whose occupied length exceeds $1/k$ either has a point in the core or has points in both wings. A single wing lies in a height-one region, allowing at most $1/k$ on any such line. The area of the transverse coordinates of all lines that satisfy either alternative is at most
$$
1-2\left(1-\frac{\sqrt2}{1+k}\right)^2
+\frac{\sqrt2 L |d|}{k}+\frac{L^2|w_x w_z|}{k}.
$$
For the first alternative, vary the common longitudinal coordinate over its whole interval of length $L$. In world $xz$ projection the set of eligible transverse coordinates then lies in the preimage of the unit square swept by a segment of displacement $Ld$. Its offset can be centered with the half-difference argument. Compared with the original centered square it gains area at most $\sqrt2 L|d|$, by integrating parallel to the segment. The projection map on the material transverse plane has absolute determinant $k$. The centered square part is bounded by the preceding core calculation.

For the second alternative, the affine coordinate $x$ crosses zero somewhere on the full length interval, and $z$ crosses one. At the midpoint of that interval their coordinates must lie within $L|w_x|/2$ and $L|w_z|/2$ of the two crossing values. This rectangle has area $L^2|w_x w_z|$, again divided by $k$ after pulling back.

If $|d|\le1/100$, then $k\ge9999/10000$ and $L\le6$. Using $\sqrt2<14143/10000$ bounds the displayed sum by $23/25$. For example the first term is less than $1-2(292/1000)^2$, the second is at most $6(14143/10000)(1/100)/(9999/10000)$, and the third is at most $36(1/100)^2/[2(9999/10000)]$. Thus a candidate such pose caps the ordinary material section tail by $23/25$ at every $u\ge10000/9999$, on the same entrance square used by the mandatory-yaw bounds.

## A uniform near-parallel exclusion at volume above 2.30

For $M\ge3999/1000$, a passing body of volume greater than $23/10$ cannot have a polar bisector pose whose horizontal tilt has length at most $3/1000$. The estimate applies to all absolute placements and all marked transverse directions. It also applies when the pose has only one wing or lies wholly in the square tube.

Use the compulsory marked diagonal and the complete paired yaw envelope. The earlier pitch refinement gives $p_*\le15976/100000$, so $\kappa=987/1000$ is a common lower bound on the projected longitudinal factors and $p_*/\kappa\le1/6$. Thus every occupied material line with length $\ell>u>2/\kappa$ has span at most $P(\kappa u/2)/\kappa$, with $P(t)=t+t/\sqrt{t^2-1}$. All line lengths are bounded by $2\sqrt2/\kappa$. The marked diagonal has common window length $c\le\sqrt2/\kappa$. [Full paired yaw envelope](JOINT_TURNS.md#completing-the-yaw-range-with-the-other-bend) · [Pitch refinement](JOINT_TURNS.md#the-first-pitch-bound-at-trial-2310)

In the marked diagonal write $\rho=(R-L)/2$ for the half-span as an affine function of the material transverse coordinate $w$. Its gradient has norm at least one. For a line of length $\ell>u>2/\kappa$ both windows contribute. The outer interval requires $\rho\ge\ell/2$. If $\rho>c$, the gap has length $2(\rho-c)$, so the occupied span is at least $\ell+2(\rho-c)$. If $\rho\le c$, the same upper bound $\rho\le c+(\sigma-\ell)/2$ follows since $\sigma\ge\ell$. In either case all such transverse coordinates lie in a strip whose width is at most

$$
\frac{b(t)}{\kappa},\qquad
b(t)=\sqrt2-\frac32 t+\frac{t}{2\sqrt{t^2-1}},
\quad t=\kappa u/2.
$$

Here the width in the affine coordinate $\rho$ bounds the perpendicular width because $|\nabla\rho|\ge1$. The function $b$ decreases on $1<t\le\sqrt2$ and vanishes at $\sqrt2$.

At the bridge let $r=|d|$, $k=\sqrt{1-r^2}$, and let $I$ be an interval of length $\Lambda\le6$ containing the material longitudinal projection. Such an interval is available from the diameter bound. For each $w$ whose material line has some possible core point with $s\in I$, the horizontal condition is $S O w+d s+b_\perp\in[0,1]^2$, with $S^{-1}=I_2+dd^{\mathsf T}/(k(1+k))$ and $O$ the diagonal orthogonal frame. All such $w$ lie in a common translated rectangle in the $O w$ coordinates. Its two side widths can be taken as

$$
\omega_i=1+\frac{|d_i|(|d_x|+|d_z|)}{k(1+k)}+\frac{\Lambda |d_i|}{k},
\qquad i=x,z .
$$

Indeed, use the coordinate widths of $S^{-1}$ applied to the unit square and the horizontal drift segment, and $S^{-1}d=d/k$. Denote the intersection of this rectangle with the material square by $B_0$. Centering maximizes its area by the half-difference and Brunn–Minkowski argument. Each of its two centered strip conditions cuts off two opposite corner triangles. The cuts have disjoint interiors since $\omega_i\ge1$. The two pairs remove area $(1-\omega_x/\sqrt2)_+^2$ and $(1-\omega_z/\sqrt2)_+^2$. By convexity of the squared positive part, the area is at most

$$
C=1-2\left(1-\frac{\bar\omega}{\sqrt2}\right)_+^2,
\qquad \bar\omega=\frac{\omega_x+\omega_z}{2}
\le\frac{1+\Lambda r/\sqrt2}{k}.
$$

The maximal chord of $B_0$ in any direction has length at most $T=\max_i\omega_i/\cos(\pi/8)$. For a unit chord direction $u_0$, its length is bounded by both $1/\|u_0\|_\infty$ in the material square and $\max_i\omega_i/\|O u_0\|_\infty$ in the other rectangle. After square symmetries, the maximum of the two denominating norms is the larger of $\cos\theta$ and $\cos(\pi/4-\theta)$ for some $0\le\theta\le\pi/4$, and is at least $\cos(\pi/8)$. Consequently the area of $B_0$ inside the marked strip is at most $\min(C,T b(t)/\kappa)$.

On a transverse line outside $B_0$ there is no body material in the middle square tube. If only one wing is occupied, its length contributes at most $1/k$. If both wings are occupied, the length is at most $2/k$. In the latter case both $x=0$ and $z=1$ are crossed within $I$, so at the midpoint of $I$ these coordinates lie in intervals of widths $\Lambda|d_x|$ and $\Lambda|d_z|$. The material transverse map has absolute determinant $k$. The exceptional area is therefore at most $\Lambda^2|d_xd_z|/k\le18 r^2/k$, and its length excess above $1/k$ contributes at most $18r^2/k^2$.

Integrate the common strip area by the layer-cake formula. Take a baseline $1/k$ on all material lines and add the exceptional excess. Enlarge the starting layer for the $B_0$ excess from $1/k$ to one. With $t_0=569/500$, bound the area by $C$ through $u=2t_0/\kappa$ and by $T b(t)/\kappa$ after that. The bound is

$$
V\le \frac1k+\frac{18r^2}{k^2}
  + C(2t_0/\kappa-1)
  +\frac{2T}{\kappa^2}
    \left(1-\sqrt2\,t_0+3t_0^2/4-\frac12\sqrt{t_0^2-1}\right).
$$

The last term uses the primitive $\sqrt2\,t-3t^2/4+\sqrt{t^2-1}/2$ of $b(t)$, which is one at $\sqrt2$. For $r\le3/1000$ take $k_0=999995/10^6$. In the area bound use $\bar\omega/\sqrt2\le(707107/10^6+3r)/k_0$. For the chord length use $\max_i\omega_i\le1+(1414214/10^6)(1/k_0-1)+6r/k_0$ and $\sec(\pi/8)<1082393/10^6$. For the last parenthesis use the lower roots $1414213/10^6$ and $543179/10^6$. Substitution at $r=3/1000$ gives a rational upper bound less than $229997/100000=2.29997$. This contradicts the trial. [Scalar bound in Lean](BridgeLayers.lean)

### A stronger bound using the full required core length

The near-parallel exclusion extends to $r\le7/1000$ with no additional angle or translation hypotheses. The improvement uses the length a high tail must spend in the core. At volume above $23/10$ the earlier diameter cut gives a longitudinal interval $I$ of length at most $\Lambda=567/100$. We may enlarge it to exactly that length. [Diameter cut](AXIAL_CHORD.md#a-volume-bound-for-large-diameters)

Treat lines with both strict wings as exceptional, including lines that also contain core material. Their area is at most $\Lambda^2 r^2/(2k)$ by the crossing rectangle argument. Their actual span is at least $M/k\ge3999/1000$, so the full paired envelope bounds their length by $2161/1000$. For the latter scalar comparison use $t_b=(987/1000)(2161/1000)/2$ and $P(t_b)<(987/1000)(3999/1000)$. This follows by squaring $t_b/\sqrt{t_b^2-1}<(987/1000)(3999/1000)-t_b$, with positive sides. The remaining lines have at most $1/k$ length in wings.

Use $k_0=999975/10^6$, $r_0=7/1000$ and baseline $u_0=1/k_0$. The exceptional excess is at most $\Lambda^2r_0^2(2161/1000-u_0)/(2k_0)$. For a nonexceptional line to have length greater than $u\ge u_0$, its virtual core interval in $I$ must contain a segment of length $L=u-u_0$. The core interval is convex because the horizontal world square is convex. At the segment midpoint its horizontal coordinates must be in the rectangle with side intervals $[L|d_i|/2,1-L|d_i|/2]$. The midpoint's longitudinal coordinate lies in an interval of length $\Lambda-L$. This constrains the transverse projection over the entire required segment.

In $O w$ coordinates, use an axis rectangle enclosing $S^{-1}$ of the contracted square plus the drift segment for those midpoints. The diagonal entries of $S^{-1}$ are at least one, and $S^{-1}d=d/k$. Thus compared with the previous widths the new width is at most

$$
1+\frac{|d_i|(|d_x|+|d_z|)}{k(1+k)}
+\left(\frac{\Lambda-L}{k}-L\right)|d_i|.
$$

In particular let $\Delta=(\Lambda-L)/k_0-L$, which stays nonnegative across the integration range. The mean width divided by $\sqrt2$ is at most $z=(1/\sqrt2)/k_0+(r_0/2)\Delta$. The maximum width is at most $\omega=1+\sqrt2(1/k_0-1)+r_0\Delta$. The same area estimate gives $C(u)=1-2(1-z)^2$.

For the strip area, use the half-difference of the intersection to center the material square, the new rectangle and the marked strip simultaneously. This bounds the area by their centered intersection. The material square intersected with the centered enlarged diamond $|u_1|+|u_2|\le\omega/\sqrt2$ is contained in a disk of radius

$$
R=\sqrt{1/4+(\omega/\sqrt2-1/2)^2}.
$$

Its vertices are the points where the diagonal cut meets a side of the square, with coordinates of magnitudes $1/2$ and $\omega/\sqrt2-1/2$. A centered strip of width $W$ in a disk of radius $R$ has area at most

$$
2 R w-\frac{w^3}{12 R},\qquad w=\min(W,2R).
$$

This follows by integrating the chord bound $2\sqrt{R^2-s^2}\le2R-s^2/R$. The expression with truncated $w$ increases in both $W$ and $R$. Thus on the high layers one may take the smaller of $C(u)$ and this disk bound with $W=b(\kappa u/2)/\kappa$. For $u\le2/\kappa$ use $C(u)$ alone. Both resulting bounds decrease with $u$, since the rectangle shrinks and the marked strip narrows.

The exact scalar checker integrates the quadratic area below $2/\kappa$ and bounds the decreasing strip area above it by rational upper sums. It adds the exceptional excess and the baseline, giving $22997618/10^7$ and $22997517/10^7$ on two partitions. The conclusion applies at the same $23/10$ trial for $M\ge3999/1000$, irrespective of the absolute placement and marked direction. [Exact strip integrator](poses/near_parallel_bridge.py)

~~~sh
python3 results/orourke-3d-sofa/upper/poses/near_parallel_bridge.py
python3 results/orourke-3d-sofa/upper/poses/near_parallel_bridge.py --alternate
~~~

Retaining the translation in the short and long layers extends the uniform tilt exclusion to $23/1000$. The long lines without either wing take their entire length from the square-tube interval. The same lateral shift accounts for the additional corner regions and lines that reach both wings. [Common footprint bound](POLAR_FOOTPRINT.md)

## Conditional wing masses at volume above 2.38

Suppose $V>119/50$, every compatible full unit slab has longitudinal component at most $1/10$ in absolute value, and every projected transverse normal is in the sector of ratio $2/5$ as above. For the same-sector branch of the two marks, the polar pose must have more than $1/20$ of material in each wing.

The [exact subset check](poses/bridge_subset.py) builds the common longitudinal tail using the mandatory yaws for the original body at threshold $119/50$, the paired span bound, and the endpoint-loss bands. Any measurable subset of the body inherits these tail bounds. A subset lying in a unit slab with projected coordinate ratio at least $77/100$ has volume below $233/100$. Indeed either its longitudinal slab component exceeds $1/2$, so all its line lengths are below two, or the [unit-slab integration](JOINT_TURNS.md#the-diagonal-band-in-a-slab-test) covers its full range of possible inclinations. The displayed polar ratio exceeds $77/100$. Thus deleting either exterior wing gives a subset of volume below $233/100$, leaving that wing more than $119/50-233/100=1/20$.

At every world height the area of the carried unit square tube in the horizontal plane is $1/k$. A lower wing of mass $a$ and an upper one of mass $b$ thus force total world height span at least $4+k(a+b)$. With $k\ge7/9$ this also forces diameter strictly greater than $4+7/90$ in the conditional branch.

The same checker integrates the cap $23/25$ above $u=10000/9999$ from the low-tilt argument. Run the two parameter lists below.

```sh
python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py
python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --angle-den 299 --roll-den 233 --pitch-den 587
```

The two integrations bound the slab subset by $1163575317/500000000$ and $11636153767/5000000000$. The low-tilt caps are $1163511421/500000000$ and $1163552217/500000000$, both below $119/50$. Hence the polar bridge in this conditional branch must satisfy $|(w_x,w_z)|>1/100$.

There is also a signed tilt restriction. If $w_x\le0$, every material line meeting the lower wing stays within the lower height-one layer. From the lower wing point onward its $x$ coordinate stays negative, and before that point its height is at most the point's height. The upper-wing argument uses $w_z\le0$ and reads the line in reverse. A wing of mass greater than $1/20$ therefore occupies fibers, each of length at most $1/k$, whose transverse area exceeds $k/20$. If both components are nonpositive the two groups of fibers are disjoint. With $k\ge7/9$ their total area exceeds $7/90$. The same tail integration caps the volume by $10582545389/4500000000<119/50$. If only one component is nonpositive and $k\ge5/6$, its short fibers occupy area greater than $1/24$, and the integral is at most $1783341269/750000000<119/50$. Thus at least one transverse component is positive at such a bridge, and both are positive if $k\ge5/6$.

## The different-sector branch under the same pitch bound

Under the assumptions of the $119/50$ test, the two marked diagonals must in fact use the same transverse sector. If their sectors differ, the angle $\theta$ between the two diagonal span gradients has $|\sin\theta|\ge(1-r^2)/(1+r^2)$ with $r=2/5$. Each gradient has norm at least two.

For any tail level above both diagonal window lengths, the [outer-span inequalities](JOINT_TURNS.md#one-intercept-for-the-diagonal) give both span coordinates the same necessary scalar range $[u,H(u)]$. The two projected strips intersect in a parallelogram of area at most
$$
\frac{(H(u)-u)^2}{4(1-r^2)/(1+r^2)}
$$
when $H(u)\ge u$, with zero area otherwise. Here $H(u)$ is the minimum of the earlier inverse-span and comparison-angle upper bounds, rounded outward. Integrating this area cap together with the existing two-turn tail bounds gives a smaller volume than $119/50$.

```sh
python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --crossed
python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --crossed --angle-den 299 --roll-den 233 --pitch-den 587
```

The different-sector assumption alone supplies the relative-angle restriction. The compulsory yaws remain those for the full corridor.

## Exact line windows at a polar bridge

There is a compact finite-parameter reduction for using the entire polar pose. Keep the same material square and let the midpoint of the full material longitudinal span be the origin of $s$. Use the positive sign of $w_y$, as in the [signed-axis proof](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns). Put $d=(w_x,w_z)$ and $k=w_y=\sqrt{1-|d|^2}$. In the polar frame the position of any material point is
$$
\begin{aligned}
(x,z)&=d\,s+\left(I-\frac{d d^\top}{1+k}\right)O^\top v+b_{\perp},\\
y&=k s-d\cdot O^\top v+b_y .
\end{aligned}
$$
For the first row use $P^\top=S O^\top$ and $S^2=I-d d^\top$. The transverse part of the world $y$ row is $-O d$, since it is orthogonal to the other two rows and has the required length. At a polar bisector, signed permutations of the material square axes reduce $O$ to one fixed diagonal orthogonal frame. Thus the continuous parameters are the two components of $d$ and the three translations. The diameter bound allows the common longitudinal interval $[-D_*/2,D_*/2]$ with $D_*=\sqrt{33}$, or $[-2.87,2.87]$ for trial volumes above $15/8$.

At a fixed $v$, each of the two wing regions and the core imposes a single closed interval on $s$, possibly empty. Their endpoints are affine in $v$ after selecting the active linear inequalities. Let $J(v)$ denote the length of the union of the three intervals within the common longitudinal bound. Then the original body satisfies $\ell(v)\le J(v)$ in addition to every mandatory-yaw estimate. If $F(u)$ is any prior upper bound on the longitudinal tail, integration gives
$$
|B|\le\int_0^\infty \min\{F(u),\,|\{v\in Q:J(v)>u\}|\}\,du .
$$
The raw lengths for each wing separately must also permit its already forced volume. For fixed parameters, the order of all affine endpoints partitions $Q$ into polygons. On each such polygon $J(v)$ is affine, so its tail area is obtained by one more linear cut. This retains the common geometry of both wings and the core throughout the integral.

## An obstruction for length-only coupling

It is possible to intersect the preceding line-length cap with the pointwise envelope from a single diagonal whose intercept is fixed. With the unoriented sector restrictions the resulting relaxed integral can still exceed $2.41$ under the parameters of the $2.38$ test. This identifies a limitation of comparing capacities without comparing where the occupied endpoints lie on each line.

Use stereographic tilt parameters $78/1000,81/1000$, so
$$
d=(156000,162000)/1012645,\qquad k=987355/1012645 .
$$
Take the translations $(b_x,b_y,b_z)=(445/1000,5881/2000,566/1000)$. For the diagonal use outer-span intercept $13/4$, gradient length $401/200$, and direction $(-200,609)/641$ in the material square. In the relaxed bound retain $\ell(v)\le J(v)$, $\ell(v)\le D(v)$, and the paired-span ceiling with $\kappa_*=\sqrt{0.99}$ and $c=\sqrt2/\kappa_*$. The section ceiling in terms of $d_0=D(v)$ is $d_0$ up to $2c$. For $d_0>2c$ it is $2m/\kappa_*$, where $d_0=2c+(m/\sqrt{m^2-1}-m)/\kappa_*$ and $1<m<\sqrt2$. Combine its joint tail with the same prior $F$ as in the $2.38$ calculation. The quantity bounded below here is this relaxed integral.

The witness checker underestimates the allowed length for each transverse box by enclosing a whole subinterval of each of the three line windows. For a fixed box its interval inequalities use the more restrictive coefficient endpoints. It takes right endpoints for height steps and a lower bound for the span ceiling, using upward square roots in the denominator of $m/\sqrt{m^2-1}$. Both choices certify a lower sum for the relaxed integral. It also measures available wing capacities by their inner intervals, obtaining each capacity above $1/20$.

```sh
python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --witness-grid 500
python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --witness-grid 800
```

The two lower sums are $2413490/1000000$ and $2413755/1000000$. In this model the available lengths at the polar bridge and at the diagonal constrain the same transverse line but can be realized at unrelated positions along it.

## Restricting the occupied span inside the polar windows

The paired span envelope in fact constrains the positions inside the polar intervals. Whenever $\ell(v)>u>2/\kappa_*$, its occupied points lie in a single interval of span at most $P(\kappa_*u/2)/\kappa_*$ in the same material line. Thus the relevant polar capacity is the maximum length of the intersection of its three windows with a **sliding interval of that span**. For a fixed $v$ this maximum is attained at a translation of the interval for which one of its endpoints reaches a window endpoint. The intersection length is a continuous piecewise-affine function of the translation, with breakpoints only at those events. This is a direct finite replacement for the full available length used in the obstruction above.

A further consequence in the small-pitch branch is that any material line meeting both wings has $\ell(v)<107/50=2.14$. Its span is at least $4/k\ge4$. If $\ell(v)\ge107/50$, the inverse paired cap would require
$$
\sigma(v)\le \frac{107}{100}+
\frac{107/100}{\sqrt{\kappa_*^2(107/100)^2-1}}<4,
$$
using $\kappa_*^2\ge99/100$. The strict rational comparison follows by squaring the positive quantities. Thus high-volume lines cannot draw occupied length from both exterior windows.

## The common outer supports restrict the diagonal center

At the marked lower diagonal keep the canonical outer placement with $x_+=1$ and $y_-=0$. Pushing to these two walls preserves the lower elbow. Let $I_i(v)$ be the two actual end windows in the material longitudinal coordinate, with common length $c$. The polar intervals and these diagonal windows must be intersected in the **same** longitudinal coordinate. If $D(v)=R(v)-L(v)$ and $J_d(v)=(L(v)+R(v))/2$, the end windows are
$$
[J_d(v)-D(v)/2,\ J_d(v)-D(v)/2+c]
\ \cup\
[J_d(v)+D(v)/2-c,\ J_d(v)+D(v)/2].
$$
The same $s$ origin is used as at the polar bridge, with the body's longitudinal extrema $-L_{\mathrm{tot}}/2,L_{\mathrm{tot}}/2$.

The intercepts $L(0),R(0)$ are the minimum and maximum of the corresponding affine support coordinates on the same material body. For example, $L(0)=\min_B(s-\nabla L\cdot v)$ follows from $y_-=0$. Hence each intercept differs from its corresponding longitudinal extreme by at most half the absolute coefficient sum of its transverse gradient. In the branch $|p|\le1/10$ and sector ratio at most $2/5$, each such error is less than $18/25$. Indeed the absolute coefficient sum is at most $(1+|p|)\|h_d\|_1/\kappa_d$, and $\|h_d\|_1\le7/\sqrt{29}$, $\kappa_d\ge\sqrt{99}/10$.

Writing $D_0=D(0)$ and $J_0=J_d(0)$, the two errors give the exact necessary joint bound
$$
|J_0|+\frac{|D_0-L_{\mathrm{tot}}|}{2}\le\frac{18}{25}.
$$
This is the identity $\max(|x+y|,|x-y|)=|x|+|y|$ applied to the two intercept differences. The simultaneous wing masses above $1/20$ force $L_{\mathrm{tot}}>41/10$ by the [end-cap inequality](WING_SPAN.md#volumes-in-the-ends-of-a-square-prism). Thus in this conditional branch
$$
D_0\ge133/50,\qquad
L_{\mathrm{tot}}\le\min\{287/50,\ D_0+36/25-2|J_0|\}.
$$
Both bound the relevant polar intervals through the same two absolute intercepts.

For each material line an upper cap is the union length after intersecting the two diagonal windows with the three polar intervals. The line can additionally retain its paired span bound. For fixed parameters the endpoint order partitions the transverse square into polygons, as before. This strengthened model uses the actual positions of the common end windows, in addition to their lengths.

### Exact intersection on a parameter box

At the fixed parameters of the length-only witness, allowing every center $J_0$ and pitch correction in the preceding support constraints gives an upper volume cap of $2084098/1000000$. The check also excludes an entire neighborhood of that witness at trial volume $119/50$. It covers
$$
\begin{gathered}
w_x\in[.145,.165],\quad w_z\in[.150,.170],\\
b_x\in[.42,.47],\quad b_y\in[2.90,2.99],\quad b_z\in[.54,.59],\\
D_0\in[3.22,3.28],\quad h_{d,1}\in[-.33,-.29],\quad h_{d,2}\in[.94,.96].
\end{gathered}
$$
For each intercept box the checker enforces $L_{\mathrm{tot}}\le D_0+36/25-2|J_0|$. The enlarged common longitudinal interval is shifted to be nonnegative. Each slope and offset is enclosed by rational intervals. Taking the least restrictive interval endpoints makes every polar window and diagonal window larger throughout a transverse box. Intersect the two expanded diagonal intervals with each expanded polar interval, using their union length. Sum over the whole material square and take the largest integral across the center and pitch boxes. These estimates use just the joint window positions and the common support bound.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/polar_joint_windows.cpp -o /tmp/sofa-polar-joint
/tmp/sofa-polar-joint 100
/tmp/sofa-polar-joint 80 --wide
/tmp/sofa-polar-joint 100 --wide
```

The two outward results on the wider box are $2324906/1000000$ and $2313740/1000000$. They certify this parameter range. The remaining branch requires a bound uniform in the polar tilt, translations and marked diagonal.

### Removing one translation from the parameter search

The same model can be written with the longitudinal origin chosen so the constant in the world $y$ row is three at the polar pose. Write $J'$ for the diagonal center intercept in these new material coordinates and use the transverse translations in that frame. The previous support inequality is preserved because $J'$ and the midpoint of the full material longitudinal interval are shifted by the same amount. It follows that every material longitudinal coordinate $s'$ satisfies
$$
|s'-J'|\le D_0/2+18/25 .
$$
Indeed add $L_{\mathrm{tot}}/2$ to the center error and bound $L_{\mathrm{tot}}/2-|D_0-L_{\mathrm{tot}}|/2$ by $D_0/2$. This removes the independent longitudinal translation of the polar pose from an enclosing parameterization.

With $y=3+k s'-d\cdot O^\top v$, a lower wing of mass over $1/20$ contains a point at height at most $1-k/20$ in its closure. An upper wing of this mass has a point at height at least $5+k/20$. Combining those two depths with the common longitudinal bound gives
$$
|J'|\le D_0/2+18/25-\frac{2-|d|/\sqrt2}{k}-1/20 .
$$
The ratio $1/k$ is the same horizontal slice-area cap used to deduce the height span. All angular and support conditions in the previous parameterization remain necessary.

### Wing volumes constrain the same absolute end windows

Use $t=s'-J'$ so the diagonal's center intercept is zero and its center function is $q h_d^\perp\cdot v$, with $|q|\le1/\sqrt{99}$. The lower and upper wings in a conditional polar pose must draw their material from the left and right diagonal windows, respectively.

To see the ordering, $D_0\le3c\le4.27$ and $(2-|d|/\sqrt2)/k\ge\sqrt{7/2}>1.87$ by Cauchy–Schwarz, so $|J'|\le.935$. A lower wing point has $s'\le-1.87$ and hence $t\le-.935$. An upper wing point has $t\ge.935$. On the other hand, $D(v)/2\ge D_0/2-g\|h_d\|_1/4>.676$, with $g\le2.012$ and $\|h_d\|_1\le1.3$. The center function has magnitude below $.066$ and $c<1.423$. The right diagonal window therefore begins above $-.85$, and the left one ends below $.85$. This gives the stated assignments.

Put $a_\pm=(g/2)h_d\pm(qh_d^\perp-Od/k)$ and $H_\pm=D_0/2-2/k\pm J'$. For the respective lower and upper wing volumes,
$$
|A_-|\le\mathbb E_Q[(H_-+a_-\cdot v)_+],\qquad
|A_+|\le\mathbb E_Q[(H_++a_+\cdot v)_+] .
$$
For the lower wing, intersect the lower end of the left diagonal window with $y\le1$, which is $t\le-2/k-J'+(Od/k)\cdot v$. The upper wing uses the upper end of the right diagonal window and $y\ge5$. The lengths of these outer intervals give the two positive parts. This retains the common longitudinal center $J'$ for both mass tests.

For two centered independent uniform widths $A,B>0$, the expected positive part of $H+A V_1+B V_2$ has numerator
$$
\bigl(H+(A+B)/2\bigr)_+^3
-\bigl(H+(A-B)/2\bigr)_+^3
-\bigl(H+(-A+B)/2\bigr)_+^3
+\bigl(H-(A+B)/2\bigr)_+^3
$$
and denominator $6AB$. This follows by integration twice. Zero widths use the one-uniform or constant formula. The expectation increases with $H$ and with either absolute width, by convexity and symmetry of the positive part. Thus parameter boxes can impose both wing masses using their upper width endpoints and an outward bound for each $H_\pm$. The tests give lower bounds on $D_0$ and upper and lower bounds on $J'$ before the polygon or line-window integration.

The same moment test also constrains the transverse translations. In the diagonal-centered coordinate $t$, write the polar horizontal rows as
$$
x=d_x t+B_x+P_x\cdot v,\qquad z=d_z t+B_z+P_z\cdot v .
$$
The minimum of $x$ over the left diagonal window is obtained at its left or right end according to the sign of $d_x$. Similarly the maximum of $z$ over the right window is obtained at one of its two ends. Consequently
$$
\begin{aligned}
|d_x|\,|A_-|
 &\le \mathbb E_Q\left[
 \left(-B_x+d_xD_0/2-\min(0,d_xc)
       +(d_x((g/2)h_d-qh_d^\perp)-P_x)\cdot v\right)_+
 \right],\\
|d_z|\,|A_+|
 &\le \mathbb E_Q\left[
 \left(B_z-1+d_zD_0/2+\max(0,-d_zc)
       +(d_z((g/2)h_d+qh_d^\perp)+P_z)\cdot v\right)_+
 \right].
\end{aligned}
$$
Along a line, the length with $x<0$ times $|d_x|$ is bounded by the positive depth below zero at the minimizing end. The upper wing uses depth above one. Integrating gives the formulas, which avoid dividing by a small tilt. For zero tilt, positive wing volume still requires a positive expectation of the appropriate depth. These are necessary tests on the same translations that enter the joint-window volume bound.

### Testing the diagonal midpoint at the bridge

When $d_x,d_z>0$, there are additional tail restrictions involving just the polar coordinates of the diagonal midpoint $t=q h_d^\perp\cdot v$ on each material line. Call these coordinates $X_m(v),Z_m(v)$. The body material in the line with $t$ below that midpoint lies in the left diagonal window, and that above it lies in the right. If the windows overlap, this follows by cutting at their common midpoint inside the overlap and retaining the outer walls. If they have a gap, the midpoint is in the gap.

* If $X_m>1$ or $Z_m<0$, one of the two halves is empty by monotonicity of $x,z$ along $t$, so $\ell(v)\le c$.
* If $X_m<0$, all occupied material in the left half is in the lower wing. If $Z_m>1$, all occupied material in the right half is in the upper wing. Either condition gives $\ell(v)\le c+1/k$.
* If both strict inner inequalities hold, a section with length above $c$ needs both wings. Its length is then at most $2/k$ and less than $107/50$ by the paired span cap.

Each midpoint coordinate is affine in $v$ and involves $b_\perp$ and the polar transverse map. The pitch correction separating it from the polar position at $t=0$ has magnitude at most $(33/500)|d_i|$ because $|q|\le.101$ and $\|h_d^\perp\|_1\le1.3$. Thus the three tests can be applied to two affine coordinates at $t=0$ with outward margins. This yields a four-parameter tail test in $(d_x,d_z,B_x,B_z)$ after taking uniform bounds over the marked pitch.

### Connectedness forces simultaneous support slices

For every $\sigma\in[-1/2,1/2]$, a conditional polar bridge has a material point on the plane
$$
t-qh_d^\perp\cdot v=\sigma
$$
which belongs to the core and obeys $2|\sigma|\le D(v)\le2|\sigma|+2c$. The lower and upper wing points have $t\le-.935$ and $t\ge.935$, respectively. Since the center correction has magnitude below $.066$, their values of the affine coordinate $t-qh_d^\perp\cdot v$ bracket the entire interval $[-1/2,1/2]$. Connectedness supplies a material point at each intermediate value.

At such a point, $|y-3|\le k(.935+.066+.5)+|d|/\sqrt2<2$ using $k\le1$ and $|d|\le4\sqrt2/9$. Hence the point lies in the polar core. The diagonal outer walls and its appropriate left or right window give the displayed inequalities on $D(v)$. For each fixed $\sigma$ these are an affine feasibility test on one point in the material square. In particular at $\sigma=0$ some core point must lie in a line where the diagonal windows overlap. Parameter boxes with an empty polygon at any of these levels can be excluded independently of their volume cap.

### Both transverse components must be positive

In the $119/50$ branch with $|p|\le1/10$ and sector limit $2/5$, the first polar bridge must have $k>17/20$. The positive-part moment bounds prove this by comparing both wing masses to the same intercept. If $H^-_{\rm req}$ and $H^+_{\rm req}$ are lower bounds on the two headrooms needed for mass above $1/20$, then
$$
D_0>4/k+H^-_{\rm req}+H^+_{\rm req}.
$$
The usual connectedness argument at the diagonal gives the upper intercept $D_0\le2c+\|h_d\|_1/\kappa_d$. The [tilt verifier](poses/polar_tilt_cap.cpp) compares these formulas on closed rational boxes for $(d_x,d_z)$, the diagonal roll ratio and its signed pitch correction. It covers $7/9\le k\le17/20$ by intersecting with the corresponding squared-norm range. It uses the two negative material-axis sectors from the first polar bisector argument. Each headroom lower bound is obtained by monotone bisection on the outward positive-part average at the two upper absolute coefficient endpoints.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/polar_tilt_cap.cpp -o /tmp/sofa-polar-tilt
/tmp/sofa-polar-tilt
/tmp/sofa-polar-tilt --alternate
```

The independent covers use 16,448 and 16,520 boxes, with maximum depths 21 and 19. Together with the short-fiber test at $k\ge5/6$, this proves that both transverse tilt components are positive at the first polar bridge in the conditional branch.

### Slicing instead at fixed world height

The polar model admits a separate integration in world height. For a fixed $y$ solve $s'=(y-3+d\cdot O^\top v)/k$. Substituting in the horizontal coordinates gives an affine map of $v$ with linear part $S^{-1}O^\top$, since $S+d d^\top/k=S^{-1}$. This makes the transverse part of each height slice a translate of one parallelogram. Its weighted volume element is $dy\,dv/k$.

In these material coordinates the core at any world height has area at most $2\sqrt2-2$. The centered intersection with $Q$ controls all translations by Brunn–Minkowski. For the two horizontal slab rows use the earlier corner-triangle calculation with $S^{-1}$ in place of $S$. Its eigenvalues are $1$ and $1/k$, with $k>17/20$. Its diagonal coefficients $a_i$ are at least one and the off-diagonal absolute value is at most $(1/k-1)/2$. In particular $a_i+|b|<\sqrt2$, so each excluded corner triangle lies in its own quadrant. The two opposite corners for row $i$ exclude at least $(1-1/(\sqrt2 a_i))^2$ of area. Summing gives at least $2(1-1/\sqrt2)^2$ and proves the cap.

At the same world height the two diagonal windows are two affine strips in $v$:
$$
\begin{aligned}
0&\le(y-3)/k-J'+D_0/2+a_-\cdot v\le c,\\
0&\le D_0/2+J'-(y-3)/k+a_+\cdot v\le c.
\end{aligned}
$$
Only the first strip contributes exterior lower wing material, and only the second exterior upper wing material. The central height range permits both strips with the core-area cap above. This gives a height integral with the two common absolute supports and the two wing capacities, involving fewer parameters than the full polar mask.
