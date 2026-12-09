# The inclination at the first upper-elbow height

Let $M\ge3999/1000$, and let a compact connected body of volume at least $237/100$ pass continuously through $K_M$. Put $\ell=\min(M,4)$. At the first pose whose top reaches $1+\ell$, the carried entrance axis has absolute $y$ component strictly greater than $69/80$. The same assertion applies in the reversed passage, using the same material tube axis with its reversed sign.

The compulsory yaw ranges before the corresponding crossings contain all angles from $\pi/4$ through $\pi/3$ at both bends. The bound uses the position of the top support and both transverse walls of the remaining exterior wing.

## Geometry of the crossing

Before this crossing the whole body is in $0\le z\le1$. This remains true at the crossing by continuity. If the body is entirely in $x\ge0$ there, it lies in the intersection of its carried entrance tube and the infinite world middle tube. The square-tube intersection bound gives $V\le1/\sqrt{1-k^2}$ for $k=|w_y|$, where $w$ is the carried longitudinal axis. The stated volume then requires $k>69/80$. [Square-tube bound](README.md)

Otherwise, the body has a point with $x<0$ and hence with $y\le1$. Connectedness gives a point at every height between one and $1+\ell$. These points lie in the middle square tube at the interior heights. Taking a limit at height one gives a core point $p$. A top point $q$ of height $1+\ell$ is also in the core. Both lie in the carried entrance tube. The inclination inequality gives $k\ge(\ell^2-2)/(\ell^2+2)>7776/10000$. [Inclination inequality](WING_SPAN.md#inclination-at-a-bridge)

Orient the carried tube axis toward positive $y$ and put $\eta=\sqrt{1-k^2}$. Use $t=y-1-\ell/2$ and doubled transverse material coordinates $v\in[-1,1]^2$. In horizontal world coordinates the position is

$$
X(t,v)=b+\lambda t+\tfrac12 A v,\qquad
\lambda=\eta n/k,\qquad A=n h^\top/k+n^\perp j^\top .
$$

Here $n$ is the horizontal direction of the tube axis and $h,j$ are the orthogonal material transverse directions for the tilt and its perpendicular. The volume element is $dt\,dv/(4k)$. Reflect and permute the horizontal world coordinates to make $n_x\ge n_z\ge0$ and sign and permute the material square axes to make $h_1\ge h_2\ge0$. The two choices of $j$ are retained. The exterior wing can now occur on either side of either horizontal coordinate. Its other coordinate is in $[0,1]$. [Horizontal section formula](BRIDGE_INCLINATION.md#horizontal-coordinates-and-the-shared-displacement)

Write $a_i=(A_{i1}/2,A_{i2}/2)$ for row $i$ in the doubled coordinates. The existence of core points at $t=\pm\ell/2$ implies

$$
b_i=\tfrac12+\sigma_i R_i,\qquad
R_i=\tfrac12-\tfrac{\ell}{2}\lambda_i+\lVert a_i\rVert_1\ge0,\qquad
-1\le\sigma_i\le1 .
$$

Indeed at $t=-\ell/2$ the greatest possible coordinate must reach zero and at $t=\ell/2$ the least possible one must reach at most one. These two bounds are exactly the asserted interval for $b_i$. The projection onto $n$ of the same chord between heights one and $1+\ell$ also requires $\ell\eta\le h_1+h_2+k(n_x+n_z)$. [Lean offset inequality](ChordHole.lean)

## A convex test on the two support polygons

The two core points have length separation $D\ge D_0$ with

$$
D_0^2=\ell^2+\left[\max\left(0,\frac{\ell\eta-h_1-h_2}{k}\right)\right]^2.
$$

This follows from $k\,n\cdot(q-p)_{\rm horizontal}\ge\ell\eta-h_1-h_2$. On the range $k\le69/80$ use $\eta\ge1/2$ and $h_1+h_2\le\sqrt2$ to obtain $D_0>4$. Also $D\le\sqrt{18}$ because the two horizontal coordinates differ by at most one. The compulsory chord yaw and the padded ellipsoid exclusion apply with $D\ge4$. The same proof covers the range $3999/1000\le M<4$ using the compulsory chord yaw there. [Padded ellipsoid](CHORD_YAW.md) · [Yaw range for the shorter lengths](AXIAL_CHORD.md#scope-and-transfer)

Use the smaller ellipsoid centered at $(p+q)/2$ with its chord axis and semiaxes $a=17D_0/40-1$, $r=3D_0/8-1$, $r$. It stays within the core height range, since $a<1$ and the half-span in height is $\ell/2\ge3999/2000$. Its part inside the two tubes can be subtracted from a volume bound on the same core mask.

For each of the four slab normals, the ellipsoid support length is at most $R=\sqrt{r^2+(a^2-r^2)/D_0^2}$ because both chord endpoints are in that slab of unit width. In a reference sphere of radius $R$ this gives an upper bound $G_R(\delta)$ on the sum of its two cap volumes in units of $\pi/3$, where $\delta=2|s-1/2|$ for the midpoint coordinate $s$ in that slab. Explicitly

$$
G_R(\delta)=f_R((R-\tfrac12+\delta/2)_+)+f_R((R-\tfrac12-\delta/2)_+),
\qquad f_R(d)=d^2(3R-d).
$$

The function $G_R$ is convex nondecreasing on $[0,1]$. Extend it past one by the tangent of slope $3R^2/2$, since $R<1$. This gives a convex nondecreasing bound even on outer approximations whose midpoint coordinates extend past the actual slab. [Cap convexity and scaling](BRIDGE_INCLINATION.md#cutting-the-forbidden-ellipsoid-by-the-four-tube-slabs)

Let $P_-,P_+$ be convex polygon enclosures of the transverse coordinates of the core at $t=-\ell/2$ and $t=\ell/2$. For each fixed admissible orientation and translation, the sum of the four cap bounds is convex in the pair of transverse coordinates of the two support points. This follows by composing the convex nondecreasing $G_R$ with the absolute value of an affine function of the pair. Its maximum is bounded by the largest value over pairs of vertices of $P_-,P_+$. Using that maximum in the cap union bound gives the omitted volume *inside* the core. This uses the actual location of the two section polygons. It also permits independent outward intervals for the coordinates evaluated at a vertex.

## Interval enclosures with the common support offsets

The five interval parameters are $k$, the half-angle tangents of $n,h$, and the two $\sigma_i$. Signed wing choices and the two choices of $j$ are covered separately. If a box makes $R_i$ negative throughout or has no anchor polygon at one of the two levels it can be discarded.

For the outer volume masks, write a single world coordinate in the form

$$
X_i=\frac12+\frac{\sigma_i}{2}+\lambda_i(t-\sigma_i\ell/2)
       +\sum_{j=1}^2(a_{ij}v_j+\sigma_i |a_{ij}|).
$$

To bound $\varepsilon X_i$ below for $\varepsilon=\pm1$, fix $\sigma_i$ at its lower endpoint for $\varepsilon=1$ and its upper endpoint for $\varepsilon=-1$. This uses $R_i\ge0$. With $\sigma_i$ fixed at that value, minimize each of the time and transverse terms over its interval coefficients. The minimum as a function of its coordinate is concave, being an infimum of affine functions. Its secant over the coordinate interval is an affine lower bound. For the time endpoints, choose the shifted time limit that minimizes the signed term, and then choose the corresponding endpoint of the nonnegative speed interval. For the transverse endpoints the piecewise-affine function of the coefficient has its minimum at an endpoint or zero. All these evaluations are rounded down. Thus the affine bounds retain the dependence on $\sigma_i$ from the top and bottom support constraints. [Lean secant inequality](ChordHole.lean)

For the core use both slab walls of both coordinates and $t\in[-3,2]$. For the wing keep both walls of the bounded coordinate and the sign restriction on the open coordinate with $t\in[-3,-3999/2000]$. Every wall is enlarged using the corresponding affine lower bound. At the two anchor levels use the same bounds and eliminate the height by its allowed interval. At the midpoint evaluate the two signed bounds on a pair of anchor vertices to bound $\delta$ from above.

Each outer volume mask is integrated over the doubled transverse square by selecting the active lower and upper affine bounds for $t$. Their comparisons and the nonnegative height condition form one polygon for each pair of active bounds. Parallel or nearly transverse walls can be replaced by their necessary transverse inequalities over the available height interval. The remaining affine bounds are rounded out. The polygon lies in the convex hull of the enclosing grid rectangles of its vertices. Triangulate that hull and integrate the nonnegative part of the affine height by the upper average of its values at the three vertices. This last comparison is Jensen's inequality. The scale and area factors use the doubled transverse coordinates. Equal affine functions occur only once in each envelope.

The core ellipsoid cut is subtracted inside the same core mask whose volume is integrated. The final check uses outward integer operations and $\pi>157/50$.

    c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/first_crossing.cpp -o /tmp/sofa-first-crossing
    /tmp/sofa-first-crossing
    /tmp/sofa-first-crossing --alternate

The two parameter covers on $k\le69/80$ visit 14,022,710 and 15,716,084 boxes and both give $2369999/10^6$. An uncoupled interval calculation on the exact length-four case, using separate offset and row intervals, gives the same value bound. The near-length enclosure adds the outward changes for the full $\ell$ interval $[3999/1000,4]$ at every box. [Integer verifier](poses/first_crossing.cpp)

## The additional compulsory yaws

With the entrance axis given its initial positive sign, the positive sum of its two in-plane components throughout the lower phase fixes the sign of its $y$ component at the crossing, because $|w_y|>69/80>1/\sqrt2$. Hence the sine of its projected yaw there exceeds $69/80$. The sine of $2\arctan(4/7)$ is $56/65<69/80$. The lower projected yaw starts at zero. In the reversed passage the starting yaw is below $\pi/4$ by the terminal square-tube bound and the positive longitudinal sign. The same inclination estimate is available using the original material tube, because the estimate uses only the fact that it contains the body and the forbidden chord exclusion. Continuity therefore gives the entire added yaw interval at both ends. [Longitudinal sign](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns)

## An additional cut from the deep part of the remaining wing

In a crossing pose whose wing opens toward decreasing $x$, suppose the top support $q$ has $x(q)\ge3/4$. Let $a=(27/20,2,0)$. Take the subset $U$ of the carried material tube with

$$
-27/20\le x\le-9/10,\qquad 0\le y\le19/100,\qquad 0\le z\le1
$$

such that its translate by $a$ is also in that tube. The untranslated region is inside the lower wing mask. The translated region is in the core. At least $|U|$ must be missing from these two regions in total.

Indeed for any $p\in B\cap U$, the chord $q-p$ has $x$ component between $33/20$ and $47/20$, $y$ component at least $4809/1000$, and absolute $z$ component at most one. Its length exceeds $127/25$. The distance from $p+a$ to its midpoint is at most

$$
\sqrt{(21/40)^2+(1/2)^2+(1/2)^2}<9/10.
$$

The forbidden midpoint ball has radius $3|q-p|/8-1>9/10$, so $p+a$ is absent. The missing wing material in $U$ and the translated missing core material cover $U$ when pulled back to the same coordinates. The volume lower bound follows by translation invariance.

This loss is disjoint from the earlier core ellipsoid cut. Its core portion has $y\le219/100$, while the earlier ellipsoid is centered at height $1+\ell/2\ge5999/2000$ with greatest semiaxis below $161/200$. Its lowest height exceeds $219/100$. The extra volume can therefore be subtracted from the already cut mask. The position and size conditions are rational comparisons checked in [ChordHole.lean](ChordHole.lean).

### A translated wing cut with a shallower upper anchor

If $x(q)\ge13/20$, use translation $a=(5/4,2,0)$ and source bounds $-5/4\le x\le-4/5$, $0\le y\le19/100$, $0\le z\le1$. Keep the part that also lies in the carried tube after this translation. Every point $p$ in that source region and in the body has chord length $|q-p|>251/50$, using height separation $4809/1000$ and horizontal separation $29/20$. The difference from the chord midpoint to $p+a$ has components of absolute size at most $21/40,1/2,1/2$. The squared sum is less than $(3(251/50)/8-1)^2$, so the translated point is forbidden by the chord ellipsoid. This gives the same translate-and-count lower bound on missing volume using the new source region. Both target regions have $y\le219/100$. Use the larger of the two translated losses when combining with the central cut and disjoint end bands. [Chord ellipsoid](AXIAL_CHORD.md#a-larger-forbidden-ellipsoid) · [Squared comparisons in Lean](ChordHole.lean)

At the $23/10$ sixty-degree trial, the earlier comparisons leave a box with upper cap $2312874/10^6$. In the order of the five parameters $(k,n_t,h_t,\sigma_x,\sigma_z)$ its intervals, scaled by $10^6$, are

$$
[866022,866026],\ [198,202],\ [246361,246364],\
[-999993,-999989],\ [35960,35964].
$$

The open wall is the negative $x$ wall and the transverse frame has the positive sign. The new translated cut reduces the cap on this entire box to $2253492/10^6$. [Integer checker](poses/first_crossing.cpp)

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/first_crossing.cpp -o /tmp/sofa-first-crossing
/tmp/sofa-first-crossing --second-wing-example
~~~

At a simultaneous-wing pose the reversal $(x,y,z)\mapsto(1-z,M+2-y,1-x)$ gives the translated cut in the upper wing using the lower anchor. In world coordinates the translation is downward by two and toward the middle tube along the upper opening coordinate. Its target has height between $M-19/100$ and $M$, hence at least $3809/1000$ for the covered lengths. This is disjoint in volume from the clipped central profile and from the lower translated targets. The two deep-wing losses can therefore be added.

The reflected end-band comparison can be restricted to the upper part beyond height $M$ by using the lower comparison through height two in the reversed coordinates. Its shallow upper source has depth at most $2/5$ past its opening wall. The deep upper source has depth at least $4/5$, so their source regions are disjoint. The verifier compares the four valid combinations of deep-wing losses with the appropriate disjoint end bands and uses their maximum. [End-band depth choices](END_BANDS.md#the-two-off-center-height-bands-at-a-crossing-or-bridge)

### Compulsory yaw through $\pi/3$

Whenever a crossing pose has projected yaw at most $\pi/3$, its longitudinal $x$ component is positive, so the wing opens toward decreasing $x$ in the normalized axis order. If $n_o$ is that component of the horizontal direction $n$, then $k^2\le3(1-k^2)n_o^2$. Thus the remaining range is $69/80<k\le\sqrt3/2$. The same core and wing masks are used, with the angular inequality as an interval test. In this range the extra cut can be used when the $3/4$ lower bound for $x(q)$ holds on the entire upper support polygon.

To lower-bound the volume of $U$, use inward affine inequalities for its world coordinate ranges. A lower affine bound for $X$ supplies a sufficient condition for $X\ge c$ and a lower bound for $-X$ supplies one for $X\le c$. Use $t\in[-29995/10000,-281/100]$ to fit the height range at all $\ell$. For the translated point to stay in the carried tube, its doubled transverse coordinates must remain in $[-1,1]^2$. Their increment is

$$
2\left[h\bigl(k\,n\cdot a_{\rm horizontal}-\eta a_y\bigr)
       +j\bigl(n^\perp\cdot a_{\rm horizontal}\bigr)\right].
$$

Use its outward coordinate intervals to give sufficient transverse inequalities for $U$. The resulting inner polytope is sliced by its lower and upper affine heights. Before putting each resulting polygon on the grid, move each boundary inward by the maximum rounding displacement in its linear form. The convex hull of the rounded vertex rectangles then stays inside the original polygon. Integrating affine height over its triangles with downward arithmetic gives a lower bound on $|U|$.

    /tmp/sofa-first-crossing --sixty-degrees
    /tmp/sofa-first-crossing --sixty-degrees --alternate

On the remaining yaw-restricted range above $69/80$, the two covers visit 27,698,962 and 30,700,304 boxes and both give $2369999/10^6$. Combining this with the first cover excludes yaw at most $\pi/3$ when the volume is at least $237/100$. When no exterior wing is present, the square-tube bound gives $k>\sqrt3/2$ directly. Thus $\pi/3$ is attained continuously in each compulsory yaw range. The angle and incoming-window calculations use this with the option `--first-crossing` in [joint_turns.py](poses/joint_turns.py), rounding the sine $\sqrt3/2$ down to $866025/10^6$.

### Tightening the horizontal angle domain before the volume comparison

For $k\ge69/80$, the yaw constraint implies $n_o^2\ge4761/4917$. The smaller of the two horizontal components cannot be the open component, since its square is at most $1/2$. In the ordered horizontal coordinates $n_o=\cos(2\arctan n_t)$. In particular $n_t<9/100$, using $(9919/10081)^2<4761/4917$.

The optional tightening applies the necessary yaw inequality to each closed box before computing its volumes. With scale $S$, lower endpoint $K$ for $k$, and a candidate integer angle endpoint $T$, it tests

$$
K^2(S^2+T^2)^2\le 3(S^2-K^2)(S^2-T^2)^2.
$$

The condition weakens as $k$ decreases and tightens as the half-angle tangent increases. If it fails at the lower angle endpoint, the whole box is excluded. Otherwise it also gives an upper bound on $k^2$ at that lower angle endpoint, which is rounded outwards using an integer square root. Binary search for the first failing angle grid value and keep it as the rounded upper endpoint. These operations remove only parameters excluded by the compulsory yaw condition. [Integer checker](poses/first_crossing.cpp)

## Lower threshold for the inclination test

The two support points also constrain every ray from either of them. The resulting missing volumes near the top and bottom of the middle tube can be charged disjointly from the central ellipsoid. Including these cuts yields $|w_y|>69/80$ at the first crossing at both ends for volume at least $117/50$, throughout the same length range. The outgoing yaw and the corresponding incoming-window bound can therefore be used with this lower volume hypothesis. [Ray proof and exact replay](END_BANDS.md#exact-replay)

### The larger ellipsoid lowers the volume hypothesis to $233/100$

The [inverse disk test](AXIAL_CHORD.md#eliminating-the-yaw-from-the-disk-test) gives a larger closed ellipsoid for the chord of the two support points. If the certified lower bound on its length is $D_0\ge3999/1000$, use axial and radial semiaxes $A=3D_0/16+\delta$ and $R=D_0/8+\delta$ with $\delta=1000D_0/3999-1$. The four slab support estimates use the same anchor polygons and the same proof as above, with these semiaxes.

To keep the enlarged ellipsoid disjoint from both end-band losses and the deep-wing cut, use only its points within world height distance $809/1000$ of its center. The center height lies in $[5999/2000,3]$, so the retained part lies in $[4381/2000,3809/1000]$. Its height support is at most $A$. Mapping a uniform ellipsoid to a uniform ball gives an additional upper bound on the fraction of its volume removed by the two height cuts,

$$
\frac{2 f_A((A-809/1000)_+)}{4 A^3}.
$$

This is added to the other outward cap fractions before bounding the central missing volume. The code takes the larger of the old and the enlarged-ellipsoid deficit bounds. Both deficits are measured in the same core mask, and either can be combined with the disjoint end-band losses.

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/first_crossing.cpp -o /tmp/sofa-first-crossing
/tmp/sofa-first-crossing --end-bands --larger-ellipsoid --target 2330000
/tmp/sofa-first-crossing --end-bands --larger-ellipsoid --target 2330000 --alternate
~~~

The two covers visit 5,519,740 and 6,341,048 boxes and both cap the volume at $2329999/10^6$ for $|w_y|\le69/80$ with a remaining lower wing. Without that wing the two-square-tube cap is below $233/100$ at the same inclination. Thus $|w_y|>69/80$ at both first crossings for volume at least $233/100$ and all $M\ge3999/1000$. The same intermediate-value argument gives the compulsory yaw sine used in the section comparisons. This is a first-crossing statement.

For $3999/1000\le M\le4$ the same central ellipsoid also applies in the closure of simultaneous-wing poses. Both anchors remain available by compactness. Integrate the core and both exterior regions with the same disjoint losses. With $|w_y|\le171/200$, two covers of the bridge mask visit 2,652,676 and 3,133,336 boxes and both give a cap of $2329999/10^6$. Thus a body of volume at least $233/100$ has $|w_y|>171/200$ in this entire closed pose set.

~~~sh
/tmp/sofa-first-crossing --bridge --end-bands --larger-ellipsoid --target 2330000 --max-inclination 855000
/tmp/sofa-first-crossing --bridge --end-bands --larger-ellipsoid --target 2330000 --max-inclination 855000 --alternate
~~~

### The supplementary range through $\pi/3$

The yaw-restricted cover with the same end bands extends the compulsory interval through $\pi/3$ to volume at least $59/25=2.36$. It covers the remaining range above $69/80$ in 40,552,474 and 44,836,028 boxes on the two partitions. Both caps are $2359999/10^6$. If there is no lower wing, yaw at most $\pi/3$ gives $k\le\sqrt3/2$ and the tube cap is at most two. The signed-axis and intermediate-value arguments supply the compulsory yaw range in both directions.

    /tmp/sofa-first-crossing --end-bands --sixty-degrees --target 2360000
    /tmp/sofa-first-crossing --end-bands --sixty-degrees --target 2360000 --alternate

With the larger ellipsoid, the two yaw-restricted covers at volume $233/100$ visit 81,874,272 and 89,763,284 boxes. Both give cap $2329999/10^6$ on the range $69/80\le|w_y|\le\sqrt3/2$ where the projected yaw has yet to reach $\pi/3$. Combine this with the first-crossing enclosure up to $69/80$ at the same trial volume. The path must now reach $\pi/3$ at both ends. The optional explicit sine $866025/10^6$ uses this stronger input in the slab comparisons.

~~~sh
/tmp/sofa-first-crossing --end-bands --larger-ellipsoid --sixty-degrees --target 2330000
/tmp/sofa-first-crossing --end-bands --larger-ellipsoid --sixty-degrees --target 2330000 --alternate
~~~

At volume at least $236/125=1.888$, the support-polygon argument gives $|w_y|>83/100$ at both first crossings. The exact primary cover on the smaller inclination interval uses 444,209,762 boxes and gives cap $1887999/10^6$. The independent partition with end bands gives the same cap using 2,963,790 boxes. In the no-wing branch the two-tube bound at $|w_y|\le83/100$ is below $236/125$. The new sine $83/100$ is therefore available close to the achieved lower volume, throughout the same range of lengths.

    /tmp/sofa-first-crossing --target 1888000 --max-inclination 830000
    /tmp/sofa-first-crossing --end-bands --target 1888000 --max-inclination 830000 --alternate

### Integrating the full chord profile in a common core

There is a convex vertex test for retaining more of the [radial exclusion profile](AXIAL_CHORD.md#the-interval-at-a-fixed-transverse-radius) inside the same core. Take two actual anchors $p,q$ and write $c(t)=(1-t)p+tq$ and $D=|p-q|$. On a closed fraction interval $I=[a,b]$, certify a perpendicular disk of radius $R$ at every $c(t)$ using the radial profile. Suppose these centers lie in each half-space of the core mask under consideration. For a wall with inward signed distance $f(c(t))\ge0$, the area outside that wall is at most

$$
A_R(f(c(t))),\qquad
A_R(d)=2\int_{d}^{R}\sqrt{R^2-u^2}\,du\quad(0\le d<R),
$$

with $A_R(d)=0$ for $d\ge R$. Indeed the projection of the unit wall normal into the disk plane has norm at most one. Replacing that norm by one enlarges the possible cap. Continuous extension by the tangent at $d=0$ gives a convex decreasing upper bound for arguments below zero as well. This is useful with outward anchor polygons.

Because $A_R$ is convex on the nonnegative half-line, its integral along $c(t)$ is at most $(b-a)[A_R(f(c(a)))+A_R(f(c(b)))]/2$. Sum over the walls and subtract from $(b-a)\pi R^2$. For several disjoint fraction intervals, perform all these subtractions before taking the positive part and multiplying by a lower bound on $D$. The sum of all endpoint cap bounds is convex in the two anchors, so a single maximum over pairs of vertices of their outward polygons bounds that total. This retains the same anchors in every axial interval. For end-band accounting one can include the two limiting height walls on fraction intervals whose centers are in the retained height band. A uniform upper bound on the norm of the height normal projected to the chord plane can be used in place of one for those two caps.

For exact outward cap arithmetic, partition $[d,R]$ and apply the midpoint bound for the concave integrand $\sqrt{R^2-u^2}$ on each subinterval. Rational endpoints and upward integer square roots suffice. This bounds the clipped volume of the full profile without charging any chord void outside the same comparison mask.

The profile option of the integer verifier uses 64 fraction intervals on either side of the chord midpoint, with endpoints at multiples of $1/320$ from that midpoint through $1/5$. The inward reference radius for each interval is checked at its farther end using the inverse disk inequality at $D_*=3999/1000$. The interval theorem gives the same disk at every closer axial station. For a diameter lower bound $D_0$ multiply the reference radius by $D_0/D_*$ and add $D_0/D_*-1$ by the same strict-margin argument as for the ellipsoid. The cap table uses 512 midpoint integrals of the unit semicircle, rounded outwards. All disk centers are within the retained height band. The projection of the height normal onto a chord plane has length at most $\sqrt{2}/D_0<9/25$, since the two anchors lie in the same horizontal unit square.

For example, when the two square tubes coincide and the anchor chord is vertical through their centers at length $3999/1000$, the clipped profile gives missing volume at least $807762/10^6$. The clipping uses the height band of half-length $809/1000$ around the midpoint. The same routine applies to the outward support polygons instead of fixed anchors and retains the maximum total cap loss over the vertex pairs. [Integer profile calculation](poses/first_crossing.cpp)

~~~sh
python3 results/orourke-3d-sofa/upper/poses/chord_ellipsoid.py --profile-radii
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/first_crossing.cpp -o /tmp/sofa-first-crossing
/tmp/sofa-first-crossing --profile-example
~~~

### The first-crossing sine at volume $23/10$

The larger ellipsoid and full clipped profile, combined with the end-band estimates, give $|w_y|>69/80$ at the first crossings for every volume at least $23/10$ and clear length at least $3999/1000$. In the branch with a remaining lower wing, the primary and alternate profile covers visit 8,938,974 and 10,190,918 boxes. The ellipsoid and end-band comparisons alone give a third cover with 9,340,816 boxes. All three cap the volume at $2299999/10^6$ for $|w_y|\le69/80$. The two-tube intersection gives the same inclination conclusion when the lower wing is absent. The continuity argument then supplies the two compulsory yaw ranges with sine $69/80$ at this lower volume hypothesis.

~~~sh
/tmp/sofa-first-crossing --end-bands --larger-ellipsoid --radial-profile --target 2300000
/tmp/sofa-first-crossing --end-bands --larger-ellipsoid --radial-profile --target 2300000 --alternate
/tmp/sofa-first-crossing --end-bands --larger-ellipsoid --target 2300000
~~~

With the translated cut for the shallower anchor, the sixty-degree cover at $23/10$ visits 12,891,260 boxes and gives the same cap $2299999/10^6$. Together with the first-crossing enclosures up to $69/80$ this forces yaw through $\pi/3$ at both ends for volumes at least $23/10$ and clear lengths at least $3999/1000$.

~~~sh
/tmp/sofa-first-crossing --sixty-degrees --end-bands --larger-ellipsoid --radial-profile \
  --second-wing-cut --target 2300000
~~~

On the closed simultaneous-wing set for $3999/1000\le M\le4$, the profile calculations at volume $23/10$ exclude $|w_y|\le17/20$ in 1,722,968 and 2,013,564 boxes. With both translated wing cuts, the additional inclination band $[17/20,43/50]$ is excluded in 7,416,054 and 8,606,696 boxes. All four covers give cap $2299999/10^6$. Thus $|w_y|>43/50$ throughout the closed simultaneous-wing set at volume at least $23/10$.

~~~sh
/tmp/sofa-first-crossing --bridge --end-bands --larger-ellipsoid --radial-profile --target 2300000 --max-inclination 850000
/tmp/sofa-first-crossing --bridge --end-bands --larger-ellipsoid --radial-profile --target 2300000 --max-inclination 850000 --alternate
/tmp/sofa-first-crossing --bridge --end-bands --larger-ellipsoid --radial-profile --second-wing-cut \
  --target 2300000 --min-inclination 850000 --max-inclination 860000
/tmp/sofa-first-crossing --bridge --end-bands --larger-ellipsoid --radial-profile --second-wing-cut \
  --target 2300000 --min-inclination 850000 --max-inclination 860000 --alternate
~~~

## First loss of the perpendicular slab

There is another compulsory pose that records a wall contact. Normalize the lower transverse translation by putting the minimum $z$ coordinate at zero throughout the path. This translation is continuous and preserves feasibility. Extend the terminal slide if necessary. At the exit the $z$ width exceeds one when $V>1$, since the other two widths are at most one. Thus there is a first boundary of the times when the $z$ width is greater than one. At that boundary the width is one and the body still lies in the lower elbow. Taking a sequence of first protruding points at times tending to the boundary gives an actual support with $z=1$ and $y\ge M+1$. The same construction works in the reversed corridor. [Translation normalization](../extremal/ORIENTATIONS.md#removing-the-translations)

If a lower wing remains at the boundary, it persists at the nearby times with $z$ width greater than one. The boundary is therefore in the closure of the simultaneous-wing times and inherits any inclination bound for that closure. If no lower wing remains, the body is in both transverse world slabs there and $|w_y|\ge\sqrt{1-V^{-2}}$ by the tube intersection estimate. Thus a bridge inclination bound can force new compulsory yaws directly up to this boundary, while the body still lies in the one-elbow volume mask. [Bridge inclination](END_BANDS.md#exact-replay) · [Tube intersection](README.md#the-critical-pose)

At this pose the top height $H$ may exceed $M+1$. If a lower-wing point remains, there are anchors at height one and at the actual top $H$. For $H\ge4999/1000$ the two ray cuts are disjoint from the central ellipsoid whenever the chord supplies that ellipsoid. Use source heights $y\le17/16$ and $y\ge H-1/16$, and measure the missing volumes at $y\le35/16$ and $y\ge H-19/16$, respectively. For both applications of the ray estimate the source distance is $H-17/16$ and the loss distance is $H-35/16$. [Ray estimate](END_BANDS.md#a-closed-estimate-inside-a-convex-mask)

Write $e=H-1$ and $G(e)=e/2-(17/40)\sqrt{e^2+2}$. The ellipsoid has greatest semiaxis at most $(17/40)\sqrt{e^2+2}-1$, and is therefore confined between heights $2+G(e)$ and $e-G(e)$. For $0\le a\le b$, the difference $\sqrt{b^2+2}-\sqrt{a^2+2}$ is at most $b-a$, by factoring the difference of squares. So $G$ increases, and $G(3999/1000)>3/16$ by squaring positive quantities. This puts the ellipsoid strictly between the two loss bands at every allowed top height. A joint mask can keep the top height and the separate wall support as constraints on the same body. [Top-height comparisons in Lean](ChordHole.lean)

The contraction of the shallow lower wing also works at variable $H$. Set $d=H-17/16$ and $a=1-(9/8)/d$. The chord criterion holds at fraction $a$ for every source point at height at most $17/16$. The image has greatest height $H-a(H-17/16)=35/16$ and least height at least $(1-a)H>9/8>17/16$. If the upper support is at distance at least $\delta$ from the open wall inside the square, allow a shallow source depth $(1-a)\delta/a$ at heights at most one. This gives the same disjoint source and target comparison with volume factor $a^3$.

The compulsory wall support itself can serve as an upper anchor at its own height $H'\in[M+1,H]$. Its midpoint ellipsoid with the height-one point stays above the fixed lower loss band and below the upper loss band measured from $H$, since the upper endpoint of the ellipsoid bound increases with the upper anchor height. The same shallow comparison uses $H'$ in place of $H$. If the wall support has inward depth at least $3/4$ from the open lower-wing wall, the deep-wing translation works as well for $H'\le6$.

For the last assertion write $Y$ for the two source endpoint heights' difference, so $4809/1000\le Y\le6$. The horizontal chord separation is at least $33/20$, and $\sqrt{Y^2+(33/20)^2}>Y+11/50$ since $12(11/50)+(11/50)^2<(33/20)^2$. The squared distance from the proposed translated source to the chord midpoint is bounded by $(21/40)^2+1/4+(Y/2-2)^2$. Subtract this from $((3/8)(Y+11/50)-1)^2$. The resulting concave quadratic is positive at both endpoints, where its values are $6113873/64000000$ and $39989/160000$. The translated source is therefore still inside the forbidden ball. The world height of its image is in $[2,219/100]$, so the same disjoint count applies.

## A chord between the actual height extrema

The actual bottom can serve as the lower end of the forbidden chord. This gives a quantitative exclusion for a closed neighborhood of crossing orientations and placements. At the first top height $H=1+\min(M,4)$ for $M\ge3999/1000$, express the horizontal world coordinates $X,Z$ of the carried entrance tube in terms of world height $y$ and transverse material coordinates $(u,v)\in[-1/2,1/2]^2$. Suppose $|k-493/565|\le1/1000$, where $k=|w_y|$, and assume on the whole block $0\le y\le5$ that
$$
\begin{aligned}
\left|X-\left(\frac{91}{250}+\frac{276}{493}(y-3)+\frac{565}{493\cdot205}(187u+84v)\right)\right|&\le1/1000,\\
\left|Z-\left(\frac12+\frac{-84u+187v}{205}\right)\right|&\le1/1000.
\end{aligned}
$$
Every passing body in this range has volume below $23/10$. The nominal projected yaw has sine $493/565$, above $\sqrt3/2$. This is a local exclusion at a later yaw.

If the bottom height $m$ is above one, the body lies in both square tubes and the two-tube bound gives $V\le1/\sqrt{1-k^2}<23/10$. Otherwise compactness supplies actual material points at $m$ and $H$. They have chord length $D\ge H-m\ge3999/1000$. A putative volume at least $23/10$ also gives $D<567/100$ by the earlier diameter exclusion. The endpoints are on their actual height planes, including when the lower one lies deep in the entrance wing. The [stronger ellipsoid](AXIAL_CHORD.md#stronger-radii-at-chord-length-at-least-49) applies whenever $D\ge49/10$. The original padded ellipsoid covers the other distances.

There is an independent lower bound on $D$ from the entrance tube. Write the carried axis as $(\eta n,k)$ with $\eta=\sqrt{1-k^2}$ and horizontal unit vector $n$. The perpendicular unit vector $(k n,-\eta)$ has width at most $\sqrt2$ on the entrance square tube. If $d_h$ is the horizontal displacement from bottom to top, it follows that $k n\cdot d_h\ge\eta(H-m)-\sqrt2$. Thus
$$
D^2\ge (H-m)^2+\left[\frac{\eta(H-m)-\sqrt2}{k}\right]_+^2.
$$
For $k\le876/1000$ and $m\le1/5$ this already gives $D>49/10$ from $\eta>482/1000$, $\sqrt2<1415/1000$ and $H-m\ge4799/1000$. The checker uses this lower bound along with the one from the coordinate intervals. [Exact arithmetic in Lean](ChordHole.lean)

The checker partitions the two transverse coordinates of each endpoint and $m\in[0,1]$. The upper height ranges over $[4999/1000,5]$. An interval box gives an enclosure for their world midpoint $C$ and chord vector $d$, an upper bound $D_+^2$ on chord length squared, and inward bounds $A,R$ for the axial and transverse semiaxes. For a material cell, take $U$ to bound $|X-C|^2$ from above and $J$ to bound $|d\cdot(X-C)|$ from below. The whole cell is forbidden whenever
$$
(U-R^2)A^2 D_+^2\le (A^2-R^2)J^2 .
$$
This implies the ellipsoid inequality $|X-C|^2/R^2-(1/R^2-1/A^2)|d\cdot(X-C)|^2/D^2\le1$. The checker can apply the same bound to every vertex of the cell's world enclosure. For each fixed admissible chord the ellipsoid expression is convex, so all its vertices suffice.

The Cartesian cells are first clipped in parameter space by necessary one-coordinate consequences of the walls. In the nominal transverse row $Z_0=1/2-(84/205)u+(187/205)v$, use the expanded inequalities $-1/1000\le Z_0\le1+1/1000$ to bound each material coordinate over the other one's interval. In the nominal $X$ row, the coefficient of $y$ is positive. Using the other coordinates' intervals gives a height upper bound from $X\le1$ and, above height one, a lower bound from $X\ge0$. Clip additionally at the admissible bottom and top heights. Thus each remaining rectangle contributes at most its clipped parameter volume times $1/(493/565-1/1000)$. This is the upper Jacobian for world volume. Cells ruled out by the corridor or by the common ellipsoid contribute zero. At height one the boundary itself has volume zero.

The two outward covers give caps $229977/10^5$ and $229992/10^5$. They cover the full bottom-height and endpoint ranges, including all coordinates satisfying the stated uniform errors. For long chords the vertex tests can use either the ellipsoid or the [convex forbidden profile](AXIAL_CHORD.md#a-convex-forbidden-profile-with-positive-end-radii). The geometric exclusion comes from the mandatory yaw of the actual chord through the continuous passage. [Exact checker](poses/crossing_height_chord.cpp) · [Lean scalar bounds](ChordHole.lean)

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/crossing_height_chord.cpp -o /tmp/sofa-crossing-height-chord
/tmp/sofa-crossing-height-chord
/tmp/sofa-crossing-height-chord --alternate
lake env lean results/orourke-3d-sofa/upper/ChordHole.lean
~~~

A second neighborhood uses $874/1000\le k\le876/1000$ and uniform error $3/125$ in each horizontal coordinate relative to
$$
X_0=\frac{599}{1250}+\frac{553283}{10^6}(y-3)+\frac8{7\cdot9137}(9088u+945v),
\qquad Z_0=\frac{487}{1000}+\frac{-945u+9088v}{9137}.
$$
The same proof covers every bottom height and all placements in this neighborhood. The two covers give $229992/10^5$ and $229998/10^5$. The nominal longitudinal inclination is $7/8$. These checks can be combined with the earlier local neighborhood when testing a larger compulsory yaw range.

~~~sh
/tmp/sofa-crossing-height-chord --seven-eighths
/tmp/sofa-crossing-height-chord --seven-eighths --alternate
~~~

### Keeping the height-one support in affine coordinate bounds

For one of the horizontal rows, retain its measured speeds $a,b,\lambda$ and let $h=\min(M,4)/2$. Its offset parameter $\sigma\in[-1,1]$ has radius $R=1/2-h\lambda+(|a|+|b|)/2\ge0$ from the two clear support heights. The same row can be written as
$$
\frac12+\sigma R+\lambda(y-1-h)+au+bv
=\lambda(y-1)+a(u-u_0)+b(v-v_0)+(1+\sigma)R,
$$
where $a u_0=|a|/2$, $b v_0=|b|/2$. Thus the reference corner of the material square at height one has offset $(1+\sigma)R$. The lower outer offset $\sigma=-1$ makes it zero independently of the speeds. On a parameter interval near that lower offset, the same identity retains a small nonnegative offset and keeps the dependence on the row speeds in the shifted coordinates.

When comparing any two points in the same pose, the common offset cancels. Thus a displacement in the same row is $\lambda\Delta y+a\Delta u+b\Delta v$. For the bottom-to-top chord this gives an additional exact interval for its world components. For a displacement from its material midpoint it also removes the offset from the radial and axial estimates. The two comparisons use the same coefficients across the whole height block. [Affine identities in Lean](ChordHole.lean)
