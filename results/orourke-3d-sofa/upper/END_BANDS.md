# Missing volume measured on rays from a compulsory support

Let $B$ be a compact connected body passing through $K_M$ for $M\ge3999/1000$. For a chord of length $D>3$ with endpoints in $B$, the material point at fraction $t$ on that chord is absent when $t(1-t)>1/(D+1)$. The yaw giving the exclusion can depend on the chord and the fraction. It is compulsory during the given continuous passage. [Axial chord exclusion and range of lengths](AXIAL_CHORD.md#the-exact-axial-interval-from-1)

## An anchored ray

Fix a point $q\in B$ as an origin. For a reference height coordinate $y$ and a ray that goes downward from $q$, use $r=y(q)-y$ on that ray. Its Euclidean length element is a fixed multiple of $dr$. If $d$ is the last depth of the body on the ray and $d\ge39/10$, then

$$
(9/8,\,d-9/8)\cap\{r:q+r(a,-1,b)\in B\}=\varnothing .
$$

Indeed the two distances from the ends of the interval correspond to chord fractions $9/(8d)$ and $1-9/(8d)$. For either fraction the product $t(1-t)$ exceeds $1/(d+1)$. After clearing positive denominators, the inequality is $8d^2-9d-81>0$. This polynomial is positive at $39/10$ and increasing thereafter. The Euclidean chord length is at least $d$, and $t(1-t)$ is at least the same product at all intervening fractions. The same argument applies on rays directed upward, using $r=y-y(q)$.

More generally, suppose a bounded closed mask $W$ contains $B$. For a fixed downward ray let $I$ be its set of depths in $W$ and let $d\in I$ be the farthest depth of $B$ on that ray. These depths include zero. In the variable $r$, the possible material is contained in

$$
I\cap\bigl([0,a]\cup[d-a,d]\bigr),\qquad
a=\frac d2\left(1-\sqrt{\frac{D-3}{D+1}}\right),\qquad D=d\sqrt{1+a_1^2+a_2^2},
$$

where $(a_1,-1,a_2)$ is the ray direction and the formula applies for $D>3$. For $D\le3$, use $I\cap[0,d]$. For a given $d$ these sets are exact for the axial exclusion from all collinear subchords, with both endpoints retained. In Euclidean length the allowed end length $D(1-\sqrt{(D-3)/(D+1)})/2$ is decreasing for $D>3$. Thus any shorter active chord starts its forbidden interval at or after the left end interval, and ends it at or before the right end interval. Removing some of the allowed points by intersecting with $I$ preserves this property.

For fixed poses and a specified support $q$, take $W$ to be the intersection of the absolute masks of the two turns, expressed in one material frame. Intersecting its half-spaces and disjunctions with a ray computes $I$ as a finite union of intervals. Integrating $r^2,dr$ on the displayed allowed intervals and maximizing over $d\in I$ gives an upper cap for that ray. For fixed ray parameters this is a one-variable semialgebraic optimization. The interval limits are polynomial or algebraic functions of $d$, and each piece contributes a difference of cubes divided by three. The Jacobian of $(r,a_1,a_2)\mapsto q+r(a_1,-1,a_2)$ is $r^2$. This retains the origins and endpoints of the line windows across both bends. The remaining geometric optimization couples distinct rays and searches over the compulsory poses and the support.

### Exact capacity for a full radial interval

If the ray meets the mask in a full interval of Euclidean length $L$, its weighted capacity for the axial tests has a closed formula. Use unit-length ray directions and the Euclidean coordinate $s$. For $D>3$, the integral of $s^2$ over the two end intervals for the last occupied distance $D$ is

$$
F(D)=\frac{D^3}{3}\left(1-\frac{D}{D+1}\sqrt{\frac{D-3}{D+1}}\right).
$$

Indeed the sum and product of the two missing-interval endpoints are $D$ and $D^2/(D+1)$. Factoring the difference of their cubes gives the formula. For a ray with $L\le3$ the capacity is $L^3/3$. For $L>3$ it is $\max(9,F(L))$.

To prove the maximum formula set $z=\sqrt{(D-3)/(D+1)}$. Then

$$
F(D)=\frac{(3+z^2)^3(z^2+z+4)}{12(1-z)^2(1+z)^3}.
$$

The derivative of its logarithm as a function of $z$ is the sum of $6z/(3+z^2)$, $(2z+1)/(z^2+z+4)$ and $(5z-1)/(1-z^2)$. Each is increasing for $0\le z<1$, as follows by differentiation of the rational terms. The sum starts at $-3/4$ and tends to positive infinity. Thus there is one minimum and the maximum on the closed interval from $D=3$ to $D=L$ is at an endpoint. Both candidate capacities are attained as radial sets obeying all collinear exclusion tests. The choice $D=3$ fills its interval and the choice $D=L$ fills the two permitted end intervals. Compatibility between distinct rays remains a separate condition of the full passage problem.

In particular for $L\ge4$ the deficit is at least $4/(5\sqrt5)$ of the full weighted capacity $L^3/3$. The two ratios $27/L^3$ and $3F(L)/L^3$ are decreasing on $[4,\infty)$, and the latter is the larger at four. This bound can be integrated over the directions with reach at least four in any star-shaped mask about a material point.

### Combining anchors in the common material mask

Let $q_1,\ldots,q_m$ be actual points of $B$ obtained as supports in either turn, with every pose and anchor pulled back to one material frame. Let $W$ be any bounded measurable outer mask containing $B$. Take measurable weights $f_i\ge0$ on $W$ with $\sum_i f_i\le1$. For anchor $q_i$ and unit ray direction $u$, let $U_i(u)$ be a measurable upper bound on the maximum of

$$
\int_{I_i(u)\cap([0,a(D)]\cup[D-a(D),D])}
      f_i(q_i+s u)s^2\,ds
$$

over last depths $D\in I_i(u)$, where $I_i(u)=\{s\ge0:q_i+s u\in W\}$ and $a(D)$ is the axial end length. At depths $D\le3$ use the whole interval $[0,D]$. This yields a joint missing-volume bound

$$
|W\setminus B|\ \ge\ \sum_i\left[\int_W f_i(p)\,dp-\int_{\mathbb S^2}U_i(u)\,du\right]_+.
$$

The weighted measure of the material is at most the integral of its ray capacities. Subtracting from the weighted mask measure gives each term before the positive part. That weighted missing measure is itself nonnegative, and summing it over all anchors counts each material point at most once. For rational polytopal masks and weights polynomial on a finite polytopal partition, the inner integrals and the optimization over $D$ are semialgebraic on each ray. This permits the two elbow masks and both anchors to enter one upper bound even when their forbidden regions overlap.

### Rational enclosures of complete angular integrals

For a bounded polytopal mask use the six faces of the unit cube as ray charts about an anchor $q$. Choose the component of largest absolute value of the displacement from $q$. The chart direction $\omega$ has that component equal to $+1$ or $-1$, and its other two components in $[-1,1]$. Ties have three-dimensional measure zero. For $q+r\omega$ with $r\ge0$, the chart Jacobian is $r^2$. The Euclidean chord length to the anchor is $r|\omega|$.

On a rational box of directions and a rational box of possible anchors, an affine wall $\ell(q+r\omega)\ge0$ is enclosed by using an upper intercept and an upper coefficient of $r$. Because $r\ge0$, this enlarges the allowed radial interval. Intersect the enlarged intervals for each convex mask piece and merge their union. Write $I^+$ for the resulting union. Then cover possible last radii by closed bins $[d_-,d_+]$ in $I^+$. With a lower enclosure $\rho$ of $|\omega|$, any bin with $d_-\rho>3$ has radial end length at most

$$
A^+=\frac{d_+}{2}\left(1-\sqrt{\frac{d_-\rho-3}{d_-\rho+1}}\right).
$$

The surviving points in that bin lie in $I^+\cap([0,A^+]\cup[d_--A^+,d_+])$. For the other bins use $I^+\cap[0,d_+]$. Integrate $r^2$ on the union, count any overlap once and take the maximum across bins. Round the square root down and enclose the interval endpoints outwards. The chart integral follows by multiplying each cap by its slope rectangle area. The proof treats the same material masks and a single actual anchor for the entire traversal.

When the full mask volume is bounded separately, one can integrate only the loss. In each chart box also compute a common inner radial union $I^-$ inside the fixed outer mask. Use lower wall intercepts and slopes to get sufficient inequalities and round the endpoints inwards. For every possible last-radius bin compute the weighted volume in $I^-$ outside the bin's two allowed end intervals. Its minimum over the bins is a lower bound on the actual loss in this chart box. Summing these inward losses and subtracting from the separate mask volume keeps the upper calculation independent of thickness added in $I^+$ by angle or anchor rounding.

### Iterating the anchor test

For a compact mask $W$ let $F(q,W)$ be the integral of the exact radial capacities over the six charts. For a trial volume $T$ define $P_T(W)=\{q\in W:F(q,W)\ge T\}$. A passing body of volume at least $T$ contained in $W$ is contained in $P_T(W)$. Any anchor box with an outward capacity below $T$ gives a finite certified removal. The volume deduction uses only the part inside the previous mask, including each removed region once.

The radial capacity on one chart is upper semicontinuous in the ray slopes, the anchor and the mask in Hausdorff distance. To verify this, work on a common bounded radial interval and take a subsequential limit of last radii realizing the upper limit. The last radius remains in the limiting mask along the limiting ray by closedness and Hausdorff convergence. The allowed end intervals are closed and their endpoints are continuous, including at Euclidean chord length three where the omitted interval shrinks to a point. The pointwise upper limit of the surviving indicators is at most the limiting indicator. The reverse bounded Fatou inequality gives the asserted upper semicontinuity of the weighted radial measure. The same argument with the radial choices fixed proves that the one-ray maximum exists. A second application of bounded Fatou over the chart slopes gives upper semicontinuity of $F$.

Thus $P_T(W)$ is compact and monotone under inclusion. Starting with $W_0$ and setting $W_{j+1}=P_T(W_j)$ gives nested compact masks. If their intersection is nonempty, the masks converge to it in Hausdorff distance. Upper semicontinuity gives $F(q,\bigcap_j W_j)\ge T$ for each point of the intersection, so it is the largest fixed mask contained in $W_0$. If that mask has volume less than $T$, a finite step of the iteration already has volume less than $T$, by continuity of volume on this nested sequence. Such a step disproves the trial volume for the chosen common pose mask.

The outward chart test has a finite certificate whenever its true upper bound is strict on a compact family of parameters and anchors. Assume the masks lie in a fixed material block, are finite unions of polytopes with continuously varying affine rows, and have arbitrarily accurate rational row enclosures on small parameter boxes. Suppose the maximum of $F(q,W)$ over the specified family is below $T$. If arbitrarily fine parameter, angular and last-radius partitions were insufficient, choose failing parameter and anchor boxes tending to a limit in the family. At each fixed chart direction, any limit of points from the outer ray intervals belongs to a limiting convex piece of $W$ by the affine inequalities and the finiteness of the pieces. A maximizing last-radius bin also has a subsequential limit lying on this ray in $W$. The two enlarged end intervals converge to the exact ones at this limit. As in the upper semicontinuity argument, bounded Fatou for the radial and angular integrals then bounds the upper limit of the failed upper sums by $F(q,W)<T$. This is a contradiction. The proof requires tightening the arithmetic enclosures along with the partitions.

### A common mask at diagonal intercept $71/20$

Use the bridge coordinates and marked diagonal of the [two-pose example](WING_MATCHING.md#an-exact-example-with-common-absolute-windows), with diagonal span intercept $71/20$. Permit changes of at most $10^{-6}$ in the signed wall functions on the material block. A passing body whose two poses satisfy these conditions has volume at most $1884440/10^6$.

Let $W^+$ be the common mask after increasing each ideal signed wall function by $10^{-6}$. It has volume at most $1895410/10^6$. In the coordinates $(s,u,v)$ let

$$
Q=[203/100,222/100]\times[-47/100,-24/100]\times[-2/5,2/5].
$$

Intersect $Q$ with the interior enclosures of the upper wing and the right diagonal window, calling the result $P$. It has volume at least $10970/10^6$ and lies in $W^+$. Every point $q\in P$ belongs to the outward upper-wing mask. If the passing body contains such a point, the [radial deficit certificate](poses/common_mask_rays.cpp) gives volume below $1884440/10^6$. Otherwise its volume is at most $|W^+|-|P|\le1884440/10^6$. The radial certificate subdivides the possible anchors and counts missing volume inside the same $W^+$ on every chart. Thus it uses the two actual poses and the ray exclusions forced by the entire passage.

For the two polytope comparisons, the rational surrogates for $\sqrt2$ and $1/\sqrt2$ in the earlier checker differ from the exact values by less than $10^{-12}$. The resulting wall errors on the material block are below $10^{-10}$. The slack of $11/10^7$ covers these errors and the allowed pose perturbations. The same inward slack defines the interior enclosures used for $P$.

Both anchor covers visit 419 boxes, including 60 empty boxes. Their 150 volume caps have respective maxima $1868624/10^6$ and $1870686/10^6$ under two different angular meshes. These caps and the independent polytope comparisons give the stated bound for the entire two-pose example.

    PYTHONPATH=results/orourke-3d-sofa/upper/poses python3 - <<'PY'
    from fractions import Fraction as F
    import wing_matching as w

    regions, windows = w.masks(F(71,20))
    slack = F(11,10**7)
    box = [(F(203,100),F(222,100)), (F(-47,100),F(-24,100)), (F(-2,5),F(2,5))]
    assert w.mask_volume(regions,windows,slack) < F(1895410,10**6)
    assert w.volume(w.box_rows(box)+w.shifted(regions[2]+windows[1],-slack)) > F(10970,10**6)
    PY

    c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/common_mask_rays.cpp -o /tmp/sofa-common-mask-rays
    /tmp/sofa-common-mask-rays
    /tmp/sofa-common-mask-rays --alternate

### An interval of diagonal intercepts

The same bridge coordinates and wall tolerance give volume at most $1886983/10^6$ throughout $D_0\in[353/100,357/100]$. Use the same anchor block $Q$. Divide this intercept interval into 20 closed pieces of length $1/500$. In each piece, at its midpoint, the two window rows change by at most $1/2000$ throughout that piece. Enlarge the two windows by that amount in the raw volume calculation. Shrink the right window by that amount in the interior anchor-block calculation. For each piece separately the raw volume is at most $1896957/10^6$, and its raw volume minus the interior block volume is at most $1886983/10^6$.

The ray algorithm uses the entire intercept interval in one anchor cover. The outer rays contain every possible last radius over that interval. The inward rays are inside the actual outer mask for every intercept in the interval. Therefore their deficits can be subtracted from the raw-volume bound for the actual intercept, using the maximum of the 20 separate raw bounds. Both ray covers visit 419 boxes, discard 49 empty boxes and certify 161 volume caps. Their largest caps on an anchor box are $1872855/10^6$ and $1874656/10^6$.

    PYTHONPATH=results/orourke-3d-sofa/upper/poses python3 - <<'PY'
    from fractions import Fraction as F
    import wing_matching as w

    slack = F(11,10**7)
    change = F(1,2000)
    box = [(F(203,100),F(222,100)), (F(-47,100),F(-24,100)), (F(-2,5),F(2,5))]
    for start in range(3530,3570,2):
        regions, windows = w.masks(F(start+1,1000))
        outer = w.mask_volume(regions,windows,slack,change)
        inner = w.volume(w.box_rows(box)+w.shifted(regions[2],-slack)
                         +w.shifted(windows[1],-slack-change))
        assert outer < F(1896957,10**6)
        assert outer-inner < F(1886983,10**6)
    PY

    /tmp/sofa-common-mask-rays --span-band
    /tmp/sofa-common-mask-rays --span-band --alternate

### All diagonal intercepts for this bridge model

For the same bridge and diagonal model, permit changes of at most $\epsilon=1/5000$ in each signed wall row on the material block. If the bridge pose has both strict exterior protrusions, then every passing body has volume at most $1887655/10^6$ for all diagonal intercepts. The marked diagonal is an actual normalized lower elbow pose, so its two outer walls apply to the whole body.

For $D_0\le188/100$, those two outer walls give a material line length cap $(D_0-2u+2\epsilon)_+$. Its integral is at most $188/100+2\epsilon$, by comparing to the same affine function with $D_0$ replaced by $188/100$. In the other direction, each of the two enlarged diagonal windows individually has material longitudinal span at most $\sqrt2+1+2\epsilon$. The simultaneous wings give a chord with material longitudinal separation at least $\sqrt{14}$, so the body meets both windows. Their intersection meets the body by connectedness. At that point $D_0\le2\sqrt2+2u+2\epsilon\le2\sqrt2+1+2\epsilon<383/100$.

For $D_0\in[188/100,315/100]$, exact outward mask volumes give $1887655/10^6$ by bisection into 17 retained intervals. In $[315/100,383/100]$, use any actual point in the upper wing as the anchor. Its height gives $s>192/100$, using $d<178/1000$, $k<97/100$ and $|v|\le1/2$. This puts it in the right diagonal window. On a span interval with upper endpoint $b$, that window gives $s+u\le b/2+\epsilon$. Thus the anchor domain is contained in

$$
[192/100,b/2+1/2+201\cdot10^{-6}]
\times[-1/2,b/2-192/100+201\cdot10^{-6}]
\times[-1/2,1/2].
$$

The second column below bounds the entire outer volume in each span interval. The third column is the resulting cap after using the anchor. The inward rays hold for every intercept in an interval, and each outward ray covers all possible last radii over that same interval.

| Intercept interval in thousandths | Outer volume in millionths | Ray cap in millionths |
| --- | ---: | ---: |
| $[3150,3190]$ | 1888314 | 1839261 |
| $[3190,3230]$ | 1891156 | 1850986 |
| $[3230,3270]$ | 1893452 | 1858735 |
| $[3270,3310]$ | 1895256 | 1865498 |
| $[3310,3350]$ | 1896624 | 1858071 |
| $[3350,3390]$ | 1897610 | 1862792 |
| $[3390,3430]$ | 1898259 | 1865803 |
| $[3430,3470]$ | 1898574 | 1869745 |
| $[3470,3510]$ | 1898605 | 1872761 |
| $[3510,3550]$ | 1898538 | 1876134 |
| $[3550,3590]$ | 1898147 | 1877912 |
| $[3590,3630]$ | 1897404 | 1880946 |
| $[3630,3670]$ | 1896327 | 1882393 |
| $[3670,3710]$ | 1894944 | 1883353 |
| $[3710,3750]$ | 1893285 | 1883811 |
| $[3750,3790]$ | 1891376 | 1883783 |
| $[3790,3830]$ | 1889248 | 1883305 |

The exact polygon integrals in the preceding examples give the raw-volume comparisons. In the low range bisect each interval whose outward cap exceeds the target. For the 17 anchor rows use subintervals of length $1/500$ and a signed window tolerance of $1/2000$ for the intercept change.

    PYTHONPATH=results/orourke-3d-sofa/upper/poses python3 - <<'PY'
    from fractions import Fraction as F
    import wing_matching as w

    def outer(a, b):
        r, d = w.masks(F(a+b,2000))
        return w.mask_volume(r,d,F(1,5000)+F(1,10**10),F(b-a,4000))

    pending = [(1880,3150)]
    while pending:
        a,b = pending.pop()
        if outer(a,b) <= F(1887655,10**6):
            continue
        assert b-a > 1
        m = (a+b)//2
        pending.extend(((a,m),(m,b)))

    caps = [1888314, 1891156, 1893452, 1895256, 1896624, 1897610,
            1898259, 1898574, 1898605, 1898538, 1898147, 1897404,
            1896327, 1894944, 1893285, 1891376, 1889248]
    for a,cap in zip(range(3150,3830,40),caps):
        assert max(outer(i,i+2) for i in range(a,a+40,2)) <= F(cap,10**6)
    PY

    /tmp/sofa-common-mask-rays --upper-anchors

## A closed estimate inside a convex mask

Suppose a compact convex mask $C$ contains $q$ and that we measure only $B\cap C$ on its rays. Write $L$ for the last depth of $C$. For constants $c\ge39/10$ and $9/8<b\le c-9/8$, we claim

$$
\left|\{p\in C\setminus B:r(p)\ge b\}\right|
\ \ge\ \frac12\left|\{p\in C:r(p)\ge c\}\right| . \tag{1}
$$

Here $r(p)$ is the signed vertical displacement from $q$, with the direction fixed throughout the comparison. On a ray with $L\ge c$, the full mask occupies $[0,L]$. If its last occupied depth $d$ is at most $c$, the whole end past $c$ is missing. Otherwise the exclusion above confines material at depths $r\ge b$ to the final interval $[d-9/8,d]$ whenever $b>9/8$. Its weighted capacity is at most the capacity of $[L-9/8,L]$, because $r^2$ increases for nonnegative $r$. The missing weighted integral is therefore at least $((L-9/8)^3-b^3)/3$. Since $(s-9/8)\ge(71/100)s$ for $s\ge c$, factoring the difference of cubes gives

$$
(L-9/8)^3-b^3
\ \ge\ (L-9/8)^3-(c-9/8)^3
\ \ge\ (71/100)^2(L^3-c^3).
$$

Integrate over the ray slopes. The rays with $L<c$ have no right-hand contribution. [Axial fraction and cube comparison in Lean](ChordHole.lean)

## The two off-center height bands at a crossing or bridge

Put $H=1+\min(M,4)$, and suppose the core has actual material points $p_0$ at height one and $q_0$ at height $H$. Take $C$ to be the intersection of the carried entrance tube, the world middle square tube and the allowed overall height interval. It is compact in the bounded height interval and convex. At the first top crossing the interval is $[0,H]$. A bridge with strict protrusions in both wings supplies these two anchors by connectedness and compactness. The same anchors persist at the endpoints of any bridge interval by taking limits of material points. [Geometry at the first crossing](FIRST_CROSSING.md#geometry-of-the-crossing)

Apply (1) downwards from $q_0$ with $c=H-17/16$ and $b=H-35/16$. This removes at least half the volume of $C\cap\{y\le17/16\}$, counted inside $C\cap\{y\le35/16\}$. Apply (1) upwards from $p_0$ with $c=79/16-1$ and $b=61/16-1$. This removes at least half the volume of $C\cap\{y\ge79/16\}$, counted inside $C\cap\{y\ge61/16\}$. These are disjoint sets. The ellipsoid cut from the chord $p_0q_0$ is also disjoint from both. Its center has height in $[5999/2000,3]$ and its greatest semiaxis is less than $161/200$, since $|q_0-p_0|^2\le18$. [Ellipsoid cut](FIRST_CROSSING.md#a-convex-test-on-the-two-support-polygons) · [Height comparisons in Lean](ChordHole.lean)

To retain a separate deep-wing cut with target heights in $[2,219/100]$, use the lower source height $4/5$ and measure the lower missing volume only up to height two. The corresponding choices are $c=H-4/5$ and $b=H-2$. All counted losses are disjoint up to sets of volume zero. [Deep-wing cut](FIRST_CROSSING.md#an-additional-cut-from-the-deep-part-of-the-remaining-wing)

Some material outside the middle square can also force a loss. Suppose the remaining wing opens towards negative $x$ and let $\delta$ be any lower bound on $x(q_0)$, with $0\le\delta\le1$. Take the union $U$ of the lower core source band and the part of the carried tube with $-2\delta/5\le x\le0$, $0\le y,z\le1$. The homothety $T(p)=(2/7)q_0+(5/7)p$ maps $U$ into $C$, since the carried tube is convex and its target $x$ is nonnegative. Its target heights are above $17/16$ and at most $35/16$. Every $p\in U\cap B$ excludes $T(p)$ by the axial chord criterion at fraction $5/7$, since $D\ge4999/1000-17/16$. The missing volume in $U$ and $T(U)$ is therefore at least

$$
|U\setminus B|+(5/7)^3|U\cap B|\ge(5/7)^3|U|.
$$

This is an alternative to the lower core ray loss. Use the larger lower bound and add the upper core ray loss. For the deep-wing comparison restrict both source bands below to height $4/5$. Then the targets of the homothety lie at height at most two, and its shallow-wing source has $x\ge-2/5$. Both its source and target are disjoint in measure from those of the separate deep-wing test. The reflected case uses a lower bound on $1-x(q_0)$. [Scaled measure comparison in Lean](JointWings.lean)

At a bridge one can use the corresponding shallow part of the upper wing. The anchor is now $p_0$ and the source coordinate bound is read in the other horizontal direction. The source height is at least $H$ in the corridors of length at most four. Its image and the image of the upper core band have heights between $61/16$ and $32/7<79/16$, since the source heights lie in $[79/16,6]$. The argument gives the same factor $(5/7)^3$ for the upper core and upper shallow wing together, as an alternative to the upper core ray loss. The upper comparison is disjoint from either lower comparison.

### Counting the core and a deep wing on the same ray

The downward rays from $q_0$ have an explicit window order when the lower wing opens toward $x<0$. Consider a ray with decreasing $x$ and let $c_x$ be its depth at $x=0$. The carried tube, the unit $z$ slab and $0\le y\le H$ are convex and contain $q_0$. Their intersection with the ray is a full interval $[0,L]$. Within this interval the lower elbow admits material in

$$
[0,\min(c_x,L)]\ \cup\ [a,L],\qquad a=\max(c_x,H-1),
$$

with the second interval empty if $a>L$. Use $b=H-35/16$ and $b_*=H-17/16$. Consider rays with $L\ge a$ and measure missing volume only at depths at least $b$. Let $C=9/8$ and $c_x^*=\min(c_x,L)$. On each ray a lower bound on the missing integral of $r^2$ is

$$
\frac13\min\left\{L^3-a^3+\frac12[(c_x^*)^3-b_*^3]_+,\
                     [\min(c_x,L-C)^3-b^3]_+\right\}. \tag{2}
$$

If the material on the ray avoids the wing, the full wing capacity is missing and (1) applies to the initial core interval. Otherwise take its last occupied depth $d\in[a,L]$. We have $d\ge H-1\ge3999/1000>39/10$. The source endpoint and $q_0$ exclude all core material at depths from $b$ to $\min(c_x,d-C)$, because $b>C$. The wing past $d$ is missing as well. These two missing parts have total weighted volume at least

$$
\tfrac13\bigl(L^3-d^3+[\min(c_x,d-C)^3-b^3]_+\bigr).
$$

The expression is decreasing in $d$. Increasing $d$ from $d_1$ to $d_2$ raises the positive-part term by at most $(d_2-C)^3-(d_1-C)^3\le d_2^3-d_1^3$. The smallest bound in this case is therefore its value at $L$. Taking the smaller of the bounds from the two cases gives (2). All deductions stay on the same ray and inside the actual wing and core masks. Integrating (2) counts the loss entirely below height $35/16$, disjoint from the central ellipsoid. The upper wing has the reflected statement with the lower anchor.

### Retaining the same anchor when integrating the wing rays

For a fixed pose and a fixed downward ray slope with decreasing $x$, regard the upper support point $q_0$ as variable in its convex polygon of possible positions. The exit depth $L$ is concave in $q_0$. It is the minimum of the height bound and affine distances to the walls of the two tubes, divided by positive directional speeds. A wall with zero directional speed gives no exit bound. The depth $c_x$ is affine and $a=\max(c_x,H-1)$ is convex. Thus the function

$$
g(q_0)=\min\left\{(H-1)^2(L-a),\ b^2\big(\min(c_x,L-C)-b\big)\right\}
$$

is concave in the anchor. It is a signed lower bound on the missing weighted integral on this ray. When $L<a$ its first term is nonpositive. When $L\ge a$ and the second term is positive, the two terms follow from (2) by replacing the weight $r^2$ by the lower endpoint square on the applicable integration interval. The nonpositive case also gives a lower bound since the actual loss is nonnegative.

Integrate $g$ over any common slope domain with fixed nonnegative weights at most one. The resulting function of $q_0$ remains concave. Its minimum over the anchor polygon is bounded below by the smallest of the vertex integrals. The same unknown anchor is used on all rays in this computation. The estimate permits choosing weights on slope rectangles to maximize the least of finitely many certified vertex integrals. If any rectangle has a negative contribution for some vertex, it is still usable in the integral because the bound is signed. This preserves cancellations between the vertex tests without choosing a new support point on each ray.

## Applying the estimate to an interval of poses

For the first top crossing, use $C$ with height interval $[0,H]$. For the closure of simultaneous-wing poses at $3999/1000\le M\le4$, use $[0,M+2]$. The bridge has two exterior volume masks. In the coordinates $t=y-1-M/2$ their heights lie in $[-3,-M/2]$ and $[M/2,3]$. The open horizontal coordinates are distinct. The other horizontal coordinate is in the unit interval. This encloses the two wings, including their limiting closed boundaries. Those boundaries have zero volume.

The [integer checker](poses/first_crossing.cpp) uses the enclosing core support polygons from the first-crossing proof. The same formulas for the two support offsets and the clipping ellipsoid hold at the bridge. Horizontal reflections and coordinate permutations make the two tilt components nonnegative and order them. For the bridge case, if the lower wing opens along the smaller component, reverse $y$ about the middle height and reflect both horizontal coordinates. This exchanges the two wing roles and makes the transported line point upward with the same two nonnegative tilt components after reorienting the axis. Both signs of both open walls remain covered. The chord conditions and the volume comparison are invariant under these isometries.

For each parameter box use inward affine planes for the source volumes. The two possible signs of an open coordinate use the appropriate distance from the upper support polygon to the wall, minimized over all its vertices. The deep-wing cut can also be reflected in the open coordinate. It is valid independently of yaw when its support-distance test holds. The reflected shift is used in the carried material tube for the inward volume calculation. To combine it with the lower end loss use the separately truncated height $4/5$. The larger of this sum and the two untruncated end losses remains a valid deduction. [Integer integration of inward source masks](FIRST_CROSSING.md#compulsory-yaw-through-pi3)

The bridge test transfers to larger clear lengths even though its code covers only $[3999/1000,4]$. Compress a passage from $M>4$ to four by the continuous height correction. This keeps all rotations and all $x,z$ coordinates, so it preserves every simultaneous-wing time and every inclination on their closure. [Length compression](../extremal/ORIENTATIONS.md#which-supremum-can-be-larger)

### Exact replay

    c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/first_crossing.cpp -o /tmp/sofa-first-crossing
    /tmp/sofa-first-crossing --end-bands --target 2340000
    /tmp/sofa-first-crossing --end-bands --target 2340000 --alternate
    /tmp/sofa-first-crossing --bridge --end-bands --target 2360000 --max-inclination 860000
    /tmp/sofa-first-crossing --bridge --end-bands --target 2360000 --max-inclination 860000 --alternate

At volume at least $117/50=2.34$, the first top crossing has $|w_y|>69/80$ at both turns. The first two covers visit 7,400,386 and 8,511,408 boxes and give $2339999/10^6$ when a lower exterior wing remains and $|w_y|\le69/80$. If no such wing remains, the two square tubes give $V\le 1/\sqrt{1-(69/80)^2}<117/50$ over that inclination range. The signed first-crossing argument then gives the corresponding compulsory yaw range along the entire preceding path.

At volume at least $59/25=2.36$, every pose in the closure of the simultaneous-wing times has $|w_y|>43/50$. The two bridge covers for this threshold visit 7,001,818 and 8,281,884 boxes. Both give a volume cap of $2359999/10^6$ on the stated inclination interval. The four geometry checks use the same inward integration. An independent rational implementation of the exact affine-mask volumes compared both variants of the deduction on 117 feasible instances, including the two extreme values and the midpoint of the near-four length interval. The integer lower bounds were valid in all instances. The universal volume bound requires comparing the restrictions from both turns.

The bridge cover also gives $|w_y|>83/100$ for $V\ge236/125=1.888$. The two partitions visit 6,887,522 and 6,702,432 boxes and give $1887999/10^6$. In particular it applies at the achieved lower volume.

    /tmp/sofa-first-crossing --bridge --end-bands --target 1888000 --max-inclination 830000
    /tmp/sofa-first-crossing --bridge --end-bands --target 1888000 --max-inclination 830000 --alternate

At $K_4$ the bridge bounds also apply to relaxed passage. The geometry at a fixed bridge pose uses only closed corridor inequalities and the existence of the two material anchor points. The chord exclusions persist after passage to the relaxed body by the shortening and covering argument. For the axial tests any chord fraction strictly inside the excluded interval stays strictly inside on the sufficiently small contracted copies. For the ellipsoid use its previously proved closed exclusion. Thus the same fixed-pose enclosures apply. [Relaxed passage approximation](../extremal/RELAXATION.md#gaining-clearance-by-shortening-the-corridor) · [Ellipsoid exclusion in the limit](CHORD_YAW.md#a-common-ellipsoid-for-cross-wing-chords)
