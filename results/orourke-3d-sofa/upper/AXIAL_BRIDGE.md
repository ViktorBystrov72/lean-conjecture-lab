# All translations of an almost axial bridge configuration

At trial volume $23/10$, consider a passing body with a simultaneous-wing polar bridge and one observed projected diagonal. Write its material coordinates as $(s,u,v)$ in the entrance square tube, and the bridge height as $y=ks+Y\cdot w+b_y$, with $w=(u,v)$. Take the polar diagonal convention $O w=(u+v,-u+v)/\sqrt2$. The marked diagonal has window centre $m\cdot w$, half-intercept $d$ and transverse span term $g\cdot w$. Its two windows imply

$$
d+g\cdot w-c\le |s-m\cdot w|\le d+g\cdot w,
$$

with their common width $c$. Here the longitudinal origin makes the intercept of the window centre zero.

Assume $k\ge999/1000$, and let $\varepsilon=1/1000$. The following coefficient error bounds refer to the coordinates of the actual rigid pose, with $s$ solved from $(y,w)$ on $[0,6]\times[-1/2,1/2]^2$.

$$
\begin{aligned}
|s-m\cdot w-(y-b_y)|&\le\varepsilon,\\
|g\cdot w+u|&\le\varepsilon,\qquad c\le\sqrt2+\varepsilon,\\
|x-b_x-(u+v)/\sqrt2|&\le\varepsilon,\\
|z-b_z-(-u+v)/\sqrt2|&\le\varepsilon.
\end{aligned}
$$

Two exact covers bound the passing volume by $2299994/10^6$ and $2299986/10^6$ throughout this configuration family. They cover every permissible absolute translation and half-intercept. The two wings need only be present.

## A common bound on all placements

Use $(a,b)=O^{\mathsf T}((1/2,1/2)-(b_x,b_z))$ for the ideal diamond centre and $e=b_y-3$. Write $r$ for an upper bound on $\sqrt2(1/2+\varepsilon)$. On the clear height interval all allowed sections in material coordinates lie in the intersection of the material square and the enlarged diamond $|u-a|+|v-b|\le r$. The $u$ coordinate must satisfy

$$
d-\sqrt2-3\varepsilon-|y-b_y|\le u\le d+2\varepsilon-|y-b_y|.
$$

Both bounds follow from the two marked inequalities and the three stated error bounds. In the cap calculation the sign of $e$ can be taken nonnegative. Reversing the height coordinate and reflecting the second material coordinate interchanges the two end conditions and sends $(e,b)$ to $(-e,-b)$. The diamond and projected intervals have the same form under this transformation. Chord exclusions are preserved by the reflected material pair.

The clear subset has points at heights one and five, so there is an allowed core point with $u\le d-2-|e|+2\varepsilon$. The balanced point for the observed diagonal gives $s-m\cdot w=0$ at an actual point in the same clear subset. At that point $u\ge d-\sqrt2-2\varepsilon$. The centre point follows from the exclusive order of the two anchors in the marked windows. In this case the almost axial diagonal also has small pitch, since $c=\sqrt{2(1+q^2)}$ is close to $\sqrt2$. [Clear-height component and marked corner](CLEAR_ANCHORS.md#a-connected-subset-between-the-two-anchor-heights)

Together these give

$$
\begin{aligned}
3/2+|e|-2\varepsilon&\le d\le 1/2+\sqrt2+2\varepsilon,\\
d-\sqrt2-2\varepsilon-r&\le a\le d-2-|e|+2\varepsilon+r,\\
2(r-(|b|-1/2)_+)&\ge2-\sqrt2+|e|-4\varepsilon.
\end{aligned}
$$

The last row uses the extent of $u$ in the diamond when $v$ must lie in the material square. These inequalities imply $d\in[1.498,1.917]$, $|e|\le0.420$, $|a|\le0.630$ and $|b|\le0.920$ with the rational upper choice $r=708522/10^6$. The verifier covers this entire product, discarding boxes when even its outward clear intervals miss a compulsory support.

One sufficient angular condition for the stated error bounds is $|d_v|\le1/5000$, $|q|\le1/1000$ and $|h+(1,0)|\le1/1000$, where $d_v$ is the horizontal component of the bridge axis, $q$ is the marked pitch correction, and $h$ is its unit transverse direction. In fact $g=\sqrt{1+q^2}\,h$, $m=q h^\perp$ and $c=\sqrt{2(1+q^2)}$. The balanced corner first bounds $d\le c+|g|/\sqrt2$. The outer marked rows then give $|s|<2.84$ on the body, and the two clear-height anchors give $|y-b_y|<4$ on the complete test height interval. Substitution in the polar formula uses $1/k-1=|d_v|^2/(k(1+k))$ and gives the five displayed errors. These angular conditions leave all translations free.

## Exact strip areas and coupled layers

For a placement box in $(a,b)$, at coordinate $u$ use $H=r-\operatorname{dist}(u,[a_-,a_+])$. The diamond slice is contained in a transverse interval of radius $H$, clipped to $[-1/2,1/2]$. The largest overlap for any possible $b$ is achieved at the point of its interval closest to zero. Write its magnitude as $b_0$. If $b_0\le1/2$, the resulting width is

$$
2[H]_+-[H-1/2+b_0]_+-[H-1/2-b_0]_+ .
$$

For $b_0>1/2$ it is $[H+1/2-b_0]_+-[H-1/2-b_0]_+$. The integral along $u$ is evaluated by a squared-hinge primitive on the two sides of the $a$ interval, and by the constant width inside it. This gives one consistent measure on all source and target intervals, including their intersections.

In the entire lower end band the enlarged horizontal inequalities give $v\le b+r-|u-a|$ and $v\ge b-r+u-a$. In the upper band they give $v\le b+r-u+a$ and $v\ge b-r+|u-a|$. Enclose the endpoints on the placement box and clip again to the material square. The available world-height lengths at fixed $u$ are at most $(d+2\varepsilon-2-e-u)_+$ and $(d+2\varepsilon-2+e-u)_+$. The product of each transverse width and its length is integrated on intervals with fixed affine pieces. All breakpoints for this calculation lie on the half-grid of the input scale because the affine slopes have magnitudes at most two. The integral of the product of affine functions $f,g$ on $[l,h]$ is

$$
\frac{h-l}{6}\bigl(2 f(l)g(l)+f(l)g(h)+f(h)g(l)+2 f(h)g(h)\bigr).
$$

The clear part uses the four-triple section inequalities. At each residue, the target area is measured on the union of its outer interval and the weighted sum of the source intervals inside the same enclosing transverse footprint. This is legitimate since the footprint bound is independent of height and comes from the convex square and diamond at every allowed phase. For one placement, weighted averages stay within its corresponding convex footprint. The outward width dominates that footprint pointwise. Physical distances between source points are at least the grid's height differences, and the map from material to $(y,w)$ preserves weighted averages. Thus these are genuine chord exclusions for the whole passing body. [Section inequality and exact union method](BRIDGE_LAYERS.md#keeping-the-chord-exclusions-in-the-two-absolute-windows)

For the larger positive height offsets the following additional weights retain stronger source and target comparisons. Every triple has first-to-last spacing $13/4$, with middle fractions among $5/13,6/13,7/13,8/13$. These satisfy the strict universal chord test. Each row is taken with its stated positive multiplier.

| Combination | Triples and multipliers |
| --- | --- |
| Balanced | $(0,5,13):19/20$, $(2,10,15):19/20$, $(1,6,14):2/3$, $(1,9,14):2/3$ |
| First shifted | $(0,5,13):1$, $(0,6,13):1/5$, $(1,6,14):4/5$, $(2,7,15):1$ |
| Second shifted | $(0,5,13):1$, $(1,6,14):19/20$, $(2,7,15):1$, $(2,10,15):3/20$ |

Within each combination, fill any missing coefficient of a station area using its own direct bound. The left sums are rounded down and the right sums up using exact integer arithmetic. Integrate the result over the complete residue interval $[0,1/4]$, add the exact end cap, and divide by the lower bound on $k$. Bisection of the four placement parameters gives 8,283 and 8,293 boxes on the two covers. The balanced combination alone left a box meeting the trial near the largest vertical offset. The other combinations handle that part of the placement range.

The proof uses the geometry of the continuous passage through its compulsory diagonal, connected clear subset and long-chord exclusion. The calculations enclose continuous ranges of placements and heights. [Exact checker](poses/axial_bridge_positions.cpp)

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/axial_bridge_positions.cpp -o /tmp/sofa-axial-positions
/tmp/sofa-axial-positions
/tmp/sofa-axial-positions --alternate
lake env lean results/orourke-3d-sofa/upper/BridgeLayers.lean
```
