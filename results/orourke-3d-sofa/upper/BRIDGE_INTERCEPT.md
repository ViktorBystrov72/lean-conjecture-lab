# Matching the diagonal intercept with both wing volumes

**Theorem.** A compact connected body passing through $K_M$, with $M\ge3999/1000$, has volume at most $119/50$ under the following two assumptions on every unit slab that can contain the material body. In the entrance material frame the absolute longitudinal component of its normal is at most $1001/10000$, and the ratio of the smaller to the larger absolute transverse component is at most $4001/10000$. A relaxed passing body at $K_4$ with bounds $1/10$ and $2/5$ satisfies the same volume inequality.

These assumptions concern compatible slab directions, with no prescribed rotations during either bend. The proof excludes the same-sector case by comparing a single intercept for the entire material body with two wing volumes at a compulsory bridge pose. It includes motions with angular backtracking.

## The upper bound on the intercept

Suppose $V>119/50$. Use the same material square $Q$ for the longitudinal sections at both compulsory projected diagonals. Denote the outer window endpoints at the lower diagonal by $L(v),R(v)$ and their difference by
$$
D(v)=D_0+2h\cdot v/\kappa .
$$
Here $h$ is a unit transverse vector and $\kappa$ is the projected longitudinal length at that pose, so $\kappa^2\ge1-(1001/10000)^2$. The two signed sectors of the span gradients, one from each elbow, are either aligned, opposite, or near different material axes. The [joint section verifier](JOINT_TURNS.md#finite-refinement) bounds the longitudinal tail conditional on each of the three relations. The [different-axis diagonal cap](BRIDGE_ROLL.md#the-different-sector-branch-under-the-same-pitch-bound) supplies a second estimate in that case. Both the opposite and the different-axis cases have integrals below $119/50$ in the check below.

For the remaining aligned sector use the same diagonal intercept throughout the tail integral. At each height $u$, the previously proved interval for $D(v)$ on $\{\ell(v)>u\}$ has lower endpoint $u$ and the [enclosed upper endpoint](JOINT_TURNS.md#one-intercept-for-the-diagonal). For any one box of $D_0$ and the diagonal transverse orientation this cuts a definite mass from the centered square. The convolution for two uniform coordinates bounds that band with its actual offset. Grouping tail steps at the left endpoint preserves the upper bound. All boxes with $D_0\ge371/100$ have integrated cap below $119/50$, so
$$
D_0<371/100 .
\tag{1}
$$

## The wing masses at the forced polar bisector

Because the surviving marked diagonals are in the same material sector, the [polar-bisector label argument](BRIDGE_ROLL.md#why-the-polar-bisector-is-attained) gives a simultaneous-wing pose whose polar square is at a bisector. For $M\ge3999/1000$ the [bridge inclination calculation](WING_SPAN.md#inclination-at-a-bridge) gives $k\ge(M^2-2)/(M^2+2)>777/1000$. This keeps the sine of the polar error at most $1/7$. The label argument still applies since $\arctan(4001/10000)+\arcsin(1/7)<\pi/4$. Write $k=w_y>0$ at the chosen pose, with the sign fixed by the [material-axis argument](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns), and set $\lambda=\sqrt{1-k^2}/k$.

On a polar bisector the projected transverse ratio of either world wall normal is at least
$$
\rho(k)=\frac{2\sqrt{k}-(1-k)}{2\sqrt{k}+(1-k)} .
$$
Indeed the projection deviates from its polar direction by at most $\arcsin((1-k)/(1+k))$. The tangent of that error is $(1-k)/(2\sqrt{k})$. The ratio above increases with $k$. It exceeds $77/100$ at $777/1000$ and $9/10$ at $19/20$.

The body left after deleting one exterior wing is contained in the opposite transverse unit slab. Any measurable subset of the body inherits the already certified aligned-sector section lengths. The unit-slab integration in the check gives each wing volume strictly greater than $8/125$ at any such bridge. When $k\ge19/20$, it gives each wing volume strictly greater than $67/1000$. The estimates include all inclinations of these subset slabs. For longitudinal component greater than $1/2$, every section has length at most two.

Use the same fixed lower diagonal as in (1). Its midpoint function is $J_0+q h^\perp\cdot v$. The slab assumption gives $|q|<101/1000$ and $\kappa^{-2}+q^2<511/500$. In the bridge pose let $O$ be the orthogonal polar factor and $d=(w_x,w_z)$. World height equals $k s-d\cdot O^\top v+b_y$. Comparing the lower height bound of the diagonal, $s\ge L(v)$, with the upper height one of the lower wing gives
$$
|A_-|\le\mathbb E(H_-+a_-\cdot v)_+ ,
\quad
H_-=(1-b_y)/k-J_0+D_0/2 ,
\quad
a_-=h/\kappa-qh^\perp+Od/k.
$$
Likewise use $s\le R(v)$ and height $M+1$ at the upper wing to get
$$
|A_+|\le\mathbb E(H_++a_+\cdot v)_+ ,
\quad
H_+=(b_y-M-1)/k+J_0+D_0/2 ,
\quad
a_+=h/\kappa+qh^\perp-Od/k .
$$
The expectations use uniform $v$ on $Q$. The sum of the two intercepts is $D_0-M/k$. The mean of the squared gradient lengths $R_\pm^2=|a_\pm|^2$ satisfies
$$
\frac{R_-^2+R_+^2}{2}
=\kappa^{-2}+|qh^\perp-Od/k|^2
\le \frac{511}{500}+\frac{101}{500}\lambda+\lambda^2 .
\tag{2}
$$

## The square moment near its center

Let $R=\sqrt{a^2+b^2}>0$ and let $W_1,W_2$ be independent uniform variables on $[-1/2,1/2]$. For $0\le t\le R/5$,
$$
\mathbb E(aW_1+bW_2-t)_+\le\frac{(R/2-t)^2}{2R}.
\tag{3}
$$
Thus throughout this range a coordinate direction maximizes the positive-part moment at a fixed gradient norm.

For the proof, scale to $R=1$ and assume $a\ge b\ge0$. A zero $b$ gives equality. When $t\le(a-b)/2$, the two-uniform density has a constant middle part. Its positive-part moment minus the axis value equals
$$
(1-a)\frac{1-2a+12t^2}{24a}.
$$
If $a\ge3/4$, the numerator is negative since $12t^2\le12/25$. If $a<3/4$, then $b>33/50$ and $t<9/200$, so $12t^2<2a-1$ here as well.

In the other case write $s=a+b$. The positive-part moment is $(s-2t)^3/[24(s^2-1)]$ on $\sqrt{2-4t^2}\le s\le\sqrt2$. Its derivative with respect to $s$ has the sign of $s^2+4ts-3$, which is increasing in $s$. The maximum therefore occurs at an endpoint. The lower endpoint is the preceding constant-density boundary. At the upper endpoint it suffices to prove
$$
3(1-x)^2-(\sqrt2-x)^3
=3-2\sqrt2+3(1-\sqrt2)x^2+x^3>0,\qquad x=2t\le2/5.
$$
The expression decreases on this interval and is positive at $x=2/5$ by $\sqrt2<17/12$. This proves (3).

## The lower bound on the intercept

For $k\le19/20$, use the [square absolute moment bound](TWO_ELBOWS.md#a-sharp-square-absolute-moment-inequality-for-all-angular-offsets). If a wing has mass more than $m$, it gives $H_\pm\ge m-R_\pm^2/(64m)$. Use $m=8/125$. Since $k\ge777/1000$ and $M\ge3999/1000$,
$$
\frac{M}{k}\ge\frac{3999}{1000}+\frac{349}{200}\lambda^2 .
$$
This follows by subtracting one from $\sqrt{1+\lambda^2}=1/k$ and rationalizing the numerator. In this case $\lambda\ge8/25$. By (2) we obtain
$$
D_0\ge\frac{3999}{1000}+\frac{16}{125}-\frac{125}{256}\frac{511}{500}
+\left(\frac{349}{200}-\frac{125}{256}\right)\lambda^2
-\frac{125}{256}\frac{101}{500}\lambda
>\frac{371}{100}.
$$
The quadratic is increasing from $\lambda=8/25$ onwards.

For $k\ge19/20$, use $m=67/1000$ and $\lambda\le1/3$. The norms $R_\pm$ lie between $2/3$ and $1011/1000+1/3$, because $h/\kappa$ and $q h^\perp$ are perpendicular and the other vector has length $\lambda$. For any norm $R$ in this range the test level
$$
\widehat H=-R/2+\sqrt{2mR}
$$
has $0\le-\widehat H/R\le1/5$. Inequality (3) bounds its positive-part moment by $m$. Therefore the actual wing headrooms satisfy $H_\pm>\widehat H_\pm$. As a function of the squared norm, $f(x)=-\sqrt{x}/2+\sqrt{2m}\,x^{1/4}$ is decreasing and convex for $x\ge(2/3)^2$. In fact its second derivative has the sign of $2x^{1/4}-3\sqrt{2m}$, which is positive on this interval. Jensen's inequality and (2) give
$$
H_-+H_+>2f\!\left(\frac{511}{500}+\frac{101}{500}\lambda+\lambda^2\right)
\ge -\frac{1011}{1000}-\frac{101}{1000}\lambda-\frac{\lambda^2}{2}
       +\frac{732}{1000}.
$$
For the last step the square root of the argument is at least one and at most $\sqrt{511/500}+(101/1000)\lambda+\lambda^2/2$. Also $2\sqrt{2m}>732/1000$. Combining with the lower bound on $M/k$ and completing the square, using $\frac{349}{200}-\frac12\ge\frac65$, gives
$$
D_0>\frac{3999}{1000}-\frac{1011}{1000}+\frac{732}{1000}
               -\frac{5(101/1000)^2}{24}
=\frac{17845799}{4800000}>\frac{371}{100}.
$$
Both cases contradict (1) and prove the theorem.

For a relaxed body at length four, use the [shortening and covering argument](../extremal/RELAXATION.md#gaining-clearance-by-shortening-the-corridor) to get ordinary passing bodies at lengths tending up to four and material sets converging to it in Hausdorff distance, with convergent volumes. A unit normal is compatible when the body's width in that direction is at most one. Widths converge uniformly on the sphere under Hausdorff convergence. If the original relaxed body has compatible bounds $1/10$ and $2/5$, the copies eventually have bounds $1001/10000$ and $4001/10000$. Otherwise take a convergent subsequence of offending unit normals. Its limit is compatible for the relaxed body and still violates one of the original bounds. The ratio is continuous in this comparison since compatible limits have nonzero transverse component. The ordinary estimate along the copies then gives $119/50$ also for the relaxed body.

## The absolute intercept exceeds volume by a fixed amount at the 2.30 trial

For any passing body of volume $V>23/10$ with $M\ge3999/1000$, every observed projected diagonal has outer-span intercept $D_0>V+6/125$. This bound applies to both bends, to all signed material directions, and to arbitrary placements.

Write $D(v)=D_0+2h\cdot v/\kappa_i$ on the material square $Q$, for an observed diagonal with unit span direction $h$ and projected factor $\kappa_i$. The earlier compatible-slab bound gives $\kappa_i\ge987/1000$, so $\|h\|_1/\kappa_i<V$. The available longitudinal length is bounded above by $(D(v))_+$. If $D_0\le\|h\|_1/\kappa_i$ then replacing it by $\|h\|_1/\kappa_i$ yields a nonnegative affine length whose integral is below $V$. Hence $D(v)>0$ throughout $Q$ and $D_0\ge V$. At the diagonal, the total available length on every fiber is at most the smaller of $D(v)$ and $2\sqrt2/\kappa_i$. It follows that

$$
V\le D_0-\frac2{\kappa_i}
   \int_Q\left[h\cdot v-\left(\sqrt2-\frac{\kappa_i D_0}{2}\right)\right]_+\,dv .
$$

The threshold inside the positive part is below $7/25$, since $\kappa_i D_0/2>(987/1000)(23/20)$ and $\sqrt2-(987/1000)(23/20)<7/25$. Thus it suffices to lower-bound the moment at $t=7/25$. [Compatible pitch bound](JOINT_TURNS.md#the-first-pitch-bound-at-trial-2310)

By square symmetries write the absolute components of $h$ as $a\ge b\ge0$ with $a^2+b^2=1$. Let $U,V_0$ be independent uniforms on $[-1/2,1/2]$ and $J(t)=\mathbb E[(aU+bV_0-t)_+]$. If $t\le(a-b)/2$, integrate in $U$ first and then use the variance $1/12$ of $V_0$. This gives

$$
J(t)=\frac{(a/2-t)^2+b^2/12}{2a}
=a/12-t/2+\frac{t^2+1/12}{2a}
\ \ge\ \sqrt{(t^2+1/12)/6}-t/2.
$$

If $t\ge(a-b)/2$, the positive region in the unit square is a corner triangle. Setting $s=a+b$, its integral is $(s/2-t)^3/(3(s^2-1))$. In this branch $s\ge\sqrt{2-4t^2}$, and the derivative has the sign of $s^2+4ts-3$. For $t=7/25$ this is positive throughout the branch, since $s>129/100$. The smallest value there occurs at the common boundary with the first branch, so it has the same lower bound. Finally, $\sqrt{(t^2+1/12)/6}-t/2>3/125$ by squaring the positive comparison at $t=7/25$. Since $\kappa_i\le1$, the integral deduction is strictly greater than $6/125$.

## Reproduction

Run the two independent angular partitions.

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --alternate

| Quantity bounded above | Denominators $(299,233,587)$ | Denominators $(317,241,607)$ |
| --- | --- | --- |
| Volume in opposite signed sectors | $0$ | $0$ |
| Volume in different material axes | $2951950847/1250000000$ | $11807522339/5000000000$ |
| Volume with $D_0\ge371/100$ | $237716953/100000000$ | $11885333561/5000000000$ |
| Slab subset volume at ratio at least $77/100$ | $5788537521/2500000000$ | $11576904929/5000000000$ |
| Slab subset volume at ratio at least $9/10$ | $5780815127/2500000000$ | $1156143009/500000000$ |

The functions use outward integer rounding. Both partitions check that the later-angle lists at $4$ and $3999/1000$ agree. [BridgeIntercept.lean](BridgeIntercept.lean) checks the ratio, moment and quadratic comparisons used in the written proof. The trajectory enters through compulsory yaws, the continuous section envelope, and the polar bisector. The pivot from (1) to the two wing headrooms uses the same $D_0$ across these poses. The [all-trajectory verification](JOINT_TURNS.md#reproduction) establishes the two slab assumptions from the original volume hypothesis before invoking this result.
