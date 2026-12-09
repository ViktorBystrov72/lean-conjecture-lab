# Restricting the bridge through a fixed diagonal midpoint

**Theorem.** For $M\ge3999/1000$, a compact connected body passing $K_M$ has volume at most $1189/500=2.378$ if every compatible unit slab has absolute longitudinal normal component at most $1001/10000$ and transverse ratio at most $4001/10000$. For a relaxed passing body at $K_4$ the corresponding bounds $1/10$ and $2/5$ suffice.

This strengthens the bridge intercept estimate under the same compatible-slab assumptions. It uses a diagonal midpoint attached to each material line, so it constrains the same reference points throughout the bridge. The all-trajectory refinement establishes the slab assumptions at this threshold. [Earlier intercept bound](BRIDGE_INTERCEPT.md) · [All-trajectory result](JOINT_TURNS.md)

## The same material midpoint at every bridge pose

Let $[L(v),R(v)]$ be the outer span at the compulsory lower diagonal on the material line with transverse coordinate $v$. Write $D(v)=R(v)-L(v)$ and $J_d(v)=(L(v)+R(v))/2$. We do not require $J_d(v)$ to belong to the actual material. Suppose the material line has occupied length $\ell(v)>u$, and write $H(u)$ for any previous upper bound on $D(v)$ on this tail.

At a bridge let the world middle component of the transported longitudinal axis be $k>0$, and let its horizontal components be $d=(w_x,w_z)$. If $u>1/k$ and $H(u)\le M+u$, the line has a point in the core $0\le x,z\le1$. With no core point, a line confined to one wing has occupied length at most $1/k$. If it contains material in both wings and none in the core, the two occupied lengths lie on opposite sides of a gap of length at least $M/k$ in the material coordinate. More precisely, the smaller endpoint is at least the occupied lower-wing length below the height-one station, and the larger endpoint is at least the occupied upper-wing length above the height-$(M+1)$ station. Its span is then at least $M/k+\ell(v)>M+u$. This would exceed $H(u)$. An actual core point lies in $[L(v),R(v)]$, so its distance in $s$ from the fixed midpoint $J_d(v)$ is at most $H(u)/2$.

For higher tails use the complete paired yaw envelope. If the upper bound on the actual occupied span is less than $M$, the line cannot meet both wings at all. In the case of a lower wing and core only, the largest occupied coordinate $N$ is in the core, since some material has world height greater than one. The core contributes length at least $\ell(v)-1/k$. If $N_c$ is the least occupied core coordinate, then $N_c\le N-\ell(v)+1/k$, and the entire interval $[N_c,N]$ lies in the square tube by convexity. The reference station satisfies
$$
N_c-J_d(v)\le D(v)/2-\ell(v)+1/k,\qquad
J_d(v)-N\le D(v)/2-\ell(v).
$$
The second inequality uses $N\ge L(v)+\ell(v)$. Reflection in the longitudinal coordinate gives the same bounds on the distance when only the upper wing occurs. With no wing, the entire interval between the occupied ends is in the core and the same distance estimate holds. Thus in this higher range we may replace $H(u)/2$ by
$$
\min\bigl\{H(u)/2,\ [H(u)/2-u+1/k]_+\bigr\}.
$$
These arguments allow disconnected material sections and do not choose a different reference station at different bridge angles.

## A tail area bound at the polar bisector

Call the resulting distance bound $\delta(u)$. In bridge coordinates the horizontal position of the reference point at $s=J_d(v)$ is affine in $v$, with linear part $S O^\top+dq h^\perp{}^\top$. Here $S$ is the positive polar factor with eigenvalues $1,k$, and $q$ is the diagonal pitch correction. The existence of a core point at distance at most $\delta(u)$ along the material line puts both horizontal reference coordinates in
$$
[-|d_i|\delta(u),\ 1+|d_i|\delta(u)] .
$$
Therefore for a half difference $z$ of transverse points in the tail,
$$
|(S O^\top z)_i|\le 1/2+|d_i|\bigl(\delta(u)+|q|/\sqrt2\bigr).
\tag{1}
$$
Here the reference midpoint's slope contributes at most $|q|/\sqrt2$ because $z$ belongs to the centered material square. These two affine constraints on the same tail hold at every bridge pose to which the distance bounds apply.

Choose the forced polar bisector in the aligned-sector case. Let $\eta=|d|$. For fixed upper bound $\eta_0$ and lower bound $k_0$ on this pose's inclination, use $\delta(u)$ with $1/k$ replaced by $1/k_0$. As in the [core corner calculation](BRIDGE_ROLL.md#transverse-area-of-the-core-at-that-pose), $O^\top$ takes the square vertices to the four axes at distance $1/\sqrt2$. Write $a_i=S_{ii}$ and $b=S_{12}$. The positive part of
$$
a_i/\sqrt2-1/2-|d_i|\bigl(\delta(u)+|q|/\sqrt2\bigr)
$$
is the amount excluded at each of two opposite material corners by that row of (1). Each corner triangle has area at least the square of the excluded amount, since $a_i^2-b^2\le1$. The triangles lie in their separate quadrants. Their edge lengths are below $1/2$ by $a_i\ge k_0$, $|b|\le(1-k_0)/2$ and the maximum deficit $1/\sqrt2-1/2$. Here $k_0=9975/10000$ suffices.

The sum of the positive deficits is at least
$$
\left[\frac{1+k_0}{\sqrt2}-1-\sqrt2\eta_0\bigl(\delta(u)+|q|/\sqrt2\bigr)\right]_+ .
$$
Indeed $a_x+a_z=1+k$ and $|d_x|+|d_z|\le\sqrt2\,\eta$. Squaring this sum bounds the total removed area from below by Cauchy–Schwarz, using the two opposite triangles for each row. Brunn–Minkowski then bounds the original tail area by one minus this square. The argument centers half differences of the tail, so it does not use an independent translation for each line.

## Closing the intercept inequality at the smaller threshold

Suppose $V>1189/500$. The exact verifier excludes the opposite and different-axis signed sectors and gives $D_0<1859/500$ in the aligned branch. The assumed sector ratio and pitch give
$$
\|\nabla D\|_1/2
\le \frac{1+4001/10000}{\sqrt{1-(1001/10000)^2}\sqrt{1+(4001/10000)^2}}
<131/100 ,
$$
so $D(v)<507/100$. In particular every tail at $u\ge27/25$ satisfies the span condition $H(u)\le M+u$. For $u\ge43/20$ the paired envelope gives actual occupied span below $3999/1000$, so the sharper distance bound applies. The verified integration of (1) at $\eta_0=7/100$ contradicts $V>1189/500$. Thus the forced polar pose has $\lambda=\eta/k>7/100$.

Return to the two wing moments and the sum of headrooms in the [intercept proof](BRIDGE_INTERCEPT.md). The computed subset caps give each wing volume more than $311/5000$, and more than $657/10000$ when $k\ge47/50$. In the latter range the polar ratio exceeds $93/100$.

For $k\le47/50$, use the absolute-moment comparison there with $m=311/5000$. We have $\lambda\ge9/25$, and the resulting quadratic lower bound is
$$
D_0\ge \frac{3999}{1000}+2m-\frac{511/500}{32m}
        +\left(\frac{349}{200}-\frac1{32m}\right)\lambda^2
        -\frac{101/500}{32m}\lambda
>1859/500 .
$$
The quadratic increases on this range and its value at $9/25$ already exceeds the intercept limit.

For $k\ge47/50$, use $m=657/10000$ and the sharper central square moment. Now $\lambda\le3/8$, so both gradient norms are in $[5/8,1011/1000+3/8]$. For every such norm $R$, the test level $-R/2+\sqrt{2mR}$ lies within the range of the central square moment comparison. The function of squared norm used in the [headroom estimate](BRIDGE_INTERCEPT.md#the-lower-bound-on-the-intercept) is convex and decreasing on the square of this interval. Put
$$
U=\sqrt{511/500+(101/500)\lambda+\lambda^2}.
$$
Then $H_-+H_+>-U+2\sqrt{2mU}$ by the same Jensen argument. The new lower tilt bound gives $U>51/50$ and hence $2\sqrt{2mU}>732/1000$. The upper square-root bound $U\le1011/1000+(101/1000)\lambda+\lambda^2/2$ and $M/k\ge3999/1000+(349/200)\lambda^2$ now give
$$
D_0>\frac{3999}{1000}-\frac{1011}{1000}+\frac{732}{1000}
             +\frac65\lambda^2-\frac{101}{1000}\lambda
>1859/500 .
$$
The last quadratic is increasing from $7/100$ onwards. This also contradicts the certified upper intercept. For relaxed passing bodies, shortening and covering preserve the slightly enlarged compatible-slab conditions as in the intercept proof.

## Reproduction

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --anchored
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --anchored --alternate

| Quantity bounded above | Denominators $(299,233,587)$ | Denominators $(317,241,607)$ |
| --- | --- | --- |
| Opposite signed sectors | $0$ | $0$ |
| Different material axes | $2951950847/1250000000$ | $11807522339/5000000000$ |
| Diagonal intercept at least $1859/500$ | $237518063/100000000$ | $11875383561/5000000000$ |
| Polar bridge with transverse tilt at most $7/100$ | $23751333429/10^{10}$ | $23752200233/10^{10}$ |
| Slab subset volume at transverse ratio at least $77/100$ | $5788537521/2500000000$ | $11576904929/5000000000$ |
| Slab subset volume at transverse ratio at least $93/100$ | $1445000613/625000000$ | $1155980299/500000000$ |

The arithmetic uses the same ordinary and reversed compulsory yaws at every length from $3999/1000$ upwards. Each run independently confirms the later-angle list comparison at lengths $3999/1000$ and four. [BridgeIntercept.lean](BridgeIntercept.lean) checks the scalar constants and the two final quadratic contradictions.

## Counting the two wings together on the same material lines

The midpoint reference also controls how much the two wings can use the same transverse lines. At a bridge pose write $b_-(v),b_+(v)$ for the actual occupied lengths in the two wings on line $v$, and keep $f_\pm(v)=(H_\pm+a_\pm\cdot v)_+$ from the [intercept comparison](BRIDGE_INTERCEPT.md#the-wing-masses-at-the-forced-polar-bisector). They satisfy $b_\pm\le f_\pm$. Denote the full body's diagonal span bound by $D(v)\le H$. Let the longitudinal component of the bridge be $k>0$ and the transverse vector be $d$ of norm $\eta$. Then
$$
|A_-|+|A_+|\le
\int_Q\max(f_-(v),f_+(v))\,dv+
\frac{(w_x)_+(w_z)_+}{6(k-|q|\eta)}
\bigl[H^3-(M/k)^3\bigr]_+ ,
\tag{2}
$$
when $k>|q|\eta$. The term involving the product of the transverse components accounts only for material lines that use both wings.

For a line with $b_-(v),b_+(v)>u\ge0$, its two wings require both $w_x,w_z>0$. Between its occupied endpoints $m,N$, each of the stations where $x=0$ and $z=1$ lies at least $b_-(v)$ from the smaller end and at least $b_+(v)$ from the larger. Indeed all the lower-wing points precede either station by monotonicity, and all the upper-wing points follow either station. Their occupied lengths give these two bounds even for disconnected sections. Thus the two coordinates of the reference point satisfy
$$
|x(J_d)|\le w_x(H/2-u),\qquad
|z(J_d)-1|\le w_z(H/2-u).
$$
The reference map is affine in $v$, with linear part $P+dq(h^\perp)^\top$, where $P=S O^\top$. Since $S d=k d$ and $|\det P|=k$, its absolute determinant is at least $k-|q|\eta$. The measure of the two-wing tail in the square is therefore at most $w_x w_z(H-2u)^2/(k-|q|\eta)$.

The same line has span at least $M/k+b_-(v)+b_+(v)$, by comparing its occupied wing lengths to the two facing height boundaries. Hence this overlap tail is empty once $2u\ge H-M/k$. It is also confined to $D(v)>M/k+2u$, which allows the further upper bound by the exact diagonal-band mass of that half-plane in the material square. Integrating the rectangle bound alone gives the second term of (2). The first term bounds the integral of the larger of the two actual wing lengths, and the sum of the larger and smaller integrals is the combined wing volume.

For example, at zero transverse tilt with $k=\kappa=1$, $q=0$, $h$ a material coordinate direction and $D_0=37/10$ in $K_4$, equal headrooms give $f_-=f_+=(-3/20+h\cdot v)_+$. The two separate moment bounds each give $49/800$. Equation (2) bounds their combined volume by $49/800$ as well, because no line can use both wings at zero transverse tilt. This joint bound supplies a further restriction on small-tilt bridge poses.

## A conditional upper bound of 19/8

**Theorem.** Under the same compatible-slab assumptions as at the top of this note, a compact connected body passing $K_M$ has volume at most $19/8=2.375$. The estimate includes relaxed passages at $K_4$ with slab pitch at most $1/10$ and transverse ratio at most $2/5$.

Suppose $V>19/8$. Compare the two mandatory diagonals and their ordinary and reversed yaw ranges with this trial volume. The opposite and different-axis cases are excluded. In the aligned case the diagonal intercept satisfies $D_0<1859/500$. These are the earlier tests on the section tails with a smaller intercept box and more closely spaced integration heights. The same whole-motion label argument forces a simultaneous-wing pose with polar axes on the material square diagonals.

Let $k$ be the longitudinal component at that pose and write $\eta^2=1-k^2$. The bridge geometry gives $k>777/1000$. The retained material after deleting one of the wings is in a unit slab. The transverse ratios of the slab normals exceed $77/100$ throughout the bridge range and $93/100$ when $k\ge47/50$. The two slab subset bounds therefore force each wing to have mass more than $m$, where
$$
m=\begin{cases}
3149/50000,& k\ge47/50,\\
119/2000,&777/1000<k\le47/50 .
\end{cases}
$$
At the shared endpoint either test suffices.

Put $C=D_0-M/k$ and let $\ell_\pm$ be lower bounds on the headrooms $H_\pm$ required to carry these masses. The expected positive part increases with each absolute gradient component, by symmetry of the corresponding uniform variable and convexity. In a parameter box, obtain $\ell_\pm$ by testing the moment at upper bounds on the two absolute components. Any tested headroom whose outward moment is at most $m$ is a valid lower bound. The actual headrooms satisfy $H_\pm>\ell_\pm$. If an upper bound $\bar C$ on $C$ is at most $\ell_-+\ell_+$ the box is excluded by this inequality.

Otherwise increase one headroom so the sum is $\bar C$. This only increases the first term on the right of (2), the integral of the larger of the two capacities. Its integrand is
$$
\max(0,\ H_-+a_-\cdot v,\ \bar C-H_-+a_+\cdot v).
$$
It is convex in $H_-$ for every $v$, and the integral is convex as well. The two endpoints $H_-=\ell_-$ and $H_-=\bar C-\ell_+$ therefore bound the integral throughout the admissible interval. The endpoints use the same sum and the same gradients on the whole square. The [Lean endpoint lemma](JointWings.lean) verifies this step for integrable capacities.

### Finite enclosure

The [capacity verifier](poses/bridge_joint_wings.cpp) covers the two ranges of $\eta^2$ at the exact rational endpoints $0$, $116400/10^6$ and $396271/10^6$. The other parameters are the diagonal roll ratio $t\in[-4001/10000,4001/10000]$, the axis that carries its larger component, and $q\in[-101/1000,101/1000]$. In the first forced polar frame the [signed sector argument](BRIDGE_ROLL.md#a-signed-constraint-at-the-first-polar-bisector) gives $h=-(1,t)/\sqrt{1+t^2}$ or its transposition. Reversing the sign of $h$ would also give the same bounds, by reversing $v$, exchanging the two headrooms and replacing $q$ by $-q$.

Use $\kappa^{-1}=\sqrt{1+q^2}$ at the marked diagonal. The verifier encloses the two gradients of the wing capacities from this factor and the entries of $O d$, with $O d=((d_x-d_z)/\sqrt2,(d_x+d_z)/\sqrt2)$. An upper bound on the span $H$ in (2) is
$$
1859/500+\sqrt{1+q^2}\,\frac{1+|t|}{\sqrt{1+t^2}}.
$$
The second term of (2) is bounded by outward interval arithmetic. Its denominator stays positive since $k>777/1000$ and $\eta<63/100$. The high-inclination branch needs the joint capacity estimate. The lower-inclination branch is excluded by the headrooms alone.

For each endpoint integral replace each uncertain coefficient by the midpoint of its interval. Increase the constant by half the sum of the two worst coefficient errors. This gives a pointwise majorant on $Q$. On a dyadic square, the maximum of the two affines and zero is convex, so its average is bounded by the average of its values at the four corners. Indeed at an interior point use the product of the two linear interpolation weights, each in $[0,1]$, then integrate those weights. If a single affine form attains the maximum at all four corners, its linear inequalities persist throughout the square and this quadrature is exact. The verifier subdivides only when the maximizing form changes, using terminal square side $1/64$ or $1/128$. The final division rounds the integral up. It discards a parameter box when the maximum of the two endpoint integrals plus the overlap term is at most $2m$. Otherwise it bisects the box with both endpoints included.

Together these inequalities contradict $V>19/8$. For the relaxed statement, shorten and cover the body as in the [left-limit argument](../extremal/RELAXATION.md). The resulting bodies contain scales of the original body approaching one. Every compatible slab normal of these bodies approaches the compatible-normal set of the original body, by continuity of directional width and compactness of the sphere. The strict margins from $1/10$ to $1001/10000$ and $2/5$ to $4001/10000$ ensure the required slab bounds throughout a sufficiently close sequence. Keeping the entrance coordinates fixed in the scaled fits gives the same material frame for these normal bounds.

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --joint
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --joint --alternate
    lake env lean results/orourke-3d-sofa/upper/JointWings.lean

| Quantity bounded above | Denominators $(299,233,587)$ | Denominators $(317,241,607)$ |
| --- | --- | --- |
| Opposite signed sectors | $0$ | $0$ |
| Different material axes | $2951950847/1250000000$ | $11807522339/5000000000$ |
| Diagonal intercept at least $1859/500$ | $2968186727/1250000000$ | $11872234999/5000000000$ |
| Slab subset with ratio at least $77/100$ | $5788537521/2500000000$ | $11576904929/5000000000$ |
| Slab subset with ratio at least $93/100$ | $1445000613/625000000$ | $1155980299/500000000$ |

The high-inclination covers visit 370,478 and 372,052 boxes, respectively. The highest joint-capacity leaf bound in each cover is $125960/10^6$. The remaining lower-inclination covers complete in 872 and 744 boxes, using only the individual headrooms. Both programs run all tests from the same initial compatible-slab assumptions.

## Comparing the core and both wings at the same pose

**Theorem.** Under the same compatible-slab assumptions, the volume is at most $2373/1000=2.373$ for $M\ge3999/1000$. The relaxed statement at $K_4$ also holds with the stricter bounds $1/10$ and $2/5$.

At the compulsory polar bisector, let $B_c$ be the part of the body in the square tube $0\le x,z\le1$. The rest of the body is the disjoint pair of exterior wings. Write $\ell_c(v)$ for the occupied length of $B_c$ along the material line $v$. A line with $\ell_c(v)>u$ has a pair of outermost core points on it, separated by at least $\ell_c(v)$. If $j(v)$ is their midpoint in $s$, then $|j(v)-J_d(v)|\le(D(v)-\ell_c(v))/2$. If $u$ is at least the upper bound $c$ on one diagonal window length, the line uses both windows. Their unoccupied end lengths sum to at most $2c-\ell_c(v)$, giving also $|j(v)-J_d(v)|\le(2c-\ell_c(v))/2$. This reasoning uses the occupied length of the core alone and permits arbitrary gaps along its lines.

For $i=x,z$ let $A_i(v)$ be the horizontal coordinate of the point at $J_d(v)$, minus $1/2$. Both core endpoints satisfy the $i$-th slab and their change in that coordinate equals $|d_i|$ times their separation. Consequently
$$
|A_i(v)|\le 1/2+|d_i|(D(v)/2-u)
$$
on the tail. If $u\ge c$, the inequality with $c$ in place of $D(v)/2$ holds as well. The linear part of $A_i$ is the $i$-th row of $S O^\top+dq(h^\perp)^\top$. For transverse points $v,v'$ in the tail, use $m=(v+v')/2$ and $z=(v-v')/2$. Write $D(v)=D_0+2g\cdot v$ with $g=h/\kappa$. Since $|m_j|+|z_j|\le1/2$ in the square, subtracting the affine coordinates and applying their two width bounds gives
$$
 |(S O^\top z)_i|+|d_i|(|g_1||z_1|+|g_2||z_2|)
 \le 1/2+|d_i|\left((D_0+|g_1|+|g_2|)/2-u+|q|/\sqrt2\right).
\tag{3}
$$
The pitch correction uses $|z|\le1/\sqrt2$. The same inequality before substituting the coordinate budgets gives the simpler strip with right side $1/2+|d_i|(\min\{H/2,c\}-u+|q|/\sqrt2)$, omitting $c$ when $u<c$. [Lean inequality](JointWings.lean)

At the two opposite material vertices whose polar images lie on world axis $i$, the term involving $g$ in (3) cancels exactly the $\ell^1$ width term on the right. Put $a_i=S_{ii}=1-d_i^2/(1+k)$ and
$$
\delta_i=\max\left(0,\min\left\{
1/\sqrt2-1/2,\quad
a_i/\sqrt2-1/2-|d_i|(D_0/2-u+|q|/\sqrt2)\right\}\right).
$$
The triangle cut of height $\delta_i$ at each of these vertices has edge slopes $(a_i\pm S_{12})/\sqrt2+|d_i||g_j|$ with the appropriate pairing of signs and $j$. Both slopes exceed $(3k-1)/(2\sqrt2)$. The cut remains in its own quadrant since $\delta_i\le1/\sqrt2-1/2$ and $k>777/1000$. The product of the slopes is at most $(a_i/\sqrt2+|d_i|\|g\|_1/2)^2$ by their arithmetic mean. Thus the total area removed by the opposite cuts is at least $\delta_i^2/(a_i/\sqrt2+|d_i|\|g\|_1/2)^2$. The simpler strip gives two cuts at the same corners using its own deficit and a slope product at most $1/2$. Keep the greater loss for each axis. These two pairs use distinct quadrants. Brunn–Minkowski bounds the area of the original tail by the area of its half-difference set, to which all these inequalities apply.

With $V>2373/1000$, the section verifier excludes the two other relative sectors and gives $D_0<1863/500$ in the aligned sector. At the forced polar pose each wing exceeds $3049/50000$ if $k\ge47/50$ and $23/400$ for the remaining range. The capacity program uses the shared-headroom estimate (2) and the sum of the separate moment bounds. That sum is also convex on the interval of permissible headroom splits, so the same two endpoints bound it. Keep the smaller capacity bound. In each parameter box a contradiction follows if the joint wing capacity is at most twice the required individual mass, or if this joint capacity plus the integrated core bound is at most $2373/1000$. Boxes in the lower-inclination branch already fail the headroom sum.

The core integral uses groups of four consecutive height steps of the prior tail. On each group, take the smaller of the integrated prior bound and the group's length times the new area cap at its left endpoint. The latter is valid on the whole group by monotonicity of the true section tail. The code rounds deficits and area losses down and sums volumes upwards. All bounds for the core and both wings use the same parameter box. Shortening and covering give the relaxed statement as in the preceding proof.

The implemented cuts keep the exact pitch correction in the pulled-back wall rows. Write $a_x=S_{11}$, $a_z=S_{22}$ and $b=S_{12}$. For the quadrant of the positive $x$ vertex, the two slopes for the strip are
$$
\big((a_x-b)/\sqrt2-d_x q h_2,\ (a_x+b)/\sqrt2+d_x q h_1\big).
$$
For the quadrant of the positive $z$ vertex, whose first coordinate is negative, the slopes are
$$
\big((a_z-b)/\sqrt2+d_z q h_2,\ (a_z+b)/\sqrt2+d_z q h_1\big).
$$
The peak in each case is half the sum of the two slopes. Use this peak in the deficit and omit the separate $|q|/\sqrt2$ error. In the coupled bound (3) the two additional slopes are $|d_i||g_j|$. The verifier limits the cut height to at most half each lower enclosed strip slope, so both kinds of cuts stay in their respective quadrants. It uses the products of outward upper slope bounds to bound the area from below. A box without a positive lower slope gets no cut for that quadrant.

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --core
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --core --alternate

The two angular partitions bound the large-intercept case above by $5931293929/2500000000$ and $11862073549/5000000000$. Their high-inclination covers visit 46,184 and 39,450 boxes. Of the leaves in these covers, 9,342 and 7,555 use the comparison with the core. The remaining lower-inclination covers visit 1,144 and 1,032 boxes. The slab mass and sector caps are the same rational values in the preceding table, now compared with the smaller trial volume.

## Allowing greater compatible-slab pitch

**Theorem.** For $M\ge3999/1000$, the volume of a compact connected passing body is at most $297/125=2.376$ if every compatible slab has longitudinal normal magnitude at most $1101/10000$ and transverse ratio at most $4001/10000$. The corresponding bounds $11/100$ and $2/5$ suffice for relaxed passage at $K_4$.

The initial tests at volume $297/125$ still exclude opposite and different-axis sectors at the enlarged pitch. In the remaining aligned sector the new calculation keeps the upper bound for $D_0$ as a function of the diagonal's absolute roll ratio $|t|$. For each outward box of the diagonal gradient, visit the possible intercept intervals in descending order. Use the integrated upper bound for that interval, as in the fixed-intercept test. Once an interval survives, its upper endpoint bounds the true intercept for that gradient box. All greater intervals in the box have already been tested. A gradient box with no surviving interval can be left out. Enclose the ratio for each such box by dividing its smaller transverse component interval by its larger one, with positive denominators. The forced polar pose has the same material roll ratio for the marked diagonal even after changing to the signed polar frame. When testing a box for that pose, take the greatest intercept bound among the surviving ratio intervals that overlap it.

The [verifier](poses/bridge_intercept.py) uses this bound in the wing headroom sum and the core corner cuts. The corresponding pitch correction satisfies $|q|<111/1000$. The wing masses are each greater than $603/10000$ for $k\ge47/50$ and $569/10000$ for the lower range. Use the exact signed wall slopes and the integral comparison above. To include relaxed passage at four, the inward clearance and compatible-normal limit arguments apply with $11/100<1101/10000$.

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --wide
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --wide --alternate

| Quantity bounded above | Denominators $(299,233,587)$ | Denominators $(317,241,607)$ |
| --- | --- | --- |
| Opposite signed sectors | $0$ | $0$ |
| Different material axes | $5911179519/2500000000$ | $11822045089/5000000000$ |
| Largest intercept in the roll profile | $93197/25000$ | $93237/25000$ |
| Slab subset with ratio at least $77/100$ | $5797647271/2500000000$ | $11594979629/5000000000$ |
| Slab subset with ratio at least $93/100$ | $2894572751/1250000000$ | $1157793849/500000000$ |

The two roll profiles have 92 and 94 bands. The high-inclination covers visit 63,390 and 186,840 boxes. The lower-inclination covers visit 1,192 and 1,256 boxes.

## The lower intercept forced by the wings also cuts the core

**Theorem.** For $M\ge3999/1000$, the volume is at most $473/200=2.365$ when every compatible slab has pitch at most $1001/10000$ and transverse ratio at most $4001/10000$. For relaxed passage at $K_4$, use the bounds $1/10$ and $2/5$.

At a compulsory polar bisector and a level $u\ge c$, take a core line of length $\ell_c(v)>u$ and write its missed outer lengths as $r_-=m-L(v)$ and $r_+=R(v)-N$, with $m,N$ the occupied core extrema. Both windows are used, so $0\le r_\pm\le r_-+r_+\le2c-\ell_c(v)$. In either world slab, comparing its two walls directly with $m$ and $N$ gives the additional bound
$$
 |A_i(v)|+|d_i|D(v)/2\le 1/2+|d_i|(2c-u).
$$
For example, if $d_i>0$, use $N=J_d(v)+D(v)/2-r_+$ at the upper wall and $m=J_d(v)-D(v)/2+r_-$ at the lower one. A negative component exchanges the roles of the two endpoints.

With $m_0=(v+v')/2$ and $z=(v-v')/2$, the difference of the two affine coordinates obeys
$$
 |A_i(v)-A_i(v')|\le 1+|d_i|(4c-2u-D(m_0)).
$$
Now use $D(m_0)\ge D_0-\|g\|_1+2\sum_j|g_j||z_j|$, from the coordinate budgets of the square. This gives the same augmented slopes as (3), with $2c-u-D_0/2$ as the corner margin. The checker can use the smaller of this margin and $D_0/2-u$, applying a lower intercept to the first expression and an upper intercept to the second. For the lower intercept use $M/k+\ell_-+\ell_+$ from the required positive wing masses. For the upper intercept use the roll profile from the preceding proof.

The loss at each material corner uses the exact signed slab slopes given above. A height up to half the smaller of those signed slopes stays in that quadrant. It is therefore sufficient to cap the deficits at the corresponding outward lower bounds on these half slopes. Both the simple and augmented corner triangles use this restriction.

At the trial value $473/200$ the required mass in each wing is more than $2649/50000$ in the higher-inclination range and $99/2000$ in the lower-inclination range. The two signed sector tests and these slab subset caps are unchanged from the table for $19/8$ above. The roll profiles at this trial value have 92 and 94 bands and maximum intercepts $93907/25000$ and $187809/50000$ respectively. The high-inclination covers visit 10,284 and 8,588 boxes, and the other covers visit 1,968 and 1,424. The common-pose test of the core and wings completes both runs. [Lean corner comparison using the lower intercept](JointWings.lean)

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 473/200
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 473/200 --alternate

With the same slab assumptions, $47/20=2.35$ is also an upper bound. Use both perpendicular strips at the crossed diagonals to remove that branch. At trial volume $47/20$ the two crossed caps are $2924285969/1250000000$ and $2924228707/1250000000$. For the surviving aligned sector the required individual wing masses are more than $1899/50000$ and $69/2000$ in the higher- and lower-inclination ranges. Their upper diagonal intercept profiles attain caps $95209/25000$ and $380807/100000$. The two covers with the lower intercept have 462,546 and 325,384 boxes in the higher range, and 6,088 and 4,616 in the lower range. Both complete with the same exact corner and headroom comparisons.

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 47/20
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 47/20 --alternate

### Wider ranges of slab directions

The two-intercept argument also gives these alternative sufficient assumptions for the indicated trial volumes.

| Trial upper bound | Compatible slab pitch | Transverse ratio | Minimum wing mass for $k\ge47/50$ | Minimum wing mass for $k<47/50$ |
| --- | --- | --- | --- | --- |
| $237/100$ | $1201/10000$ | $5001/10000$ | $19/500$ | $69/2000$ |
| $2373/1000$ | $1201/10000$ | $5001/10000$ | $1/25$ | $37/1000$ |
| $297/125$ | $1185/10000$ | $5001/10000$ | $11/250$ | $1/25$ |
| $1189/500$ | $1201/10000$ | $4001/10000$ | $2917/50000$ | $549/10000$ |

These ordinary-passage results hold for $M\ge3999/1000$. For relaxed passage at four, each pitch and ratio can use the inward margin of $1/10000$. The label argument still forces a polar bisector at the larger transverse ratio. The tangent of its polar error is at most $1/\sqrt{48}<1/6$, and $(5001/10000+1/6)/(1-(5001/10000)/6)<1$. The ratio also remains small enough for the continuous sector labels inside each elbow. To exclude crossed sectors in the two runs with the larger ratio, use the extra strips from both marked diagonals' own unit slabs. [Marked slab comparison](JOINT_TURNS.md#the-unit-slab-at-a-diagonal-supplies-its-own-perpendicular-strip)

| Trial upper bound | Crossed caps | Largest diagonal intercepts | Boxes at higher inclination | Boxes at lower inclination |
| --- | --- | --- | --- | --- |
| $237/100$ | $2362713513/1000000000$, $5906892909/2500000000$ | $188747/50000$, $377651/100000$ | 85,296, 76,688 | 6,440, 5,976 |
| $2373/1000$ | $2362713513/1000000000$, $5906892909/2500000000$ | $376447/100000$, $47077/12500$ | 47,818, 42,362 | 5,104, 5,064 |
| $297/125$ | $5905539453/2500000000$, $1476406201/625000000$ | $375171/100000$, $375157/100000$ | 23,838, 19,862 | 3,840, 4,120 |
| $1189/500$ | $2367770051/1000000000$, $184977029/78125000$ | $186827/50000$, $186933/50000$ | 6,396, 5,300 | 1,584, 1,424 |

The entries in each pair use partitions $(299,233,587)$ and $(317,241,607)$ in that order.

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 237/100
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 237/100 --alternate
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 2373/1000
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 2373/1000 --alternate
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 297/125
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 297/125 --alternate
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 1189/500
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 1189/500 --alternate

### Using the inclination from the end bands

Under compatible slab pitch at most $3149/25000$ and transverse ratio at most $5001/10000$, the same proof gives the lower trial upper bound $2369/1000$. This conclusion holds for ordinary passages at $M\ge3999/1000$. Include compulsory yaws through $\pi/3$ under the trial volume. At the forced polar bisector the inclination has $k>43/50$, so the last squared transverse tilt is at most $1-(43/50)^2=2604/10000$. Both projected slab ratios exceed $171/200$ at this pose. For $k\ge47/50$ the earlier bound of $93/100$ still applies. Deleting the corresponding wing puts the remaining material in that slab. The two slab subset caps therefore imply wing mass above $69/2000$ when $k<47/50$ and above $19/500$ when $k\ge47/50$. [Compulsory yaws and bridge inclination](END_BANDS.md#exact-replay) · [Sector continuation](BRIDGE_ROLL.md#a-wider-sector-at-volume-at-least-237100)

The two covers exclude opposite signs with cap zero and different axes with caps $11794189859/5000000000$ and $589515273/250000000$. The diagonal span profiles have 112 and 116 roll bands, with upper intercepts $23679/6250$ and $94709/25000$. The combinations of the core and two wings complete the high-inclination covers in 147,790 and 136,432 boxes. The lower-inclination covers use 6,320 and 6,512 boxes.

    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 2369/1000
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 2369/1000 --alternate
