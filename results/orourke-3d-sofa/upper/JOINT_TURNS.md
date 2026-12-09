# Joint section bounds at the two turns

Every compact connected body traversing $K_M$ for $M\ge3999/1000$ has volume at most $47/20=2.35$. The two elbow portions restrict the same material body. The estimates below compare several bands on the same section tail and use the entire motion between selected yaws. The additional angles from the first-crossing theorem restrict the compatible slab directions tightly enough to compare the core and both wings of a compulsory bridge pose. [Universal chord proof](#the-upper-bound-4720-from-the-universal-chord) · [First-crossing theorem](FIRST_CROSSING.md) · [Absolute bridge proof](BRIDGE_ABSOLUTE.md) · [Exact verifier](poses/verify_staged.py)

## Four comparisons in one transverse square

Keep the entrance material coordinates $(s,v)\in\mathbb R\times Q$, where $Q=[-1/2,1/2]^2$, and let $\ell(v)$ be the length of the section along $s$. Fix two compulsory poses $i,j$. In the original material coordinate, write their outer endpoints as $L_i,R_i$ and $L_j,R_j$. The windows have left and right lengths $a_i,b_i$ and $a_j,b_j$. At each pose the section lies in $[L,R]$ and in the union of $[L,L+a]$ and $[R-b,R]$. Put $T_i=a_i+b_i$, $T_j=a_j+b_j$.

The [mixed window and common endpoint lemmas](MIXED_TIMES.md) give the following strips. Every row whose cutoff is at most $u$ is a necessary restriction on the set $\{\ell>u\}$. Each strip has width $T_i+T_j-2u$ in the indicated affine coordinate.

| Affine coordinate | Cutoff |
| --- | --- |
| $R_j-L_i$ | $b_i+a_j$ |
| $L_j-L_i$ | $\max(b_i,b_j)$ |
| $R_j-R_i$ | $\max(a_i,a_j)$ |
| $L_j-R_i$ | $a_i+b_j$ |

For the rows with a common endpoint, the same section minimum or maximum bounds both endpoints. For the mixed rows, the two omitted windows are too short to hold the entire section. The length in the remaining window intersection then supplies the second bound on the affine coordinate. The interval inequalities are [checked in Lean](MixedWindow.lean).

In a lower-elbow pose with positive yaw $\alpha_i$, put $A_i=\cot(\alpha_i)/\kappa_i$ and $B_i=\tan(\alpha_i)/\kappa_i$, where $\kappa_i$ is the horizontal component of the transported axis. The left and right endpoints have gradients $-A_i h_i+q_i k_i$ and $B_i h_i+q_i k_i$. Here $h_i,k_i$ are orthonormal in the material transverse plane and $q_i$ is signed pitch divided by $\kappa_i$. For the reverse elbow the directed longitudinal coordinate is $-s$. Convert its windows to the original coordinate by exchanging $a_j,b_j$ and $A_j,B_j$, and reversing the sign of its pitch correction. The signed-axis argument guarantees that this reversal is valid for high-volume passages. [Longitudinal sign](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns)

Suppose every compatible unit slab has longitudinal component at most $p_*$ in absolute value. At the endpoint, the $x$ and $y$ exit walls give $|w_x|,|w_y|\le p_*$ for the transported entrance direction $w$. Hence the starting reverse yaw has absolute sine at most $p_*/\sqrt{1-p_*^2}$. The [first-height test](SLAB_REFINEMENT.md#compulsory-yaw-angles-from-a-square-width) gives every positive yaw above this starting bound and below its upper forced angle. Thus the same list of yaws can be used in reverse after retaining only those above the starting bound.

## Area and the relative angle

For a fixed pair of poses, let $e$ be the difference of their pitch contributions. The four gradients above are
$$
A_i h_i+B_j h_j+e,\qquad A_i h_i-A_j h_j+e,\qquad
-B_i h_i+B_j h_j+e,\qquad -B_i h_i-A_j h_j+e.
$$
The verifier uses an enclosure of $\cos\theta=h_i\cdot h_j$. The endpoints of this enclosure give outward bounds for the sine magnitude as well.

For an unperturbed gradient $x h_i\pm y h_j$, use $x^2+y^2\pm2xy\cos\theta$. With a nonnegative cosine coefficient the lower coefficient endpoints minimize this quadratic. With a negative cosine coefficient the minimum on the positive rectangle of $x,y$ occurs on one of its lower edges, by scaling towards the origin. Along either edge the minimum is at the stationary value clamped to the interval. The usual triangle inequality subtracts at most $|q_i|+|q_j|$ from the norm. A second estimate uses the perpendicularity of each pitch correction to its own $h$. The squared norm of the full gradient is at least the unperturbed squared norm minus
$$
2\bigl(x|q_j|+y|q_i|\bigr)|\sin\theta|.
$$
The verifier takes the larger of these two lower bounds for the full norm.

For instance, if the first two bands are both active, their gradient difference is exactly $(A_j+B_j)h_j$. The absolute determinant of their normals is at least
$$
(A_j+B_j)\max\{0,A_i|\sin\theta|-|q_i\cos\theta|-|q_j|\}.
$$
The other pairs with a shared endpoint give the same formula after exchanging the corresponding coefficients. Divide the product of the two widths by the determinant lower bound to bound the area in $Q$. This follows by applying the two linear coordinates on the plane and bounding the image by a rectangle. Each separate band also has the [unit-square concentration cap](POSES.md#5-a-sharper-finite-certificate). Minimize these area bounds for each relative-angle bin and take the maximum across bins. Zero determinant lower bounds are omitted. This calculation uses the same relative angle for all the bands from one pair of poses. [Determinant and scalar identities checked in Lean](JointBands.lean)

### A common budget for the two ends

At a tail level $u$ above the length of either window at a pose $i$, both windows contribute material. For occupied endpoints $m,N$, put $d_i^-=m-L_i$ and $d_i^+=R_i-N$. They are nonnegative and $d_i^-+d_i^+\le T_i-\ell<T_i-u$. Thus each ordered pair of missing lengths lies in a nonnegative triangle of leg $T_i-u$.

For two points in the tail, take the half-difference of the two missing-length pairs at pose $i$. Each coordinate and their sum have absolute value at most $(T_i-u)/2$. Subtract the result for pose $j$. With $W=T_i+T_j-2u$, the centered differences of $L_j-L_i$ and $R_i-R_j$ therefore lie in the hexagon
$$
|x|\le W/2,\qquad |y|\le W/2,\qquad |x+y|\le W/2 .
$$
The common material endpoints cancel. The centered sum is the difference of the two actual outer spans $R_i-L_i$ and $R_j-L_j$. Its affine gradient is $(A_i+B_i)h_i-(A_j+B_j)h_j$, with no pitch correction. [Scalar budget identities](JointBands.lean)

The hexagon has area $3W^2/4$, by removing its two corner triangles from the square. Its two endpoint-coordinate gradients can be taken with either sign for the Jacobian bound. In the signs used earlier, set $U=A_i h_i-A_j h_j+e$ and $V=-B_i h_i+B_j h_j+e$. Then
$$
\det(U,V)=(A_iB_j-A_jB_i)\det(h_i,h_j)
          +\det((A_i+B_i)h_i-(A_j+B_j)h_j,e).
$$
Use the product interval for the first coefficient and the lower sine bound. Subtract at most
$(A_i+B_i)(|q_i|+|q_j||\cos\theta|)+(A_j+B_j)(|q_j|+|q_i||\cos\theta|)$
for the absolute correction. The remaining determinant lower bound and the hexagon area bound the tail by Brunn–Minkowski. The verifier's optional `--loss-bands` applies these two extra bounds whenever both common endpoint bands are active.

### Eliminating both endpoints across several poses

At fixed tail level $u$, retain any finite collection of poses at which both windows must contribute. Write $\ell_i=\nabla L_i$, $r_i=\nabla R_i$, $d_i=r_i-\ell_i$, and $s_i=(T_i-u)/2$. For a half-difference $w$ of two points in the tail, let $a,b$ be the corresponding half-differences of the two occupied material endpoints. The common budgets give
$$
|a-\ell_i\cdot w|\le s_i,\qquad
|b-r_i\cdot w|\le s_i,\qquad
|b-a-d_i\cdot w|\le s_i .
$$
There is a pair $(a,b)$ satisfying all these inequalities exactly when the following centered bands hold.

* For every pair of poses, the two left, two right and two span centers differ in absolute value by at most $s_i+s_j$, each in its own coordinate.
* For every triple, $|(r_i-\ell_j-d_k)\cdot w|\le s_i+s_j+s_k$.

For the proof, the first condition says that the allowed values of $a$, of $b$, and of $b-a$ are each a nonempty closed interval. The set of actual differences between the first two intervals has endpoints given by subtracting opposite endpoints of those intervals. Its intersection with the third interval is nonempty exactly when their opposite ends overlap. Writing those inequalities before the respective maximum and minimum gives the triple condition. [Interval elimination in Lean](JointBands.lean)

This gives an exact elimination of the two auxiliary endpoints in the half-difference relaxation. It keeps all the constraints in one transverse plane and uses the same orientations everywhere in the integral. The triple gradients involve $d_k$, whose pitch correction cancels. The current numerical verifier uses the pair budgets and their hexagon area.

## The diagonal band in a slab test

At the projected diagonal, the window lengths are equal. Write $c$ for an upper bound on either length. The midline gradient is $\nabla J=q_d k_d$, perpendicular to the difference gradient $(2/\kappa_d)h_d$. The single-pose cutoff in the [orientation section estimate](POSES.md#5-a-sharper-finite-certificate) gives a band with unit gradient $h_d$ of width at most $(2c+T_j-2u)/2$ when $u\ge\max(c,\min(c,a_j)+\min(c,b_j))$. Here every length may be replaced by its upper enclosure.

For a compatible slab normal with longitudinal component $p$ and nonzero transverse component $k h_0$, the midpoint estimate gives another band with gradient $g=k h_0+p q_d k_d$ and width $1+p(2c-2u)$ for $u\ge c$. Fix a bin for $\eta=|h_0\cdot k_d|$. The determinant with $h_d$ is at least $k_{\mathrm{lo}}\eta_{\mathrm{lo}}-E$, where $E$ bounds $|p q_d|$. The norm squared of $g$ is at least the minimum of
$$
k_{\mathrm{lo}}^2+e^2-2k_{\mathrm{lo}}\eta_{\mathrm{hi}}e
\qquad (0\le e\le E)
$$
when $k_{\mathrm{lo}}\ge E$. In this case the squared norm bound increases with the base norm $k$ before the replacement by $k_{\mathrm{lo}}$. Combining the norm and determinant estimates prevents maximal norm cancellation and near-parallel strips from being assigned to the same angle bin. The same $\eta$ bin covers the entire tail integral.

For the sector test, let $r$ be a lower bound on the ratio of the smaller to the larger absolute component of $h_0$. Let $z$ be its coordinate sign vector. Then $z\cdot h_0\ge(1+r)/\sqrt{1+r^2}$, and the angle between $z/\sqrt2$ and $h_0$ has sine at most $(1-r)/\sqrt{2(1+r^2)}$. Consequently
$$
\|g\|_1\ge z\cdot g
\ge k_{\mathrm{lo}}\frac{1+r}{\sqrt{1+r^2}}
-E\sqrt2\min\left(1,\eta_{\mathrm{hi}}+\frac{1-r}{\sqrt{2(1+r^2)}}\right).
$$
For a linear coordinate with absolute coefficient sum at least $L$, a band of width $W\le L$ cuts square area at most $1-(1-W/L)^2$. To see this, center the band and write the actual absolute coefficients as $a\ge b$. When $W\ge a-b$, two triangular tails give missing mass $(a+b-W)^2/(4ab)\ge(1-W/(a+b))^2$. When $W\le a-b$, the mass is $W/a$ and the same cap follows from $b(a-b)\ge0$. This includes $b=0$. The proof applies also to the undisturbed span band at small $u$.

### Retaining both endpoints in a slab

At the diagonal pose write $L,R$ for the outer endpoints, $J=(L+R)/2$, and $C$ for the sum of the two actual window lengths. Let $m,N$ be the occupied endpoints of a section of length $\ell>u\ge C/2$. Both windows contribute. The missed portions at the two ends give $(m-L)+(R-N)\le C-\ell$. We also have $\ell\le N-m$. For a slab $|ps+k h_0\cdot v-b|\le1/2$, with $p\ge0$, put $G=pJ+k h_0\cdot v-b$. The four outer bounds on $L,R$ give
$$
\begin{aligned}
-1/2-p(C-\ell)&\le pL+k h_0\cdot v-b\le 1/2-p\ell,\\
-1/2+p\ell&\le pR+k h_0\cdot v-b\le 1/2+p(C-\ell).
\end{aligned}
$$
Intersecting these two bands yields the diamond
$$
|G|+\frac p2|R-L-C|\le\frac{1+p(C-2\ell)}2\le\frac{W}2,\qquad W=1+p(2c-2u),
$$
where $c$ bounds either diagonal window length. [Endpoint calculation in Lean](JointBands.lean)

Write $\gamma=p/\kappa_d$, so the affine coordinate $p(R-L-C)/2$ has gradient $\gamma h_d$. The two strip normals are $g\pm\gamma h_d$, with $g=\nabla G$. At least one has squared norm at least $|g|^2+\gamma^2$, by averaging. With the sign vector $z$ from the sector test, the larger absolute projection of the two normals on $z$ is $|z\cdot g|+\gamma|z\cdot h_d|$. If the angle from $z/\sqrt2$ to $h_0$ has sine at most $s_0$, then
$$
|z\cdot h_d|\ge\max\left(0,\frac{1+r}{\sqrt{1+r^2}}\sqrt{1-\eta^2}-\sqrt2 s_0\eta\right),\quad
\eta=|h_0\cdot k_d|.
$$
This follows by resolving $z$ along $h_0$ and its perpendicular. The increased norm and coefficient-sum bounds feed the same concentration formulas.

Let $D>0$ be a lower bound on $|\det(g,h_d)|$, and $H$ a bound on the width of the independent strip in direction $h_d$, taking $H=\sqrt2$ if only the square bounds that direction. The centered versions of the diamond and strip maximize their joint area in the centered square. Indeed, the half-difference set of any intersection lies in the centered constraints, and has at least the original area by Brunn–Minkowski. Use the coordinates $(h_d\cdot v,g\cdot v)$ and integrate the diamond's width along the second coordinate. The result is at most $(WH'-\gamma H'^2/2)/D$, with $H'=\min(H,W/\gamma)$ for $\gamma>0$ and $H'=H$ for $\gamma=0$. The checker rounds $W,H$ upwards and $\gamma,D$ downwards. The integrated area increases in $W,H$ and decreases in $\gamma,D$. It evaluates both cases with integer arithmetic in `diamond_cap`.

### Using the point in the corner cube

At the projected diagonal neither individual arm contains volume greater than $\sqrt2$, by the [two-tube estimate](README.md#deriving-the-two-inputs). Thus if $V>T>\sqrt2$, connectedness gives a material point in the corner cube. Write $v_*$ for its transverse coordinates. At that point both windows contain the longitudinal coordinate, so $(R-L)(v_*)\le2c_{\rm true}$ where $c_{\rm true}=\sqrt2/\kappa_d$. The gradient of $R-L$ is $(2/\kappa_d)h_d$. As $|h_d\cdot v_*|\le\sqrt2/2$, its intercept satisfies $R(0)-L(0)\le3c_{\rm true}\le3c$.

This also improves the global span bound if $|w_z|\le\sqrt2-1$ at the diagonal. The full span is at most $R(0)-L(0)+(\|\nabla R\|_1+\|\nabla L\|_1)/2$. In square coordinates, let $a\ge b\ge0$ be the absolute components of $h_d$. The last half-sum is
$$
\frac{\max(a,|w_z|b)+\max(b,|w_z|a)}{\kappa_d}\le\frac{\sqrt2}{\kappa_d}=c_{\rm true}.
$$
The numerator is at most $\max(a+b,(1+|w_z|)a)\le\sqrt2$. Hence the slab test can use $4c$ in place of six whenever it is smaller and the known pitch limit guarantees the hypothesis. [Square coefficient check in Lean](JointBands.lean)

The intercept estimate supplies another area bound even for thresholds below $c$. Any section of length greater than $u$ contained in the unit slab satisfies
$$
pL(v)+k h_0\cdot v-b\le 1/2-pu,\qquad
pR(v)+k h_0\cdot v-b\ge -1/2+pu.
$$
These follow by comparing its span with the distance from $L$ to the far side of the slab and from the near side of the slab to $R$. They are two one-sided inequalities with signed normals $g_-$ and $-g_+$, where $g_\pm=g\pm(p/\kappa_d)h_d$ as above. The sum of the right-hand intercepts is at most $W_0=1+p(3c-2u)$. Therefore the sum of their deficits from the respective maxima on the square is at least $(\|g_-\|_1+\|g_+\|_1)/2-W_0\ge\|g\|_1-W_0$.

Suppose the two normals $g_-,g_+$ have matching coordinate signs and all absolute components are at least $m>0$. Let $\Delta=\max(0,\min(m,\|g\|_1-W_0))$. Clip each positive deficit at $\Delta$. The two clipped deficits still sum to at least $\Delta$. They determine excluded triangles inside opposite halves of the square, since each clipped deficit is at most the smaller absolute component of its normal. A deficit of size $\delta$ contributes area $\delta^2/(2|g_1g_2|)\ge\delta^2/\|g\|^2$ for its normal. Cauchy–Schwarz gives a combined excluded area of at least
$$
\frac{\Delta^2}{\|g_-\|^2+\|g_+\|^2}.
$$
The sector test has $g=k h_0+e$ with $|e|\le E$ and $\Gamma$ bounding $p/\kappa_d$. It uses $k r/\sqrt{1+r^2}-E-\Gamma$ for $m$ when this is positive and $k(1+r)/\sqrt{1+r^2}-\sqrt2 E$ for the coefficient sum. The denominator above is at most $2((k+E)^2+\Gamma^2)$. The code rounds the corresponding lower bounds down and upper bounds up, and takes the minimum with the existing slab caps.

### Clipping the joint strips for a bisector normal

The sector step at ratio one tests a unit-slab normal whose two absolute transverse coordinates are equal. Square reflections let us take $h_0=(1,1)/\sqrt2$. The diagonal's transverse direction $h_d$ can have either sign pattern relative to this bisector. Swapping the square axes and replacing $h_d$ by $-h_d$ reduce the tests to $h_d=(a,b)$ and $(a,-b)$ using the retained boxes of absolute components. The possible sign of $k_d$ is included with the signed coefficient $\omega=p\,w_z/\kappa_d$. The two endpoint normals for the diamond are
$$
g_\pm=k h_0+\omega k_d\pm\Gamma h_d,
\qquad \Gamma=p/\kappa_d=\sqrt{p^2+\omega^2}.
$$
Cover the pitch and roll by their existing closed boxes. Within each, split the interval of $\omega$ when its volume cap reaches the trial threshold. These enclosures retain the same orientation choices across the entire integral.

At a given threshold the half-difference set of the true section tail lies in the **centered intersection** of the global span strip, both diamond strips, and the separate diagonal strip whenever its cutoff is met. Brunn–Minkowski bounds the actual tail area by the area of this centered intersection with the material square. Replace each uncertain normal by the midpoint of an enclosing coefficient box and enlarge the strip width by the sum of the two coordinate errors. The material coordinates have absolute values at most $1/2$, so this enlarges every strip outwards. The one-sided corner estimate is available separately at every threshold. It uses the component intervals of $g_\pm$ and $R(0)-L(0)\le\min(3c,2c+\|h_d\|_1/\kappa_d)$.

The [polygon verifier](poses/bisector_polygon.cpp) enumerates vertices as pair intersections of bounding lines with integer coefficients. It checks each candidate against all half-planes by multiplying integers. The origin is interior whenever the strip widths are positive. The verifier orders the vertices around it by exact cross products, then applies the shoelace formula, rounding each contribution outward. A grouped height step takes the cap at its leftmost height and the sum of the widths in the group. This still bounds the integral of the nonincreasing true tail. A bisector box is discarded only if its integrated cap is strictly below the trial threshold. The calculation starts when the simpler slab refinements stop eliminating boxes. An exclusion of every remaining bisector box bounds all compatible directions strictly away from crossing between the oriented sectors.

### Clipping with all transverse slab directions

The cyclic clipping option supplies a second integer polygon calculation. Start with the material square in counterclockwise order and retain the supporting line of each incoming edge. When a new half-plane removes one endpoint of an edge and preserves the other, obtain the crossing by intersecting its boundary line with that edge's stored line. The retained edge portions keep their original line, and the edge between the crossing points uses the new line. This maintains an exact cyclic list of the polygon's vertices. Every introduced rational denominator comes from two restriction lines. Applying the same outward shoelace sums to this list gives the area cap without enumerating all pairs of lines.

To exclude a band of larger longitudinal components, use the same polygon calculation over all transverse directions of the slab normal. By the square's symmetries one can take $h_0=(\cos\psi,\sin\psi)$ with $0\le\psi\le\pi/4$. The checker encloses both coefficients on closed rational intervals of $\tan(\psi/2)$ covering $[0,5/12]$. Sine increases and cosine decreases on this range, so endpoint evaluations give outward intervals. With these axes fixed, the diagonal direction now permits both orders of its two absolute components, as well as both relative signs. The verifier includes those orders before taking the maximum of the box integrals. Below the cutoff for the two endpoint strips it still clips by the global span strip and uses the one-sided corner estimate. This excludes an entire upper band of slab inclinations when its largest integral is below the trial volume. The next pass uses the smaller inclinations for all the compulsory poses. The option `--pitch-polygons` runs this test when the elementary refinements stop and the known pitch limit permits the $4c$ span bound.

### Centered strips from the one-sided corner constraints

With $D(v)=R(v)-L(v)$, the one-sided constraints at the diagonal are equivalent to
$$
|G(v)|\le \tfrac12-pu+\tfrac p2 D(v)
$$
on the tail $\ell(v)>u$. Take two points of the tail with midpoint $m$ and half difference $w$. The difference of their affine values of $G$ equals $2g\cdot w$. Combining their two bounds gives $2|g\cdot w|\le1-2pu+pD(m)$. The centered square gives $|m_j|+|w_j|\le1/2$ in each coordinate. Since $p\nabla D=2\gamma h_d$, we obtain
$$
|g\cdot w|+\gamma\bigl(|h_{d,1}w_1|+|h_{d,2}w_2|\bigr)
\le\tfrac12[1+p(D(0)-2u)+\gamma\|h_d\|_1].
$$
This is the intersection of four centered strips, one for each independent sign of the two coordinate corrections to $g$. Brunn–Minkowski converts the resulting bound for the half-difference set to a bound for the true tail. The argument applies below the cutoff for the two-window diamond as well. [Scalar half-difference estimate](JointBands.lean)

For the same boxes we can sharpen the enclosing longitudinal span. Write $\omega=pw_z/\kappa_d$ and $\gamma=p/\kappa_d$ as in the diagonal calculation above. The intercept bound gives
$$
pD(0)\le\min(3pc,2pc+\gamma\|h_d\|_1).
$$
The absolute coefficient sums of the two endpoint gradients then bound $p$ times the full longitudinal span by
$$
pD(0)+\max(\gamma|h_{d,1}|,|\omega|\,|h_{d,2}|)
       +\max(\gamma|h_{d,2}|,|\omega|\,|h_{d,1}|).
$$
This uses the perpendicular transverse direction whose absolute coordinates are interchanged. Keeping the product by $p$ avoids dividing by a small pitch in the span estimate. If the pitch box has positive lower endpoint, also use $c_{\rm true}=\sqrt{2(1+\omega^2/p^2)}$, evaluated upwards using the lower endpoint of $p$ and the upper bound on $|\omega|$. The optional `--tight-polygons` check uses these enclosures and the four extra strips. It covers all pitch and orientation boxes with outward integer rounding.

The optional `--adaptive-polygons` check subdivides the whole parameter box when the polygon integral reaches the trial value. The interval for either direction component is intersected with the outward square roots from the unit-circle equation and the interval of its other component. This contraction retains every unit direction; the subsequent two closed subboxes cover every remaining parameter. The nonadaptive check subdivides only $\omega$. The adaptive calculation also tries a bisector test before another interval of pitch exclusions once the current pitch limit is at most $1/8$.

## Finite refinement

For a putative volume greater than a trial value $T$, start with $p\le1/T$. Use rational yaw and roll intervals and boxes of pitch to enclose the compulsory poses. For each pitch box, integrate upper bounds for an arbitrary compatible slab normal. If its largest cap is less than $T$, discard that box. Otherwise test the forbidden transverse ratios $r=1,4/5$ separately in the box. A failing cap excludes the sector with ratio at least $r$ in that pitch box. The new table of pitch and ratio bounds restricts the compulsory poses for the next pass. Once all remaining boxes have a strict ratio limit at most one, the material gradient belongs to one oriented sector throughout the first turn and the [mixed-time bound](MIXED_TIMES.md#an-oriented-material-gradient) also applies. The narrower-sector option continues with ratio trials $7/10,3/5,1/2,2/5$ at this stage.

Every pass is a deduction under the same hypothesis $V>T$. The output is a certificate when the tail integral is below $T$, when all slab boxes are excluded, or when a compulsory yaw has no orientation left. Interval endpoints use integer rounding outward, and left endpoints bound the integral of the nonincreasing tail. No claim about convergence of the refinement is needed.

### The middle-tube angle

At cutoff length $d\ge6$, consider the first time the top reaches $1+d$. The whole body still satisfies $0\le z\le1$, by continuity from earlier times since $d\le M$. A point with $x<0$ would have height at most one. Its distance from the top point would be at least $d$, contradicting the [strict diameter bound of six](SEPARATION.md). Thus the two transverse unit slabs both contain the body at this first crossing. In these slabs the transported entrance axis satisfies $|w_x|,|w_z|\le p_*$. The absolute cosine of its yaw is therefore at most $p_*/\sqrt{1-p_*^2}$. Every earlier positive yaw in the full range from the entry to this yaw is compulsory. Run the argument from the other endpoint to obtain the corresponding reverse range with the same pitch bound. In the code this deduction is selected by `--middle-angle`.

The same conclusion about the availability of a middle-tube pose holds for the class of motions covered by the two slabs. Extend the end placement in the exit arm until the body leaves the lower $z$ slab completely. The first exit from the lower slab has the full body in that slab and, by closedness and the cover, also in the upper $x$ slab. All preceding poses lie in the lower elbow for the window estimates. The same argument after reversing uses an axial extension at the entrance. The stronger compulsory yaws in this class are tested with `--slab-cover`. A bound obtained with this option has the stated cover hypothesis.

The cover also constrains the relation of the two oriented sectors. If the longitudinal component of every compatible normal is at most $p_*$ and its transverse coordinate ratio is strictly less than $r$, two orthogonal compatible normals at an overlap of the slabs satisfy
$$
|h_1\cdot h_2|\le p_*^2/(1-p_*^2).
$$
If their projected directions had the same material axis, their absolute dot product would exceed $(1-r^2)/(1+r^2)$. Thus when $2p_*^2\le1-r^2$ their axis labels differ at every overlap. On the lower-slab times label by the axis of the $z$ normal, and on the upper-slab times label by the opposite of the axis of the $x$ normal. The two definitions agree on the overlap of these closed time sets and give a continuous constant label. The corresponding window gradients are perpendicular to their respective projected normals. They lie in arcs about different material axes across the two turns. The native verifier can consequently keep just the perpendicular-axis case in the cross-elbow sector comparison for these covered passages.

### Keeping one relative angle across the integral

The [native verifier](poses/window_bands.cpp) provides an additional refinement. For selected pairs it tests each relative-angle bin on the entire tail integral. At each height it takes the minimum of the previous upper tail and the area cap conditional on this bin. A bin whose integrated cap is below $T$ is impossible for the pair, since the relative angle of the two poses is fixed across all section heights. The pointwise maximum over the remaining bins is then a new upper tail. These refinements can be applied successively. If one pair has no remaining bin, the trial-volume hypothesis is impossible and the verifier returns a zero tail. The ordinary Python verifier computes marginal bounds at each height. Its integer pair caps were independently compared with the C++ caps before the fixed-angle exclusions.

Once all slab-normal ratios are bounded by $r\le1$, the continuous oriented directions $h_i$ in each elbow stay in one arc of radius $\arctan r$ about a material axis, by the strict sector exclusion. This holds on each forced part separately. For same-elbow pairs the cosine is bounded below by $(1-r^2)/(1+r^2)$. Across the two elbows the two arcs are centered on the same direction, on opposite directions, or on perpendicular directions. The corresponding cosine ranges have lower bound $(1-r^2)/(1+r^2)$, upper bound $-(1-r^2)/(1+r^2)$, or absolute bound $2r/(1+r^2)$, respectively. `--oriented-sectors` tests those three cases separately, clips the cosine bins before estimating their areas, and keeps the same case for all pose pairs before taking the final maximum. This tests all possible relations even if the body leaves both slabs between turns.

## Following the two windows between yaws

For a nonempty material section $S_v$, let $m,N$ be its endpoints and $\sigma(v)=N-m$ its span. Fix two compulsory forward yaws $0<\alpha_i<\alpha_j<\pi/2$. Take the first hit of $\alpha_j$ in the lower elbow and the last hit of $\alpha_i$ before it. The yaw stays in $[\alpha_i,\alpha_j]$ between these times, including for motions with angular backtracking. The heights used to force both angles ensure that the body stays in the lower elbow on that entire interval.

Suppose $p_*$ bounds the absolute longitudinal component of any unit slab containing the material body. Put $\kappa_*=\sqrt{1-p_*^2}$. The two available window lengths at any of these times sum to at most
$$
D_{ij}=\frac1{\kappa_*}\max\{\csc\alpha_i+\sec\alpha_i,\ \csc\alpha_j+\sec\alpha_j\} .
$$
Indeed the actual sum is $(\csc\alpha+\sec\alpha)/\kappa$, with $\kappa\ge\kappa_*$. Both summands are convex on $(0,\pi/2)$ by their positive second derivatives. The largest value on the yaw interval is therefore attained at one of its endpoints.

If $\sigma(v)>D_{ij}$, then $R-L\ge\sigma(v)>a+b$ throughout the interval. The midpoint between $L+a$ and $R-b$ is a continuous function of time. No point of $S_v$ can pass through it, since it is in the open gap of the two windows. Thus every material point of $S_v$ lies in the right window at time $i$ or the left window at time $j$, and $\ell(v)\le b_i+a_j$. In particular,
$$
u\ge b_i+a_j,\quad \ell(v)>u\quad\Longrightarrow\quad \sigma(v)\le D_{ij}.
$$
This holds for disconnected sections. The [Lean proof](SectionSpan.lean) checks the continuous separation and the resulting interval cover.

At any selected forward pose, suppose $\ell(v)>u\ge\max(a,b)$ and $\sigma(v)\le D$. Both windows contribute, so the section fits in $[m,L+a]\cup[R-b,N]$. The sum of their lengths gives $\ell(v)\le\sigma(v)+a+b-(R-L)$. Combining this with $R-L\ge\ell(v)$ yields
$$
u<R-L<D+a+b-u.
$$
The gradient of $R-L$ has norm $1/(\kappa\sin\alpha\cos\alpha)$ and is parallel to $h$, so [square concentration](POSES.md#6-sharp-tube-intersections-and-joint-orientation-boxes) applies as in the previous section estimates. The verifier uses rounded-up lengths for the sufficient cutoff as well as for the width. For $D$, it takes the smallest available upper bound on $D_{ij}$ over all eligible pairs. It computes each such bound using rounded-down positive sine, cosine and $\kappa_*$. The actual yaw order is certified by strictly ordered sine enclosures. [Exact span and tail code](poses/section_spans.py)

### Exact envelope for a single longitudinal section

Consider first a planar line with material coordinates $0\le s\le D$, occupied at both ends. Require that it fit at every yaw in $[0,\beta]$, where $\pi/4\le\beta\le\pi/2$. Its two available intervals at positive yaw have lengths $a=\csc\alpha$ and $b=\sec\alpha$. The outer walls force $L\le0$ and $R\ge D$, so the largest possible union on this line at that yaw is $[0,a]\cup[D-b,D]$, intersected with $[0,D]$. These intervals are realized at every yaw by the continuous placement
$$
x=1+(s-D)\cos\alpha,\qquad y=s\sin\alpha.
$$
The allowed material for the whole yaw interval is therefore exactly $[0,D]$ with the open intervals $(a,D-b)$ removed for every yaw with $a+b<D$.

For $D\le2\sqrt2$ there is no such interval. For $D>2\sqrt2$ the yaws with positive gap form an interval about $\pi/4$, truncated at $\beta$, by the symmetry and strict convexity of $\csc\alpha+\sec\alpha$. Their open gaps have connected union. Indeed the open gaps are the projections of the continuous image of the product of the active yaw interval with $(0,1)$, using linear interpolation between their endpoints. The largest retained section consists of two end intervals whose lengths are the limiting smallest incoming and outgoing lengths. If $m(D)$ is the shorter interval length at a root of $a+b=D$, then
$$
m(D)=\frac{D-\sqrt{D^2+4-4\sqrt{1+D^2}}}{2}.
$$
This follows from $a^{-2}+b^{-2}=1$, which gives $(ab+1)^2=1+D^2$. The two angular roots are complementary. Writing $a_\beta=\csc\beta$ and $C_\beta=\csc\beta+\sec\beta$ with $C_{\pi/2}=+\infty$, the exact retained length in this one-line problem is
$$
F_\beta(D)=
\begin{cases}
D & D\le2\sqrt2,\\
2m(D) & 2\sqrt2<D\le C_\beta,\\
a_\beta+m(D) & D>C_\beta.
\end{cases}
$$

In a spatial passage with $\kappa\ge\kappa_*$ throughout this forced yaw range, rescale each longitudinal section by $\kappa_*$. Its covering lengths are then at most the planar lengths, so $\kappa_*\ell(v)\le F_\beta(\kappa_*\sigma(v))$. To invert this estimate put $P(m)=m+m/\sqrt{m^2-1}$, decreasing for $1<m\le\sqrt2$. If the rescaled length exceeds $u\in(1+a_\beta,2\sqrt2)$, then the rescaled span is at most $P(u/2)$ for $u\ge2a_\beta$ and at most $P(u-a_\beta)$ for $u<2a_\beta$. At $M=4$ one may use $\beta$ with $\tan(\beta/2)=19/36$ whenever the trial volume exceeds $1657/935$. Indeed the first-height tests are $T\cos\beta>1$ and $4\cos\beta-\sin\beta=2372/1657>\sqrt2$. This gives a continuous-yaw alternative to the sampled span caps. The one-line optimum allows the translations to vary for that line alone, and a single rigid traversal must satisfy the bounds for all lines with common translations.

### Completing the yaw range with the other bend

If the common pitch limit satisfies $p_*/\kappa_*\le1/6$, the two bends give the full one-line envelope $F_{\pi/2}$ on each material line. Put $D=\kappa_*\sigma(v)$ in the rescaled coordinate, with the occupied ends mapped to $0,D$. A positive forward yaw $\alpha$ confines the same section to
$$
[0,\csc\alpha]\ \cup\ [D-\sec\alpha,D]
$$
after intersection with $[0,D]$. The two actual outer intervals extend to or beyond the occupied ends, so shifting their outer ends to the occupied ends only enlarges their available parts in $[0,D]$. A reversed pose at yaw $\alpha$ confines the section to the reflected union. In the original coordinate this is exactly the union at complementary yaw $\pi/2-\alpha$. The [reflection identity](SectionSpan.lean) checks the swap of the two interval tests.

Both bends supply the positive yaws from $\arcsin(1/6)$ to $\pi/4$. For the first bend this follows from the starting entrance axis and the [mandatory diagonal](POSES.md). At the terminal pose the body is in the two transverse exit slabs, so the starting reverse yaw has absolute sine at most $p_*/\kappa_*$, and continuity to the reverse positive diagonal supplies the same range. The signed-axis argument fixes the direction of traversal of the common material line. These deductions use the complete motion to and from the marked yaws.

The diameter bound gives $D\le6$. A nonempty open gap at yaw $\alpha$ requires $\csc\alpha+\sec\alpha<D$. In particular both $\sin\alpha$ and $\cos\alpha$ exceed $1/6$. Every yaw with an active gap is therefore supplied by the two half-ranges. If $D>2\sqrt2$, taking their entire union of excluded points gives $\kappa_*\ell(v)\le2m(D)$ from the full-range formula. The inverse cap $P(u/2)$ now applies for every rescaled $u>2$ up to $2\sqrt2$. In the verifier `--paired-spans` enables this deduction once $37p_*^2\le1$. Before that point it uses the forward continuous envelope.

### An earlier paired envelope using the reverse entrance angle

Let $0<p_*le1/\sqrt3$ bound all compatible full-body slab pitches. The forward passage supplies all yaws from zero through the first positive diagonal. At the beginning of the reverse passage the two transverse unit slabs of the exit placement give a projected yaw with absolute sine at most $p_*/\sqrt{1-p_*^2}$. Its first positive diagonal thus supplies every yaw from $\arcsin(p_*/\sqrt{1-p_*^2})$ to $\pi/4$. Reflecting those reverse windows on the same material line supplies the full contiguous forward range through

$$
\beta_*=\frac{\pi}{2}-\arcsin\frac{p_*}{\sqrt{1-p_*^2}}\ge\frac{\pi}{4}.
$$

In the asymmetric envelope $F_{\beta_*}$ this gives the exact available endpoint parameter

$$
a_{\beta_*}=\frac{\sqrt{1-p_*^2}}{\sqrt{1-2p_*^2}}.
$$

For a section whose span $\sigma$ satisfies

$$
\sigma\le \frac1{p_*}+\frac1{\sqrt{1-2p_*^2}},
$$

the sections already satisfy the **full** paired envelope. In fact, multiplying by $\sqrt{1-p_*^2}$ makes the right side exactly $\csc\beta_*+\sec\beta_*$. This sum is increasing for yaws in $[\pi/4,\pi/2)$. The untested angles beyond $\beta_*$ therefore have no active gaps for that section. A smaller outward lower bound on the rescaling factor is also valid since it only reduces the rescaled span and increases the allowed lengths in the original coordinate.

For ordinary passages at $M\ge3999/1000$ with volume at least $15/8$, the marked-chord volume cap gives diameter below $567/100$. The full paired envelope consequently applies already for $p_*=27/125=0.216$. Indeed

$$
\frac{1}{\sqrt{1-2(27/125)^2}}>\frac{21}{20},\qquad
\frac{125}{27}+\frac{21}{20}=\frac{3067}{540}>\frac{567}{100}.
$$

For larger pitch bounds the asymmetric window parameter still applies in its stated range. Both arguments use the ordered yaw ranges furnished by each passage and allow angular backtracking. [Mandatory diagonal and sign](TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns) · [Diameter cap below four](AXIAL_CHORD.md#scope-and-transfer)

The exit placement sharpens the asymmetric endpoint parameter further. Let $T$ be a lower bound on the body volume. Its entrance tube in the final placement intersects the exit square tube in volume at least $T$. The two-tube inequality gives $w_x^2+w_y^2\le T^{-2}$ for the carried entrance direction. Put $P=\min(p_*^2,T^{-2})$. For a permitted value $b=w_y^2$, the squared starting reverse yaw sine is bounded by

$$
\frac{b}{1-\min(p_*^2,T^{-2}-b)}.
$$

This expression is increasing in $b$ on $[0,P]$. In the constant denominator branch this follows directly. In the second branch it is $b/(1-T^{-2}+b)$ and $T>1$. Substitute $P$ for $b$ to obtain a squared sine cap $r^2$. The complementary range now reaches $\pi/2-\arcsin r$, for which the incoming window parameter is $1/\sqrt{1-r^2}$. At trial volume $59/25$ and the initial pitch enclosure $p_*\ge25/59$, this gives $r\le25/59$ and an upper window length $59/\sqrt{2856}<110401/100000$ in the rescaled coordinate. [Two-tube bound](README.md#deriving-the-two-inputs) · [Exact arithmetic](poses/section_spans.py)

### Constraints on each occupied endpoint

The full yaw envelope bounds the material at each end separately. Put $C=\sqrt2/\kappa_*$ and let $\sigma$ be the actual material span on a transverse line, with occupied endpoints $m,N$. When $\sigma>2C$, the surviving material lies in the end intervals $[m,m+\mu]$ and $[N-\mu,N]$, where $\mu=m(\kappa_*\sigma)/\kappa_*$ uses the shorter interval length from the full-range formula. When $\sigma\le2C$ put $\mu=C$.

Let $a<\sqrt2$ be a threshold with $\kappa_* u/2\ge a>1$ and choose $r\ge0$ satisfying
$$
r(P(a)-2\sqrt2)\le\sqrt2-a .
$$
The function $P(z)=z+z/\sqrt{z^2-1}$ is convex on $(1,\sqrt2]$, since its second derivative is $3z/(z^2-1)^{5/2}$. Its secant between $a$ and $\sqrt2$ bounds it from above. On a line with $\ell>u$ and $\sigma>2C$, we have $\kappa_*\mu\ge a$ since $\ell\le2\mu$. Using $P(\kappa_*\mu)=\kappa_*\sigma$ gives
$$
C-\mu\ge r(\sigma-2C).
$$
This inequality also holds when $\sigma\le2C$ by the definition of $\mu$.

Now take the two windows at a compulsory diagonal, let $L,R$ denote their outer endpoints, let $c$ bound either of their lengths, and write $d=R-L$. Take $\ell>u\ge c$. Both windows must contain material. If $\sigma>2C$, the left end interval of length $\mu$ lies below the beginning of the right diagonal window, because $\mu+c_{\rm true}<\sigma$, where $c_{\rm true}$ is its actual length. The right end interval likewise lies above the left window. Thus either end supplies at most $\mu$ to its respective window. If $\sigma\le2C$, each diagonal window already has length at most $\mu=C$. Consequently both missing lengths satisfy $m-L,R-N\le c+\mu-u$. Their sum is at most $2c-u$, so $\sigma\ge d-2c+u$. We obtain
$$
m-L,\ R-N\le c+C-u-r(d-2c+u-2C).
$$

For a compatible slab with nonnegative longitudinal normal component $p$, write its equation as $|p s+H(v)|\le1/2$ and put $G(v)=p(L+R)/2+H(v)$. Comparing the slab with the endpoint bounds yields
$$
|G|-p d/2\le K_0,\qquad
|G|+p(1/2+r)d\le K_1,
$$
where $K_0=1/2-pu$ and $K_1=1/2+p(c+C-u)+pr(2c+2C-u)$. For two points of the same tail put $z=(v_1-v_2)/2$, $g=\nabla G$, and $h=h_d$. Combine the second inequality at one point with the first at the other, using $d(v_i)>u$. Swapping signs and points gives the two centered strips
$$
\left|g\cdot z\pm\frac{p(1+2r)}{\kappa_d}h\cdot z\right|
\le \frac{1+p(c+C-2u)+2pr(c+C-u)}{2}.
$$
For example the unscaled sum bounds $G(v_1)-G(v_2)+p(1/2+r)(d(v_1)-d(v_2))$ by $K_0+K_1-pr d(v_2)$. Use $\nabla d=2h/\kappa_d$ to obtain the displayed strip. The half-difference area argument permits using both new strips alongside the earlier ones.

The paired endpoint polygon check uses the following thresholds $a$ and certified lower slopes $r$.

| $a$ | $11/10$ | $23/20$ | $6/5$ | $5/4$ | $13/10$ | $27/20$ |
| --- | --- | --- | --- | --- | --- | --- |
| $r$ | $2/5$ | $3/4$ | $1$ | $3/2$ | $5/2$ | $5$ |

[JointBands.lean](JointBands.lean) checks the signed half-difference inequalities and the rational enclosures of $\sqrt{a^2-1}$ and $\sqrt2$ used in the rate comparisons. The polygon code uses a lower enclosure of $\kappa_*$ to select the rate and an upper enclosure of $C$ to enlarge the new width. It introduces these bands only after the entire paired yaw envelope has been established.

### One intercept for the diagonal

If $\|\nabla D\|_1/2\le T$, the intercept is greater than $T$ itself under the hypothesis $V>T$. An intercept at most $T$ would give $\ell(v)\le (D(v))_+\le T+\nabla D\cdot v$, where the last affine function is nonnegative on the square. Integrating gives $V\le T$. The verifier uses this lower endpoint whenever its gradient box certifies the premise.

At the diagonal the outer-span function is $D(v)=D(0)+(2/\kappa_d)h_d\cdot v$. The same $D(0)$ applies at every tail height. In a nonempty section $\ell(v)\le D(v)$, so even below the two-window cutoff the tail requires $D(v)>u$. Above the cutoff the inverse span gives
$$
D(v)<\operatorname{spanCap}(u)+2c-u .
$$
The [comparison-angle cutoff](POSES.md#5-a-sharper-finite-certificate) also gives $D(v)<2c+T_j-u$ at its eligible levels. The global bound $D(v)\le4c$ follows from $D(0)\le3c$ and the range of its transverse gradient in the square.

The [fixed-intercept check](poses/diagonal_offsets.py) covers the possible intercepts by short closed intervals. The lower endpoint is bounded by $T-\|\nabla D\|_1/2$ under the trial condition $V>T$, since some section length exceeds $T$. The upper endpoint is bounded by $2c+\|h_d\|_1/\kappa_d$ and $3c$. In each orientation box, replacing the two components of $\nabla D$ by interval midpoints perturbs their linear form by at most half the sum of their component errors. The two resulting uniforms give the exact band-mass formula. Intercept and coefficient uncertainties enlarge the allowed band outward at each height. Integrate the minimum of this mass and the prior tail bound, keeping the same intercept box over the whole integral. Grouping height steps uses the leftmost bound, valid by monotonicity of the true tail. In the verifier `--diagonal-offsets` supplies this test at a stalled low-pitch pass.

For example, at zero pitch with the diagonal gradient along a coordinate of the square and the full paired span envelope, keep just $u\le D(v)$ and $D(v)\le P(u/2)+2\sqrt2-u$ for $u>2$. The resulting section-length ceiling $U(d)$ rises as $d$ up to $2\sqrt2$ and then decreases towards two. On its decreasing branch $U(d)=2m$ where $d=m/\sqrt{m^2-1}-m+2\sqrt2$. The values of $D(v)$ are uniform on an interval of length two. The best interval straddles the peak and its endpoints have the same ceiling. Writing the low endpoint as $2m$ gives
$$
\frac{m}{\sqrt{m^2-1}}-3m=2-2\sqrt2,\qquad 1<m<\sqrt2.
$$
The left side is strictly decreasing, so this root is unique. On the increasing part integrate $U(d)=d$. On the other part the antiderivative in $m$ is $2/\sqrt{m^2-1}-m^2$. Dividing their sum by two gives the ceiling $2-\tfrac32m^2+1/\sqrt{m^2-1}=2.4452874\ldots$ for this single modified mask. The complete passage supplies additional restrictions beyond this example.

### Clipping slab tails while retaining the diagonal intercept

There is a one-dimensional bound retaining the diagonal intercept in both the span window and the slab test. Write $D(v)=D_0+a\cdot v$ for the diagonal span, $C$ for the sum of the two diagonal window lengths, and $G(v)=G_0+g\cdot v$ for the affine coordinate of the [slab endpoint diamond](#retaining-both-endpoints-in-a-slab). Let $p\ge0$ be the longitudinal component of the slab normal. At a height $u$ exceeding either individual diagonal window length, the tail satisfies $u\le D(v)\le H(u)$ for the upper bound $H(u)$ above. The diamond also gives
$$
|G(v)|\le \frac12\bigl[1-2pu+p(C-|D(v)-C|)\bigr].
$$
Use $x=a\cdot v$ as the first slicing coordinate. The density $f_a(x)$ of that linear coordinate for uniform $v$ in the unit square is the convolution of the two corresponding uniform widths. Put $J=|\det(a,g)|>0$. The change of variables $(a\cdot v,g\cdot v)$ has area factor $J$. On the line at coordinate $x$, the permitted length in the second coordinate is at most $[1-2pu+p(C-|D_0+x-C|)]_+$. Therefore
$$
|\{\ell>u\}|
\le \int_{u-D_0}^{H(u)-D_0}
\min\left(f_a(x),\frac{[1-2pu+p(C-|D_0+x-C|)]_+}{J}\right)\,dx.
$$
The unknown intercept $G_0$ drops out through the length of its interval. The diagonal intercept $D_0$ can be kept through the entire integral in $u$.

For boxes of gradients, use a reference $a_0$ and bound the error $|(a-a_0)\cdot v|$ everywhere on the square by $\epsilon$. Work in $x=a_0\cdot v$ with a lower bound $J_0>0$ for $|\det(a_0,g)|$. Enlarge the intercept box to $I=[D_{0,\rm lo}-\epsilon,D_{0,\rm hi}+\epsilon]$. The span condition then restricts $x$ to $[u-\sup I,H(u)-\inf I]$. Use an upper bound $C_+$ for $C$, since $C-|d-C|=\min(d,2C-d)$ increases with $C$ at fixed $d$. For $d\in x+I$, the maximum of this last expression is $C_+-\operatorname{dist}(C_+,x+I)$. A box of $p$ values can use whichever endpoint gives the larger width at that coordinate. The resulting upper width and the square density are piecewise affine functions of $x$. Splitting at their line intersections gives an exact integral with rational input. Neither integration nor enlargement requires a slab translation.

For example, take $a_0=(2,0)$, $D_0=37/10$, $u=12/5$, $H(u)=17/5$, $p=1/8$, $C_+=283/100$, and $J_0=19/10$. The allowed interval of $D$ in the square is $[27/10,17/5]$. The fixed-intercept band by itself has area $7/20$. The coupled integral gives at most $40501/152000$, using the same intercept. The [exact rational kernel](poses/slab_sections.py) reproduces this example. This is a sectional estimate for use when a fixed intercept and determinant have already been bounded.

    python3 results/orourke-3d-sofa/upper/poses/slab_sections.py

The slab-offset option in the native polygon check uses this integral as a second test for unresolved angular boxes. The same interval of $D_0$ is used throughout each tail integral, and only that interval is subdivided by this second test. At $u$ above the outward upper bound on either window length, the coefficient of $p$ in the width is nonpositive, so the lower pitch endpoint suffices.

The native integrator splits at the breakpoints of the square density and of the unclipped diamond width. It rounds the two densities up at each endpoint. The affine interpolation of the positive width at those endpoints bounds the clipped width by convexity. On each segment integrate the minimum of the two outward affine interpolants. If their difference changes sign with endpoint magnitudes $a,b>0$, the minimum rises above the line joining its endpoints by a triangle of height $ab/(a+b)$. The program rounds the height and the integral upwards. It also keeps the separate bounds from the projection CDF, the exact clipped width integral, and the earlier centered polygon. An independent rational comparison on 1,666 parameter sets checks the outward rounding of the joint integral. It is smaller than both separate-integral bounds on 792 of those sets. This arithmetic check concerns the sectional estimate.

### The unit slab at a diagonal supplies its own perpendicular strip

At a marked diagonal let $p$ be the signed longitudinal component of its unit-slab normal and $\kappa=\sqrt{1-p^2}$. Pull back the two planar coordinate vectors to their transverse rows $r_x,r_y$, and pull back the slab normal to its transverse row $r_z=\kappa n$ with $n$ unit. The world longitudinal vector at the diagonal is $(\kappa/\sqrt2,\kappa/\sqrt2,p)$ in the elbow coordinates. Orthogonality gives $r_x+r_y=-\sqrt2\,p\,r_z/\kappa$. Hence for the diagonal interval midpoint $J(v)=(L(v)+R(v))/2$, with $\nabla J=-(r_x+r_y)/(\sqrt2\kappa)$, the transverse gradient of the unit-slab coordinate evaluated at $s=J(v)$ is exactly
$$
p\nabla J+r_z=\frac{1}{\kappa}n .
$$
In particular $n$ is perpendicular to the span direction $h$ of that same diagonal. The sign or pitch correction in this expression is fixed by the pose.

For a line with occupied length $\ell(v)>u\ge c$, where $c$ bounds either window length, both windows are used. Its actual midpoint is within $(2c-\ell(v))/2$ of $J(v)$. Both occupied endpoints lie in the unit slab, so the centered coordinate $A(v)$ of the reference point at $J(v)$ satisfies
$$
|A(v)|\le\tfrac12+|p|(c-\ell(v))\le\tfrac12.
$$
Consequently every half difference $z$ of the tail satisfies $|n\cdot z|\le\kappa/2\le1/2$. This keeps the unit slab from the same diagonal in the polygon even while testing a separate compatible slab.

The ordinary and reversed diagonals give two such perpendicular strips for the same half difference. When their span directions lie in different material-axis sectors with ratio at most $r<1$, those directions have the forms $(\cos\alpha,\sin\alpha)$ and $(\sin\beta,\cos\beta)$ up to signs, with $|\tan\alpha|,|\tan\beta|\le r$. A sign reversal of an entire row has no effect on its centered strip. Their span strips of half-width $(H(u)-u)/4$ follow from $u<D(v)\le H(u)$ and $\nabla D=2h/\kappa$. Intersect these span strips, the two perpendicular strips, and the entrance square before applying the Brunn–Minkowski area comparison. The acute directions of the two pairs are kept fixed over the height integral.

The checker covers $\tan\alpha,\tan\beta$ by closed rational intervals. On each interval bound the positive cosine using the closest and farthest points from zero, and the sine using monotonicity. The square roots and divisions are rounded outwards. Each strip uses the midpoints of its coefficient intervals and increases its width by the sum of the two coefficient errors. This bounds the true polygon because $|z_i|\le1/2$. Clip the square cyclically and integrate the lesser of the polygon area and the prior bound at each grouped height. The option marked-slabs uses this four-strip exclusion for the crossed sector and retains the single marked slab in tests for an arbitrary compatible normal. [Lean scalar identities](JointBands.lean)

For $M\ge3999/1000$, the crossed sector has volume at most $237/100$ under compatible-slab pitch and ratio bounds $1201/10000$ and $6001/10000$. Here the crossed sector means that the two marked diagonals have their span directions nearest to different axes of the material entrance square. Use the yaw lists computed at the shorter length and the same signed paired yaw ranges. The two covers give conditional integrals at most $2364080971/1000000000$ and $1477010453/625000000$, both below the trial threshold. The first uses direction steps $1500/10^5$ and groups of four height steps. The second uses direction steps $1370/10^5$ and groups of three height steps.

    python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --marked-slabs --angle-den 299 --roll-den 233 --pitch-den 587
    python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --marked-slabs

### All slab directions swept before the marked diagonal

Use the lower marked diagonal and its full unit slab. Let $c$ bound either window length, let $p_d$ be the magnitude of its longitudinal normal component, and let $\kappa_d=\sqrt{1-p_d^2}$. Its unit transverse slab direction is $n_d$, perpendicular to the span direction $h_d$. The preceding diagonal calculation gives
$$
|\nabla J\cdot z|=\frac{p_d}{\kappa_d}|n_d\cdot z|\le p_d/2
$$
for any half difference $z=(v_1-v_2)/2$ of material locations in the same tail $\ell(v)>u\ge c$. The reference $J$ comes from the marked pose and is held fixed throughout the motion.

At any pose where the whole body fits a unit slab, write its material slab coordinate as $ps+k n\cdot v-b$, with $k=\sqrt{1-p^2}$ and $n$ unit. For each of the two selected material lines let $M_i$ be its occupied midpoint and $\sigma_i$ its occupied span. The two endpoints lie in the slab, so
$$
|pM_i+k n\cdot v_i-b|
\le \tfrac12-|p|\sigma_i/2
\le \tfrac12-|p|u/2.
$$
At the marked diagonal both windows contribute to the same lines, so the missed endpoints give $|M_i-J(v_i)|\le c-\ell(v_i)/2\le c-u/2$. Thus
$$
\left|\frac{M_1-M_2}{2}\right|\le p_d/2+c-u/2.
$$
Subtract the two slab coordinates, divide by two and use this midpoint estimate. The result is
$$
k|n\cdot z|\le\tfrac12-|p|(u-c-p_d/2). \tag{1}
$$
In particular, the strip concerns the same material tail at every pose. The proof uses the two occupied endpoints and works for disconnected line sections.

Suppose $|p|\le P<1$ for every slab in the chosen sweep and $\bar p_d\ge p_d$. With $K=\sqrt{1-P^2}$, the following uniform full width is valid for $u\ge c$:
$$
W(u)=\max\!\left(1,\frac{1+P(2c+\bar p_d-2u)}{K}\right).
$$
At $P=0$ this is one. For $P>0$, concavity gives $\sqrt{1-q^2}\ge 1+(q/P)(K-1)$ for $q\in[0,P]$. At the two endpoints the numerator $1+q(2c+\bar p_d-2u)$ is at most $W(u)\sqrt{1-q^2}$. The affine interpolant gives the same comparison at every interior pitch. Thus (1) gives $|n\cdot z|\le W(u)/2$. In particular, when $P,\bar p_d\le4/25$, the width is one for $u\ge c+1/8$. Here $q\le2(1+\sqrt{1-q^2})(u-c-p_d/2)$, since the transverse factor exceeds $9/10$. Multiplying by $q$ and using $q^2=1-k^2$ proves the unit-width comparison. [Scalar proofs in Lean](JointBands.lean)

The lower elbow confines the whole body to its unit slab from the entrance to the first marked diagonal. The projected slab normal is continuous and starts on a square axis. Suppose the terminal direction lies strictly in one quadrant of the circle of unoriented normal lines. After the last time on either axis, the direction stays in that quadrant. It consequently sweeps the entire interval from one of the two bounding axes to $n_d$. The choice of bounding axis is fixed by that part of the actual trajectory and holds for every $u$. If both terminal absolute components are at least $\sin\gamma$ for $0<\gamma\le\pi/4$, either choice traverses every angular offset up to $\gamma$ from its axis toward the interior of the quadrant. This proof allows arbitrary earlier backtracking.

Intersect the centered swept strips with the other half-difference constraints for each possible starting axis. Apply Brunn–Minkowski to compact subsets of the tail and then use inner regularity. Integrate the area caps over $u$ separately for the two choices and take the larger integral. The checker uses exact rational directions with $(\cos\theta,\sin\theta)$ proportional to $(60,11)$, $(24,7)$, $(35,12)$, $(12,5)$, $(15,8)$, $(4,3)$ and $(21,20)$. A direction is included when the smaller absolute component of $h_d$ in the whole box is at least its sine. The product of the signs of the two direction coordinates is the opposite of the product for $h_d$, since $n_d\perp h_d$. The checker rounds $K$ down and $\bar p_d$ up, using $p_d^2=1-2/c_d^2$ for the true window length $c_d\le c$. It bounds the area for the entire normal and pitch box.

For the first unresolved box in a pitch-dependent sector test at $23/10$, the marked window bound is $143265/10^5$. The six intervals for pitch, the two span components, the two separate slab-normal components and the signed correction are $[3262,3300]$, $[70602,70629]$, $[-70819,-70792]$, $[71293,71317]$, $[70100,70124]$ and $[33,66]$ at scale $10^5$. The full integral of the unswept polygon bounds is $23001196000/10^{10}$. The swept comparison reduces it to $22949376800/10^{10}$ using $P=15976/10^5$. The pair-intersection and cyclic clipping calculations give the same two caps. These integrals concern this one angular box in the sector test.

### First crossings of a slab-normal sector

The reference diagonal in (1) can differ from the endpoint of the sweep. Suppose the actual lower slab remains in force on a full interval starting in the entrance. Write $r(t)$ for the smaller-to-larger ratio of the two absolute components of its projected normal. It is continuous and starts at zero. If it reaches a fixed ratio $r_0\in(0,1]$, take the first hit of $r_0$. The dominant material axis up to that time is the original entrance axis, since changing dominance requires crossing ratio one. After a signed permutation let the terminal normal have nonnegative coordinates with the entrance axis first. Its dominant coordinate has positive sign along the whole interval. The other coordinate starts at zero and takes every intermediate value up to its terminal value. The unit length fixes the positive first coordinate at each such value. Thus the checker can use the sweep from the first axis toward the tested normal, keeping a single branch. This argument applies unchanged to the first hit of $r(t)+(14/25)|p(t)|=1$, with the terminal ratio confined by the pitch interval.

For example, in the earlier near-axis marked box with window bound $143127/10^5$ and the six intervals $[2362,2400]$, $[99996,99997]$, $[-882,-855]$, $[73889,73913]$, $[67357,67383]$ and $[-140,-116]$, the marked direction itself supplies no additional directions in this calculation. Using the common tail input above with $P=15976/10^5$ gives an unswept integral of $23025263000/10^{10}$. If the tested normal occurs at the first ratio crossing of the lower slab, its continuous approach gives the upper integral $22991801800/10^{10}$ by both exact clipping methods. The extra hypothesis concerns actual poses with the lower slab throughout the approach.

~~~sh
python3 results/orourke-3d-sofa/upper/poses/swept_slab_check.py
lake env lean results/orourke-3d-sofa/upper/JointBands.lean
~~~

### Orthogonal containing slabs constrain the same tail

Suppose the material fits two unit slabs with orthogonal unit normals in three dimensions. This holds at an ordinary placement within a single square tube and at every overlap of the two full-body slab time sets. Denote the respective longitudinal pitch magnitudes by $p,q\le P$, their projected unit normals by $n_1,n_2$, and let
$$
k_1=\sqrt{1-p^2},\qquad k_2=\sqrt{1-q^2},\qquad H=\sqrt{1-p^2-q^2},\qquad A=u-c-p_d/2.
$$
For $P\le4/25$ these three square roots are positive. Three-dimensional orthogonality gives $|n_1\cdot n_2|=pq/(k_1k_2)$. If $j$ is a perpendicular unit vector to $n_1$, then $|n_2\cdot j|=H/(k_1k_2)$. Resolve $n_2$ in this basis and use (1) twice for the same half difference $z$. This gives
$$
\begin{aligned}
2|n_1\cdot z|&\le (1-2p A)/k_1,\\
2|j\cdot z|&\le
\frac{k_1^2+q(p-2A)}{k_1 H}.
\end{aligned}
$$
For the second inequality, multiply the bound on $2|n_2\cdot z|$ by $k_1 k_2/H$ and add $pq/H$ times the bound on $2|n_1\cdot z|$. The two terms in $qA$ combine using $k_1^2+p^2=1$.

At fixed first pitch, the second right side has the form $(1+\beta(p-2A)/k_1)/\sqrt{1-\beta^2}$ with $\beta=q/k_1$. As in the calculation of $W(u)$, the maximum on $0\le q\le P$ is attained at an endpoint. In the polygon test retain the associated perpendicular strip. Enclose the endpoint at $q=P$ by using the lower first pitch for $k_1^2$ in the numerator and the upper first pitch for the separate $p$ contribution and both denominator factors. The endpoint $q=0$ gives width one. For the primary strip use (1) with the tested pitch interval. These are joint centered cuts at the same tested orientation.

For $u\ge c+41/200$, both strips have width at most one. The first follows from the unit-width result for (1). For the perpendicular strip, $2A-p\ge9/100$ and $H\ge(9/10)k_1$. Thus $q k_1\le(2A-p)(k_1+H)$. Multiplying by $q/(k_1+H)$ and using $k_1^2-H^2=q^2$ gives $k_1^2-k_1H\le q(2A-p)$, which proves the claim. [Scalar threshold in Lean](JointBands.lean)

There is also a placement-independent area cap for every $u\ge c$. The absolute dot product of the projected directions is at most $E=P^2/(1-P^2)$. Using width $W(u)$ for both normal directions gives the perpendicular width $W(u)(1+E)/\sqrt{1-E^2}=W(u)/\sqrt{1-2P^2}$. Use width one for both at the high cutoff just proved. Let $a,b$ be the absolute components of $n_1$. For a full width $w\ge1$, the strip omits two opposite corner triangles with total area $(a+b-w)_+^2/(4ab)$ if $ab>0$. Each triangle stays in its own quadrant since $w\ge\max(a,b)$. The perpendicular strip omits triangles in the other two quadrants. As $4ab\le2$, a lower bound $F$ for $a+b$ gives the area cap
$$
1-\tfrac12\bigl[(F-W(u))_+^2+(F-W_{\perp}(u))_+^2\bigr],
$$
where $W_\perp$ is the stated perpendicular width. At a transverse ratio of at least $r_0$, use $F=(1+r_0)/\sqrt{1+r_0^2}$. The checker rounds the coefficient sum down and the widths up, takes the minimum with the existing tail bound, and retains the joint polygon inequalities above.

For a continuous passage through $K_M$ with $M\ge3999/1000$ and volume greater than $23/10$, every orthogonal pair of compatible unit slabs has both projected transverse ratios strictly less than $4/5$. Under the contrary angular hypothesis, label one of the two normals with ratio at least $4/5$ as the primary normal. The first pitch bound gives $P=15976/10^5$ for both slabs and for the marked diagonal. Use the compulsory yaws through $\pi/3$ at both turns. The cover of the primary normal, the marked diagonal and both pitch enclosures gives the cap $22960816903/10^{10}$ after 889,056 angular boxes. The companion pitch was eliminated by the endpoint comparison. An alternate partition of the yaw, pitch and normal parameters gives $22999975080/10^{10}$ after 1,115,040 angular boxes.

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --orthogonal-pair 4/5
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --orthogonal-pair 4/5 --alternate
~~~

### A quantitative separation from perpendicular slabs

Let a body of volume $V>23/10$ pass $K_M$, $M\ge3999/1000$. Suppose it fits a unit slab with normal $N_1$ of transverse ratio at least $4/5$, and fits a slab of width $1+d$ with normal $N_2$, $d\ge0$. Assume the pitch of $N_2$ has magnitude at most $15976/10^5$, which is automatic if $d=0$. With $\eta=|N_1\cdot N_2|\le1/100$, the two covers above give
$$
V\le (1+8\eta/7+100d/97)C,
\qquad C\in\{22960816903/10^{10},\ 22999975080/10^{10}\}.
$$
In particular, **$|N_1\cdot N_2|>1/132$ when both slabs have width one and $V>58/25$**, using either cover. If $N_1\cdot N_2=0$ and $V>58/25$, then $d>1/120$. The primary cover strengthens these constants to $1/110$ and $1/100$, respectively.

Write $N_1=(p,k_1 n_1)$ and $N_2=(q,k_2 n_2)$ with signed pitches, and set $H=\sqrt{1-p^2-q^2}$. At a tail level $u\ge c$ use $A=u-c-p_d/2$ as above and write $B_1=(1-2|p|A)/k_1$, $B_2=(1-2|q|A)/k_2$. These bound twice the first projection and twice the second projection apart from the additional $d/k_2$ in the second width. In the transverse orthonormal basis $n_1,j$ put
$$
t=n_1\cdot n_2,\quad t_0=-pq/(k_1k_2),\qquad n_2=t n_1+s j,\quad s=\sqrt{1-t^2},\quad s_0=\sqrt{1-t_0^2}.
$$
The sign of $j$ makes $s$ positive. The exact perpendicular companion for the same pitches uses the coefficients $t_0,s_0$ and satisfies $k_1k_2s_0=H$. Since $|p|,|q|\le4/25$ and $\eta\le1/100$, both $|t|$ and $|t_0|$ are at most $1/25$ and both $s,s_0$ exceed $24/25$. Rationalizing the square roots gives $|s-s_0|\le |t-t_0|/24$. Also $B_1\le26/25$ since $A\ge-p_d/2$, and $2|j\cdot z|\le\sqrt2<10/7$ from the entrance square. Thus
$$
2|j\cdot z|
\le\frac{B_2+|t_0|B_1}{s_0}
+\frac{\eta}{H}\left(\frac{26}{25}+\frac{10}{7\cdot24}\right)+\frac{k_1 d}{H}
\le\frac{B_2+|t_0|B_1}{s_0}+\frac87\eta+\frac{100}{97}d.
$$
The last inequality uses $H\ge97/100$. The first term is exactly the orthogonal companion width before rounding. The same additive error works for the rough companion width from $W(u)$ used in the separate scalar tail cap. In that cap only the nominal width uses $W(u)$; the error still uses $B_1\le26/25$ and the square bound on $2|j\cdot z|$.

To transfer the volume certificate, consider any centrally symmetric convex planar set $P$ in the entrance square and set $P_b=P\cap\{|2j\cdot z|\le b\}$. For $e\ge0$ and $b>0$,
$$
|P_{b+e}|\le (1+e/b)|P_b|.
$$
Indeed the length of a slice at $2j\cdot z=x$ is even. It is nonincreasing for $x\ge0$ by convexity, interpolating the slices at $-x$ and $x$ on the projection interval and extending the length by zero outside. Changing variables in the integral over $[-b-e,b+e]$ gives the linear width comparison.

For each row in the exact polygon check, let $P$ be the square cut by all the other centered strips of that row, and take $b$ to be its rounded nominal perpendicular-companion width. Here $b\ge1$. The strip in the true direction $j$ with width $b$ is contained in the checker’s rounded strip, which encloses all perpendicular directions in the angular box. With $e=8\eta/7+100d/97$ the actual half differences belong to $P_{b+e}$. Brunn–Minkowski on compact subsets of the tail, then inner regularity, bounds the tail area divided by $1+e$ by the original polygon cap. For the independent scalar cut use the square with the primary strip of width $W(u)$ and the nominal perpendicular width in that cut, likewise at least one. All other caps already bound the original tail area. The divided area is still nonincreasing with $u$, so the same grouped height sums and the same accepted angular boxes apply to it. Their integrated cap bounds $V/(1+e)$, as claimed.

For the angular comparison the alternate cover gives $(1+8/(7\cdot132))C=44658284947/19250000000<58/25$. The primary cap at $\eta=1/110$ is $8931757775267/3850000000000<58/25$. For the width comparison use $d=1/120$ in the alternate cover or $d=1/100$ in the primary cover. The existing orthogonal replays give the two inputs to this proof. [Scalar transfers and exact constants in Lean](JointBands.lean)

### A volume cap inside any orthogonal pair of slabs

Let $B$ pass $K_M$ for $M\ge3999/1000$. Let $S$ be the part of $B$ in any two orthogonal unit slabs and assume one of their normals has projected transverse ratio at least $4/5$. Then $|S|\le23/10$, for every choice of the two slab offsets. The slab normals can have arbitrary initial pitches. In particular the portion $S$ may have several connected components.

More generally take a compact $S\subseteq B$ and suppose $|S|>23/10$. The pitch bound $15976/10^5$ applies to every unit slab containing $S$ by the following induction over the [pitch prefix](#the-first-pitch-bound-at-trial-2310). Start with the line-length bound $|p|\le1/|S|$, since each transverse section of a unit square contributes length at most $1/|p|$ in that slab. The same initial bound applies to $B$. At a subsequent pass use the pitch and sector enclosures already established for $B$ to choose the mandatory observed yaws. The sections $S_v\subseteq B_v$ fit all the same two-window covers, simultaneously at those observed poses. The pair or endpoint estimates from comparisons through the intervening yaw intervals also hold for the fixed points of $S_v$. Their membership uses continuity of the motion of $B$ and the existing gap test on a material line. Every inverse chord-span inequality for those section points follows from the corresponding inequality in $B$.

Use the actual intercepts, diagonal slab and corner witness of $B$. The corner witness bounds the intercept of the two windows, independently of whether that witness belongs to $S$. Every test of a containing slab in the support-free prefix compares the endpoints of the occupied sections, or uses the resulting centered strips and fixed-intercept diamond for those sections. Thus the **tested** unit slab only has to contain $S$. The same cap excludes its angular box, since $|S|>23/10$. Apply this also with $S=B$ to retain the enclosures for $B$ at the next pass. This verifies the induction through all passes. The prefix excludes the absolute-slab fallback with its five witnesses, since those witnesses cannot be required inside the tested slab for an arbitrary $S$.

Now use the two orthogonal-slab replays with the volume trial $23/10$ and the inherited pitch bound. Their inputs are the two containing slabs for $S$, the marked pose and mandatory yaw constraints of $B$, and the tail of $S$. The companion strips are obtained from the occupied endpoints of $S_v$. All caps on this tail are valid by the same comparisons above. Each replay contradicts $|S|>23/10$. For the original statement take $S$ to be the closed intersection with the two given slabs. Inner regularity extends the same bound to measurable parts contained in both slabs. [Exact pitch replay](#the-first-pitch-bound-at-trial-2310) · [Exact orthogonal replays](#orthogonal-containing-slabs-constrain-the-same-tail)

### A small-pitch bisector slab cap for subsets

Suppose $|B|>23/10$ and $S\subseteq B$ is in a unit slab of absolute pitch at most $1/100$ with transverse projection along a square bisector. Then
$$
|S|\le 23153456644/10^{10}.
$$
Use the same marked window and paired-yaw inputs from $B$ as before, and the swept one-slab strips from the actual lower elbow approach. Every observed slab in that approach contains $S$, and its occupied sections fit the same windows. In the tested slab the single-slab centered strips only use the endpoints of sections of $S$. The checker uses no absolute support fallback, so the tested slab can be any such slab containing $S$.

The pitch intervals are $[0,300]$, $[300,600]$, $[600,900]$ and $[900,1000]$ at scale $10^5$. In each interval the ratio lower bound $1-(14/25)p_{\rm hi}$ includes a bisector. The corresponding upper caps at scale $10^{10}$ are 23093533444, 23124135044, 23153456644 and 23149683844. The test uses the same compulsory angle data and four independent angular boxes. [Swept strips](#all-slab-directions-swept-before-the-marked-diagonal) · [Exact checker](poses/swept_slab_check.py)

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --pitch-sector 0 1000
~~~

With absolute pitch at most $1/50$ and the transverse direction **exactly** a bisector, the same method gives $|S|<23184/10000$. This cover fixes the bisector direction before subdividing the pitches. It uses the same marked sweep and section data, with the corner witness taken from $B$. The two comparisons visit 3,136 and 3,232 slab boxes and give caps $23182658016/10^{10}$ and $23183901600/10^{10}$. [Exact bisector replay](poses/swept_slab_check.py)

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --small-pitch-bisector
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --small-pitch-bisector --alternate
~~~

For either pitch range, cutting an end layer of thickness $d$ from a widened bisector slab loses volume at most $30d/7$. To see this write the unit slab normal as $N=(p,N_1,N_2)$ in material coordinates. Each absolute transverse component exceeds $7/10$. Use $(s,z,v_2)$ as coordinates with $z=N\cdot(s,v_1,v_2)$. The volume Jacobian in these coordinates is $1/|N_1|$. At fixed $z,v_2$ the material direction with respect to $s$ is $(1,-p/N_1,0)$, and $|p/N_1|<1/35$. In the compulsory lower marked diagonal, the two planar components of the directed material axis are at least $(987/1000)/\sqrt2$. The perturbation of either planar component along the tilted line is bounded by $1/35$. Both resulting slopes exceed $2/3$. Thus the line's occupied $s$ length is below three, from the height-one incoming window and the width-one outgoing window at that same observed pose. Integrate over the end layer of width $d$ and the original coordinate $v_2$ of width one. [Compulsory diagonal](POSES.md) · [Exact slope inequality in Lean](JointBands.lean)

The subset comparison for an exact bisector extends to absolute pitch at most $7/125$. The primary and alternate angular partitions give caps $23197498368/10^{10}$ and $23197489390/10^{10}$ after 18,126 and 14,698 slab boxes, respectively. The alternate uses individual height layers. The volume hypotheses and the compulsory yaw inputs are the same as for the smaller pitch interval. Both caps are strictly below $9279/4000$, leaving a margin of $1/4000$ below $58/25$ for the [centered two-slab cut](BRIDGE_ROLL.md#centered-trimming-of-the-two-containing-slabs).

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --bisector-pitch 5600
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --bisector-pitch 5600 --alternate
~~~

### Zero-pitch slabs in the high-ratio sector

For a passing $B$ with $V>23/10$ at the same length range, the part $S$ in any unit slab with zero pitch and projected ratio at least $4/5$ has volume at most $23078586244/10^{10}$. This uses the same inherited diagonal window and swept strips. Fix the pitch box to $\{0\}$ and cover all transverse normals in that ratio range. The primary and alternate comparisons use 16,464 and 18,584 slab boxes, giving caps $23078586244/10^{10}$ and $23153589000/10^{10}$. The result holds for arbitrary slab offsets. [Integer checker](poses/swept_slab_check.py)

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --transverse-sector 4/5
python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --transverse-sector 4/5 --alternate
~~~

### Endpoint bands for the separated sections

The same no-switch argument gives more information before the cutoff $b_i+a_j$. If $\sigma(v)>D_{ij}$, write $S_v$ as the union of its fixed left and right parts on the entire chosen time interval. These two parts lie in the intersections of, respectively, all the left and all the right windows. For a threshold $u\ge\max(b_i,a_j)$ with $\ell(v)>u$, the left part has length greater than $u-b_i$, and the right part has length greater than $u-a_j$. Comparing the two ends of their respective window intersections yields
$$
\begin{aligned}
u-(b_i+a_j)&<L_j-L_i<a_i+b_i-u,\\
u-(b_i+a_j)&<R_j-R_i<a_j+b_j-u .
\end{aligned}
$$
For example, the left intersection has length at most $L_j+a_j-L_i$ and at most $L_i+a_i-L_j$. The right intersection gives the other row by reflection. These estimates are for the portion of the tail with span greater than $D_{ij}$. The portion with span at most $D_{ij}$ has the earlier outer-endpoint band. The large-span portion also satisfies $R-L>D_{ij}$ at every pose in the interval, which locates it relative to the small-span band when the affine intercepts are retained.

### Common support values across different yaw angles

At compulsory poses in either planar elbow projection, normalize the two outer planar supports. In one fixed material frame the necessary longitudinal interval is $L_i(v)\le s\le R_i(v)$ with
$$
R_i(v)=\max_{(t,w)\in B}\bigl[t+a_i\cdot(v-w)\bigr],\qquad
L_i(v)=\min_{(t,w)\in B}\bigl[t+b_i\cdot(v-w)\bigr].
$$
Here $a_i,b_i$ are the slope vectors of the two affine outer endpoints. The extrema are over the same body for every marked pose. Thus $R_i(v)$ is a convex function of its slope vector, and $L_i(v)$ is concave in its slope vector. Their intercepts have Lipschitz constant $1/2$ in the $\ell^1$ metric on slopes, since $w$ lies in the centered unit square. At a general material line that constant is at most one. In particular, if
$$
\|a_i-(\lambda a_j+(1-\lambda)a_k)\|_1\le\varepsilon,\qquad 0\le\lambda\le1,
$$
then $R_i(v)\le\lambda R_j(v)+(1-\lambda)R_k(v)+\varepsilon$. The reversed lower inequality holds for the $L$ slopes. Subtracting the same occupied endpoint on the material line gives the corresponding interpolation inequality for its missed lengths. These restrictions retain relations among several absolute window positions.

For finitely many fixed slope vectors, a finite linear feasibility system describes the possible outer-support intercepts. Write $\rho_i=R_i(0)$ and $\lambda_i=L_i(0)$ and let $P$ be the intersection of the outer strips $s-a_i\cdot v\le\rho_i$ and $s-b_i\cdot v\ge\lambda_i$ with the compact material block. Each face prescribed by an equality must have a witness in $P$, since its extremum is attained on the actual body. Conversely if all prescribed faces have witnesses, $P$ realizes those outer-support values. Existence of each witness is a system of linear inequalities in its own coordinates and the common intercept variables. For slope interval boxes use a reference slope and increase the corresponding slab margin by half the $\ell^1$ coefficient error. Require each face witness to lie within that same error from equality. This is a linear necessary condition for the actual intercepts even when the slopes range over closed boxes. The reentrant masks and the intervening poses impose further conditions.

### Comparing the two absolute diagonal spans

For $M\ge3999/1000$, the crossed sector has volume at most $23/10$ under compatible-slab pitch and ratio bounds $1001/10000$ and $4001/10000$. This test uses the two diagonal intercepts at once. Let $D_i(v)$ be the two affine outer spans. At $\ell(v)>u\ge c$, the actual material span $\sigma(v)$ satisfies
$$
\sigma(v)\le D_i(v)\le \sigma(v)+2c-u.
$$
The upper bound follows from the combined missing lengths at the two outer ends of its material section. Consequently $|D_1(v)-D_2(v)|\le 2c-u$. The same transverse set must satisfy the two absolute bands $u\le D_i(v)\le H(u)$ and this third affine band. For $u<c$, keep the absolute bands with the uniform outer-span bound in place of the high-tail bound. [Lean span difference](JointBands.lean)

Under a trial $V>T$ each diagonal intercept lies between $T$ and $3c$. The lower bound uses $\|\nabla D_i\|_1/2\le c<T$. If its intercept were at most $T$, the nonnegative length on a line would be bounded by $T+\nabla D_i\cdot v$, whose integral is $T$. For the upper bound the body meets both arms at the marked diagonal, since a single arm gives line lengths at most $c$. Connectedness supplies a point in the corner square. Its span satisfies $D_i(v)\le2c$, and the gradient variation from that point to the center of the material square is at most $c$.

The exact checker fixes one box for the angular pair and one closed interval for each intercept over the entire height integral. It clips the original square by the three noncentered bands using outward coefficient errors. At each height it keeps the smaller of that area and the centered bound from both marked slabs. It bisects an unresolved intercept interval and keeps both closed halves. The two runs give caps $5749996971/2500000000$ and $11499992167/5000000000$. A trial at $9/4$ leaves unresolved boxes with these same geometric constraints.

    python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --paired-intercepts --angle-den 299 --roll-den 233 --pitch-den 587
    python3 results/orourke-3d-sofa/upper/poses/bridge_subset.py --paired-intercepts

#### A closed upper formula near perpendicular diagonal directions

Suppose the two marked diagonal span directions belong to different material axes, their transverse ratios are at most $r$, and their projected longitudinal lengths are at least $\kappa_*>r$. This paragraph uses constraints only at the two marked poses. Put
$$
c=\sqrt2/\kappa_*,\qquad d=\frac{1-r/\kappa_*}{\sqrt{1+r^2}}.
$$
The span difference inequality gives on all material lines
$$
\ell(v)\le c+\big(c-|D_1(v)-D_2(v)|\big)_+ .
$$
Indeed for $\ell(v)>c$ both diagonal windows contribute and the inequality follows from the common occupied span. Every line with $\ell(v)\le c$ already satisfies it.

The two absolute components of $\nabla(D_1-D_2)$ are at least $2d$. In each component one of the span directions has its dominant coordinate, of magnitude at least $1/\sqrt{1+r^2}$ before dividing by its projected longitudinal length. The other has magnitude at most $r/(\kappa_*\sqrt{1+r^2})$ after that division. Subtracting the components gives the stated lower bound regardless of their signs.

For uniform $v$ in the square, $D_1(v)-D_2(v)$ is an offset plus two centered independent uniforms of widths at least $2d$. The mass of a symmetric interval is maximized at offset zero by symmetric unimodality. At zero offset, the mass decreases as either width increases. For example, conditioning on one coordinate gives an even function of the other, decreasing in the absolute value of that coordinate. Averaging it over a wider centered interval decreases its average. Integrating the symmetric interval masses up to $c$ now bounds the positive-part moment by that for widths both equal to $2d$. Their sum has triangular density $(2d-|x|)/(4d^2)$ on $|x|\le2d$. Integrating gives
$$
V\le
\begin{cases}
c+c^2/(2d)-c^3/(12d^2),&c\le2d,\\
2c-2d/3,&c\ge2d.
\end{cases}
$$

With precisely perpendicular square-axis span directions and zero pitch at the two diagonals, this gives $1+5\sqrt2/6$. If the marked pitches are at most $1001/10000$ and the ratios at most $1/10$, one may enlarge $c$ to $711/500$ and decrease $d$ to $179/200$. This gives the rational volume cap $902161593/400512500<1127/500$. The replacements use monotonicity of the positive-part moment in $c$ and in the two uniform widths. [Scalar comparisons](JointBands.lean)

#### The exact two-pose relaxation and an obstruction between the poses

With exactly perpendicular material-axis directions and zero pitch at the marked diagonals, the largest connected material common to the two poses has volume $2\sqrt2-2/3$. Full traversals with these marked frames have supremum at most $2\sqrt2-2/3-10^{-6}$.

Here $c=\sqrt2$. In material coordinates $(s,u_1,u_2)$ with $0\le u_i\le1$, the two diagonal constraints take the forms
$$
|s-J_i|+d_i-c\le u_i\le |s-J_i|+d_i.
$$
The perpendicular orientation and zero pitch let the two masks use separate material coordinates, after reflections of the entrance square. If $d_i<0$, the empty station gap confines a connected body to one lobe of that diagonal mask. Its volume is at most $c$. For $d_i\ge0$, let $f_i(s)$ be the occupied interval length of the *mask* in its $u_i$ coordinate. Then
$$
|B|\le\int_{\mathbb R} f_1(s)f_2(s)\,ds
\le\left(\int f_1^2\,\int f_2^2\right)^{1/2}
\le 2c-2/3 .
$$
To obtain the last inequality, integrate on the two halves of the material line with $t=|s-J_i|+d_i$. The interval length of $[t-c,t]\cap[0,1]$ rises linearly from zero to one, stays one for length $c-1$, and decreases linearly to zero. The upper value is attained at $d_i=0$.

Take both $d_i=0$ and a common $J_i$. The intersection of these two masks has connected transverse fibers and projects onto one closed interval, so it is connected and realizes the equality. Conversely equality forces both $d_i=0$ and equality in Cauchy–Schwarz. The mask profiles then coincide, which forces their centers $J_i$ to agree. Since the common mask is the closure of its interior, a compact body of its full measure must fill it.

The filled mask has a material line at $u_1=u_2=1$ with two full intervals of length $c$ and span $2(1+c)$. Before the first diagonal a full traversal must also visit projected yaw $\pi/6$ while remaining in the first perpendicular slab. The line's occupied length is $2c$, so the slab pitch there is at most $1/(2c)$, and the projected longitudinal component $\kappa$ is at least $\sqrt{7/8}>7/8$. The two available windows at that angle have lengths $2/\kappa$ and $2/(\sqrt3\,\kappa)$. The shorter is below $c$ and their sum is below four, strictly less than the occupied span. Thus the windows must be disjoint to contain both ends. Each full connected interval must then lie in one of the two windows. The shorter window excludes this possibility.

For the quantitative gap put $A_0=2c-2/3$ and $\epsilon=10^{-6}$. Suppose $V\ge A_0-\epsilon$. By the product bound, $\int f_i^2\ge V^2/A_0\ge A_0-2\epsilon$. Therefore the omitted initial parts of the rising ramps have square integrals at most $2\epsilon$. Both $d_i<1$ and $2d_i^3/3\le2\epsilon$, so $d_i<3/200$. Also $\int(f_1-f_2)^2\le2\epsilon$. The right endpoints of the two supports are $J_i+c+1-d_i$. If they differ by $\Delta\ge0$, the square integral over the excess right ramp is at least $\min(1,\Delta)^3/3$. Thus $\Delta<1/50$ and $|J_1-J_2|<7/200$.

Consider the transverse square $17/20\le u_i\le87/100$, of area $1/2500$. On each such line put $\tau_i=u_i-d_i$. Both $\tau_i$ are at least $167/200$, and their difference in absolute value is at most $7/200$. The two matching pairs of intervals in the two diagonal masks have combined intersection length
$$
2c-|J_1-J_2+\tau_1-\tau_2|-|J_1-J_2-\tau_1+\tau_2|
\ge 2c-7/100 .
$$
The left and right intersections are disjoint. At the $\pi/6$ pose, the volume condition gives pitch less than $1/2$. The shorter and longer windows are then shorter than $4/3$ and $7/3$ respectively. If a material line in the indicated square had length above $c+4/3$, its longer window at $\pi/6$ would have to meet both first-diagonal windows, since it would contain more than $c$. It would then spend at least $2\tau_1\ge167/100$ in their gap. The total length could be at most $11/3-167/100<c+4/3$, a contradiction.

The common two-pose mask therefore loses at least $c-4/3-7/100$ per line on that transverse square in a full traversal. This is more than $16/1500$ by $c>707/500$. The resulting missing volume exceeds $\epsilon$, contradicting $V\ge A_0-\epsilon$. [Scalar comparisons](JointBands.lean)

#### A larger gap for perpendicular zero-pitch marked diagonals

Every passage with the same perpendicular zero-pitch marked frames has volume at most $2\sqrt2-2/3-3/500$ at clear length $M\ge3999/1000$. This uses the universal chord envelope on the whole passage and keeps arbitrary pitches at the other poses.

Retain the preceding notation and put $\epsilon=3/500$. Suppose $V\ge A_0-\epsilon$. As before $\int f_i^2\ge A_0-2\epsilon$, $d_i^3\le3\epsilon$, and $\int(f_1-f_2)^2\le2\epsilon$. Thus each $d_i<263/1000$. The last unit of each right support interval is a descending ramp of slope minus one. If the two right support endpoints differ by $\Delta\le1$, the ramps overlap for length $1-\Delta$ with constant difference $\Delta$. The excess tail also gives squared difference integral $\Delta^3/3$. Hence the total squared difference there is at least $\Delta^2(1-2\Delta/3)$. A difference at least one would already cost at least $1/3$, so the endpoint difference is at most $\sqrt{6\epsilon}<19/100$. The same statements hold at the left endpoints.

The right and left ramp comparison regions are disjoint because either profile's support length exceeds two. Their squared endpoint differences sum to $2((J_1-J_2)^2+(d_1-d_2)^2)$. Since $1-2\Delta/3>131/150$ there, $|J_1-J_2|$ and $|d_1-d_2|$ are each less than $83/1000$.

On the material square $4/5\le u_1,u_2\le1$ both $\tau_i=u_i-d_i$ exceed $537/1000$. The common diagonal windows have gap at least $2\max(\tau_1,\tau_2)>537/500$. Their combined length is at least $2c-2(|u_1-u_2|+83/1000)$, using the difference of the two pairs of matching endpoints. Material in only one of these windows has length at most $c$. With material in both, occupied length above $237/100$ would give span above $537/500+237/100=861/250$. The universal chord envelope gives occupied length below $237/100$ for that span. This follows from its monotone axial cap and the rational comparison

$$
(D-237/100)^2(D+1)<D^2(D-3)\qquad\text{at }D=861/250.
$$

The missing length on the indicated square is therefore at least $(73/250-2|u_1-u_2|)_+$, using $c>707/500$. For a square of side $a$ the area density of the absolute coordinate difference $r$ is $2(a-r)$ on $[0,a]$. Integrating the stated deficit with $a=1/5$ gives $(1/5)(73/250)^2/2-(73/250)^3/12=1209683/187500000>\epsilon$. Thus the total volume is below $A_0-\epsilon$, since the common diagonal mask has volume at most $A_0$. [Longitudinal chord envelope](AXIAL_CHORD.md#the-exact-axial-interval-from-1)

### A compatible slab nearly parallel to a marked span direction

Suppose $M\ge3999/1000$ and every compatible slab has absolute longitudinal component at most $13/100$. At one compulsory diagonal let its pitch and transverse ratio be at most $1/100$. Suppose there is another compatible slab with pitch magnitude in $[1/10,13/100]$ and projected transverse ratio at most $1/100$, nearest the same material axis as the marked span direction. Then $V\le47/20$.

Choose the common transverse coordinate $x$ along that axis. The marked diagonal has projected longitudinal factor $\kappa_d>9999/10000$, and its midpoint slope is $q h^\perp$ with $|q|\le 100/9999$. Its span and width satisfy
$$
|D(v)-D_0-2x|\le11/1000,\qquad c\le14144/10000 .
$$
Indeed, the difference between $2h/\kappa_d$ and the scaled coordinate direction has $\ell^1$ norm at most $202/9999$. The other slab's centered affine coordinate, evaluated at the diagonal midpoint station, is $G(v)=G_0+g\cdot v$. Its slope is the projected normal $\sqrt{1-p^2}\,n$ plus $p q h^\perp$, where $p>0$ by orienting the slab normal. When the dominant coordinate of $n$ is negative, replace $G$ by $-G$ for estimating lengths, since the two diagonal windows are symmetric in the longitudinal coordinate about their common midpoint. The resulting coordinate satisfies
$$
\left|G(v)-G_0-\sqrt{1-p^2}\,x\right|\le7/1000 .
$$
For the dominant component, the cosine of either axis error exceeds $9999/10000$. The smaller component of each projected unit direction is at most $1/100$. The remaining midpoint error is at most $(13/100)(100/9999)(101/100)/2$. These bounds give the two displayed errors. [Lean scalar comparisons](JointBands.lean)

Under $V>47/20$, the outer intercept lies in $[47/20,3c]$. A line of length greater than $47/20$ has $|G(v)|\le1/2$ by the compatible slab midpoint bound, so $|G_0|\le101/100$. The checker holds a box of $D_0,G_0,p$ fixed while integrating. On a column of the $x$ coordinate it encloses both full diagonal windows and the slab's allowable interval in $s-J_d(v)$. It intersects the slab interval with the enlarged diagonal windows and takes their union length. Thus the location of the slab interval contributes even when the two projected gradients are parallel.

The paired yaw envelope gives an additional length bound. For a trial line length $u>2/\kappa_*$ with $\kappa_*=\sqrt{1-(13/100)^2}$, a line of length greater than $u$ has
$$
D(v)\le 2c-u/2+\frac{u/2}{\sqrt{(\kappa_*u/2)^2-1}} .
$$
This follows by adding $2c-u$ to the inverse occupied span bound. The right side decreases with $u$. A lower enclosure of $D(v)$ and an upper enclosure of $c$ can rule out lengths above $u$ by squaring the positive terms. The checker performs that comparison with integers and binary searches for an outward upper length bound. It integrates the smaller of that length and the two-window union length over the whole material square, with the other transverse coordinate accounted for by the uniform errors above.

The two covers visit 17,513 and 26,907 parameter boxes and give upper volumes $2349999975000/10^{12}$ and $2349999962000/10^{12}$. They use 1,000 and 500 longitudinal projection columns in the transverse square, respectively.

    c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/near_parallel_slab.cpp -o /tmp/near-parallel-slab
    /tmp/near-parallel-slab
    /tmp/near-parallel-slab --alternate

The same interval comparison works without the two coordinate-axis ratio assumptions. Keep the marked pitch at most $1/100$, the full compatible-slab bound $13/100$, and the test-slab pitch in $[1/10,13/100]$. If its projected direction satisfies $\min(\|n-h\|,\|n+h\|)\le 1/100$, the volume is at most $237/100$. Use $x=h\cdot v$ and the sign of $G$ that makes $n$ close to $h$. Since $|v|\le1/\sqrt2<177/250$, the uniform span and slab errors may be taken as $1/5000$ and $41/5000$. The center bound on $G_0$ is then $61/50$.

In this case the distribution of $x$ depends on $h$. Enclose the ratio of the two absolute components of $h$ in a closed box and choose a fixed reference vector in the outward coefficient intervals. If $x_0$ is the projection by this reference vector, $|x-x_0|$ is at most half the $\ell^1$ coefficient error. Each integration column uses that enlarged interval for $x$ and its exact outward probability for $x_0$. The latter is the difference of two values of the two-uniform cumulative distribution. It treats every transverse condition through the same reference projection. The two covers visit 113,782 and 103,046 boxes and give upper volumes $2369999481569/10^{12}$ and $2369999998579/10^{12}$.

    /tmp/near-parallel-slab --all-directions
    /tmp/near-parallel-slab --all-directions --alternate

The same all-directions hypotheses give the smaller upper bound $59/25$ when the two available longitudinal intervals in each projected column are treated separately. Use the [two-interval formula](BRIDGE_ABSOLUTE.md#two-intervals-reduce-to-one-scalar-comparison) with the lower rescaling factor $991/1000$. For each cutoff $a\in\{2.88,2.95,3.05,3.20,3.40,3.65\}$ the packed occupied length using both components is bounded by the larger of $(a-g)_+$ and the sum of the two interval lengths individually capped at $m_*(991a/1000)/(991/1000)$. If the original column mask has one component, use the short-span cap and the interval length. Retain also the earlier outer-span comparison. The two exact covers visit 130,282 and 120,710 parameter boxes and give bounds $2359999974318/10^{12}$ and $2359999860967/10^{12}$.

    /tmp/near-parallel-slab --all-directions --packed
    /tmp/near-parallel-slab --all-directions --packed --alternate

The profile also excludes test-slab pitches in $[13/100,27/125]$ at volume $59/25$ if the compatible-slab pitch upper bound is $27/125$ and the same marked pitch and direction comparisons hold. Use the [wider paired span theorem](#an-earlier-paired-envelope-using-the-reverse-entrance-angle) with lower factor $976/1000$ and its squared lower bound $9525/10000$. The center row error is at most $88/10000$, by $\|n-h\|\le1/100$ and $p|q_d|\le(27/125)/\sqrt{9999}$. The bound $122/100$ for its intercept still follows from a line of length above the target. The test span list now begins at $2.91$ and retains the other cutoffs. Two covers visit 126,212 and 178,154 parameter boxes and give upper volumes $2359999944263/10^{12}$ and $2359999831682/10^{12}$.

    /tmp/near-parallel-slab --all-directions --packed --wider-pitch
    /tmp/near-parallel-slab --all-directions --packed --wider-pitch --alternate

The corresponding angular comparison certifies a box by this result only when its full test-pitch interval is within $[13/100,27/125]$, the upper marked window length certifies marked pitch at most $1/100$, and the whole relative direction box has distance at most $1/100$ from parallel up to sign. This is the optional `--wider-parallel-exclusion` test after the wider paired range has been justified. The largest returned leaf cap for this step is the rational upper from the preceding cover rounded outward to the volume scale of the polygon checker.

The optional progressive height integrator uses groups of 16 and four neighboring heights before the fine input layers on the same angular box. For each merged group the constraints at its left endpoint bound the tail on the entire height interval, and the weights are added exactly. A strict comparison by one of these integrals closes that angular box. The fine integral is needed only when the coarse ones leave the threshold possible. Subdividing the highest pitch intervals separately then keeps their certified coverage when a lower interval survives.

### Combining the paired span with a nearly transverse slab

Suppose an occupied line has length greater than $u$. Write $D=D_0+2g\cdot w$ for its marked diagonal span. The [paired yaw envelope](#an-earlier-paired-envelope-using-the-reverse-entrance-angle) gives $u\le D\le H(u)$, with $H(u)\le4c$ in all cases and $H(u)\le\sigma_{\rm up}(u)+2c-u$ when $u\ge c$. Here $c$ is an outward upper diagonal window length and $\sigma_{\rm up}$ is the paired inverse span. In the coordinate $t=s-J(w)$ the two occupied extrema satisfy $t_{\rm lo}\le D/2-u$ and $t_{\rm hi}\ge-D/2+u$. A compatible slab with longitudinal component $p\ge0$ has equation $|pt+G(w)|\le1/2$. Substituting the two extrema gives

$$
|G(w)|\le\frac{1+p(H(u)-2u)}2.
$$

The upper span bound supplies both a centered strip in the true diagonal direction and this strip for the center coordinate of the actual slab. Their intersection with the other centered polygons is the `--paired-span-strips` comparison. The half-difference argument applies to both strips simultaneously, including when the offsets are unknown.

There is a direct analytic estimate near a material square axis. If $|g\cdot w-w_1|\le\epsilon$, the first strip places $w_1$ in an interval of length at most $w_*=\min(1,(H(u)-u)/2+2\epsilon)$. The second imposes a strip of width $W=1+p(H(u)-2u)$ through the rectangle of side lengths $w_*,1$. Its maximal area is the centered strip area, since the sum of two independent centered uniforms has symmetric unimodal density. If the absolute coefficients are $a,b$, this area is $w_*$ times the centered interval mass of the two uniforms of widths $aw_*,b$. The mass decreases as either width grows, by conditioning on the other coordinate. The three branches for widths $A,B$ are $W/\max(A,B)$ for $W\le|A-B|$, $1-(A+B-W)^2/(4AB)$ for $|A-B|\le W\le A+B$, and one for $W\ge A+B$.

For compatible pitch at most $4007/25000$ and clear length at least $3999/1000$, use $\kappa_*=987/1000$. When the marked direction is exactly a material axis and its pitch correction is zero, a zero-pitch test slab with exactly equal projected components gives upper caps $2273219/10^6$ and $2273552/10^6$ on two height grids. In that case the available second coordinate length on the first coordinate is a shifted function $\min(1,[1/2+1/\sqrt2-|x|]_+)$. Its maximal integral through an interval of length $w_*$ is $w_*-(w_*/2-(1/\sqrt2-1/2))_+^2$. Both caps are uniform in the absolute offsets.

More generally, when $|h_y|\le3/200$ after a signed permutation and $|q|\le1/50$, use $\epsilon=1/125$ and $c\le14145/10000$. These follow from $\sqrt{1+q^2}\le4001/4000$ and $h_x\ge3999/4000$. For a test slab with $0\le p\le1/50$ and projected ratio at least $4/5$, the two height grids give $2350757/10^6$ and $2349881/10^6$. The calculation covers the two pitch intervals of length $1/100$ and both orders of the test slab's two absolute components. On a ratio interval $[r_0,r_1]$ use the component lower bounds $1/\sqrt{1+r_1^2}$ and $r_0/\sqrt{1+r_0^2}$, then include the test pitch and center correction in $a,b$. The option `--near-axis-exclusion` uses this verified bound on an angular box contained in the stated ranges.

```sh
python3 results/orourke-3d-sofa/upper/poses/axis_strip.py
python3 results/orourke-3d-sofa/upper/poses/axis_strip.py --alternate
```

### Retaining both absolute slab offsets

At a marked diagonal put $t=s-J(w)$ and $p_d=q/\sqrt{1+q^2}$, where $q$ is the signed center correction multiplying $h^\perp$. In this sheared coordinate the diagonal endpoints are $\pm D(w)/2$, with $D(w)=D_0+2\sqrt{1+q^2}h\cdot w$ and both window lengths $c=\sqrt{2(1+q^2)}$. The shear preserves volume and the longitudinal span and length on each material line. The compatible test slab and the marked diagonal's own perpendicular slab cut it by the two simultaneous inequalities

$$
\begin{split}
 |p t+B+ (\sqrt{1-p^2}n+pq h^\perp)\cdot w|&\le1/2,\\
 |p_d t+B_d+\sqrt{1+q^2}h^\perp\cdot w|&\le1/2 .
\end{split}
$$

Here $B,B_d$ are the true absolute intercepts. The second row uses the [marked-slab identity](#the-unit-slab-at-a-diagonal-supplies-its-own-perpendicular-strip). Both windows can be split at $t=0$ while keeping their union. Each half is a single longitudinal interval after both slabs are applied. The packed two-interval formula then gives an upper bound for the actual occupied length. The paired yaw hypothesis used in that formula holds if the compatible pitch bound is at most $27/125$ and the volume and clear length satisfy the [diameter estimate](AXIAL_CHORD.md#scope-and-transfer).

For a trial volume $T>c$, the diagonal span intercept lies in $[T,3c]$. The lower endpoint follows by expanding the positive-part integral if $D_0<T$, since $T>\|\sqrt{1+q^2}h\|_1$. At the upper endpoint use the material point in the marked corner cube and $\|\sqrt{1+q^2}h\|_1\le c$. Both slab intercepts lie in compact intervals given by their linear rows on $|t|\le(D_0+\|\sqrt{1+q^2}h\|_1)/2$ and $w\in Q$. All three intercepts are bisected as shared parameters for the same material mask. At each transverse cell the checker encloses the two entire intervals before using the span cuts. This retains both absolute slab offsets in the longitudinal integral.

One exact comparison uses $M\ge3999/1000$, a compatible pitch upper bound $4007/25000$ and the following closed intervals, given at scale $10^6$.

| Parameter | Interval |
| --- | --- |
| $p$ | $[146000,154000]$ |
| $q$ | $[-20000,20000]$ |
| $h_x,h_y$ | $[999000,1000000],[-30000,30000]$ |
| $n_x,n_y$ | $[340000,390000],[-940000,-920000]$ |

An ordinary body with such a marked diagonal and a compatible test slab has volume at most $59/25$. Using the lower projected factor $987/1000$, the independent integer meshes 44 and 53 cover all placements in 87,399 and 23,165 boxes. The largest outward caps are $2359999/10^6$ and $2359960/10^6$. This branch covers nonparallel normals and requires no simultaneous-wing pose.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/slab_absolute.cpp -o /tmp/sofa-slab-absolute
/tmp/sofa-slab-absolute
/tmp/sofa-slab-absolute --alternate
```

The marked elbow placement can additionally be normalized to the two actual outer supports. Translate toward its outer vertical wall until the rightmost point is at that wall, and toward the floor until the lowest point is on the floor. The closed elbow and its perpendicular slab still contain the body. Compactness supplies material points at both outer stations $t=\pm D(w)/2$. Since $V>c$, the body meets both exclusive windows even in this normalization. Apply connectedness to the difference of the nonnegative multiples of the two signed reentrant wall functions, and take limits of the ratio of the multiples. This supplies points at $t=0$ and $t=\pm(c-D(w)/2)$ within the overlap of the two windows. The five station checks are affine feasibility tests with both absolute slabs in the same material square. The optional `--supports` performs them, and the two listed local covers still certify the same caps with this option.

The optional `--absolute-slab-fallback` in the polygon checker applies these same geometric inequalities on a residual angular box after using the centered and diagonal-intercept tests. It bounds $|q|$ from the marked window length and, on positive test-pitch boxes, also divides the enclosed product $pq$ by that pitch. It can use the same two-turn tail bounds by taking layerwise minima with the joined-mask section integral. A fallback box is excluded only when all its allowable offsets have been covered.

## Reproduction

### The first pitch bound at trial $23/10$

For a passage of volume greater than $23/10$ and clear length at least $3999/1000$, the first-crossing sine $69/80$ and the chord comparison give $p\le15976/100000$ in 19 refinements. The last excluded band through $16576/100000$ has cap $22999999552/10^{10}$. The replay disables the absolute-slab fallback with support witnesses, so this prefix also applies to containing slabs for subsets of volume greater than $23/10$ by the induction above. This gives the pitch input for the single-column polar estimate at the same volume. [First-crossing proof](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310) · [Polar column comparison](BRIDGE_ROLL.md#using-the-pitch-of-the-particular-containing-slab)

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --pitch-prefix-230
~~~

### The upper bound $233/100$ using both bridge height anchors

For $3999/1000\le M\le4$ suppose the volume is greater than $233/100$. The first angular stages use the compulsory first-crossing sine $69/80$. The pitch stage reaches $14272/100000$ on pass 20. Its last excluded band has cap $23299998331/10^{10}$. With the larger pitch enclosure $15391/100000$, the ratio range $[4/5,1]$ has cap $5824999989/2500000000$. [First-crossing input](FIRST_CROSSING.md#the-larger-ellipsoid-lowers-the-volume-hypothesis-to-233100)

Next use the compulsory yaw range through $\pi/3$ at both ends, which holds at this lower trial volume by the larger ellipsoid. Use sine $866025/10^6$ for the rational yaw lists. All entries below use the previous restrictions in the same order.

| Exclusion | Resulting restriction | Volume cap in the excluded range |
| --- | --- | --- |
| Pitch from $12472/100000$ through $14272/100000$ | $p\le12472/100000$ | $2912499933/1250000000$ |
| Ratio from $7/10$ through $4/5$ | $r\le7/10$ | $2329999887/10^9$ |
| Ratio from $3/5$ through $7/10$ | $r\le3/5$ | $11649999967/5000000000$ |
| Pitch from $11272/100000$ through $12472/100000$ | $p\le11272/100000$ | $5824999857/2500000000$ |
| Pitch from $10072/100000$ through $11272/100000$ | $p\le10072/100000$ | $11649999981/5000000000$ |
| Pitch from $9672/100000$ through $10072/100000$ | $p\le9672/100000$ | $23299999737/10^{10}$ |
| Ratio from $1/2$ through $3/5$ | $r\le1/2$ | $5824999861/2500000000$ |
| Ratio from $2/5$ through $1/2$ | $r\le2/5$ | $23299999937/10^{10}$ |

The resulting pitch and ratio enter the [conditional $233/100$ absolute bridge proof](BRIDGE_ABSOLUTE.md#conditional-upper-bound-233100-near-clear-length-four). It retains both obligatory core anchors within the appropriate marked windows. Both closing bridge partitions contradict the trial volume. The two final ratio bands also pass on the alternate angle partition, with caps $5824999937/2500000000$ and $11649999973/5000000000$. Length compression gives the bound for all $M\ge4$, and the left-limit theorem gives the same bound for $W(4)$. Both commands use the primary angular prefix. The alternate command uses the independent final ratio tests and closing bridge partition. [Compulsory yaw through $\pi/3$](FIRST_CROSSING.md#the-supplementary-range-through-pi3) · [Length compression](../extremal/ORIENTATIONS.md#which-supremum-can-be-larger) · [Left-limit theorem](../extremal/RELAXATION.md#compactness-and-attainment-for-the-relaxed-problem)

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 233/100
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 233/100 --alternate
~~~

### The upper bound $2329/1000$ at exact clear length four

The primary angular run at this trial excludes compatible slab pitches above $9672/100000$ and projected transverse ratios above $2/5$. It uses the compulsory yaw through $\pi/3$ already proved at volume $23/10$. The last pitch interval $[9672/100000,10072/100000]$ has cap $23289999937/10^{10}$. The ratio intervals $[1/2,3/5]$ and $[2/5,1/2]$ have caps $23289998769/10^{10}$ and $5822499997/2500000000$, respectively. The signed-window proof excludes opposite and crossed sectors at the resulting slab bounds. The same-sector proof forces a polar bisector with both wings, and the absolute comparison at exact clear length four closes both inclination bands. This gives $V^*(K_4)\le2329/1000$. Length compression gives the same upper bound for $M\ge4$. [Exact $K_4$ absolute comparison](BRIDGE_ABSOLUTE.md#absolute-comparison-at-the-exact-k_4-trial-23291000)

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 2329/1000
~~~

Add `--angular-only` to replay the angular prefix separately. The exact-length bridge comparison uses both actual heights one and five. The preceding $233/100$ argument supplies the bound for $3999/1000\le M<4$ and the relaxed value $W(4)$.

An earlier attempt to exclude compatible ratios in $[91/100,1]$ at volume $23/10$ has an unresolved angular box. In the checker order its intervals at scale $10^5$ are $[2362,2400]$, $[99996,99997]$, $[-882,-855]$, $[73889,73913]$, $[67357,67383]$ and $[-140,-116]$. These are the pitch, the two marked span coordinates, the two slab-normal coordinates and the offset parameter. The marked window bound is $143127/10^5$. The outward cap $23000693000/10^{10}$ is above the trial. This identifies the first box that needs a new constraint in that run.

### The upper bound $117/50$ using the positions of both wings

For $3999/1000\le M\le4$, suppose an ordinary passage has volume greater than $117/50$. The first-crossing inclination theorem at that same volume supplies the two compulsory yaw ranges with sine up to $69/80$. The slab estimates use the complementary yaw windows and the universal inverse chord span. Use the resulting end bands in the centered slab polygons and retain both absolute slab offsets where needed. The first pitch stage reaches $15391/100000$ after 19 refinements on the primary partition. Its final excluded band peaks at $23399931677/10^{10}$. The independent partition reaches $15279/100000$ after 21 refinements with a final cap of $11699846149/5000000000$. Both subsequent stages use the common pitch enclosure $15391/100000$. [First-crossing input](END_BANDS.md#exact-replay) · [Absolute slab offsets](#retaining-both-absolute-slab-offsets)

At that pitch, apply the slab comparisons successively to the ratio ranges $[4/5,1]$, $[7/10,4/5]$ and $[3/5,7/10]$. The primary caps are $5849999897/2500000000$, $11699999059/5000000000$ and $2924999981/1250000000$. The independent caps are $73124999/31250000$, $116999997/50000000$ and $292499999/125000000$. The hypothesis of volume greater than $117/50$ therefore gives the ratio bound $3/5$. Recompute the signed yaw and slice comparisons with that bound.

| Exclusion | Resulting restriction | Primary volume cap | Independent angle partition cap |
| --- | --- | --- | --- |
| Pitch from $13591/100000$ through $15391/100000$ | $p\le13591/100000$ | $1169993867/500000000$ | $36562443/15625000$ |
| Pitch from $11791/100000$ through $13591/100000$ | $p\le11791/100000$ | $292499969/125000000$ | $584999341/250000000$ |
| Ratio from $1/2$ through $3/5$ | $r\le1/2$ | $23399998087/10^{10}$ | $11699999063/5000000000$ |
| Ratio from $2/5$ through $1/2$ | $r\le2/5$ | $11699999827/5000000000$ | $5849999973/2500000000$ |
| Pitch from $9991/100000$ through $11791/100000$ | $p\le9991/100000$ | $5849999697/2500000000$ | $5849996881/2500000000$ |

These hypotheses give the [absolute bridge contradiction at $117/50$](BRIDGE_ABSOLUTE.md#conditional-upper-bound-11750-near-clear-length-four). In the different-sector branch it uses the two marked diagonal windows with their own supporting slab directions. In the aligned branch it applies at a forced simultaneous-wing pose and uses the positions of its core and both wings in the same material frame as the marked diagonal.

The resulting bound holds for $K_4$ and for $W(4)$ by the [left-limit theorem](../extremal/RELAXATION.md#compactness-and-attainment-for-the-relaxed-problem). For $M\ge4$ the diameter bound gives a height span at most $\sqrt{33}<6$ at every pose, allowing the [continuous compression from $K_M$ to $K_4$](../extremal/ORIENTATIONS.md#which-supremum-can-be-larger). Thus the same upper bound applies to the stabilized distant-turn value.

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 117/50
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 117/50 --alternate
~~~

### The upper bound $47/20$ from the universal chord

Assume an ordinary passage of volume above $47/20$. Use the compulsory first-crossing yaw sine $69/80$, valid starting at volume $117/50$. The slab tests with the complementary yaw range first give pitch at most $23109/100000$. The final band of that prefix has cap $23499997580/10^{10}$.

The chord inverse now supplies an outer-span estimate at every pitch. For a material line of occupied length above $u\in(2,3)$ its occupied span is less than $\frac u4(1+\sqrt{(u+6)/(u-2)})$. Intersect this with the complementary yaw span estimate wherever both apply. The resulting two span strips use the same actual marked diagonal and slab normal. They apply also when the compatible pitch range is wider than the full paired-yaw range. [Universal inverse span](AXIAL_CHORD.md#the-exact-axial-interval-from-1) · [Span strips](#combining-the-paired-span-with-a-nearly-transverse-slab)

| Pitch interval at scale $10^5$ | Primary volume cap | Independent angle partition cap |
| --- | ---: | ---: |
| $[21309,23109]$ | $145456141/62500000$ | $2909106333/1250000000$ |
| $[19509,21309]$ | $1456308337/625000000$ | $2912487869/1250000000$ |
| $[17709,19509]$ | $11683084531/5000000000$ | $2336520603/1000000000$ |
| $[15909,17709]$ | $146396431/62500000$ | $182987193/78125000$ |

At pitch at most $15909/100000$ the same comparisons exclude transverse ratios in successive intervals as follows.

| Exclude ratios from | Primary cap | Independent angle partition cap |
| --- | ---: | ---: |
| $4/5$ | $234999993/100000000$ | $2937499953/1250000000$ |
| $7/10$ | $23499999/10000000$ | $587499971/250000000$ |
| $3/5$ | $234999991/100000000$ | $11749999831/5000000000$ |
| $5001/10000$ | $234999999/100000000$ | $11749999937/5000000000$ |

Use the reduced ratio in the signed yaw tests. The next pitch caps are $14109/100000$ and $12309/100000$, with maximum volumes $23393082573/10^{10}$ and $23486871861/10^{10}$ on the excluded intervals. At the latter pitch the exact cuts at ratios $1/2$ and $2/5$ give caps $11749994001/5000000000$ and $11749998801/5000000000$. With this narrower sector the pitch drops to $10509/100000$ and then $8709/100000$, using caps $5862505719/2500000000$ and $2349999939/10^9$. These meet the hypotheses of the earlier [common core and wing proof at $47/20$](BRIDGE_MIDLINE.md#the-lower-intercept-forced-by-the-wings-also-cuts-the-core). The contradiction holds for every $M\ge3999/1000$, and the [left-limit theorem](../extremal/RELAXATION.md) yields the same bound for $W(4)$.

The independent angle partition starts from the same verified initial pitch $23109/100000$, checks every subsequent chord and sector step, and reaches the same concluding pitch and ratio. Its last excluded pitch interval has cap $2937462631/1250000000$. The run also verifies the final common core and wing check.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 47/20
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 47/20 --alternate
```

### A pitch restriction at trial volume $59/25$

For every ordinary passage at clear length $M\ge3999/1000$ and volume above $59/25$, each compatible full-body unit slab has absolute longitudinal normal component at most $3657/25000$. The staged check first reaches $5007/25000$ with the earlier mandatory yaw estimates. It then uses the wider paired range to reach $4007/25000$. Three disjoint upper pitch intervals give $3857/25000$ using the progressive height comparison. The next intervals $[14828,15028]$, $[15028,15228]$ and $[15228,15428]$, in units of $10^{-5}$, give respective volume caps $23599999975/10^{10}$, $23599999675/10^{10}$ and $23599999775/10^{10}$. With $3707/25000$ as the resulting pitch bound, the interval $[14628,14828]$ gives cap $23599999935/10^{10}$. This certifies the pitch restriction separately from the transverse sector requirement of the [conditional bridge theorem](BRIDGE_ABSOLUTE.md#conditional-upper-bound-5925-on-the-full-passage).

```sh
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --absolute-pitch-prefix
```

### The upper bound $59/25$ near clear length four

Assume $V>59/25$. The preceding pitch refinement gives $p\le3657/25000$. At that pitch, use the paired span strips along with the earlier signed two-turn comparison. The excluded transverse ratios and the corresponding exact volume caps are as follows. Each row uses the preceding limit as the upper endpoint of the ratio range. The initial limit is one.

| Exclude ratios from | Primary partition cap | Independent angle partition cap |
| --- | ---: | ---: |
| $4/5$ | $5872370327/2500000000$ | $587192761/250000000$ |
| $7/10$ | $11769495777/5000000000$ | $117685317/50000000$ |
| $3/5$ | $11799883063/5000000000$ | $2949997533/1250000000$ |
| $5001/10000$ | $294999993/125000000$ | $5899999439/2500000000$ |

With the ratio at most $5001/10000$, regenerate the compulsory yaw lists and the signed section tails. Four more pitch steps reach $3057/25000$. The exact upper caps across the four eliminated bands are recorded below at scale $10^{10}$.

| Pitch interval at scale $10^5$ | Primary cap numerator | Independent angle partition numerator |
| --- | ---: | ---: |
| $[14028,14628]$ | $23313749560$ | $23312304832$ |
| $[13428,14028]$ | $23348378410$ | $23347049176$ |
| $[12828,13428]$ | $23385807416$ | $23384552842$ |
| $[12228,12828]$ | $23418973024$ | $23418214342$ |

Now $3057/25000<3149/25000$, so the [absolute bridge proof](BRIDGE_ABSOLUTE.md#conditional-upper-bound-5925-on-the-full-passage) gives a contradiction for all $3999/1000\le M\le4$. That proof uses the bridge height bound $M+2\le6$. The shorter lengths in this interval also give $W(4)\le59/25$ by the [left-limit theorem](../extremal/RELAXATION.md). The lower construction still passes continuously and the equality question remains open.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 59/25
python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 59/25 --alternate
```

### The upper bound $2369/1000$

Assume a passing body has $V>2369/1000$. The pitch refinement with the additional first-crossing sine $69/80$ bounds every compatible slab's absolute longitudinal normal component by $3149/25000$. Its last pitch band from $3149/25000$ to $6423/50000$ has cap $592249999/250000000$. Use the larger pitch enclosure $6423/50000$ for the remaining sector calculations. The compulsory yaw range now reaches $\pi/3$ at both turns, since $V>59/25$. [Sixty-degree yaw theorem](FIRST_CROSSING.md#lower-threshold-for-the-inclination-test)

The exact polygon bounds give these successive smaller upper limits on the compatible transverse ratio. Each row uses the preceding ratio bound in the two directional tail estimates. The first row has starting ratio one and uses the unoriented tail.

| Ratio excluded from this value through the preceding limit | Volume cap |
| --- | --- |
| $19/20$ | $1184499993/500000000$ |
| $9/10$ | $1184499999/500000000$ |
| $4/5$ | $473799999/200000000$ |
| $7/10$ | $1184499877/500000000$ |
| $3/5$ | $118252913/50000000$ |
| $5001/10000$ | $1178928229/500000000$ |

The independent angle partition $(317,241,607)$ also certifies the final ratio row, with cap $5893914841/2500000000$. The resulting pitch and ratio bounds meet the hypotheses of the bridge argument with the end-band inclination and both wing volumes. That argument excludes the remaining aligned sector and the separate crossed sectors on both partitions. The three refinements cover arbitrary continuous passages at every $M\ge3999/1000$. They also give the bound for $W(4)$ by taking the left limit. [Bridge argument](BRIDGE_MIDLINE.md#using-the-inclination-from-the-end-bands) · [Left-limit theorem](../extremal/RELAXATION.md)

    python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 2369/1000
    python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 2369/1000 --alternate

### The upper bound $237/100$

From the repository root run

    python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 237/100

The three verified stages all use the hypothesis of volume greater than $237/100$ and the minimum clear length $3999/1000$.

1. The initial refinement with the marked slabs on partition $(299,233,587)$ bounds the compatible longitudinal component by $3149/25000$. The pitch band from $3149/25000$ to $6423/50000$ has a certified upper volume of $592499999/250000000$.
2. A separate marked polygon test covers ratios at least $19/20$ even at the larger longitudinal bound $6423/50000$. The recorded cap is $148124999/62500000$.
3. With the two restrictions from the preceding stages, include the late yaw ending at $2\arctan(4/7)$ in both bends. This is supplied by the first-crossing theorem. Twelve refinements give compatible longitudinal component at most $23/250$ and transverse ratio at most $2/5$. The two-intercept bridge theorem at $237/100$ then completes the contradiction. In its final calculation the opposite signed sectors have cap zero and the different material axes have cap $2362713513/10^9$. The same-sector bridge calculation certifies the two squared transverse tilt intervals with 85,296 and 6,440 boxes, respectively. [Inclination certificate](FIRST_CROSSING.md#exact-replay) · [Final conditional estimate](BRIDGE_MIDLINE.md#wider-ranges-of-slab-directions)

The bound applies to the relaxed maximum $W(4)$ by taking the left limit of the ordinary suprema over these same near-four lengths. [Left-limit theorem](../extremal/RELAXATION.md)

### Keeping the strict margin of the integer volume caps

The same three slab refinements give the strict improvement $V^*(K_M)\le23699999999/10^{10}$ for $M\ge3999/1000$. Set $S=100000$, $T=237/100$ and $E=T-1/S^2$. Assume $V>E$ and retain $TS^2$ as the comparison integer in the slab refinements. Each excluded bin or sector has an outward volume cap of the form $C/S^2$ for integer $C<TS^2$, hence at most $E$. The orientation prefilter discards boxes only when its integer tube cap is below $TS$, so its excluded caps are at most $T-1/S<E$. The initial pitch endpoint $42195/S$ still contains the allowed pitches $p\le1/V$. The initial pitch partitions themselves are unchanged when replacing $T$ by $E$.

Each selected late yaw whose original height comparison uses $T\cos\theta>1$ also satisfies $E\cos\theta>1$. The replay checks this for the rational cosines in both grids and for $935/1657$ in the incoming-window bound. The supplemental yaw through $2\arctan(4/7)$ is valid at volume at least $117/50<E$ by the improved first-crossing inclination. All other interval and tail inequalities in these refinements depend on the selected angles and allowable slab ranges. The fixed-intercept fallback can be omitted for these refinements.

The checked slab sequence reaches pitch at most $23/250$ and ratio at most $2/5$. These satisfy the hypotheses of the conditional upper $473/200<E$, so they give a contradiction to $V>E$. The relaxed maximum $W(4)$ has the same bound by the left limit. [First-crossing margin](END_BANDS.md#exact-replay) · [Conditional upper $473/200$](BRIDGE_MIDLINE.md#the-lower-intercept-forced-by-the-wings-also-cuts-the-core) · [Replay](poses/verify_staged.py)

    python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --strict-rounded

### Earlier upper bounds

For $2373/1000$, run the first refinement with the additional marked slab geometry at $M=3999/1000$. On partition $(299,233,587)$, pass 31 has pitch at most $6003/50000$ and excludes the bisector directions. At those assumptions the polygon test excludes transverse ratios at least $4/5$ with upper cap $1186499997/500000000$. Four further refinements prove ratio at most $1/2$ with the same pitch. The two-intercept test then proves the asserted upper bound. The longer lengths retain the same compulsory yaws, and the shorter cutoff gives the bound for $W(4)$ through the left-limit theorem. [Bridge result for this threshold](BRIDGE_MIDLINE.md#wider-ranges-of-slab-directions) · [Left-limit theorem](../extremal/RELAXATION.md)

    python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py
    python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --alternate

The independent partition $(317,241,607)$ starts at $M=39999/10000$. It reaches pitch at most $2993/25000$ and excludes the bisectors after 31 refinements. The ratio test at the allowed pitch cap $6003/50000$ gives $5932499961/2500000000$. Four further refinements reach ratio at most $1/2$. The other partition of the two-intercept bridge test then certifies the same unconditional volume bound.

For the bound $297/125$, use $M=3999/1000$ throughout the calculation. The initial refinement with denominator triple $(299,233,587)$ excludes the transverse bisectors by pass 30 and gives pitch at most $2317/20000$ by pass 34. At those bounds the marked slab polygon check gives at most $2374577967/10^9$ for transverse ratios at least $4/5$. Three further refinements under the new ratio bound reduce it to $1/2$ with the same pitch. These satisfy the hypotheses of the wider slab calculation at $297/125$. The two-intercept test of the core and wings completes the contradiction. All yaw requirements used at $3999/1000$ persist at greater lengths. This gives the same bound at $K_4$ and for $W(4)$ by the left-limit theorem. [Wider slab theorem](BRIDGE_MIDLINE.md#wider-ranges-of-slab-directions) · [Left-limit theorem](../extremal/RELAXATION.md)

    python3 -u results/orourke-3d-sofa/upper/poses/verify_staged.py --threshold 297/125

At $T=1189/500$, the full refinement with denominator triple $(299,233,587)$ reaches the compatible-slab pitch bound $9541/100000$ and transverse ratio $2/5$ after 43 refinements. The fixed-midpoint bridge contradiction then gives $1189/500$. The same reduction applies for $M\ge3999/1000$. At yaw denominator 299 the compulsory lists have respectively 35, 36, 36, 37, 39 and 41 angles for ratios $1,4/5,7/10,3/5,1/2,2/5$ at both cutoffs. The continuous endpoint with $\tan(\beta/2)=19/36$ satisfies the strict first-height tests at $3999/1000$. The left-limit theorem therefore gives the bound on $W(4)$ as well. [Bridge midpoint argument](BRIDGE_MIDLINE.md) · [Left-limit theorem](../extremal/RELAXATION.md)

    python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --paired-end-bands --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --adaptive-polygons --diagonal-offsets --cyclic-clipping --bridge-intercept --threshold 1189/500 --angle-den 299 --roll-den 233 --pitch-den 587 --relative-bins 13 --window-samples 1024 --sweeps 85

The second angular partition $(317,241,607)$ starts directly at $M=39999/10000$. By pass 35 it has certified the compatible-slab bounds $5739/50000$ and $1/2$ under $V>1189/500$. These bounds meet the hypotheses of the bridge theorem at $297/125$. The full run also reaches pitch at most $2389/25000$ and transverse ratio $2/5$ after 39 refinements, then completes with the fixed-midpoint bridge calculation at $1189/500$. This independently verifies the same all-trajectory bound, including $W(4)$. [Bridge theorem with wider slab assumptions](BRIDGE_MIDLINE.md#wider-ranges-of-slab-directions)

    python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --paired-end-bands --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --adaptive-polygons --diagonal-offsets --cyclic-clipping --bridge-intercept --threshold 1189/500 --length 39999/10000 --angle-den 317 --roll-den 241 --pitch-den 607 --relative-bins 14 --window-samples 1024 --sweeps 100
    python3 results/orourke-3d-sofa/upper/poses/bridge_intercept.py --intercept-range 297/125 --alternate

At $T=119/50$, the joint refinement with denominator triple $(299,233,587)$ certifies the uniform slab pitch bound $9881/100000$ and the transverse ratio bound $2/5$ after 35 refinements. Under precisely these bounds the [bridge intercept proof](BRIDGE_INTERCEPT.md) finishes the argument, using a common intercept across both turns and the forced two-wing pose. The section-tail refinement by itself reaches a bound above the threshold at its final pass. The intercept contradiction gives the stated all-trajectory bound.

    python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --paired-end-bands --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --adaptive-polygons --diagonal-offsets --cyclic-clipping --bridge-intercept --threshold 119/50 --angle-den 299 --roll-den 233 --pitch-den 587 --relative-bins 13 --window-samples 1024 --sweeps 85

The program uses the intercept proof only after independently establishing its slab assumptions in the refinement. At yaw denominator $299$, the later-angle lists at cutoffs $3999/1000$ and four agree for every sector ratio in the refinement, and the continuous-yaw endpoint remains compulsory. The intercept theorem also holds at the shorter length. Thus the combined bound holds for all clear lengths at least $3999/1000$ and for $W(4)$ by the left-limit theorem.

A full run starting at $M=39999/10000$ with a second partition $(317,241,607)$ reaches the transverse ratio $2/5$ and pitch at most $243/2500$ after 33 refinements. The same bridge theorem then gives $119/50$. This verifies the slab refinement with a different angular partition, directly at a length below four.

    python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --paired-end-bands --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --adaptive-polygons --diagonal-offsets --cyclic-clipping --bridge-intercept --threshold 119/50 --length 39999/10000 --angle-den 317 --roll-den 241 --pitch-den 607 --relative-bins 14 --window-samples 1024 --sweeps 90

The earlier bound $477/200$ uses the refinement with the fixed diagonal intercept and the paired yaw range. The refinement excludes all remaining orientations on pass 34, with denominator triple $(299,233,587)$. The previous pass gives $2984289789/1250000000$ under the contrary hypothesis. This is an all-trajectory calculation. For all tested transverse sector ratios the compulsory late half-angle lists at cutoffs $3999/1000$ and four agree at yaw denominator $299$, and the strict endpoint test for $\tan(\beta/2)=19/36$ also holds at the shorter cutoff. Thus this bound extends to clear lengths at least $3999/1000$ and to $W(4)$ by the left-limit theorem.

    python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --adaptive-polygons --diagonal-offsets --threshold 477/200 --angle-den 299 --roll-den 233 --pitch-den 587 --relative-bins 13 --window-samples 1024 --sweeps 85

The concluding stage has also been checked at denominators $(317,241,607)$. The valid starting conditions are the uniform pitch bound $11813/100000$ and the strict exclusion of the bisectors, already established by the first 25 passes of the preceding calculation. Starting with these conditions and the full ratio-one sectors throughout that pitch range, use cyclic polygon clipping and the paired endpoint bands above. The concluding stage excludes every remaining orientation on its ninth pass. Its next to last integral is $2984449901/1250000000$. For denominator $317$, the compulsory angle lists at cutoffs $39999/10000$ and four agree for all tested ratios, and the continuous-yaw endpoint remains compulsory there.

A second full calculation at denominators $(317,241,607)$ excludes every remaining orientation on pass 36, using the paired endpoint bands. The preceding pass gives $59681357/25000000$ under the contrary hypothesis. Thus both angular partitions prove $477/200$ from the initial geometric data.

    python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --paired-end-bands --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --adaptive-polygons --diagonal-offsets --threshold 477/200 --angle-den 317 --roll-den 241 --pitch-den 607 --relative-bins 14 --window-samples 1024 --sweeps 90

The earlier bound $239/100$ uses the joint endpoint budgets and paired span range. At yaw, roll and pitch denominators $(317,241,607)$ the nonadaptive test finishes on pass 37 and the adaptive one on pass 30. The independent partition $(299,233,587)$ finishes on pass 32. At yaw denominator 299 the compulsory lists agree for cutoffs $3999/1000$ and four at all tested sector ratios. The endpoint $\tan(\beta/2)=19/36$ satisfies the strict tests at $3999/1000$ as well. This bound also applies to $W(4)$.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --threshold 239/100 --angle-den 317 --roll-den 241 --pitch-den 607 --relative-bins 14 --window-samples 1024 --sweeps 89
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --adaptive-polygons --threshold 239/100 --angle-den 317 --roll-den 241 --pitch-den 607 --relative-bins 14 --window-samples 1024 --sweeps 90
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --paired-spans --loss-bands --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --adaptive-polygons --threshold 239/100 --angle-den 299 --roll-den 233 --pitch-den 587 --relative-bins 13 --window-samples 1024 --sweeps 85
```

With the tighter polygon widths, denominators $(299,233,587)$ exclude the trial volume $479/200$ on pass 50. Denominators $(313,239,601)$ independently exclude it on pass 52. For yaw denominator 299 the compulsory lists agree at cutoffs $3999/1000$ and four for every sector ratio in the calculation. The continuous-yaw endpoint $\tan(\beta/2)=19/36$ satisfies the strict first-height inequalities at the shorter cutoff too. Hence $479/200$ bounds the relaxed maximum $W(4)$ by the [left-limit theorem](../extremal/RELAXATION.md).

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --continuous-spans --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --threshold 479/200 --angle-den 299 --roll-den 233 --pitch-den 587 --relative-bins 13 --window-samples 1024 --sweeps 80
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --continuous-spans --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --tight-polygons --threshold 479/200 --angle-den 313 --roll-den 239 --pitch-den 601 --relative-bins 13 --window-samples 1024 --sweeps 86
```

Allowing the original polygon check to test all transverse directions gives $12/5$. At the respective yaw denominators 299 and 313 the bound on the absolute longitudinal component of any compatible slab falls to $.14598$ and $.14621$ before imposing the oriented sector conditions. The full tests finish on pass 36 in each case. For denominator 299 the compulsory yaws at cutoffs $3999/1000$ and four agree at all tested sector ratios. The continuous-yaw endpoint $\tan(\beta/2)=19/36$ also qualifies at the shorter cutoff. Hence this bound applies to the relaxed maximum at length four by the [left-limit theorem](../extremal/RELAXATION.md).

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --continuous-spans --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --threshold 12/5 --angle-den 299 --roll-den 233 --pitch-den 587 --relative-bins 13 --window-samples 1024 --sweeps 76
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --continuous-spans --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --pitch-polygons --threshold 12/5 --angle-den 313 --roll-den 239 --pitch-den 601 --relative-bins 13 --window-samples 1024 --sweeps 78
```

With the continuous-yaw inverse span, corner-cube constraints and exact polygon clipping, the following calculations exclude $V>303/125$. The two polygon volume caps for bisector normals are $242281613/100000000$ and $4847963723/2000000000$. After excluding these normals, the full orientation tests finish on pass 20 in both cases. All tested sector ratios at both yaw denominators give the same compulsory yaws for the cutoffs $3999/1000$ and four. The continuous-yaw endpoint $\tan(\beta/2)=19/36$ also passes the first-height test at the shorter cutoff. Hence the bound holds for $M\ge3999/1000$ and for the relaxed maximum at length four.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --continuous-spans --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --threshold 303/125 --angle-den 291 --roll-den 251 --pitch-den 599 --relative-bins 12 --window-samples 1024 --sweeps 65
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --continuous-spans --corner-bands --oriented-sectors --slab-endpoints --bisector-polygons --threshold 303/125 --angle-den 277 --roll-den 227 --pitch-den 569 --relative-bins 11 --window-samples 1024 --sweeps 65
```

Using the continuous-yaw inverse span and the corner-cube constraints, the following calculations exclude $V>607/250$ without polygon clipping. They finish on passes 16 and 14. Their last nonzero conditional integrals are $248118533/100000000$ and $12408579093/5000000000$, respectively.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --continuous-spans --corner-bands --oriented-sectors --slab-endpoints --threshold 607/250 --angle-den 231 --roll-den 183 --pitch-den 479 --relative-bins 10 --window-samples 1024 --sweeps 55
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --continuous-spans --corner-bands --oriented-sectors --slab-endpoints --threshold 607/250 --angle-den 239 --roll-den 187 --pitch-den 487 --relative-bins 10 --window-samples 1024 --sweeps 57
```

With the two endpoint strips, oriented sectors and section-span test, the following calculations exclude $V>487/200$. The last nonzero conditional integrals are $3075004377/1250000000$ on pass 16 and $24590199749/10000000000$ on pass 15, respectively. The next pass excludes all relative sectors under the trial-volume hypothesis. The compulsory half-angle lists at cutoffs $3999/1000$ and four agree for both yaw denominators and every tested sector ratio. This proves the same upper bound at every clear length $M\ge3999/1000$, and the [left-limit characterization](../extremal/RELAXATION.md) gives it for the relaxed maximum at length four as well.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --span-caps --narrow-sectors --oriented-sectors --slab-endpoints --threshold 487/200 --angle-den 189 --roll-den 143 --pitch-den 389 --window-samples 1024 --sweeps 52
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --span-caps --narrow-sectors --oriented-sectors --slab-endpoints --threshold 487/200 --angle-den 191 --roll-den 147 --pitch-den 401 --window-samples 1024 --sweeps 52
```

With the section-span test enabled, the two calculations below exclude $V>489/200$. For yaw, roll and pitch denominators $(169,127,351)$ the last nonzero conditional integral is $6161775303/2500000000$ on pass 21, and pass 22 excludes every remaining relative-angle bin for one pair. At $(173,123,357)$ the corresponding integral is $6154736027/2500000000$ on pass 24 and the exclusions finish on pass 25. Both use all sampled yaws. The former denominator triple uses the same late half-angle indices for every sector ratio at cutoff lengths $3999/1000$ and four. Use those compulsory poses at every clear length $M\ge3999/1000$. Hence the bound also applies to the relaxed maximum at length four by the [left-limit characterization](../extremal/RELAXATION.md).

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --span-caps --threshold 489/200 --angle-den 169 --roll-den 127 --pitch-den 351 --window-samples 1024 --sweeps 45
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --span-caps --threshold 489/200 --angle-den 173 --roll-den 123 --pitch-den 357 --window-samples 1024 --sweeps 48
lake env lean results/orourke-3d-sofa/upper/SectionSpan.lean
```

For the clear length four, the pure Python certificate uses $T=123/50$, yaw, roll and pitch denominators $151,119,311$, and 15 sampled yaw indices for the paired windows. There are eight relative sine bins in the slab test and sixteen cosine bins in the window comparisons. The retained pitch limit is $1287/100000$ on pass 19, when the tail integral is bounded by $6146376487/2500000000=2.4585505948$. With denominators $143,113,311$ and 19 sampled indices the corresponding final integral is $3071861663/1250000000$. Both are below the trial threshold.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --angle-den 143 --roll-den 113 --window-samples 19
```

With fixed-angle exclusions and narrower sectors, running at $T=307/125$ gives an empty relative-angle list on pass 31 for denominators $169,127,351$ and $173,123,357$. Both use all sampled yaws. The first calculation retains the same late half-angle indices for all the tested ratios at cutoff lengths $3999/1000$ and four. It therefore applies for $M\ge3999/1000$, and the [left-limit characterization](../extremal/RELAXATION.md) gives the same bound on the relaxed maximum at length four.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --threshold 307/125 --angle-den 169 --roll-den 127 --pitch-den 351 --window-samples 1024 --sweeps 40
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --narrow-sectors --threshold 307/125 --angle-den 173 --roll-den 123 --pitch-den 357 --window-samples 1024 --sweeps 46
```

For $M\ge6$ choose the first crossing at height seven before taking the reverse windows. At $T=307/125$, the same native refinement at denominators $169,127,351$ excludes the trial volume on pass 32.

```sh
python3 -u results/orourke-3d-sofa/upper/poses/joint_turns.py --native --length 6 --threshold 307/125 --angle-den 169 --roll-den 127 --pitch-den 351 --window-samples 1024 --sweeps 40
```
