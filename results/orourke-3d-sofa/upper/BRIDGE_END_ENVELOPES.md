# Joint end capacities with a shared translation

At a two-wing pose, the portions at heights $y\le1$ and $y\ge5$ lie in every observed elbow's outer strips. Multiple yaws restrict both portions through a pointwise minimum. This gives a joint bound even when each yaw and every common affine average of the yaw constraints admits the trial end volume. [Previous bounds on the two end volumes](BRIDGE_LAYERS.md#span-required-by-the-end-volumes-at-larger-tilts)

## Eliminating the bridge translation

In the fixed entrance material frame write $w\in Q=[-1/2,1/2]^2$ and $y=ks+Y\cdot w+b_y$, with $k>0$. Use $\tau=b_y/k$ and $W=Y/k$. At any finite set of observed elbow poses express the outer windows in one order as

$$
L_i(w)=\lambda_i+\ell_i\cdot w,\qquad R_i(w)=\rho_i+r_i\cdot w,
\qquad D_i=\rho_i-\lambda_i .
$$

Set $f_-(w)=1/k-\max_i[L_i(w)+W\cdot w]$ and $f_+(w)=\min_i[R_i(w)+W\cdot w]-5/k$. The respective end volumes are at most

$$
U_-(\tau)=\int_Q[f_-(w)-\tau]_+\,dw,
\qquad U_+(\tau)=\int_Q[f_+(w)+\tau]_+\,dw.
$$

Indeed, on each material line the lower portion satisfies $s\le1/k-\tau-W\cdot w$ and all the lower bounds $L_i(w)\le s$. The upper portion satisfies the reflected constraints at height five. Volumes in these formulas use the material coordinate $s$. Let $G_\pm=\max_Q f_\pm$. The two wings give $-G_+\le\tau\le G_-$. The sum $U_-+U_+$ is convex, since each integrand is the positive part of an affine function of $\tau$. Its maximum is bounded by the two endpoint values. At the left endpoint $U_+=0$ and at the right endpoint $U_-=0$. Thus the end volume is at most

$$
\max\left\{ \int_Q[f_-+G_+]_+,\ \int_Q[f_++G_-]_+\right\} . \tag{1}
$$

This also removes all the individual differences of window centres if only span bounds are known. Put $a_i=\ell_i+W$ and $b_i=r_i+W$. Choose $z_+\in Q$ attaining $G_+$. For every mark, $G_+\le \rho_i+b_i\cdot z_+-5/k$. Hence

$$
f_-(w)+G_+\le\min_i\big[D_i-4/k+b_i\cdot z_+-a_i\cdot w\big].
$$

The reflected proof uses $z_-$ attaining $G_-$ and gives the upper comparison with $D_i-4/k+b_i\cdot w-a_i\cdot z_-$. For each integral one can retain the common point $z_\pm$ and maximize over $Q$, or over a smaller verified domain for that point. Bounding each of its terms separately by the square support function gives the translation-free bound

$$
\begin{split}
V_{\mathrm{end}}&\le\max(E_-,E_+),\\
E_-&=\int_Q\left[\min_i\big(D_i-4/k+\|b_i\|_1/2-a_i\cdot w\big)\right]_+dw,\\
E_+&=\int_Q\left[\min_i\big(D_i-4/k+\|a_i\|_1/2+b_i\cdot w\big)\right]_+dw. \tag{2}
\end{split}
$$

Each $D_i$ can be enlarged to its verified span bound. Distinct marks can supply the controlling inequality on different parts of $Q$. For exact coefficients, intersect the square with the nonnegative half-planes of all rows. On this polygon cut further by the planes where the rows agree, then integrate each active minimum row over its polygon. Distinct affine rows agree on sets of area zero, so the integrated areas are counted once. The exact checker implements this polygon integral.

The same endpoint argument retains static horizontal wall restrictions. At fixed horizontal bridge placement, intersect the outer strips with the horizontal walls for each end. Let $P_-$ and $P_+$ be the resulting convex polytopes in $(s,w)$, without the end height restrictions. The minimum longitudinal endpoint on each nonempty fiber of $P_-$ replaces $\max_i L_i(w)$ in $f_-$. For $P_+$ use its maximum endpoint in $f_+$. Each hinge is integrated only over the projection of its own polytope to $w$. These integrals bound the physical end sections by extending their available length past the unused fiber endpoint. They are still convex in $\tau$. Permissible $\tau$ can be restricted further by using the strict-wing horizontal wall in the existence tests. The endpoint-of-interval bound then evaluates both terms at each of the two feasible translation limits.

## An exact comparison with separate moments

Take a vertical bridge and two elbow marks with zero pitch, common transverse direction $(1,0)$ and projected yaw tangents $4/5$ and $5/4$. Suppose $D_1\le129/40$ and $D_2\le651/200$. In (2) put $x=1/2-w_1$ and integrate across the unused transverse coordinate. At the two stated span limits the lower-end rows become

$$
H_1-(5/4)x,\ H_2-(4/5)x,
\qquad H_1=1/4,\ H_2=7/25.
$$

The upper-end rows have these same intercepts and the slopes $(4/5,5/4)$, respectively. The lower integral is $1/40$ since the first row is smaller on $[0,1]$. The upper rows cross at $x=1/15$. The second alone would integrate to $98/3125$. On $[0,1/15]$ the first cuts away a triangle of area $1/1000$. Hence $E_+=759/25000=0.03036$.

Both marks separately admit the trial end volume $31/1000$ in the upper band. The earlier common mass-split test therefore retains that extreme split. Every convex average with first-mark weight $\lambda\in[0,1]$ also retains it. In fact its upper moment is

$$
\frac{(7/25-3\lambda/100)^2}{2(5/4-9\lambda/20)}\ge\frac{98}{3125}>\frac{31}{1000}.
$$

Cross multiplication gives a polynomial difference with nonnegative linear and quadratic coefficients in $\lambda$. Keeping the pointwise minimum gives the smaller cap $759/25000$. Adding the analytic clear-volume bound at a polar bisector gives total passing volume below $2298/1000$ in the stated vertical case. [Analytic clear-volume bound](BRIDGE_LAYERS.md#a-uniform-drift-bound-by-hand)

## A low inclination interval excluded by the two actual yaws

At trial volume at least $23/10$, the lower elbow supplies projected yaw tangents $37/40$ and $40/37$ by the compulsory range through $\pi/3$. Suppose at these two marks the perpendicular slab pitch has magnitude at most $1/125$ and the signed unit transverse directions have positive first coordinate and second coordinate of magnitude at most $1/125$, after the same signed permutation of both. If the passage has a simultaneous-wing polar bisector, its inclination must exceed $173/200$. This needs only the existence of the wings. [Compulsory yaws and starting inclination bound](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310)

To prove this statement, let $A=40/37$, $B=37/40$, $T=(1+1/B)\sqrt{1+B^2}$ and $e=p_*=1/125$. Put $\kappa_* =\sqrt{1-p_*^2}$. At either mark one window alone has length less than $23/10$, so the connected body supplies a point in the overlap. The combined length of the two windows is at most $T/\kappa_*$. The gradient of the outer span is parallel to the unit transverse direction, with norm at most $(A+B)/\kappa_*$. It follows that both intercepts satisfy

$$
D_i\le D_*:=\big[T+(A+B)(1+e)/2\big]/\kappa_*.
$$

Relative to the nominal axial slopes, the uniform row expansion in either bound of (2) is at most

$$
E=\frac{A+B}{2}\left(\frac{1+e+e^2}{\kappa_*}-1\right)+\frac{p_*(1+e)}{\kappa_*}.
$$

Indeed $\|h_i-(1,0)\|_1\le e+e^2$. The centre correction has norm in $\ell^1$ at most $p_*(1+e)/\kappa_*$. The other terms follow by bounding each scale factor $1/\kappa_i$ and using $|w_j|\le1/2$. Use the first mark's larger left slope for $E_-$ and the second mark's larger right slope for $E_+$. For $43/50\le k\le173/200$ we have $|W_1|<B$. Translating and reflecting the two coordinates in the square shows that the larger endpoint cap is bounded by

$$
\int_{[0,1]^2}\left[D_*+E+(A+B)/2-4/k-Ax+|W_1|x+|W_2|(1-z)\right]_+dx\,dz . \tag{3}
$$

This bound increases with $k$ when the direction of $W$ is fixed over the tested range. Use $t=1/k$ and $\|W\|=\sqrt{t^2-1}$. For two permissible values $t_1\ge t_0$ we have $\sqrt{t_i^2-1}\ge t_i/2$. Factoring the difference of squares gives $\sqrt{t_1^2-1}-\sqrt{t_0^2-1}\le2(t_1-t_0)$. Its coefficient in (3) is at most $\sqrt2$ by Cauchy–Schwarz. The term $-4t$ more than offsets the change. Thus it suffices to use $k=173/200$.

At this inclination enclose the two absolute components of $W$ by taking a closed interval in the first coordinate of its unit direction in the first quadrant. The second coordinate is the decreasing square root of one minus its square. The integrand in (3) increases in both absolute components. Evaluating the positive-part moment on the resulting upper components bounds the whole interval. Two rational covers give caps $166539/10^6$ and $166505/10^6$. Adding the certified clear cap $2129999/10^6$ gives volume below $23/10$. [Clear cap on the inclination band](BRIDGE_LAYERS.md#the-drift-of-the-entrance-tube-across-the-clear-interval)

```sh
python3 results/orourke-3d-sofa/upper/poses/bridge_end_envelopes.py
python3 results/orourke-3d-sofa/upper/poses/bridge_end_envelopes.py --alternate
```

`lake env lean results/orourke-3d-sofa/upper/JointEnds.lean` verifies the scalar convexity, common-anchor comparison, endpoint radius inequality and rational margins. The geometry of the whole passage and the moment integration are proved above.

## Keeping the same tilt direction in the clear and end integrals

The stronger comparison keeps the direction of $W$ when bounding (3) and the clear volume. Write $(u,v)$ for the two nonnegative absolute components of the unit direction of $W$, so $u^2+v^2=1$. At a polar bisector the ordered absolute world components of the unit tilt direction are $(u+v)/\sqrt2$ and $|u-v|/\sqrt2$. This follows from the $45$-degree square frame, and the centered clear-volume formula is invariant under the signs and permutation of the world axes. The two possible assignments of $u,v$ to the material directions give two end caps from (3). Keep their maximum and the clear bound at those same direction values.

For given yaw bounds $p_*=e$, the definitions of $D_*$ and $E$ above also work with larger $e$. To enclose the sum, vary $k$ and the ratio of the two ordered material components over closed boxes. Retain their common direction when applying the [shifted quadrant integrals](BRIDGE_LAYERS.md#the-drift-of-the-entrance-tube-across-the-clear-interval). The two absolute material components of $W$ have common factor $\sqrt{1-k^2}/k$. The end moment uses their upper endpoints in (3) since the integrand increases in both. The centered square formula integrates the same end moment after recentering $x,z$ at $1/2$. All operations use outward integer arithmetic.

| Pitch and second-coordinate bound at the two marks | Inclination range excluded at volume $23/10$ | Upper caps from the two partitions |
| --- | --- | --- |
| $1/125$ | $[43/50,879/1000]$ | $2.299997$, $2.299998$ |
| $1/50$ | $[43/50,87/100]$ | $2.299999$, $2.299999$ |

The previous forced inclination $k>43/50$ therefore improves to $k>879/1000$ or $k>87/100$, respectively, for the stated two yaw hypotheses. The clear and end volumes refer to disjoint height ranges at the same bridge pose.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/bridge_layers.cpp -o /tmp/sofa-bridge-layers
/tmp/sofa-bridge-layers --complementary-yaws
/tmp/sofa-bridge-layers --complementary-yaws --alternate
```
