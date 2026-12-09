# A common footprint bound at a polar pose

Suppose a compact connected body passes continuously through $K_M$ with $M\ge3999/1000$ and volume greater than $23/10$. At every polar bisector pose its carried entrance axis has horizontal component of norm greater than $23/1000$. The result allows arbitrary absolute positions, either sign of either horizontal component, and any direction of the marked diagonal. It strengthens the [uniform exclusion at tilt $7/1000$](BRIDGE_ROLL.md#a-stronger-bound-using-the-full-required-core-length).

The footprint test keeps the short and long longitudinal sections at the same lateral placement. A line that cannot use either wing must spend its entire occupied length in the middle square tube. Lines that can use a wing enlarge particular faces of the footprint. The remaining corner regions and the lines using both wings each require a specific translation, which costs area at the low thresholds.

## The footprint of a long section

Use a signed longitudinal coordinate $s$ with positive carried vertical component. A body above the trial volume has diameter below $\Lambda=567/100$. Take its longitudinal interval to be contained in $[-\Lambda/2,\Lambda/2]$. At a polar bisector the centered transverse material square maps orthogonally to $\mathcal D=\{p:|p_x|+|p_z|\le\beta\}$ with $\beta=1/\sqrt2$. Thus the $p$ area is the original material transverse area, and $\mathcal D$ has area one. [Diameter cut](AXIAL_CHORD.md#a-volume-bound-for-large-diameters)

Write $d=(w_x,w_z)$, $k=|w_y|$, $r_*=23/1000$ and assume $|d|\le r_*$. The centered world horizontal coordinates are $S p+b+sd$, where $S=I-dd^{\mathsf T}/(1+k)$. Use $k_*=999735/10^6<\sqrt{1-r_*^2}$, $U=1/k_*$, and define
$$
A=\Lambda/2+\frac{\beta_+r_*}{1+k_*},\qquad B=A+U/2,
$$
where $\beta_+=707106782/10^9>\beta$. On $\mathcal D$ the difference $|(Sp-p)_i|$ is at most $\beta_+r_*|d_i|/(1+k_*)$. Hence every point of the longitudinal interval differs in centered world horizontal coordinate $i$ from $p_i+b_i$ by at most $A|d_i|$.

If a segment of length $L$ can lie in the square tube $0\le x,z\le1$, then its midpoint's centered horizontal coordinate has magnitude at most $(1-L|d_i|)/2$. The midpoint can vary longitudinally by at most $(\Lambda-L)/2$ on either side of zero. Including the matrix error gives the necessary condition $|p_i+b_i|\le H_i(L):=1/2+(A-L)|d_i|$.

Let $\ell(p)$ be the body's occupied material length on the line. Fix $U\le u\le u_{\max}$, where $u_{\max}=2\sqrt2_+/\kappa$ with $\kappa=987/1000$ and $\sqrt2_+=1414213563/10^9$. The paired yaw bound implies $\ell(p)\le u_{\max}$. If $\ell(p)>u$ and the line has no material in either strict wing, it needs a segment of length $u$ in the square tube on that line. If it has exactly one strict wing, that wing contributes at most $1/k\le U$ from its height-one band. The required segment length is then $u-U$. The segment belongs to the intersection of the square tube with the material line and the enclosing longitudinal interval. This intersection is an interval, even when the occupied material in it has gaps. [Paired yaw bound](JOINT_TURNS.md#completing-the-yaw-range-with-the-other-bend)

The whole-core rectangle uses side constraints $|p_i+b_i|\le H_i(u)$. For a line with lower wing material, the larger rectangle instead uses $H_i(u-U)$, with the additional condition $p_x+b_x\le-1/2+A|d_x|$. The corresponding upper-wing condition is $p_z+b_z\ge1/2-A|d_z|$. Enlarge the west and north faces of the whole-core rectangle to their respective $H_i(u-U)$ positions. The resulting rectangle is
$$
\mathcal R(u)=\left\{p:\ |p_i+b'_i|\le \frac12+(B-u)|d_i|\ \text{for } i=x,z\right\},
\quad b'_x=b_x+U|d_x|/2,\quad b'_z=b_z-U|d_z|/2 .
$$
The same shift $b'$ works at every threshold. Since $u|d|le u_{\max}r_*<1$, a lower-wing line in the larger rectangle stays west of the east face of $\mathcal R(u)$. Its only possible failure is through the south face. There its $x$ width is at most $(2A-u+U)|d_x|$ and its $z$ width is at most $U|d_z|$. An upper-wing line can fail through the east face and gives the reflected area bound. Their total area is at most $U(2A-u+U)r_*^2$ using $2|d_xd_z|\le r_*^2$. The two regions also give respective inequalities $p_x+p_z+b'_x+b'_z\le-1+B|d_x|$ and $p_x+p_z+b'_x+b'_z\ge1-B|d_z|$. Thus a nonempty exception to $\mathcal R(u)$ of either kind requires
$$
|b'_x+b'_z|\ge 1-\beta-Br_* . \tag{1}
$$

For a line with material in both wings, the coordinates $x=0$ and $z=1$ are each crossed inside the material longitudinal interval. This constrains $S p+b$ at $s=0$ to a rectangle of widths $\Lambda |d_x|,\Lambda |d_z|$. The determinant of $S$ is $k$. Such lines therefore have area at most $\Lambda^2r_*^2/(2k_*)$. Their longitudinal span is at least $M/k\ge3999/1000$. The [inverse paired envelope](BRIDGE_ROLL.md#a-stronger-bound-using-the-full-required-core-length) then gives $\ell(p)\le 2161/1000$. The two wing reach tests and $p_z-p_x\le\beta$ also give
$$
b'_z-b'_x\ge1-\beta-B(|d_x|+|d_z|). \tag{2}
$$

In the layer integral above $U$, the maximum integrated contributions of the first and second exceptional types are, respectively,
$$
E=Ur_*^2(u_{\max}-U)\bigl(2A-(u_{\max}-U)/2\bigr),\qquad
F=\frac{\Lambda^2r_*^2}{2k_*}(2161/1000-U).
$$
The next comparison includes these amounts only when their associated placement can occur.

## The short layers constrain the same translation

The global walls $x\le1$ and $z\ge0$ limit the projection of every occupied line. At $s=0$ the necessary bounds are $p_x+b_x\le1/2+A|d_x|$ and $p_z+b_z\ge-1/2-A|d_z|$. In the diamond $\mathcal D$, a triangle of depth $0\le h\le \beta/2$ at any vertex has area $h^2$. Triangles of depth at most $\beta/2$ at the four vertices have disjoint interiors. Define $\phi(v)=\min(\beta/2,\max(0,v))^2$ and $a_i=\beta-1/2-B|d_i|$. The deficit from the baseline $U$ on all lines is at least
$$
U\phi(a_x+b'_x)+U\phi(a_z-b'_z).
$$

On $\mathcal R(u)$ the two corner depths for coordinate $i$ are $c_i(u)\pm b'_i$, with $c_i(u)=\beta-1/2-(B-u)|d_i|$. The two removed areas sum to at least $2c_i(u)^2+2\min(|b'_i|,m)^2$ with $m=7/50$. Here $m\le c_i(u)$, $c_i(u)+m\le\beta/2$ and $(\beta/2)^2-2c_i(u)^2\ge2m^2$. For an absolute shift at most $m$ both squared depths are untruncated. For a larger shift, while the positive corner stays untruncated, the excess over $2c_i(u)^2$ is at least $2m^2$. This follows by expanding the two squares when the negative corner remains positive, and by the bound $(2c_i(u))^2$ when it reaches zero. Once the positive corner reaches the depth cap, its area alone suffices by the last scalar inequality.

Let $u_1=2(28/25)/\kappa$, $T=u_1-U$, and $q=U/(U+2T)$. For $a\ge0$ and $|b''|\le m$, the short-layer loss for one coordinate satisfies
$$
U\phi(a+b'')+2T(b'')^2\ge U(1-q)a^2+2T(b''+qa)^2
$$
when $a\le\beta-1/2$. The baseline hinge is untruncated above, since $a+m<\beta/2$. For any $x$ and $y\ge0$, $(x_+)^2\ge2yx-y^2$ by considering the sign of $x$. Substitute $x=a+b''$, $y=(1-q)a$ and expand, using $U(1-q)=2Tq$. Apply this to $b''=b'_x$ and $b''=-b'_z$ with their respective $a_i$.

The short-layer losses at either large or small shifts first give the common deduction $G=U(1-q)(a_x^2+a_z^2)$. If $|b'_i|>m$ for some coordinate, the excess loss over $G$ is at least $2Tm^2-U(1-q)(\beta-1/2)^2>E+F$. The other coordinate pays its own contribution to $G$ using the small-shift comparison or the same large-shift estimate.

For two small shifts define $e_x=b'_x+qa_x$, $e_z=b'_z-qa_z$. Equations (1) and (2) imply, for their respective exceptional types,
$$
\begin{aligned}
|e_x+e_z|&\ge 1-\beta-(1+q)Br_*,\\
e_z-e_x&\ge 1-\beta-2q(\beta-1/2)-(1-q)B\sqrt2\,r_*.
\end{aligned}
$$
For the first inequality use $|a_x-a_z|\le Br_*$. For the second use the exact sum $a_x+a_z=2\beta-1-B(|d_x|+|d_z|)$. Both right sides are positive. The first one's square times $T$ exceeds $E$, and the second one's square times $T$ exceeds $F$. Their budgets can be used simultaneously since $2T(e_x^2+e_z^2)=T((e_x+e_z)^2+(e_z-e_x)^2)$. This pays for all exceptional lines and leaves the deduction $G$.

## Integrating the remaining area

Put $\beta_-=707106781/10^9$. For all thresholds the centered part of the area bound is
$$
C(u)=1-4\bigl(\beta_--1/2-(B-u)\beta_+r_*\bigr)^2.
$$
Indeed $1-2(c_x(u)^2+c_z(u)^2)\le C(u)$ by the bound on the mean of $|d_x|,|d_z|$ and the mean square inequality. Similarly $G\ge 2U(1-q)(\beta_--1/2-B\beta_+r_*)^2=:G_*$. All lower depths in these square comparisons are nonnegative. The low-layer integral of the quadratic $C(u)$ is exact by the three-point integration formula.

For $u\ge u_1$, all lines with $\ell(p)>u$ also lie in the [marked diagonal strip](BRIDGE_ROLL.md#a-uniform-near-parallel-exclusion-at-volume-above-230) of width at most
$$
J(t)=\frac{\sqrt2-3t/2+t/(2\sqrt{t^2-1})}{\kappa},\qquad t=\kappa u/2\le\sqrt2.
$$
The half difference of $\mathcal D\cap\mathcal R(u)$ intersected with this strip lies in the centered intersection of the three sets. Brunn–Minkowski thus bounds the actual area by that of the centered intersection. The diamond intersected with $[-H,H]^2$, $H=1/2+(B-u)r_*$, fits in a disk of radius at most $R=\sqrt{H^2+(\beta_+-H)^2}$. Indeed $\beta/2\le H\le\beta$ and the vertices have absolute coordinates $H,\beta-H$ in either order. The exact disk-strip area for a centered strip can be bounded using $\sqrt{1-v}\le1-v/2-v^2/8-v^3/16$ on $[0,1]$. The difference between the squared polynomial and $1-v$ is $5v^4/64+v^5/64+v^6/256$. Substituting $v=j^2/R^2$ in the chord length at transverse offset $j$ gives the integral bound
$$
D(t)=2Rw-\frac{w^3}{12R}-\frac{w^5}{320R^3}-\frac{w^7}{3584R^5},
\qquad w=\min(J(t),2R).
$$
The polynomial increases in $R$ and in $w$ on this range. Its derivative in $w$ is at least $5R/8$ for $0\le w\le2R$. Since $C(u)$, $R$ and $J(t)$ decrease with $t$, left sums of the smaller of the two area bounds work throughout the high interval. For the enclosure use $\sqrt2_+$ in the numerator of $J$, take the positive part, and extend the integral to $\sqrt2_+$. Rational lower bounds for $\sqrt{t^2-1}$ and upper bounds for $R$ are used at the left endpoints.

Fubini and the layer formula give the final cap
$$
U+\int_U^{u_1} C(u)\,du+\frac2\kappa\int_{28/25}^{\sqrt2_+}\min(C(2t/\kappa),D(t))\,dt-G_* .
$$
The exact upper sums give $22996347/10^7$ and $22996275/10^7$. Both are below the trial volume. The proof uses the continuous passage through the paired yaw and diameter theorems. A single polar pose with the forbidden tilt anywhere in that passage suffices for the contradiction.

```sh
python3 results/orourke-3d-sofa/upper/poses/polar_footprint.py
python3 results/orourke-3d-sofa/upper/poses/polar_footprint.py --alternate
lake env lean results/orourke-3d-sofa/upper/PolarFootprint.lean
```

[Lean](PolarFootprint.lean) checks the clipped corner bound, the shifted square loss, the two independent shift directions, the disk polynomial, and the exact margins that pay for the exceptions. The geometric steps and layer integrals are given here and the upper sums are checked with rational arithmetic. For a same-sector passage in the [compatible slab branch](BRIDGE_ROLL.md#using-the-pitch-of-the-particular-containing-slab), the compulsory polar bisector must therefore have tilt above $23/1000$. Other inclinations at a polar bisector still require a separate estimate.

## Allowing a remaining exceptional volume at the $2329/1000$ trial

For $M\ge3999/1000$ and passing volume greater than $2329/1000$, the norm of the horizontal tilt at a polar bisector is greater than $29/1000$. The same footprint proof applies with $r_*=29/1000$, $k_*=999579/10^6$ and $m=137/1000$. It retains a residual exceptional volume when the short-layer losses only partly cover $E$ or $F$.

Write $\sigma_+$ and $\sigma_-$ for the two lower bounds on $|e_x+e_z|$ and $e_z-e_x$ in the small-shift case. The small-shift residual is at most
$$
(E-T\sigma_+^2)_+ + (F-T\sigma_-^2)_+ .
$$
For a large shift the excess loss from that coordinate above its share of $G$ is at least $J=2Tm^2-U(1-q)(\beta-1/2)^2$. The other coordinate pays its own share of $G$ because $J\ge0$. The large-shift residual is at most $(E+F-J)_+$. Add the larger of these two residuals to the same integral cap. The exact checks give $23280980/10^7$ and $23280908/10^7$. Both are below $2329/1000$. The earlier diameter, pitch and paired yaw bounds at volume $23/10$ supply the geometry throughout this larger trial.

~~~sh
python3 results/orourke-3d-sofa/upper/poses/polar_footprint.py --extended-tilt
python3 results/orourke-3d-sofa/upper/poses/polar_footprint.py --extended-tilt --alternate
~~~
