# A longitudinal-section upper bound at several orientations

For clear middle length $M\ge2+\sqrt2$, the hand argument gives $273/100$. The exact finite checks in sections 5 and 6 strengthen this to **$107/40=2.675$** for every compact connected body admitting a passage in $K_M$. This includes $K_4$. The proof only uses the first elbow, so the same bound applies to the single-turn spatial corridor. The constant is a universal upper bound. It leaves a gap above the constructed lower bound.

Tomar formulates a multi-orientation relaxation in the final section of his preprint and reports a numerical exploration at two angles. We use his mandatory orientations and square chord integral. The additional estimate below bounds the distribution of body sections along parallel material lines, allowing the relative translations and roll at the different orientations to vary freely. [Tomar, Lemmas 3.2–3.3 and Remark “Several times”](https://hexagonmath.org/pdf/2611.00477v1) · [Derivation of the mandatory diagonal pose](README.md#deriving-the-two-inputs)

## 1. Positions, lines, and the integral to bound

Suppose the volume $V$ exceeds $T=273/100$. Attach body coordinates to the entrance tube. A material line runs along its axis, with its transverse coordinate $v$ in a unit square $Q$. Let $S_v\subset\mathbb R$ be the set of longitudinal parameters on this line occupied by the body, and $\ell(v)=|S_v|$. Thus $V=\int_Q\ell(v)\,dv$. The same set $S_v$ must fit at all poses.

Write $w=(w_x,w_y,w_z)$ for the direction of these lines in world coordinates and $\kappa=(w_x^2+w_y^2)^{1/2}$. Until the mandatory diagonal tilt in the first elbow the entire body lies in $0\le z\le1$. Intersecting any material line with this slab gives length at most $1/|w_z|$ if $w_z\ne0$. Consequently $|w_z|\le1/V$ and
$$
\kappa > 1/P,\qquad P=43/40.
$$
The projected angle $\alpha=\operatorname{atan2}(|w_y|,|w_x|)$ is continuous there. It starts at zero and reaches at least $\pi/4$ by the first time $|w_y|=1/\sqrt2$. Consequently every $\alpha\in[0,\pi/4]$ occurs with the body in the lower elbow. The first-crossing argument applies also at $M=2+\sqrt2$ by closedness.

At a pose with $0<\alpha\le\pi/4$, the two world arm constraints $0\le y\le1$ or $0\le x\le1$ cover $S_v$ by two longitudinal intervals. Their lengths are $1/|w_y|$ and $1/|w_x|$. The slab and the end walls may further truncate these intervals. Enlarging them preserves the cover.

## 2. Control of pitch at projected angle 45 degrees

Choose one of the poses with $|w_x|=|w_y|$, and put $r=|w_z/w_x|$ and $c=1/|w_x|=\sqrt{2+r^2}$. The slab estimate gives $r<1$ since $V>\sqrt3$. For the intersection of the moving entrance tube with the fixed world $x$ tube, the sine of their axis angle is $\sqrt{1+r^2}/c$. In the fixed tube's square cross-section, the horizontal direction of Tomar's chord integral has absolute components $(1,r)/\sqrt{1+r^2}$ in the two side directions. Its squared chord norm is $\sqrt{1+r^2}(1-r/3)$, by the square chord formula. The moving tube's squared chord norm is at most one. Applying Cauchy–Schwarz as in the two-tube bound and treating the $y$ tube in the same way gives
$$
V\le 2c\,(1+r^2)^{-1/4}\sqrt{1-r/3}=F(r).
$$
On $[0,1]$, $F$ decreases strictly. The derivative of $\log(F^2)$ is $r^3/((2+r^2)(1+r^2))-1/(3-r)<0$, because $r^3(3-r)\le3r^2<(2+r^2)(1+r^2)$. Since $F(21/100)<T$, we have $r<21/100$ and $c<C=143/100$.

For each $v$ enlarge both covering intervals at this pose to length $C$ about their original centers. Let $d(v)$ be the **signed** difference between those centers. It is affine on $Q$. Indeed the center of the first interval is the line parameter at which the $y$ coordinate is $1/2$, and the other center uses the equation $x=1/2$. Therefore the gradient of $d$ in material cross-section coordinates has the same norm as $e_x/w_x-e_y/w_y$. This vector is orthogonal to $w$, so its norm is $\sqrt2\,c$. It follows that

* the range of $d$ has length at most $2c\le2C$, by the diameter of $Q$;
* for a uniform point in $Q$, $d$ has probability density bounded by $1/c\le1/\sqrt2<\rho=177/250$.

For the density bound, integrate along the coordinate of $Q$ with the greater absolute derivative. That derivative is at least the gradient norm divided by $\sqrt2$.

## 3. Two interval covers for the same section

Fix $s\in[s_0,C]$, where $s_0=59/50$. Set $\alpha=\arccos(P/s)$. We have $P<s_0\le s\le C<\sqrt2P$, so this is a mandatory angle in $(0,\pi/4)$. At this pose the two covering intervals have lengths at most
$$
s,\qquad L(s)=\frac{P s}{\sqrt{s^2-P^2}}.
$$
Use $I_1,I_2$ for the two length-$C$ intervals at 45 degrees, $J$ for the long interval at the new pose and $H$ for the short one. If $\ell(v)>C+s$, then
$$
s<|d(v)|<L(s).
$$

To check the first inequality, the union of $I_1,I_2$ lies in an interval of length $C+|d|$. For the second, $L(s)\ge L(C)>C$, so only the case $|d|>C$ needs attention. If $J$ meets at most one of the two $I_i$ in positive length, the covered measure is at most $s+C$. Otherwise $J$ spends at least $|d|-C$ of its length traversing the gap. The covered measure is then at most $s+L(s)-(|d|-C)$. Both arguments concern measure, so coincidences at endpoints cause no ambiguity.

The condition $s<|d|<L$ gives two bands of width $L-s$. The range of $d$ is a single interval. If it meets both bands, the total length it covers in them is at most $2C-2s$. This is at most $L(s)-s$: the function $L(s)+s$ decreases for $P<s<\sqrt2P$, and $L(C)+C>2C$. If it meets only one band, its intersection already has length at most $L-s$. With the density bound from section 2 we conclude
$$
\Pr\{\ell>C+s\}\le \rho\bigl(L(s)-s\bigr).
$$

## 4. Integration and exact constants

The two critical intervals give $0\le\ell\le2C$. Integrate the preceding tail bound for $C+s_0\le u\le2C$, with the bound one for the remaining probabilities. Tonelli's theorem gives
$$
V=\int_0^{2C}\Pr(\ell>u)\,du
\le C+s_0+
\rho\left[P\left(\sqrt{C^2-P^2}-\sqrt{s_0^2-P^2}\right)
               -\frac{C^2-s_0^2}{2}\right].
$$
The two square roots respectively satisfy $\sqrt{C^2-P^2}<118/125$ and $\sqrt{s_0^2-P^2}>243/500$. Substitution makes the right-hand side less than $6818997/2500000=2.7275988<T$. This contradicts the assumption $V>T$ and proves the asserted $V\le2.73$. The intermediate $2.7275988$ bound was obtained under that contradictory assumption.

All rational comparisons in the proof can be checked by squaring positive quantities and multiplying integers. The [short exact checker](poses/constants.py) runs offline from the repository root:

```sh
python3 results/orourke-3d-sofa/upper/poses/constants.py
```

## 5. A sharper finite certificate

In the same range of $M$ we obtain the universal bound

$$V^*(K_M)\le 539/200=2.695.$$

The stronger bound uses the exact distribution of an affine function on a square and lets the two orientations depend on the section-length threshold. The following proof reduces the remaining arithmetic to short finite lists of rational numbers. [Exact verifier](poses/envelope.py)

**Positive signed angles.** Take the first time the absolute projected angle is 45 degrees, orienting the material line in the positive entrance direction. Up to that time $w_x>0$. A negative 45-degree yaw would put the outer walls $x\le1$ and $y\ge0$ on the same end of the two longitudinal intervals (at this yaw both are upper bounds on the material coordinate). After imposing these outer walls, the covered set is contained in a single interval of length at most $c=1/|w_x|$. To see this, the two original intervals have length $c$ and their upper endpoints are the two outer-wall parameters. Cutting both at the smaller upper endpoint leaves a subset of the length-$c$ interval ending there. The vertical slab also limits section length to $1/p$, with $p=|w_z|$. Since $c=\sqrt{2/(1-p^2)}$, we have $\min(c,1/p)\le\sqrt3$, also at $p=0$ with the second term omitted. This contradicts $V>539/200$. The signed yaw therefore reaches $+45$ degrees from zero, encountering every intermediate positive yaw in the lower elbow.

At such a pose $i$, let $t_y,t_x$ be the two interval centers and put $d_i=t_x-t_y$. If the interval lengths are at most $a_i,b_i$ (in decreasing order) their sum is at most $S_i=a_i+b_i$. The outer walls give a lower bound on the *signed* difference,
$$
\ell(v)\le \max\{0,d_i(v)+S_i/2\}.
$$
Indeed $y\ge0$ cuts below the lower endpoint of the $y$ interval, and $x\le1$ cuts above the upper endpoint of the $x$ interval. This removes the two-band ambiguity of section 3.

**Tail inequality for a pair.** Suppose $u\ge \max\{a_i,\min(a_i,a_j)+\min(b_i,b_j)\}$ and $\ell(v)>u$. Then $d_i(v)$ lies in one interval of width at most $S_i+S_j-2u$. For the lower endpoint use $d_i>u-S_i/2$. If $d_i>S_i/2$ there is a gap of length at least $d_i-S_i/2$ between the actual intervals at $i$. If neither $j$ interval meets both $i$ intervals in positive measure, they meet either just one $i$ interval, giving measure at most $a_i$, or two separate intervals. The maximum paired overlap in the second case is bounded by $\min(a_i,a_j)+\min(b_i,b_j)$. Pairing the sorted lengths maximizes the sum of their pairwise minima, as follows by writing each minimum as an integral of the indicators that both lengths exceed a common threshold. Hence some $j$ interval spans the gap, giving $\ell\le S_j-d_i+S_i/2$. This proves $d_i<S_j+S_i/2-u$. For $d_i\le S_i/2$ this last bound holds already since $u<\ell\le S_j$.

**Concentration.** If an affine function on the uniform unit square has gradient norm $G$ and a band of possible values has width $hG$, the probability of that band is at most
$$
\Phi(h)=
\begin{cases}
0 & h\le0,\\
\sqrt2h-h^2/2 & 0\le h\le1/\sqrt2,\\
(1+h^2)/2 & 1/\sqrt2\le h\le1,\\
1 & h\ge1 .
\end{cases}
$$
After normalization the two coefficients may be taken as $a\ge b\ge0$, $a^2+b^2=1$. The convolution of two uniform intervals has a symmetric trapezoidal density, so a centered interval maximizes the mass. For $h\le a-b$ this mass is $h/a$, increasing as $a$ decreases. In the sloping portion $a-b\le h\le a+b$, the missed mass is $(a+b-h)^2/(4ab)=(t-h)^2/[2(t^2-1)]$, with $t=a+b$. Differentiation shows its derivative has the sign of $ht-1$. For $h<1$ the range in the sloping portion goes up to $t=\sqrt2$; the maximum in the flat portion occurs at the common boundary with the sloping one. It follows that the optimum occurs at $t=\sqrt2$ when $h\le1/\sqrt2$ and $t=1/h$ when $1/\sqrt2\le h\le1$. The case $b=0$ is obtained directly or by continuity. This proves the displayed formula.

At pose $i$ the gradient norm of $d_i$ is $G_i=1/(\kappa_i\sin\alpha_i\cos\alpha_i)$, by the argument in section 2. Thus each eligible pair bounds $\Pr(\ell>u)$ by $\Phi((S_i+S_j-2u)\sin\alpha_i\cos\alpha_i)$. The upper envelope for the tail is the pointwise minimum of these upper bounds and one.

**Rational verification.** Assume $V>T=539/200$. The program uses all $t=i/256$, $40\le i\le106$, and the angles with $\sin\alpha=2t/(1+t^2)$, $\cos\alpha=(1-t^2)/(1+t^2)$. They all lie strictly between zero and 45 degrees. To bound $a_i,b_i$, the program covers $p=|w_z|\in[0,1/T]$ by intervals of width at most $1/512$. For either world arm let $c_0$ be the absolute horizontal component of $w$ perpendicular to that arm (respectively $\kappa\sin\alpha,\kappa\cos\alpha$). Put $m=\max(c_0,p)$, $n=\min(c_0,p)$. Applying the fixed-arm chord integral as in section 2 yields an upper bound for the squared intersection volume of
$$
\frac{1-n/(3m)}{m\sqrt{c_0^2+p^2}} .
$$
The verifier takes an outer bound on this expression throughout each pitch interval, using a lower bound on $n$ and on the denominator, and an upper bound on $m$ inside the subtracted term. Intervals whose two arm bounds sum to less than $T$ are impossible. The least lower bound for $\kappa$ over all retained intervals gives upper bounds for the two arm lengths. They are rounded up to multiples of $10^{-5}$.

For the resulting 67 pairs of arm lengths, integrate the upper tail using the left endpoint of each interval of width $10^{-3}$, truncated at $\min S_i$. Tail probabilities are nonincreasing. All probability upper bounds are rounded upwards to multiples of $10^{-7}$. The only irrational quantities in the calculation are square roots, which the verifier encloses by integer square roots with mesh $10^{-6}$. It finds 292 grid thresholds with a nontrivial probability bound and hence
$$
V\le \frac{1346552755163}{500000000000}=2.693105510326<T.
$$
This proves the stated unconditional $2.695$. Each pitch interval is covered in full, and all square rolls are covered by the concentration inequality.

```sh
python3 results/orourke-3d-sofa/upper/poses/envelope.py
```

## 6. Sharp tube intersections and joint orientation boxes

A pitch and a roll belong to the same rotation. Retaining this dependence strengthens the upper bound to
$$
V^*(K_M)\le 107/40=2.675\qquad(M\ge2+\sqrt2).
$$
This result, like the previous two, applies to all trajectories. The numerical part is an exact finite enclosure, reproducible with [overlap.py](poses/overlap.py).

### Translated tubes and a one-dimensional density

Let two infinite unit-square tubes have nonparallel unit axes $w,e$. Let $f_1,f_2$ be the side directions of their first cross-section and $f_3,f_4$ those of the second. The **sharp maximum of their intersection volume over translations** is the density at zero of a sum of four independent centered uniforms of widths
$$
a_j=|(w\times e)\cdot f_j|,\qquad j=1,\ldots,4.
$$
A zero width represents a point mass. Indeed the projection onto the common unit normal of a uniform point in a cross-section has the chord-length density from section 2. The integral of the product of the two translated chord densities gives the density of the difference of two projected uniform points, evaluated at the relative offset. The volume includes the factor $1/|w\times e|$ from the planar Jacobian. Absorbing this factor into the variable of the density gives precisely the four widths displayed above. The sum density is symmetric decreasing about zero, by successive convolution with centered uniform intervals. Centering the two projections attains its peak. The peak is nonincreasing in *each* width: averaging any symmetric decreasing density over a centered interval yields a nonincreasing function of the interval width.

For $n\ge2$ positive widths and their sum $A$, the peak is
$$
\frac{\sum_{I\subseteq\{1,\ldots,n\}}(-1)^{|I|}
       (A/2-\sum_{i\in I}a_i)_+^{n-1}}
     {(n-1)!\prod_i a_i}.
$$
This follows by differentiating the inclusion-exclusion formula for the volume below a sum of $n$ uniform coordinates on intervals $[0,a_i]$. If the longest interval contains the support of the other centered summands, the peak is its reciprocal, including the single-width case. Otherwise every singleton contributes and no complementary triple contributes for $n=4$. The six pair terms combine into three absolute cubes. The function `peak` uses those identities with exact integer arithmetic.

### Covering every orientation

Write $A=\sin\alpha$, $B=\cos\alpha$, $p=|w_z|$ and $k=\sqrt{1-p^2}$. Take the material transverse basis consisting of the unit horizontal vector $(-A,B,0)$ and its cross product with $w$ (choose its sign to give vertical component $k$). Up to exchanging sides and their signs, the body square's roll parameter satisfies $|\varphi|\le\pi/4$. Put $c=\cos\varphi$, $s=\sin\varphi$. The four projected widths for the two arm comparisons can be chosen as
$$
\begin{array}{c|cccc}
 &a_1&a_2&a_3&a_4\\ \hline
X&p& kA& |pBc+As|&|pBs-Ac|\\
Y&p& kB& |pAc-Bs|&|pAs+Bc|.
\end{array}
$$
These follow by taking the dot products with $w\times e_x$ and $w\times e_y$. Reversing the sign of vertical pitch is absorbed by $\varphi\mapsto-\varphi$ and absolute signs. The direction of the affine gradient of $d_i$ is precisely the horizontal transverse vector (up to sign), as one sees from $e_x/w_x-e_y/w_y$. Consequently its normalized component magnitudes in the square coordinates are $\cos\varphi,|\sin\varphi|$.

The code uses the 67 rational half-angle parameters $i/256$, $39\le i\le105$. It covers $0\le p\le1/T$ by pitch intervals of width at most $1/1024$. Roll is covered in the parameter $t=\tan(\varphi/2)$, whose range is contained in $[-5/12,5/12]$, by intervals of width $1/512$. Sine and cosine in this parameter have derivatives bounded in absolute value by 2. For each orientation box the code takes a lower bound on each of the four widths for both arms. By monotonicity of the peak, the resulting two densities bound the corresponding intersection volumes from above. A box whose two upper bounds sum to less than $T$ is excluded. For each retained roll box, the largest possible $1/k$ from the remaining pitches gives the two covering lengths $a_i,b_i$.

All orientation enclosures are in units $10^{-5}$. The central sine and cosine values for a yaw or a roll are rounded down with error at most one unit. For the roll interval the program uses absolute errors $E=\lceil10^5/512\rceil+2$, including rounding, and uses an outward radius $R$ for the pitch interval in the same units. In a moving-side width the error of a coefficient such as $pB$ is at most $R+2$, by the product rule for differences of factors of absolute value at most one and by integer rounding. A term such as $pBc$ then contributes at most $R+2+E$, and one such as $As$ at most $1+E$. The code subtracts $R+2E+10$ from the absolute center estimate before invoking monotonicity, which also covers the final floor. The fixed-arm widths are directly bounded from below using the integer square root of $1-p_{\mathrm{hi}}^2$.

### The tail for a retained roll box

Fix a threshold $u$. For comparison pose $j$ one can always use the greatest arm lengths across its retained roll boxes in section 5. For the pose $i$ whose $d_i$ is being bounded, retain its separate $a_i,b_i$ in each roll box. That box gives the zero tail if $a_i+b_i\le u$. Otherwise apply the eligible pair giving the narrowest band. A normalized width $h$ of that band may be bounded by multiplying the original width by $\sin\alpha_i\cos\alpha_i$, since $k\le1$.

For a normalized projection with coefficients $a=\cos\varphi$, $b=|\sin\varphi|$, the greatest probability for a band of width $h$ is bounded by $h/a$. There is another bound from the two discarded triangular corners. In a centered band these corners have combined measure at least $q^2/(ab)$ when $q=\min(b,(a+b-h)_+/2)$. This uses triangles of side $q$ in coordinates scaled by $a,b$. It therefore bounds the maximum probability by $1-q^2/(ab)$ when $ab>0$. The code uses lower bounds for $q$ and upper bounds for $a,b$ in this last term. A box containing $b=0$ may safely use $q=0$. Combining these estimates with the trivial bound one gives a uniform upper bound throughout a single roll box. Maximize over its boxes and minimize over the mandatory poses. Integrate the resulting tail at left endpoints with mesh $10^{-3}$ as in section 5.

With threshold $T=107/40$ the program obtains
$$
V\le 2674085213/1000000000=2.674085213<T
$$
under the assumption $V>T$. Every input to this implication is exact; neither the tube translations nor the relative rolls have been sampled.

```sh
python3 results/orourke-3d-sofa/upper/poses/overlap.py
```

## 7. The same material sections at the second elbow

There is also a necessary two-elbow condition. Let $V>\sqrt2$. Keep the original entrance tube attached to the body for the *whole* motion. At the terminal pose this tube $T$ and the infinite exit tube $Z$ both contain the body. Their unoriented axis angle $\eta$ therefore satisfies $\sin\eta\le1/V$, by Tomar's two-tube estimate (parallel tubes already satisfy the conclusion). The angle of the projection of the moving axis in the $yz$ plane to the $z$ axis is at most $\eta\le\arcsin(1/V)$.

If needed, translate the terminal body farther up the exit arm before reversing. Run the passage backwards, exchanging the roles of the entry and exit axes. Up to the reverse first crossing of height $3+\sqrt2$ measured from the upper elbow toward the lower, every pose lies in the upper elbow and hence in the $x$ slab. The same tilt calculation as in the [critical-pose proof](README.md#deriving-the-two-inputs) applies to the transported *original entrance tube*. If the body lies wholly in the middle tube at that crossing then $|w_y|<1/\sqrt2$ would bound its volume by $\sqrt2$; in the other case the pair of points at the two heights forces $|w_y|\ge1/\sqrt2$. The calculation uses the unit-square cross-section of the containing tube and its direction at the crossing; it makes no assumption that its axis at the **start** of the reverse motion equals $e_z$. Thus continuity of the projected direction forces every absolute angle between $\arcsin(1/V)$ and $\pi/4$ in the upper elbow. Its projection is nonzero throughout, since confinement in the $x$ slab gives $|w_x|\le1/V$.

In particular the interval covers from both elbows constrain precisely the same material sets $S_v$, with strong or weak terminal placement. The width and tail inequalities can combine a pose from either end. The roll and translation choices of the two elbows may differ. The numerical bound in section 6 was obtained using the first elbow alone.
