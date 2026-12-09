# Absolute windows at the two crossed diagonals

**Theorem.** At clear length $M\ge3999/1000$, suppose the two marked projected diagonal poses have zero pitch and perpendicular material-square axis directions. The volume of any continuously passing compact connected body is at most $53/25=2.12$. Pitch at the other poses is unrestricted. The proof keeps the absolute windows at both marked poses and uses the axial chord exclusion from the full passage. [Two-pose mask](JOINT_TURNS.md#the-exact-two-pose-relaxation-and-an-obstruction-between-the-poses) · [Universal chord envelope](BRIDGE_ABSOLUTE.md#a-universal-chord-version-of-the-one-line-comparison)

## The allowed displacement of the two centers

Write $c=\sqrt2$. In material coordinates $(s,u_1,u_2)$ with $0\le u_i\le1$, the $i$th mask is

$$
u_i-d_i\le |s-J_i|\le c+u_i-d_i.
$$

If $d_i<0$, the mask omits a whole longitudinal interval about $J_i$. A connected body is confined to one lobe, of volume at most $c$. For $d_i\ge0$ let $f_i(s)$ be the length of that mask in the $u_i$ coordinate. Then $V\le\int f_1 f_2$ and $\int f_i^2\le A_0=2c-2/3$ as in the two-pose proof. Assume $V\ge53/25$ and put $\epsilon=A_0-53/25<42/1000$. We have $\int f_i^2\ge A_0-2\epsilon$ and $\int(f_1-f_2)^2\le2\epsilon$. Omitting the initial length $d_i$ of the rising ramps gives $d_i<1$ and $d_i^3\le3\epsilon$. In particular $d_i<502/1000$.

The right endpoint of the support is $J_i+c+1-d_i$. Its last unit is a ramp of slope minus one. If the right endpoint difference is $\Delta\le1$, the square difference integral over the two last ramps is at least $\Delta^2(1-2\Delta/3)$. The overlap contributes $\Delta^2(1-\Delta)$ and the excess contributes $\Delta^3/3$. An endpoint difference at least one would cost at least $1/3$. It follows that $\Delta\le\sqrt{6\epsilon}<503/1000$. The same calculation holds for the two left endpoints. The two comparison regions are disjoint since either support has length greater than two. Adding their losses gives

$$
2\left(1-\frac{2}{3}\frac{503}{1000}\right)
\bigl((J_2-J_1)^2+(d_2-d_1)^2\bigr)\le2\epsilon.
$$

Consequently both $|J_2-J_1|$ and $|d_2-d_1|$ are less than $J_0=252/1000$. All these comparisons are rational after any upper bound $c<1414214/10^6$.

## Eliminating the center shift from the one-line bound

For fixed transverse coordinates put $a=u_1-d_1$, $b=u_2-d_2$. Translate $J_1$ to zero and let $J=J_2-J_1$. Reflection in $s$ permits $0\le J\le J_0$. If $a,b\ge0$, both masks have two windows of length $c$ around their centers, and the two symmetric gaps have lengths $2a$ and $2b$. Define $L=[c-|a-b|]_+$, $g=2\max(a,b)$, and

$$
U(g)=\sup\{\ell\in[0,3]:g+\ell\le3\ \,\text{or}\,\ \ell\le 2e(g+\ell)\},
$$

where the latter condition is used for span $g+\ell>3$, and $e$ is the universal chord end length. The total occupied length satisfies

$$
\ell\le\max\left\{\min(2L,U(g)),\ \bigl[c-(|a-b|-J_0)_+\bigr]_+\right\}.
$$

If $J<a+b$, only matching left and right windows can intersect. If the body uses only one, the intersection of that pair has length at most $[c-(|a-b|-J_0)_+]_+$. When both are used, their intersection lengths $l,r$ sum to at most $2L$. Indeed the matching overlaps have lengths $c-|J+(a-b)|$ and $c-|J-(a-b)|$ whenever both are positive. The intervening gap is at least $g$. The chord envelope for a section using both intervals applies at the packed span, which is at least $g+\ell$. If $g+\ell>3$, the decreasing end bound and the concavity of $z\mapsto\min(z,e)$ give

$$
\ell\le \min(l,e(g+\ell))+\min(r,e(g+\ell))\le2\min(L,e(g+\ell)).
$$

For $g+\ell\le3$, the first term follows directly from the length bound $2L$ and the short branch defining $U$.

If $J\ge a+b$, the two gaps are disjoint apart from possible contact. Material using both windows of each mask has both gaps inside its occupied outer span. The intersection of the two full outer intervals has length at most $2c+a+b-J$. Subtracting the two gaps gives $\ell\le2c-2(a+b)$. This is at most $2L$ and gives $g+\ell\le2c<3$. Material using only one window of either mask has length at most $c$, and $J_0\ge a+b\ge|a-b|$ makes the second term of the comparison equal to $c$ in this case.

If both $a,b\le0$, the two masks on the line are single intervals. Their common length is at most $2(c+\min(a,b))_+$. In the remaining case put $a_-=\min(a,b)\le0$, $a_+=\max(a,b)\ge0$, and $B=c+a_-$. The single interval has radius $B$ and the two-component mask has gap $2a_+$. Material in both components must fit that whole gap inside the single interval, giving length at most $2(B-a_+)_+$. Material in only one component has length at most $\min(c,2B,(B-a_++J_0)_+)$. The two bounds give the required maximum on this type of line. The case of a zero gap may be included in either applicable closed case.

## Reproduce the volume enclosure

The [checker](poses/crossed_centered.cpp) holds a closed box of $d_1,d_2$ fixed while integrating the piecewise upper bounds above. It covers $[0,502/1000]^2$ and uses $|d_2-d_1|\le252/1000$. On each transverse cell $a,b$ are outward affine intervals. The code takes the maximum of the applicable sign cases and uses the upper end-window length $1414214/10^6$.

The function $U$ decreases with the gap. The program tabulates upper values at lower gap endpoints of width $1/1000$. For $D=g+\ell>3$ the long-span comparison $\ell\le2e(D)$ is exactly $g^2(D+1)\ge D^2(D-3)$, obtained by squaring nonnegative quantities. This yields an integer bisection because the allowable length decreases as $D$ grows, and the short-span branch is an initial interval. The outward upper values are at scale $10^6$. Summing cell caps with their exact equal areas gives the placement-box cap. Every retained split uses two closed children.

The primary proof visits 1,871 placement boxes and gives volume caps at most $2119956/10^6$. The alternate transverse partition and placement splits visit 1,731 boxes and give a maximum $2119995/10^6$. Both contradict the trial $53/25$.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/crossed_centered.cpp -o /tmp/sofa-crossed-centered
/tmp/sofa-crossed-centered
/tmp/sofa-crossed-centered --alternate
```

## Two neighborhoods of the perpendicular axes

Suppose the two marked directions are nearest different material axes. After signed permutations write the intended axes as $e_1,e_2$. The actual radial inequalities at the two marks are

$$
a_i(w)\le |s-J_i-m_i\cdot w|\le a_i(w)+c_i,
\qquad a_i(w)=D_{0i}/2+g_i\cdot w-c_i.
$$

Here $g_i=\sqrt{1+q_i^2}h_i$, $m_i=q_i h_i^\perp$, $c_i=\sqrt{2(1+q_i^2)}$, and $u_i=w_i+1/2$. If $c_i\le c_*$ and $|(g_i-e_i)\cdot w|+|m_i\cdot w|\le\delta$, the two actual masks are contained in the preceding pure-axis model with common window length $\bar c=c_*+2\delta$ and intercepts

$$
d_i'=c_*+\delta+1/2-D_{0i}/2.
$$

This follows by allowing error $\delta$ in the two radial inequalities separately. The common shifts $J_i$ are retained.

### Both marked corrections and axis errors at most $3/200$

Assume $|q_i|\le3/200$ and the smaller absolute component of each $h_i$ is at most $3/200$. Then $c_i<14144/10000$, $\|m_i\|_1\le(3/200)(1+3/200)$, and the dominant component of $g_i$ differs from one by at most $12/10^5$. Its other component has magnitude at most $(1+12/10^5)(3/200)$. These follow by squaring the bounds on $\sqrt{1+q_i^2}$ and the dominant component of the unit vector $h_i$. Thus $\delta=152/10000$ suffices and the enlarged window is $\bar c=14448/10000<3/2$.

Use the enlarged model directly. At trial $V\ge217/100$, the excess of its Cauchy–Schwarz bound over the trial is less than $53/1000$. The same placement argument gives $0\le d_i'<542/1000$ and $|J_2-J_1|,|d_2'-d_1'|<292/1000$. Indeed $(542/1000)^3>3(53/1000)$, the support endpoint differences are below $564/1000$, and $(292/1000)^2(1-2(564/1000)/3)>53/1000$. The enlarged width still satisfies $2\bar c<3$, so the center comparison and chord enclosure apply unchanged to this exact model. The two covers give caps $2169986/10^6$ and $2169987/10^6$. Hence $V\le217/100$ throughout this neighborhood, with arbitrary pitch at the other poses.

### Wider marked corrections using the actual window widths

Suppose instead $|q_i|\le1/20$ and the smaller component of each $h_i$ is at most $3/100$ in magnitude. The actual widths satisfy $c_i\le c_*=1416/1000$. The bound $\sqrt{1+q_i^2}\le10013/10000$ and the lower bound $1999/2000$ on the dominant component of $h_i$ give $|(g_i-e_i)\cdot w|\le157/10000$. Also $\|m_i\|_1\le(1/20)(103/100)$, so $\delta=415/10000$ suffices in the enlargement above.

The enlarged width is $1499/1000$. At trial $V\ge9/4$ its Cauchy–Schwarz excess is less than $82/1000$. The enlarged model then gives $d_i'\in[0,627/1000]$ and $|d_2'-d_1'|,|J_2-J_1|<393/1000$. The exact comparisons are $(627/1000)^3>3(82/1000)$, $(702/1000)^2>6(82/1000)$, and $(393/1000)^2(1-2(702/1000)/3)>82/1000$.

Use these intercept restrictions with the actual radial windows. Write $d_i=c_i+1/2-D_{0i}/2$, so $d_i' - d_i=c_*-c_i+\delta$. Since $c_i>1414/1000$, both $d_i$ lie in $[-44/1000,627/1000]$ and $|d_2-d_1|\le395/1000$. On each material line the shifted centers differ by at most $445/1000$, using $|J_2-J_1|<393/1000$ and $\|m_i\|_1\le515/10000$. The radial lower endpoint on that line differs from $u_i-d_i$ by at most $157/10000$. Increase the window length to $c_*=1416/1000$ while keeping this radial lower endpoint. This keeps the actual radial gaps and permits the equal-width center proof line by line. The upper enclosure widens the input $u_i-d_i$ by the stated radial error before applying the sign cases.

The primary and alternate partitions of this model cover 105 and 103 intercept boxes, giving caps $2249926/10^6$ and $2249618/10^6$. Thus $V\le9/4$ throughout the wider neighborhood. Both neighborhood conclusions use the universal chord envelope and apply to the same range of clear lengths as the perpendicular theorem.

```sh
/tmp/sofa-crossed-centered --near-perpendicular
/tmp/sofa-crossed-centered --near-perpendicular --alternate
/tmp/sofa-crossed-centered --wider-correction
/tmp/sofa-crossed-centered --wider-correction --alternate
```

### Marked corrections up to $16/125$ close to the axes

For the same distinct material axes, allow $|q_i|\le128/1000$ and smaller direction components at most $15/1000$. The actual window bound is $c_*=1426/1000$. The bound $\sqrt{1+q_i^2}\le1+82/10000$ and the dominant component bound $h_i\cdot e_i\ge1-82/10000$ give radial error $117/10000$. Also $\|m_i\|_1\le(128/1000)(1015/1000)$. Thus the enlarged model can use $\delta=767/10000$ and $\bar c=15794/10000$.

At trial $V\ge233/100$, the Cauchy–Schwarz excess in the enlarged model is below $163/1000$. Hence $d_i'<789/1000$, and the two support endpoint differences are less than $99/100$. The ramp estimate gives $|J_2-J_1|,|d_2'-d_1'|<693/1000$, since $(693/1000)^2(1-2(99/100)/3)>163/1000$. Return to the actual radial endpoints as in the preceding proof. The corrected intercepts lie in $[-89/1000,789/1000]$ and differ by at most $705/1000$. The center difference on any line is at most $823/1000$. Use the actual window upper bound $c_*$ and the stated radial error. Both rational covers give volume below $233/100$, with caps $2325878/10^6$ and $2327965/10^6$.

This covers the near-axis directions that can survive the older centered cross test at trial $117/50$ when the marked pitches are at most $3149/25000$. For example, a lower bound $99994/10^5$ for each dominant component gives the required bound on its other component by unit length. No global restriction on pitches at the other poses is used in this local exclusion.

```sh
/tmp/sofa-crossed-centered --axis-with-pitch
/tmp/sofa-crossed-centered --axis-with-pitch --alternate
```

### Marked corrections up to $101/1000$ at the $23/10$ trial

Keep the two distinct material axes and assume the smaller component of each $h_i$ is at most $15/1000$. For $|q_i|\le101/1000$, the actual width satisfies $c_i\le1422/1000$. The factor $\sqrt{1+q_i^2}\le10051/10000$ and dominant component $h_i\cdot e_i\ge99988/100000$ give $|(g_i-e_i)\cdot w|\le101/10000$. The additional center error is at most $(101/1000)(1015/1000)/2$, so the enlarged model can use $\delta=614/10000$ and $\bar c=15448/10000$.

At volume at least $23/10$, the Cauchy–Schwarz excess in the enlarged model is below $123/1000$. Hence $0\le d_i'<719/1000$, the support endpoint differences are below $860/1000$, and the two separate displacements $|J_2-J_1|$, $|d_2'-d_1'|$ are below $538/1000$. The three rational comparisons are $719^3/10^9>3(123/1000)$, $(860/1000)^2>6(123/1000)$ and $(538/1000)^2(1-2(860/1000)/3)>123/1000$.

Return to the actual width bound $1422/1000$ and the radial error $101/10000$. The corrected intercepts lie in $[-70/1000,719/1000]$ and differ by at most $546/1000$. The center difference on any line is at most $641/1000$, including both center-gradient errors. These are the inputs to the common-window and chord enclosure. It gives caps $2299790/10^6$ and $2299412/10^6$ on the two partitions, each using 59 placement boxes. Thus this near-axis sector has volume at most $23/10$ for $M\ge3999/1000$. Pitch at all the other poses is unrestricted. [Lean scalar comparisons](JointBands.lean)

~~~sh
/tmp/sofa-crossed-centered --axis-with-narrow-pitch
/tmp/sofa-crossed-centered --axis-with-narrow-pitch --alternate
~~~

### The entire crossed sector with narrow slab bounds at $23/10$

Assume all compatible full-body unit slabs have pitch at most $9/100$ and transverse ratio at most $7/20$. For $M\ge3999/1000$, a passing body whose two marked diagonal directions are in different material-axis sectors then has volume at most $23/10$.

At volume above that trial, use the signed section bands with the compulsory yaws through $\pi/3$ and the universal chord spans. Compute the crossed part of those bands in the common material frame. Apply the two marked slab and absolute-window comparisons, using the near-axis narrow-pitch cap on the four qualifying direction boxes of each partition. The final caps are $11499964849/5000000000$ and $114999581/50000000$. Both are strictly below $23/10$. [Compulsory yaw at this trial](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310) · [Exact sector test](poses/crossed_230.py)

~~~sh
python3 -u results/orourke-3d-sofa/upper/poses/crossed_230.py
python3 -u results/orourke-3d-sofa/upper/poses/crossed_230.py --alternate
~~~

## The two absolute perpendicular slabs at the crossed diagonals

For either marked diagonal, its full perpendicular slab is an additional constraint in the common material frame. With the notation above, its equation is

$$
|p_i s+\kappa_i h_i^\perp\cdot w+B_i|\le1/2,
\qquad \kappa_i=1/\sqrt{1+q_i^2},\quad p_i=q_i\kappa_i.
$$

The absolute interval endpoints of the mark are $L_i=J_i+m_i\cdot w-D_i(w)/2$ and $R_i=J_i+m_i\cdot w+D_i(w)/2$, with $D_i(w)=D_{0i}+2g_i\cdot w$. Normalize $J_1=0$. The [interval checker](poses/crossed_absolute.cpp) retains all four outer bounds and both actual slab offsets, along with each mark's two inner windows. Each transverse cell contributes the merged union of the four possible window intersections. Thus every material point is counted at most once in the length estimate.

On a line with occupied length greater than $\max(c_1,c_2)$, material must lie on both sides of any open mark gap $(L_i+c_i,R_i-c_i)$. The union of the two gaps lies inside the occupied span. If its length is $G$, the span is at least $G+\ell$. The universal chord inequality therefore gives $\ell\le U(G)$, with $U$ as defined above. On a parameter and transverse cell take the upper endpoint of the interval for $L_i+c_i$ and the lower endpoint for $R_i-c_i$ to enclose an inward forbidden interval. Merge these two guaranteed gaps, counting their common length once, and round the resulting length down to the tabulation of $U$. The applicable section bound is the smaller of the raw joined-mask length and $\max(c_1,c_2,U(G))$. This uses a whole-passage restriction on the same material lines as the two true positions.

A second gap bound keeps the actual radii and relative center displacement. If the gaps have radii $a,b\ge0$ and their centers differ by $j\ge0$, their union length is

$$
G=\min\{2(a+b),\max(2\max(a,b),a+b+j)\}.
$$

The three cases are containment, partial overlap and disjointness. The formula remains valid for an empty zero-radius gap. It is nondecreasing in each input. The checker therefore bounds the radii $(D_i/2-c_i)_+$ and the absolute center difference from below on the same transverse cell and uses the stronger of this lower bound and the inward-interval union. This keeps the known gap sizes when the absolute centers have more uncertainty than their relative displacement.

The same formula gives a direct restriction on a section tail. For $u>\max(2,c_1,c_2)$, put $G_*(u)=K(u)-u$ with the universal inverse chord span $K$. Every section of length greater than $u$ satisfies $G\le G_*(u)$. Thus $2a,2b\le G_*(u)$, and either $2(a+b)\le G_*(u)$ or

$$
a+b+|J_2+m_2\cdot w-J_1-m_1\cdot w|\le G_*(u).
$$

In the second branch with $2(a+b)>G_*(u)$ both gap radii are positive. The two signs of the absolute value are then linear constraints on the same transverse point. This separates the tail into a small-total-gap region and a region with a restricted absolute displacement of the marked centers. The diagonal intercepts and center displacement can be kept fixed over the entire tail integral.

The gap-union comparison also holds for an entire time interval of poses with positive yaw away from the two axis directions and with the corresponding perpendicular slab containing the body. In its material coordinates use the actual left and right widths $a(t),b(t)$ and outer endpoints $L(t,w),R(t,w)$. If a material section has length greater than $\sup_t\max(a(t),b(t))$, it meets both windows at every time with an open gap. Every such gap $(L(t,w)+a(t),R(t,w)-b(t))$ is contained in the occupied span. The measure of their union, added to the occupied length, is therefore at most that span. The same universal $U(G)$ bound follows for the measure $G$ of this entire union. The union over any dense set of times agrees with the full open union by continuity of its endpoints and strictness of both inequalities. Increasing finite subsets of such times give lower approximations to $G$ by continuity of measure. The finite two-mark comparison uses the same test with just its two required poses.

The preliminary unsplit angular cover at trial $47/20$ left a placement box with outward cap $2350006/10^6$. In that box the two marked directions are of the forms $(1,r_1)/\sqrt{1+r_1^2}$ and $(r_2,1)/\sqrt{1+r_2^2}$ with $450000/10^6\le r_i\le500100/10^6$ and both $|q_i|\le25000/10^6$. The exact placement intervals at scale $10^6$ are

| Parameter | Interval |
| --- | --- |
| $D_{01}$ | $[3519259,3520161]$ |
| $D_{02}$ | $[3520161,3521063]$ |
| $J_2$ | $[271967,272232]$ |
| $B_1,B_2$ | $[16530,16836]$ each |

Splitting each signed $q_i$ interval at zero closes this placement box. With the relative-center gap bound the caps are $2291284/10^6$ and $2279350/10^6$ on the two outward transverse grids. The relative-center formula also closes the original unsplit angular box at $2349581/10^6$ and $2335521/10^6$. The result applies to the given placement ranges with unrestricted pitch at the other poses. Further coverage requires bounding the other allowed placements and angles under the same common-mask geometry.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/crossed_absolute.cpp -o /tmp/sofa-crossed-absolute
/tmp/sofa-crossed-absolute --saved-placement
/tmp/sofa-crossed-absolute --saved-placement --alternate
```
