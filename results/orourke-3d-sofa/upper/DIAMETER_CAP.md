# A volume cap near the maximal possible diameter

Let a compact connected body pass through $K_M$, where $M\ge4$. If its diameter is at least $\sqrt{33}-2\cdot10^{-7}$, then
$$
|B|<46/25=1.84.
$$
In particular such a diameter is impossible for a body reaching the [certified lower bound for $K_4$](../README.md). The estimate uses the mandatory diagonal of a marked diameter chord and the forbidden ellipsoid certified by the whole motion. The two exclusions are imposed on the same mask.

## Locating the diameter chord and the corner

Put $D_*=\sqrt{33}$ and $\delta=2\cdot10^{-7}$. Choose a diameter pair $p,q$, ordered by entrance longitudinal coordinate, and follow it until its first projected diagonal in the [compulsory yaw range](CHORD_YAW.md#the-yaw-of-the-marked-chord). At that pose its difference is $(H,H,Z)$ with $H>0$ and $|Z|\le1$. Reflect the $z$ coordinate about $1/2$ for the comparison if necessary, so $Z\ge0$. At this step only the marked points are known to be in the unit $z$ slab. Since $D\ge D_*-\delta$ and $D^2=2H^2+Z^2$, we obtain $H\ge4-\delta$. Indeed $(D_*-\delta)^2-[2(4-\delta)^2+1]=\delta(16-2D_*-\delta)>0$.

As in the [diameter proof](CHORD_YAW.md#a-diameter-bound-from-the-corner-contact), choose a body point $b$ with $x,y\in[0,1]$ and let $f=(1-\lambda)p+\lambda q$ be the point on the chord with the same material longitudinal coordinate as $b$. The comparisons $H-1>\sqrt2$ give $0<\lambda<1$. Set $n=(1,-1,0)/\sqrt2$. Then $b-f$ is transverse in the transported entrance tube, and
$$
 |b-f|\le\sqrt2,\qquad n\cdot(b-f)\ge(H-2)/\sqrt2,\qquad
 |b-f-\sqrt2 n|\le\sqrt{2\delta}.
$$
The last inequality follows by expanding the squared norm. The first two also give $H\le4$, completing the diameter estimate at this pose.

The outer walls give $p_x\le1-H$ and $p_y\ge0$. Since $y-x$ is constant along the chord, $p_y-p_x-(b_y-b_x)\le2$. Together these give $-3\le p_x\le-3+\delta$, $0\le p_y\le\delta$, and $b_y-b_x\ge H-3\ge1-\delta$. In particular $b_y\ge1-\delta$. Hence
$$
2-\delta-\sqrt{2\delta}\le f_y\le2+\sqrt{2\delta},\qquad
2/5\le\lambda=(f_y-p_y)/H\le3/5.
$$
The reflected vertical difference satisfies $Z^2\ge D^2-32\ge1-12\delta$. Thus $Z\ge1-12\delta$ and $0\le p_z\le12\delta$. In Euclidean distance the marked endpoint $p$ is within $13\delta$ of $p_*=(-3,0,0)$.

## Comparison with a fixed material frame

Write $w$ for the transported entrance-tube direction. Use transverse unit side vectors $a_1,a_2$ with their signs chosen so $n_i=n\cdot a_i\ge0$. Their coordinates take values in a translated copy of $[0,1]^2$, which we use as the transverse coordinate square. Then
$$
n_1+n_2\ge\sqrt2-\delta/\sqrt2,\qquad
(n_1-n_2)^2\le2\delta,\qquad
\min(n_1,n_2)>3/5.
$$
The first bound uses $n\cdot(b-f)$ and the square widths. The second uses $n_1^2+n_2^2\le1$. Also $n_1 f_1+n_2 f_2\le\delta/\sqrt2$ in these square coordinates, because $b$ can contribute at most $n_1+n_2\le\sqrt2$. From the convex combination for $f$ and the lower bounds on both weights, the sum of the two transverse coordinates of each of $p,q$ is less than $3\delta$. In fact it is at most $25\delta/(6\sqrt2)<3\delta$.

Let $e=(q-p)/D$, and put
$$
w_*=(4,4,1)/D_*,\quad h=(a_1+a_2)/\sqrt2,\quad k=h\times w,\quad k_*=n\times w_*.
$$
Swap the side-vector names if needed to make $k=(a_1-a_2)/\sqrt2$. One has $|h-n|\le\sqrt\delta$. The transverse difference of the chord has norm below $6\delta$. If its longitudinal span is $s_q>0$, then $D-s_q$ is at most that transverse difference. This gives $|w-e|<3\delta$ by comparing $Dw$ with $q-p$ and dividing by $D$. The difference between $(H,H,Z)$ and $(4,4,1)$ is less than $13\delta$ in norm. Dividing by $D_*$ and accounting for $D_*-D\le\delta$ gives $|e-w_*|<5\delta$. Therefore
$$
|w-w_*|<8\delta,\qquad |k-k_*|<\sqrt\delta+8\delta .
$$

Use material longitudinal origin $s_p=0$. Since $p,q$ are diametral, every point of the body has $s_q-D\le s\le D$, so the slab of negative $s$ accounts for at most $6\delta$ of volume. For $s\ge0$ set $t=s/D_*$, $u=(v_1+v_2)/2$, and $v=(v_1-v_2)/2$, where $(v_1,v_2)$ are its square coordinates. Then $0\le t\le1$ and $|v|\le\min(u,1-u)$. Compare with the reference world position
$$
X_*(t,u,v)=p_*+D_*t\,w_*+\sqrt2(u\,n+v\,k_*).
$$
The actual position is $p+s w+\sqrt2(u h+v k)-p_1a_1-p_2a_2$. Its distance from $X_*$ is at most
$$
13\delta+6(8\delta)+\sqrt2(\sqrt\delta+\tfrac12(\sqrt\delta+8\delta))+3\delta
<3\sqrt\delta+70\delta<1/500.
$$
Here $s\le D_*<6$. Write $E=1/500$. The reference coordinates are
$$
x_*=-3+4t+u-v/D_*,\quad y_*=4t-u-v/D_*,\quad z_*=t+8v/D_*.
$$
For $s\ge0$ we have $y_*+E<41/10<5$, since $u\ge0$ and $|v|\le1/2$. Thus every actual body point on this part is in the unit $z$ slab, also after the possible reflection. The projected elbow is valid everywhere. It follows that the reference mask may use all five planar and slab conditions with error $E$.
$$
x_*\le1+E,\quad y_*\ge-E,\quad
 (x_*\ge-E\ \lor\ y_*\le1+E),\quad -E\le z_*\le1+E.
$$

## The same mask omits the reference ellipsoid

The [chord exclusion](CHORD_YAW.md) contains an ellipsoid of semiaxes $17D/40-1,3D/8-1,3D/8-1$ centered at the actual midpoint. Indeed add to the base ellipsoid the ball prescribed there, writing a point in normalized ellipsoid coordinates as $(\sigma,\xi)$ with $\sigma^2+|\xi|^2\le1$. Adding the corresponding ball point increases each semiaxis by $D/4-1$.

In the transported material tube take the reference ellipsoid of semiaxes $143/100,114/100,114/100$, with center at longitudinal position $D_*/2$ above the square vertex $(0,0)$ and with axis $w$. Its center is within $7\delta$ of the actual midpoint. A rotation from $w$ to $e$ through their smaller angle has operator distance $|w-e|<3\delta$ from the identity. Consequently every point of the reference ellipsoid lies within $12\delta$ of its corresponding point in the rotated ellipsoid at the actual midpoint. Each actual semiaxis is larger than $201/200$ times its corresponding reference semiaxis, using $D\ge D_*-\delta$. The extra $1/200$ homothetic copy contains a ball of radius $(114/100)/200>12\delta$. Adding the error to the rotated reference ellipsoid thus still lies in the excluded ellipsoid. This verifies the exclusion at the same $(t,u,v)$ coordinates used for the enlarged wall mask.

## Reproduce the exact integral bound

The mask and excluded reference ellipsoid are invariant under $(t,u,v)\mapsto(1-t,u,-v)$. The wall part sends $(x_*,y_*,z_*)$ to $(1-y_*,1-x_*,1-z_*)$. Integrate over the half with $0\le v\le\min(u,1-u)$. The volume factor relative to $dt\,du\,dv$ is $4D_*$ including the other half.

For $v\ge0$ the admitted $t$ lies in $[0,\min(1,1+E-8v/D_*)]$ and in the union of the expanded incoming and outgoing intervals determined by the planar walls. The half-length of the excluded reference interval about $t=1/2$ is
$$
\frac{143}{100D_*}\sqrt{\max\left(0,1-\frac{2(u^2+v^2)}{(114/100)^2}\right)}.
$$
The [integer-square-root verifier](poses/diameter_cap.py) covers the half-square triangle by coordinate boxes. It replaces $D_*$ by the two rational endpoints $5.74456,5.74457$, expands the two planar intervals and the slab cutoff, and rounds the radius of the excluded interval down. Thus it applies to every transverse point in each box. Summing the remaining normalized lengths times the box areas and adding $6\delta$ proves the stated cap. Both endpoints for $D_*$ are certified by squaring. The calculation permits overlap of the two expanded arms and counts any overlap twice.

The two grids below give respectively $221083335329397333969/120472154931200000000$ and $465767152603537286151/253875014628175000000$, both below $46/25$. [Scalar comparison margins in Lean](ChordHole.lean)

```sh
python3 results/orourke-3d-sofa/upper/poses/diameter_cap.py
python3 results/orourke-3d-sofa/upper/poses/diameter_cap.py --grid 521
```

The geometric argument also holds on the neighborhood of lengths just below four where the same marked-yaw range is compulsory. Using the [relaxed-passage approximation](../extremal/RELAXATION.md#gaining-clearance-by-shortening-the-corridor), the bound $|B|\le46/25$ follows for a relaxed passage at length four with diameter at least $D_*-\delta/2$. The scaled bodies in the approximation eventually have diameter at least $D_*-\delta$, and their volumes converge to the relaxed volume. This rules out the near-maximal-diameter stratum for an optimizer, while smaller diameters may still allow both wings to be occupied.

## Keeping the larger midpoint ball in the same mask

The [continuous wall comparison](WALL_SWITCH.md) improves the volume cap to $151/100$ under the same diameter hypothesis. At $D\ge D_*-\delta$ its midpoint ball has radius $\sqrt{D^2-1}/2-\sqrt2$. The reference ellipsoid center is within $7\delta$ of the actual chord midpoint. The closed ball of radius $707/500$ about that reference center is inside the forbidden open ball, by the rational comparisons
$$
\sqrt2<1414214/10^6,\qquad
4(707/500+1414214/10^6+7\delta)^2+1<(5.74456-\delta)^2 .
$$
At fixed $(u,v)$ this gives the additional missing normalized interval of half-length
$$
\frac{\sqrt{((707/500)^2-2(u^2+v^2))_+}}{D_*}.
$$
Both holes are centered at the same station, so the calculation takes the greater of their inward half-length bounds. It clips the remaining intervals against exactly the same wall mask. The two exact checks give $90769991033674453689/60236077465600000000$ and $764924063599059827367/507750029256350000000$, both below $151/100$.

```sh
python3 results/orourke-3d-sofa/upper/poses/diameter_cap.py --wall-switch
python3 results/orourke-3d-sofa/upper/poses/diameter_cap.py --wall-switch --grid 521
```

At $D=D_*$ the diameter proof places both endpoints on the same transverse corner of the material tube, so the chord is parallel to its axis. Choose that corner as $(0,0)$ and use the actual chord midpoint as longitudinal origin. The ball radius is exactly $\sqrt2$. In the material section at station $s$, every point with transverse coordinates $(u,v)\in[0,1]^2$ satisfies $u^2+v^2\ge2-s^2$. Hence $(1-u)+(1-v)\le s^2$ and the section has area at most $s^4/2$. At $s=0$ it consists of the opposite corner, which is present by connectedness. The volume in $|s|\le h$ is at most $h^5/5$ for $0\le h\le1$. [Corner equality](SEPARATION.md#the-endpoint-of-the-class-equivalence)

## Pairing material sections for short bodies

For $M\ge3999/1000$, a passing body of diameter at most $11/4$ has volume at most $23/10$. The comparison uses the diameter between points on different material lines, together with the two windows at one compulsory diagonal.

Suppose the passing volume exceeds the given trial $T$. The [pitch bound at volume $23/10$](JOINT_TURNS.md#the-first-pitch-bound-at-trial-2310) gives projected longitudinal factor $\kappa\ge987/1000$ at the compulsory diagonal. Each of the two windows has length $c=\sqrt2/\kappa$. On the material square $Q=[-1/2,1/2]^2$ write their total outer span on line $v$ as $A(v)=D_0+(2/\kappa)h\cdot v$ for a transverse unit vector $h$. The [corner point comparison](JOINT_TURNS.md#using-the-point-in-the-corner-cube) gives $D_0\le3c$. Also $D_0\ge T$. Indeed if $D_0<c$ then the nonnegative length on every line is at most $c+(2/\kappa)h\cdot v$, whose integral is $c<T$. Otherwise $A$ is nonnegative throughout $Q$ and its integral equals $D_0$.

Write $d$ for the diameter upper bound and $g(v)=(A(v)-2c)_+$ for the gap between the two windows. The occupied length $\ell(v)$ of a section contained in one window is at most
$$
L_1(v)=\min(c,A(v)_+).
$$
If both separated windows contain material, the section's span is at least $\ell(v)+g(v)$. The same inequality applies with $g(v)=0$ when the windows overlap. The two-window case has occupied length at most
$$
L_2(v)=\bigl(\min(2c,A(v),d-g(v))\bigr)_+.
$$

For nonempty sections on $v$ and $-v$, write their extreme longitudinal coordinates as $a_1,b_1$ and $a_2,b_2$. The two differences $b_1-a_2$ and $b_2-a_1$ are each at most $\sqrt{d^2-4|v|^2}$ by the diameter bound on the corresponding cross-section pair. Thus the two spans sum to at most $2\sqrt{d^2-4|v|^2}$. If both sections use two windows, deduct their two gaps from this joint bound for the occupied lengths. If either section is in only one window, use its single-window cap and the larger of the other section's two caps. Take the maximum over these three cases and integrate it on half the square to bound $|B|$. This couples two different material lines while allowing gaps in either section. [Joint span inequality in Lean](JointBands.lean)

Square symmetries let $h=(\cos\phi,\sin\phi)$ with $0\le\phi\le\pi/4$. The exact cover uses closed intervals for $\kappa$, $\tan(\phi/2)$ and $D_0$. It encloses $A(v)$ and $A(-v)$ by integer interval arithmetic on each grid cell. To bound $g$ below it uses the lower span and the upper window length. To bound the paired square root above it uses the smallest squared transverse norm in the cell. Summing the three-case bounds with the exact cell areas bounds the integral for the entire pose box. Unresolved pose boxes are split into two closed halves.

There is a second pairing that preserves the value $h\cdot v$. For $h=(a,b)$ with $a\ge b\ge0$, the chord of $Q$ at $x=h\cdot v$ has length
$$
W(x)=\min\left(\frac1a,\frac{(a+b)/2-|x|}{ab}\right)
\qquad\left(|x|\le (a+b)/2\right)
$$
when $b>0$. At $b=0$ the length is one. This follows by solving the two square constraints for the coordinate perpendicular to $h$. Pair points by reflection through the midpoint of each chord. Points at distance $tW(x)/2$ from that midpoint, for $t\in[0,1]$, have separation $tW(x)$. The two lines now have equal $A(v)$ and equal $g(v)$. The same three-case bound uses $2\sqrt{d^2-t^2W(x)^2}$ as the joint span cap. In the integral the weights from the chord lengths have total area one. The verifier integrates the signed difference between the paired length cap and the trial volume, using an upper area weight for positive terms and a lower area weight for negative terms. This retains the exact total area as the pose intervals vary.

| Diameter upper bound | Trial volume | Pairings | Primary cap | Independent partition cap |
| --- | ---: | --- | ---: | ---: |
| $27/10$ | $23/10$ | Antipodal | $2299997/10^6$ | $2299997/10^6$ |
| $11/4$ | $58/25$ | Antipodal | $2319997/10^6$ | $2319998/10^6$ |
| $11/4$ | $23/10$ | Both | $23/10$ | $23/10$ |

The final row uses 89,961 and 99,141 pose boxes in the two covers. Equality of an outward cap and the trial suffices because the assumption was $|B|>T$.

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/small_diameter_pairs.cpp \
  -o /tmp/sofa-small-diameter-pairs
/tmp/sofa-small-diameter-pairs
/tmp/sofa-small-diameter-pairs --alternate
/tmp/sofa-small-diameter-pairs --chord-reflection
/tmp/sofa-small-diameter-pairs --chord-reflection --alternate
~~~
