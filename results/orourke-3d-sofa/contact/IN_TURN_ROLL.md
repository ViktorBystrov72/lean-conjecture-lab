# An upper bound for a quarter roll inside the first turn

Suppose the body stays in the full $z$ slab throughout a lower-elbow phase. Let the carried longitudinal axis sweep every positive planar yaw from zero to $\pi/2$ while remaining perpendicular to the world $z$ direction. Suppose the initial and terminal material normals of the $z$ slab are perpendicular. These conditions allow the roll to occur inside the elbow and permit angular backtracking. The volume of the body is **less than $441/200=2.205$**. The argument only needs this first turn. The theorem applies to the ideal quarter-in-turn architecture with zero longitudinal pitch. A version for small nonzero pitch below applies to bodies moving on the saved rational double-screw path with the required first slab. [Construction and phases](../variational/DOUBLE_SCREW.md)

## The half-difference projection

Use $s$ along the initial longitudinal material axis and $v$ in its transverse plane. For $\ell(v)$ the length of the occupied material line let $F_u=\{v:\ell(v)>u\}$. At the forward yaw $\pi/4$, let $n$ be the transverse material normal of the $z$ slab and $h$ its orthogonal direction in the material transverse plane. The continuously observed slab normals cover a quarter arc containing $n$. Indeed their angle lift is a real interval of length at least $\pi/2$, since the two endpoints have perpendicular projections. Select a subinterval of length $\pi/2$ including the chosen normal.

The half difference $(F_u-F_u)/2$ satisfies the centered width-one strips for every direction of that arc, regardless of the slab translations. Put the arc into the first quadrant. The intersection $C$ of the centered strips has the two same-sign quadrants of a disk of radius $1/2$ and the two opposite-sign quadrants of the unit square. Its area is $A=1/2+\pi/8$. In the same-sign quadrants the ray itself chooses a normal from the arc. In the other quadrants the maximum absolute dot product over the arc occurs at an endpoint. Apply Brunn–Minkowski to compact subsets of $F_u$ and use inner regularity. This bounds $|F_u|$ by $A$ and permits intersecting $C$ with more centered strips obtained from the same tail.

## A uniform strip bound in the roll arc

For $0\le w\le1$ the area of $C\cap\{v:|h\cdot v|\le w/2\}$ is at most $w-w^3/12$. Write $n=(c,d)$ with $c,d\ge0$, $c^2+d^2=1$, and consider a slice offset $t$ in the direction perpendicular to $n$. By symmetry it suffices that $0\le t\le1/2$. If $t\le\max(c,d)/2$, at least one of the positive and negative $n$ endpoints of the radius-$1/2$ disk lies in a same-sign quadrant. For example with perpendicular $(-d,c)$ the positive endpoint is in the first quadrant if $t\le c/2$, and the negative endpoint is in the third if $t\le d/2$. The same sign persists farther along that ray. That side of the slice extends at most $\sqrt{1/4-t^2}$, and the other side at most $1/2$ from the width condition in direction $n$.

For $t\ge\max(c,d)/2$ and $c,d>0$, the square alone bounds the slice length by $((c+d)/2-t)/(cd)$. At the initial offset $\max(c,d)/2$ this length is at most $1/2+\min(c,d)/2$. For instance if $c\ge d$, use $1/c\le1+d$, which follows from $1-c=d^2/(1+c)\le cd$. At $t=1/2$ the square bound is at most $1/2$ by $(1-c)(1-d)\ge0$. Concavity of $\sqrt{1/4-t^2}$ now proves the slice bound $1/2+\sqrt{1/4-t^2}$ throughout. If one component of $n$ vanishes, the first case covers the whole range.

Integration over the centered strip gives $\tfrac12(w+F(w))$ for $F(w)=\int_0^w\sqrt{1-z^2}\,dz$. The inequality $\sqrt{1-z^2}\le1-z^2/2$ yields $w-w^3/12$. The proof uses the particular diagonal normal from the passage and holds for every direction it can have on the quarter arc.

## Upper integral from the paired yaw envelope

Use the [full-yaw one-line envelope](../upper/JOINT_TURNS.md#exact-envelope-for-a-single-longitudinal-section) with unit projected factor. It gives $\ell\le2\sqrt2$. For $u>2$, each member of $F_u$ has actual line span at most

$$
P(u/2),\qquad P(m)=m+\frac{m}{\sqrt{m^2-1}} .
$$

At the diagonal its two windows have length $\sqrt2$. The section length exceeds one window, so both windows contribute. The same diagonal outer span $D_0+2h\cdot v$ lies between $u$ and $P(u/2)+2\sqrt2-u$ by the [two-window comparison](../upper/JOINT_TURNS.md#following-the-two-windows-between-yaws). Consequently the centered half-difference of the tail belongs to a strip of width

$$
w(u)=\frac12\left(\frac{u/2}{\sqrt{(u/2)^2-1}}-3u/2+2\sqrt2\right)
$$

in $C$, normal to $h$. Its area is at most $w(u)$ because its sections parallel to $n$ have length at most one. For $u\ge20/9$, $w(u)<1$ and the preceding cubic correction applies. The function decreases on $2<u\le2\sqrt2$.

Integrate $A$ for $0\le u\le20/9$ and $w(u)$ above that threshold. Substituting $m=u/2$ gives primitive $\sqrt{m^2-1}-3m^2/2+2\sqrt2 m$. The upper integral before subtracting the cubic corrections is

$$
\frac{20}{9}\left(\frac12+\frac\pi8\right)
+2+\frac{50}{27}-\frac{\sqrt{19}}9-\frac{20\sqrt2}9 .
$$

On each interval below subtract its length times the cube of the given lower bound on $w$ divided by twelve. The monotonicity gives the stated lower bounds across the complete intervals.

| Interval of $u$ | Lower bound on $w(u)$ |
| --- | --- |
| $[20/9,23/10]$ | $7/10$ |
| $[23/10,12/5]$ | $1/2$ |
| $[12/5,5/2]$ | $37/100$ |
| $[5/2,13/5]$ | $6/25$ |

The subtraction is $4106293/1080000000$. With $\pi<3.1416$, $\sqrt{19}>435889/100000$ and $\sqrt2>141421/100000$, the final expression is below $441/200$. [Exact arithmetic in Lean](InTurnRoll.lean)

## Allowing a small pitch and a shorter arc

Suppose the longitudinal coordinate of the body has span at most $D$, every full-slab pitch in the first phase has magnitude at most $\epsilon$, and the projected slab normal sweeps an arc of length at least $\pi/2-\delta$. Use $\kappa_* =\sqrt{1-\epsilon^2}$. Assume the yaw passes the positive diagonal and supplies all the active angles of the full one-line envelope. This holds when it sweeps the entire first quadrant. It also holds if it sweeps from zero through $\beta<\pi/2$ and $\sec\beta\ge D$, since no gap can open above $\beta$ for spans at most $D$.

The projection width at every observed slab normal is at most $(1+D\epsilon)/\kappa_*$. This follows by subtracting the common affine slab inequality at two material points and bounding their longitudinal separation. Extend the arc to a quarter arc containing the diagonal normal. The new directions are within angle $\delta$ of old ones, so the maximum extra width is $\sqrt2\delta$ from the entrance square. Take

$$
W=\frac{1+D\epsilon}{\kappa_*}+\sqrt2\delta .
$$

The corresponding half-difference regions now lie in $W C$. Rescale the line length to $u=\kappa_*\ell$. The two-window span band in the transverse direction at the marked diagonal has width at most $w(u)/\kappa_*$, since the actual projected factor is at most one. As $\kappa_* W\ge1$, scaling by $W$ gives a width at most $w(u)$ in $C$. Thus the preceding integral gives $V< (W^2/\kappa_*)(441/200)$.

For the [rational double-screw path](../variational/DOUBLE_SCREW.md) up to knot 3600 the independent quaternion audit certifies $\epsilon=1/1200$ from the affine controls, $\delta=1/50000$ from the projected normal at the join, and the entire positive yaw quadrant. For bodies in its material block, $D=4$. With $\kappa_*>999999/10^6$ and $\sqrt2<141422/100000$, the bound is **less than $111/50=2.22$** for bodies following this phase in the full slab. This is a restriction on the indicated class of passages. The unrestricted $K_4$ problem allows rotation and wing configurations outside it. [Control and yaw audit](../variational/double_screw_audit.py) · [Scalar margins](InTurnRoll.lean)

## Separating the compatible slabs from the yaw observations

For a passing body of volume above $58/25$, the [paired-yaw theorem](../upper/JOINT_TURNS.md#completing-the-yaw-range-with-the-other-bend) supplies the full one-line envelope at $\kappa_0=987/1000$. Here the yaws can come from both corners. Independently suppose the body has compatible unit slabs of absolute pitch at most $1/500$ whose transverse directions contain a closed arc of length at least $\pi/2-1/10000$. Require that this arc also contains the transverse direction of the full slab at one of the marked diagonals. The compatible slabs may have arbitrary independent offsets.

Use $D\le23/4$ from the [global diameter bound](../upper/SEPARATION.md#the-endpoint-of-the-class-equivalence). The small-pitch compatible slabs give a quarter-arc projection bound with

$$
W=\frac{1+(23/4)(1/500)}{\sqrt{1-(1/500)^2}}+\frac{\sqrt2}{10000}.
$$

The angles at which the slab directions are supplied need not be yaws used in the line-span comparison. For $u=\kappa_0\ell$, the marked span still restricts the half-difference to a strip of width at most $w(u)/\kappa_0$. After scaling by $W$ the strip width in $C$ can exceed $w(u)$. The centered strip area of a centrally symmetric convex set is concave in its width, since its parallel section lengths are even and nonincreasing away from the center. An enlargement by a factor $b\ge1$ therefore multiplies the area by at most $b$. As $W\ge1$, one can use $b=1/\kappa_0$ regardless of the value of $\kappa_0 W$. This gives

$$
V<\frac{W^2}{\kappa_0^2}\frac{441}{200}<\frac{58}{25}.
$$

Thus the posited low-pitch quarter arc containing the marked normal is impossible above the trial volume. This exclusion uses full-body slab compatibility and the compulsory yaws, including passages with exterior material in both wings between the two marks. The square-root enclosures $\sqrt{1-(1/500)^2}>999997/10^6$ and $\sqrt2<141422/100000$ give a rational check of the strict comparison. [Scalar margins](InTurnRoll.lean)

Run the scalar check with Lean 4.36.0 from the repository root.

```sh
lake exe cache get Mathlib.Analysis.Real.Pi.Bounds
lake env lean results/orourke-3d-sofa/contact/InTurnRoll.lean
```
