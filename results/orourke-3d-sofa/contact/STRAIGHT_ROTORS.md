# What a quarter-turn in the straight tube costs

Consider O'Rourke's proposed construction that cuts material from an extruded Hammersley sofa and rolls the remainder through a quarter-turn in the straight tube. Allow any cut, any continuous translation of the roll axis, and any Hammersley notch radius $0\le r\le1$. The volume of every resulting body satisfies

$$
V\le\frac{\pi}{2}+2\arctan(2/\pi)-\frac{4\pi}{4+\pi^2}
=1.7985826357\ldots < 1.8 .
$$

Thus this entire family lies below the certified $K_4$ volume 1.8815284764…. The hypothesis requires the material longitudinal axis to stay parallel to the tube through the whole quarter-turn and the whole body to stay in the tube during this rotation. The upper bound allows a general subset of the extrusion. In particular it covers translated axes, rotors of constant width and asymmetric cross-sections. [O'Rourke's question and the proposed square rotors](https://mathoverflow.net/questions/246914) · [Certified all-motion construction](../README.md)

The same reduction gives an explicit noncircular rotor of volume between 1.774557 and 1.774667. It improves the circular cut at the same notch radius. Below we describe its complete continuous passage through $K_4$, the classical motion of the underlying Hammersley shape, and a one-dimensional variational problem for the best permissible cut in this family.

The [arbitrary-roll extension](PARTIAL_ROLL.md) proves a uniform ceiling of $15/8$ for two planar Hammersley sweeps with any intermediate roll angle, and solves the zero-roll subclass exactly.

## Reduction to one transverse profile

Write the material coordinates as $(s,-y,z)$ with $y,z\in[0,1]$ and longitudinal coordinate $s$. Write the planar Hammersley family as

$$
H_r=\{(s,y):0\le y\le1,\quad
 |s|\le r+\sqrt{1-y^2},\quad s^2+y^2\ge r^2\}.
$$

It is a half stadium of end radius one, with a central half-disc removed. Its horizontal section length is

$$
w_r(y)=2r+2\sqrt{1-y^2}-2\sqrt{(r^2-y^2)_+}.
$$

Let $D$ denote the projection of the proposed solid onto the $(y,z)$ plane. At every roll angle each of two perpendicular transverse widths is at most one. Through a quarter-turn these two normal directions sweep every unoriented normal. The width of $D$ in every direction is therefore at most one. Equivalently $\operatorname{diam}D\le1$, by choosing the direction of a pairwise difference. Axial or transverse translations do not change this argument.

Conversely, every compact $D\subset[0,1]^2$ of diameter at most one rolls continuously in the square tube. Rotate the square coordinates through a quarter-turn about the square center. At each angle and in each coordinate the allowable corrective translations form the interval $[-\min D_\theta,1-\max D_\theta]$, where the extrema refer to that coordinate of the rotated projection. The interval is nonempty and its endpoints depend continuously on the angle. Project zero to that interval. This specifies a continuous correction, zero at both ends. The same argument holds when the roll takes place in a finite straight section long enough to contain the longitudinal span.

Writing $d(y)$ for the one-dimensional measure of the $z$ section of $D$, Fubini gives

$$
V\le\int_0^1 w_r(y)d(y)\,dy,\qquad
0\le d(y)\le1,\qquad \int_0^1 d(y)\,dy\le\pi/4.
$$

The last inequality is the planar isodiametric bound. One elementary proof takes the convex hull and centers first its vertical chords, then its horizontal chords on the corresponding axes. Each centering preserves area and cannot increase diameter: for two parallel chords of lengths $l,l'$ the largest axial separation of a pair before centering is at least $(l+l')/2$. After the second centering, symmetry about the first axis is preserved, hence the result is centrally symmetric and lies in the radius-$1/2$ disc.

## Integrating the section bound

For any nonnegative profile $w$ and $k\ge0$, the three constraints on $d$ imply $V\le k\pi/4 +\int(w-k)_+$. Take $k=2$. For $0\le y\le r$, $w_r(y)\ge2$: the difference of the two square roots increases from $1-r$. On $[r,1]$ the function $w_r(y)$ decreases and crosses two at $Y=\sqrt{2r-r^2}$. Hence

$$
\begin{aligned}
V&\le \pi/2+\int_0^Y(w_r(y)-2)\,dy\\
 &= \pi/2+\arcsin Y -(1-r)Y-\pi r^2/2 =: U(r).
\end{aligned}
$$

For $0<r<1$, differentiating yields $U'(r)=2Y-\pi r$. Its sign is that of $8-(4+\pi^2)r$. The maximum on $[0,1]$ occurs at $r_*=8/(4+\pi^2)$, where $Y=\pi r_*/2$. Substitution gives the displayed bound since $\arcsin(4\pi/(4+\pi^2))=2\arctan(2/\pi)$. The elementary comparison with $9/5$ can use $333/106<\pi<355/113$ and $\arctan x\ge x-x^3/3$ for $x=(\pi-2)/(\pi+2)$. The accompanying script checks the rational comparison.

The estimate also gives a necessary condition for a different planar first-turn profile $P$. With the same height and longitudinal coordinates, its straight-rotor volume is at most $U(r)+|P\setminus H_r|$: the integrand above $P\setminus H_r$ has transverse thickness at most one. This holds after any longitudinal translation of $H_r$. Consequently a straight-rotor construction reaching 1.8815284764 must occupy more than **0.08294** units of projected area outside every such Hammersley profile. The condition makes no assumption on the direction of asymmetry of the new profile.

## The sharper variational problem for this family

Replacing $D$ by its convex hull within $[0,1]^2$ and centering each $z$ chord at $1/2$ preserves the diameter bound and can only increase the achievable volume. The previous centering proof then shows that a closed convex centered rotor is described by a compact interval $[a,b]\subset[0,1]$ and a nonnegative, upper semicontinuous concave chord length $d$. The exact pairwise tests are

$$
 (y-v)^2 + \frac{(d(y)+d(v))^2}{4}\le1
 \qquad(a\le y,v\le b).
$$

They suffice because the two extreme opposite ends of the chords attain the largest $z$ difference. In particular $d\le1$. Such a profile produces the full solid

$$
B_{r,d}=\{(s,-y,z):(s,y)\in H_r,\ a\le y\le b,\ |z-1/2|\le d(y)/2\}.
$$

Its volume is exactly $\int_a^b w_r d$. When $b\ge r$, this solid is path-connected: first move each point vertically to $z=1/2$; in that plane each of the two side intervals can be followed continuously to $y=b$, where they join. For $b<r$, two disjoint halves of equal measure remain and any connected component has at most half the displayed family bound. As the construction below exceeds one in volume, maximizing over $b\ge r$, $r$ and the profiles satisfying the displayed inequalities gives precisely the supremum of connected cuts in the family. The diameter restriction treats all roll angles at once.

## An explicit contact motion

In the lower elbow the pose at angle $0\le\theta\le\pi/2$ is the rotation of $(s,-y)$ by $\theta$ followed by translation $(-r\cos\theta,1+r\sin\theta)$. The outer support of the stadium gives world coordinates $x\le1$, $y_{\rm world}\ge0$: the material lies in the sum of $[-r,r]\times\{0\}$ and the unit disc. Two fixed material contacts, $(r,0)$ and $(-r,0)$, lie on the vertical and horizontal inner-wall lines, respectively. The inverse image of the inner corner $(0,1)$ is $(r\cos2\theta,-r\sin2\theta)$. In the lower material half-plane, the preimage of the forbidden quadrant $x<0,y_{\rm world}>1$ is inside the triangle with this apex and base $[-r,r]\times\{0\}$. The triangle lies in the closed radius-$r$ disc by convexity. Its points in the open forbidden quadrant lie in the open disc when $0<\theta<\pi/2$ and $r>0$. At either endpoint the forbidden quadrant misses the material; when $r=0$ its intersection with the lower material half-plane is empty. Thus the entire solid stays in the elbow at every angle.

At zero angle translate the starting pose in from far down the entrance arm. During the planar turn, $y_{\rm world}\le1+ (2r+1)\sin\theta\le2+2r$. After the turn the coordinates are $(y,1+r+s,z)$ and a further unit forward slide places the longitudinal span inside $1\le y_{\rm world}\le3+2r\le5$. Execute the roll above, taking $(y,z)$ to $(z,1-y)$ at the same longitudinal coordinate. Slide forward by $3-2r$ in the square tube, and replay the entire first-turn motion after the coordinate change $(X,Y,Z)\mapsto(Z,5+X,Y)$. Its initial pose is exactly $(z,5-r+s,1-y)$. It fits the upper elbow: during the first turn $X\ge-2r-1\ge-3$ from the same stadium support estimate, so $5+X\ge2$. At the end of the replay the whole solid is in the exit arm and can slide arbitrarily far along positive $z$.

## A noncircular rotor with a certified gain

Set $r=23/40$ and $e=-1/200$. In the transverse plane use the planar convex body of support function $1/2+e\cos3\theta$ with normal $(\cos\theta,\sin\theta)$, followed by translation $(1/2-e,1/2)$. Its radius of curvature is $1/2-8e\cos3\theta>0$. Thus the support function defines a strictly convex body, and the sum of its values in opposite directions is one. The translate spans $[0,1]$ on both axes. Its symmetry about $z=1/2$ gives path-connectedness as above.

Put $t=\cos\theta$ on the upper half of the profile. From the support parametrization $h n+h'n'$ we obtain its height $y_e(t)$, its half chord $z_e(t)$ measured from the central line, and its positive Jacobian

$$
\begin{aligned}
y_e(t)&=(1+t)/2+e(-8t^4+12t^2-4),\\
z_e(t)&=\sqrt{1-t^2}(1/2-8et^3),\\
y'_e(t)&=1/2-8e(4t^3-3t).
\end{aligned}
$$

The exact volume is the integral of $2z_e(t)y'_e(t)w_r(y_e(t))$ on $[-1,1]$. For the disc set $e=0$. Integer square-root brackets and rational Darboux sums over 65,536 intervals give the following outward enclosures.

| Rotor at $r=23/40$ | Lower | Upper |
| --- | ---: | ---: |
| Disc | 1.773734 | 1.773831 |
| Threefold perturbation | 1.774557 | 1.774667 |

In particular this rotor gains **at least 0.000726** over the disc in the same planar sweep. These bounds concern a restricted analytic family. The explicit motion and family ceiling explain why optimizing such cuts alone cannot yield the $K_4$ optimum.

```sh
python3 results/orourke-3d-sofa/contact/rotor_check.py
```

Each square root in the check is bracketed by consecutive multiples of $2^{-42}$. The grid includes $-1/2,0,1/2$ so each factor with an interior turning point is monotone between its enclosing endpoints. The two square roots in $w_r$ are bounded separately, including the interval containing the tip of the notch.
