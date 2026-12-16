# Material-axis restrictions at a bridge carrying two massive wings

In $K_4$ let $A$ be the material at $x<0$ and $C$ the material at $z>1$ in a particular pose. Suppose $V>53/20$, and take a simultaneous-wing pose as in [the two-elbow obstruction](TWO_ELBOWS.md). For the numerical statements below assume $|A|,|C|>1/10$, as supplied by the stronger mass threshold in that obstruction. The first sign exclusion already holds if both masses exceed $1/25$.

Orient the transported entrance-tube axis $w$ toward positive $y$ at that pose, and write $\mu=w_y$. Then
$$
   \mu\ge 7/9,\qquad w_x>11/1000,\qquad w_z>11/1000.
$$
Thus both horizontal components have the same sign as the displacement from the entry wing to the exit wing. Transverse translations of the containing tube and rotations of its square cross-section are unrestricted. These are necessary conditions in the branch $V>2.65$.

## Material on short fibers

Use longitudinal material coordinates $s$ and transverse material coordinates $v$ ranging over the entrance unit square $Q$ of area one. Write $S_v$ for the occupied longitudinal coordinates, with $\ell(v)=|S_v|$. Then $V=\int_Q\ell(v)dv$. The [bridge inclination estimate](WING_SPAN.md#inclination-at-a-bridge) gives $\mu\ge7/9$ from the levels $y=1,5$ and connectedness. Points in $A$ have $0\le y\le1$. Points in $C$ have $5\le y\le6$. Write $r^+=\max(r,0)$.

Consider a material point $p\in A$ with $x(p)<-6w_x^+$. Every other point of **the same material fiber** is then in the height-one entrance layer. In fact a point of that fiber with $y>1$ has larger longitudinal coordinate than $p$. Its $x$ coordinate would still be negative since the body's diameter is below six and $x$ changes at rate $w_x$. This contradicts the corridor. Similarly a point $q\in C$ with $z(q)>1+6w_z^+$ can share its material fiber only with points at $y\ge5$. These two types of fibers are disjoint and each has $\ell(v)\le1/\mu$.

The discarded portion of $A$ within thickness $6w_x^+$ of the wall $x=0$ has volume at most $6w_x^+$ because both $y,z$ range over unit intervals. For $C$ the corresponding loss is at most $6w_z^+$. Thus, putting
$$
 D=(|A|-6w_x^+)_+ + (|C|-6w_z^+)_+ ,
$$
at least $\mu D$ of the area of $Q$ consists of fibers of length at most $1/\mu$. This follows by integration over the disjoint short-fiber sets.

The [single-elbow verification](POSES.md#6-sharp-tube-intersections-and-joint-orientation-boxes) bounds the tail $\Pr_Q\{\ell>u\}$ independently of the bridge pose and of both wing masses. For $u\ge9/7$ the tail is also at most $1-(7/9)D$. Combining the two bounds at each threshold gives, under the assumption $D\ge17/500$,
$$
 V\le 3311572709/1250000000=2.6492581672<53/20.
$$
Consequently $D<17/500$. If one component is nonpositive, its whole wing already exceeds this bound, which excludes that sign. When both masses are greater than $1/10$, each positive component must exceed $(1/10-17/500)/6=11/1000$. With two masses greater than $1/25$, the same calculation gives the smaller $1/1000$ bound. The given sign convention can be applied independently to the carried entrance or exit tube whenever the same single-elbow tail is used in its own longitudinal coordinates.

[bridge_volume.py](poses/bridge_volume.py) reproduces the integral using the inherited exact orientation enclosures, a roll denominator of 256, a pitch denominator of 512, the projected diagonal and left endpoints at mesh $10^{-3}$. It rounds the short-fiber fraction upper bound upwards.

```sh
python3 results/orourke-3d-sofa/upper/poses/bridge_volume.py
```

## The stronger inclination bound

At a pose with $|A|,|C|>107/1000$ we obtain **$w_y>7/8$**. The [mass certificate](TWO_ELBOWS.md) supplies $|A|,|C|\ge V-635712367/250000000>0.10715$ in a qualifying pose when $V>53/20$. The preceding short-fiber bound consequently gives $w_x,w_z>0.012$ there. The proof of the stronger tilt combines the two wing centroids with a transverse coordinate that stays constant on each material fiber in the bridge itself.

### A restriction on the mean offset at a mandatory diagonal

At the projected diagonal of the lower elbow, let $c=1/|w_x^{\rm diag}|=1/|w_y^{\rm diag}|$. The [diagonal certificate](TWO_ELBOWS.md#excluding-the-angular-sector-around-the-bisectors) gives $\sqrt2\le c\le29/20$. In the centered material square $Q$ the two covering intervals have length $c$ and affine centers $t_1(v),t_2(v)$. Write $d(v)=t_2(v)-t_1(v)$; its gradient has norm $\sqrt2 c$.

We claim $|d(0)|<13/5$. For another mandatory angle with enlarged interval lengths $a\ge b$, a fiber with $\ell>u\ge c+\min(c,b)$ satisfies
$$
 u-c<|d(v)|<c+a+b-u .
$$
This is the two-interval argument in [the single-elbow proof](POSES.md#3-two-interval-covers-for-the-same-section). The first inequality follows from the span of the two diagonal intervals. For the second, the longer comparison interval must meet both diagonal intervals, and spends at least $(|d|-c)_+$ in the gap. Take the smallest eligible $a+b$. Enlarging $c$ to the upper value in its roll box preserves both the sufficient cutoff and the two outward bounds.

For $|d(0)|\ge13/5$, $d(v)$ has constant sign, since its variation from its square center is at most $c<13/5$. Up to a sign, $|d(v)|$ is distributed as the offset $|d(0)|$ plus two centered uniforms of widths $\sqrt2 c\cos\varphi,\sqrt2 c|\sin\varphi|$ in the reduced roll coordinates. Probability in a band $[l,h]$ is maximal at offset $\max(13/5,(l+h)/2)$ among the allowed offsets by symmetric unimodality. The check uses the diagonal's individual roll boxes and the same comparison-angle set as before. With scale $10^5$ it brackets the widths between twice the lower trigonometric component and $1.41422$ times the outward $c$ times the upper trigonometric component. Replacing each width by the midpoint of these bounds perturbs the scalar sum by at most one quarter of their combined interval widths, up to the explicit integer rounding in `offset_bound`. The band is enlarged by that error before optimizing its offset. For integer widths $a,b>0$ the centered CDF at $z/2$ has denominator $8ab$ and numerator
$$
(z+a+b)_+^2-(z+a-b)_+^2-(z-a+b)_+^2+(z-a-b)_+^2 .
$$
Integration of the minimum of this band probability and the inherited tail, separately for every diagonal roll box, gives $V\le264533779/100000000<53/20$. This establishes the claim.

### How much a wing centroid can move in its material square

For a probability density at most $1/q$ in the unit square, with $0<q\le1$, the maximum distance of its centroid from the square's center is
$$
R(q)=\max\left(\frac{1-q}{2},\frac1{\sqrt2}-\frac23\sqrt q\right)
\quad(0<q\le1/2),\qquad
R(q)=\frac{1-q}{q}R(1-q)\quad(1/2<q<1).
$$
At $q=1$ use zero. This function is nonincreasing since the classes of densities are nested.

To verify the formula, maximize first along an arbitrary unit direction with absolute components $a\ge b$. Fill the $q$ fraction with largest projection. When $q\le b/(2a)$ this cap is triangular and its mean projection is $(a+b)/2-(2/3)\sqrt{2abq}$. Otherwise, for $q\le1/2$, its threshold is $a(1/2-q)$ and the mean is $a(1-q)/2+b^2/(24aq)$. Indeed for the centered square coordinates $U,V$, the conditional integral of $(aU+bV-a(1/2-q))_+$ given $V$ is $(aq+bV)^2/(2a)$ in that range. For the triangular expression, use $p=ab$: the sign of the derivative changes at most once from negative to positive because $\sqrt{p/(1+2p)}$ increases. For the second expression use $r=b/a$: the function is $[(1-q)/2+r^2/(24q)]/\sqrt{1+r^2}$ and the derivative in $r^2$ likewise changes sign only from negative to positive. The derivatives of the two expressions agree at $r=2q$ by substitution. Therefore one of $r=0,1$ maximizes the mean. These two endpoint values are those displayed above. The complementary cap gives the formula for $q>1/2$ because the whole square has centroid zero.

### Comparison between the bridge and diagonal centroids

Write $a=|A|$, $b=|C|$, $\eta=\sqrt{1-\mu^2}$ and $c_* = 29/20$. In the bridge pose each wing has density with respect to world $y$ at most $1/\mu$, the horizontal area of the transported infinite square tube. The height difference between their centroids is consequently at least $4+\mu(a+b)/2$, by filling the portions closest to the two facing boundaries. In material coordinates world height is $\mu s+k\cdot v+\mathrm{constant}$, $|k|=\eta$. Each wing has volume density on $Q$ at most $1/\mu$, since it fits a unit interval of world heights. Its transverse centroid therefore has norm at most $R(\mu a)$ or $R(\mu b)$.

In the diagonal pose the two marked sets must lie in opposite arms, in longitudinal order: the [common-marked-points argument](TWO_ELBOWS.md#common-marked-points-in-the-remaining-k_4-case) applies to every cross-pair, with the sign of the longitudinal coordinate reversed if needed. Indeed every such pair has longitudinal gap exceeding $\sqrt{14}$, positive in the fixed bridge orientation. Write $t_A(v)=t_A(0)+g_A\cdot v$ and $t_C(v)=t_C(0)+g_C\cdot v$ for their respective diagonal interval centers. The change of variables $e=s-t_A(v)$ has unit Jacobian and places $A$ in $Q\times[-c/2,c/2]$. Hence its average residual $e$ is at least $-c/2+a/2$. The other wing's average residual is at most $c/2-b/2$, and $t_C(0)-t_A(0)\le|d(0)|$. Finally, $|g_A|=|g_C|=\sqrt{c^2-1}$ and $|(g_A+g_C)/2|=\sqrt{c^2/2-1}<23/100$, by the diagonal formulas for the two center gradients. Apply Cauchy–Schwarz to the two transverse terms. The result is the following necessary inequality:
$$
4+\mu(a+b)\le \mu(13/5+c_*)+
 \sqrt{2\,[R(\mu a)^2+R(\mu b)^2]\,
       [\eta^2+\mu^2(c_*^2-1)+2\mu\eta(23/100)]}.
\tag{1}
$$
The factor 2 comes from the sum of the two squares $|k+\mu g_A|^2+|k+\mu g_C|^2$. The opposite order of the two sets when the longitudinal axis is reversed does not change the bound.

In the bridge itself all material outside $A$ is in the unit $x$ slab and all material outside $C$ is in the unit $z$ slab. A material line has at most $1/w_x$ or $1/w_z$ length in these respective slabs. Thus one may use $a\ge\max(107/1000,53/20-1/w_x)$ and $b\ge\max(107/1000,53/20-1/w_z)$, replacing the latter expressions by the mass bound near zero. Larger masses increase the left of (1) and decrease its right.

### A transverse strip in the actual bridge

Set $x=w_x>0,z=w_z>0$. The linear coordinate $I=zX-xZ$ of a material point with world coordinates $(X,Y,Z)$ stays constant along each material fiber. Its gradient in $Q$ has norm $\eta=\sqrt{x^2+z^2}$ because $(z,0,-x)$ is perpendicular to the tube axis. The entire fiber segment allowed by $Z\ge0$, $X\le1$ has length at most $(z-I)/(xz)$. Its portion in $0\le X,Z\le1$ also has length at most $(I+x)/(xz)$ when nonempty, using $X\ge0$, $Z\le1$. Outside this central square tube there are only the two wing layers, of total available length at most $2/\mu$. Therefore $\ell>u>2/\mu$ requires
$$
  -x+xz(u-2/\mu)< I < z-xzu .
$$
The normalized width of this band is
$$
h=\sqrt{1+2p}-2\eta p(u-1/\mu),\qquad
p=\frac{xz}{x^2+z^2}=\frac{r}{1+r^2},\quad r=\frac{\min(x,z)}{\max(x,z)}.
\tag{2}
$$
This band can have arbitrary offset. In $7/9\le\mu\le7/8$, $2\eta/\mu>1$, so for $u>2/\mu$ its width decreases with $p$ and therefore with $r$.

The maximum fraction of a unit square in a band of width $h\in[0,1]$ is $\sqrt2h-h^2/2$ up to $h=1/\sqrt2$ and $(1+h^2)/2$ thereafter. For a fixed band normal with absolute components $a\ge b$ the centered band maximizes its area. If $h\le a-b$, the area is $h/a$ and increases with the normal's angle up to the change of regime. Otherwise the area is $1-(a+b-h)^2/(4ab)$. Writing $v=a+b$, its deficit has derivative of the sign of $hv-1$. Optimizing on $1\le v\le\sqrt2$ gives the two formulas.

### Joint verification

`tilt_exclusion` covers $[7/9,7/8]\times[0,1]$ in the $(\mu,r)$ plane by closed boxes of side at most $1/400$. In (1) the checker rounds the left side down and the right side up. It bounds each wing mass from below using the enclosing component ranges obtained from $x=\eta/\sqrt{1+r^2}$, $z=rx$, interchanging the two horizontal names if needed. In each row of fixed $\mu$ range, after (1) ceases to exclude boxes, the checker uses (2) at the current lower $r$ endpoint. The same strip estimate covers all larger $r$ by monotonicity. It combines the resulting probability with the previous single-elbow tail above $2/\mu_{\rm lo}$; below that cutoff it uses the previous tail alone. The integer scale is $10^5$ throughout the band calculation. Square roots used for the centroid and strip enclosures are rounded outwards at the same scale.

The program tests 12,440 centroid boxes. The greatest remaining conditional strip estimate is $3310169909/1250000000=2.6481359272$, strictly below the assumed volume. Thus every qualifying bridge pose has $w_y>7/8$. The angular and sign restrictions leave a high-inclination region compatible with the present inequalities. They do not yet extend $2.65$ to all $K_4$ passages.
