# Replacing separated longitudes near a fixed contact

Use the hypotheses and coordinates of the [straight vertex
argument](STRAIGHT_VERTEX.md). In particular the stationary contact
is $0$, the opposite contacts are $-N_s=-(s,0,1)/w_0(s)$,
$w_0=\sqrt{1+s^2}$, and the interval of the arc has $|s|<1/2$.
The moving tests are full slabs. The fixed tests are strict at these
contacts and the planar gates at the affected poses are strict.
Use compact intervals $J\subset\operatorname{int}J'$, both interior
to the arc. The compact intervals can first be enlarged slightly.
Write $H$ for the convex hull of the material, $C,D$ for its support
and the support of its reflection in the non-unit chart, and
$\mu$ for the [common projected area](MOVING_SLABS.md).

Put $r=t/h$, where $h>0$ is small, and set
$$
 \Gamma_h(s,r)=\frac{\sqrt{1+s^2+h^2r^2}-w_0(s)}{h^2}
               =\frac{r^2}{\sqrt{1+s^2+h^2r^2}+w_0(s)}.
$$
In this note call $(s,r)$ an upper test if
$$
                     C(s,hr)\le h^2\Gamma_h(s,r).                \tag{1}
$$
Every allowed direction in the interval is an upper test since
$D(s,hr)\ge w_0(s)$. No width bound or actual visit is needed for
the comparison point in the following estimate.

**Theorem.** There are constants $k,K,d_0>0$ such that for
$0<d\le d_0$ the following set of slopes $(s,hr)$ has $\mu$ measure
at most $K h^{10/3}/d$.

* $s\in J$ and $1\le r\le 2$.
* Some upper test $(s',r')\in J'\times[1/2,3]$ satisfies
  $$
              |s'-s|\ge d,\qquad |r'-r|\le k|s'-s|.              \tag{2}
  $$

The natural total area bound on the layer is $O(h^3)$. Thus after
normalization by $h^3$ the estimate tends to zero even for shrinking
$d$ with $h^{1/3}=o(d)$. It controls the whole area law, including
parts concentrated above sets of very small length on the opposite
material surface. The [estimates on typical sections](VERTEX_LATITUDES.md)
use a different exceptional set.

## The cost on the reflected side

Impose all reflected tests
$$
                z+sX+tY\le w_0(s),\quad s\in J',\quad 0\le t\le 3h
                                                                    \tag{3}
$$
on $-H$. The total volume removed is at most $K h^{17/3}$.
To see this, a lost point must approach one of the $N_s$, by
compactness and the singleton faces at the arc. Its coordinate $X$
lies in a slightly larger inner interval of the circular projection.
Use $F_0(X)=\sqrt{1-X^2}$ and the excess
$$
            E(X,u)=\max_{(X,Y,z)\in-H}(z+uY)-F_0(X).
$$
We have $z\le F_0(X)$ there. A violation gives
$z+tY>w_0(s)-sX\ge F_0(X)$, so $Y>0$ and
$$
     3hY<E(X,6h),\qquad F_0(X)<z+3hY\le F_0(X)+E(X,3h).
$$
Use the [section bounds](STRAIGHT_VERTEX.md#a-section-of-the-reflected-hull)
$\sup_X E(X,6h)\le K h^{8/3}$ and $\int E(X,3h)\,dX\le K h^4$.
The bound on the $Y$ length times the integrated vertical thickness
gives (3)'s cost. This prices even the union over all the new tests.

## A planar estimate for almost active planes

Consider a closed convex body with interior in coordinates $(x,y,u)$
and write $u=-F(x,y)$ for its top. The function $F$ is convex on
its projected domain. On a fixed bounded square take the regular
projections with gradient $q=\nabla F$ of norm at most $M$.
For $0<a\le1$ and $\tau>0$, the subset admitting a supporting
minorant of slope $p$ with
$$
        |p-q|\ge a,\qquad 0\le F(x,y)-\text{minorant}(x,y)\le\tau
                                                                    \tag{4}
$$
has area at most $K_M\tau/a^2$, where the constant also depends on
the square. A supporting minorant here may be any affine lower
bound over the whole projection.

Choose one of the four signed coordinate directions in which
$p-q$ has component at least $a/2$. On a line in that direction
truncate the forward derivative of $F$ to $[-M-1,M+1]$. Extend it
by the lower and upper limits of this range before and after the
projected interval, using the upper limit at its far endpoint.
On lines missing the domain use a constant. The function is
nondecreasing. At the regular starting point its value is the
directional derivative. After a step $l=4\tau/a$ it has increased
by at least $a/4$. Indeed this follows from the secant bound using
(4) when the new point is interior, and holds by the extension
otherwise. The line integral of the increment is at most
$2(M+1)l$, by translation of a bounded monotone function. Integrate
in the other coordinate over the square and sum the four bounds.
The sets can also be bounded by the measurable increment tests alone.
This estimate is uniform even when the gradients outside the
selected set are unbounded.

## Changing a family of normals

On a slightly enlarged scaled rectangle the second derivative
$\partial_{ss}\Gamma_h$ is bounded above by a strictly negative
constant. This follows from smooth convergence to $r^2/(2w_0)$,
with $r$ bounded away from zero. All second derivatives are bounded.
Consequently for $q,p$ in the rectangle with
$|p_r-q_r|\le 2k|p_s-q_s|$ and $k$ sufficiently small, we have
$$
 \Gamma_h((1-\lambda)q+\lambda p)
 \ge (1-\lambda)\Gamma_h(q)+\lambda\Gamma_h(p)
       +c\lambda(1-\lambda)(p_s-q_s)^2                         \tag{5}
$$
for $0\le\lambda\le1$. One can apply the second derivative test
along the segment after subtracting the last quadratic term.

Use a grid of closed squares of side $\alpha d$ in $(s,r)$ with
$\alpha>0$ small compared to $k$. For each square meeting the
specified set on the used normals, choose one such point and one
comparison test $p$ from (2). For every $q$ in the concentric
square of five times the side, we have $|p_s-q_s|\ge d/2$ and
$|p_r-q_r|\le2k|p_s-q_s|$. The enlarged squares about chosen
points lie in $J'\times[1/2,3]$ by taking $d_0$ small. Color the
grid by both indices modulo six and work with one color at a time.
The enlarged squares within a color are disjoint.

For now take the intervals sufficiently short that the strict gates
permit transport between any two directions in this working patch.
In each enlarged square move the used slope $q$ to
$(1-\lambda)q+\lambda p$ in scaled coordinates. Use a continuous
cutoff $0\le\lambda\le1/2$ equal to $1/2$ on the concentric triple
square and zero on the outer boundary. Affected rotations follow
this continuous map, retaining their sign and angle in the local
trivialization. Keep the other rotations fixed. At a changed
slope $(s_*,r_*)$ prescribe the two upper and reflected constants
$$
                     h^2\Gamma_h(s_*,r_*),\qquad w_0(s_*).
$$
Their sum gives unit width. One can keep both the original tests
and these prescriptions at the boundary of an enlarged square.
Keep the original fixed tests everywhere. The new upper test holds
on all old material by (1) at the two endpoints and (5). On the
triple square it has slack at least $c_1 h^2 d^2$ everywhere on
the old material. All possible losses on the other side are
covered by (3).

For longer compact intervals one uses a fixed small fraction
$\lambda_0>0$ in place of $1/2$, and cutoffs ranging from zero to
$\lambda_0$. The angular change is uniformly small, by compactness
of the old labeled trace over the working patch and the strict
planar gates. Formula (5) still gives a uniform positive $c_1$.
The marks and other label are unaffected. The horizontal arc
remains in the moving family. All added or removed tests converge
in distance to its planes as $h\to0$, including their support
constants. These facts give a compact connected marked trace for
nearby material satisfying the changed tests, as in the
[moving slab variation](MOVING_SLABS.md#proof-of-the-first-variation).
The [component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
applies uniformly to any sequence of these changes. In particular
one component retains every surviving old point and includes
nearby additions joined to them. The diameter margin and the
strict gates permit use of a fixed small closed neighborhood
of the old material in forming that component.

## Volume gained by the replacement

Rescale the old hull by
$$
                     X=h^2 x,\qquad Y=h y,\qquad z=h^2 u .
$$
The Jacobian in volume is $h^5$ and in projected area it is $h^3$.
A plane with slope $(s,hr)$ acts in the scaled coordinates with
slope $(s,r)$. Consider old upper samples in the selected set
on the original squares of the chosen color. At least half of
this projected area is in a fixed bounded square in $(x,y)$.
Indeed almost surely $Y\ge0$ and the conditional mean satisfies
$\overline Y\le t\le2h$, so at least half has $Y\le4h$. Testing
the two nearby horizontal planes gives $|X|\le KtY$. Also
$0\le C(s,t)\le h^2\Gamma_h(s,r)$, giving $|z|\le K h^2$ there.
These samples are uniformly close to zero, with the fixed tests
strict. They survive the changes, since the reflected tests in
(3) are strict near zero. Their old scaled slopes have bounded norm.

Fix such a regular projection of slope $q$. Every remaining or
inserted upper plane has one of two properties in the scaled chart.
It either has slope at distance at least $a=\alpha d/2$ from $q$,
or has vertical slack at least $c_2 d^2$ throughout the old hull.
Indeed every old source within distance $2a$ lies in the triple
square, where the full cutoff applies. Any other source whose
new slope is within distance $a$ must move by at least $a$.
In this case $\lambda |p-q_{\rm source}|\ge a$ and
$|p_s-(q_{\rm source})_s|\ge d/2$. The cone bound and (5) give
the stated slack after decreasing $c_2$. This also handles new
planes arriving from another square. All moving upper planes
in the cap have positive last coordinate. Reflected planes are
improved by increasing $u$.

For $0<\tau<c_2d^2$ use (4) on the scaled hull, discarding area
at most $K\tau/d^2$. All upper planes of the changed family give
affine minorants of the old depth $F$, by the old support property
and (5). At every projection still under consideration the whole
vertical interval of scaled length $\tau$ above the old surface
is therefore feasible. The fixed tests remain strict there. This
interval joins the old material, and its open part is outside
the old hull. Distinct projections count disjoint intervals.

Let $m$ be the original $\mu$ mass of the selected set on this
color's squares. The gain is at least
$$
              h^5\tau\left(\frac{m}{2h^3}-K\frac{\tau}{d^2}\right).
$$
It cannot exceed $K h^{17/3}$ by (3) and maximality in the relaxed
problem. Thus
$$
                \frac{m}{h^3}\le K\left(\frac{\tau}{d^2}
                                      +\frac{h^{2/3}}{\tau}\right).
$$
For $d\ge h^{1/3}$ take $\tau=c_3d h^{1/3}$ with $0<c_3<c_2$.
For smaller $d$ use the original area bound. Summing over the
fixed number of colors proves the theorem.

## Limits at a sequence of scales

Let $h\downarrow0$ along a sequence on which the rescaled measures
$h^{-3}\mu(d s,d(hr))$ on $J\times[1,2]$ converge weakly.
Here the notation means pushforward by $(s,t)\mapsto(s,t/h)$
followed by restriction and multiplication. Take a Hausdorff
limit of the compact sets of upper tests in $J'\times[1/2,3]$
when nonempty. The support of the measure limit is contained
in this set limit, and for any support point $(s,r)$ and **any**
point $(s',r')$ of the set limit,
$$
                          k|s'-s|\le |r'-r| .                    \tag{6}
$$
Indeed failure persists on a neighborhood of the support point
with a fixed $d>0$ and comparison points from the approximating
sets. Its normalized mass tends to zero by the theorem, a
contradiction by weak convergence. In particular the support
lies on a single Lipschitz graph $s=s(r)$ on its projection.
No assertion that the projection contains an interval is needed.

The result permits a zero measure limit. It does not exclude
influence from outside the arc, or prove a continuous passage.

[VertexReplacement.lean](VertexReplacement.lean) checks scalar
steps in the loss, interpolation, increment and area estimates.
The geometric and measure arguments are written proofs.
