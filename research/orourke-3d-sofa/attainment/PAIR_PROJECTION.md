# Two inward normals and a transverse wall

Use the coordinates $X,y=Y-1,U$ at a switch of unit widths in
either row of a relaxed maximizer, with either transverse coordinate
possibly reversed. Assume the material contains
$$
                     b_0=(0,0,w),\qquad o=(1,0,z).
$$
There is no ordering assumption on $w,z$. Use all active inward
normals at $b_0$ in the [original tests](EDGE_CONE.md), including
both alternatives of each tie and the redundant height at the switch.

**Theorem.** No positive combination of at most
two such normals points along $-e_X$. In particular the
[positive edge mass](EDGE_MASS.md) requires three additional
normals at **each** endpoint. These are independent, with at
least two inner branches and at least one foreign tie at each end.
Indeed, in a dependent triple one can subtract a multiple of
a dependence until a coefficient vanishes, preserving the sum
and nonnegativity. The foreign tie assertion uses the hypotheses
of the edge mass theorem.

The calculation uses the [weak witness theorem](WIDE_GATE.md)
and the [five short box bounds](BOX_LOSS.md). We give the
geometric argument and specify the finite verification below.

## Reduction to two inner branches

Call a normal unconditional when its half-space through $b_0$
contains the material. A combination of unconditional normals is
excluded by testing at $o$. All other normals under consideration
come from inner tests, with an opposite support exactly one unit
away. This includes the redundant $-e_y$, with companion $e_X$
and full slab along $U$. The other height cannot be active because
the span exceeds $2.2$. If just one term of a positive combination
is conditional, evaluate at its opposite support. This gives a
strictly positive value whereas $-X\le0$. Thus two inner branches
are needed. These arguments also apply to combinations with more
than two terms.

Test the two normals on $(1,-1,1/2-w)$ and take one with negative
pairing. By [the single displacement argument](EDGE_CONE.md#proof)
its axial coefficient is positive. Its last coefficient is nonzero
by the weak witness theorem and the case of a nonnegative first
coefficient in [the planar test](THRESHOLD_GATE.md#a-single-displacement).
Reflect $U$ to make the last coefficient positive, carrying $w$
with it. The pairing is unchanged. The selected normal is denoted
by $f$, the other one by $F$. The first is foreign.

Below the linear forms act on increments $(X,y,u)$ with $u=U-w$.
The first gate is
$$
 f\le1,\quad g\le1+e,\quad -\beta_0\le h\le1-\beta_0,
       \qquad f\ge0\quad\text{or}\quad g\ge e,                  \tag{1}
$$
where $f,g,h=f\times g$ form an orthonormal frame,
$0\le\beta_0\le1$ and $e\ge0$. Both upper supports of $f,g$
are attained. By (3) of [the cone argument](EDGE_CONE.md#proof),
$\ell=e+g_U w\ge0$. This use of the earlier covers requires just
the weak outer witnesses, supplied by $o$. There is a gate of the
same kind for $F$, but its other two normals will not be variables.

## Four angles

The projections of $f,F$ on the $y,U$ plane are nonzero and
oppositely directed. Write
$$
\begin{gathered}
 J=cy+su,\quad T=-sy+cu,\quad r=bX+aJ,\\
 f=-aX+bJ,\qquad F=-dX-kJ,\\
 g=p r+tT,\qquad h=t r-pT,\\
 a^2+b^2=d^2+k^2=c^2+s^2=p^2+t^2=1,\qquad b,k,c,s>0 .
\end{gathered}
$$
The signed coefficients $a,d,p,t$ have no further initial sign
restrictions. Put $K=ak+db,\ L=bk-ad$. Then
$$
                    kf+bF=-K X,\qquad K>0.                     \tag{2}
$$
Thus on $F=1$ one needs $f<0$ and $g\ge e$. When $d\ge0$,
the witness of $F=1$ requires $k(c+sw)\ge1$, so $2d^2\le1$.
For $f\ge0$ and $X>0$ one has $F<0$. Consequently this part
of the material lies in a **single unit square tube parallel to
$F$**, using the companion and full slab of the second gate.
The plane $X=0$ is null for volume. This conclusion retains a
restriction from the second gate even though its frame about
the $F$ axis is unspecified.

## Translated intersection

If $E$ is a measurable subset of a bounded convex polytope $Q$
and also lies in such a tube, for every $\tau\ge0$ one has
$$
        |E|\le \tau+|Q\cap(Q-\tau F)| .                         \tag{3}
$$
Indeed on a line parallel to $F$ let $q$ be the length of the
section of $Q$. The section of $E$ has length at most
$\tau+(q-\tau)_+$ inside the projected square of area one.
The last term is the section length of the intersection by
convexity. Integrating it even outside that square proves (3).
This proof covers empty and singleton sections.

In the ambient tube $0\le X,U\le1$, $-1\le y\le4.745$ use the
five upper bounds
$$
     f\le1,\quad F\le1,\quad g\le1+e,\quad
     h\le1-\beta_0,\quad -h\le\beta_0 .                         \tag{4}
$$
The height cutoff follows from the
[diameter bound](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Write $Q$ for this polytope further cut by $f\ge0$.
The other part of the material is bounded using (4) with $f\le0$
and $g\ge e$. Add its upper volume to any of the following bounds
for the positive part.

* Use $|Q|$.
* Use $1/\sqrt{d^2+k^2s^2}$ by the
  [two tube estimate](TUBE_AXES.md#intersection-of-two-tubes).
* Use (3). A point and its translate by $\tau F$ must meet (4)
  and $f\ge0$. In the translated intersection one can drop both
  conditions on $F$ for an upper bound. The abscissa interval is
  $[(d\tau)_+,1+\min(0,d\tau)]$, the third coordinate is at
  least $ks\tau$ and $y\ge-1+kc\tau$. For a retained inequality
  $n\cdot P\le l$ replace $l$ by $l-\tau(n\cdot F)_+$. The
  scalar products with $f,g,h$ are $-L,-Kp,-Kt$, respectively.

The [checker](pair_projection_check.cpp) tries twelve fixed positive
shifts. It also tests the volume in (4) itself and the five
necessary volumes above horizontal levels from the short box
theorem. All the volume exclusions compare upper bounds with
$v=1.9294<V$. In particular no assumption on the shape of
$B\cap\{f=0\}$ is needed.

## Parameter intervals and support points

In the code vectors act on $(X,y,U)$. Put
$$
  w_f=f_U w,\quad w_F=F_U w,\quad
  \beta=\beta_0-h_U w,\qquad \ell=e+g_U w.
$$
Thus the three upper levels are $1+w_f,1+w_F,1+\ell$ and the
slab is $[-\beta,1-\beta]$. The inner levels are $w_f,\ell$.
Use $-1\le\beta\le2$, $0\le\ell\le5$, the latter by the outer
support and the bounding box. The limit on $|h_y|$ and, for
$g_y>0$, on $\min(f_y,g_y)$ is $.519$ by
[axial integration](THRESHOLD_GATE.md#coordinates-of-the-first-calculation).

Use the rational maps for sine and cosine on a quadrant with
half-angle parameter in $[0,1]$, separately for $(|a|,b),(s,c)$,
$(|t|,|p|)$ and $(|d|,k)$. The four sign bits and sixteen closed
subintervals in the second parameter give 256 parts. For
$d\ge0$ end at $.415$ rounded up by $2d^2\le1$. Condition (2)
excludes two negative signs and orders the first and fourth
parameters in the opposite-sign cases. Overlap at zero and at
the closed endpoints is harmless.

The first reductions use the negative pairing of $f$ and the
separate maxima of $f,F,g$ on the bounding box, including
$g_U w\le\ell$. The [affine roofs](ROOF.md) apply to any of
the retained upper bounds. Test the two given points, a point
at each of $U=0,1$, one on $y=-1$ and one at $y\ge1.2$.
It suffices at $o$ to allow its whole $U$ range. Use each
witness to restrict $\beta,\ell$ by the slab and upper level
of $g$, and by the lower level of $g$ when the first branch
necessarily fails. Check the two upper bounds on $f,F$ as well.

At $f=1$ or $F=1$ in increment coordinates put
$(\sigma,j,m_0)=(1,a,b)$ or $(-1,d,k)$ respectively and
$m=m_0c$. The tests in `face` are
$$
\begin{aligned}
 my &=\sigma(1+jX)-m_0 s(U-w),\\
 m_0 r &= X+a\quad(f=1),\qquad
 m_0 r=L X-a\quad(F=1),\\
 m_0 cT &=m_0(U-w)-\sigma s(1+jX).
\end{aligned}
$$
Solve the first equation for interval constraints on $X,U$,
then compute $m$ times the unshifted $g,h$ by these identities.
Restrict them by the slab and upper support, with the compulsory
lower support test on $g$ at $F=1$. The crude lower bound
$g\ge-6$ in unshifted coordinates follows from the box.
Divide only when the interval multiplier misses zero.
Finally in unshifted coordinates
$$
  f_y g-g_y f=-h_U X+h_X U,\qquad
  g_y h=h_y g-f_U X+f_X U.
$$
The first identity bounds
$f_y(1+\ell)-g_y(1+w_f)+h_U X-h_X U$ below by zero at the first
support and above by zero at the $g$ support for $g_y\ge0$.
Use the second identity at the $g$ support for the slab.
Interval tests over the whole transverse square permit different
points for all the individual conditions.

## Integration and rounding

The [shared arithmetic](gate_bounds.hpp) uses integers with unit
$2^{-20}$, flooring lower bounds and taking ceilings for upper
bounds. The square root estimate is corrected by integer comparisons.
For each polytope enclose the section in $y$ by affine upper and
lower planes on the square. For a coefficient of $y$ in $[l,h]$
whose midpoint is nonnegative, take $a=\max(l,1/512)$ in the
upper plane and increase its right side by
$(h-a)_++4.745(a-l)$, using the rounded-up height in the code.
Otherwise reverse the inequality, take $a=\max(-l,1/512)$
and decrease the right side in the lower plane by $a+h$.
Both follow separately for $y\ge0$ and $y\le0$. Transverse
coordinates are nonnegative. In (3) enlarge the transverse
rectangle using the lower endpoints for its origin and upper
endpoints for the far sides, then rescale to the unit square with
outward rounding. Its area is rounded up.

On each square grid cell choose one upper plane and one lower
plane by their values at its center. Each applies on the entire
cell. Multiply their difference by twice the grid count $n$
to obtain $c+xV+uW$ with $V,W$ uniform on $[-1,1]$.
By convexity, the mean positive part is at most its value for
a single uniform increment of radius $r=|x|+|u|$. For $|c|<r$
this last mean is $c_++(r-|c|)^2/(4r)$. For the other cases
it is $c_+$. The helper `part` rounds up four times the mean,
so the divisor of the accumulated sum is $8n^3$.
Early stopping above a budget returns the budget plus one
as a rejection of that sufficient test. Such a result for the
negative part aborts the addition test before its use as a bound.

The bisection weights and choice of grid size affect only the
cost of the computation. Both closed halves are visited.
A surviving terminal box is an error. The
[Lean checks](PairProjection.lean) include the sign, support and
translation identities, the scalar overlap inequality and the
two coefficient replacements.

## Replay

Use the previous [weak witness checks](WIDE_GATE.md#replay)
and [box checks](BOX_LOSS.md#replaying-the-scalar-comparisons).
From this directory run

```sh
clang++ -O3 -std=c++20 -pthread -fsanitize=undefined \
  -fno-sanitize-recover=all pair_projection_check.cpp -o /tmp/pair_projection
/tmp/pair_projection 3
```

The checked run visited 165,355,742 boxes in 256 parts with
maximum depth 71. A second run with two workers and without the
sanitizer gave the same counts and depths separately for every
part. Combining stdout and stderr and sorting the 257 lines with
`LC_ALL=C sort` gives SHA-256
`d4357a50480a1ad39e5595e8103dd61584dca366246e5ac7c6b4a631730b7671`.
The two runs use the same subdivision and bounding code.
