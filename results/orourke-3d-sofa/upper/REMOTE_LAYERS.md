# A volume bound of 23/10 for distant turns

**Theorem.** A compact connected body passing through the
[unit corridor](../SOURCES.md#the-question-and-the-corridor) with clear
length $M\ge6$ and free final orientation has volume less than $23/10$.
In particular the common supremum $V$ is at most $2.3$.

A [comparison at the meeting times of the two intervals](REMOTE_EXPOSURE.md)
strengthens this bound to $219/100$, using the inequalities developed here.
For [nearby turns](NEARBY.md) two connected parts of the motion give
the $23/10$ bound for all $M\ge3$, including relaxed passages.

This is a computer-assisted inequality. It uses one marked diagonal at
each elbow, the intervening angles of the first turn and an arbitrary
unit slab containing the material. A single two-dimensional integral
handles all of the following cases.

* A slab at the largest possible longitudinal inclination supplies a
  bound on that inclination for every other slab.
* Near a square bisector, the marked diagonal limits how far an entire
  longitudinal section can move toward the middle of a second slab.
* Away from both bisectors the two marked directions must be near different
  axes. Their outer intervals enclose the **same** two occupied ends.

All angular and translation ranges in the proof are closed covers.
[The checker](poses/remote_layers.cpp) uses integer arithmetic. The proof uses the slab cover for $M\ge6$ directly.

## Coordinate choice and compulsory angles

Suppose to the contrary that $|B|\ge 23/10$. Use the entrance coordinates
$(s,v)$ with $s$ along the entrance and $v\in Q=[-1/2,1/2]^2$. For the
compact section $S_v$ write $\ell(v)$ for its length and $\sigma(v)$ for
the distance between its extreme points if nonempty. Put
$E_t=\{v:\ell(v)>t\}$. Then
$$
|B|=\int_0^\infty |E_t|\,dt.
$$
These sets are measurable. For example, boundedness and the closed graph
of the sections give upper semicontinuity of section length by the reverse
Fatou inequality. The sections need not be intervals.

A compatible slab is **any** closed unit slab containing $B$ in material
coordinates. Let $P$ be the largest absolute longitudinal component of
its unit normal. This maximum exists by continuity of width on the sphere.
Each longitudinal section has length at most $1/P$ if $P>0$, so
$P\le10/23<0.435$. Write $k$ for any certified positive lower bound
on $\sqrt{1-P^2}$.

By [the path criterion](REMOTE_NORMALIZATION.md#two-tests-on-rotations)
we may take finitely many consecutive rotation arcs with alternating
labels. The strong diameter bound used there follows from connectedness
and the entrance square. The first arc is in the full $z$ slab and the
last in the full $x$ slab. At a label change the rotation gives width at
most one in both transverse coordinates. Work at the support placements
of those labels.

Write $w=Re_s$ for the transported unit station vector. On a lower arc
$|w_z|\le P$. Also $w_x+w_y$ cannot vanish. If $w_x=-w_y$, then
$|w_x|=|w_y|\ge\sqrt{1-P^2}/\sqrt2$. On a line of this negative slope,
the permitted intervals from the square-width arms both extend to the
same end of the outer interval. Indeed, after orienting the line so $x$
increases and $y$ decreases, both $x\ge0$ and $y\le1$ hold on terminal
rays. Hence the permitted length is at most $\sqrt2/\sqrt{1-P^2}<2.3$,
contradicting the volume. On an upper arc the corresponding nonzero
quantity is $w_y+w_z$, by the coordinate reversal
$(x,y,z)\mapsto(1-z,M+2-y,1-x)$ and $s\mapsto-s$. At a junction,
$|w_y|\ge\sqrt{1-2P^2}>P$, so the two sums have the same sign. At the
entrance the sign is positive and it stays positive through the chain.

Thus the first arc has a continuous projected yaw
$\alpha=\arg(w_x+iw_y)\in(-\pi/4,3\pi/4)$ starting at zero and ending
at least at
$$
\beta=\arccos\!\left(P/\sqrt{1-P^2}\right)>\pi/4 .
$$
Indeed the final $|w_x|$ there is at most $P$. In the reversed upper arc
the projected components are $(w_z,w_y)$. At the actual exit the $x,y$
widths fit and $w_z>0$, so its reverse starting yaw has absolute sine at
most $P/\sqrt{1-P^2}<1/\sqrt2$ and positive cosine. Its final yaw at the
preceding junction is at least $\beta$. Mark one positive diagonal
$\alpha=\pi/4$ on each of these two arcs. No monotonicity is needed.

## The two end intervals and any containing slab

Write $c=\sqrt2$. At a marked pose use the local station $s$, reversed
at the second elbow, and retain the **same** $v$. In local corridor
coordinates the transported direction is
$(\kappa/\sqrt2,\kappa/\sqrt2,p)$ with $p$ signed,
$\kappa=\sqrt{1-p^2}$. On each line set $T=\kappa(s-J(v))$, where $J$
is the midpoint of the outer intervals' extreme bounds $y=0$ and $x=1$.
The world coordinates have the form
$$
 x=1+(T-a)/\sqrt2,\qquad y=(T+a)/\sqrt2,\qquad
 a=d+h\cdot v,\qquad z=p s+\kappa\nu\cdot v+z_0 . \tag{1}
$$
Here $h,\nu$ are perpendicular unit directions in the transverse plane.
Indeed, the difference of the first two rotation rows divided by $\sqrt2$
has zero station component and unit transverse part, with the sign chosen
for $h$ in (1). The two rows are perpendicular to the last row, whose
transverse part is $\kappa\nu$. Their sum has transverse part
$-\sqrt2 p\nu$ by orthogonality of columns. Thus
$\nabla J=(p/\kappa)\nu$.

The occupied $T$ coordinates on any nonempty line lie in
$$
[-a,-g]\cup[g,a],\qquad g=(a-c)_+. \tag{2}
$$
This follows from the outer walls $|T|\le a$ and the disjunction
$T\ge a-c$ or $T\le c-a$. In particular $\ell\le2c/\kappa$.
The whole body meets both arms since either arm alone gives
$\ell\le c/\kappa<2.3$. Connectedness gives a point in the corner cube,
where $a\le c$. Since $\sup_Q|h\cdot v|\le c/2$, this proves
$d\le3c/2$. Also $d>1$ because $d\le1$ would imply
$\ell(v)\le2(1+h\cdot v)/\kappa$ even on empty lines, with integral
$2/\kappa<2.3$.

Consider a further compatible slab with station coefficient $q\ge0$,
$\lambda=\sqrt{1-q^2}$ and transverse direction $n$. In the coordinates
of (1) it becomes
$$
|F\cdot v-b+\gamma T|\le A,\qquad
F=\lambda n+(qp/\kappa)\nu,\quad \gamma=q/\kappa,\quad A=1/2 . \tag{3}
$$
For the marked slab itself multiply its inequality by $\kappa$. One can
use $F=\nu$, $\gamma=|p|$, $A=\kappa/2$ in the **centered** estimates
below, since negating the whole normal there has no effect.

For $v\in E_t$ write $T_-,T_+$ for its outermost occupied stations.
At every level $t$ one has
$$
2a\ge\kappa t,\qquad
T_+\ge\kappa t-a,\quad -T_-\ge\kappa t-a.
$$
If $\kappa t\ge c$ then each of the two halves has length at most $c$,
so both must contribute. The missing open interval has length $2g$.
Consequently $T_+-T_-\ge\kappa t+2g$, and the last two lower bounds can
be raised by $2g$. Applying (3) to both endpoints gives
$$
 |F\cdot v-b|\le A+\gamma(f(a)-\kappa t),\qquad
 f(a)=
 \begin{cases}
 a&\text{at every level},\\
 \min(a,2c-a)=c-|a-c|&\text{also when }\kappa t\ge c.
 \end{cases} \tag{4}
$$
The same formula holds for the marked slab with the rescaled data above,
up to reversing the sign of its offset.

## A span bound from a continuous range of yaws

Only use this step for $P\le3/10$, $kt\ge2.11$. Put $m=kt/2$.
For a nonempty $E_t$, $1.055\le m<\sqrt2$. The angle
$\alpha_0=\arccos(1/m)$ satisfies
$$
\sin\alpha_0\ge\sqrt{1-1/1.055^2}>
1/\sqrt{10}\ge P/\sqrt{1-P^2}.
$$
So the first lower arc supplies **every** yaw from $\alpha_0$ through
$\pi/2-\alpha_0$. At each such yaw rescale one fixed section by $k$,
putting its occupied endpoints at $0,D=k\sigma(v)$. The permitted parts
of $[0,D]$ lie in
$$
[0,\csc\alpha]\cup[D-\sec\alpha,D].
$$
Indeed the outside ends of the actual arm intervals must enclose the
occupied ends, and their lengths after scaling are at most the indicated
ones. The inequality $\csc\alpha+\sec\alpha\le P_0(m)$ on the yaw interval
follows from convexity and the two equal endpoint values, where
$$
P_0(m)=m+\frac m{\sqrt{m^2-1}}.
$$
If $D>P_0(m)$ the open gap between the two intervals persists at all these
angles. Each point remains on one side throughout, by continuity of the
gap midpoint as a function of the angle. It must then lie in the left
interval at the last angle or the right interval at the first. Those two
lengths are both $m$, which would give $k\ell(v)\le 2m=kt$.
Thus $k\sigma(v)\le P_0(m)$ on $E_t$. This argument uses only the first
yaw range even for a section inspected at the reversed second mark.
[Continuous separator lemma](SectionSpan.lean)

Combining the span estimate with $T_+-T_-\ge\kappa t+2g$ gives
$$
\kappa t\le 2a\le 2c+\frac{\kappa t}{2}
\left(\frac1{\sqrt{(kt/2)^2-1}}-1\right). \tag{5}
$$
The upper bound for $a\le c$ follows from $kt\le2c$.

## Centering and comparing the two marks

For two points $v_1,v_2\in E_t$ put $z=(v_1-v_2)/2$.
Any compact polygon enclosing these half-differences has area at least
$|E_t|$ by the [planar comparison](REMOTE_BALL.md#planar-midpoints-and-half-differences).
The proof uses compact subsets of $E_t$ and inner regularity. It does
not require measurability of the half-difference set. All the
half-differences lie in $Q$.
Subtract the two slab coordinates and use (4) to obtain
$$
|F\cdot z|\le A+\gamma(H(z)-\kappa t), \tag{6}
$$
where the following choices are valid:
$$
\begin{aligned}
H(z)&=d+\sum_i|h_i|(1/2-|z_i|) &&\text{at every level},\\
H(z)&=c-|h\cdot z| &&\text{when }\kappa t\ge c.
\end{aligned}
$$
For the first, the midpoint of the two $v$ coordinates has absolute
components at most $1/2-|z_i|$. For the second, the mean of the two
$|a_i-c|$ is at least $|h\cdot z|$. Both are finite lists of linear
inequalities after resolving signs. Dropping the $-|z_i|$ terms gives
a cheaper low-level bound.

From (5), taking the largest possible difference of the $a$ coordinates,
$$
2|h\cdot z|\le c+\frac{\kappa t}{4}
\left(\frac1{\sqrt{(kt/2)^2-1}}-3\right) . \tag{7}
$$
The coefficient in parentheses is negative on $kt\ge2.11$.

Finally, for two marked poses let $D_i(v)=2a_i(v)/\kappa_i$.
Reversing a station coordinate preserves both span and length.
At levels with $\kappa_i t\ge c$ for both $i$ one has
$$
\sigma(v)\le D_i(v)\le \sigma(v)+2c/\kappa_i-t.
$$
The second inequality uses $2g_i\ge2a_i-2c$. Subtract the two bounds
in opposite orders, then take the difference between $v_1$ and $v_2$.
The resulting **additional** centered strip is
$$
2\left|\left(\frac{h_1}{\kappa_1}-\frac{h_2}{\kappa_2}\right)\cdot z\right|
\le c\left(\frac1{\kappa_1}+\frac1{\kappa_2}\right)-t . \tag{8}
$$
Its sign uses the actual span gradients in the common transverse square.
It cannot be inferred just by choosing the acute relative angle of
two unoriented lines.

## Three closed covers

Here are the implications checked by [remote_layers.cpp](poses/remote_layers.cpp).
The number $c$ in the following geometric description is still $\sqrt2$.
For each level we bound the area in the layer integral by one of the
polygons above. Every estimate applies to the same material body.

### 1. The largest pitch is less than 3/20

Take the first marked pose and a compatible slab realizing $q=P$.
In (6) keep both that slab and the marked slab, including their
$|h\cdot z|$ terms. By a signed permutation take
$h=(1,r)/\sqrt{1+r^2}$ for $0\le r\le1$ and write
$\nu=(-h_2,h_1)$. Reversing the choice of $\nu$ changes the sign of the
signed $p$ multiplying it in (3). We may take $p\ge0$ since a sign
change of $p$ is absorbed by $n\mapsto-n$ and $b\mapsto-b$ in the
absolute-value inequalities. The full circle of $n$ is covered by the
four quarter rotations of $(1,s)/\sqrt{1+s^2}$, $-1\le s\le1$.

Test $0.15\le q\le0.435$ and $0\le p\le q$. On $q\ge0.30$ use only
(6), up to the length limit $2c/\kappa$. On $q\le0.30$ also use (7) at
$kt\ge2.11$, taking $k$ from the largest $q$ in the current parameter
box. The first three rows of each replay below exclude this entire range.
Thus from now on we can use $P<0.15$.

### 2. Every compatible projected normal avoids the two bisectors

Call the ratio of a transverse direction its lesser absolute component
divided by its greater one. Suppose any compatible slab has projected
ratio at least $0.97$. Use the first mark as above, now with
$0\le p,q\le0.15$ independently and $|s|\in[0.97,1]$ on the four quarter charts.
Use (6) and (7) with $k$ from $0.15$. In unresolved boxes, we also use
an **uncentered** bound directly on $E_t$.

For this second bound keep $1\le d\le3c/2$ and $-2\le b\le2$ in
(1) and (3). The latter interval suffices since any one material point
gives
$$
|b|\le1/2+(1+0.15^2/\sqrt{1-0.15^2})/\sqrt2+
             0.15\,(2c)/\sqrt{1-0.15^2}<2.
$$
Use $2a\ge\kappa t$, both applicable inequalities of (4) for the
additional slab and the upper bound in (5) where available.
The uncentered estimate holds for all offsets in the current box.
It can succeed on a box even if the centered estimate fails. Conversely
after narrowing $d$ one can return to (6) with the smaller upper endpoint
of $d$. In either case a successful box uses a valid integral bound at
**every** point of that box. This excludes the entire fourth row.

### 3. The two diagonal span directions are near different axes

On each labeled arc the projected unit normal of its slab is continuous.
By step 2 its dominant transverse axis is well defined and constant along
that arc. At a junction the two compatible unit normals are orthogonal
in space. Their transverse unit projections have absolute inner product
at most
$$
0.15^2/(1-0.15^2)=9/391 <
(1-0.97^2)/(1+0.97^2)=591/19409 .
$$
The last number is a lower bound for the absolute dot product within one
axis sector: subtract the product of the minor components from the product
of the major ones. Thus at each change the axis switches. The labels
start lower and end upper, so there are an odd number of changes.
The marked slab directions, and hence their perpendicular span directions,
are near different axes.

After one signed permutation of the common transverse square the actual
signed span directions have the form
$$
 h_1=(1,r)/\sqrt{1+r^2},\qquad h_2=(s,1)/\sqrt{1+s^2},\qquad
 -0.97\le r,s\le0.97 .
$$
Both dominant components can be made positive by independently reflecting
the two coordinates. Swapping the two coordinates and the marks if needed
allows $r\le s$. There is no further restriction on signs. The two pitch
magnitudes range independently from zero to $0.15$. For both marks use
(6) for the marked slab itself, (7) and the additional (8).
The final row of each replay excludes all these pairs. This contradicts
$|B|\ge2.3$ and proves the stated bound.

## Integration and arithmetic

A slice polygon is in doubled coordinates $2z$ or $2v$ in $[-1,1]^2$.
Continuous levels are covered by whole closed intervals. The upper
integration endpoint is twice the rounded-up one-window length at a
mark, or twice the lesser of the two such bounds for a pair. Use the
stronger branch of (4), (6) or (8) only from the rounded-up one-window
length onward, using the larger length in a pair. Begin the span strips
only at the rounded-up $2.11/k$.

Within each piece the normal coefficients have interval enclosures
independent of $t$. For a normal box, use integer midpoints rounded down,
adding the sum of the two largest coordinate errors to the right side.
Every actual right side is bounded above by the chord between the two
outward endpoint bounds. For the affine conditions this follows by
linearity for each parameter choice. In (5) and (7) the nonlinear term
is a positive multiple of $t/\sqrt{(kt/2)^2-1}$. This function is convex
on $kt>2$, since its derivative is $-((kt/2)^2-1)^{-3/2}$. Extending
the upper width by a positive part preserves convexity. All right sides
used are nonincreasing, including the endpoints of the enclosing chords.
Thus the interpolated polygons are nested and their union with the level
coordinate is convex.

There is a useful integration shortcut. On one level interval let $L,M_0$
be outward area bounds for the left and middle polygons of this affine
interpolation, taking $M_0\le L$. The mean area on the interval is at most
$$
\boxed{\quad M_0+\frac{(L-M_0)^2}{2L}\quad} \tag{9}
$$
with value zero if $L=0$. Indeed take two levels symmetric about the
middle, with areas $x,y$. The midpoint slice contains the Minkowski mean
of the two slices. Thus $xy\le M_0^2$ by the [planar product bound](RemotePlaneSum.lean),
also true when a slice is empty. Since $x,y\le L$, the inequality $(L-x)(L-y)\ge0$ gives
$L(x+y)\le L^2+xy\le L^2+M_0^2$. Average over the symmetric pairs.
This proof explains the use of two polygon areas per interval without
any sampled approximation of the integral.

The fixed-point unit is $10^{-6}$ for coefficients, lengths and polygon
areas. Volume sums have unit $10^{-12}$. The constant for $c$ is rounded
up to $1.414214$. Every root is corrected by comparisons of integer
squares. For example, in (7) bound $kt$ below, the inverse square root
above, and the positive factor $\kappa t$ below since the bracket is
negative. In (5) use an upper bound on $\kappa t$ in the nonnegative
correction, replacing that correction by zero past its positive range.
The uniform tests use only one-sided rounding. Grid subdivisions share
their endpoints. Every parameter split includes both closed halves.
In the maximum-pitch cover remove only $p>q$, and in the paired cover
omit only boxes with $r>s$ throughout. Split weights, integration resolution
and the decision to try a second bound affect cost. An unresolved leaf
makes the program fail.

For polygon areas the first version clips the square and remembers each
incoming supporting line. Every intersection is a pair of line equations
with integral coefficients. The second version computes a segment on each
supporting line separately, finding its lower and upper endpoints against
all other lines. It skips repeated copies of an edge. Both sum signed
triangle contributions with outward rounding, dividing by eight for the
determinant formula and the doubled coordinates. The coefficients used in
any active cut have magnitude at most $16\cdot10^6$ by a checked guard.
Homogeneous vertex coordinates and denominators are at most
$2(16\cdot10^6)^2$. The area numerators, including the scale factor, are
then below $6\cdot10^{35}$, within signed 128-bit range. Remaining scalar
products of fixed-point entries use signed 64-bit integers. The run needs
no library solver or external data.

## Reproduction

Run from the repository root with a C++17 compiler supporting
`__int128_t`:

```sh
u=results/orourke-3d-sofa/upper
build=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$u/poses/remote_layers.cpp" -o "$build/remote-layers"
"$build/remote-layers"
"$build/remote-layers" --alternate
```

The alternate partition changes the pitch split and the integration
subdivisions and uses the supporting-line area algorithm. Both columns
report the largest **accepted** leaf bound in units of $10^{-12}$.
Near-threshold leaves reflect the stopping test and need not be close
to the optimum of the underlying continuous relaxation.

| Range | First leaves | Largest | Alternate leaves | Largest |
| --- | ---: | ---: | ---: | ---: |
| $P\in[0.30,0.435]$ | 5,137 | 2299998381625 | 4,920 | 2299993409201 |
| $P\in[0.20,0.30]$ or $[0.225,0.30]$ | 11,747 | 2299988659343 | 5,842 | 2299979211618 |
| $P\in[0.15,0.20]$ or $[0.15,0.225]$ | 45,287 | 2299999805140 | 41,264 | 2299999836997 |
| Projected ratio at least $0.97$ | 1,118,932 | 2299999988875 | 1,278,686 | 2299999959598 |
| Two marked axes | 7,281 | 2299993490838 | 7,134 | 2299999676230 |

All ten integers are strictly below $2300000000000$. This argument
concerns arbitrary ordinary passages. The [integer series](REMOTE_GRID.md)
provides a different upper bound at every scale with matching volumes in
the limit. It is independent of this numerical calculation.

[RemoteLayers.lean](RemoteLayers.lean) checks the missing-middle and
endpoint arithmetic, the high and low centering implications, (7) and
(8) given the scalar section bounds, the rational yaw margins and the
symmetric-pair estimate for (9). The
[arithmetic tests](poses/test_remote_layers.py) compare both area
algorithms with rational pair enumeration and a convex hull on 2,009
examples, check 4,000 inverse-span and direction enclosures, and exercise
the centered masks on occupied sections of rational intervals. These
checks complement the exhaustive parameter covers. In the
[combined export](verify_exposure.py), [RemotePlaneSum](RemotePlaneSum.lean)
proves the half-difference estimate for measurable sets, the product
inequality for compact slices and the symmetric-pair bound with its
midpoint hypothesis. The geometric reductions to those hypotheses,
the integration and the finite covers remain separate from the export.

```sh
u=results/orourke-3d-sofa/upper
lake env lean "$u/RemoteLayers.lean"
python3 "$u/poses/test_remote_layers.py" -v
```
