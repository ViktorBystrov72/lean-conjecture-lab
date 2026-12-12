# A section comparison and the upper bound 9/4

**Theorem.** Every compact connected body with a continuous passage
through the [unit corridor](../SOURCES.md#the-question-and-the-corridor)
at clear separation $M\ge6$ has volume less than $9/4$. In particular
the stabilized supremum satisfies $V\le9/4$.

The main observation concerns every sufficiently long longitudinal
section of the body. At some time in a specified part of the first turn,
the two arms must give overlapping closed intervals on that line. At
that same time the outer walls have to enclose **all** the other
sections. This gives a bound on every parallel slice of a superlevel
set of section lengths. It works for disconnected sections and does
not require a monotone motion.

The proof combines this comparison with the geometric inequalities
of [the earlier layer bound](REMOTE_LAYERS.md) and a finite
[integer calculation](poses/remote_exposure.cpp). Equation numbers
(1)–(9) refer to that earlier proof. The [exact series](REMOTE_GRID.md)
and its proof in Lean are independent of this numerical estimate.

## Setup

Suppose $|B|\ge9/4$. Take entrance coordinates $(s,v)$ with $s$ along
the entrance and $v\in Q=[-1/2,1/2]^2$. Let $S_v$ be the compact set
of occupied stations on the line at $v$, $\ell(v)$ its length and
$\sigma(v)$ its span if nonempty. Write $E_t=\{v:\ell(v)>t\}$.
By the layer integral, $|B|=\int_0^\infty |E_t|\,dt$. The sets $E_t$
are measurable by upper semicontinuity of $\ell$.

As before, a compatible slab is any closed unit slab containing the
material. Let $P$ be the maximum absolute station component of its unit
normal. Such a maximum exists. Each section has length at most $1/P$
when $P>0$, hence $P\le4/9<0.445$. Write $k$ for a positive lower bound
on $\sqrt{1-P^2}$.

The [rotation path criterion](REMOTE_NORMALIZATION.md#two-tests-on-rotations)
supplies a finite chain of labeled arcs, merging consecutive arcs of
the same label. Use their support placements. The first arc has the
whole material in the $z$ slab, and the last has it in the $x$ slab.
The [proof of the compulsory angles](REMOTE_LAYERS.md#coordinate-choice-and-compulsory-angles)
applies with the present constants. Indeed
$$
  \frac{\sqrt2}{\sqrt{1-0.445^2}} <
  \frac{2}{\sqrt{1-0.445^2}} < \frac94,\qquad
  \sqrt{1-2P^2}>P .
$$
The first bound excludes the negative diagonal of the transported station
axis. The sign of the sum of its two planar components is preserved
across all junctions by the last inequality. On the first arc the
continuous yaw $\alpha$ of the transported station axis in the $xy$ plane
starts at zero and ends at least at
$\beta=\arccos(P/\sqrt{1-P^2})>\pi/4$. Mark a pose of yaw $\pi/4$ on
this arc and another one in the reversed coordinates of the last arc.

At either mark use (1)–(4) with $c=\sqrt2$, pitch magnitude $p\le P$,
$\kappa=\sqrt{1-p^2}$, $a(v)=d+h\cdot v$, and perpendicular unit
directions $h,\nu$ in the transverse square. The material on a line
in the rescaled station $T=\kappa(s-J(v))$ lies in
$$
[-a,-(a-c)_+]\ \cup\ [(a-c)_+,a].
$$
In particular $\ell\le2c/\kappa$. As in the earlier proof, both arms
are used, a corner point exists by connectedness, and $1<d\le 3c/2$.
Here the second strict bound above rules out $d\le1$. In the additional
slab (3) write $q\ge0$ for the station coefficient, $\lambda=\sqrt{1-q^2}$
and $n$ for the unit transverse direction. We may choose $\nu$ as the
positive quarter turn of $h$ and use $p\ge0$ in the correction
$(qp/\kappa)\nu$. If this reverses the correction, negate all the
corresponding $n$ and offsets in (4) and (6) simultaneously.

## A meeting time for each long section

In this section assume $P\le0.19$ and $kt\ge2.04$. We justify the
pitch restriction below using only the earlier inequalities. Let
$m=kt/2$. For nonempty $E_t$, $1.02\le m<c$. Put
$\alpha_0=\arccos(1/m)$. The inequality
$$
  1-1/1.02^2>0.19^2/(1-0.19^2)
$$
ensures that $\pi/2-\alpha_0<\beta$. Take the first time the yaw reaches
$\pi/2-\alpha_0$ and the last time it was $\alpha_0$ before that.
Between these times it stays inside this closed angle interval.

At any such time write $x=\cos\alpha$, $y=\sin\alpha$ and let
$\kappa_s\ge k$ denote the planar length of the rotated station axis
(the subscript denotes the current pose). Then $x,y>0$,
$x^2+y^2=1$ and $mx,my\le1$. In world coordinates $X,Y$ the line at $v$
has slopes $\kappa_s x,\kappa_s y$ with respect to the station. Denote
by $L(v)$ the station at $Y=0$ and by $R(v)$ the one at $X=1$. The outer
walls enclose $S_v$ in $[L(v),R(v)]$. The inner alternatives $Y\le1$ or
$X\ge0$ imply
$$
 S_v\subseteq [L(v),L(v)+A]\ \cup\ [R(v)-B',R(v)],
 \qquad A=\frac1{\kappa_s y},\quad B'=\frac1{\kappa_s x}. \tag{10}
$$

**Meeting lemma.** For each $v\in E_t$ there is a time in this interval
at which $R(v)-L(v)\le A+B'$.

Otherwise the gap in (10) persists. Its midpoint is continuous, hence
every station of $S_v$ stays on one side of it throughout. All right
stations fit the initial right interval of length at most $m/k=t/2$.
All left stations fit the final left interval with the same bound.
This contradicts $\ell(v)>t$.

Let $R_X,R_Y$ be the two rotation rows, and put
$h_s=-yR_X+xR_Y$. Its station component vanishes. The remaining
two-vector is unit and perpendicular to the transverse projection of
the current full slab normal. Solving the two wall equations gives
$$
 \kappa_s xy\big((R(v)-L(v))-(R(w)-L(w))\big)=h_s\cdot(v-w).
$$
At the time supplied by the lemma for $v$, **every** $w\in E_t$ has
$R(w)-L(w)\ge\sigma(w)>t$. Consequently
$$
 h_s\cdot(v-w)\le x+y-2mxy\le
 \phi(m):=\frac{1-\sqrt{m^2-1}}{m}. \tag{11}
$$
For the second inequality put $U=mx$, $W=my$. Both are in $[0,1]$,
with $U^2+W^2=m^2$. The inequalities
$(1-U^2)(1-W^2)\ge0$ and $(1-U)(1-W)\ge0$ yield
$UW\ge\sqrt{m^2-1}$ and $U+W\le1+UW$.

Now take a fixed unit direction $e$ with $h_s\cdot e\ge1/F>0$ on the
first arc. On each line parallel to $e$, order two points of $E_t$ so
that $v-w$ is a nonnegative multiple of $e$. By (11) their distance
is at most $F\phi(m)$. Fubini gives the area bound
$$
 \boxed{\quad |E_t|\le F\phi(kt/2)\,
              \operatorname{width}_{e^\perp}(E_t).\quad} \tag{12}
$$
A common meeting time for different $v$ is unnecessary. For $kt>2c$
the layer is empty and we extend the right side using $\phi_+$.

## Projection width from another compatible slab

Take $z=(v-w)/2$ for any two points of $E_t$. They need not lie
on one slice here. Use the first mark and assume $\kappa t\ge c$.
For the marked slab, (6) gives
$$
 2|\nu\cdot z|\le b_t:=\kappa+2p(c-\kappa t)\le1 .
$$
The same inequality for any further compatible slab gives
$$
 2|(\lambda n+(qp/\kappa)\nu)\cdot z|
 \le1+(2q/\kappa)(H-\kappa t),\qquad H=c-|h\cdot z|.
$$
Removing the correction by the triangle inequality and using $H\le c$
bounds the width of the projection onto $n$:
$$
 \operatorname{width}_{n}(E_t)\le B_q(t):=
 \frac{1+(q/\kappa)(2c-2\kappa t+p b_t)}{\sqrt{1-q^2}}. \tag{13}
$$
If the right side is negative, the layer is empty. At $kt\ge2.04$,
$2c-2\kappa t+p\le-\kappa$ for $p\le0.19$. Thus the numerator is at
most $1-q\le\sqrt{1-q^2}$ and the unit bound always works. In (12)
we choose $e$ attained by $h_s$ on the arc, so there is a compatible
normal projecting in the direction of $e^\perp$.

The checker uses (13) in three ways.

* When the selected direction in (12) corresponds to a tested normal,
  `Exposure::width` uses (13). Otherwise it uses the unit bound.
* At any level with $\kappa t\ge c$, replacing $b_t$ by 1 gives a bound
  for a projected normal with unknown pitch in $[q_l,q_h]$. For
  $\delta=(2c+p)/\kappa-2t$ the derivative of
  $(1+q\delta)/\sqrt{1-q^2}$ has the sign of $q+\delta$. Its maximum
  on the interval occurs at an endpoint. `stripWidth` takes the larger
  value and constrains the half-difference polygon by
  $2|n\cdot z|$ at most this width.
* For a second additional normal known only up to sign, keep $H$ in
  (6) and apply the triangle inequality before dropping the correction.
  The doubled right side increases by $p(q/\kappa)b$ with $b=1$ on
  high levels and $b=c$ on lower levels, since $2z\in[-1,1]^2$.
  This gives a sign-independent inequality with vector $\lambda n$.
  In the low-level branch $H=d+\sum_i|h_i|(1/2-|z_i|)$ as before.

## Five preliminary exclusions

All ranges in this section are closed covers. The targets of the
calculations are contradictions to $|B|\ge9/4$. They use the
[centered polygon estimate](REMOTE_LAYERS.md#centering-and-comparing-the-two-marks)
from (6), the span strip (7) for $kt\ge2.11$ when $P\le0.30$, and the
additional inequalities indicated below. These preliminary computations
do not use (12). Throughout, a projected ratio is the smaller absolute
transverse component divided by the larger one.

1. **`pitch`.** Use a compatible slab realizing $q=P$. The two ranges
   $[0.30,0.445]$ and $[0.19,0.30]$ with $0\le p\le q$ cover all
   unwanted inclinations. Allow all directions. In the former range
   only apply (6). In the latter also apply (7) using $k$ from the upper
   endpoint of the current $q$ interval. This proves $P<0.19$.

2. **`cross`.** Suppose no compatible projected normal has ratio at
   least $0.60$. Its dominant axis then stays constant on every labeled
   arc for the slab supplied by that label. At junctions the two normals
   are orthogonal in space, so their transverse unit projections have
   absolute inner product at most
   $0.19^2/(1-0.19^2)<(1-0.60^2)/(1+0.60^2)$. The right side is a lower
   bound within the same axis sector. The axis therefore changes at
   every junction, an odd number of times. The two marked span directions
   must also have different dominant axes. In the common transverse
   frame write $h_1\parallel(1,r)$, $h_2\parallel(s,1)$ with positive
   dominant components, $-0.60\le r,s\le0.60$. Interchanging marks and
   coordinates permits $r\le s$. Use (6), (7) for both marked slabs and
   (8) for their actual signed span gradients. The exclusion proves
   existence of a compatible normal of ratio at least $0.60$ somewhere,
   possibly outside the chosen motion.

3. **`offset`.** Suppose there is a compatible projected normal on a
   square diagonal. Use this as the extra slab. Exclude
   $1.85\le d\le 3c/2$ at the first mark. In addition to (6), (7) the
   program may switch to an uncentered estimate on $E_t$ using
   $2a\ge\kappa t$, (4) and (5). The offset $b$ in (3) belongs to
   $[-2,2]$, since one material point gives
   $$
     |b|\le 1/2+(1+0.19^2/k)/\sqrt2+0.19(2c)/k<2
   $$
   with $k=\sqrt{1-0.19^2}$. Thus a diagonal implies $d<1.85$.

4. **`opposite`.** Relative to such a diagonal, taken parallel to
   $(1,1)$, there is no compatible projection parallel to $(1,-0.21)$
   or $(-0.21,1)$. Apply (6) to the marked slab and both additional
   slabs with $d\le1.85$. Both signs of the third normal are tested.
   Use (7) as well as the extra projection width from (13).

5. **`wide-pitch`.** Suppose that, starting from a transverse axis, the
   projected normals include every direction up to an angle
   $\arctan(2.5)$ to one side. They include a diagonal. Put $d\le1.85$,
   again use a slab realizing $q=P$, and exclude $[0.18,0.19]$. On
   high levels add the strips from (13), with unknown pitches in $[0,P]$,
   at slopes $0.4,0.61,0.8,1$ and their reciprocals in that quadrant.
   These directions all belong to the swept interval. This gives
   $P<0.18$ in this case.

## Cover of possible angles

On the **whole first arc**, $h_s$ is a continuous unit vector starting
at a transverse coordinate axis. Use a continuous angle lift from zero.
By reflection its range is $[-u,v]$ with $0\le u\le v$. Each attained
angle supplies a compatible normal rotated a quarter turn from $h_s$.
Measure projected normal angles from the corresponding perpendicular
axis. They have the same angle increments. Write $a(r)=\arctan r$,
$D=\pi/4$. All angle bounds below allow equality at both ends.

In each row, `first` denotes the positive slope magnitude of a normal
used in (6). An extra $r$ requires a second normal on the other side
of the axis at angle $-a(r)$, with the alternative $\pi/2+a(r)$
allowed for rows 8–13. A dash omits that second test. The angle in
the $e$ column determines the axis in (12), and $F$ bounds the
secant of the greatest deviation from it. The word *middle* denotes
$(v-u)/2$, an attained direction. The width factor in (12) is one
in rows 1 and 3–5. In every other row it uses (13) for `first`.

| Row | Range of $v$ | Range of $u$ or joint parameter | First | Extra | $e$ angle | $F$ |
| ---: | --- | --- | ---: | ---: | --- | ---: |
| 1 | $[0,a(0.4)]$ | $[0,v]$ | $[0.6,1]$ | — | $0$ | 1.078 |
| 2 | $[a(0.4),D]$ | $[0,a(0.12)]$ | 0.4 | — | $a(0.4)$ | 1.140 |
| 3 | $[a(0.4),D]$ | $[a(0.12),a(0.26)]$ | 0.4 | 0.12 | middle | 1.153 |
| 4 | $[a(0.4),D]$ | $[a(0.26),a(0.6)]$ | 0.4 | 0.26 | middle | 1.269 |
| 5 | $[a(0.4),D]$ | $[a(0.6),D]$ | 0.4 | 0.6 | middle | 1.414214 |
| 6 | $[D,a(2.5)]$ | $[0,a(0.12)]$ | 0.6 | — | $a(0.6)$ | 1.266 |
| 7 | $[D,a(2.5)]$ | $[a(0.12),a(0.21)]$ | 0.53 | 0.12 | $a(0.53)$ | 1.311 |
| 8 | $\ge a(2.5)$ | $r\in[0,0.025]$ | 1 | — | $D$ | 1.451 |
| 9 | $\ge a(2.5)$ | $r\in[0.025,0.05]$ | 1 | 0.025 | $D$ | 1.491 |
| 10 | $\ge a(2.5)$ | $r\in[0.05,0.08]$ | 1 | 0.05 | $D$ | 1.543 |
| 11 | $\ge a(2.5)$ | $r\in[0.08,0.12]$ | 1 | 0.08 | $D$ | 1.619 |
| 12 | $\ge a(2.5)$ | $r\in[0.12,0.16]$ | 1 | 0.12 | $D$ | 1.706 |
| 13 | $\ge a(2.5)$ | $r\in[0.16,0.21]$ | 1 | 0.16 | $D$ | 1.830 |

Row 1 uses the existence conclusion of `cross`. Rows 2–5 have the
attained angle $a(0.4)$. For rows 3–5 it suffices to bound
$\sec((D+u_{\max})/2)$. For $v\ge D$, `offset` and `opposite` give
$d\le1.85$, $u<a(0.21)$ and $v<\pi/2+a(0.21)$. Indeed the first
crossing of either excluded angle would already contradict `opposite`.
This also rules out extra windings. In rows 6 and 7 check the two
endpoint deviations from $e$ separately.

For the last six rows put $r=\tan(\max(u,v-\pi/2))\in[0,0.21]$.
Then $F$ need only dominate
$\sqrt{2(1+r_{\max}^2)}/(1-r_{\max})$. For a positive lower endpoint
$r_{\min}$, at least one of $-a(r_{\min})$ and $\pi/2+a(r_{\min})$
is attained. These rows also use `wide-pitch` and the six high-level
projection strips around the already tested diagonal.

**Signs and changes of axes.** A signed permutation takes the first
marked span $h$ to a positive multiple of $(1,s)$, $0\le s\le1$.
After that choice the direction of `first` is covered by all four
quarter rotations and both signs of its slope. At slope magnitude one
the four rotations of $(1,1)$ already give every sign. The second
projection has opposite slope sign relative to the same reference axis.
When `first` lies on the diagonal, either adjacent axis can be the
reference, as implemented by `oppositeRay`. In rows 3–5, 7 and 9–13 the
correction is removed for this second normal as explained after (13).
Its orientation modulo $\pi$ therefore suffices. For a sweep the six
undirected lines occur in pairs symmetric across the diagonal, so
the two orientations of the quadrant give the same tests. This accounts
for the reflections used in the angle lift even after fixing $h$.

## Integration and exact rounding

The [polygon calculation](REMOTE_LAYERS.md#integration-and-arithmetic)
uses (9) on each closed level interval. Its affine interpolation also
works for the new projection strips, whose endpoint maximum is convex
and nonincreasing as a function of $t$ for fixed parameters. The extra
cuts with the correction removed have affine bounds on each branch.
No level is represented by a sample value alone.

Above $2.04/k$, use a second integral upper bound on each interval.
On $m>1$ the function $\phi(m)=1/m-\sqrt{1-1/m^2}$ is decreasing and
convex, since the square root term is increasing and concave. Its
positive part remains convex and nonincreasing. For fixed parameters
$B_q$ is affine and nonincreasing, and its positive part has the same
two properties. The product of two nonnegative nonincreasing convex
functions is convex. Indeed one may multiply their chord bounds and
use $(f(a)-f(b))(g(a)-g(b))\ge0$ for the two endpoints. Thus a
trapezoid using outward bounds for the endpoint values of (12) suffices.
The program takes the **smaller of the two integral bounds** on each
interval. Each bound holds uniformly on the entire parameter box.
It is unnecessary to assume that the smaller pointwise function is
convex.

`Mesh` rounds the one-window length $c/\kappa$ upward using the lower
bound for $\kappa$. It also rounds $2.04/k$ and $2.11/k$ upward.
The four integration ranges end at these three thresholds and twice
the one-window length. The earlier span strip (7) starts only at the
third threshold. The first three preliminary tests reuse the previous
integration procedure, omitting the threshold for (12).

All constants use the integer scale $S=10^6$, areas in original
coordinates use the same scale, and integrated bounds have scale $S^2$.
Here are the additional rounding rules.

* `opening` rounds $u=kt$ down and evaluates
  $(2-\sqrt{u^2-4})_+/u$ with the root rounded down and division up.
* In `Exposure::width` the term $c-\kappa t$ is nonpositive. Use an
  upper bound for it, the lower pitch for its multiplier in $b_t$ and
  the upper pitch multiplying the resulting nonnegative bound.
  The full correction is negative, so $q/\kappa$ is rounded down.
  Divide by a lower bound for $\sqrt{1-q^2}$ and cap at one, justified
  by (13). The code checks the signs. For the projection strips the
  numerator stays positive even at the rounded upper integration limit:
  $t<2.89$ and $1+0.19(2\sqrt2-2\cdot2.89)>0$.
* All fixed-point products here are signed 64-bit with arguments
  smaller than $32S$ in absolute value. Polygon coordinates use the
  [earlier checked bounds](REMOTE_LAYERS.md#integration-and-arithmetic)
  and signed 128-bit determinants. Root estimates are corrected by
  integer square comparisons. Both subboxes of every split include
  their common endpoint. The only omitted boxes violate $p\le P$ or
  the ordering of the two crossed marks. A box that cannot be resolved
  aborts the calculation.

## Reproduction and scope of verification

Run from the repository root with C++17 and `__int128_t` support.

```sh
u=results/orourke-3d-sofa/upper
build=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$u/poses/remote_exposure.cpp" -o "$build/remote-exposure"
"$build/remote-exposure"
"$build/remote-exposure" --alternate
```

Use `--part i` to check one zero-based row below. The second run uses
the supporting-line area algorithm in place of clipping, reverses
rounding in the choice of subdivision point, and changes the level
meshes. The two runs share the geometric reduction and interval
inequalities. Each maximum is over accepted leaves, in units of
$10^{-12}$. It records the stopping test of a finite cover.

| Part | Test | First leaves | Largest | Alternate leaves | Largest |
| ---: | --- | ---: | ---: | ---: | ---: |
| 0 | pitch | 142,719 | 2249999924203 | 138,705 | 2249999713212 |
| 1 | cross | 16,628 | 2249999985615 | 16,102 | 2249999731534 |
| 2 | offset | 288,188 | 2249999992825 | 278,990 | 2249999994074 |
| 3 | opposite | 363,527 | 2249999987688 | 356,990 | 2249999996631 |
| 4 | wide-pitch | 87,579 | 2249999980687 | 84,700 | 2249999918983 |
| 5 | case-1 | 45,235 | 2249999984280 | 44,260 | 2249999607707 |
| 6 | case-2 | 3,566 | 2249990535594 | 3,495 | 2249996423435 |
| 7 | case-3 | 20,159 | 2249999992564 | 19,292 | 2249999968931 |
| 8 | case-4 | 19,395 | 2249999555010 | 18,899 | 2249999300343 |
| 9 | case-5 | 11,934 | 2249998393247 | 11,623 | 2249998685434 |
| 10 | case-6 | 5,623 | 2249995691729 | 5,426 | 2249996379386 |
| 11 | case-7 | 6,539 | 2249999326417 | 6,299 | 2249997449056 |
| 12 | case-8 | 25,537 | 2249999715385 | 24,325 | 2249999944876 |
| 13 | case-9 | 126,017 | 2249999975554 | 122,486 | 2249999946826 |
| 14 | case-10 | 181,867 | 2249999983099 | 176,629 | 2249999989735 |
| 15 | case-11 | 263,567 | 2249999998796 | 257,482 | 2249999962111 |
| 16 | case-12 | 184,807 | 2249999997559 | 179,689 | 2249999977732 |
| 17 | case-13 | 140,021 | 2249999938451 | 136,015 | 2249999976127 |

The covers have 1,932,908 and 1,881,407 accepted leaves respectively.
A third full run with `-fsanitize=address,undefined -fno-sanitize-recover=all`
completed without a sanitizer diagnostic and reproduced each of the 18
leaf counts and maxima in the first cover. All maxima are strictly below
$2250000000000$. The preliminary exclusions
force a putative body into the angle cover and the thirteen rows exhaust
it. This proves the theorem.

[RemoteExposure.lean](RemoteExposure.lean) proves the wall algebra,
the meeting lemma, the angle inequality, the comparison with another
line, the Fubini implication (12) from the window data, the projection
correction and the unit width bound. It uses the continuous separator
from [SectionSpan.lean](SectionSpan.lean). The conversion from the
motion to those hypotheses, angle cover, convexity arguments and
finite numerical calculation are separate parts of this proof.
The [rational checks](poses/test_remote_exposure.py) verify the secant
constants, the sign and axis transformations, and the endpoint and chord
bounds on 2,400 rational test intervals. The exhaustive integer covers
above handle the continuous parameter ranges.

```sh
u=results/orourke-3d-sofa/upper
lib=.lake/build/lib/lean
mkdir -p "$lib"
lake env lean -o "$lib/SectionSpan.olean" "$u/SectionSpan.lean"
lake env lean -DwarningAsError=true "$u/RemoteExposure.lean"
python3 "$u/poses/test_remote_layers.py" -v
python3 "$u/poses/test_remote_exposure.py" -v
```
