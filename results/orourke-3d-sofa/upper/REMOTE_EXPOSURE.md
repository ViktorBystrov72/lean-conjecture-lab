# A section comparison and the upper bound 219/100

**Theorem.** Every compact connected body with a continuous passage
through the [unit corridor](../SOURCES.md#the-question-and-the-corridor)
at clear separation $M\ge6$ has volume less than $219/100$. In particular
the stabilized supremum satisfies $V\le219/100$.

The [diameter and transfer theorem](REMOTE_SEPARATION.md) extends this
bound to $M\ge16/3$. The section proof below uses the original distant
model at $M\ge6$. Its rotation arcs are justified in that model.

The main observation concerns every sufficiently long longitudinal
section of the body. At some time in a specified part of the first turn,
the two arms must give overlapping closed intervals on that line. At
that same time the outer walls have to enclose **all** the other
sections. We bound the lengths of parallel slices of a superlevel
set and the overlap of each slice with the projection of earlier ones.
The sections may be disconnected and the motion need not be monotone.

The proof combines this comparison with the geometric inequalities
of [the earlier layer bound](REMOTE_LAYERS.md) and a finite
[integer calculation](poses/remote_exposure.cpp). Equation numbers
(1)–(9) refer to that earlier proof. The [exact series](REMOTE_GRID.md)
and its proof in Lean are independent of this numerical estimate.

## Setup

Suppose $|B|\ge219/100$. Take entrance coordinates $(s,v)$ with $s$ along
the entrance and $v\in Q=[-1/2,1/2]^2$. Let $S_v$ be the compact set
of occupied stations on the line at $v$, $\ell(v)$ its length and
$\sigma(v)$ its span if nonempty. Write $E_t=\{v:\ell(v)>t\}$.
By the layer integral, $|B|=\int_0^\infty |E_t|\,dt$. The sets $E_t$
are measurable by upper semicontinuity of $\ell$.

As before, a compatible slab is any closed unit slab containing the
material. Let $P$ be the maximum absolute station component of its unit
normal. Such a maximum exists. Each section has length at most $1/P$
when $P>0$, hence $P\le100/219<0.46$. Write $k$ for a positive lower bound
on $\sqrt{1-P^2}$.

The [rotation path criterion](REMOTE_NORMALIZATION.md#two-tests-on-rotations)
supplies a finite chain of labeled arcs, merging consecutive arcs of
the same label. Use their support placements. The first arc has the
whole material in the $z$ slab, and the last has it in the $x$ slab.
The [proof of the compulsory angles](REMOTE_LAYERS.md#coordinate-choice-and-compulsory-angles)
applies with the present constants. Indeed
$$
  \frac{\sqrt2}{\sqrt{1-0.46^2}} <
  \frac{219}{100},\qquad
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
are used, a corner point exists by connectedness, and $d\le 3c/2$.
More precisely the corner gives $d\le c+(|h_1|+|h_2|)/2$.
In the additional slab (3) write $q\ge0$ for the station coefficient, $\lambda=\sqrt{1-q^2}$
and $n$ for the unit transverse direction. We may choose $\nu$ as the
positive quarter turn of $h$ and use $p\ge0$ in the correction
$(qp/\kappa)\nu$. If this reverses the correction, negate all the
corresponding $n$ and offsets in (4) and (6) simultaneously.

## A meeting time for each long section

In this section assume $P\le0.24$. The first exclusion below
establishes this restriction using (6) and (7). Use a lower bound $0<k\le\sqrt{1-P^2}$
and levels satisfying $(2k^2-1)t^2>4$. For nonempty $E_t$, put
$m=kt/2$. Then $1<m<c$, and for $\alpha_0=\arccos(1/m)$ we have
$$
 \sin^2\alpha_0=1-\frac1{m^2}>
 \frac{1-k^2}{k^2}\ge \frac{P^2}{1-P^2}.
$$
Hence $\pi/2-\alpha_0<\beta$. Take the first time the yaw reaches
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
 h_s\cdot(v-w)< x+y-2mxy\le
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
If the right side is negative, the layer is empty. At $kt\ge2$,
$2c-2\kappa t+p\le-\kappa/2$ for $p\le0.24$. Thus the numerator is at
most $1-q/2\le\sqrt{1-q^2}$ for $q\le0.24$ and the unit bound always
works. In (12) we choose $e$ attained by $h_s$ on the arc, so there is a compatible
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

## Truncating chords of the polygon

Here is a way to use the meeting times even where (12) exceeds the
area bound from the slabs. Work at one level and write $E=E_t$.
Let $K$ be a compact convex polygon containing every $(v-w)/2$ with
$v,w\in E$. Equations (6), (7) and (13) give such polygons. Suppose
each slice of $E$ parallel to $e$ has diameter at most $L\ge0$, as in (11) with
$L=F\phi(m)$. Write
$J(K,L)=(K-Le/2)\cap(K+Le/2)$. Then

$$
 \boxed{\quad |E| \le |K|-|J(K,L)|. \quad}                    \tag{14}
$$

Take the first coordinate along $e$ and the second perpendicular to it.
For nonempty $E$, translate $E$ so the second-coordinate projection of
$H=\overline{\operatorname{conv}} E$ is centered at zero. The
half-differences of $H$ still belong to $K$ by closedness and convexity,
first in one argument and then in the other. At heights $y,-y$ the two
horizontal slices of $H$ are either both empty or both closed intervals,
say $[a,b]$ and $[c,d]$. In the latter case the slice $K_y$ contains
$[(a-d)/2,(b-c)/2]$. Thus

$$
 \frac{|E_y|+|E_{-y}|}{2}
 \le \min\{L, |K_y|\}.
$$

Integrate in $y$. The slice of $J(K,L)$ has length $(|K_y|-L)_+$,
which proves (14), including the case of empty $E$. This argument
takes the convex hull only for the interval comparison. The diameter
bound is used on the original slices, which may have gaps.

For the integral over levels, define a compact set
$$
 D(K,L)=\{(u,y): |2u|\le L,\ \exists x,\ (x-u,y),(x+u,y)\in K\}.
$$
Its slices are centered intervals of lengths $\min\{L,|K_y|\}$,
so $|D(K,L)|=|K|-|J(K,L)|$. Compactness follows by projecting pairs
of points of $K$ at equal heights whose horizontal distance is at most
$L$. This set grows under either enlargement of $K$ or increase of
$L$. It also preserves the midpoint inclusion used in (9). For two
levels take witnesses $x_1,x_2$ and average them. Both endpoint
conditions then hold for the middle polygon, and the length condition
holds if the middle limit is at least the average of the two limits.
This works with any fixed direction $e$ on the interval.

## Accumulating the projection from one side

The strict comparison in (11) holds for every other point, including
points off the line used in (12). Here is a second way to use this fact.
Take $kt\ge2.11$ in the meeting range. Orient $e$ so the entire arc of
$h_s$ is within $\theta=\arccos(1/F)<\pi/2$ of $e$. In the basis
$h,\nu$ of the first mark translate $E=E_t$ into
$[0,W]\times[0,B]$, using (7) and (6) with
$$
 W=c+\frac{\kappa t}4\left(\frac1{\sqrt{m^2-1}}-3\right),
 \qquad B=b_t,\qquad d_0=\phi(m),\quad D=(W-d_0)_+ .
$$
If a width is negative the layer is empty. In this argument $d_0$
is a horizontal distance, unrelated to the offset $d$ in (1).

For $(x,y)\in E$ write the direction at its meeting as
$h_s=u h+v\nu$. At **every** point $(x',y')\in E$ with $x'\le x-d_0$,
$$
 v(y-y') < d_0-u(x-x') \le d_0(1-u)+(-u)_+D .
$$
For $v>0$ this puts $y$ near or below the lower end of the earlier
projection, for $v<0$ near or above its upper end. If $v=0$ we have
$u=1$ since the angular range of the arc is shorter than $\pi$.
In that case there cannot be any such earlier point. For a nonzero
deviation of magnitude $\gamma$ from $h$ the margin after division by
$|v|$ is
$$
 d_0\tan(\gamma/2)+D(-\cot\gamma)_+ .
$$

Put $\delta=\angle(h,e)\in[0,\theta]$. On the two sides of $h$ the
maximum deviations are bounded by $\theta+\delta,\theta-\delta$,
in some order. Use these bounds in the margin, which increases on
$[0,\pi)$ with value zero at zero. Write $T=\sqrt{F^2-1}$,
$c_0=\cos\delta$, $s_0=\sin\delta$. The two margins sum to at most
$Gd_0+HD$, where
$$
 G=\frac{2T}{1+Fc_0},\qquad
 H=\frac{(Ts_0-c_0)_+}{s_0+Tc_0}.
$$
Indeed the two half-angle tangents sum to
$2\sin\theta/(\cos\theta+\cos\delta)$, and only $\theta+\delta$
can exceed $\pi/2$. All the factors $F$ used here are strictly above one.

To integrate this assertion first take any compact subset of $E$.
Let $Y(x)$ be the length of the interval hull of the ordinates seen
up through abscissa $x$, zero if none were seen. For its vertical
section at $x$ the portion inside the earlier interval at $x-d_0$
is contained in the two end pieces just bounded. The remaining length
is at most $Y(x)-Y(x-d_0)$ by nesting. The earlier interval is empty
for $x<d_0$. Integrate from $0$ to $W$. The difference of lengths
integrates to at most $d_0B$ by translation, while the end pieces
contribute on an interval of length at most $D$. Taking the supremum
over compact subsets proves
$$
 \boxed{\quad |E_t|\le d_0 B + D (Gd_0+HD).\quad} \tag{15}
$$
There is no need for a measurable selection of times. For $m\ge c$
the layer is empty, and we continue (15) by zero.

## Three preliminary exclusions

Use closed covers throughout. The calculations aim at a contradiction
to $|B|\ge219/100$. They use the [centered polygon estimate](REMOTE_LAYERS.md#centering-and-comparing-the-two-marks)
from (6), the span strip (7) for $kt\ge2.11$ when $P\le0.30$, and
the additional inequalities indicated below. A projected ratio is
the smaller absolute transverse component divided by the larger one.

On the **whole first arc**, $h_s$ is a continuous unit vector starting
at a transverse coordinate axis. Use a continuous angle lift from zero.
By reflection its range is $[-u,v]$ with $0\le u\le v$. Each attained
angle supplies a compatible normal rotated a quarter turn from $h_s$.
Measure projected normal angles from the corresponding perpendicular
axis. They have the same angle increments. Write $a(r)=\arctan r$,
$D_0=\pi/4$.

1. **`pitch`.** Use a compatible slab realizing $q=P$. Test
   $[0.30,0.46]$ and $[0.24,0.30]$ with $0\le p\le q$ and all directions.
   In the former range (6) suffices. In the latter also apply (7)
   using $k$ from the upper endpoint of the current $q$ interval.
   This proves $P<0.24$ without using the meeting comparison.

2. **`cross`.** Assume $v\le a(0.36)$ and suppose no compatible projected
   normal has ratio at least $0.90$. Its dominant axis then stays
   constant on each labeled arc for the slab supplied by that label.
   At junctions the two normals are orthogonal in space, so their
   transverse unit projections have absolute inner product at most
   $0.24^2/(1-0.24^2)<(1-0.90^2)/(1+0.90^2)$. The right side is a lower
   bound within the same axis sector. Thus axes change at every
   junction, an odd number of times. The two marked span directions
   have different dominant axes. Reflect coordinates to make both
   dominant components positive and write $h_1\parallel(1,r)$,
   $h_2\parallel(s,1)$ with $|r|\le0.36$, $|s|\le0.90$. Use (6), (7)
   for both marked slabs and (8) for their actual signed span gradients.
   Also use (12), (14), (15) with horizontal $e$ and $F=1.063$
   since the first arc lies within $a(0.36)$ of that axis.
   Start the high-level bounds at the larger of the two one-window
   thresholds. Twice that larger bound is a safe integration endpoint.
   This proves that **for this range of $v$** a compatible normal of
   ratio at least $0.90$ exists, possibly outside the motion.

3. **`opposite`.** Suppose $v\ge D_0$.
   Exclude either $u\ge a(0.54)$ or $v\ge\pi/2+a(0.54)$.
   Relative to the diagonal $(1,1)$ the arc then supplies an
   additional projected normal parallel to $(1,-0.54)$ or
   $(-0.54,1)$, respectively. Apply (6) to the marked slab,
   the diagonal and this normal, testing both relative signs.
   Use (7), (13) and three more projection strips of type (13).
   In the first case the arc passes through the slopes $0.30,0.57,0.8$
   on its way between zero and $D_0$. In the second it passes
   through their reciprocals between $D_0$ and $\pi/2$. These
   exclusions concern the arc, with its intermediate directions.

## Cover of possible angles

The first column of slopes gives a compatible projected normal for
(6). An extra slope $s$ requires a second normal on the other side of
the axis at angle $-a(s)$, with the alternative $\pi/2+a(s)$ allowed
in rows 11–19. The angle for $e$ determines the slicing axis in (12)
and (14). The factor $F$ bounds the secant of the greatest deviation
from it. Each such axis is attained. The last column splits the
pitch interval for the computation. All endpoints are included.

| Row | Range of $v$ | Range of $u$ or $r$ | First | Extra | Angle for $e$ | $F$ | Pivot |
| ---: | --- | --- | ---: | ---: | --- | ---: | ---: |
| 1 | $[0,a(0.36)]$ | $[0,v]$ | $[0.90,1]$ | — | $0$ | 1.063 | 0.111 |
| 2 | $[a(0.36),a(0.4)]$ | $[0,a(0.12)]$ | 0.36 | — | $a(0.131)$ | 1.033 | 0.085 |
| 3 | $[a(0.36),a(0.4)]$ | $[a(0.12),v]$ | 0.36 | 0.12 | $0$ | 1.078 | 0.108 |
| 4 | $[a(0.4),a(0.55)]$ | $[0,a(0.12)]$ | 0.4 | — | $a(0.194)$ | 1.051 | 0.096 |
| 5 | $[a(0.55),D_0]$ | $[0,a(0.12)]$ | 0.55 | — | $a(0.346)$ | 1.112 | 0.106 |
| 6 | $[a(0.4),D_0]$ | $[a(0.12),a(0.26)]$ | 0.4 | 0.12 | $a(0.2719)$ | 1.153 | 0.121 |
| 7 | $[a(0.4),D_0]$ | $[a(0.26),a(0.6)]$ | 0.4 | 0.26 | $a(0.1231)$ | 1.269 | 0.125 |
| 8 | $[a(0.4),D_0]$ | $[a(0.6),D_0]$ | 0.4 | 0.6 | $0$ | 1.414214 | 0.125 |
| 9 | $[D_0,a(2.5)]$ | $[0,a(0.12)]$ | 0.6 | — | $a(0.6)$ | 1.266 | 0.122 |
| 10 | $[D_0,a(2.5)]$ | $[a(0.12),a(0.54)]$ | 0.6 | 0.12 | $a(0.363)$ | 1.504 | 0.132 |
| 11 | $\ge a(2.5)$ | $r\in[0,0.02]$ | 1 | — | $D_0$ | 1.444 | 0.125 |
| 12 | $\ge a(2.5)$ | $r\in[0.02,0.05]$ | 1 | 0.02 | $D_0$ | 1.491 | 0.131 |
| 13 | $\ge a(2.5)$ | $r\in[0.05,0.09]$ | 1 | 0.05 | $D_0$ | 1.561 | 0.135 |
| 14 | $\ge a(2.5)$ | $r\in[0.09,0.14]$ | 1 | 0.09 | $D_0$ | 1.661 | 0.138 |
| 15 | $\ge a(2.5)$ | $r\in[0.14,0.20]$ | 1 | 0.14 | $D_0$ | 1.803 | 0.141 |
| 16 | $\ge a(2.5)$ | $r\in[0.20,0.275]$ | 1 | 0.20 | $D_0$ | 2.024 | 0.140 |
| 17 | $\ge a(2.5)$ | $r\in[0.275,0.36]$ | 1 | 0.275 | $D_0$ | 2.349 | 0.142 |
| 18 | $\ge a(2.5)$ | $r\in[0.36,0.45]$ | 1 | 0.36 | $D_0$ | 2.820 | 0.147 |
| 19 | $\ge a(2.5)$ | $r\in[0.45,0.54]$ | 1 | 0.45 | $D_0$ | 3.494 | 0.150 |

Row 1 uses the existence conclusion of `cross`. The first mark lies
within $a(0.36)$ of the initial axis, hence its ratio is at most $0.36$.
The normal from `cross` need not determine $e$. In rows 2–10 all angles
from zero to the listed first slope angle are attained. The secants
can be checked at both extreme deviations by the identity
$$
 \sec^2(a(p)+a(q))=\frac{(1+p^2)(1+q^2)}{(1-pq)^2},\qquad pq<1.
$$

For $v\ge D_0$, `opposite` gives $u<a(0.54)$ and $v<\pi/2+a(0.54)$. This rules out extra windings.
For the last nine rows put $r=\tan(\max(u,v-\pi/2))\in[0,0.54]$.
Here $F$ need only dominate $\sqrt{2(1+r_{\max}^2)}/(1-r_{\max})$.
At least one of $-a(r_{\min})$ and $\pi/2+a(r_{\min})$ is attained
for each positive lower endpoint $r_{\min}$. The swept interval also
contains the six slopes $0.4,0.61,0.8$ and their reciprocals, used
as projection strips (13). Rows 9 and 10 use the additional diagonal
projection. In (12) the projection bound uses the first slab pitch
in row 9 and rows 11–19. All other rows can use one.

**Orientation.** A signed permutation puts the first marked span $h$ along
$(1,s)$, $0\le s\le1$. In row 1 the initial axis is now horizontal
up to sign and $s\le0.36$. In other rows describe all compulsory rays
relative to the reference axis of the first projection. Its positive
and negative slopes account for both reflections. In rows 9 and 10
the additional diagonal is on the **same** side as the first slope.
When the first direction is diagonal, the four quarter rotations
of $(1,1)$ cover both diagonal lines with both signs. Either adjacent
axis can serve as reference. Reflecting across the diagonal exchanges
the two alternatives for the extra ray and permutes the six projection
strips. In all cases the marked direction lies in the arc, so
$|e\cdot h|\ge 1/F$ is necessary. Discard a parameter box if its
outward bound violates this condition.

**Pitch ranges.** In each row let $p_*$ be the pivot. The first
two coordinates of a box are the marked ratio and pitch magnitude.
The other four have these meanings, with unused coordinates fixed at zero.

* For $0\le P\le p_*$ use $k$ from $p_*$. Test the first slab
  with pitch and slope in slots 2 and 3 (numbered from zero), all
  four rotations and the indicated reflections. Slot 4 is the extra
  pitch. Slot 5 in rows 9–10 is the pitch on the diagonal and in rows
  11–19 that of the reciprocal of $0.4$. All pitch slots range from
  zero to $p_*$. Only the first slab needs a directed normal.
* For $p_*\le P\le0.24$ use a directed normal realizing $P$ in
  slots 2 and 3, allowing every slope in $[-1,1]$ in each of four
  quarter rotations. Use $k$ from the upper bound on $P$ in the
  current box. Slot 4 still holds the extra pitch. Slot 5 is the
  pitch of the required first slab. Its orientation is independent
  of the maximum, with two quarter rotations modulo $\pi$ and the
  same reflections as before, including both signs in row 1.
  All three other pitches lie between zero and $P$. The extra
  projection strips in rows 9–19 are retained.

The pitch tests use (6) for the mark and all the indicated slabs,
with the sign-independent version for undirected rays. For $kt\ge2.11$
also use (7). The meeting inequalities apply above the threshold
specified below.

## Enclosing a range of pitches

Here is the interval version of (6) used after the pitch exclusion. Write $Z=2z$, $N=n\cdot Z$, $U=p\nu\cdot Z$,
$R=2(H(z)-\kappa t)$. Divide by $\lambda$ to get
$$
 |N+\rho U|\le A+\rho R,\qquad
 \rho=q/(\kappa\lambda),\qquad A=1/\lambda .
$$
In a parameter box let $q_l,q_h$ be the pitch endpoints, with
$\lambda_l=\sqrt{1-q_l^2},\lambda_h=\sqrt{1-q_h^2}$.
Let $[\rho_l,\rho_h]$ enclose $\rho$ by interval arithmetic.

On high levels use $g=\rho_l$, $|U|\le p$, $R\le 2c-2\kappa t$.
Since $\lambda\lambda_l+q q_l\le1$ and
$\kappa g\le q_l/\lambda_l$,
$$
 A=\lambda+q(q/\lambda)
 \le 1/\lambda_l+q(\rho-g).
$$
The triangle inequality gives
$$
 |N+gU|\le 1/\lambda_l + gR+
       (\rho_h-\rho_l)(2c-2\kappa t+p+q_h)_+.                 \tag{16}
$$
On low levels first replace $d$ in (6) by the permitted upper bound,
$\min(3c/2,c+(|h_1|+|h_2|)/2)$ rounded up. Then $R\ge2(d-\kappa t)\ge pc$
over the low block, a condition also checked in the code. Use
$g=\rho_h$ and $|U|\le pc$. Changing the coefficient on the left
costs at most $(g-\rho)pc$, hence
$$
 |N+gU|\le 1/\lambda_h+gR .
$$
For either choice of the sign of $n$, we can remove $gU$ from the
left by adding $gp$ on high levels or $gpc$ on low levels to the
right. This is the undirected version. For the marked slab itself
use $N=\nu\cdot Z$, $U=0$, $A=\kappa$ and $\rho=p$, with no
$q_h$ term in the error. The code resolves the absolute values in
$H$ as in (6). For coarse boxes we may drop the $-|z_i|$ terms on
low levels. These choices give the inequalities in `Control`.
The pitch exclusion uses the earlier unnormalized slabs. On mixed
pairs of levels we use the [signed cuts (P)](REMOTE_LAYER_PAIR.md#a-signed-inequality)
directly, with no division by $\lambda$.

## Integration and exact rounding

The [polygon calculation](REMOTE_LAYERS.md#integration-and-arithmetic)
uses (9) on each closed level interval. Its affine interpolation also
works for the new projection strips, whose endpoint maximum is convex
and nonincreasing as a function of $t$ for fixed parameters. The
positive part in (16) is convex and nonincreasing, too.
No level is represented by a sample value alone.

On the meeting range use (14) with $L=F\phi_+(kt/2)$.
On $m>1$ the function $\phi(m)=1/m-\sqrt{1-1/m^2}$ is decreasing and
convex, since the square root term is increasing and concave. Its
positive part remains convex and nonincreasing. Thus the affine chord
between outward bounds for the two length limits encloses all the
limits in between. Use (9) with the areas of $D(K,L)$ at the left
endpoint and the midpoint. The interpolated sets are nested and satisfy
the required midpoint inclusion by the witness argument above.

We retain a second integral bound from (12). For fixed parameters
$B_q$ is affine and nonincreasing, so its positive part is convex
and nonincreasing. The product of two nonnegative nonincreasing convex
functions is convex. Indeed one may multiply their chord bounds and
use $(f(a)-f(b))(g(a)-g(b))\ge0$ for the two endpoints. Thus a
trapezoid using outward bounds for the endpoint values of (12) suffices.

For (15) a separate curvature check is needed. Write $r=\sqrt{m^2-1}$
and $a=\kappa/k\ge1$, so $W=c+a(m/r-3m)/2$. For $1<m\le c$,
$$
 W''(m)=\frac{3am}{2r^5},\qquad
 \phi''(m)=\frac{2(1+1/r)}{m^3}+\frac1{mr^3}.
$$
The first is at least the second. After clearing denominators and
replacing $a$ by one this follows from
$3(1-r^4)+4r^2(1-r^3)\ge0$. At $m=c$, $W-\phi\le0$ and
$W'-\phi'=1-2a\le0$. Thus $(W-\phi)_+$ is convex and nonincreasing
through $c$ and continues by zero. Equivalently compose the difference
with $\min(m,c)$ and take its positive part. The same extension works
for $\phi$. The positive part of $b_t$ is convex and nonincreasing.
Applying the product observation to all three terms of (15) proves
that its trapezoid is valid, even across the final nonempty level.

Take the **minimum of integral bounds** on each interval. Each bound
covers the whole interval and the whole parameter box independently.
This avoids assuming convexity of a pointwise minimum.

`Mesh` rounds the one-window length $c/\kappa$ up using the lower
bound on $\kappa$. Write $S=10^6$ and $K=Sk$ for the downward
rounded projection used in the program. The second threshold is
$$
 t_y=\frac1S\left(
 \left\lfloor\frac{2S^2}{\lfloor\sqrt{2K^2-S^2}\rfloor}\right\rfloor+1
 \right).
$$
It satisfies $(2k^2-1)t_y^2>4$. The third threshold is $2.11/k$
rounded up. The four ranges end at these three thresholds and twice
the one-window bound. The code checks the ordering. Write $T$ for
the rounded one-window threshold. On $[0,2T-t_y]$ use low-level
strips. On $[2T-t_y,t_y]$ apply [the paired estimate](REMOTE_LAYER_PAIR.md),
matching $T-s$ to $T+s$. For the comparison with the two separate
integrals use the low strips below $T$ and high ones above. Use high
strips on the remaining ranges. The meeting
comparison is available from $t_y$ onward, and (7) and (15) start at
the third threshold. `pitch` uses [the layer mesh](REMOTE_LAYERS.md#integration-and-arithmetic).
`opposite` uses only polygon areas and strips.

All constants use the integer scale $S=10^6$, areas in original
coordinates use the same scale, and integrated bounds have scale $S^2$.
Here are the additional rounding rules.

* `opening` rounds $u=kt$ down and evaluates
  $(2-\sqrt{u^2-4})_+/u$ with the root rounded down and division up.
  `openingLow` rounds $u$ up, uses an upper bound for the root and
  rounds the quotient down before taking the positive part. In (15)
  use this lower bound when subtracting the opening from $W$.
* `Band` uses a lower bound for $c_0=|h\cdot e|$ from the interval dot
  product and $1/F$. Round $s_0$ upward. Both ratios in (15) increase
  with $T$ and decrease with $c_0$. The ratio defining $H$ also increases
  with $s_0$ for fixed $c_0,T$ by cross multiplication. Substitute the
  enlarged sine in both numerator and denominator before rounding the
  latter down.
* In `Exposure::width` the term $c-\kappa t$ is nonpositive. Use an
  upper bound for it, the lower pitch for its multiplier in $b_t$ and
  the upper pitch multiplying the resulting nonnegative bound.
  The full correction is negative, so $q/\kappa$ is rounded down.
  Divide by a lower bound for $\sqrt{1-q^2}$ and cap at one, justified
  by (13). The code checks the signs. For the projection strips the
  numerator stays positive through the rounded upper integration
  limit since $t<2.92$ and $1+0.24(2\sqrt2-2\cdot2.92)>0$.
* In doubled coordinates the two translations are $\pm Le$. A face
  $a\cdot z\le b$ contributes the new inequality
  $a\cdot z\le b-L|a\cdot e|$. Round the absolute scalar product and the
  multiplication **up**, so the computed intersection is inside the
  exact one. Rescale the four original square inequalities by $S$
  first. The extra copy of the initial square in the clipping routine
  is harmless since $J(K,L)\subseteq K$. A negative shifted right side
  permits the conservative lower bound zero on the area to subtract.
* Each area routine rounds the contribution per edge upward by less
  than one area unit. The clipping algorithm starts with four vertices
  and adds at most one per cut. The other algorithm counts at most
  one edge per constraint. Subtracting the number of constraints from
  the rounded inner area and taking its positive part therefore gives
  a lower bound. The outer area is rounded up as usual.
* All fixed-point products here are signed 64-bit with arguments
  smaller than $32S$ in absolute value. Polygon coordinates use the
  [earlier checked bounds](REMOTE_LAYERS.md#integration-and-arithmetic)
  and signed 128-bit determinants. Root estimates are corrected by
  integer square comparisons. Both subboxes of every split include
  their common endpoint. The only geometric exclusions
  during subdivision are pitch order and
  the necessary angular condition for the marked direction. A box
  that cannot be resolved aborts the calculation.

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
| 0 | pitch | 347,128 | 2189999972124 | 342,092 | 2189999994756 |
| 1 | cross | 6,992 | 2189999614724 | 6,902 | 2189998414934 |
| 2 | opposite | 813,734 | 2189999989694 | 806,976 | 2189999997500 |
| 3 | case-1 | 3,954 | 2189999732023 | 3,769 | 2189999765692 |
| 4 | case-2 | 930 | 2189999801967 | 889 | 2189993570762 |
| 5 | case-3 | 842 | 2189998999544 | 806 | 2189995758759 |
| 6 | case-4 | 699 | 2189998325458 | 634 | 2189985436506 |
| 7 | case-5 | 639 | 2189991895971 | 601 | 2189963658681 |
| 8 | case-6 | 1,803 | 2189995481016 | 1,752 | 2189999524420 |
| 9 | case-7 | 1,326 | 2189979401977 | 1,304 | 2189971464332 |
| 10 | case-8 | 504 | 2189976675586 | 475 | 2189969704693 |
| 11 | case-9 | 4,968 | 2189995830674 | 4,844 | 2189998057531 |
| 12 | case-10 | 23,251 | 2189998971488 | 22,857 | 2189999874201 |
| 13 | case-11 | 17,931 | 2189999420104 | 17,163 | 2189999815847 |
| 14 | case-12 | 122,323 | 2189999996052 | 117,011 | 2189999954478 |
| 15 | case-13 | 138,856 | 2189999990863 | 133,428 | 2189999959200 |
| 16 | case-14 | 110,617 | 2189999980226 | 107,445 | 2189999936982 |
| 17 | case-15 | 74,626 | 2189999911156 | 72,930 | 2189999983253 |
| 18 | case-16 | 51,589 | 2189999672101 | 50,875 | 2189999983664 |
| 19 | case-17 | 32,615 | 2189999753203 | 32,291 | 2189999573798 |
| 20 | case-18 | 31,470 | 2189999724659 | 31,311 | 2189999582664 |
| 21 | case-19 | 24,306 | 2189999392739 | 24,258 | 2189997881086 |
| 22 | steep-1 | 232,900 | 2189999979446 | 225,212 | 2189999921236 |
| 23 | steep-2 | 36,807 | 2189999930362 | 35,107 | 2189999355718 |
| 24 | steep-3 | 23,432 | 2189999955041 | 22,496 | 2189999932192 |
| 25 | steep-4 | 32,525 | 2189999507226 | 30,968 | 2189999790531 |
| 26 | steep-5 | 43,116 | 2189999637898 | 42,163 | 2189999986824 |
| 27 | steep-6 | 35,423 | 2189999915331 | 34,070 | 2189998965096 |
| 28 | steep-7 | 52,857 | 2189999780376 | 50,703 | 2189999905306 |
| 29 | steep-8 | 56,966 | 2189999462800 | 54,963 | 2189999458046 |
| 30 | steep-9 | 186,949 | 2189999996910 | 182,498 | 2189999851254 |
| 31 | steep-10 | 949,605 | 2189999989930 | 928,048 | 2189999984968 |
| 32 | steep-11 | 677,948 | 2189999989458 | 651,204 | 2189999991282 |
| 33 | steep-12 | 2,499,934 | 2189999999387 | 2,419,392 | 2189999996892 |
| 34 | steep-13 | 2,744,625 | 2189999999382 | 2,318,317 | 2189999998288 |
| 35 | steep-14 | 1,977,753 | 2189999999744 | 1,925,605 | 2189999998754 |
| 36 | steep-15 | 1,255,400 | 2189999997597 | 1,232,937 | 2189999999909 |
| 37 | steep-16 | 1,007,808 | 2189999991917 | 994,402 | 2189999981597 |
| 38 | steep-17 | 681,412 | 2189999941014 | 674,743 | 2189999946370 |
| 39 | steep-18 | 407,003 | 2189999976640 | 403,172 | 2189999951827 |
| 40 | steep-19 | 286,484 | 2189999937650 | 284,504 | 2189999970963 |

The first cover has 15,000,050 accepted leaves, the second 14,291,117.
Their largest bounds are $2189999999744$ and $2189999999909$ in
the stated units. Both are strictly below $2190000000000$. These
maxima reflect the stopping rule, so they give little information
about how sharp the underlying inequalities are.

The first three tests force a putative body into the angle cover.
Each of the nineteen rows is covered below and above its pitch
pivot. On every resulting box the integrated bound contradicts
$|B|\ge219/100$. This proves the theorem.

### What is checked

* [RemoteExposure.lean](RemoteExposure.lean) proves the wall and yaw
  inequalities, the meeting lemma using [SectionSpan.lean](SectionSpan.lean),
  the strict comparison with every other line and (12) from the window
  data. It also proves the projection correction and unit width bound
  and connects the window data to both area arguments.
* [RemoteSlices.lean](RemoteSlices.lean) proves (14) for measurable
  sets under the stated hypotheses, the compressed area identity,
  the midpoint inclusion and the one-sided shift of a half-plane.
* [RemotePlaneSum.lean](RemotePlaneSum.lean) proves the
  [planar area comparisons](REMOTE_BALL.md#planar-midpoints-and-half-differences)
  for compact midpoint slices, also after compression, and measurable
  levels in the half-difference argument.
* [RemoteLayerPair.lean](RemoteLayerPair.lean) proves the signed
  mixed strip, the square-root area cap and its rounding rule.
* [RemoteBands.lean](RemoteBands.lean) proves the area estimate (15)
  given the two scalar margins. It allows the direction of exposure
  to vary from point to point.
* [RemoteProfile.lean](RemoteProfile.lean) proves the derivative and
  convexity assertions for the clipped profiles and (15), as well as
  the coefficient inequalities used in (16) and on low levels.

The [Lean verifier](verify_exposure.py) compiles these modules,
[SectionSpan.lean](SectionSpan.lean), [RemoteLayers.lean](RemoteLayers.lean)
and the other files on transfer, contacts, passage criteria, limits,
[finite enclosures](REMOTE_ENCLOSURES.md), [time tables](REMOTE_TIMED.md)
and [exact volume sets](REMOTE_VOLUME_SETS.md), together with the
[refinement](REMOTE_MULTIPLES.md), [view](REMOTE_FACES.md),
[stability](REMOTE_STABILITY.md) and [ball](REMOTE_BALL.md) proofs,
in a fresh directory.
Warnings count as errors. In each module the verifier matches the
public theorem and lemma names to their axiom requests and checks
each report, permitting only `propext`, `Classical.choice` and
`Quot.sound`. It then replays their common export with `leanchecker`
and `lean4lean`.
Use `--skip-build` if the Mathlib imports have already been built.

The [rational tests](poses/test_remote_exposure.py) check the angular
cover, signs and axis transformations. They test the endpoint and
chord bounds on 2,400 intervals, the two margins on 1,200 intervals
and the normalized slab cuts at exact vertices for 640 boxes.
They check the signed mixed cuts on those boxes with both implementations
and the area cap on 4,064 pairs including empty and tied cases.
They compare both polygon area routines with exact intersections
of translated rational polygons in 635 cases, including tangencies
and empty intersections.

```sh
u=results/orourke-3d-sofa/upper
python3 "$u/verify_exposure.py"
python3 -m unittest discover -s "$u/poses" -p 'test_remote_*.py' -v
```

The continuous reduction, the trigonometric choice of margins and
the coverage of all orientations are written arguments. The two C++
runs check the full parameter ranges. The sampled rational tests check
the implementation. The Lean proofs do not certify the C++ execution.
