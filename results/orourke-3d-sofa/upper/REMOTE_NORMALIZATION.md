# Removing all translation variables at distant turns

Take the [closed unit corridor](../SOURCES.md#the-question-and-the-corridor)
with clear separation $M\ge6$. A passage is a continuous rigid motion of a
nonempty compact connected body. The final orientation is free. At a pose,
the wall inequalities are

$$
x\le1,\quad 0\le y\le M+2,\quad z\ge0,\qquad
(x\ge0\ \lor\ y\le1),\quad(z\le1\ \lor\ y\ge M+1).
$$

The point of this reduction is that **both outer endpoints at each elbow**
can be chosen as actual supports of the same body. The choice works along
the motion even with backtracking. The resulting orientation test uses
only differences of coordinates of material points, with at most three
points in each test.

## A short diameter argument for the distant case

Here is the two-step proof used by [the Lean series theorem](REMOTE_LEAN.md).

Use the entrance frame as material coordinates and call its first
coordinate $s$. Write $p,q$ for two marked points, using the same names
for their current positions, and $d=q-p$. If $|d|^2>33$, orient the
chord so $s_q\ge s_p$. In fact $s_q-s_p>5$ since the two transverse
coordinates each differ by at most one at entry.

**Forced event.** At some pose $d_x\ge |d_y|$, the entire body is in
$0\le z\le1$, and either $d_x=|d_y|$ or a point has $y\ge M+1$.
Indeed these first two conditions define one closed set of poses.
A second closed set is given by $d_x\le|d_y|$ or $\max y\ge M+1$.
The two sets cover the trace by the exit wedge condition. They meet
the trace at entry and exit respectively, so connectedness forces an
intersection. See [RemoteCritical.lean](../../../ConjectureLab/Orourke/RemoteCritical.lean).

Here $d_x>4$ since $|d|^2\le 2d_x^2+1$. Thus $p_x<0$ and $p_y\le1$.
The choice $d_y=-d_x$ is impossible since $q_y\ge0$.
In either remaining case there is a point of height greater than one.
As $B$ is connected, the closed cover by $x\ge0$ and $y\le1$ then gives
a point $b$ with $0\le b_x\le1$ and $b_y\le1$.

**First step.** Choose $p,q$ on opposite support planes for $s$ and
suppose $|d|^2>33$. For any material point $u$ let $f_u$ be the point
on the chord with the same $s$. The transverse entrance square is
convex, so $|u-f_u|\le\sqrt2$ even though $f_u$ need not be material.
In every pose, for each of the two forms $F_\pm=y\pm x$,
$$
|F_\pm(u)-F_\pm(f_u)|\le 2. \tag{1}
$$

If $a_y\ge M+1$ then $a_x\in[0,1]$. At the forced event the two
forms are respectively nondecreasing and nonincreasing along the chord.
For at least one sign $F_\pm(f_a)\le F_\pm(f_b)$. By (1),
$a_y-b_y\le4+|a_x-b_x|\le5$, contradicting $a_y-b_y\ge M$.

On the remaining diagonal $d_y=d_x$, the form $F_-$ is constant on the
chord. Hence
$$
d_x-2\le (p_y-p_x)-(b_y-b_x)\le2,
$$
using $q_x\le1$, $p_y\ge0$ and (1) at $b$. This contradicts $d_x>4$.
Thus the squared distance between the two supports is at most $33$.
Adding the two squared unit transverse widths bounds every squared
distance by $35$. The two form estimates are in
[RemoteChord.lean](../../../ConjectureLab/Orourke/RemoteChord.lean).

**Second step.** Suppose any other chord has $|d|^2>33$. At its forced
event a point $a$ of height at least $M+1$ is now impossible since
$|a-p|\ge M>\sqrt{35}$. At the diagonal, $b_x-p_x>3$ and $q_y-b_y>3$.
The point $b$ must lie between the two ends in **entrance** coordinate
$s$. Otherwise $s_q-s_p>5$ and the full longitudinal span below six put
$b$ within one longitudinal unit of one end. Its squared distance to
that end is at most three, a contradiction. Thus $f_b$ exists on this
chord as well and the same diagonal argument finishes the proof.
[RemoteDiameter.lean](../../../ConjectureLab/Orourke/RemoteDiameter.lean) concludes that the diameter
is at most $\sqrt{33}<M$.

## A continuous choice along an arbitrary passage

At each time let $X$ be the largest $x$, $Z$ the smallest $z$, and
$\ell,h$ the smallest and largest $y$, all **before** normalization.
For any common upper bound $D<M$ on $h-\ell$, set

$$
\theta=\max(0,\min(1,(\ell-1)/(M-D))),\qquad
(x',y',z')=(x+1-X,\ y-\ell+\theta(M+2-h+\ell),\ z-Z). \tag{2}
$$

All extrema are continuous by compactness. The displacement is the same
for all points, and $0\le y'\le M+2$. The transverse changes increase $x$
and decrease $z$. If $x'<0$, the old $y$ was at most one, so
$\ell\le1$, $\theta=0$, and $y'=y-\ell\le1$. If $z'>1$, the old
$y$ was at least $M+1$, so $\ell\ge M+1-D$, $\theta=1$, and
$y'=M+2-(h-y)\ge M+1$.

There is contact with $x'=1$ and $z'=0$ at every time. When $\ell\le1$
there is also contact with $y'=0$. When $h\ge M+1$ there is contact
with $y'=M+2$. These contacts may use different material points.
No continuous selection of witnesses is needed. In between, if
$0<\theta<1$, the whole body is in both transverse slabs.

At entry the normalized body has $0\le y',z'\le1$. Begin one unit
farther left and slide to the normalized pose. At exit it has
$0\le x'\le1$ and $M+1\le y'\le M+2$. Slide it one unit in positive $z$
for a strong exit. These straight segments are necessary if the axial
end conditions are imposed. Formula (2) on its own can change them.

The continuous height extrema and the transverse translations come from
[RemoteCoreInterval.lean](../../../ConjectureLab/Orourke/RemoteCoreInterval.lean) and
[Translation.lean](../../../ConjectureLab/Orourke/Translation.lean).
[RemoteNormalization.lean](../../../ConjectureLab/Orourke/RemoteNormalization.lean) checks continuity,
invariance of all relative displacements, the wall clauses and the three
contacts in (2). A motion on a closed time interval can be extended to
all real times by clamping time to the interval.

## Two tests on rotations

For a rotation $R$ write $x_p,y_p,z_p$ for the coordinates of $Rp$, and put

$$
a_p=\max x-x_p,\quad b_p=y_p-\min y,\quad
c_p=z_p-\min z,\quad d_p=\max y-y_p.
$$

Define the two costs

$$
L(R,B)=\max_{p\in B}\max\{c_p,\min(a_p,b_p)\},\qquad
U(R,B)=\max_{p\in B}\max\{a_p,\min(c_p,d_p)\}. \tag{3}
$$

A lower pose with the whole body in the $z$ slab requires $L\le1$.
Indeed $c_p\le1$ there, and either $x_p$ after placement is nonnegative,
giving $a_p\le1$, or its placed height is at most one, giving $b_p\le1$.
The upper pose with the whole body in the $x$ slab similarly requires
$U\le1$. Conversely, provided the height span is at most $M+2$, the
placements

$$
(1-a_p,b_p,c_p)\quad\text{and}\quad(1-a_p,M+2-d_p,c_p) \tag{4}
$$

work for $L\le1$ and $U\le1$, respectively. Both work exactly when
the $x,z$ widths are at most one. In that case the straight translation
between them is feasible at fixed rotation. For instance, the lower
wedge in (3) is equivalent to

$$
\text{for every }p,r,s\in B,\qquad
x_r-x_p\le1\quad\text{or}\quad y_p-y_s\le1. \tag{5}
$$

The two witnesses $r,s$ are independent. Testing only $r=s$ would lose
the equivalence.

**Path criterion.** For $D<M$, a passage exists precisely when a finite
chain of continuous rotation arcs starts in the lower label with $y,z$
widths at most one, ends in the upper label with $x,y$ widths at most one,
and each arc satisfies its own test (3). Consecutive arcs have the same
rotation at their junction. Zero-length arcs are allowed.

To prove necessity, the open time sets $\{h<M+1\}$ and $\{\ell>1\}$
cover the interval because $h-\ell\le D<M$. The first gives the $z$
slab and the second the $x$ slab. A Lebesgue number supplies a finite
subdivision, each closed piece contained in one member of the cover.
The first piece must use the lower label and the last the upper label
by the entrance and exit conditions. This argument permits arbitrarily
many returns in the original path. Sufficiency follows by (4), the
translations at label changes and the two axial segments. For this
direction alone a diameter at most $M+2$ suffices.

## Replay

To check the diameter argument and its use in the full physical
problem, follow the [series replay](REMOTE_LEAN.md#reproduce-the-proof).
Its passage proof uses closed covers directly, avoiding a choice of
finite subdivision of a given input motion. The finite-arc formulation
is a written argument.
