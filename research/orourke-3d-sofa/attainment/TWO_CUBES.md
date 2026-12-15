# Two opposite gate normals cost too much volume

This argument concerns the original rotations and unit walls.
It works on a **connected** marked trace, without assuming a
path, a limiting switch, or any regularity of the contacts.

**Theorem.** Suppose a compact connected material set $B$ has a
[marked rotation trace](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
with labels $A,D$. Let $n$ be a unit vector and $b$ a point.
Suppose, up to a set of volume zero, $B$ is covered by two unit
cubes, one between $n\cdot(z-b)=0$ and $1$, the other between
$n\cdot(z-b)=0$ and $-1$. Each has one axis parallel to $n$.
There is no requirement that their squares on the separating
plane agree, overlap or have parallel sides. Then
$$
                               |B|\le 77/40 .
$$

**Application to contacts.** Use the normalized support placements
of $B$ at a relaxed maximum, including the disjunctions at a
switch. There cannot be opposite inward unit normals at any
one material point among the active wall branches, even from
different poses. A branch of a disjunction counts at equality
if its companion is weakly failing, so both count at a tie.
This conclusion is about pairs. It does not rule out a positive
dependence among three or four normals.

In fact, suppose two active gate branches at $b$ have inward
directions $n,-n$. Their opposing outer walls put all material
in $-1\le n\cdot(z-b)\le1$. On the strictly negative half the
first gate branch fails, so its companion is required. Together
with that companion's outer wall and the full transverse slab
at this pose we get the negative cube of the theorem. The other
pose gives the positive cube. The separating plane has zero volume.
This contradicts the [certified lower bound](../../../results/orourke-3d-sofa/variational/DOUBLE_SCREW.md).
If one of the opposite branches is an unconditional half-space
at $b$, its condition already excludes the outer witness of an
opposite active gate branch. Two unconditional opposite branches
would confine $B$ to a plane. This proves the application.

Throughout the proof terminating decimals stand for exact rationals.
The projection estimates are included to keep the constants independent
of the positions and orientations of the two squares.

## A square projection

Let $U,V$ be independent uniform variables on $[-1/2,1/2]$.
Use $Z=A U+B' V$ with $A\ge B'\ge0$ and $A^2+(B')^2=1$.
These are all unit projections of a uniform centered square,
by symmetry. We need the following bounds, with $f$ its density.
$$
 \begin{gathered}
   |Z|\le 1/\sqrt2,\qquad
   \mathbb E|Z|>.235,\qquad f(z)\ge .8\quad (|z|\le .26),\\
   \Pr(|Z|>.208)\le .6,\qquad
              \mathbb E(|Z|-.208)_+\ge .082.                   \tag{1}
 \end{gathered}
$$
Here $x_+=\max(x,0)$. The first bound is Cauchy–Schwarz.
By conditioning on $V$ we have
$$
 \mathbb E|Z|=A/4+(B')^2/(12A)=A/6+1/(12A)\ge\sqrt2/6 .
$$
The even density is $1/A$ up to $(A-B')/2$ on the positive
axis, then $(h-z)/(AB')$ up to $h=(A+B')/2$. The second part
is absent for $B'=0$. For $z\le .26$ in this part the expression
$$
                        \frac{h-z}{2h^2-1/2}
$$
decreases with $h\in(1/2,1/\sqrt2]$, since
$2h^2+1/2-4hz>0$. It is at least $\sqrt2-2z$.
In particular $f\ge .99$ on $[-.208,.208]$, giving the
probability bound.

For $w=.208\le(A-B')/2$ the expectation of $(|Z|-w)_+$ is
$$
             A/6+(1/12+w^2)/A-w>.082
$$
by the arithmetic-geometric mean inequality. In the other case
it is $(h-w)^3/(3AB')$ by integrating the sloping density.
The polynomial $(h-.208)^3-.246(2h^2-1/2)$ is convex for
$1/2\le h\le1/\sqrt2$ and its tangent at $.68$ is
$.000653248-.000768(h-.68)>0$. This finishes (1).

## A cube in a compatible slab

Assume $|B|>77/40$. Each cube misses less than $.075$ of its
volume in $B$, and the sum of the losses is less than $.075$.
A compatible slab is a closed unit slab containing $B$.
Write $C_-,C_+$ for the two cube centers, $d=C_+-C_-$.
Thus $n\cdot d=1$ and $|d|\ge1$. We use two consequences of
the slab test with unit normal $m$.

1. Both centers are within $.11$ of the midplane. Hence
   $|m\cdot d|<.22$. At a single outer wall containing the body,
   each center has inward distance greater than $.39$.
2. Either $|m\cdot n|<.2$ or $|m\cdot n|>\sqrt{.96}$.

For the first, let $a\ge1/\sqrt3$ be the largest absolute
component of the projection direction in a cube frame, and
$q=\sqrt{1-a^2}$. The projection relative to the center has
law $aU_0+qZ$, with $U_0$ uniform and independent of the
square projection $Z$ in (1). At $q=0$ use any such $Z$.
The upper tail above $.39$ has probability
$$
        \frac1a\mathbb E(qZ+a/2-.39)_+ .
$$
There is no truncation since $q/\sqrt2<.39+a/2$.
For $a\ge .92$ Jensen gives a lower bound
$(a/2-.39)/a>.075$. Otherwise by symmetry and (1) the
probability is at least
$$
                  \frac{.235q+a/2-.39}{2a}>.075 .
$$
For the last inequality use concavity of $.235\sqrt{1-a^2}+.35a$
and its values greater than $.39$ at $1/\sqrt3$ and $.92$.
Symmetry handles the other wall, proving the first consequence.

For the second, a centered unit slab contains the most volume
among its translates by the even nonincreasing density on the
positive half-axis. This follows also by convolving the symmetric
interval densities one at a time, using centered intervals for
their superlevel sets. When $q\ge .2$ the loss to the centered
slab is
$$
       \frac qa\mathbb E(|Z|-t)_+,\qquad
       t=\frac{1-a}{2q}=\frac{q}{2(1+a)}\in[.05,.26].
$$
Indeed each tail is computed as before. The expectation is
at least $.235-t+.8t^2$ by (1), integrating $(t-|Z|)_+$.
Since $a/q=1/(4t)-t$, this gives loss greater than $.0375$.
The polynomial
$$
            .235t-.9625t^2+.8t^3-.009375
$$
is concave on $[.05,.26]$ and positive at both ends.
If $.2\le|m\cdot n|\le\sqrt{.96}$, every component in
either cube frame is at most $\sqrt{.96}$ in magnitude.
Both losses would exceed $.0375$, which is impossible.

## The common cube axis must turn

Use the connected component of the entrance mark in the part
of the trace labeled $A$. It meets $D$ by boundary bumping.
Indeed a component missing the compact overlap has a clopen
neighborhood in the lower part missing the overlap. This is
clopen in the trace and misses the exit. Use all the labels
available at each rotation. A marked exit belongs to $D$.
At entry the $y,z$ directions are compatible slab normals,
while at the overlap the $x,z$ directions are. In describing a
pose use the same letters for rotated vectors and transformed
centers.

First bound $|d|$. On this component there is a pose with
$|d_x|=|d_y|=\rho$, by the center estimate at the ends and
$|d|\ge1$. At every such pose
$$
           |d_z|<.22,\qquad \rho\ge\sqrt{(1-.22^2)/2}>.6 .
$$
In the normalized lower placement use $x\le1,\ y\ge0$,
$x\ge0$ or $y\le1$. The $x,y$ components of $d$ must have the
same sign. Otherwise the center further left is higher. Its
$x$ coordinate is below $.61-\rho$, its $y$ coordinate above
$.39+\rho$. In fact $\rho>.68$, so this center has
$x<0,\ y>1$. The quarter of its inscribed ball with decreasing
$x$ and increasing $y$ is excluded, of volume $\pi/24>.075$.

Call the lower left center $C_1$ and the upper right one
$C_2$. Thus $(C_1)_x<.61-\rho$ and $(C_2)_y>.39+\rho$.
The body has points with $x<0$ and points with $y>1$, for
example by the half-balls at the centers. Connectedness gives
a material point $z$ in $[0,1]^2$ in the $x,y$ coordinates.
We show $\rho\le2.44$. Suppose $\rho>2$. Carry the entrance
tube with the body, with its axis $e$ oriented from $C_1$
toward $C_2$ in axial projection. The transverse projection
of the center difference has length less than $.22\sqrt2$,
so $e_x,e_y>0$. Every material point differs in transverse
projection from either center by at most $.61\sqrt2$.
The axial coordinate of $z$ is between those of the centers,
since otherwise $z_x-(C_1)_x$ or $(C_2)_y-z_y$ would exceed
that bound. Compare $z$ with the point of the segment of
centers at this same axial coordinate. Their distance is at
most $.61\sqrt2$, by convexity of the bound in transverse
projection. The form $y-x$ is constant on the segment, with
value greater than $\rho-.22$, whereas its value at $z$
is at most one. Therefore $\rho\le1+.22+2\cdot .61=2.44$,
as asserted. In particular
$$
                    |d|^2\le 2(2.44)^2+.22^2<3.5^2 .
$$

For every compatible slab we can now exclude the large
alternative in consequence 2. In fact if $|m\cdot n|>\sqrt{.96}$
then
$$
    \sqrt{.96}<|m\cdot n|\le |m\cdot d|+.2\,|d-n|
                      < .22+.2\sqrt{3.5^2-1}<\sqrt{.96}.
$$
We used $d-n\perp n$. Thus **every** compatible slab has
$|m\cdot n|<.2$.

Choose the sign of $n$ and name the cubes accordingly so $d_x>0$
at entry. Since $n\cdot d=1$, $|n_y|,|n_z|<.2$ and
$|d_y|,|d_z|<.22$ there, $n_x>0$ at entry.
On the lower component $d_x+d_y$ is always positive by
the exclusion of the opposite diagonal, so $d_y>0$ at
the overlap. The same dot product argument gives $n_y>0$
there. The other two components of $n$ have magnitude below
$.2$ at the respective ends. By connectedness there is a
lower pose with $n_x=n_y$. Reverse the sign and interchange
the names again if necessary. At this fixed pose put
$$
   p=n_z,\quad \lambda=\sqrt{1-p^2},\quad
   e=(1,1,0)/\sqrt2,\quad j=(-1,1,0)/\sqrt2,\quad
   k=p e-\lambda e_z .
$$
Then $n=\lambda e+p e_z$, and $j,k$ are an orthonormal basis
of $n^\perp$. In particular $|p|<.2$, $\lambda>.979$.

## The loss at the diagonal

Use $a=1/\sqrt2$ and planar coordinates $r=e\cdot z-a$,
$H=j\cdot z$ of a material point in the normalized lower
placement. Its gate with the outer walls is exactly
$$
                     \bigl|H-|r|\bigr|\le a .                   \tag{2}
$$
Indeed the outer walls give $H\ge |r|-a$, and the inner
alternatives give $H\le |r|+a$.

For the cube of sign $\sigma=\pm1$ put
$R_\sigma=\sigma(e\cdot C_\sigma-a)-\lambda/2$.
The two offsets satisfy
$$
 R_++R_-=e\cdot d-\lambda=(p^2-p d_z)/\lambda
                                    \ge -.22^2/(4\lambda).
$$
Choose the cube with the larger offset $R$. Then $R\ge-.0062$.
In this cube take the unit longitudinal parameter $s$ increasing
from the separating plane outwards, and central square coordinates
$(h,v)$ along $j,\sigma k$. For a uniform sample of the cube
$s$ is uniform on $[0,1]$ independent of that square. With
$H_0=j\cdot C_\sigma$ we have
$$
                 \sigma r=R+pv+\lambda s,\qquad H=H_0+h .
$$

Write $u=R+pv$, and $[t]_\lambda=\min(\lambda,\max(0,t))$.
For a fixed square sample the excluded length in the variable
$\sigma r$ is at least
$$
 [\lambda+u-a-H]_\lambda+[H-a-u]_\lambda
                               -(-u-|H-a|)_+ .                   \tag{3}
$$
The first term counts $\sigma r>a+H$. For the second we
want $|\sigma r|<H-a$ on $[u,u+\lambda]$. If $H-a>0$,
subtract from the second term the part with
$\sigma r\le -(H-a)$, of length at most $(-u-(H-a))_+$.
For $H-a\le0$ the correction covers the entire second term.
When $H-a>0$ the two counted intervals are disjoint. For
$H-a\le0$ the corrected second term is nonpositive.

The mean of the correction is at most
$$
 \int_{-1/\sqrt2}^{1/\sqrt2}(.0062-pv)_+^2\,dv
   \le \frac{(.0062+.2\cdot .708)^3}{.6}<.0054 .               \tag{4}
$$
Indeed integrate the triangle in $h$ on the whole real line,
using that the square has density one. The integral is even
and convex in $p$, so use $.2$ and enlarge the interval
to $[-.708,.708]$.

For the two positive terms put $Z_*=h-pv$, a symmetric square
projection of length $L=\sqrt{1+p^2}$. Write $Z_*=LZ$ in law
as in (1). The two terms have expectations of the form
$\mathbb E[b_i+Z_*]_\lambda$ with
$b_1+b_2=\lambda-\sqrt2$. If either $b_i\ge0$, their sum is
at least $\mathbb E(Z_*)_+>.117$ since $|Z_*|<\lambda$.
Otherwise neither term needs upper truncation. By convexity
in the two offsets and symmetry the sum is at least
$$
                     \mathbb E\big(|L Z|-(a-\lambda/2)\big)_+.
$$
Keep the event $|Z|>.208$ only. Put $x=p^2\in[0,.04]$.
We have $L\ge1+.49x$, $1-\lambda\le .506x$ and
$a-1/2<.208$. Thus
$$
 \begin{aligned}
  a-\lambda/2-.208 L&\le (.253-.208\cdot.49)x,\\
  \mathbb E\big(|L Z|-(a-\lambda/2)\big)_+
       &\ge .082 L-.6(.253-.208\cdot.49)x\ge .082-.051x .
 \end{aligned}
$$
By (3), (4) the omitted fraction of this cube in $s$ is at least
$$
             \frac{.082-.051x-.0054}{\lambda}>.075 .
$$
For the strict bound use $\lambda\le1-x/2$ and $x\le .04$.
This contradicts the available volume loss, completing the proof.

The proof uses only one turn of the connected trace and a tube
at the entrance. The estimates above do not require that the
two cubes themselves be feasible or that their centers belong to
the body.
