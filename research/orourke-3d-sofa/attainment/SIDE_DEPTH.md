# A tie with an axial witness stays away from a tube end

Let $B$ be a compact subset of a tube of unit square section. Use a
material point as origin and coordinates $(w,y)$ in the section and
along the axis. Write $S$ for the transverse square, so $0\in S$.
Suppose the origin is on a tied inner edge of a normalized turn.
Thus in orthonormal linear coordinates $f,g,h$ the material satisfies
$$
  f,g\le1,\qquad -\beta\le h\le1-\beta,\qquad
  f\ge0\ \text{or}\ g\ge0,\qquad \max_B f=\max_B g=1 .          \tag{1}
$$
In particular $0\le\beta\le1$. Assume also that $(0,y_*)\in B$ for
some $y_*>0$. The intervening segment need not be material.

**Theorem.** If $y\ge-2/5$ on $B$, then $|B|<77/40$. Hence for a
relaxed maximizer every such tie has distance strictly greater than
$2/5$ from the end opposite the axial witness. The numerical comparison
uses the [certified strict lower bound](../../../results/orourke-3d-sofa/variational/DOUBLE_SCREW.md).
The [unshifted end theorem](TUBE_END.md) allows either sign pattern
without an axial witness.

At least one axial coefficient of $f,g$ is nonnegative by the
witness and (1). Reverse $h$ if necessary so its axial coefficient
is nonnegative, and adjust $\beta$ accordingly. Put $D=2/5$.

## Three nonnegative coefficients

Permute the three coordinates in the following upper estimate only,
writing $y=a u+b v+c w'$ with $a\ge b\ge c\ge0$. All three
coordinates are bounded above by one. If $c=0$, the height is at
most $a+b\le\sqrt2$, and adding $D$ proves the bound. Otherwise
separate the part with $y>a+b$. The deficits $1-u,1-v,1-w'$ are
nonnegative there and their weighted sum is less than $c$. Thus
this part lies in an orthogonal image of a simplex of volume
$c^3/(6abc)\le c/3$, since $a\ge1/2$ and $b\ge c$. The rest fits
in axial length $D+a+b$. By Cauchy–Schwarz,
$$
              |B|\le D+a+b+c/3\le D+\sqrt{19}/3<77/40.
$$

## A deficit in the two remaining coordinates

In the mixed case take $f=F(w)-a y$ with $a>0$ and axial
coefficients $b,c\ge0$ for $g,h$. Put $d=\sqrt{1-a^2}$. The witness
$f=1$ gives
$$
              1\le\max_S F+aD\le\sqrt2 d+aD .                   \tag{2}
$$
In particular $d\ge .42$ and $a\le .91$. Set $B_0=b/d$,
$C_0=c/d$ and take
$$
      p=B_0g+C_0h,\qquad q=B_0h-C_0g .
$$
Then $q$ is a unit transverse linear form and
$d p=d^2y+aF(w)$. For each value of $q$, let $p_*(q)$ be the
supremum of $p$ subject only to $g,h\le1$ at this $q$, with
$-\infty$ for an empty section. In particular $p_*\le B_0+C_0$.
Put $R=7/25$ and
$$
              E(q)=\min\{R,\sqrt2-p_*(q)\} .
$$
For $0\le z<R$ the values with $E(q)\le z$ lie in an interval
of length at most $2z$. Indeed if either coefficient vanishes
the set is empty since $\sqrt2-1>R$. Otherwise write
$\eta=\sqrt2-B_0-C_0\ge0$. We need $z\ge\eta$, and the allowed
deficits satisfy
$$
             B_0(1-g)+C_0(1-h)\le z-\eta.
$$
Projecting this triangle onto $q$ gives width
$(z-\eta)/(B_0 C_0)$. It is at most $2z$ since
$1-2B_0C_0=\eta(\sqrt2+B_0+C_0)$ and $2\sqrt2 R<1$.

For uniform $w$ on $S$, the density of $q$ is at most $\sqrt2$.
Condition on the coordinate with smaller absolute coefficient. The
other coefficient has magnitude at least $1/\sqrt2$. Integrating
the resulting probability bound over $0<z<R$ gives
$$
         \mathbb E E(q)\ge R-\sqrt2 R^2,\qquad
                    \sqrt2-\mathbb E E(q)\le 5/4.               \tag{3}
$$

## Averaging the fiber lengths

For every fiber its material length $L(w)$ satisfies
$$
       d^2 L(w)\le d(\sqrt2-E(q))-a F(w)+D d^2.                 \tag{4}
$$
This follows from the upper bound on $p$ and the lower bound on $y$
for nonempty fibers. For an empty fiber the right hand side is
nonnegative because $F(w)\le\sqrt2 d$ and
$\sqrt2(1-a)+Dd\ge R$ by (2). The clipping in (3) permits this
use of the whole square.

The mean of $F$ is its value at the center, at distance $1/\sqrt2$
from a maximizing vertex. By (2) this is at least
$1-aD-d/\sqrt2$. Hence (3) and (4) give
$$
       d^2 |B|\le (5/4)d-a(1-.71d)+D.
$$
To see this is less than $(77/40)d^2$, it suffices to show
$$
         61/40+a-(77/40)a^2 > d(5/4+.71a).
$$
The left side is positive on $[0,1]$ by concavity. With
$t=a-13/16$, the difference of the squares times $10^6$ equals
$$
 \left(4209725a^2+\frac{38126425}{8}a+\frac{295040975}{256}\right)t^2
       +\frac{1683425}{1024}t+\frac{237773325}{65536}.
$$
Dropping the first two terms of the coefficient of $t^2$ leaves
a positive quadratic with negative discriminant. This proves the
claim for the mixed case as well.

[SideDepth.lean](SideDepth.lean) verifies the scalar comparisons,
including the width of the interval, the clipping constant and the
polynomial certificate. The geometric inclusions and integrations
are written arguments.
