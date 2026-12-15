# A uniform angular gap for active inward normals

Let $B$ be a compact connected body of volume above $1.9294$
with a connected marked rotation trace in the
[normalized problem](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
The [lower certificate](BOLT_EXTENSION.md) places all relaxed
maximizers in this range. Use the active unit inward normals of
[Two cubes](TWO_CUBES.md), allowing ties and different poses.
Take two of them $f_1,f_2$ at a common material point $b$.

**Proposition.** We have
$$
             |f_1+f_2|>1/1550 .
$$
If there exist positive $\alpha_1,\alpha_2$ with
$(\alpha_1 f_1+\alpha_2 f_2)\cdot(z-b)\le0$ on the body, then
$$
             |f_1+f_2|>1/400 .
$$
The latter hypothesis holds in particular if the two normals
combine positively to point out of a supporting face. These
bounds apply to normals in distinct angular packets as well.
They exclude only a neighborhood of the opposite pair.

## Proof

Use coordinates based at $b$ and set $D=5.745>\sqrt{33}$,
an upper bound for the diameter. This follows from the
[diameter bound](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md#a-short-diameter-argument-for-the-distant-case)
or by passing to the limit from strict contractions.
Put $p=|f_1+f_2|/2$ and suppose $p\le1/800$.
If one branch is unconditional and the other is paired, evaluate
their sum at the outer support point of the paired branch. This
would give $1\le 2pD$. Two unconditional branches restrict the
body to a slab of width $2pD$, hence volume at most $66pD$ by
bounding each sectional area by the squared diameter. Both are
impossible. For $p=0$ use [the occupancy bound](CUBE_OCCUPANCY.md)
as in the exact opposite case.

Write $f_1=cn-pu$ and $f_2=-cn-pu$ in orthonormal directions
$n,u$ with $c=\sqrt{1-p^2}>.999999$. Complete to an orthonormal
basis and denote the coordinates by $(r,t,J)$. Both branches are
paired, so $f_i\cdot z\le1$. In each half let $v=|r|$.
The two values in increasing order are
$$
                         -cv-pt,\quad cv-pt .
$$
Set aside the region $E$ where both are nonnegative. It has
volume zero under the extra hypothesis since both would then
vanish.

Outside $E$ the first value is negative. The corresponding
companion and the full slab of that pose give, on the respective
half, a fixed unit square $S$ with
$$
                   (T,J)=(ct-pv,J)\in S .
$$
Indeed the two forms defining the square are orthonormal in
the plane perpendicular to the failed normal. The same formula
works on both halves with potentially different squares.
Also $v\le(1+pD)/c$ by the larger value.

On this half use the unit cube $0\le v\le1$, $(t-p/2,J)\in S$.
The volume missed beyond $v=1$ is at most
$((1+pD)/c-1)/c$. For a fixed $v\in[0,1]$ the displacement
$(t-p/2)-T$ lies in an interval centered at $p(v-1/2)$
of radius $(1-c)D$. In $(T,J)$ coordinates, a point that
leaves $S$ after this displacement must be in a strip at one
of its four edges. For each pair of parallel edges, the sum of
strip widths is bounded by
$$
               \big(p|v-1/2|+2(1-c)D\big)
$$
times the absolute displacement-axis component of the edge normal.
Indeed the two signs use the positive and negative parts of the
two extreme displacements. The sum of the two absolute components
is at most $\sqrt2$. Integrate and include the Jacobian $1/c$.
Both halves together contribute at most
$$
       2\frac{1+pD-c}{c^2}
         +\frac{2\sqrt2}{c}\big(p/4+2(1-c)D\big) < 12.3p          \tag{1}
$$
outside the cubes and $E$, using $1-c\le p^2$.
By [cube occupancy](CUBE_OCCUPANCY.md) this proves the stronger
bound when $|E|=0$, since $1.914+12.3/800<1.9294$.

For the remaining case, $E$ lies in $|r|\le p|t|/c\le pD/c$.
The full slab at the first pose has unit normal perpendicular to
$f_1$, hence its $n$ component has magnitude at most $p$. Use
orthonormal coordinates $(U,W)$ in the projection plane $n^\perp$,
with $U$ in the direction of the projection of this slab normal.
The projection of $E$ is in a rectangle of widths at most
$$
                       L=(1+2p^2D/c)/c,\qquad D ,
$$
whose coordinate intervals include zero since $b\in E$.
Each fiber in $r$ has length at most $2p|t|/c$. The mean of
$|t|$ on the rectangle is at most $\sqrt{L^2+D^2}/2$ by the
triangle inequality and Cauchy–Schwarz, since each coordinate's
absolute mean is at most half its interval length. Consequently
$$
                  |E|\le pLD\sqrt{L^2+D^2}/c <34p .
$$
Together with (1) this excludes $p\le1/3100$.
The [rational checker](cube_occupancy_check.py) includes these
scalar comparisons.
