# Foreign ties on both ordered threshold edges

Use the notation and hypotheses of [the two edge theorems](ORDERED_EDGES.md).
The first theorem uses the order $Y(o)\ge1\ge Y(b)$.
For the reverse order use the selection as in the second theorem.
Keep a minimal connected material $B'$ of full volume, with all
supports and all active branches computed on $B$.

At a point $a$ write $N^*_a$ for the closure of the inward normals
active **at this fixed point**, omitting from the list before closure
the partial height branch of row $j$ at $p$. Keep all actual branches
at other rotations, even at a tie. In particular the normal
$(0,-1,0)$ can still occur as a limit. The graph of $N^*$ need not
be closed as the material point varies.

**Theorem.** There is a pair
$$
            o=(1,1,z),\qquad b=(0,1,w),\qquad z>w              \tag{1}
$$
in $B'$ with
$$
         A_o e_X\in\operatorname{conv} N^*_o,\qquad
        -A_b e_X\in\operatorname{conv} N^*_b,\qquad A_o,A_b>0 .  \tag{2}
$$
Each point is an extreme $U$ value of the material $B$ on its
own threshold line. At **each** there is a foreign pose with
both inner branches tight. The two poses need not coincide.
The result does not assert that a particular branch failing
at the opposite point is tied.

## Consequences of a certificate at one point

Use coordinates $x,y,t$ based at the point, with $x$ increasing
into the tube, $y=Y-1$ and $t$ the change of $U$. Thus $x=X$ at
$b$ and $x=1-X$ at $o$. Suppose the opposite threshold line
contains any point of $B$. The
[weak outer witness theorem](WIDE_GATE.md) shows that an
outward certificate even in the original normals is possible
only at one of the two extreme values on the present line.
It also excludes any active foreign normal $(-a,d,0)$ with
$a,d>0$. In fact **no** active normal with zero last component
can have strictly negative first component. An unconditional
one is tested at the opposite point. A paired one with axial
coefficient nonpositive and first component negative has
maximum strictly less than one on $x\ge0,y\ge-1$, contradicting
its opposite support. The redundant tests at $p$ add no
exception.

Suppose (2) holds at this point and there is no foreign tie.
Take a finite convex combination realizing $(-A,0,0)$ and add
the compulsory normal $(1,0,0)$ with weight $A$. If all
the inequalities in the resulting positive dependence are
compulsory on $B'$ near the point, they are equalities there.
Rank one is impossible by [the two cubes estimate](TWO_CUBES.md),
and rank three isolates the point. In rank two $B'$ is locally
confined to a line in $x=0$. It has points on both sides
arbitrarily close by the
[terminal segment argument](LINE_DIRECTIONS.md#removing-a-terminal-segment).
The height order forces the line into $y=0$, contradicting
extremality in $U$.

All actual normals in the list are locally compulsory. Indeed
a foreign companion fails strictly, the transverse tests at $p$
are imposed in full, and the other height branch cannot be
tight since the axial span exceeds $2.1$. By compactness the
only possible extra normal is $(0,-1,0)$ at $b$ from a
sequence of active height branches at this **same** point,
with rotations tending to $p$. Suppose the dependence uses
this normal with positive coefficient $D$. Removing it gives
$$
                   -A x + D y\ge0
$$
on $B'$ near the point. There must be terms with both signs
of the last component, since otherwise all last components
vanish and no negative first component is available.
These two compulsory inequalities imply
$|t|\le C(x+|y|)$. Every limiting direction of nearby points
of $B'$ satisfies the homogeneous inequality of each fixed
branch in the sequence, hence also $-y\ge0$. The three
bounds on such a direction force $x=y=t=0$, impossible for a
unit vector. This proves both foreign tie assertions once
(2) is established.

## Removing the primary height from the certificate

Suppose no pair (1), (2) exists. The only extra work in
[the localized displacement](ORDERED_EDGES.md#a-localized-change-of-material)
is at inner points $b$ where the original outward certificate
holds but the one with $N^*_b$ fails. There are at most two
such points by the extreme value assertion. We may suppose
both threshold lines meet $B'$ by the original edge theorems.

Fix the small error parameters $0<\tau<\epsilon$ there. For
each exceptional point choose a vector $V$ with $V_X=1$ and
$n\cdot V>-\tau$ on $N^*_b$ by strict separation. Let $M$
be larger than one and than all their norms. Given any small
chart radius $R>0$ they work on small open patches for all
active normals **except** row $j$ partial heights in the open
ball of radius $R$. Indeed the retained families are compact.
Choose $R$ below before choosing the patches. It can be made
arbitrarily small for these same vectors.

For the remaining pairs with $z-w\ge\epsilon$, one endpoint
admits an ordinary vector with pairing greater than $-\tau$
on the original active set. Complete the finite open cover
and form the field $Z_\delta$ exactly as in the edge theorems.
The exceptional patches can be restricted to arbitrarily small
neighborhoods of the inner edge. The ordinary part of the field
always contributes at worst $-\tau$ at an active normal and
the exceptional part has norm at most $M$. The signs of the
$X$ displacements, the unit total displacement on the covered
pairs and the volume estimate (4) there are unchanged. Thus
all transverse tests and the unchanged label $P$ have the
same material estimates as before. In particular the old
switch interpolations in $P$ use the full transverse tests.

## Order with decreasing partial tilt

Assume $Y(o)\ge1\ge Y(b)$. Choose $c\in I$. Put
$C_0=4(M+|c|+2)$. Take a large $D_0$ and let $l=C_0/D_0$.
In the full label $F$, in addition to (5) of the edge proof
make the change
$$
                   x\longmapsto x-D_0r\chi(q) ,                 \tag{3}
$$
with $\chi=1$ in the closed chart ball of radius $R$ and
zero outside the ball of radius $2R$, continuous with values
in $[0,1]$. This change applies **also when $u>r$**.
Interpolate the entire change as before at every switch.
Take $R$ sufficiently small after fixing $D_0$. The larger
constant $D$ in (5) can be chosen after the completed field,
since that part of the change has sources tending to $p$ as
$r\to0$.

Here are the uniform error checks for (3). At a tight
transverse pair of row $j$ its partial tilt derivative is
$Y(o)-Y(b)$ at $p$, nonnegative by the order. At a tight
height branch with inner point $a$ and end witness $m$ the
derivative is $X(m)-X(a)=X(m)$ at $p$. These formulas concern
the excesses. By compactness, on the closed ball of radius
$2R$ at old active data the first derivative is at least
$-\epsilon/D_0$ and the second at least
$X(m)-\epsilon/D_0$. This includes the full tests used in
switch interpolations. The full row $i$ does not change
under (3). The end witnesses in these height tests lie
outside the support of the field by taking $R$ and the
patches small. The same bounds up to $o(1)$ apply to
sequences of initially satisfied tests tending to equality
with the other branch weakly failing in the limit.

For every source in $F$ in the ball of radius $2R$ use a
height cut with depth $C_0 r$ for $X(m)\le l$, tapered to
zero by $X(m)=2l$. Its cost is at most $4 C_0 l r$. This
is the [variable depth cut](END_VARIATION.md#an-end-cut-with-variable-depth)
on a fixed sufficiently small ball. The positive height
derivative of the end field and the bound $1/2$ on axial
derivatives hold uniformly there, and all removed points
are in its working neighborhood for $R,r$ small.

At a limiting source different from $p$ only (3) can be
nonzero. Its transverse cost is at most $\epsilon r+o(r)$.
For a height comparison the angular cost in units of $r$
is at most $-D_0\chi X(m)+\epsilon$. Where the exceptional
material cost is possible we have $\chi=1$, so it is
covered by this decrease for $X(m)\ge l$ and by the cut
otherwise. At limiting sources equal to $p$ the extra
term in the transverse estimate (6) of the edge proof
is nonpositive. For a height comparison in $F$ the extra
term is $-D_0 X(m)$, while (5) costs at most $|c|$ in
these units. The same cut or decrease suffices. At
$X(m)=l$ either estimate works. Interpolations need no
height comparison in this row. Thus the total excess is
at most $4\epsilon r+o(r)$ for fixed parameters.

## Reverse order

Suppose $Y(o)\le1\le Y(b)$ and the first order does not
also hold. Use the reduced full copy
$\overline{S'\setminus P}$ and (8), (10) of
[the reverse order proof](ORDERED_EDGES.md#the-reverse-ordering).
Here no change (3) is made. Choose $R$ so small that on
the punctured reduced full copy in its closed ball
$x>0$. The exceptional vectors are already fixed, but
the patches, the other vectors and $D$ are chosen later.

For the sources with $u\le r$, use (10) without modification.
At $0\le x\le Nr$ the full transverse check from $p$ works
as before for any fixed $N$. At $x\ge Nr$ use a cut of
depth $D' r$ as in the reverse order proof, including $M$
in the height cost. These sources tend to $p$, so the cost
can be made arbitrarily small compared with the disk gain
by taking $N$ sufficiently large after choosing $D$.

For $u>r$ in the closed ball of radius $R$ use a separate
cut of depth $(M+2)r$. The infimum of $x/r$ on these sources
tends to infinity. Otherwise $x\to0$ forces convergence to
$p$ by the strict sign on the punctured compact set and
$u=o(x)$ gives a contradiction. Hence the horizontal
coefficients divided by $r$ also tend uniformly to infinity.
The volume cost divided by $r$ can be made arbitrarily
small by choosing $R$ sufficiently small before the patches.
In detail, take a contrary sequence $R\downarrow0$ and then
$r\downarrow0$ with the ratio bounded away from zero and
$x/r\to\infty$ uniformly. The
[exposed end estimate](EXPOSED_END.md) for these shrinking
balls bounds the upper limit by the area of arbitrarily
thin strips times $2(M+2)$, a contradiction. All joint
cuts use the same end field. This second cut covers every
possible exceptional cost at an unchanged $F$ source,
where the original transverse test failed. If it held, the
transverse estimate itself suffices.

In either order the disk gain is unchanged. Its positive
coefficient is independent of $D_0,R,D,N,\epsilon$ and the
field. Choose $\epsilon$ small enough to absorb the final
scaling, the cut prices below a third of the gain in total,
and the material loss below another third. The result would
have volume greater than $V$. This proves (2).
