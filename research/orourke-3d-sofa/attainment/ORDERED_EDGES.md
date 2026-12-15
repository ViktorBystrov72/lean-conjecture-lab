# Two simultaneous obstructions at the height threshold

Use the normalized labels on the whole marked component of a relaxed
maximizer. Work at an unmarked switch of unit widths. Use the
[coordinates of the weak overlap argument](WEAK_HEIGHTS.md#coordinates-and-the-usable-directions),
including a free low point of the full row $i$ and the one-sided
condition $u=\sigma s_i\ge0$ on its full label $F$ near the switch.
Write $P$ for the other label. Assume the full tilt interval $I$ is
nonempty and bounded, so $|v|\le C u$ near the switch in $F$, with
$v=-k_i$. Put $x=k_j$, $U=\sigma Z_j+(1-\sigma)/2$ and
$X=X_j,Y=Y_j$. The argument below needs neither a selection of
components nor a bound on $x/u$.

Fix any [minimal material](LINE_DIRECTIONS.md#removing-a-terminal-segment)
$B'\subset B$ of the same volume, using the old supports of $B$.
Let $\mathcal N_a$ consist of the active inward unit normals at $a$
for the old normalized clauses, including the marks, both transverse
slabs at the switch and both redundant gates, with both branches
active at a tie. Write $e_X=(1,0,0)$ in $(X,Y,U)$ coordinates.

**Theorem.** Suppose the whole faces in row $j$ are ordered by
$$
             Y(o)\ge 1\ge Y(b)\qquad(o\in O_j,\ b\in I_j).       \tag{1}
$$
There are two points of $B'$,
$$
        o=(1,1,z),\qquad b=(0,1,w),\qquad z>w,                   \tag{2}
$$
and two positive numbers $A_o,A_b$ such that
$$
    A_o e_X\in\operatorname{conv}\mathcal N_o,\qquad
   -A_b e_X\in\operatorname{conv}\mathcal N_b.                   \tag{3}
$$
At each point there is a foreign inner branch strictly failing
at the other point. In particular the case
$\max_{O_j\cap\{Y=1\}}U\le\min_{I_j\cap\{Y=1\}}U$ is excluded,
even if the two heights are approached with arbitrarily small
nonzero differences and there is no finite separating tilt.

## A localized change of material

If (3) fails at $b$, for every $\tau>0$ there is a finite vector
$V$ with $V_X=1$ and $n\cdot V>-\tau$ for every active inward
normal there. Separate the compact convex hull from the closed ray
$\{-a e_X:a\ge\tau\}$, with larger pairing on the hull.
The separating vector has nonnegative $X$ component, and if this
component is zero a sufficiently small positive increment preserves
the strict separation. Normalize to get the claim. At an outer
point where (3) fails, the same argument gives $V_X=-1$.

Assume there is no pair satisfying (2), (3). Fix a small
$\epsilon>0$ and take $0<\tau<\epsilon$. In the compact set of
pairs on the two edges in $B'$ with $z-w\ge\epsilon$, each pair
has at least one end admitting the indicated change. Each such
vector works with strict margin on a relatively open neighborhood
of its point by closedness of activity. Take a finite subcover of
the pairs by these endpoint neighborhoods. Shrink these neighborhoods
to compact subsets still covering the pairs by their endpoints.
Use separate neighborhoods near the two edges, disjoint from each
other, the ends and the [free disk](SWITCH_SECTION.md#the-material-to-be-gained).
By a smooth partition of unity with the remaining open set, there
is a smooth field $Z$ on ambient space with the following properties
on $B'$.

* Its $X$ component is between zero and one near the inner edge
  and between minus one and zero near the outer edge. It vanishes
  outside the indicated neighborhoods.
* At every point $a$ and every $n\in\mathcal N_a$ we have
  $n\cdot Z(a)\ge-\tau$. In particular the redundant height
  branch at $b$ is included.
* For each pair just covered, $Z_X(b)-Z_X(o)\ge1$.

The last assertion uses total weight one at each covered endpoint
of the chosen compact subsets. All vectors on the same side have
the same $X$ component. These properties persist on multiplying
by smooth cutoffs equal to one on the edges and zero outside their
$2\delta$ neighborhoods. For the last assertion only the values
on the edges matter. Take cutoffs with derivatives $O(1/\delta)$,
and denote the resulting field by $Z_\delta$.

For fixed $\epsilon,\tau$ and the finite choice of vectors, the
map $a\mapsto a+r Z_\delta(a)$ loses at most
$$
                       C_1\delta r+O_\delta(r^2)                 \tag{4}
$$
of volume on **any** compact subset of $B'$ as $r\downarrow0$.
Indeed it is injective for $r\|D Z_\delta\|_\infty<1$, and its
Jacobian has first-order term $r\operatorname{div}Z_\delta$.
The support has volume $O(\delta^2)$, and the first derivative
is $O(1/\delta)$ with constants independent of $\delta$. This
estimate is useful here because the original rotations to be
changed can be much farther than $O(r)$ from the switch.
Their moving contact points need not lie in an $O(r)$ box.

## The change on the full label

Choose $c\in I$ and a large finite $D>0$. In a small closed chart
ball missing the marks change just $F$ at $0\le u\le r$ by
$$
       (u,v,x)\longmapsto (r,v+c(r-u),x-D(r-u)).                 \tag{5}
$$
Keep the entire $P$ copy and at switches use the segment from
the old point to the image in $P$. Use the image also in $F$.
All sources of (5) approach $p$ uniformly, since $u=0$ on
the local $F$ gives $v=0$ and then $p$ by freeness. In particular
there is no change on the chart rim for small $r$.
This gives a compact connected marked trace by the connected
fibers over the old trace, as in
[the one-label variation](END_VARIATION.md#the-change-of-rotations).

We need a cut only for the height test on $F$. Put $C_2=1+|c|$.
For every original source $q$ of (5), including $p$, require
on the old material
$$
          J_q(m)\ge\min_B J_q+C_2r\,\chi(X(m)).
$$
Here $J_q$ increases from the low end of row $j$, and $\chi$ is a
Lipschitz cutoff equal to one for $X\le C_2/D$ and zero for
$X\ge 2C_2/D$, with values in $[0,1]$. The
[end cut argument](END_VARIATION.md#an-end-cut-with-variable-depth)
gives compact connected survivors in $B'$ containing the free
disk, at cost at most $4 C_2^2r/D$. It applies with a transverse
cutoff in $X$ by the same strictly inward field and the axial
line estimate. Apply the material change (4) to these survivors.

## The three tests

At unchanged poses all normalized differences required on the
changed survivors hold to $2\tau r+o(r)$. In a contrary sequence,
pick the branch initially satisfied against all of $B$ and take
limits of the poses, the preimages and the witnesses. If the other
branch also fails beyond the tolerance, the chosen branch is
active in the limit, and the outer witness is a true support
point of $B$. The same is true for either end of a width.
The field worsens either endpoint by at most $\tau r+o(r)$.
This uses the [restricted endpoint argument](END_PRESSURE.md#restricting-the-endpoints-while-keeping-the-old-supports)
and works even if some of the supports have been removed.

For (5) and the interpolations let $l\in[0,r]$ be the increment
of $u$. At a switch use both full tests on the old material for
the interpolation. In $F$ use its full test and either branch of
the partial gate originally satisfied against $B$.

1. In the full row a limiting tight difference has nonpositive
   angular increment to first order by $c\in I$. Its two material
   endpoints cost at most $2\tau r+o(r)$.
2. In row $j$ consider a transverse difference originally at
   most one. Only a limiting pair $o,b$ on the two faces matters.
   The increment on its moving preimages and images is
   $$
     l\big(U(o)-U(b)-D(Y(o)-Y(b))\big)
       +r\big((Z_\delta)_X(o)-(Z_\delta)_X(b)\big)+o(r).         \tag{6}
   $$
   The field term is nonpositive. Uniformly on the limiting
   face pairs in $B'$, (6) is at most $2\epsilon r+o(r)$ for
   all sufficiently large fixed $D$. Otherwise take $D\to\infty$,
   extract the limiting pair and the ratio $l/r$, and use (1).
   A positive excess of at least $2\epsilon$ forces the ratio
   bounded away from zero, both heights equal to one and
   $z-w\ge2\epsilon$. The field term divided by $r$ is then
   at most $-1$, a contradiction since $z-w\le1$.
3. If the transverse difference at an original $F$ source
   exceeded one, use the original height test for that inner
   point against every point of $B$. A possible failure by
   order $r$ of both new tests has limiting $X(b)=0,Y(b)=1$
   and $Y(m)=0$, by the old transverse width at $p$ and the
   old height inequality. The inward height normal at $b$ is
   active at $p$, so the material cost there is at most
   $\tau r+o(r)$. The end witness has not been displaced.
   The angular height increment is
   $$
                l\big(-D X(m)+c\rho(U(b)-U(m))\big)+o(r)
   $$
   by the [two derivatives](WEAK_HEIGHTS.md#coordinates-and-the-usable-directions).
   If $X(m)\ge C_2/D$ its leading term is nonpositive.
   Otherwise the moving witness has the full cut margin for
   all large indices, covering the increase.

All expansions in the increments have uniform $o(r)$ error
for fixed parameters. None expands the value at the source
itself to error $o(r)$ in terms of its distance from $p$.

## Gain and conclusion

Add the free disk swept out in the negative $X_i$ direction
through a fixed small multiple of $r$. It is unchanged at its
base. The disk has inner margin at least a fixed multiple of
$r$ in every local $F$ pose after the change, up to the
$2\tau r+o(r)$ error of the original material. Indeed compare
to the free low point, using
$v'\in r I+o(r)$ at the images, and use the original margin
proportional to $u$ for unchanged $F$. The fixed point can
be used even if a cut was made, since the comparisons in the
full row use only the original body and the two endpoints,
and it is away from the end cuts and the field. At the local
$P$ poses the low alternative has slack. All other checks are
those of [the free disk addition](SWITCH_SECTION.md#the-material-to-be-gained).
The disk is away from the displacement, so its swept volume
is disjoint from the changed material up to the base.

The gain $g r$ has $g>0$ independent of $D,\delta,\epsilon,\tau$.
Choose $\epsilon$ small enough that scaling by $1/(1+3\epsilon r)$
costs less than $g r/3$, then $\tau<\epsilon$, the field,
$\delta$ sufficiently small in (4), and $D$ sufficiently large
in (6) and for the end cost. The two losses before scaling
can be made less than $g r/3$ together. The diameter still
has strict margin below $M$, and the normalized labels after
scaling give a relaxed passage. This contradicts maximality.

Finally, at each of the two points the asserted combination
pairs negatively with the vector to the other point. An
unconditional wall cannot have negative pairing. Nor can the
redundant height branch at the switch since the two heights
are equal. The other partial height branch is slack as a
clause at the inner edge whenever its transverse branch is
strict, and its height value cannot be tight there since
$H>2.1$. Thus some foreign inner branch fails strictly at the
other point, where its companion must hold. This proves the
theorem. The two simultaneous conditions do not by themselves
exclude such a pair.

## The reverse ordering

**Theorem.** The same conclusions (2), (3) hold for
$$
             Y(o)\le1\le Y(b)\qquad(o\in O_j,\ b\in I_j)         \tag{7}
$$
at the [selected switch](SWITCH_SELECTION.md) under the hypotheses
of [weak height overlaps](WEAK_HEIGHTS.md), still with $I$ bounded.
If (1) does not also hold, then in addition
$$
              x>0,\quad u=o(x)
          \quad\text{on }S'\setminus P\text{ as }q\to p .       \tag{8}
$$

If (1) holds use the first theorem. Otherwise a pair in (7) has
strict height inequality. At every nearby switch except $p$,
$u>0$ by the bounded tilt and the free point. The
[weak overlap theorem](WEAK_HEIGHTS.md) rules out any bounded
subsequence of $x/u$ at switches approaching $p$. Indeed a finite
limit would satisfy the full inequalities
$$
  U(o)-U(b)+k(Y(o)-Y(b))\le0\qquad(o\in O_j,\ b\in I_j)          \tag{9}
$$
by the transverse derivative. A subsequence tending to
$-\infty$ is impossible by the strict height pair. Thus
$x/u\to+\infty$ at these switches.

Take any $m$ in the old end $E=B\cap\{Y=0\}$. Then $X(m)>0$
by (7). For every fixed
$k>1+C/X(m)$ there is no sequence of punctured $F$ points
tending to $p$ on $x=ku$. In fact (9) fails for this $k$,
so some fixed pair fails transversely by a positive multiple
of $u$. If $Y(b)>1$ the height branch fails already at the
limit. If $Y(b)=1$ the height excess against $m$ is
$$
        k u X(m)+v\rho(U(b)-U(m))+o(u)>0 ,
$$
also impossible. By (7) these are all possibilities.
Every point of $S'\setminus P$ tending to $p$ lies in a
shrinking component of $F$ avoiding $p$ and meeting a switch.
The continuous ratio $x/u$ on this component must stay above
$k$ for all sufficiently late indices. This proves (8) and
does not require a rate of approach or a path in the component.

Retain $S'\cap P$ and use for the old full copy only
$\overline{S'\setminus P}$ in $S'$. These are compact labels
covering $S'$. At their intersection both original width
tests hold. Suppose (2), (3) cannot be realized. Use the
same field as before. In (5) change the last coordinate to
$$
                          x+D(r-u).                              \tag{10}
$$
With (7) the bound (6) works with $+D$ in place of $-D$,
by exactly the same compactness argument. In particular it
works at every switch along the interpolation. The full row
and the disk comparisons are unchanged.

Fix $D$ once this estimate holds. Choose a constant $D'$ greater
than the uniform height cost in units of $r$ of (10), including
the material change. If $E$ has zero area, cut to depth $D'r$
at every source. The cost is $o(r)$ by the
[exposed end estimate](EXPOSED_END.md). Thus for a point originally
failing transversely the height test against every survivor
persists. This settles the case of a null end, with no use of (8).

Otherwise take a large fixed $N$ and make that cut only at
sources $x\ge Nr$. Their height forms have horizontal coefficient
of length at least $Nr/2$. The same estimate makes the price
arbitrarily small compared with the fixed disk gain by taking
$N$ large. On the remaining sources with $u\le r$, (8) gives
$$
                      0\le x\le Nr,\qquad u=o(r)
$$
uniformly, including on the closure and at $p$. At their
images we can check the **entire** transverse width of
row $j$ directly. In any potentially failing sequence pass
to a limit $x/r\to\xi\in[0,N]$ and a limiting face pair.
The starting width at $p$ is at most one. Subtracting one
and dividing by $r$, the upper limit of the new difference is
at most
$$
    U(o)-U(b)+(D+\xi)(Y(o)-Y(b))
                  +(Z_\delta)_X(o)-(Z_\delta)_X(b).
$$
The extra term $\xi(Y(o)-Y(b))$ is nonpositive. The rest is
at most $2\epsilon$ by the choice of $D$. No cut is needed
there. We have the same connected replacement and positive
net volume gain as before, proving the theorem.

## A consequence for all bounded full tilt intervals

In the setting of the second theorem, drop (7) and assume
only the original selection, freeness, one-sidedness and
bounded full tilt interval. Then one of (1), (7) must hold.
Indeed use [boundary switches](SWITCH_BOUNDARY.md) with a
row $j$ inner contact of height at most one. The construction
there uses only the compact component finiteness and the colors
constant on components. Since $u>0$ and $|v|\le C u$, the
absence of a finite (9) forces $|x|/u\to\infty$. The full
inequalities at switches order the two whole faces by height.
The restricted height overlap gives a common extreme height
at least one. For the positive sign of $x$, the low inner
contact forces this common height to be at most one. For
the negative sign, pass to a limit of the low inner contact
at a boundary switch and an outer contact there. Their
difference is tight at the moving switch and at most one at
$p$, so the limiting height difference is zero by division
by $|x|$. The same upper bound follows.

Thus (2), (3) are necessary in every such case. There is also
a uniform estimate near $p$ on **all switches**,
$$
                        u=O(x^2),\qquad |v|=O(x^2).             \tag{11}
$$
In fact the fixed pair (2) in the exact unnormalized transverse
form gives, with $t=\sigma s_j=u+\rho vx$,
$$
                  (z-w)t\le \sqrt{1+x^2+t^2}-1
                           \le (x^2+t^2)/2 .
$$
Since $t/u\to1$ and $z-w>0$, this proves (11).
At points of $S'\setminus P$ under (7) without (1), (11)
holds as well. By (8) the height
test on $b$ against a fixed end point with $X>0$ has excess
$xX(m)+o(x)>0$, so the same transverse inequality is compulsory.
