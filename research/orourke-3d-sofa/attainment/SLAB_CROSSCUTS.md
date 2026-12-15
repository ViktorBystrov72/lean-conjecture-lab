# No separating crosscuts above a nondegenerate contact curve

Under the hypotheses of [the contact curve estimate](SLAB_CURVES.md)
suppose $\Delta>0$ on the parameter interval. We remove **all**
graph and slope conditions on the approaching sets in the
[strip comparison](CURVE_STRIPS.md). Only the lower, limiting
curve and its two contact selections need the regularity in
that estimate. This is a result about a patch of full slab
tests, with strict bending-plane gates as specified there.

Use relative coordinates $(s,t)$, meaning the slope
$(s,f(s)+t)$ in the original chart. In particular $t=0$ is
the limiting curve. Call a slope forbidden when $C+D>w$, and
allowed otherwise. All these comparisons use the original
material.

**Theorem.** Fix a closed parameter interval $I$ of positive
length in the patch, with room at both ends. There cannot be
simple compact arcs of forbidden points in
$I\times(0,\epsilon)$ joining the two vertical sides for
arbitrarily small $\epsilon>0$.

In particular a sequence of compact connected sets of allowed
slopes cannot cross from left to right in this thin strip
while staying in different local components of the allowed
set from the lower curve. We prove this implication at the
end. Reflection of the vertical coordinate gives the same
result below the graph.

## The two estimates used in the proof

We can shorten $I$ once at the beginning. From a crossing of
a larger interval, take the part between a last visit to the
new left edge and a first following visit to the new right
edge. Use an interval short enough for the strict gate
trivialization and the separation and bi-Lipschitz properties
of the two material curves in [the comparison](CURVE_STRIPS.md#disjoint-gains-and-the-comparison).
All constants will be uniform on this fixed interval, also
when the estimates are applied to much smaller subintervals.

Choose $A>0$ small and $L>0$ with
$$
             \sup_{I,\,i=C,D}|l_i|/a_i<L<1/A.
$$
Use strict inequalities also on a slightly extended interval.

**An addition.** Let $d>0$ be an $A$-Lipschitz function on
$I$. At any $x\in(a,b)\subset I$ with
$$
       r=d(x),\quad \min(x-a,b-x)>Lr,\quad
       (x,r)\text{ of width at least one},                      \tag{1}
$$
one can add a box of volume at least $c r^4$, outside the old
material, satisfying the fixed clauses and every original
moving support bound except possibly those with
$$
                    a<s<b,\qquad 0<t<d(s).
$$
The box lies within distance $K_0r$ of one of the two selected
contacts at $x$. This holds for all sufficiently small $r$.
It is [the gain at a center](CURVE_STRIPS.md#a-gain-at-a-center).
For clarity, the only uses of the upper graph there are the
positive excess in (6), supplied by **at least** unit width
in (1) here, and the estimate (9) on the retained slopes.
The latter follows from $d(s)\ge r-A|s-x|$. There is no need
for the upper graph to be allowed in this addition estimate.
It is only an assertion about the material tests before
reconnection.

**A length bound for an allowed graph.** Suppose every
vertical above $I$ has forbidden points arbitrarily close to
zero. On any closed subinterval $[a,b]$ where the graph of
$d$ is allowed and $\max_I d$ is sufficiently small,
$$
                 b-a\le K_1\max(d(a),d(b)).                     \tag{2}
$$
To see this use $g=d$ in [the strip argument](CURVE_STRIPS.md#choosing-where-to-cut),
taking a slightly larger Lipschitz constant in its majorant
so that (3) there still holds. The forbidden points ensure
that its $m$ is positive at every parameter. There is no need
to extend the upper graph past $a,b$. Only the lower graph is
used beyond the ends for the two extra normals. The argument
through (12) gives
$$
 \int_a^b h^3\le K_2(h(a)^4+h(b)^4),\qquad b-a\le K_3\max h
$$
with $0<h\le d$ on $[a,b]$ and uniform Lipschitz bound on $h$.
If the maximum exceeds twice the larger endpoint value, a
subinterval of length at least a fixed multiple of that maximum
has $h\ge \max h/2$, by the Lipschitz bound. The integral
inequality then bounds $\max h$ by a constant times the
larger endpoint value. This proves (2).

## A lower graph taken from a forbidden arc

Suppose the forbidden arcs in the theorem exist. In particular
every vertical over $I$ has forbidden points arbitrarily close
to zero, as used for (2). Fix one sufficiently thin arc $J$.
Use
$$
             d(s)=\min_{(v,y)\in J}\big(y+A|s-v|\big).           \tag{3}
$$
It is positive, $A$-Lipschitz, and at most $\epsilon$, since
the horizontal projection of $J$ covers $I$. Its graph lies
weakly below the entire arc, even if the arc runs back and
forth. Any minimizing $(v,y)$ satisfies
$$
                  y=d(v),\qquad |s-v|\le d(s)/A .               \tag{4}
$$
This follows from the triangle inequality and positivity.
The open vertical segment from $(v,0)$ to $(v,y)$ misses $J$.

Consider the compact set
$$
          F=\{x\in I:(x,d(x))\text{ has width at least one}\}.
$$
Our main estimate is a packing bound. For every $0<R\le\epsilon$,
the number of points of $F$ with
$$
                       R/2<d(x)\le R                            \tag{5}
$$
and pairwise distances greater than $K_4 R$ is bounded by a
constant $K_5$. Here $K_4$ is a fixed sufficiently large
constant. The bound does not depend on $R$ or on the arc.

Take any such list with at least three points. For its leftmost
and rightmost members choose minimizing points of $J$ by (3).
Write these as $(a,d(a)),(b,d(b))$ in that order. We have
$a<b$ by (4) if $K_4>2/A$, and both heights are at most $R$.
The open vertical segments from the lower graph to those two
points miss $J$. Use the simple subarc of $J$ between the two
points, the two vertical segments and the lower graph between
$a,b$ to make a Jordan curve. Its bounded interior $U$ is in
$I\times(0,\epsilon)$ and contains
$$
                   \{(s,t):a<s<b,\ 0<t<d(s)\}.                 \tag{6}
$$
Indeed each such vertical starts on the interior side just
above the lower edge and sees no other part of the boundary
before height $d(s)$. This reasoning does not require that the
subarc stay horizontally between $a,b$. The Jordan curve is
first considered in the relative coordinates, then taken into
the slope chart by the coordinate homeomorphism.

Erase all moving tests inside $U$. On the vertical side over
$a$ use a connection from the lower graph to the **highest
used slope** of $W$ on that side up to $d(a)$. This maximum
exists by compactness and presence of the lower graph in $W$.
It is strictly below $d(a)$ since the latter endpoint is
forbidden. Do the same at $b$. The network is just those two
connections joined by the lower graph between $a,b$. All used
slopes on the Jordan boundary belong to the network, since
the entire curved upper part is forbidden.

As in [the strip replacement](CURVE_STRIPS.md#choosing-where-to-cut)
use the whole network as the replacement fiber at every source
rotation over $\overline U$, preserving the free angle and the
sign of the normal. Use the identity off $\overline U$.
The relation is compact because the network contains all
original boundary slopes. Its fibers are connected. The
strict gate and the two marks have the same protection as
before. The connections have length at most $R$ and both
endpoints are retained. The
[transverse connection lemma](SLAB_STRIPS.md#a-transverse-connection)
therefore bounds the lost volume on imposing both connections
by $K_6 R^4$, for any trial set obeying the retained tests.
A zero-length connection costs nothing.

Each remaining point of the list is strictly between $a,b$ and
meets (1), using (4) and $K_4>L+1/A$. Take the boxes of the
addition estimate. They meet all retained tests by (6), and
they are pairwise disjoint for sufficiently large fixed $K_4$
by the two bi-Lipschitz contact curves and their separation.
Use the old material and all these boxes together as the trial
set for the two connections. The
[local component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
applies as before: removed slopes are within a vanishing distance
of the retained lower curve and added planes converge to its two
support planes. The network lies in a fixed sufficiently small
patch. All surviving material and gains are therefore available
in one compact connected competitor. The constants and the
smallness requirement on $\epsilon$ are independent of the
number of boxes and the cuts, since the boxes are uniformly
within $K_0\epsilon$ of the contact curves. If the list has $m$
members, maximality gives
$$
                         (m-2)c(R/2)^4\le K_6 R^4 .
$$
This proves the packing bound.

## Covering the interval

Adjoin the two ends of $I$ to $F$, calling the result $F_0$.
By (2) every component of $I\setminus F_0$ has length at most
$K_1$ times the larger value of $d$ at its two endpoints.
Indeed the graph is strictly allowed on the open interval,
so apply (2) on compact subintervals and pass to the endpoints.
It follows that the intervals centered at $x\in F_0$ of radii
$(K_1+1)d(x)$ cover $I$.

For each $R=2^{-j}\epsilon$, $j\ge0$, take a maximal family
of $K_4 R$-separated centers satisfying (5), using strict
separation. At most $K_5+2$ centers are needed by the packing
bound. Enlarging their intervals to radius $(K_1+1+K_4)R$
covers all contributions from that range. Summing lengths
gives
$$
                   |I|\le 4(K_5+2)(K_1+1+K_4)\epsilon .
$$
This is impossible for a fixed interval and arbitrarily thin
forbidden arcs. This proves the theorem.

## From components to crosscuts

Suppose compact connected subsets of the allowed set cross
the interval above the lower curve in heights tending uniformly
to zero, and cannot be joined to the lower curve by a connected
subset of the allowed set in this patch. In a closed rectangle
$I\times[0,\epsilon]$ containing such a crossing strictly below
its top there is no allowed continuum joining bottom to top.
Such a continuum would meet the left-to-right crossing by
planar separation, and their union would give the forbidden
connection.

For completeness, a closed subset of a rectangle with no
bottom-to-top continuum has a path in its relative complement
joining the left and right sides. Use a grid of closed cells of
vanishing mesh, marking the cells that meet the closed subset.
An eight-neighbor marked chain between bottom and top for
arbitrarily fine grids would give a connecting continuum by
Hausdorff convergence of the unions. Otherwise there is a
four-neighbor chain of unmarked cells between left and right.
One way to see the discrete alternative is to add a marked
bottom row, and trace the upper boundary of the marked cells
reachable from that row by corner or side adjacency, keeping
diagonally touching marked cells joined at ambiguous vertices.
The unmarked cells along the separating boundary are consecutive
by side adjacency, inserting an extra unmarked cell at a turn
around a marked corner if needed. Equivalently use the ordinary
Hex lemma after triangulating each square of cell centers by
choosing a diagonal between marked centers whenever possible.
Any diagonal step of the unmarked chain can then be replaced
by two orthogonal steps through an unmarked center. Indeed
otherwise the other two centers were both marked and their
diagonal would have been chosen. Connecting centers and extending
to the corresponding edges gives a polygonal crossing. The
same grid argument, or Jordan separation applied to a polygonal
approximation separated from the other compact set, gives the
intersection property of perpendicular continuum crossings.

Apply this fact to the closed allowed set. The bottom is all
allowed. The top can be avoided by moving the polygon slightly
into the rectangle, using compactness in the relatively open
complement. Erasing loops yields a simple forbidden arc as in
the theorem, a contradiction.

This proves the exclusion for arbitrary approaching continua
under the stated contact hypotheses. The
[chord argument](PAIRED_CHORDS.md) permits restriction to a
subinterval of positive $\Delta$ when its regularity hypotheses
hold. The result does not supply the smooth paired curve itself,
and concerns no accumulation involving a tight bending-plane
gate.
