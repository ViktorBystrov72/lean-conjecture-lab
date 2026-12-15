# Selecting a trace that avoids one component

Let $S_0$ be a compact connected metric space covered by two closed
labels $A,D$, and let $K=A\cap D$. Mark $a\in A$ and $b\in D$.
Assume that each label has only finitely many components of diameter
at least $\delta$ for every $\delta>0$. Color points red if a
finite chain of connected sets in the labels joins them to $a$,
and blue otherwise. Consecutive sets in a chain must intersect.
Suppose $b$ is blue.

**Selection theorem.** There exist a switch $p\in K$, a label $F$
with other label $P$, and a compact connected subset $S'$ containing
$a,b,p$ with the following properties.

1. Switches of the opposite color to $p$ approach $p$ in $S_0$.
2. Every $q\in S'\setminus P$ belongs to a component of $F$
   different from the component of $p$.
3. As such $q$ approach $p$, their components in $F$ shrink to
   $p$. Each contains a switch, and none contains $p$.

The components in (2) and (3) are taken in the original labels on
$S_0$. The switches in (1) and (3) need not lie in $S'$.
There is also a quantitative conclusion. For every fixed integer
$N$, all sufficiently close points of $S'\setminus P$ require
more than $N$ connected pieces to reach $p$ in the two labels,
counting absence of any such chain as infinite distance.

For a relaxed maximizer take $S_0$ to be the
[whole marked component](COMPONENT_TRACE.md) and restrict the
labels to it. If in addition the components of each label are path
connected, red means reachable by a finite chain of paths in the
labels. Without that extra assumption the hypothesis on $b$ describes
infinite [transfer count](BRANCH_BUDGET.md).

## Finite approximations

For a sequence $\epsilon_n\downarrow0$ partition each label into
its $\epsilon_n$-chain classes. Within one class any two points can
be joined by a finite sequence in the label with each step shorter
than $\epsilon_n$. The classes are relatively open, hence form a
finite clopen partition by compactness. Every connected component
is contained in a class. Conversely any fixed clopen partition
into two parts is refined by the chain classes for large $n$, by
positive distance between the two nonempty parts.

Form the finite bipartite graph on the two lists of classes, with
an edge for each nonempty intersection. It is connected because
a disconnection would separate $S_0$ into disjoint compact sets.
Choose a shortest path from the $A$-class of $a$ to the $D$-class
of $b$. It repeats no vertex and has no edge joining nonconsecutive
vertices. For each edge of this path choose one actual switch in
the intersection. Take a subsequence on which these nonempty finite
sets of switches converge in Hausdorff distance to $H\subset K$.

Some $p\in H$ is a limit of switches of $H$ of the opposite color.
Indeed, otherwise the red and blue parts of $H$ are both compact.
In each label separate these two parts by a clopen partition, adding
$a$ to the red part in $A$ and $b$ to the blue part in $D$.
This is possible since no component meets both colors, by the
[compact separation lemma](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#compact-labels-and-a-finite-joining-lemma).
The two partitions agree on $H$. Their disagreement set in $K$
is compact and misses $H$, so for large $n$ they agree at every
chosen switch. Since each vertex then lies on one side of its
partition, the side is constant along the path, contradicting
the two marks.

For each of a sequence of opposite-color switches $q_j\in H$
approaching $p$, separate $q_j$ from $p$ by a clopen partition
in each label. For sufficiently large $n$ a chosen switch within
$1/j$ of $q_j$ lies on the $q_j$ side of both partitions, and
the chain classes refine them. Choosing increasing such $n$ gives
a subsequence with distinguished edges $e_n$ whose chosen switches
$z_n$ tend to $p$. Neither vertex of $e_n$ is the class of $p$
in its label.

## Omitting one vertex

Realize each path by short chains within its successive vertices,
using the chosen switches for the changes of label. We may modify
these chains to have mesh tending to zero while omitting the class
of $p$ in one label and still visiting $z_n$.

If either class of $p$ is missing from the path this already holds.
Otherwise the two classes of $p$ are consecutive since they meet
at $p$ and the path has no chord. Both occur on the same side of
$e_n$. Traverse the path in the direction that encounters $e_n$
first. Keep the path up to $z_n$, then take a step from $z_n$
to $p$ in the label of the **later** of the two classes of $p$.
Join $p$ inside that class by a short chain to the next selected
switch, or to the terminal mark if this is the last class.
Keep the rest of the path. The exceptional step has length
$d(z_n,p)\to0$. The earlier class of $p$ is omitted. Reversal,
if used, has no effect on the set of visited points.

Pass to a subsequence with the same omitted label $F$ and a
Hausdorff limit $S'$ of the finite sets of visited points. This
limit contains the marks and $p$. It is connected since any
separation would leave two disjoint neighborhoods a positive
distance apart, both visited and together covering each sufficiently
late chain. Every visited point assigned to $F$ is outside the
$F$-component of $p$. A point visited only in $P$ may also belong
to $F$.

## Passing to components

Each component of $F$ meets $K$. Otherwise it has a clopen
neighborhood in $F$ missing $K$, and this neighborhood and its
complement in $S_0$ are disjoint nonempty compact sets. Here $F$
cannot be all of $S_0$, by the color of $b$.

For $q\in S'\setminus P$ take visited points converging to $q$.
Eventually they are assigned to $F$ and lie at distance at least
$d(q,P)/2$ from $P$. Their $F$-components therefore have diameter
at least this much. Only finitely many such components exist.
One recurs along a subsequence and is closed, so contains $q$.
It cannot contain $p$. This proves (2). The same finiteness shows
that the diameters of these components tend to zero as $q\to p$,
since otherwise one closed component missing $p$ would accumulate
at $p$. This proves (3).

## Bounded chains cannot occur arbitrarily close

Use the graph whose vertices are actual components of the labels
and whose edges indicate nonempty intersection. Each vertex maps
to the vertex of its label in the finite graph containing it.
An edge maps to an edge. In particular all vertices within $N$
edges of the $P$-component of $p$ map to vertices within $N$
edges of the $P$-class of $p$.

Only finitely many such $F$-components can meet $S'\setminus P$,
in fact at most $2N+1$. For any finite list of distinct ones
choose a point of $S'\setminus P$ in each. Along the defining
Hausdorff sequence each point is approximated by visited points
eventually in its **own** $F$-component. This follows from the
positive distance to $P$ and finiteness argument above. All these
components map to distinct vertices for large indices, by pairwise
clopen separation. These vertices were all on the original shortest
path, since the modification introduces no new $F$-vertex. The
distance along a shortest path between the first and last such
vertex is at most $2N$, by going through the $P$-class of $p$.
This proves the bound. None of the finitely many components
contains $p$, so their union misses a neighborhood of $p$.
A chain of $N$ connected pieces from a point of $S'\setminus P$
to $p$ puts its $F$-component within $N$ edges of the indicated
$P$-component, including a possible final change at $p$.

The same counting argument applies to $P$-components meeting
$S'\setminus F$. In that case the component of $p$ itself may
occur, and it is the only possible exception near $p$ for a
fixed bound. If a visited $P$-vertex comes from the exceptional
step it is the $P$-class of $p$ on the original shortest path.

The theorem does not require a choice of parametrization for the
selected trace. Its purpose is to keep a connection to a switch in
the punctured neighborhood when cutting the trace at a small slope.
See [the barrier argument](SWITCH_BARRIERS.md).
