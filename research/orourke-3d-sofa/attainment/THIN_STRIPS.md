# A comparison with different powers for the gains and costs

This is the covering argument used for the
[smooth contact comparison](CUBIC_CONTACTS.md). The cost of
two connections can be much larger than the gain at a single
site. The estimates must then use the original separating arc
and the allowed parts of its lower envelope together.

We use a plane with coordinates $(x,h)$, a fixed closed interval
$I$ of positive length and a small strip $h>0$ over $I$. The
bottom $h=0$ is allowed. An open set of forbidden points is
given by $g>0$ for a continuous function $g$. The sets $g\le0$
and $g\ge0$ may overlap. Suppose there are simple forbidden arcs
crossing from left to right over $I$ within $0<h<\epsilon$
for arbitrarily small $\epsilon>0$. By taking a subarc, assume
only the ends touch the vertical sides. In particular each
vertical has strictly forbidden points arbitrarily close to zero.

Fix $A=1/2$ and $A_1=1$. Let $L\ge1$ and $K>2L+2$ be fixed.
For a function $u>0$ of Lipschitz constant at most $A_1$ over an
interval $[a,b]$, call $(x,r)$ eligible for that interval when
$$
      a+Lr<x<b-Lr,\qquad 0<r\le u(x),\qquad g(x,r)\ge0.
$$
Consider lists of eligible points with $R/2<r\le R$ and
horizontal separations $>KR$. Suppose the following comparisons
hold uniformly at sufficiently small heights. Here $p>0$,
$0\le\lambda<1$, and $C$ is fixed. Suppose some $\alpha\in(0,1)$
satisfies
$$
          p(1-\alpha)<1-\lambda,\qquad
          \alpha\lambda<1-\lambda .                             \tag{A}
$$
For example $p=6,\lambda=1/2,\alpha=37/40$ work, as do
$p=5.996,\lambda=0.511$ with the same $\alpha$.

* If the graph of $u$ is allowed, a list of $m$ points satisfies
  $$
                m R^{p+\lambda}\le C\big(u(a)^p+u(b)^p\big).     \tag{1}
  $$
* Given a forbidden arc $J$ as above, put
  $$
         d(x)=\min_{(v,y)\in J}\big(y+A|x-v|\big).
  $$
  Take $u=d$ and any two ordered parameters $a<b$ where
  $(a,d(a)),(b,d(b))$ are on $J$. Then (1) holds also for
  this list, with the region bounded by the two cuts down to
  height zero, the bottom between the cuts and the subarc of
  $J$ between the two points.

**Lemma.** These comparisons contradict the existence of the arcs.
The right-hand side of (1) is independent of the number of points.
The heights $r$ can be below the function used for the comparison.

## An estimate on an allowed piece

Suppose $d$ is allowed on $[a,b]\subset I$. On that piece set
$$
 m_0(x)=\max\{h:0\le h\le d(x),\ g(x,h)\ge0\},\qquad
 u(x)=\max_{v\in[a,b]}(m_0(v)-A_1|x-v|).                        \tag{2}
$$
The maxima exist by compactness and upper semicontinuity.
We have $0<m_0\le u\le d$, the function $u$ is $A_1$-Lipschitz
and its graph is allowed. Indeed $m_0>0$ by the forbidden points
on each vertical. If $g(x,m_0(x))>0$ then $m_0(x)<d(x)$ and
one could increase $m_0(x)$. At a maximizer $v$ in (2),
$u(v)=m_0(v)$ by the triangle inequality. We call these
parameters, or any with $u(v)=m_0(v)$, centers. Each point
$x$ is within $u(v)/A_1$ of a center realizing (2) there.

For one dyadic range $R/2<u(v)\le R$, the union of intervals
of radii $u(v)/A_1$ centered at **all** these centers has length
at most
$$
                               C_1 R^{1-\lambda}.                \tag{3}
$$
Take any list with separations $>KR$. Use its two extreme
members for the cuts in (1), applied to the restriction of $u$.
If the list has at least three members, all its intermediate
members are eligible, so the cardinality is at most
$2+2C R^{-\lambda}$. A maximal list, enlarged by $KR+R/A_1$,
gives (3). We may assume all heights are below one. No endpoint
bound on $u$ over the original piece was used.

## The points of the lower envelope with $g\ge0$

For the arc $J$ write
$$
                       F=\{x\in I:g(x,d(x))\ge0\}.
$$
The function $d$ is positive, at most $\epsilon$, and
$A$-Lipschitz. Every minimizing $(v,y)$ for $x$ satisfies
$y=d(v)$ and $|x-v|\le d(x)/A$. The vertical cuts in the
second comparison meet the arc only at their upper ends.
The Jordan region contains all $a<x<b,\ 0<h<d(x)$, as in
[the crosscut argument](SLAB_CROSSCUTS.md#a-lower-graph-taken-from-a-forbidden-arc).

In the range $R/2<d\le R$, the points of $F$ admit a cover
by $C_2 R^{-\lambda}$ intervals of radii $K_0R$ for a fixed
$K_0$. Indeed use a separated list as before, increasing the
separation to $K_0R$ with $K_0>K+2/A$. Use minimizers for its
two extreme members to place the cuts. All intermediate members
are eligible for $d$, and the cuts have heights at most $R$.
This proves the bound by the second comparison. We can increase
$K_0$ by any fixed factor. In particular enlarging each such
range by $O(R)$ costs length $O(R^{1-\lambda})$.

## Combining the two estimates

A component of $I\setminus F$ has an allowed graph $d$ on its
closure. Use (2) on each such component closure separately.
There are at most two end components touching ends of $I$,
which can be treated by (3). We must account for the other
components without summing a fixed loss once per component.

Choose $\alpha$ as in (A).
Consider one dyadic range $R/2<u(v)\le R$ in **all** the other
components. Write $H=R^\alpha$. All constants in what follows
are independent of $R,J$.

First consider components with at least one endpoint $w$ such
that $d(w)>H$. The endpoints in question belong to $F$, with
$g(w,d(w))=0$, so $u(w)=d(w)$ on the component closure.
For small enough $R$, $R<H/4$. A component contributing a
center in the given range then has length at least
$d(w)/(2A_1)$ by the Lipschitz bound on $u$. Group these
components by $D/2<d(w)\le D$. Each contributes a disjoint
interior interval of length $D/(4A_1)$ adjacent to its chosen
endpoint. The preceding cover of $F$, enlarged by $D/(4A_1)$,
therefore bounds their number by $C_3 D^{-\lambda}$. Summing
over dyadic $D$ down to $H$ gives at most
$C_4(1+|\log R|)H^{-\lambda}$ components, allowing for
$\lambda=0$. By (3), the contribution at scale $R$ has length
at most
$$
                     C_5(1+|\log R|) R^{1-\lambda-\alpha\lambda}.
$$
The exponent is positive by (A).

Now consider all remaining components, both endpoint heights
at most $H$. If any such component is present take $x_-,x_+$
to be the first and last members of the compact set
$F\cap\{d\le H\}$. Use minimizers for these two parameters on
$J$ as cut locations. They differ from $x_-,x_+$ by at most
$H/A$ in absolute value and have heights at most $H$.
All contributing centers lie between $x_-,x_+$. Those within
$H/A+(L+1)R$ of either extreme, together with their covering
intervals, cost $O(H)$ in length. This covers everything if
the cuts are out of order or coincide. Otherwise all remaining
centers are eligible for the **same two cuts**, since their
heights $r=u(v)=m_0(v)$ are at most $d(v)$ and $g(v,r)=0$.
Their covering intervals have total union length at most
$$
                      C_6 R^{1-p-\lambda}H^p
$$
by (1) and a maximal separated list. This exponent is positive
by the choice of $\alpha$.

Sum these bounds for $R=2^{-j}\epsilon$, $j\ge0$. Every term
is a positive power of $R$ times at most $C_7(1+|\log R|)$.
Their sum tends to zero as $\epsilon\downarrow0$. The same
holds for the cover of $F$ and the at most two end components.
This covers $I$ by (2), contradicting its fixed positive length.
