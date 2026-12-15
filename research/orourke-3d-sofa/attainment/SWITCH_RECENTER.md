# Replacing entire small components at a switch

Use the hypotheses of [the component replacement](SWITCH_BARRIERS.md)
and the coordinates of [the profile theorem](THRESHOLD_PROFILES.md).
Let $L$ now denote the **minimum** of the threshold coordinates,
and set
$$
            h(k)=\max_{o\in O_j}\{U(o)+k(Y(o)-1)\}.
$$

**Theorem.** For every $d\in D_j$,
$$
                     h(d)=L=\min_{k\in\mathbb R} h(k).           \tag{1}
$$
Thus the point $(1,1,L)$ in $(X,Y,U)$ belongs to the convex hull
of the outer face. If $D_j$ contains two distinct numbers it
belongs to the actual outer face. In this case $(0,1,L)$ and
$(1,1,L)$ give an actual unit chord. In either case the outer
face has exposed points at heights at most and at least one,
possibly the same point.

The key to this conclusion is an **exact** change of the partial
row on whole small components before making the infinitesimal
volume comparison. The largest rotation in such a component
need not be on the scale of the later cut.

## A strict partial direction would give a new trace

Suppose there is a number $e>0$ such that
$$
 U(o)-U(b)+e(Y(o)-Y(b))<0
 \quad(o\in O_j,\ b\in I_j,\ Y(b)\ge1).                         \tag{2}
$$
Use the chart $(u,w,x)$ with $w=k_i$ and $x=k_j$ of the
[component argument](SWITCH_BARRIERS.md). At a nearby point
of $F$ keep $u,w$ fixed and replace $x$ by $e u$.
Denote the resulting rotation by $f(q)$. It belongs to $F$
for all $q$ sufficiently near $p$, and $f(p)=p$.
In fact row $i$ is unchanged. The strict margin in (2) is
uniform on the compact family. It persists with a smaller
constant if $Y(b)\ge1-\delta$ for some fixed $\delta>0$
and on a neighborhood of the tight transverse pairs with those
heights. Thus at the new rotation every such transverse
difference is at most $1-\gamma u$ for some $\gamma>0$,
by the uniform first-order expansion. Pairs away from the
tight set have a fixed gap. All lower points with
$Y(b)<1-\delta$ have strict height slack at all these rotations.

If $q$ is an old switch sufficiently near $p$, the entire segment
in $x$ between $q$ and $f(q)$ lies in $F$. Indeed at the start
all transverse differences are at most one. At the far end the
high test has margin $\gamma u$. At interpolation weight
$\theta$ the error above the interpolated values is bounded by
$C\theta(1-\theta)u^2$, since $|x|\le C' u$ and the normalized
forms have uniformly bounded second derivatives. This proves
the claim, including at $u=0$. Every such segment and the
image under $f$ of any small component meeting a switch belong
to $S_0$ because $S_0$ is the whole marked component.

Take a small closed ball about $p$ on which all this works and
whose changes are in a chart missing the marks. Take the
selection $S'$ of [the trace lemma](SWITCH_SELECTION.md).
By that lemma every point of $S'\setminus P$ sufficiently
near $p$ has its whole $F$-component in the interior of this
ball, missing $p$. Choose a smaller open ball $O$ giving this
conclusion. Consider all the $F$-components $C$ that meet
$(S'\setminus P)\cap O$. Let $K$ be the closure of their union
together with $p$. A sequence in distinct such components has
component diameters tending to zero. Every new limit therefore
lies in $F\cap P$ in the small closed ball, since each component
meets $P$. The limit could be a switch different from $p$.

Retain all of $S'\cap P$. Retain also the closure of
$S'\setminus(K\cup P)$ in $S'$, with its $F$ label. Call this
second set $A$. It misses $O$. If $q\in A\cap K$ then $q\in P$:
otherwise points in other $F$-components converge to a point
a positive distance from $P$. Their components have diameter
bounded below since they meet $P$, so by finiteness one such
component recurs and contains $q$. This is impossible since
$K\setminus P$ is a union of the non-switch parts of the
chosen whole components.

Replace $K$ by $f(K)$ and all the segments from switches of
$K$ to their images. The new trace is compact, contains the
marks and is connected. For a direct check enlarge the old
trace to $S'\cup K$, which is connected since every chosen
component meets $S'$ and $p\in S'$. It is covered by $K$ and
the retained compact set $A\cup(S'\cap P)$. Over a point of
$K$ take its image, adding its segment and original point if
it is a switch. Over retained points also take the original
point. These fibers are connected, since the overlap consists
of switches. Their graph is compact. A separation of the new
trace would project to a disjoint closed cover of the enlarged
old one with both parts nonempty. The new trace therefore
works exactly on the original body. Assign $P$ on the retained
$P$ set and at $p$, and $F$ on $A$ and the new pieces.
Each assigned set is compact and all intersections carry both
tests. Accidental extra labels need not be assigned.

## A horizontal cut after this change

At every assigned $F$ point sufficiently near $p$ with $u>0$
the ratio $x/u$ is bounded below by a positive constant.
Indeed on $f(K)$ it is $e$, and on a segment it interpolates
between $e$ and an old switch ratio. At the old switches all
limiting ratios lie in $D_j$ with $\min D_j>0$ by
[the two-test theorem](SWITCH_FIBERS.md). The segments keep
$u$ fixed and $A$ misses $O$.

Use the same horizontal cut and interval fibers as in
[the horizontal joins](SWITCH_FIBERS.md#intervals-at-a-fixed-tilt)
on this new trace, keeping the assigned labels. The alternative
to a volume gain is again a failed join at a fixed positive
tolerance times $r$ for every small $r$. All the old arguments
leading to the mixed pair still apply. To check the one step
involving selection, an actual left endpoint with a strict
transverse failure cannot be an original switch or $p$.
It is either the image of a point of a chosen component
or on a segment from a switch. In the first case the image
of the component joins it to a switch by adding a segment.
In the second case the segment itself does so. All these
connections lie in $F$ in $S_0$, avoid $p$ because $u$ stays
positive, and shrink to $p$ along any sequence of the indicated
left endpoints tending to $p$. For images this follows because
the preimages tend to $p$ by the local ratio bounds and
preservation of $u$. No fixed chosen component contains $p$.
A sequence of preimages that are extra switches of the closure
can use their individual segments. The fixed-test separation
thus applies just as before. For moving-test separation the
component is taken in the band of the new trace itself.

The mixed pair would require a negative limiting left endpoint
ratio, a contradiction. There is no $e>0$ satisfying (2).

## The exposing line

For every $d\in D_j$ the strict high inner points have a uniform
gap:
$$
        U(b)+d(Y(b)-1)\ \ge\ U_O+c\qquad(Y(b)>1,\ b\in I_j).
$$
This follows from (1) of [the uniform profile estimate](THRESHOLD_PROFILES.md#uniform-bounds-and-the-end-plane)
at a limiting negative ratio and then increasing it to $d$.
On the threshold the minimum is $L<U_O$. Full feasibility
gives $h(d)\le L$. Strict inequality would give (2) at $e=d$.
If $h(k)<L$ at any other $k$, then on the segment from $d$
toward $k$ convexity gives $h(e)<L$ arbitrarily near $d$.
There $e$ is still positive and the uniform high gap persists,
again giving (2). This proves (1).

At a minimizer the maximizing outer points include heights on
both weak sides of one. Otherwise compactness gives a strict
slope sign near the maximizing set and a small change in the
corresponding direction decreases $h$. On the line
$U+d(Y-1)=L$ a convex combination of the two points at height
one has coordinate $L$. Finally, at an interior point of a
nontrivial $D_j$ every maximizing affine function has slope
zero since $h$ is constant on the interval. Any such actual
maximizer is the required point.
