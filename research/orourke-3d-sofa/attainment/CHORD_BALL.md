# A forbidden ball for every chord of the convex hull

Let $B$ be a nonempty compact body with a connected marked trace for
the [two rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Write $H=\operatorname{conv}B$. For $a,b\in H$ put
$m=(a+b)/2$ and $L=|a-b|$.

**Theorem.** For every material point $p$,
$$
             L^2\le 1+(2\sqrt 2+2|p-m|)^2.                      \tag{1}
$$
In particular, if $L>3$ the open ball of center $m$ and radius
$$
             r(L)=\tfrac12\sqrt{L^2-1}-\sqrt 2
$$
is disjoint from $B$. The endpoints may lie anywhere in the convex
hull. The point tested against the ball must be in $B$.

## A crossing for a prescribed point

Fix $p\in B$. For rotations $R$ let $F$ and $G$ be the closed tests
$$
   \max_{q\in B}x_q-x_p\le1,\qquad y_p-\min_{q\in B} y_q\le1,
$$
respectively, in rotated coordinates. The marked trace $S$ is covered by
the two closed sets
$$
                    A\cap G,\qquad D\cup(A\cap F).
$$
Indeed the first gate is $F$ or $G$ at $p$ on $A$. The entrance mark
is in the first set and the exit mark in the second. By connectedness
some rotation in $S$ belongs to both sets. On $D$ the full $x$ width
is at most one, which implies $F$. We have found a rotation in
$S\cap A\cap F\cap G$. Reversing the marks gives the same conclusion
at the other bend with $F$ testing $z_p-\min z$ and $G$ testing
$\max y-y_p$. The rotation can depend on $p$.

At the lower crossing take $f=x$, $g=-y$, $h=z$ as orthonormal linear
forms on the material space. The bounds
$$
        f(q-p)\le1,\qquad g(q-p)\le1
$$
and the fixed unit interval for $h(q)$ extend from $B$ to $H$ by
convexity. With $v=a-b$ and $w=2p-a-b$, the two upper bounds at $a,b$
give
$$
      |f(v)|\le 2+f(w),\qquad |g(v)|\le 2+g(w),\qquad |h(v)|\le1 .
$$
Take the Euclidean norm of the first two inequalities and use the
triangle inequality to obtain $\sqrt{f(v)^2+g(v)^2}\le 2\sqrt 2+|w|$.
This proves (1). No parametrization of the trace or selection of the
crossings is required. Connectedness of $B$ has not been used yet.

## Consequences for sections

* Intersect $H$ with a line. If this is a segment of length $s>3$,
  the occupied length on that line is at most
  $$
       s-2r(s)=2\sqrt2+\frac1{s+\sqrt{s^2-1}}<3.
  $$
  Indeed the subinterval of length $2r(s)<s$ about the center is
  forbidden. The last expression decreases strictly from $3$ at
  $s=3$. Shorter segments give the bound $3$ immediately.
  [Parallel sections](FIBER_TAIL.md) gives an integrated improvement
  near $3$ by a different argument.
* For any unit direction write the transverse sections as $H_t,B_t$
  in a common copy of the orthogonal plane. If $d>3$ and both
  $H_{t-d/2}$ and $H_{t+d/2}$ are nonempty, then $B_t$ misses the
  entire open $r(d)$ neighborhood of
  $$
                  (H_{t-d/2}+H_{t+d/2})/2 .
  $$
  Every point of the latter set is a chord midpoint with $L\ge d$.
  More generally, at height $t+e$ for $|e|<r(d)$ the forbidden
  transverse radius is at least $\sqrt{r(d)^2-e^2}$. These exclusions
  can be united before estimating any occupied length or area.
* If $B$ is connected and lies in a unit square tube, every chord of
  $H$ has squared length at most $33$. Indeed some $p\in B$ has the
  same axial coordinate as $m$, since the axial projection of $B$
  is the entire projection of $H$. Then $|p-m|\le\sqrt 2$ by the
  square. Apply (1). This proof assumes the labels. The independent
  [physical diameter argument](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
  justifies reducing physical passages to those labels.

## Using uncertain witnesses

Here are two ways to apply (1) without knowing exact contact locations.

1. Let opposite witnesses have axial coordinates $t_0$ and $t_0+S$
   where $S\ge s>3$. Keep both transverse coordinates fixed and use
   $t_0+s$ for the second height. The ball about this provisional
   midpoint with radius $r(s)$ is still forbidden. The true center
   moves by $(S-s)/2$, and $r(S)-r(s)\ge(S-s)/2$ by strict decrease
   of $s-\sqrt{s^2-1}$. Also $r(L)\ge r(S)$. This argument uses the
   **axial** length in both radii.
2. An equivalent version of (1) is
   $$
        \Phi(a,b,p)=9/4+(a-p)\cdot(b-p)+\sqrt2\,|a+b-2p|\ge0 .
   $$
   This function is convex in each argument separately. For $p$ the
   quadratic term has Hessian $2I$ and for each endpoint it is affine.
   Thus on a product of three polytopes the maximum is attained at a
   triple of vertices, by successive convex combinations. Strict
   negativity on all vertex triples excludes the three witnesses
   simultaneously. This is useful, for example, when the third
   polytope bounds a section that connectedness forces $B$ to meet.
   A negative value at just the three centers is insufficient.

[Lean](ChordBall.lean) checks the closed-cover argument, scalar support
and norm bounds, the clearance and diameter inequalities and the
monotonicity used for sections and uncertain heights. The geometric
interpretation and separate convexity argument are written proofs.
