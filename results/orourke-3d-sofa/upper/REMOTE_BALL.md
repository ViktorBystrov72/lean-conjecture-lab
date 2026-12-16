# Refilling a protected passage with a ball

Write $V(M)$ for the ordinary supremum, $O(M)$ for the open
supremum and $W(M)$ for the relaxed maximum at clear length $M$.
Define
$$
 \beta=(\pi/6)^{1/3}, \qquad w=\frac{M+1}{L+1}.
$$
The constant $\beta$ is the cube root of the volume of a ball of
diameter one. For all $0<M<L$,
$$
 \boxed{\quad O(M)^{1/3}\ \ge\
         wW(L)^{1/3}+(1-w)\beta.\quad}                              \tag{1}
$$
The same estimate holds with ordinary suprema on both sides, including
$M=L$. It quantifies how much volume can be put back after shortening
the gap. In particular
$$
                 M\longmapsto\frac{V(M)^{1/3}-\beta}{M+1}            \tag{2}
$$
is nonincreasing and nonnegative. No continuity of $V(M)$ or ordinary
attainment is required.

## Geometry of the comparison

Take a compact connected body $B$ passing at $L$ and put
$r=(1-w)/2$. The [protected scaling](REMOTE_MARGINS.md#the-cost-of-a-prescribed-margin)
gives $wB$ a motion at $M$ with translation allowance $[-r,r]^3$.
This uses $wL=M+2r$ and includes the endpoint slides.

Use the **same poses** for the larger body $wB+D_r$, with $D_r$ the
closed Euclidean ball centered at zero. This is compact and connected
as the image of a compact connected product under addition. Each
placed point differs from a placed point of $wB$ by a rotated vector
of Euclidean length at most $r$. All its world coordinates therefore
belong to $[-r,r]$. The entrance, corridor and exit predicates hold.
Only this inclusion in the cube is needed, even at an inner corner.

For the volume, Brunn–Minkowski gives
$$
 V(M)^{1/3}\ \ge\ |wB+D_r|^{1/3}
 \ \ge\ w|B|^{1/3}+|D_r|^{1/3}
 =w|B|^{1/3}+(1-w)\beta.                                            \tag{3}
$$
Take the supremum at $L$ and rearrange to get monotonicity in (2).
Fix $M$ and let $L$ grow without bound in (3). Dropping the first
nonnegative term gives $V(M)^{1/3}\ge\beta$. Finally take the right
limit at $M$ and the left limit at $L$ in (2), keeping the two lengths
strictly ordered. The [limit theorem](REMOTE_LIMITS.md#the-two-limits)
gives (1). In particular, if $0<v^{1/3}<wW(L)^{1/3}+(1-w)\beta$,
an open passage of exactly volume $v$ exists at $M$. Equality in
the comparison does not give an open endpoint.

## A uniform bound for the inverse

Use the [critical length and signed radius](REMOTE_FRONTIER.md)
and write
$$
 x(M)=\frac{M}{M+1},\qquad F(M)=\frac{V(M)^{1/3}}{M+1},\qquad
 \chi(a)=x(C(a^3))\ (a>0),\quad \chi(0)=1.
$$
Equation (2) and nonnegativity give
$$
 F(M)-F(L)\ge\beta(x(L)-x(M)), \qquad
 F(M)\ge\beta(1-x(M)).
$$
For $0<a\le b$ with distinct critical lengths take
$C(b^3)<M<L<C(a^3)$. We have $F(L)\ge a$ and $F(M)\le b$.
Approach the two endpoints from within the interval. For $a=0$ use
the second inequality and take $M$ down to $C(b^3)$, possibly zero.
Equal critical lengths give zero difference. This proves
$$
 0\le\chi(a)-\chi(b)\le\frac{b-a}{\beta}\le \frac54(b-a)
                    \qquad(0\le a\le b).                            \tag{4}
$$
Indeed $\pi>3.14$ gives $\beta>4/5$.

At a fixed starting gap $M$ let $e_M(t)$ denote the signed radius
for volume $t^3$, extended to $e_M(0)=1/2$. The formula
$$
 e_M(t)=\tfrac12\big((M+1)\chi(t/(M+1))-M\big)
$$
gives the gap-independent bound
$$
  0\le e_M(a)-e_M(b)\le\frac{b-a}{2\beta}\le\frac58(b-a)
                       \qquad(0\le a\le b).                         \tag{5}
$$
For instance, a rational approximation to the cube root of the target
volume with error $\eta$ adds at most $5\eta/8$ to the
[table error](REMOTE_ENCLOSURES.md#a-table-for-all-gaps) for the radius.
A negative signed radius means that the target fails even for the
relaxed problem.

## The compact-set inequality used in (3)

Here is the full argument for nonempty compact subsets $A,B$ of
$\mathbb R^3$. Put $G(a,b)=(a^{1/3}+b^{1/3})^3$. We prove
$$
                      G(|A|,|B|)\le |A+B|.                         \tag{6}
$$
If one volume vanishes, a translate of the other set lies in the sum.
Assume henceforth that both volumes are positive.

For axis-parallel boxes of side vectors $u,v$ the sum has side vector
$u+v$. Expand its volume. The three terms of degree two in $u$ have
sum at least $3(\prod u_i)^{2/3}(\prod v_i)^{1/3}$ by AM–GM.
Interchange $u,v$ for the remaining three mixed terms. This gives (6).

A finite grid here is a binary tree. Leaves are closed boxes or the
empty set. An internal node is the union of its children on opposite
closed sides of a coordinate plane. The common plane has volume zero.
Clipping a grid to a closed coordinate half-space gives a grid with
the same number of leaves, allowing empty leaves.

Use strong induction on the total number of leaves of two grids.
Unless both are leaves, exchange the sets as needed and split $A$
at its root plane $x_i=s$ into $A_-,A_+$. If either child has
zero volume apply induction to the other child and $B$. Otherwise
put $\lambda=|A_-|/|A|$. Cut $B$ by a parallel plane $x_i=t$ so
$|B_-|=\lambda |B|$. Such a plane exists since the volume on the
lower side varies continuously from zero to $|B|$. In a containing
cube of side $d$, moving the plane by $h$ changes that volume by
at most $d^2|h|$.

The sums $A_-+B_-$ and $A_++B_+$ lie on opposite closed sides of
$x_i=s+t$ in $A+B$. Their volumes add. Induction on the two pairs
and homogeneity of $G$ give contributions at least
$\lambda G(|A|,|B|)$ and $(1-\lambda)G(|A|,|B|)$, proving (6) for grids.

Finally let $U$ be any open neighborhood of the compact sum. By
compactness, sufficiently small uniform neighborhoods of the two
sets have sum contained in $U$. Enclose each set in a box, bisect
repeatedly in all three coordinates and keep the closed leaves
meeting that set. This gives outer grids $X,Y$ with $X+Y\subset U$.
Consequently $G(|A|,|B|)\le G(|X|,|Y|)\le |U|$. Outer regularity
proves (6).

## Planar midpoints and half-differences

Suppose $A,B,C$ are compact plane sets, $A,B$ are nonempty and
$(A+B)/2\subset C$. Set $a=\sqrt{|A|_2}$ and $b=\sqrt{|B|_2}$.
The prisms $[0,a]\times A$ and $[0,b]\times B$ have volumes $a^3,b^3$.
Their sum is contained in $[0,a+b]\times 2C$. By (6),
$$
      (a+b)^3\le 4(a+b)|C|_2,\qquad
      (a+b)^2\le 4|C|_2.                                         \tag{7}
$$
The last inequality also holds if $a+b=0$. Consequently
$|A|_2 |B|_2\le |C|_2^2$, a conclusion valid even for an empty input.
If $C$ contains $(E-E)/2$ for a measurable plane set $E$, use
$A=K,\ B=-K$ for every compact $K\subset E$. Inner regularity gives
$|E|_2\le |C|_2$ without having to measure the difference set.
These are the two area comparisons used in the
[layer argument](REMOTE_LAYERS.md#centering-and-comparing-the-two-marks).

## Replay

The [combined checker](verify_exposure.py) includes these Lean proofs.

* [RemoteBoxSum](RemoteBoxSum.lean), [RemoteBoxCut](RemoteBoxCut.lean),
  [RemoteBoxGrid](RemoteBoxGrid.lean) and [RemoteBrunn](RemoteBrunn.lean)
  prove (6) for arbitrary nonempty compact subsets, including the
  measure-zero cases.
* [RemotePlaneSum](RemotePlaneSum.lean) proves (7), the product and
  half-difference inequalities, the symmetric-pair area bound and
  its product premise for sections with one coordinate compressed.
* [RemoteBallFill](RemoteBallFill.lean) supplies the exact volume of
  the ball, the pose argument and the volume comparison for a witness.
* [RemoteBallSlope](RemoteBallSlope.lean) gives (1)–(5), using the
  general inverse comparison in [RemoteModulus](RemoteModulus.lean).
  The statement for (5) in Lean bounds $2\beta$ times the radius
  difference. All these results are independent of the numerical
  upper bounds on the distant value.
