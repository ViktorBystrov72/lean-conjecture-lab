# A convergent series of inverse slopes

13 December 2026 · [Lean examples and audit](Audit.lean) · [Reproduction](choices.md#reproduction)

Use the shortcut $T(2x)=x$, $T(2x+1)=3x+2$. A path with labels $(t,d)$ takes $t$ steps, with $d$ odd inputs before the endpoint. Its slope is $3^d/2^t$. For each positive target $y$ prime to three let $C_d(y)$ be the [least time](savings.md#exact-cost-and-least-period) to reach $y$ with exactly $d$ odd inputs, over all positive starts. Write

$$
A_d(y)=\frac{3^d}{2^{C_d(y)}},\qquad
H(y)=\sum_{d=0}^\infty A_d(y),\qquad R(y)=\frac{H(y)}{y+1}.
$$

The empty path contributes $A_0(y)=1$. Each $A_d$ takes the **largest** slope at that depth, irrespective of how many paths have that slope. It depends only on $y\bmod 3^d$. We use $H$ locally for this sum.

* The series converges at **every** fixed positive integer prime to three, including periodic points. In particular $C_d(y)-d\log_2 3\to+\infty$ at every such $y$.
* At each point of a positive cycle, $H(y)\ge 3y+1$. There is equality exactly when every odd point of the cycle is [primitive](primitive.md). This requires every segment starting at an odd point to have the shortest possible time at its odd count and target.
* Off the periodic points, the positive limits of $R(y_j)$ for $y_j\to\infty$ are precisely the limits on escaping orbits. Only finitely many of those values can exceed any fixed positive threshold. Each is a sum of balance weights over the two directions of a single chain of primitive classes.
* Over **all** targets prime to three, $R(y)\to0$ is equivalent to absence of escape together with boundedness of the periodic points. A cutoff above which $R(y)<2$ gives a finite test for the remaining cycles.

These conclusions leave the ordinary conjecture open. In particular, convergence in the depth variable at each target gives no uniform decay as the target grows.

## First arrivals

Fix $y$. All depths occur by the [inverse construction](routing.md). The minimum times increase strictly, since a path with $d+1$ odd inputs can drop its prefix through the first odd step. For each $d$ admitting a shortest path that reaches $y$ for the **first time** at its end, choose such a start $x_d$. For the other indices put $x_d=32^{d+1}+32^k$, where $k\ge0$ is fixed.

Suppose all ancestors of $y$, including $y$ itself, are at least $32^k$. We claim

$$
\sum_{d\text{ with a shortest first arrival}} A_d(y)
  \ \le\ 2600\,y(243/256)^k.
\tag{1}
$$

For any $j\ge0$, take a finite set of indices with $x_d<32^{j+1}$. Set aside the at most $5j$ indices with $d<5j$. At every other index the path lasts at least $5j$ steps and the start is genuine. After exactly $5j$ steps the images are distinct. Indeed a common image would have two different first arrival times at $y$.

Apply [parity compression](meetings.md#a-criterion-for-escape) to these starts at time $5j$ and threshold $3j$. After multiplication by $8^j$ their count is at most $32(216^j+243^j)$. The short indices fit too, since

$$
8^j(5j)+32\cdot216^j\le32\cdot243^j.
$$

The reciprocal shell estimate now gives $\sum_d1/(x_d+1)\le1300(243/256)^k$. For the selected paths $A_d(y)x_d\le y$ by the affine formula. This proves (1) using $1/x_d\le2/(x_d+1)$.

[Slopes](../../ConjectureLab/CollatzInverseSlopes.lean) · [Distinct images](../../ConjectureLab/CollatzInverseFirst.lean) · [First arrival sum](../../ConjectureLab/CollatzInverseFirstSum.lean)

## Repeated visits to the target

If $y$ is nonperiodic, every arrival is a first arrival, even if the orbit eventually enters a cycle. Thus (1) bounds $H(y)$.

Otherwise take the least period $p$, with $u$ odd inputs and slope $r=3^u/2^p<1$. A path visiting $y$ earlier can drop its last lap. Indeed the time after the earlier visit is at least $p$, and removing $p$ steps preserves the endpoint. Write $I_d=A_d(y)$ at the indices selected in (1) and $I_d=0$ elsewhere. Then

$$
A_d(y)\le I_d+\mathbf1_{d\ge u}\,r A_{d-u}(y).
$$

For any initial partial sum the last term costs at most $r$ times that same partial sum. This proves convergence and

$$
(1-r)H(y)\le2600\,y(243/256)^k.
$$

[Removing a circuit](../../ConjectureLab/CollatzInverseRenewal.lean) · [Convergence](../../ConjectureLab/CollatzInverseMass.lean)

## The exact cycle threshold

For a path $x\to y$ of slope $w=3^d/2^t$, define

$$
L=3xw+\sum_{i=1}^d A_i(y)-3y,\qquad E(y)=H(y)-1-3y.
$$

The affine term $1/2$ at an odd step contributes to $3y$ exactly the slope of the suffix starting at that step. Each positive depth through $d$ occurs once among these suffixes. Hence $L\ge0$. It is the sum of the differences between optimal and actual suffix slopes.

Whenever $x$ is prime to three, concatenation gives $A_{i+d}(y)\ge w A_i(x)$ at all depths $i\ge0$. Summing over $i\ge1$ gives

$$
E(y)\ \ge\ L+wE(x).
\tag{2}
$$

A positive cycle has only points prime to three. A full lap in (2) gives $E(y)\ge0$. If $E(y)=0$ at one point, applying (2) along both arcs gives zero everywhere on the cycle. Every segment then has $L=0$.

For an odd $x$ prime to three, optimality of **every** segment starting there is equivalent to primitivity. In fact, a shorter time at the same odd count supplies an even synchronized partner by prepending halvings. Conversely, if there is an even partner, choose a large enough odd depth that the two restored images agree and continue to the next odd input. Removing the partner's first halving gives a shorter path there.

It follows that equality requires all odd points to be primitive. Conversely, if they are all primitive, every lap repeated any number of times has $L=0$. Its positive-depth partial sum is at most $3y$, proving $H(y)=3y+1$ in the limit.

For example, $H(1)>4$. More generally, either of the following binary residues anywhere on a cycle forces strict inequality throughout it.

| Residue | Path | Faster path with the same odd count |
| --- | --- | --- |
| $5\bmod 8$ | $5\to2$ in three steps, one odd input | $1\to2$ in one step |
| $1\bmod 2^{44}$ | $1\to1$ in 44 steps, 22 odd inputs | $251\to1$ in 43 steps |

To lift each row, add $2^t q$ to the first start and $2^{t'}q$ to the faster one, using the respective times. Both targets increase by $3^d q$. This excludes equality alone. For example, the known cycle meets the second condition.

[Excess](../../ConjectureLab/CollatzInverseExcess.lean) · [Affine contributions](../../ConjectureLab/CollatzInverseContributions.lean) · [Loss](../../ConjectureLab/CollatzInverseLoss.lean) · [Equality](../../ConjectureLab/CollatzInverseEquality.lean) · [Binary exclusions](../../ConjectureLab/CollatzInverseReject.lean)

## Positive limits and escape

Let $G$ be the [maximal balance function](balance.md). Along a path as in (2), $G(x)=wG(y)$. Including the term $i=0$ in the concatenation bound shows that $H(y)G(y)$ is nondecreasing along a shortcut orbit that starts prime to three. All formulas here may start just after the first odd step of a general positive orbit.

On escape $G$ is positive, and the products are bounded by $R(y)\le2600$ using (1) with $k=0$. They have a positive limit $c$. For $y=T^t n$ the product $R(y)G(n)$ equals $H(y)G(y)$ times the reciprocal of the adjusted height at time $t$. That reciprocal tends to $G(n)>0$. Thus $R(y)\to c$ too.

Conversely, suppose $y_j\to\infty$ through nonperiodic targets prime to three and $R(y_j)\to a>0$. Choose $k$ with $2600(243/256)^k<a$. Eventually each target has an ancestor below $32^k$ by (1). Passing to the first point prime to three on that path gives a start below $2\cdot32^k$. This only uses initial halvings and at most one odd step. One of the finitely many starts reaches infinitely many of the targets. It must escape, and the times along it tend to infinity on this subsequence. Hence $a$ equals its limit. The same finite list suffices simultaneously for all limits greater than $2600(243/256)^k$.

In particular, no escape is equivalent to $R(y)\to0$ off periodic points. Including periodic points introduces exactly the requirement that they be bounded, since they have $R(y)\ge2$.

[Limit on one orbit](../../ConjectureLab/CollatzInverseLimit.lean) · [Small ancestors](../../ConjectureLab/CollatzInverseOrigins.lean) · [All positive limits](../../ConjectureLab/CollatzInverseSpectrum.lean) · [Decay](../../ConjectureLab/CollatzInverseDecay.lean)

## The value of each limit

Use $F(x)=3x+2^{\nu_2(x)}$ and $x\sim z$ for equality after a common number of $F$ steps. Fix an escaping $n$ prime to three. Pick [primitive classes in the two directions](primitive.md#weights-in-the-two-directions) with

$$
F^i(n)\sim2^{f_i}X_i,\qquad F^j(Z_j)\sim2^{g_j}X_0 .
$$

Here $f_0$ can be positive. At odd depth $D$ write $F^D(n)=2^{t_D}Y_D$ with $Y_D$ odd. For each **fixed** $i,j\ge0$, eventually

$$
C_{D-i}(Y_D)=t_D-f_i,\qquad
C_{D+j}(Y_D)=t_D+g_j-f_0.
\tag{3}
$$

The corresponding summands of $H(Y_D)G(Y_D)$ are bounded by $G(X_i)$ for $0\le i\le D$ and $G(Z_j)$ for $j\ge1$. In (3) they reach these bounds. Consequently

$$
c=\sum_{i\ge0}G(X_i)+\sum_{j\ge1}G(Z_j).
$$

To check the comparison, suppose $x$ is primitive and $2^k F^d(x)\sim2^t y$. Take a cheapest start $z$ to $y$ at depth $d$. Cancellation gives $2^{k+C_d(y)}x\sim2^t z$, so $t\le k+C_d(y)$ and $G(z)\le G(x)$. The contribution is $G(z)$. If the displayed relation before cancellation is already integer equality and $y$ is odd, then $t\ge k$. Restoring divisions gives a path of time $t-k$ from $x$, so equality holds in both bounds.

For the first formula in (3), use $k=f_i$ and the forward relation advanced by $D-i$ steps. For the second, combine the backward relation advanced by $D$ steps with $n\sim2^{f_0}X_0$ at depth $D$. Each fixed synchronization becomes exact at all sufficiently large depths. Both dominating series converge by the [class count](primitive.md#weights-in-the-two-directions), so finite initial sums and their tails justify passage to the limit.

[Comparison](../../ConjectureLab/CollatzInverseShare.lean) · [Moving times](../../ConjectureLab/CollatzInverseProfiles.lean) · [Splitting the sum](../../ConjectureLab/CollatzInverseMoving.lean) · [Component formula](../../ConjectureLab/CollatzInverseComponents.lean)

## What a uniform estimate would have to provide

The [ordinary conjecture](../../ConjectureLab/CollatzInverseMassTest.lean) is equivalent to both of the following conditions together.

1. $R(y)\to0$ as $y\to\infty$ through positive integers prime to three.
2. For some integer $M$ with $R(y)<2$ at all such $y\ge M$, there is no $2<z<M$ and $1\le p\le M$ with $T^p z=z$.

The second condition checks a finite rectangle **given** the uniform cutoff. Each positive cycle is then below $M$ and has least period at most $M$ by distinctness of its vertices. The infinite series at an individual integer and the uniform cutoff are different problems. We have no effective bound yielding the required decay or cutoff.
