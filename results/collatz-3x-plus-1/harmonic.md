# A harmonic sum that detects escape

13 December 2026 · [Lean audit](Audit.lean) · [Reproduction](choices.md#reproduction)

Use the shortcut map $T(2x)=x$, $T(2x+1)=3x+2$. For $d\ge1$ let $C_d(y)$ be the shortest time to reach $y$ from any positive start with exactly $d$ odd inputs, excluding the target. For this sum use only **odd** targets in the first ternary block. Set

$$
 J_d=\{1\le y<3^d: 2\nmid y,\ 3\nmid y\},\qquad
 b_d(y)=\frac{3^d}{2^{C_d(y)}y},\qquad B_d=\sum_{y\in J_d} b_d(y).
$$

There is no further division by $3^d$. For example, $B_1=3/4$. The finite rational sums $B_d$ always converge to a number $B$ in $[0,1300]$, and

$$
 B>0\quad\Longleftrightarrow\quad
 \text{some positive Collatz orbit escapes to infinity}.
 \tag{1}
$$

This also gives a family of strictly decreasing rational upper bounds with limit $B$. It remains open whether $B=0$. A hypothetical extra cycle would itself contribute zero to this limit.

## Which starts contribute?

Use $F(x)=3x+2^{\nu_2(x)}$ for $x>0$. It commutes with doubling. If a path from $x$ to $y$ has time $t$ and odd count $d$, [restoring the divisions](partners.md) gives $F^d(x)=2^t y$. When $y$ is odd, this identity also recovers the path. For each start and depth there is exactly one such pair $(t,y)$ with odd $y$.

Call $x>0$ a leader at depth $d$ if it passes both tests.

1. No even start has the same $F^d$ image as $x$.
2. Among all starts with this image, $x$ is the least.

These tests persist on decreasing $d$. A [saving](savings.md) of at least one step to the odd target is equivalent to failing the first test. Indeed a faster path can be padded by initial halvings. Conversely removing the first halving of an even partner shortens its path. Thus for each $y\in J_d$ there is a unique leader starting a shortest path to $y$. Call that start **active** at depth $d$. Different targets use different starts.

The [digit split](../../ConjectureLab/CollatzArrival.lean) gives $\lfloor x/2^t\rfloor=\lfloor y/3^d\rfloor$. Hence an active start satisfies $x<2^t$. Conversely a leader at depth $d$ with $x<2^d$ is active, since $t\ge d$ and $y$ is prime to three after a positive odd count.

[Leaders](../../ConjectureLab/CollatzHarmonicLeaders.lean) · [Choice and uniqueness](../../ConjectureLab/CollatzHarmonicChoice.lean)

Write $x\sim z$ if $F^d(x)=F^d(z)$ for some common depth. The starts that are leaders at every depth are precisely the least representatives of the [primitive classes](primitive.md), those with no even member. Call their set $\mathcal H$. For fixed $x$, once $2^d>x$, activity at depth $d$ agrees with the two tests. It eventually stabilizes to membership in $\mathcal H$.

## A single bound for the union over all depths

Let $E$ be the set of starts active at **any** depth. For every finite $S\subset E\cap[32^k,32^{k+1})$,

$$
 8^k |S|\le64\cdot243^k,\qquad
 \sum_{x\in S}\frac1x\le64(243/256)^k.
 \tag{2}
$$

To see why a single counting argument suffices, take $t=5k$. Every selected path from the shell has length greater than $t$. At time $t$ the pair of its value and odd count determines its start among these selected paths, even if their final depths differ. Equal pairs would give the same restored image after the indicated odd count, where both starts are still leaders.

For a common count $i$ at time $t$, all values are below $32\cdot3^i$ by the digit split. The counts $0\le i\le3k$ give at most $48\cdot3^{3k}$ possibilities in total. For the others the binary parity weight $2^i$ is at least $2\cdot8^k$. The total weight on $0\le x<32\cdot2^t$ is $32\cdot3^t$ by [parity compression](../../ConjectureLab/CollatzCompression.lean). This gives

$$
 8^k |S|\le48\cdot216^k+16\cdot243^k\le64\cdot243^k.
$$

Adding the shell estimates gives a uniform tail bound
$\sum_{x\in E,\ x\ge32^k}1/x\le R_k$ where $R_k=1300(243/256)^k$.

[Separation](../../ConjectureLab/CollatzHarmonicPacking.lean) · [Counting a shell](../../ConjectureLab/CollatzHarmonicShell.lean) · [Reciprocal tail](../../ConjectureLab/CollatzHarmonicTail.lean)

## The limit at fixed starts

Write $W_d(x)=3^d/F^d(x)$. This strictly decreases from $1/x$ as $d$ increases from zero. At an active start with target $y$ it equals $b_d(y)$. For every $x>0$ it converges to the [maximal balance function](balance.md) $G(x)$. Indeed, if $F^d(x)=2^t y$ with $y$ odd, then

$$
 W_d(x)=\frac{3^d}{2^t(y+1)}\left(1+\frac1y\right).
$$

Here $t\ge d$. The first factor tends to $G(x)$ along these times. On an escaping orbit $y$ tends to infinity. On a repeating orbit the limit of the first factor is zero and the second factor is at most two. Moreover $G(x)<W_d(x)$ at every finite depth.

[Reciprocal weights](../../ConjectureLab/CollatzHarmonicWeights.lean) · [Pointwise limits](../../ConjectureLab/CollatzHarmonicLimits.lean)

Put $v_d(x)=W_d(x)$ when $x$ is active and zero otherwise. The summable majorant $\mathbf1_E(x)/x$ allows passage to the limit over positive starts. Thus

$$
 B_d=\sum_{x\ge1}v_d(x)\longrightarrow
 B=\sum_{x\in\mathcal H}G(x).
 \tag{3}
$$

Each primitive class contributes once. If $n>0$ escapes, its class has finite rank, so $n\sim2^j x$ for some $x\in\mathcal H$. Then $G(x)=2^j G(n)>0$. Conversely, if all positive orbits repeat, every summand on the right is zero. This proves (1).

[Reindexing](../../ConjectureLab/CollatzHarmonicRows.lean) · [Sum of limiting weights](../../ConjectureLab/CollatzHarmonicAtoms.lean) · [Escape criterion](../../ConjectureLab/CollatzHarmonicEscape.lean)

## Finite bounds and exact thresholds

For integers $n\ge d\ge5k\ge0$ we have $B_n\le B_d+R_k$, taking $B_0=0$. Indeed at every $x<32^k$ the contribution can only decrease after depth $d$. Bound the remaining contributions at depth $n$ by (2) summed over the shells. In particular put

$$
 U_k=\sum_{1\le x<32^k}v_{5k}(x)+R_k.
$$

Then $B_n\le U_k$ for all $n\ge5k$, and $U_k\le B_{5k}+R_k$. The new shell at $k+1$ costs at most $64(243/256)^k<R_k-R_{k+1}$, so $U_k$ decreases strictly to $B$. The first sum in $U_k$ is finite and computable by the two leader tests. To test an equality $F^d(z)=F^d(x)$ it suffices to take $z\le F^d(x)/3^d$.

[Uniform estimates](../../ConjectureLab/CollatzHarmonicBounds.lean) · [Strict upper bounds](../../ConjectureLab/CollatzHarmonicUpper.lean)

Fix $c>0$ and choose $k$ with $2^{-k}\le c$. Every start contributing more than $c$ is below $2^k$. From $d=k$ onward the sets of these starts are nested. Eventually the number of targets with $b_d(y)>c$ is exactly

$$
 \#\{x\in\mathcal H: G(x)\ge c\}.
$$

The weak inequality on the right is essential to the argument, since $W_d(x)>G(x)$ for all finite $d$. The stabilization depth may depend on $c$.

[Threshold sets](../../ConjectureLab/CollatzHarmonicThresholds.lean) · [Eventual count](../../ConjectureLab/CollatzHarmonicStable.lean)

For $d\ge1$ the largest entry in the row is also $\max_{x>0}W_d(x)$. Indeed, starts below $2^d$ give odd targets in the block and can only improve by taking a shortest path. All larger starts have weight at most $2^{-d}$, below $W_d(1)=(3/4)^d$. The maxima decrease strictly to $\max_{x>0}G(x)$. If the limit is positive, use the threshold statement at the limit itself to obtain a representative attaining it. If it is zero, every positive orbit repeats.

[Finite maximum](../../ConjectureLab/CollatzHarmonicPeak.lean) · [Limit of maxima](../../ConjectureLab/CollatzHarmonicMaximum.lean)

## A shorter path with longer gaps

The following two paths have the same odd target $769544219\in J_{20}$. Each digit records the number of shortcut steps from one odd input to the next odd number, reading forwards.

| Start | Gaps | Time |
| --- | --- | --- |
| $15166603265$ | `22222222222221122121` | 36 |
| $7583301679$ | `11122121121112311461` | 35 |

A gap above two simply includes more halvings. The second path doubles the weight of the first. It follows that $2^{36}r+15166603265$ is inactive at every depth at least 20 for every integer $r\ge0$. Indeed, adding $2^{35}r$ to the second start gives the same target increment $3^{20}r$ as the first lift. This proves a strict saving without any claim that 35 is optimal.

[Paths and lifted exclusions](../../ConjectureLab/CollatzHarmonicExample.lean)
