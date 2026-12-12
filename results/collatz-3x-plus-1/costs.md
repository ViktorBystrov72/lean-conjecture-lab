# Counting distinct vertices and pricing finite paths

12 December 2026 · [Lean examples and axiom audit](Audit.lean)

Use the shortcut $T$, optional binary deletion $D(x)=\lfloor x/2\rfloor$ and optional ternary deletion $E(x)=\lfloor x/3\rfloor$ from [the reachability report](choices.md). Write $R$ for the graph with $T,D$ and $R^+$ for the graph with all three moves. Zero is allowed.

## A test using one fixed budget

Give a visit to $x$ the cost $c(x)=1/(x+1)$. The minimum total cost of the first $t$ visits on an $R^+$ path from $x$ is given by

$$
a_0(x)=0,\qquad
a_{t+1}(x)=c(x)+\min\{a_t(Dx),a_t(Ex),a_t(Tx)\}.
$$

Each value can be computed from a finite tree of rational numbers. Exactly one of the following holds.

1. All reachable sets in $R$ are bounded. At each fixed $x$ the sequence $a_t(x)$ tends to $+\infty$ at least linearly in $t$.
2. Some reachable set in $R$ is unbounded. Then for **every** $\varepsilon>0$ there is $N$ such that $a_t(x)<\varepsilon$ for **all** $x\ge N$ and **all** $t\ge0$.

Thus boundedness in $R$ is equivalent to the following test.

$$
\forall N\ \exists x\ge N\ \exists t\quad a_t(x)>1.
$$

The horizon may depend on the start. Establishing this test would exclude escape for ordinary Collatz trajectories. It would leave open whether the ordinary map admits a second positive cycle. The test itself remains open. An unbounded path in the larger graph need not follow the ordinary map.

[Cost recursion and proof](../../ConjectureLab/CollatzChoiceCosts.lean)

## Counting occupied vertices

Let $S$ be any subset of the nonnegative integers. Except for a finite set $L$ of allowed terminals, select one $R^+$ successor in $S$ at each $x\in S$. Require the successor map on $S\setminus L$ to be injective. This includes any union of vertex-disjoint simple cycles and rays, and allows finite paths ending in $L$.

For every $k\ge0$ we have

$$
|S\cap[0,2^k)|\le(3k+73)(1438/720)^k+(3k+1)|L|.
$$

In particular, when $|L|\le1$ and $A$ is any finite subset of $S\cap[2^k,\infty)$,

$$
\sum_{x\in A}\frac1{x+1}
\le H(k)=720(12k+8788)(719/720)^k\longrightarrow0.
$$

These bounds charge distinct vertices. Traversing a cycle repeatedly incurs a positive cost at each lap.

**Proof.** Fix $a\ge0$. Starting at $x<2^k$, follow the selected successors for $3k$ steps or until reaching a terminal or a vertex below $3^a$. If neither occurs, the path makes at least $k$ binary moves. Indeed after $\ell$ moves, $t$ of them binary, the vertex $y$ satisfies $3^\ell y\le6^t x$. For $t<k$ at time $3k$ this would give $27^k\le3^{3k}y<12^k$.

The [first crossing bound](choices.md#allowing-ternary-deletions) limits the number of such starts to $36(309/100)^k/2^a$. Each remaining start is charged to one of at most $3^a+|L|$ vertices. At any given first hitting time the charge to one vertex is unique by injectivity. Summing over times gives

$$
|S\cap[0,2^k)|\le36(309/100)^k2^{-a}+(3k+1)(3^a+|L|).
$$

Put $a=\lfloor17k/27\rfloor$. The two inequalities
$720^{27}3^{17}\le1438^{27}$ and
$720^{27}309^{27}\le100^{27}1438^{27}2^{17}$
give the result. With at most one terminal, the contribution from $[2^k,2^{k+1})$ is at most $(12k+160)(719/720)^k=H(k)-H(k+1)$. Summing finishes the proof.

[Counting](../../ConjectureLab/CollatzChoicePacking.lean) · [Tail estimate](../../ConjectureLab/CollatzChoiceMass.lean)

## From one unbounded start to uniform decay

If every reachable set in $R$ is bounded, the same holds in $R^+$. Commute ternary deletions to the front, cancelling rises as necessary. From $x$ the resulting paths in $R$ start at one of the finitely many values $\lfloor x/3^j\rfloor$. With $B$ a common upper bound on all reachable vertices, $a_t(x)\ge t/(B+1)$.

Otherwise choose an unbounded start in $R$. Repeatedly extend a prefix that begins shortest paths to arbitrarily large targets. There are at most two choices and at least one works for arbitrarily large targets. The resulting infinite path has distinct vertices, since any repetition would shorten a prefix. Its vertices eventually stay above $2^k$ for each fixed $k$. The estimate on $H(k)$ bounds the total cost of any finite segment of this tail.

Fix $\varepsilon>0$. Take $k$ sufficiently large and choose the first vertex $y$ of such a tail so that $H(k)+2c(y)<\varepsilon$. Then $a_t(y)\le H(k)$ for every $t$. For $b=2,3$ and $z=\lfloor x/b\rfloor>0$ we have $3c(x)\le2c(z)$. The recursion gives

$$
a_t(x)+2c(x)\le a_{t+1}(x)+2c(x)\le a_t(z)+2c(z).
$$

Every sufficiently large $x$ has $y=\lfloor x/(2^i3^j)\rfloor$ for suitable $i,j$ by the [leading digit lemma](../../ConjectureLab/CollatzSmoothPrefixes.lean). Iterate the inequality to obtain $a_t(x)+2c(x)<\varepsilon$ simultaneously for all horizons. The extra ternary move is essential to this transfer argument.

[Ray construction](../../ConjectureLab/CollatzChoiceRays.lean) · [Finite costs](../../ConjectureLab/CollatzChoiceCosts.lean) · [Reproduction commands](choices.md#reproduction)
