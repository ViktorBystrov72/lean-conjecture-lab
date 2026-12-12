# Stronger bounds for translated windows of cycle lengths

12 December 2026 · [Logarithmic estimates](approximations.md) · [Lean audit](Audit.lean)

Let $p$ be the least period of a positive cycle under the shortcut map $T$, and let $u$ count the odd inputs in one lap. For fixed nonnegative integers $a,b$ with $a+b>0$ count the **distinct** readings $w=ap+bu$ in $[A,A+H)$, where $A,H$ are nonnegative integers. Denote the count by $N$. This includes the least shortcut period $p$, the least ordinary period $p+u$ and the odd count $u$.

| Hypothesis on the length | Bound valid for every translate and every clock |
| --- | --- |
| All $H$ | $N\le203H^{95/108}$ |
| $H\le 2^{4000}$ | $N\le203H^{19/39}$ |
| $\lceil Q/2\rceil\le H\le (8Q)^{39/20}$ for the arbitrarily large $Q$ below | $N\le203H^{19/39}$ |

The last two rows use an exponent below $1/2$. Even the finite cutoff concerns only the length of the interval. Its location and the heights of the cycles are unrestricted. No common divisor condition is imposed. The bounds may exceed the trivial estimate $N\le H$ for small $H$.

We have not established the smaller exponent for all lengths. None of these estimates proves that the known cycle is the only one, and none excludes escape.

[All windows and the finite range](../../ConjectureLab/CollatzUniformWindows.lean) · [Unbounded ranges](../../ConjectureLab/CollatzGoodWindows.lean)

## When many points lie on a line

Choose one witness cycle for each reading. Use coordinates

$$
x=ap+bu,\qquad y=g(p,u)=p\log 2-u\log 3>0.
$$

Take $k\ge0$ and discard the witnesses with $y\ge2^{-k}$. Their number is at most $171R^k$ for $R=772749/400000$ by the [capped sum](frequencies.md#1-a-bound-that-counts-cycles-with-multiplicity). The remaining $n$ points fit inside a rectangle of width $H$ and height $G=2^{-k}$, or any larger height. If $n>16HG$, the [determinant bound](frequencies.md#2-two-geometric-bounds) puts them on one line.

Suppose also that $n>1$. Take a pair minimizing their horizontal separation $d>0$. On this line their vertical separation $e$ is minimal too. With $r=n-1$ we get $rd\le H$ and $re\le G$. There are integers $P>0,U\ge0$ with

$$
P\le 2d,\qquad |g(P,U)|\le e.
$$

For $e<1/2$ take the two count differences in order of increasing $x$. Both differences are positive, as shown in the [original period proof](periods.md#4-a-power-bound-at-every-length), and the first is at most $2d$. If $e\ge1/2$, take $P=U=1$, since $\log(3/2)\le1/2$ and $d\ge1$.

Thus $rP\le 2H$ and $r|g(P,U)|\le G$. Using the [uniform logarithmic bound](approximations.md) gives

$$
r^{16}\le 16(2H)^{15}G.
$$

[Count differences](../../ConjectureLab/CollatzPeriodLine.lean) · [Nearest pair and product estimate](../../ConjectureLab/CollatzLineSpacing.lean)

## Every length

The case $H=0$ is empty. Otherwise write $H=X^{108}$, $X\ge1$, and take $2^k\le X^{100}<2^{k+1}$. Since $R^{20}\le2^{19}$ we discard at most $171X^{95}$ witnesses. Use $G=2/X^{100}$ for the rest.

If $n\le16HG$ then $n\le32X^8$. On a line with $n>1$, the preceding inequality gives $r^{16}\le 2^{20}X^{1520}$, hence $r\le3X^{95}$. In every case $n\le32X^{95}$. Adding the discarded witnesses gives the first row of the table.

[Choosing the cutoff](../../ConjectureLab/CollatzWindowScale.lean)

## A necessary condition for violating the smaller bound

Write $H=X^{39}$ instead, with $2^k\le X^{20}<2^{k+1}$. We discard at most $171X^{19}$ witnesses and take $G=2/X^{20}$.

If $N>203X^{19}$ then $n>32X^{19}=16HG$ and $r>31X^{19}$. The nearest pair supplies

$$
8P<X^{20},\qquad 8H|g(P,U)|<1.
$$

These two inequalities have no dependence on $A,a,b$. The formal statement is `window_obstruction`.

If $H\le2^{4000}$, then $X^{20}\le2^{2052}$ and $P<2^{2049}$. The [finite logarithmic bound](approximations.md#nineteen-rational-approximations) now gives

$$
r^5\le256(2H)^3G^2=8192X^{77} <(31X^{19})^5.
$$

This contradicts the lower bound on $r$ and gives the second row.

## Entire intervals of good lengths

There are arbitrarily large $Q$ such that, for $\alpha=\log2/\log3$, every $0<P<Q$ and every nonnegative integer $U$ satisfy

$$
1\le 2Q|P\alpha-U|.
$$

Use the [first denominator reaching a given accuracy](periods.md#3-small-gaps-give-separated-rotation-errors). Fix such a $Q$ **before** choosing the length, the clock or the translate. Under $Q\le2H$ and $H^{20}\le(8Q)^{39}$, a violation of the smaller bound would give $P<Q$ and

$$
1\le 2Q|P\alpha-U| \le 4Q |g(P,U)| \le 8H|g(P,U)|<1,
$$

where $\log3\ge1/2$ was used. This proves the last row. The argument allows gaps between these intervals of lengths.

[Record denominators](../../ConjectureLab/CollatzPeriodWindows.lean) · [Reproduction commands](choices.md#reproduction)
