# Distinct odd frequencies on positive Collatz cycles

12 December 2026 · [Lean examples and axiom audit](Audit.lean) · [Period bounds](periods.md)

Let $T(2x)=x$ and $T(2x+1)=3x+2$. On a positive cycle take the least period $p$ of $T$ and count the $u$ odd inputs in one lap. Write $u/p=r/q$ in lowest terms. For every integer $H\ge1$,

$$
\#\{r/q\text{ realized by a cycle with }q\le H\}
  \le 188\,H^{19/39}.
$$

The same bound holds with $aq+br\le H$ in place of $q\le H$, for any fixed nonnegative integers $a,b$ with $a+b>0$. There is **no upper bound on the original period** $p$ in the hypothesis. Multiple cycles that realize the same fraction count once. This estimate leaves open both the existence of other positive cycles and the possibility of escape.

[Frequency bound and reduced pairs](../../ConjectureLab/CollatzFrequencies.lean)

## What happens before reduction?

Write $w=ap+bu$. In particular $w$ can be the least shortcut period $p$, the odd count $u$, or the [least ordinary period](periods.md#which-lengths-are-counted) $p+u$. Put $M=H^{19/39}$. Choose any one witness cycle for each distinct reading $w$ in the interval under consideration.

* In any interval $[A,A+H)$ with $A$ a nonnegative integer, either there are at most $203M$ readings, or removing at most $171M$ of them leaves all the chosen pairs $(p,u)$ on one affine line.
* For $w\le H$, the line in the second alternative passes through the origin. The remaining pairs therefore share a single odd frequency.
* For $w\le H$, if the witnesses satisfy $\gcd(p,u)\le D$ for an integer $D\ge0$, there are at most $\max(203M,171M+D)$ readings. Indeed, two different readings on one ray require different positive common divisors $\gcd(p,u)$.

These alternatives apply to every choice of witnesses. The exceptional set and line can depend on that choice. The estimate for reduced pairs does not imply an unconditional bound of the same order on all least periods. A [separate argument](windows.md) gives the smaller exponent for unreduced readings up to window length $2^{4000}$ and on arbitrarily long finite ranges of lengths.

[Witness selection and window bounds](../../ConjectureLab/CollatzClockStrips.lean)

## 1. A bound that counts cycles with multiplicity

Write $R=772749/400000$, so $R^{20}\le2^{19}$. For every finite set of periodic vertices, at most $6R^k$ of them lie below $2^k$. This follows from the [interval estimate](intervals.md) since $T$ acts injectively on the periodic points.

For each integer $k\ge0$ charge a vertex $x$ the amount

$$
c_k(x)=\min\left(1,\frac{2^k}{x+1}\right).
$$

For every finite set $S$ of periodic vertices we have

$$
\sum_{x\in S} c_k(x) \le 171R^k.
$$

Start at a scale with $2^k$ above every vertex, where the count suffices. Descend one scale at a time using $2c_k(x)\le c_{k+1}(x)+[x<2^{k+1}]$ and $(171+6)R\le 342$.

The [cycle identity](periods.md#2-how-many-cycles-have-a-large-logarithmic-gap) gives $0<g(p,u)=p\log2-u\log3\le\sum_{x\in C}1/(x+1)$ for a cycle $C$. If any vertex charge reaches one, the total charge of its cycle is at least one. Otherwise the charges add without truncation. Thus for every finite family of disjoint cycles,

$$
\sum_C \min(1,2^k g(p_C,u_C))\le 171R^k.
$$

This sum counts different cycles even if their periods and frequencies coincide.

[Capped sum and large gaps](../../ConjectureLab/CollatzGapBudget.lean)

## 2. Two geometric bounds

Send a pair of integer counts to the point

$$
(x,y)=(ap+bu,\ p\log2-u\log3).
$$

The absolute determinant of this transformation is $\Lambda=a\log3+b\log2\ge1/2$. The determinant of two image vectors, or of two differences of image points, is therefore either zero or at least $1/2$ in absolute value.

**Distinct frequencies.** For $0\le x\le H$, $0<y\le G$ and $H,G>0$, map each point to $Gx/(Gx+Hy)\in[0,1]$. For two different frequencies the images are separated by at least

$$
\frac{HG\,|xy'-yx'|}{(Gx+Hy)(Gx'+Hy')}\ge\frac{1}{8HG}.
$$

This gives at most $8HG+1$ frequencies, even if two points have the same first coordinate.

**Distinct readings.** Suppose the points have distinct first coordinates and lie in a rectangle of width $H$ and height $G$. Either they lie on one affine line or there are at most $16HG$ points. To prove this, assume they are not collinear. Choose a difference $(d,e)$ of two points minimizing $|d|>0$ and set

$$
v(x,y)=dy-ex,\qquad B=|d|G+|e|H.
$$

Distinct levels of $v$ are at least $1/2$ apart and the range has length at most $B$. There are at least two levels, so their number is at most $2B+1\le4B$. On any level containing $s$ points, their horizontal spacing is at least $|d|$. Their differences are parallel to $(d,e)$, hence their vertical spacing is at least $|e|$. In particular $s|d|\le2H$ and $s|e|\le2G$, including when $s=1$. It follows that $sB\le4HG$. Summing over the levels proves the claim.

In the rectangle $0<x\le H$, $0<y\le G$ we can add the origin and keep the first coordinates distinct. The exceptional line then passes through the origin. The transformation is invertible, so the line conclusions carry back to $(p,u)$.

[Rectangle and direction estimates](../../ConjectureLab/CollatzClockPacking.lean) · [Integer counts](../../ConjectureLab/CollatzClockLattice.lean)

## 3. Combining the estimates

Choose $k$ by $2^k\le H^{20/39}<2^{k+1}$. Then $R^k\le M$ and $H/2^k\le2M$.

Start with any finite subset of the realized reduced pairs satisfying $aq+br\le H$. For each such pair $(q,r)$ take a witness with $(p,u)=d(q,r)$ for some $d\ge1$. Different fractions require disjoint cycles. If $g(q,r)\ge2^{-k}$, the actual gap $d\,g(q,r)$ is at least as large and the cycle contributes one unit in Section 1. There are at most $171M$ such fractions. For the others apply the direction estimate to the reduced pairs with $G=2^{-k}$. Their number is at most $16M+1$. Since $M\ge1$, the total is at most $188M$. The same bound holds for the whole set, since a violation would already occur in a finite subset.

For the unreduced count, distinct readings also require disjoint cycles. Apply Section 1 to their actual gaps and the rectangle bound to the remaining points. Outside the line alternative this adds at most $16H/2^k\le32M$ readings to the first $171M$. Lean expresses the cardinality bounds by raising to the 39th power.

[Reproduction commands](choices.md#reproduction)
