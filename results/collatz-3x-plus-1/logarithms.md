# A power lower bound for two logarithms

12 December 2026 · [Lean proof](../../ConjectureLab/LogTwoThree.lean) · [Use in counting Collatz periods](periods.md#4-a-power-bound-at-every-length)

The [stronger logarithmic estimates](approximations.md) reuse the signed forms below with a smaller denominator. They give $1\le16p^{15}|p\log2-u\log3|$ for all integers $p>0$ and $u\ge0$ and exponent $3/2$ in place of 15 when $p<2^{2049}$.

For all integers $p>0$ and $u\ge0$, we prove

$$
1\le (2048p)^{74}\,|p\log 2-u\log 3|.
$$

Much sharper estimates for linear forms in two logarithms are known. Here the point is an elementary certificate in Lean with explicit constants and no appeal to a general theorem on linear forms. Write $g=p\log 2-u\log 3$.

## Three nodes

Use the nodes $8,9,12$. Their successive log increments satisfy

$$
(p-2u)\log(9/8)+(2p-3u)\log(12/9)=g.
$$

The interesting range is $p<2u$ and $3u\le 2p$. Here the first coefficient is strictly negative and the second is nonnegative. Outside this range $27|g|\ge1$ follows directly from $\log(9/8)\ge1/9$ and $\log(12/9)\ge1/4$, using $\log t\le t-1$ on the reciprocals.

Define the Laurent polynomial

$$
h(x)=-\frac{(x-8)^2(x-9)^3(x-10)(x-12)^4}{x^5}.
$$

It has three useful properties.

* It is a sum of powers of $-x$ and $-72/x$ with nonnegative integer coefficients. In order of increasing exponent of $x$ from $-5$ to $5$, the coefficients in these generators are $5,366,12021,233284,2962248,25716960,2147034,122551,4577,101,1$.
* $h(-8)=110542500<2^{27}$. On $8<x<9$, $h(x)\ne0$.
* $|h(x)|\le1/1500$ throughout $[8,12]$. Write $P$ for the numerator before the minus sign. On each $[a,a+1]$ for $a=8,9,10,11$ the proof checks the sign of $P$ and expresses $x^5-1500|P(x)|$ as a nonnegative combination of $(x-a)^i(a+1-x)^{10-i}$. The coefficients are explicit integers. The proof uses no numerical sampling.

[Polynomial certificates](../../ConjectureLab/LogTwoThreeKernel.lean)

## A common denominator

For each $m\ge0$ there is an integer $1\le D\le4^m$ divisible by all integers from 1 through $m$. For $m\ge2$ put $l=\lfloor m/2\rfloor$ and $r=m-l$. Multiply a denominator for $r$ by $\binom ml$. For $r<k\le m$, Pascal recursion expresses $\binom ml$ as a sum of $\binom kj$ with $1\le j\le l$, since $m-k<l$. Each product $j\binom kj$ is divisible by $k$ and $j$ divides the old denominator. The size estimate uses $\binom ml\le2^{m-1}$ and $2r+m-1\le2m$.

Let $f$ be any sum of monomials $c(-x)^i(-72/x)^j$, with $c$ a nonnegative integer and $i+j\le m$. There exist $F$ and $A$ with

$$
F'(x)=f(x)/x\quad(x>0),\qquad
0\le A\le f(-8),\qquad
D(F(t)-A\log t)\in\mathbb Z\quad(t=8,9,12).
$$

Indeed when $i=j$ the monomial contributes $c72^i$ to $A$. Otherwise divide the monomial by $i-j$ to obtain its primitive against $dx/x$. Both generators are integral at all three nodes. At $-8$ both are positive, which bounds the sum of the constant contributions.

[Denominator recursion](../../ConjectureLab/LogTwoThreeDenominators.lean) · [Primitives and integral values](../../ConjectureLab/LogTwoThreePrimitive.lean)

## Keeping the integer away from zero

Choose $n$ with $512p<2^n\le1024p$. For $g\ge0$ take $f(x)=(9-x)h(x)^{2n}$. For $g<0$ take $f(x)=-x(9-x)h(x)^{2n}$. In either case $m=10n+2$ suffices and

$$
A\le136\cdot2^{54n},\qquad D\le16\cdot2^{20n}.
$$

Let $I=F(9)-F(8)$, $J=F(12)-F(9)$ and $K=(p-2u)I+(2p-3u)J$. In the first case $I>0$, $J\le0$ and $K<0$. In the second case $I<0$, $J\ge0$ and $K>0$. These statements follow from the mean value theorem. The factor $-x$ reverses the signs on the interval while preserving nonnegative coefficients in the two generators.

The node identity makes $D(K-Ag)$ an integer. Its sign is strict even if $A=0$ or $g=0$. Hence

$$
1\le D|K|+DA|g|.
$$

Throughout the interval $|F'|\le3/1500^{2n}$. Both coefficients in $K$ have magnitude at most $p$, so $|K|\le12p/1500^{2n}$. Since $2\cdot4^{10}\le1500^2$,

$$
2D|K|\le384p/2^n<1,\qquad
2DA\le4352\cdot2^{74n}\le(2048p)^{74}.
$$

This gives the claimed lower bound. It restricts the log discrepancy of a possible Collatz cycle. It does not rule out such a cycle.

[Signed integral forms](../../ConjectureLab/LogTwoThreeForm.lean) · [Final estimates](../../ConjectureLab/LogTwoThree.lean) · [Axiom audit](Audit.lean)
