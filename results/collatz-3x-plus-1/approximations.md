# Two logarithms with a uniform constant

12 December 2026 · [Use in period windows](windows.md) · [Lean audit](Audit.lean)

Put $g(p,u)=p\log 2-u\log 3$. For every pair of integers $p>0$, $u\ge0$ we prove

$$
1\le 16 p^{15}|g(p,u)|.
$$

For **all** $0<p<2^{2049}$ and all $u\ge0$, we also prove

$$
1\le 256 p^3 |g(p,u)|^2.
$$

Equivalently, the exponent in the first inequality can be replaced by $3/2$ throughout that finite range. We use a factorial ratio to improve the [elementary exponent 74](logarithms.md) to 14 with a large constant. A separate integer certificate gives the second bound, which lets us use 15 with a small constant in the uniform result. We do not claim a record irrationality measure. The proof uses no verification of Collatz starting values.

[Uniform and finite bounds](../../ConjectureLab/LogTwoThreeCertificate.lean)

## Chebyshev's ratio

Set

$$
B(t)=\frac{(30t)!\,t!}{(15t)!\,(10t)!\,(6t)!},
\qquad C=2^{14}3^9 5^5.
$$

If $D>0$ is divisible by all integers from 1 to $5t$, then $D B(t)$ is an integer divisible by all integers from 1 to $30t$. To check this, fix $1\le k\le 30t$. At a prime power $d=\ell^j$ with $j\ge1$ put $n=\lfloor 30t/d\rfloor$. The corresponding summand in Legendre's formula for the valuation of $B(t)$ is

$$
n+\lfloor n/30\rfloor-\lfloor n/2\rfloor-\lfloor n/3\rfloor-\lfloor n/5\rfloor.
$$

It is nonnegative since $1/2+1/3+1/5=31/30$. If $d\mid k$, either $d\le5t$ and $d\mid D$, or $1\le n\le5$ and the summand is one. Summing gives the required divisibility. The case $t=0$ is immediate.

For the size estimate expand $B(t+1)/B(t)$ and scale each factor $nt+i$ to $30t+30i/n$. The overall factor outside the products is $C$. After cancellation the offsets are

| | Offsets from $30t$ |
| --- | --- |
| Numerator | $1,7,11,13,17,19,23,29$ |
| Denominator | $6,10,12,15,18,20,24,30$ |

Comparing each column gives $B(t+1)\le C B(t)$, hence $B(t)\le C^t$.

Apply this once to the [denominator of size at most $4^{5t}$](logarithms.md#a-common-denominator). Since $C<2^{40}$ we get a denominator for $30t$ of size at most $2^{50t}$. Now take $r=\lceil t/6\rceil$. The denominator for $30r$ covers $5t$, and $2^{50r}\le323^{6r}\le323^{t+5}$. A second application therefore gives a denominator for $30t$ with

$$
D\le323^5 L^t,\qquad L=323 C.
$$

[Divisibility](../../ConjectureLab/LogTwoThreeFactorials.lean) · [Growth and rounding](../../ConjectureLab/LogTwoThreeRatio.lean)

## Signed integral with the smaller denominator

When $p<2u$ and $3u\le 2p$, take the [signed integral form](logarithms.md#keeping-the-integer-away-from-zero) with $n=3t-1$ for an integer $t\ge1$. We need a denominator for $10n+2=30t-8$. The previous one suffices. Lean takes the smaller of it and the original denominator if necessary. For the same integral $K$ and coefficient $A$ as in that construction,

$$
1\le D|K|+DA|g|,\qquad
|K|1500^{6t-2}\le12p,\qquad
0\le A\le136\cdot 2^{162t-54}.
$$

Take $t$ minimal with $34000^t>24\cdot323^5\cdot1500^2p$. Direct integer comparisons give

$$
34000L\le1500^6,\quad
2^{162}L\le34000^{14},\quad
272\cdot323^5\le2^{54}.
$$

Consequently $2D|K|\le1$ and $2DA\le(34000^t)^{14}\le(2^{83}p)^{14}$. Outside the stated middle range the original argument gives $27|g|\ge1$. In both cases

$$
1\le(2^{83}p)^{14}|g(p,u)|.
$$

[Choice of denominator in the integral](../../ConjectureLab/LogTwoThreeForm.lean) · [Exponent 14](../../ConjectureLab/LogTwoThreeImproved.lean)

## A binary enclosure

The second estimate needs an accurate rational enclosure for $\log 3/\log 2$. Choose $k\ge0$, put $S=2^{k+1}$ and initialize $(a,m)=(1,3S/2)$. Repeat the following step $k$ times. Set $z=\lfloor m^2/S\rfloor$. If $z<2S$, replace $(a,m)$ by $(2a,z)$. Otherwise use $(2a+1,\lfloor z/2\rfloor)$.

The mantissa stays in $[S,2S)$. Write $V=a\log 2+\log(m/S)$. At each step the new value $V'$ satisfies $0\le 2V-V'\le1/S$. Indeed the discarded fractional part is less than one, the new mantissa is at least $S$, and $\log(1+x)\le x$ for $x\ge0$. Starting from $V=\log 3$, we have $0\le2^k\log 3-V\le(2^k-1)/S$. The last error is below $1/2\le\log 2$ and the mantissa term is less than $\log 2$. Thus the final integer $a$ satisfies

$$
a\log2\le2^k\log3\le(a+2)\log2.
$$

[Algorithm and error proof](../../ConjectureLab/LogTwoThreeDigits.lean)

## Nineteen rational approximations

Use $k=4140$. A row of the table gives an upper exponent $j$ and a coprime pair $(P,U)$. The preceding row supplies $i$, with $i=0$ for the first row. The kernel checks

$$
2^j\le P,\qquad P^2\le16(2^i)^3,\qquad
2^{j+1} \max\{P2^k-Ua,\ U(a+2)-P2^k\}\le2^k.
$$

In particular $2^{j+1}|g(P,U)|\le\log2$. For $2^i\le p<2^j$, we have $p<P$. The determinant $pU-Pu$ cannot vanish since that would imply $P\mid p$. Therefore

$$
\log 2 \le |pU-Pu|\log3
\le P|g(p,u)| + p|g(P,U)|
\le P|g(p,u)|+\tfrac12\log2.
$$

Hence $4P|g(p,u)|\ge1$. Squaring and using $P^2\le16p^3$ proves the finite bound. The rows cover $1\le p<2^{2049}$. They were selected using continued fractions, but verification needs only the displayed inequalities and coprimality. For $p\ge2^{2049}$ we have $2^{83\cdot14}\le p$, so the exponent 14 bound implies the claimed uniform estimate.

[Table checked by kernel reduction](../../ConjectureLab/LogTwoThreeTable.lean) · [Determinant and comparison](../../ConjectureLab/LogTwoThreeCertificate.lean) · [Reproduction commands](choices.md#reproduction)
