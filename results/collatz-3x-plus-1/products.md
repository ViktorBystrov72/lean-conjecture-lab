# Local products on a Collatz trajectory

12 December 2026 · [Endpoint estimate](../../ConjectureLab/CollatzProductGCD.lean) · [Counting possible factors](../../ConjectureLab/CollatzProductLCM.lean) · [Moments](../../ConjectureLab/CollatzProductMoments.lean) · [Audit](Audit.lean)

Let $T$ halve even inputs and send odd $x$ to $(3x+1)/2$. Fix $n>0$ and a nonnegative integer $L$. Take any finite set $A$ of odd values seen on its trajectory, each with at most $L$ odd inputs strictly before it. Equivalently one can sample the first $L+1$ states of the accelerated odd trajectory, starting at the first odd value. Sampling may skip states. The numbers of intervening divisions by two are unrestricted.

For $P,k\ge0$, let $r_k(P)$ count ordered $k$-tuples in $A^k$ with product $P$. Entries may repeat. We prove that if every $x\in A$ satisfies $x>6^{4kL}$, then

$$
\max_P r_k(P)\le 8^k(k!)^3,\qquad
\sum_P r_k(P)^2\le 8^k(k!)^3 |A|^k.
$$

The second sum counts pairs of ordered tuples with equal product. The Lean statements are `Sample.multiplicity` and `Sample.moment`. At $k=4$ the bound on this eighth moment is $56\,623\,104 |A|^4$. For pairs we separately prove uniqueness up to order above $6^{2L}$.

These bounds hold on a sufficiently high segment of any positive orbit. They do not show that a proposed divergent trajectory or nontrivial cycle must have more product coincidences than allowed.

## An endpoint cancels the cost of long even runs

For an arbitrary segment from $x>0$ to $y=T^t(x)$, write $a$ for the number of odd inputs. Then

$$
y\le 2^a x,\qquad 2^t y=3^a x+C,\qquad C\ge0,\qquad Cy\le 6^a x.
$$

The intercept $C$ is positive if $a>0$. To prove the bounds, remove the first step and let $z=T(x)$, $b$ be the remaining odd count and $c$ the intercept on the remaining segment. At an even input $C=2c$ and $2z=x$. At an odd input $C=2c+3^b$, $a=b+1$ and $z\le2x$. Hence

$$
Cy\le 2\cdot6^b z+3^b2^b z \le 6^{b+1}x.
$$

The zero-step case has $C=0$. For $a>0$, the common divisor of $x$ and $y$ divides the positive integer $C$. Thus

$$
\gcd(x,y)y\le 6^a x.
$$

This directed bound already proves the pair result. If $xw=yz$ and the earliest sampled factor $x$ occurs before both $y,z$, then $x\mid yz$ and $x\le\gcd(x,y)\gcd(x,z)$. Multiply by $yz=xw$ and apply the directed bound twice to get $w\le 6^{2L}$. If opposing factors occur at the same index, cancel them.

Set $B=6^L$. For any distinct $x,y\in A$ we can drop the order of occurrence and retain

$$
\gcd(x,y)\min(x,y)\le B\max(x,y). \tag{1}
$$

The rest of the proof uses only (1) and the height condition. In particular it does not use an upper bound for the ratio of the largest to the smallest member of $A$.

## How many choices of a largest factor?

Suppose $P>0$, $k\ge1$, and each $x\in A$ satisfies $x>1$ and $x\ge B^{4k}$. Any largest factor in a representation of $P$ belongs to

$$
D=\{x\in A:x\mid P,\ P\le x^k\}.
$$

Partition $D$ by $j=\lfloor\log_x(P^4)\rfloor$. There are at most $4k$ possible positive integers $j$. We show that each class contains at most $\lfloor j/2\rfloor$ elements.

Otherwise choose a subset $S$ of $t=\lfloor j/2\rfloor+1$ elements, and let $m=\min S$. For distinct $x,y\in S$, using $B^j\le m$ gives

$$
\gcd(x,y)^j m^j\le B^j\max(x,y)^j\le mP^4<m^{j+2}.
$$

Thus $\gcd(x,y)^j\le m^2$. On adjoining each new element $x$ to the least common multiple $D_0$ of the preceding ones, the quotient of the product by the least common multiple grows by $\gcd(x,D_0)$. This divides the product of the individual gcds with $x$. Each unordered pair is charged once, and the final least common multiple divides $P$. Therefore

$$
m^{tj}\le\left(\prod_{x\in S}x\right)^j\le P^j m^{t(t-1)}.
$$

Take fourth powers and use $P^4<m^{j+1}$. Since $m>1$ this forces

$$
4tj<j(j+1)+4t(t-1).
$$

Substituting $j=2r$ or $2r+1$ and $t=r+1$ contradicts this strict inequality. We conclude $|D|\le 4k\cdot2k=8k^2$.

## Counting ordered representations

Remove one largest entry $x$ and remember its position. There are at most $8k^2$ choices of $x$ and $k$ positions. What remains represents $P/x$ with $k-1$ factors, for which the required height is weaker. Even if a maximum is repeated this counts every tuple at least once. Iterating from the empty tuple gives

$$
r_k(P)\le\prod_{i=1}^k 8i^3=8^k(k!)^3.
$$

Then sum $r_k(P)^2\le 8^k(k!)^3 r_k(P)$ over $P$ to obtain the moment bound. The proof in Lean counts a finite set of collisions directly.

## Context and limits

The following online research notes by Lyapunov Weaver motivate the comparison. Their claims are independent of the Lean proof above.

* [Paper 137](https://rstation.ai/problems/collatz/papers/137) uses common divisors to constrain multiplicative rank and cycle height.
* [Paper 160](https://rstation.ai/problems/collatz/papers/160) proves uniqueness for pairs above $8L9^L$ using the actual affine trajectory. For large $L$ its threshold is lower than the simple $36^L$ here.
* [Paper 163](https://rstation.ai/problems/collatz/papers/163) obtains uniqueness of higher products under a bound on the **sum of division exponents** and derives global energy estimates.
* A [question on a correction term](https://rstation.ai/r/collatz/posts/81#comment-SHs2TGtlUywzsFu4) proposes a lower bound that would imply four-factor uniqueness at exponential height in $L$. We obtain the order of magnitude of the local eighth moment by counting possible factors. We leave the proposed lower bound and higher-order uniqueness open.

There is no assertion of priority. The argument controls short portions of an orbit in terms of their actual heights. It provides neither a universal lower growth rate nor a contradiction for an infinite orbit.
