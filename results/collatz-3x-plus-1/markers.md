# Returns forced by escape

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Write $T(2z)=z$, $T(2z+1)=3z+2$. A positive Collatz orbit escapes if it eventually leaves every finite set. This is equivalent to having no repetition on the shortcut orbit. We prove that **escape from one start is equivalent to the occurrence of arbitrarily long returns of a particular form on that same orbit**.

The initial stretch of each return consists of true shortcut steps. The return closes by discarding low binary digits, starting with a deletion at an odd number. Thus even a verified return does not give an ordinary Collatz cycle.

## What must occur

For nonnegative integers $p,u$ with $2^p>3^u$, write $g=2^p-3^u$. Call the pair a record if

$$
\frac{2^p}{3^u}<\frac{2^q}{3^v}
\qquad(0<q<p,\quad v\ge0,\quad 2^q>3^v).
$$

A **return** with parameters $(p,u)$ consists of two odd integers $x,y>0$ and lengths $k,\ell\ge0$ satisfying

$$
k+\ell=p,\quad T^k x=y,\quad a_k(x)=u,\quad
2^\ell x<y,\quad 3y+1<2^\ell(3x+1).
\tag{1}
$$

Here $a_k$ counts the odd inputs before the endpoint. The inequalities imply $\ell\ge3$ and $\lfloor y/2^\ell\rfloor=x$. This closes a lap of length $p$ with $u$ rises in [the optional binary deletion graph](choices.md).

For each fixed $n>0$ the following statements are equivalent.

1. The ordinary orbit from $n$ escapes.
2. For every record with $3ng\le3^u$, some $x=T^i n$ starts a return (1).
3. There are records of arbitrarily large $p$ with a return starting at some $x=T^i n$.

In fact, on escape, **every** pair with $3ng\le3^u$ requires a return, including pairs that are not records. For any fixed height $B$, all sufficiently large records have a return on this orbit with every vertex above $B$. At a record, all $p$ vertices before closure are distinct.

[Threshold](../../ConjectureLab/CollatzMarkerThreshold.lean) · [Return](../../ConjectureLab/CollatzMarkerReturn.lean) · [Criteria](../../ConjectureLab/CollatzMarkerCriteria.lean)

## Why a true segment has to return

Use $F(x)=3x+2^{\nu_2(x)}$ for $x>0$. Recall [the restoration identity](partners.md#from-two-labels-to-one-integer)
$F^{a_k(x)}(x)=2^kT^k x$. Consider the inequality

$$
F^u(z)\ge2^p z.
\tag{2}
$$

The condition $3ng\le3^u$ forces $u>0$ and (2) at $n$, since $3F^u(n)\ge(3n+1)3^u$. On an escaping orbit the [uniform growth bound](../../ConjectureLab/CollatzPartnerRatio.lean) makes (2) false at every sufficiently late state. Indeed for any integer $L>0$, $LF^d(z)\le(L+1)3^d z$ simultaneously for all $d$ once the remaining trajectory stays above a suitable floor. Use $L=2^p$.

Take the **last** state $x$ satisfying (2). It must be odd since $F$ commutes with doubling. Write $F^u(x)=2^k y$ with $y$ odd. The [odd endpoint lemma](../../ConjectureLab/CollatzDefectPrecision.lean) gives $T^k x=y$ and $a_k(x)=u$. Apply the strict reverse inequality at $T x$. Commuting $F$ with its own iterate and with doubling gives

$$
2^p x\le 2^k y,\qquad 2^k(3y+1)<2^p(3x+1).
$$

Hence $k<p$. With $\ell=p-k$, oddness of $y$ makes the first inequality strict after cancellation. Since $y\ge2^\ell x+1$, the second implies $2^\ell>4$. Every later shortcut state $z$ satisfies $3zg>3^u$ by the first-increment estimate. Choosing a threshold close enough also forces $x$ itself above any prescribed height by applying this to $T x$.

## Records and simplicity

For each $N$ there is a pair with $3Ng\le3^u$. One integer proof uses the [smooth prefix lemma](../../ConjectureLab/CollatzSmoothPrefixes.lean) at the head $2^{6N}+1$ on a sufficiently large power of two. After dividing out the extra binary factors the ratio lies strictly between 1 and $1+2/2^{6N}$. For $N>0$ this suffices. Taking the least admissible $p$ gives a record. Since $3N\le3^u$ and $u<p$, records are unbounded. Every subsequent record satisfies the same threshold.

There is also nesting. If $(p,u)$ is a record and $0<q<p$, $3^v<2^q$, then $v<u$ and $2^p<2^q3^{u-v}$. Thus $F^v(z)\ge2^qz$ implies (2) at $z$. After the last state for $(p,u)$ none of these shorter comparisons can hold.

Consider any closed lap in the binary graph with record parameters. Let $x,y$ be the vertices at two positions at distance $q$ with $0<q<p$ and with $d$ intervening rises. On the segment and its complement,

$$
3^d(x+1)\le2^q(y+1),\qquad 3^{u-d}(y+1)\le2^{p-q}(x+1).
$$

For each integer $v\ge0$ the comparison of $3^v(y+1)$ with $3^d(x+1)$ has the same strict sign as that of $3^v$ with $2^q$. The first inequality handles $3^v>2^q$. For $3^v<2^q$ use the second inequality and the record property. Equality of powers is impossible by parity.

In particular the two right endpoints $x+1$ and $y+1$ are unequal even after independent multiplications by powers of three. This follows by cancelling common factors and using the comparison at $v=0$ if the exponent required would be negative. Thus the lap is simple. A bounded orbit and all its final truncations have only finitely many possible vertices. This proves the converse implication from arbitrarily long record returns.

[Records](../../ConjectureLab/CollatzMarkerRecords.lean) · [Order](../../ConjectureLab/CollatzMarkerOrder.lean) · [Lap](../../ConjectureLab/CollatzMarkerLap.lean) · [Explicit vertices](../../ConjectureLab/CollatzMarkerSplice.lean)

### Ternary prefixes

On a record return, among $T x,T^2x,\ldots,T^k x$ no entry is a ternary prefix of another. The claim includes all distinct positions on a true cycle with record parameters. For (1) the comparison only uses positions 1 through $k$.

True steps satisfy both $3^d x\le2^q y$ and the corresponding inequality for $x+1,y+1$. To close these comparisons from $y$ to $T x$ use $\ell+1$ binary factors and one ternary factor. Both $3y\le2^{\ell+1}T x$ and $3(y+1)\le2^{\ell+1}(T x+1)$ follow from (1). Compose the inequalities on both arcs between any two positions. If one vertex is $\lfloor z/3^a\rfloor$ for the other vertex $z$, lower and upper endpoints at that scale require opposite weak orders. This contradicts the strict comparisons at a record.

[Two coordinates](../../ConjectureLab/CollatzMarkerWindow.lean) · [Prefix exclusion](../../ConjectureLab/CollatzMarkerAntichain.lean)

## A finite search with polynomially many triples

Let $m=\min_{0\le i\le k}T^i x$. This is the minimum of the whole closed lap. It is attained before $y$ and is odd. The preceding step must be an exact halving from $2m$. This holds also if $m=x$, since $\lfloor y/2^{\ell-1}\rfloor=2x$. Apply the right-endpoint bound to the complementary stretch from $m$ to $2m$ to obtain the first inequality below.

$$
2^p\le2g(m+1),\qquad (3m+1)g<u\,2^p .
\tag{3}
$$

For the second, each odd step multiplies the state by $3/2$ with an extra factor at most $(3m+1)/(3m)$. In reverse, $3^u x/(2^k y)\ge 1-u/(3m+1)$ by the elementary product bound, also proved by integer induction in Lean. Since $2^k y>2^p x$, this gives (3).

For each odd $m$ in (3) choose $j$ true steps from $m$ to $y$, and $\ell$ deletions. Reconstruct $y=T^j m$, $x=\lfloor y/2^\ell\rfloor$, $k=p-\ell$. Check (1) and that the minimum occurs at $k-j$. Every return appears in this search. Only the minimum is subject to (3).

The upper endpoint $M=\lfloor u2^p/(3g)\rfloor$ satisfies

$$
M\le6p^{16}\quad\text{for all }p,\qquad
M^2\le33p^5\quad\text{for }p<2^{2049}.
$$

These follow from [the logarithm certificates](approximations.md) using $0<\log(2^p/3^u)\le g/3^u$. There are at most $(M+1)(p+1)^2$ triples. A bit operation bound would also need to account for the arithmetic inside each test.

[Discrepancy](../../ConjectureLab/CollatzMarkerCharge.lean) · [Minimum](../../ConjectureLab/CollatzMarkerMinimum.lean) · [Band](../../ConjectureLab/CollatzMarkerBand.lean) · [Size](../../ConjectureLab/CollatzMarkerSize.lean) · [Search equivalence](../../ConjectureLab/CollatzMarkerSearch.lean)

## What the finite tests decide

If there is no return for $(p,u)$, no positive start up to $\lfloor3^u/(3g)\rfloor$ escapes. Empty searches at arbitrarily large records would rule out escape altogether. More generally **no escape is equivalent** to finding arbitrarily large records for each of which all successful candidate minima have a repeated shortcut state by some common finite time. The time can depend on the record. In one direction take the maximum over finitely many minima. In the other, escape would supply a successful minimum on the escaping orbit at every sufficiently large record. [Tests](../../ConjectureLab/CollatzMarkerTests.lean)

### Examples and scope

Lean proves that at records with $p\le46$ the only return has

$$
(p,u,x,k,y,\ell,m)=(27,17,47,24,377,3,47).
$$

The proof applies the [closed walk gap](cuts.md) to (3), then checks the 81 possible vertices at the isolated rate. The closure $377\to188\to94\to47$ differs from the shortcut at 377. The shortcut orbit of 47 reaches 1 after 66 steps, so 47 cannot be the last state satisfying (2). [Floor comparison](../../ConjectureLab/CollatzMarkerFloor.lean) · [Kernel verification](../../ConjectureLab/CollatzMarkerExamples.lean)

The independent [integer script](verify_markers.py) and [regression tests](test_markers.py) can be run from the repository root.

~~~sh
python3 -B results/collatz-3x-plus-1/test_markers.py
python3 -B results/collatz-3x-plus-1/verify_markers.py --limit 5000
~~~

The script finds the same single return over all 15 records with $2\le p\le5000$. It visits 1,545,449 choices of an odd minimum across the bands. It stops each segment at the first drop below its minimum or revisit of that minimum, using simplicity. These larger finite results rely on the script. Neither the finite range nor the search bound supplies arbitrarily large empty records. The absence of escape and uniqueness of the ordinary positive cycle remain open.
