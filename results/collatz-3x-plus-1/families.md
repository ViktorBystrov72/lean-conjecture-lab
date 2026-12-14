# Both binary ends in a single class of Collatz partners

13 December 2026 · [Two-position clock](positions.md) · [Saving test](savings.md) · [Lean audit](Audit.lean)

**Partial result.** Fix a positive start $n$, any leading binary block $m>0$ and any trailing block $0\le c<2^r$. The ordinary Collatz orbit reaches 1 exactly when there exist integers $s>0$, $y>0$ and $i\ge0$ with

$$
 F^{4s}(n)=F^{4s}(y),\qquad y\ge2^s n,\qquad
 \lfloor y/2^i\rfloor=m,\qquad y\equiv c\pmod{2^r}.
 \tag{1}
$$

Here $F(n)=3n+2^{\nu_2(n)}$. The leading block starts with a one. The test imposes no separation between the two blocks. The construction below can place them arbitrarily far apart. This differs from [prescribing the ends of starts that visit a given state](binary-ends.md). In (1) the two initial integers must have the **same image at the same odd depth**.

The size condition matters. We do not know that a witness in (1) exists at every positive start.

## All residues or exponentially few

Write $n\sim y$ if $F^d(n)=F^d(y)$ for some nonnegative integer $d$. Write $R_r(n)$ for the set of residues modulo $2^r$ represented in this class, with no bound on $d$. A class is [full](primitive.md) if for every integer $k\ge0$ there exists a member $y_k$ divisible by $2^k$. The following are equivalent.

1. The class of $n$ is full.
2. Every $R_r(n)$ contains all $2^r$ residues.
3. At each $r$ a single depth $d$ suffices to realize all $2^r$ residues.

If **one** residue is missing at **one** precision, then for all sufficiently large integers $s$,

$$
 \frac{|R_{839s}(n)|}{2^{839s}}\le(1679/1680)^s.
$$

Indeed the rank is then finite. For $s$ above that rank every member fails the [saving test](savings.md). For large $s$ this test depends only on the residue modulo $2^{839s}$, so its frequency estimate applies. This is a bound on distinct residues, even if many integers share a residue.

For the positive direction suppose $F^d(n)=2^k F^d(z)$, and let $a$ be the number of odd inputs among the first $r$ shortcuts from $c$. For any $j>0$, a sufficient condition to obtain $F^d(y)=F^d(n)$ with low block $c$ is

$$
 a+j\le d,\qquad r+C(a,j)\le k+a+j.
$$

Here $C$ is the [position clock](positions.md). Factor $F^{a+j}(z)=2^t v$ with $v$ odd. Then $t\ge a+j$ and $v$ is prime to three. Reach $v$ in $k+t$ steps at depth $a+j$ from the requested low block. Restoring the divisions gives $F^{a+j}(y)=F^{a+j}(2^k z)$, so the equality persists to depth $d$. For a full class take $k$ sufficiently large and increase $d$ as needed. Conversely the zero residue gives divisibility.

[Low blocks](../../ConjectureLab/CollatzPartnerResidues.lean) · [Dichotomy and explicit completion bounds](../../ConjectureLab/CollatzResidueDichotomy.lean)

## A single short interval with many representatives

Use nonnegative integer parameters. Let $q$ bound the number of odd inputs in the low block, and $2^b$ be the desired multiplicity **per residue**. Take any $j>0$ and any $k$ satisfying

$$
 r+C(q,j)+4q+6b\le k.
 \tag{2}
$$

A family at depth $d$ with high quotient $X$ is a collection in the integer interval $[2^k X,2^k(X+1))$. Each $c<2^r$ having at most $q$ odd inputs in its first $r$ shortcuts has at least $2^b$ representatives $y$ in this interval with $y\bmod 2^r=c$ and $F^d(y)=F^d(n)$. Taking $q=r$ includes every residue.

If $n$ belongs to a full class, then for any fixed parameters satisfying (2) there are such families with arbitrarily large $X$. The interval length $2^k$ stays fixed, while the meeting depth can change.

To see this, suppose $F^d(n)=2^k F^d(z)$ and $d\ge h=q+j+b$. For each permitted $c$ with odd count $a$, take $2^b$ distinct unit starts of paths to $F^h(z)$ with $q-a+b$ odd inputs, in time $k-r-C(q,j)$. The [inverse tree](../../ConjectureLab/CollatzInverseLabels.lean) needs at most $4(q-a+b)+2b$ steps. Use coverage at precision $a\le q$ to attach the initial part of length $r+C(q,j)$ with $a+j$ odd inputs and low block $c$. Distinct intermediate starts require distinct initial starts.

The full paths have time $k$ and depth $h$ independently of $c$. The [digit identity](../../ConjectureLab/CollatzArrival.lean) forces the common quotient

$$
 X=\lfloor F^h(z)/3^h\rfloor\ge z.
$$

For a full class we may start with a saving of $k+B$ instead, absorbing $2^B$ into $z$ to force $X\ge B$. For a quantitative error bound, replace $z$ by the largest integer with the same $d$-th image. The [uniform preimage estimate](routing.md) then gives, with one absolute $K$,

$$
 0\le F^d(n)-3^d 2^k X\le K\,2^{k+\lfloor419d/210\rfloor}.
 \tag{3}
$$

[Family construction](../../ConjectureLab/CollatzResidueFamilies.lean)

## Depth, size and the leading block

Suppose $n$ reaches 1. Then $F^a(n)=2^t$ for some $a,t$, so $F^d(n)=2^{t+2(d-a)}$ for $d\ge a$. There is an $A(n)$ such that for any parameters satisfying (2) and any $L\ge0$,

$$
 d\ge A(n)+210(k+L)
$$

suffices for a family with $X>0$ and error in (3) strictly below $2^{-L} F^d(n)$. The saving of $k$ is available by the [after-one bound](../../ConjectureLab/CollatzSavingTest.lean). At $d=420s$, taking $k=s$ leaves $L=s-O_n(1)$ bits of relative precision.

For a prescribed head $m>0$ there exists a $J(m)$ with the following stronger conclusion. There is an $A(n,m)$ such that in **every** window $[s,s+J(m)]$ with integer $s\ge A(n,m)$ we can choose $u$ in the window and an index $i$, before choosing any parameters satisfying (2) and $A(n,m)+210k\le4s$. For each such choice there is a family at depth $4u$ with

$$
 \lfloor y/2^i\rfloor=m,\qquad y\ge2^u n
$$

for every integer $y$ in its interval. In particular, for fixed $r$ and $q=r$, the guaranteed number per residue grows at least exponentially in $s$ by increasing $b$ in (2). The interval position can depend on the parameters.

Here are the steps giving the window. Start at depth $d=4s$. Write $l=\lfloor(d-A)/210\rfloor$ with $A$ sufficiently large. Another fixed number of saved bits makes $\lfloor F^d(n)/(3^d 2^l)\rfloor$ exceed any prescribed constant. Apply [bounded ternary truncation](../../ConjectureLab/CollatzSmoothPrefixes.lean) to this quotient with head $2m+1$, dividing by $2^v3^w$ with $0\le w\le J(m)$. At depth $e=d+w$ the image is multiplied by $4^w$, so

$$
 \left\lfloor\frac{F^e(n)}{3^e 2^{l+v+2w}}\right\rfloor=2m+1.
$$

The relative estimate with $L=2m+2$ preserves the head $m$ at index $i=l+v+2w+1$ for the left endpoint of the family. Since $i\ge k$ it holds throughout the interval. Also $2\cdot3^e y\ge F^e(n)$ there. The [growth estimate](../../ConjectureLab/CollatzPartnerGrowth.lean) $F^{4z}(n)\ge192^z n$ for $z\ge a$, with $4\cdot162^z\le192^z$ at $z\ge10$, gives $y\ge2^{\lceil e/4\rceil}n$ by taking $z=\lfloor e/4\rfloor$. Round up to $u=\lceil e/4\rceil$ and extend the equalities to depth $4u$. Since $l$ grows with $s$, the construction can keep $k$ fixed while $i$ grows.

This proves the forward direction of (1). The reverse follows from the [unrestricted size test](../../ConjectureLab/CollatzUnscaledTest.lean). A class missing even one residue cannot be on the component of 1. Whether another cycle could have a full class remains open.

[Relative bounds](../../ConjectureLab/CollatzFamilyBounds.lean) · [Leading blocks](../../ConjectureLab/CollatzFamilyHeads.lean) · [Windows and criterion](../../ConjectureLab/CollatzFamilyWindows.lean)
