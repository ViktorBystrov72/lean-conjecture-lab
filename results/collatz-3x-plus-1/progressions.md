# Inverse paths and descent inside an arithmetic progression

13 December 2026 · [Position sums](positions.md) · [Saving initial halvings](savings.md) · [Lean audit](Audit.lean)

**Partial results.** Fix any positive modulus $M$ and any residue $a$. It suffices to prove a saving test for the positive integers in this one class, requiring the witness to lie in the **same** class. Every finite list of early tests fails on an entire subprogression. That subprogression contains arbitrarily large starts reaching 1. We do not know how to obtain a success for every start.

We also give a common inverse time for all residues modulo $M$ and all positive targets prime to three. The overhead compared to the unrestricted worst time is $O(M\log(2M))$, independent of the target and the odd count once the latter exceeds a logarithmic threshold. The size of a constructed predecessor can be exponential in this time.

## Three versions of the saving test

Use the ordinary map $C$, the shortcut $T(2x)=x$, $T(2x+1)=3x+2$, and $F(x)=3x+2^{\nu_2(x)}$ for $x>0$. Parameters are nonnegative integers, starts and witnesses are positive unless stated otherwise. A path of time $t$ and depth $d$ takes $t$ shortcuts with $d$ odd inputs, excluding the endpoint. Then $F^d(y)=2^tT^t(y)$ and the ordinary time is $t+d$.

For $s>0$ the test with witness class $b$ asks for

$$
 y\equiv b\pmod M,\qquad F^{420s}(n)=2^s F^{420s}(y).
 \tag{1}
$$

* **One progression.** For any fixed $M,a$, Collatz holds if and only if every $n\equiv a\bmod M$ has some success in (1) with $b=a$. No uniform bound on $s$ is assumed.
* **One prescribed witness class.** For each $n>0$ and any $M,b$, reaching 1 is equivalent to a success in (1) with $2^s\ge n^5$. If $n$ reaches 1 then all sufficiently large $s$ work for all $b$ at once, for this fixed $M$.
* **One multiple.** For each $n>0$, reaching 1 is equivalent to $F^{420s}(n)=2^sF^{420s}(nq)$ for some $s,q>0$. There is no lower threshold on $s$ here beyond positivity.

For the converse implications use the [contraction](savings.md#descent-and-the-role-of-the-constants) on a hypothetical orbit missing 1. Every success forces $2^s y^5<n^5$, and $y$ also misses 1. This contradicts $2^s\ge n^5$ or $y=nq$. For the first version it contradicts the minimality of the least exception in class $a$. If there is any exception, there is one in this class. Indeed, $F(n)$ is prime to three and lies in the same component as $n$ since it is a power of two times a shortcut iterate of $n$. Apply the inverse theorem below with target $F(n)$.

The forward implications follow from the simultaneous construction below. In Lean, a zero witness is allowed by the existential definition. The equation forces positivity whenever $n>0$.

[Inside one class](../../ConjectureLab/CollatzProgressionTest.lean) · [Multiples and delays](../../ConjectureLab/CollatzProgressionDiagonal.lean)

## An exact common time

Write $\mathcal R(M,d,t)$ if for every positive target $x$ prime to three and every residue $b\bmod M$ there exists a path from some $y\equiv b\bmod M$ to $x$ of time $t$ and depth $d$. Let $W_d$ be the [unrestricted worst time](frontier.md). Put

$$
 J=\lceil\log_3 M\rceil,\quad D(M)=2J+6,\quad A(M)=(370669+16J)M.
$$

There exist $1\le j\le D(M)$ and $s\le A(M)$ with $\mathcal R(M,j,s)$. For **every** $d\ge D(M)$,

$$
 t\ge W_d+A(M)\quad\Longrightarrow\quad \mathcal R(M,d,t).
 \tag{2}
$$

Remove the first $j$ odd inputs of an unrestricted path to obtain a suffix from a unit, padded to time $W_d-j$. Prepend a prescribed path to that unit. Any extra time can be spent by halving the intermediate target back to the start of the suffix. This padding keeps the prescribed class unchanged. Conversely $\mathcal R(M,d,t)$ implies $W_d\le t$. Thus for fixed $M$ the least common time, when exponentiated with base two, admits the same exponential rates as $2^{W_d}$, including the question of boundedness at the critical rate.

For an odd modulus alone there is a simpler estimate. If $M\le3^j$, then $\mathcal R(M,2j+1,8M(2j+1))$.

[Uniform budget](../../ConjectureLab/CollatzProgressionBounds.lean) · [Clocks](../../ConjectureLab/CollatzProgressionClock.lean)

### Unordered digits first

At odd modulus $m$ and positive depth $d$, $\mathcal R(m,d,t)$ is equivalent to covering all residues prime to three modulo $m3^d$ by

$$
 B=\sum_{i=1}^d 3^{d-i}2^{s_i},\qquad 0\le s_1<\dots<s_d<t.
$$

Indeed $3^d b+B\equiv2^t x\bmod m3^d$ is the exact path test. First realize the word modulo $3^d$, then cancel $3^d$ in the full congruence. For fixed $b$, as $x$ varies the required $B$ runs over all these residues, since two is invertible modulo $m3^d$. This also proves that any one prescribed starting class has the same common time threshold as all the classes.

Ignore ordering for a moment and allow each exponent to be $0,1,2,3$ independently. These sums represent every integer prime to three in

$$
 (3^d-1)/2\le B\le 2\cdot3^d-2,\qquad d\ge1.
$$

For $d=1$ use $1,2,4$. For the next step set $y=\lfloor B/3\rfloor$. Use the final summand $B\bmod 3$ unless $y$ is divisible by three or exceeds the preceding upper bound. In those cases change $1$ to $4$ or $2$ to $8$, decreasing $y$ by one or two respectively. The adjusted quotient is in the preceding interval and is prime to three. Its lower and upper bounds are both $1\bmod 3$.

[Path criterion](../../ConjectureLab/CollatzProgressionPaths.lean) · [Digit expansion](../../ConjectureLab/CollatzRoughWords.lean)

### Ordering the digits

Choose $1\le i\le m$ with $4^i\equiv1\bmod m$ by pigeonholing powers of four. Put $p=2i$ and write

$$
 2^p=1+B_0 c,\qquad B_0=m3^e,\qquad 3\nmid c .
$$

Here $3\mid B_0$, and $3^e\le3m$ by the order of two modulo powers of three. If $3^d\ge3m^2$ the interval above contains a representative of every required residue modulo $B_0$.

Number the terms from $j=0$ in increasing time order. Put the digit with raw exponent $r<4$ at $4pj+r+pu$, where $u\in\{0,1,2\}$. All these positions fit in the reserved interval $[4pj,4p(j+1))$. Their contributions agree modulo $B_0$, and after removing the weight $3^{d-1-j}$ the three choices cover all lifts by one ternary digit. This uses $(1+B_0c)^u\equiv1+B_0cu\bmod 3B_0$.

Adjust the last term first to match the target modulo $3B_0$. Subtract it and divide by three. The remaining digits already have the required residue modulo $B_0$. Induction matches the entire target modulo $B_0 3^d$ in time $4pd\le8md$. This proves the simpler odd-modulus bound.

[Return](../../ConjectureLab/CollatzProgressionStride.lean) · [One digit and longer lifts](../../ConjectureLab/CollatzProgressionLifts.lean) · [Ordering](../../ConjectureLab/CollatzProgressionWords.lean)

### Separating the powers of two and three

Factor $M=2^r m3^a$ with $\gcd(m,6)=1$. The first $r$ decisions in class $b$ fix an odd count $q\le r$. By the binary digit identity the output runs through the class of $T^r b$ modulo $m3^{a+q}$. It is enough to handle $m3^{a+r}$. Supply $r-q$ extra odd inputs at the target end in $4r$ shortcuts. The total overhead including the original prefix is $5r$ in time and $r$ in odd count.

For $m\le3^j$, $h\ge1$, the mixed-modulus construction gives

$$
 \mathcal R\big(m3^{7h},2j+5,4576m3^{4h}+8m(2j+1)\big).
$$

Use the ordered construction above for $m$ at depth $2j+1$, retaining its precision $B_0 3^{2j+1}$. Put four earlier positions in front of it. Their sum needs a fixed residue modulo $B_0$ and freedom in all higher digits up to modulus $m3^{7h+4}$. Indeed concatenation of an earlier word of length $s$ and value $X$ with a later word of depth $d$ and value $Y$ gives $3^d X+2^sY$. Choose $Y$ to match the lower digits with the reserved residue of $X$, then fill the remaining digits using $X$.

If $e>3h$, translate the four positions $0,1,2,3$ together by $pi$. Their sum is $65\cdot2^{pi}$. Cubing the return advances its precision by exactly one ternary digit, so $0\le i<3^{\max(0,7h+4-e)}$ suffices. If $e\le3h$, use two pairs.

* For the earlier pair, raise the return to precision $m3^{3h}$ by multiplying $p$ by $3^{3h-e}$. The [quadratic adjustment](mixing.md#a-separate-estimate-at-small-depths) now varies $h$ digits above $m3^{6h+2}$ at cost at most $20p3^{4h}$. The coefficient includes the factor $m$, which is a ternary unit. Both terms keep their residues modulo $m$.
* For the later pair put $f=\max(2h+2,e)$. A common shift by a multiple of $p$ first matches the target modulo $m3^f$ within the class of 5 modulo $B_0$. The [two-position lift](positions.md#lifting-two-positions) with return length $p3^{f-e}$ then matches it modulo $m3^{3f}$. This covers the needed precision $m3^{6h+4}$. Its time cost is at most $28p3^{2f-e}\le2268p3^{4h}$.

Adding the costs gives at most $2288p3^{4h}\le4576m3^{4h}$. For the full modulus take $h=\lfloor(a+r)/7\rfloor+1$ and $j=\lceil\log_3 m\rceil$. Since $3^4\le2^7$ we have $m3^{4h}\le81M$. Also $r\le M$ and $\lfloor r/2\rfloor+j\le J$, giving the claimed time and depth.

[Joining lifts](../../ConjectureLab/CollatzProgressionPatch.lean) · [Pairs](../../ConjectureLab/CollatzProgressionPairs.lean) · [Lower digits](../../ConjectureLab/CollatzProgressionLower.lean) · [Mixed modulus](../../ConjectureLab/CollatzProgressionOdd.lean) · [Binary prefix](../../ConjectureLab/CollatzProgressionBinary.lean)

## A common interval and first visits

Suppose $F^d(n)=2^k F^d(z)$ with $n>0$, $d\ge D(M)+b$ and $k\ge A(M)+6b$. Then there is one $X\ge z$ such that each residue modulo $M$ has at least $2^b$ representatives $y$ satisfying

$$
 2^k X<y<2^k(X+1),\qquad F^d(y)=F^d(n).
$$

Use a common schedule $(j,s)$ from the existence statement preceding (2), with $j\le D(M)$, $s\le A(M)$. Take $2^b$ distinct unit predecessors of $F^{j+b}(z)$ at depth $b$ in time $k-s$ by the [inverse tree](partners.md). Join paths of time $s$ and depth $j$ from each desired class. The intermediate states distinguish the starts. Their high quotient is $X=\lfloor F^{j+b}(z)/3^{j+b}\rfloor$. A zero low block would give zero odd steps. The image equality persists to depth $d$.

If $n$ reaches 1, the [saving bound](savings.md) supplies $A_n$ with a saving of $s+k$ at depth $420s$ whenever $A_n+210k\le210s$. Apply the interval construction to $2^k z$ from this saving. This gives $2^b$ simultaneous witnesses for (1) in each residue, in a common interval, provided $D(M)+b\le420s$ and $A(M)+6b\le k$.

For first visits, fix $L\ge2$. There is an absolute $K$ such that at every depth $d\ge D(M)+b$, width parameter $k\ge A(M)+6b$ and shortcut time

$$
 t\ge K+\lfloor419d/210\rfloor+k+L
$$

each positive target $x$ prime to three has a common interval as above with at least $2^b$ starts per residue. Each chosen start $y$ first reaches $x$ at ordinary time $t+d$, stays strictly above $x$ until then, and satisfies $0\le x-3^d y/2^t<2^{-L}$. Start from a [tight path](fusion.md#keeping-the-first-visit) to $2^L x$ and prepend $k$ halvings. The chosen representatives are larger than the dilated start and have its image. This preserves tightness, so the final $L$ halvings give the first visit. At fixed parameters this first-visit requirement preserves the critical rate for $2^t$ as a function of $d$.

[Representatives](../../ConjectureLab/CollatzProgressionPartners.lean) · [First visits](../../ConjectureLab/CollatzProgressionFirst.lean) · [Rates and labels](../../ConjectureLab/CollatzProgressionRate.lean)

## Exact periods of the test

Consider the predicate that $F^d(n)=2^kF^d(y)$ for some $y\equiv b\bmod m$, with $n$ ranging over the positive integers in class $a\bmod m$. For odd $m$ and $d,k>0$, suppose the least common time $t$ exists for $\mathcal R(m,d,t)$. Then the least period **in progression indices** is exactly $2^{t+k}$, for every $a,b$. In terms of the integer $n$ the shift is $m2^{t+k}$.

Write $F^d(n)=2^u x$ with $x$ odd. The predicate holds precisely if $u\ge k$ and there is a path to $x$ of time $u-k$ and depth $d$ from class $b$. If $u\ge t+k$ it holds automatically. Adding a multiple of $m2^{t+k}$ preserves this sufficient divisibility by the binary digit identity. If $u<t+k$, the same addition preserves $u$ and changes $x$ by a multiple of $m3^d$, preserving the path test.

For sharpness, at time $t-1$ a target $x$ is missing from class $b$. Choose $x$ odd by adding $m3^d$ if needed. At time $t+k-1$ we can reach $x$ from some $n$ in class $a$. This input fails. Adding $m2^{t+k-1}$ changes the factor $x$ to $x+m3^d$, which is even, so the new input passes. Any period with smaller binary valuation would have a multiple equal to this half-period modulo the full period.

At modulus $2^r m$ with $m$ odd and the same input and witness class $a$, strip the first $r$ shortcuts. Set $q$ to the odd count of this prefix. At depth $q+d$ the period is given by the preceding formula using the common time for modulus $m3^q$ and depth $d$. The progression index is unchanged and the two factors $2^r$ cancel in the image identity.

[Path test](../../ConjectureLab/CollatzProgressionSaving.lean) · [Last-bit switch](../../ConjectureLab/CollatzProgressionSwitch.lean) · [Removing the prefix](../../ConjectureLab/CollatzProgressionStrip.lean)

### Two examples

With two odd inputs, modulus 5 has least common time 16. At time 15 the residue 32 is missing modulo 45. At time 16 all 30 required residues occur. For a saving of one in class $3\bmod5$, the input 94528 fails and $94528+5\cdot2^{16}=422208$ passes with witness 206848. The least period in indices is 131072.

At modulus 7 no common time exists at depth two. Since $2^6\equiv1\bmod63$, the sums $2^i(3+2^j)$ miss 23 modulo 63 even with unrestricted exponents. The interval of times in (2) requires some lower bound on depth. This example does not establish optimality of $D(M)$.

[Kernel-checked examples](../../ConjectureLab/CollatzProgressionExamples.lean)

## Why a finite range of depths cannot suffice

For any $N\ge0$, one subprogression modulo $M2^{N+1}$ of the class $a\bmod M$ admits no positive saving to that same class at **any** depth $d\le N$. Write $M=2^rm$ with $m$ odd. After the fixed prefix, choose the progression index modulo $2^{N+1}$ to make $T^r n\equiv-1\bmod 2^{N+1}$. This is possible because the index multiplier is $m3^q$, which is odd.

The next $N+1$ inputs are odd. Thus $F^N(T^r n)$ is divisible by exactly $2^N$ in its binary part. Every $F^N(y)$ is already divisible by $2^N$, so no positive saving is possible after stripping the prefix. An earlier success would persist to depth $q+N$, giving the same contradiction. Taking $N=420S$ rules out the first $S$ tests of (1). The common-time theorem applied to subprogressions gives arbitrarily large members reaching 1, which eventually pass.

[Obstruction](../../ConjectureLab/CollatzProgressionObstruction.lean) · [Long delays](../../ConjectureLab/CollatzProgressionDiagonal.lean)
