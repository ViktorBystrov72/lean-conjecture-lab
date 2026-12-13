# Prescribing ternary digits with a fixed number of odd steps

13 December 2026 · [The position clock](positions.md) · [Binary classes](families.md) · [Lean audit](Audit.lean)

**Partial result.** For every $k\ge1$ one can fix the number of odd inputs in advance and prescribe $a$ ternary digits of the start in $O_k(3^{a/k})$ shortcuts. This holds for every $a$ and every positive target prime to three. The constructed start can be much larger than the target. The result gives no descent for a prescribed integer.

## Statement

Use $T(2x)=x$ and $T(2x+1)=3x+2$. All indices, times and precisions below are nonnegative integers. Write $C(a,d)$ for the least common time at which each positive target prime to three can be reached from each start class modulo $3^a$, using exactly $d>0$ odd inputs. The initial integer may depend on the target and the class. Put $W_d=C(0,d)$ and

$$
 D_k=2^{k+2}-2k-4,\qquad L_k(a)=3^{\lfloor a/k\rfloor+16\cdot 2^{k-1}}.
$$

Then for $k\ge1$,

$$
 C(a,D_k)\le L_k(a),\qquad
 C(a,d)+D_k\le W_d+L_k(a)\quad(d\ge D_k).
 \tag{1}
$$

In particular, $C(a,22)\le3^{\lfloor a/3\rfloor+64}$ and $C(a,52)\le3^{\lfloor a/4\rfloor+128}$. The constants are large. The point is that increasing the precision does not require an increase in odd count. Counting still forces $\binom{C(a,d)}{d}\ge 2\cdot3^{a+d-1}$, so at any one fixed depth the growth in $a$ must be exponential.

The second inequality follows from the first by [splicing a prefix](positions.md#bounds-independent-of-the-endpoint). In Lean the index $K$ equals $k-1$.

[Clock estimates](../../ConjectureLab/CollatzMixingClock.lean) · [Digit budget](../../ConjectureLab/CollatzMixingWitnesses.lean)

## The sums to cover

A word with odd inputs at positions $0\le s_1<\cdots<s_d<t$ has value

$$
 B=\sum_{i=1}^d 3^{d-i}2^{s_i}.
$$

The [path criterion](positions.md#which-clock-is-being-measured) gives $C(a,d)\le t$ exactly when these values cover all units modulo $3^{a+d}$. We first cover the class $1\bmod 3$. A common shift of every position by one doubles the value and covers the other class in one extra shortcut.

Concatenating a word of length $t$ and value $X$ with a later word of depth $d$ and value $Y$ gives $3^d X+2^tY$. We always reserve the full length of the earlier word. Consequently independent choices in different blocks respect the strict order of the positions.

[Concatenation](../../ConjectureLab/CollatzPositionPatches.lean) · [Ordered positions](../../ConjectureLab/CollatzMixingPositions.lean)

## Cancellation on a short interval of exponents

A finite sample can have repeated values. Averages count these multiplicities. For a sample of exponents $X$ write $A_X(z)=\mathbb E\,z^{4^X}$. We need the following estimate. For integers $j,b,m\ge0$ with $2^jm\le b$, there is a sample supported in $[0,(j+1)3^b)$ such that, whenever $z^3\ne1$,

$$
\begin{aligned}
 A_X(z)&=0 &&\text{if } z^{3^{b+1}}=1,\\
 |A_X(z)|&\le 2\cdot3^{-m} &&\text{if } z^{3^{c+1}}=1,\\
 c&=(j+1)b+j-(2^{j+1}-2)m.
\end{aligned}
\tag{2}
$$

For $j=0$ use the uniform sample on $[0,3^b)$. The powers $4^i$ run once through the residues $1\bmod 3$ modulo $3^{b+1}$, so a geometric sum gives zero.

For one induction step begin with the previous sample with parameter $2m$ and precision $c_0$. Put $r=b-2m$ and add $3^r I$ to the sampled exponent, independently and uniformly for $0\le I<3^{2m}$. This costs less than $3^b$ more in the exponent. Low frequencies still vanish since raising $z$ to any power of four preserves its order.

Suppose $z^{3^{b+1}}\ne 1$ and $z^{3^{c_0+r+2}}=1$. Apply Cauchy–Schwarz over the previous sample and expand the squared average in $I,J$. The diagonal has weight $3^{-2m}$. For $I\ne J$,

$$
 \nu_3(4^{3^r I}-4^{3^r J})=1+r+\nu_3(I-J)\in[r+1,b].
$$

Thus the corresponding root of unity has order dividing $3^{c_0+1}$ but not dividing three. Each off-diagonal correlation has modulus at most $2\cdot3^{-2m}$ by induction. The square is at most $3\cdot3^{-2m}$. This proves the estimate with new precision $c_0+r+1$ and yields (2).

[Roots](../../ConjectureLab/CollatzMixingRoots.lean) · [Averages](../../ConjectureLab/CollatzMixingAverages.lean) · [Differences](../../ConjectureLab/CollatzMixingDifferences.lean) · [Induction](../../ConjectureLab/CollatzMixingSample.lean)

A packet of $q$ independent exponents $X_i<t$ uses positions $2(it+X_i)$ for $0\le i<q$. Its transform at a root in the second range of (2) with $z^3\ne1$ has modulus at most $(2\cdot3^{-m})^q$ when $b>0$. Indeed each factor sees a power of three times a power of four in its frequency. If an earlier factor reaches order at most three, the chain has passed through order nine, where a factor vanishes. Direct Fourier inversion gives the exponent $1/k$ at depth $k(2^{k+1}-2)$. We next reduce that depth by estimating a second moment.

[Inversion](../../ConjectureLab/CollatzMixingInversion.lean) · [Direct coverage](../../ConjectureLab/CollatzMixingCover.lean) · [First depth bound](../../ConjectureLab/CollatzMixingRate.lean)

## A second moment for each new block of digits

For a sample of word values $U\equiv1\bmod 3$ write $\widehat U(z)=\mathbb E\,z^U$. With $\zeta$ primitive of order $3^{c+1}$ define

$$
 E_c(U)=\sum_{i=0}^{3^c-1}|\widehat U(\zeta^i)|^2
 =3^c\,\Pr(U\equiv U'\pmod {3^{c+1}}),
$$

where $U'$ is an independent copy. The identity follows from orthogonality because the differences are divisible by three. Thus $E_c\ge1$, $E_{c+N}\le3^N E_c$, and multiplying by a power of two leaves the collision probability unchanged.

Assume $U$ has depth $d\le c$. Independently of $U$, sample an earlier packet $V$ of $q$ positions from (2), with precision at least $c+N$ and $b>0$. For its reserved even length $t$,

$$
 E_{c+N}(3^d V+2^t U)
 \le \big(1+3^N(2\cdot3^{-m})^{2q}\big) E_c(U).
 \tag{3}
$$

Frequencies divisible by $3^N$ contribute at most the old energy. On the others, even after taking the $3^d$ power, the order exceeds three. Use the packet bound and $E_{c+N}\le 3^N E_c$ there.

[Pair identity](../../ConjectureLab/CollatzMixingParseval.lean) · [Product of transforms](../../ConjectureLab/CollatzMixingJoin.lean) · [Energy estimate](../../ConjectureLab/CollatzMixingEnergy.lean)

Start with one uniformly chosen exponent from $[0,3^N)$, so $E_N=1$. For $2\le j\le k$, pass from $(j-1)N$ to $jN$ using $q_j=2^j-1$ earlier positions. Set

$$
 s=\sum_{j=1}^{k}(2^j-1)=2^{k+1}-k-2,\quad
 N=\lfloor a/k\rfloor+s,\quad H=s+k,\quad b=N+H+2^{k+1}.
$$

At layer $j$ take $m=\lfloor(N+H)/(2q_j)\rfloor+2$. Then $2^jm\le b$, the precision in (2) is at least $jN$, and $2q_jm\ge N+H+2q_j$. The extra term in parentheses in (3) is at most $3^{-H}$. The previous depth is at most $s\le N$. Induction yields

$$
 E_{kN}(U)\le 1+2(k-1)3^{-H}\le 1+3^{-(s+1)}.
$$

Each position can use the same even time allowance $2(k+1)3^b$.

[Layer parameters](../../ConjectureLab/CollatzMixingLayers.lean) · [Induction on layers](../../ConjectureLab/CollatzMixingTower.lean)

Finally concatenate two independent copies of this sample, each of depth $s$ and length $t=2(k+1)3^b s$. Over the nonzero frequencies the second copy has sum of squared moduli at most $3^{-(s+1)}$. The first copy, whose values acquire a factor $3^s$, contributes at most $2\cdot3^s$ even including frequency zero, by periodicity. Cauchy–Schwarz bounds the sum of the absolute values of the products over nonzero frequencies by $\sqrt{2/3}<1$. The constant term is one. Fourier inversion gives every residue $1\bmod3$ at precision $kN+1$.

Since $a+2s\le kN+1$ and $2t+1\le L_k(a)$, the common shift gives (1). The second moment only has to control the new digits at each layer.

[Two copies](../../ConjectureLab/CollatzMixingPairEnergy.lean) · [Full coverage](../../ConjectureLab/CollatzMixingDouble.lean)

## A separate estimate at small depths

For $h\ge1$ the bound $C(7h,4)\le1552\cdot3^{4h}$ follows by a quadratic adjustment. In general, for $\ell+2\le r$ and $d>0$,

$$
 C(2r+\ell,d+2)\le 13\cdot3^{r+\ell}+C(2r+2,d).
$$

Take $P=2\cdot3^{r-1}$ and $2^P=1+3^r c$ with $3\nmid c$. The early pair at $Px,Py+1$ has value $3(1+3^rc)^x+2(1+3^rc)^y$. Put $x=1+6z$, $y=18\cdot3^\ell-9z$ for $0\le z<3^\ell$. The linear moment $3x+2y$ stays fixed. The quadratic moment changes from its value at zero by $9(4z+30z^2)$ modulo $3^{\ell+2}$. In twice the word value this changes the block starting at digit $2r+2$ by $c^2(4z+30z^2)$ modulo $3^\ell$. All higher terms vanish at this precision. The polynomial is a permutation there since its difference at two arguments is their difference times a unit. Thus we can reserve a fixed low residue, choose the later word, and then fill the last $\ell$ digits using the early pair.

Taking $r=3h$, $\ell=h$ and the [two-position estimate](positions.md#bounds-independent-of-the-endpoint) gives the four-position bound. More generally, if $m\ge1$, $2m\le d$ and $2^m a\le(2^{m+1}-1)N$, then

$$
 C(a,d)+2\le W_d+4617\cdot3^N .
$$

The base case $2a\le3N+7$ uses the two-position bound. Otherwise choose $r=a-N-2$ and $\ell=2N+4-a$. The next parameters are $m-1,N-1,2r+2$ and $d-2$ in place of $m,N,a$ and $d$. They meet the same budget inequality. Since $W_{d-2}\le W_d$ and $13\cdot3^{N+2}+4617\cdot3^{N-1}\le4617\cdot3^N$, the constant is uniform in $m$.

[Quadratic adjustment](../../ConjectureLab/CollatzQuadraticPatch.lean) · [Recurrence](../../ConjectureLab/CollatzPatchClock.lean) · [Uniform budget](../../ConjectureLab/CollatzPatchBudget.lean)

## Consequences for binary blocks

For every $r$ the same time $5r+L_k(r)$ and depth $r+D_k$ suffice for every residue of the start modulo $2^r$ and every positive target prime to three. The first $r$ steps can already require $r$ odd inputs. Only the excess depth $D_k$ is fixed.

If $n>0$ reaches 1, there exists $A$ depending only on $n$ such that its partners at odd depth $d$ represent every binary class modulo $2^r$ whenever

$$
 d\ge A+210(r+L_k(r))+D_k.
$$

Here a partner $y$ at depth $d$ satisfies $F^d(y)=F^d(n)$ with $F(x)=3x+2^{\nu_2(x)}$ for positive $x$. This uses the [saving test](savings.md). The assumption of a visit to 1 is essential to this argument. The estimate does not show that any given positive start passes the test.

[Witnesses and times](../../ConjectureLab/CollatzMixingWitnesses.lean)
