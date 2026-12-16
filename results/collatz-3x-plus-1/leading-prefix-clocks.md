# Effective precision and robustness of the Collatz prefix decoder

This supplement uses the notation and the decoder of [Prefix clocks](prefix-clocks.md), abbreviated PC. Its promise concerns the parities of inputs to the shortcut map $T(2v)=v$, $T(2v+1)=3v+2$ before the **first** visit to 1. The two recovered counts are the shortcut time $t$ and the number of odd inputs $d$. The ordinary time is $t+d$. The promise may bound either the number $k$ of maximal runs of ones or the number $K$ of powers of words of length at most $L$.

Below, $\log$ denotes the natural logarithm, $\gamma=\log_2 3$ and $\ell(v)$ is the bit length of a positive integer. The precision bounds are sufficient worst-case choices. The adaptive test in PC can stop much earlier.

## 1. Integer choices for the analytic bounds

For any band with small odd endpoints $y<2^r$ and upper bound $G\ge1$ on the prefix odd count, put
$$
 D_r=2G+r+2,\qquad
 p_*(r,G,k)=2^{40}r\big(1+k+\ell(D_r)\big).
 \tag{A}
$$
Use $k=K$ in this formula for the block promise. The width of the arithmetic test in PC (5) is at most $(2k+7)2^{-p}$ in base-two logarithms. This test has at most one surviving triple at $p\ge p_*$. One can use this precision directly, or start as in PC §3 and double. In the latter case the first resolution occurs at $p<2p_*$ unless full input or a supplied prefix limit intervenes.

Indeed, by [Matveev, Corollary 2.3, (2.4), (2.6), p. 1219](https://doi.org/10.1070/IM2000v064n06ABEH000314) ([original text](https://www.mathnet.ru/php/getFT.phtml?jrnid=im&paperid=314&what=fullteng&option_lang=eng#page=3)), for three nonzero real logarithms of positive rationals and a nonzero integral linear form $\Lambda$ in them,
$$
 \log|\Lambda|>-C_3 A_1 A_2 A_3\log(eB^*),
 \qquad C_3=\min\{(e/2)30^6\,3^{9/2},\,2^{38}\}.
$$
Here the field is $\mathbb Q$, $D=\kappa=1$, $B^*$ is the maximum absolute coefficient by (1.4) on p. 1218, and each $A_i$ bounds the absolute logarithm, the logarithmic height and $0.16$ from above. Linear independence is unnecessary in this corollary.

For the ratio of distinct centers $Q/Q'$ in the same log window of width at most two, PC §3 gives $1\le B^*\le D_r$ even if the individual shortcut counts are much larger. Use the bases $2,3,y/y'$ and take $A_i$ equal to $\log 2,\log 3,r\log 2$, respectively. If $y=y'$, take base 2 with coefficient zero in the last slot. The resulting lower bound is
$$
 |\log_2(Q/Q')|
 >2^{-C_3(\log 2)(\log 3) r\log(eD_r)}
 >(2k+7)2^{-p_*}.
$$
For the second inequality use $(\log 2)(\log 3)<2$ and $\log(eD_r)\le1+\ell(D_r)$. The slack in the exponent exceeds $k+4$.

For the second pass of PC §6 with $B=2^k n$, one may replace (7) by
$$
 G=(2^k+2^{44}\ell(2B))P .
 \tag{B}
$$
In [Bugeaud–Kaneko, Theorem 2.1, (2.2)](https://arxiv.org/pdf/1704.00432#page=4) ([published version](https://doi.org/10.1017/S0305004117000640)), the rational specialization of Yu's bound at 3 for two bases $2,-y$ gives, for $1\le v\le 2B$ and $1\le y<2^P$ prime to 3,
$$
 \nu_3(2^v y+1)
 < (16e)^6 2^{5/2}(\log 4)^2\frac{3}{(\log 3)^2}
     \max(1,\log y)\log\max(3,v)
 < 2^{44} P\,\ell(2B).
$$
The product of powers is negative. The size parameters are $e,\max(e,y)$, and $2B\ge4$. The last inequality uses $16e<2^6$, $\log 4<2$ and $\log 3>1$. When $k=1$, the elementary lifting argument of PC §6 allows $G=1+\ell(2B)$ from the outset.

### An explicit constant at the one-run obstruction

In PC §6 take $h\ge64$ with $|(\gamma-1)h-2j|<2/h$ and put $p=\lfloor\log_2 h\rfloor-6$. For the two starts in that construction, the error terms after normalization by $2^{b-1}$ have absolute value at most $2^{1-b}$ by PC (1). Indeed the additive correction to each unnormalized leading term is $(2/3)^a-1$. Since $2j<h+1$ and $b=3^h-2j$, this error is below $1/h$. For $\eta=(\gamma-1)h-2j$ we have $|2^{-\eta}-1|\le2|\eta|<4/h$. Both normalized values are therefore within $7/h$ of $4/3$, strictly closer than $2^{-p}/3\ge64/(3h)$, its distance to the grid $2^{-p}\mathbb Z$. They share the first $p+1$ bits. This gives the matching lower order $1+\log(1+\log n)$ for odd one-run starts along a subsequence. It concerns a contiguous prefix.

## 2. Relative error, separation and other radices

The same precision orders in PC Theorems 1–3 suffice for **relative approximations** and for leading digits in any fixed radix. There is also a gap between starts having different clocks. These facts require some care since a relative interval can straddle a binary digit boundary.

Let $n_*$ be any known upper bound for the bit length. Compute the deterministic bands (A) for $n_*$, allowing for both passes if used, without capping their endpoints at the input length. Let $P$ be at least the largest endpoint in either pass, including $L+2$ extra places for the block promise. Include the initial endpoint even for an empty collection of bands. For runs the next endpoint is $p_*$, and for blocks it is $R$ of §3 below. For fixed parameters this $P$ can be chosen of the same asymptotic order in $n_*$ as the corresponding uncapped precision bound in PC.

**Claim.** It suffices to know a dyadic $X=W2^e$ with $W$ a positive integer, $e$ a signed integer and
$$
          X\le x,\qquad x/X\le 1+2^{-P-5}.
 \tag{C}
$$
The bit cost is polynomial in $P+1+\log n_*$ for fixed parameters if the dyadic is supplied in that many bits.

Write $F=\ell(W)-1+e$. When $F<P$, rounding $X$ to the nearest integer gives $x$ exactly, and $x$ has at most $P+1$ bits. Otherwise $x\ge 2^P$, so the large first group or large first run exclusions used in PC remain valid. In PC (3) replace $2^{n-p}w$ by $X$. The rounding term is now bounded by $2^{-P-5}$ in natural logarithms. In PC (5) replace $w$ by $W$ and $n-p$ by $e$. For $a=0$ enumerate the same small tails with the full remaining budget, permitting multiples of 3, and check the residue inequality at $a=0$ too. A literal stripping of zeros from an approximate mantissa would be unjustified. Distinct triples remain separated by (A), and each empty band still votes correctly.

When a tie forces the odd part $z$ of $x$ to have at most $P$ bits, put $c=\max(0,F-P)$. Then $c\le\nu_2(x)$ and $x/2^c<2^{P+2}$. Rounding $X/2^c$ to the nearest integer gives $x/2^c$ exactly by (C). Remove its powers of two and add $c$ to the number of initial halvings thus recovered. This also treats the power-of-two case and the single-block case where the only alternative to a power of two is a bounded start. The small inverse lists and the modular search are still polynomial in the stated size. This proves the claim.

In particular, if $x,x'$ satisfy the same promise with lengths at most $n_*$ and their clock pairs differ, then
$$
                  |\log_2(x/x')|>2^{-P-8}.
 \tag{D}
$$
Otherwise round $\min(x,x')$ down to $P+11$ significant binary digits. The rounding loses a relative fraction less than $2^{-P-10}$. The ratio of the two starts is at most $1+2^{-P-7}$ in the larger-to-smaller direction, so this one dyadic satisfies (C) for both. A common upper bound $n_*=\max(\ell(x),\ell(x'))$ works even across a power of two.

For a fixed radix $b\ge2$, let the supplied digit count be $m$ and use $n_*=m\ell(b)$. Read $h=\min(m,P+10)$ leading digits as an integer $v$. If $h=m$ use the full input. Otherwise $X_0=vb^{m-h}$ has $1\le x/X_0<1+b^{1-h}\le 1+2^{-P-9}$. To form a short dyadic, use binary powering with downward rounding at $H=P+\ell(m)+14$ significant binary digits per product, including the last multiplication by $v$. In the expanded multiplication tree there are at most $m$ products, counting reused subexpressions with multiplicity. Each loses a factor of at most $(1-2^{1-H})^{-1}$ in the exact-to-rounded ratio, so the accumulated factor is at most $(1-m2^{1-H})^{-1}$. A last downward rounding to $P+11$ significant digits still gives (C). Exponents use $O_b(1+\log m)$ bits. The arithmetic cost is polynomial in $P+1+\log m$, and only $O(P+1)$ input digits were used.

## 3. Explicit dependence on the block parameters

To allow both parameters $K,L\ge1$ in PC §7 to vary, take
$$
 H=(1+L)^K,\quad B=2^K(n+2L),\quad r_0=4LH+1,
 \qquad p=p_*(r,G,K),\quad R=16Hp .
 \tag{E}
$$
Use $G=B$ in the first pass and replace $r$ by $R$ at the next band. The end of the band is $R$ even though its vote takes only $p$ leading bits. Retain $B$ as a bound on the shortcut count in every pass.

For a block with start $X$, end $Y$, copy length $l$, number of ones $j>0$ per copy and exponent $m$, put $h(X)=\log_2(X+1)$. In PC (8) we have $|F(X)|\le3^L(X+1)$ and $F(X)\ne0$. Divisibility gives
$$
 ml\le h(X)+\gamma L,\qquad mj\gamma\le h(Y)+\gamma L.
$$
Hence $h(Y)+2L\le 2(h(X)+2L)$, also true for a pure zero block, and for blocks containing a one
$$
 h(X)\le (1+L/\gamma)h(Y)+L^2,\qquad
 h(X)+2L\le (1+L)(h(Y)+2L).
 \tag{F}
$$
The total length of $a$ consecutive blocks starting at $X$ is at most $(2^a-1)(h(X)+2L)$ by summation. This proves the bound $B$. Small lists at width $r$ can use a total length cap of $2^{K+1}(r+2L)$ since a cut may add one fragment.

Consider a group of adjacent blocks containing ones with first odd input $z$. For any state $u$ in the group, apply (F) backwards from the last complete-copy boundary at or before $u$, at distance at most $L$. The group start precedes $z$ by at most $L$ halvings. Consequently
$$
 h(z)\le H(h(u)+3L),\qquad
 \text{group length}\le 2^K(h(z)+3L).
$$
At a terminal group use the endpoint 1 directly to get $h(z)\le H(1+2L)<r_0$. If $\log_2 z\ge R$, each state satisfies $h(u)\ge q=h(z)/(2H)\ge 8p$. Each odd input contributes at most $1/(3u)\le 2^{-h(u)}$ to the natural log error. Thus the group's contribution is at most
$$
       2^{K+2}H q 2^{-q}\le 2^{K+2}H 2^{-4p}\le 2^{-p},
$$
using $q\le 2^{q/2}$ and $K+2+\log_2 H\le3p$. This supplies the uniform constants needed for the empty-band test.

### Why a linear additive term in (F) would fail

For $m\ge1$ take $L=2+2\cdot3^{m-1}$, $A=2^L$ and $w=10^{L-1}$. The lifting identity gives $\nu_3(A-4)=m$. Put
$$
 X_i=\frac{1+A^i(A-4)/3^i}{A-3},\qquad 0\le i\le m.
$$
These are integers. In the numerator after clearing $3^i$, substitute $A\equiv3\bmod(A-3)$ and use $\gcd(3,A-3)=1$. We have $X_0=1$ and $X_{i+1}=(AX_i-1)/3>X_i$. Each $X_{i+1}$ is odd and maps by $w$ to $X_i$. No earlier state equals 1, so the first-visit word from $X_m$ is $w^m$. Yet $h(X_m)>m(L-\gamma)-1$ while $h(X_0)=1$. In particular a bound $h(X)\le (1+L)h(Y)+O(L)$ with an absolute implied constant is impossible. This example forces order at least $L\log L$ at $Y=1$, leaving a gap to (F).

### Bounds on the number of digits and the bit cost

Set $g=\lfloor K/2\rfloor$, and let $b$ be the bound on occupied bands in PC Theorem 3. Write $S=1+K+\log(n+2L)$. With the real estimate alone, $m=2b+1$ bands suffice for $g\ge1$. When $b=g\ge1$, $m=2b$ suffice by the tie rule. Indeed, absent a strict winning vote, all $g$ counted groups must occur in the bands. The first odd input then lies below $2^R$ for the last endpoint $R$. Read $R$ bits and remove the final zeros. For $g=0$ take $m=0$ and decide directly using the bound on a terminal group.

With an absolute $C$ the required prefix length, including possible fallback to full input, is at most
$$
              P_{\rm real}=\min\{n,\ CLH(CHS)^m\}.
 \tag{G}
$$
While $r<n$, $\ell(2B+r+2)=O(S)$, giving (G) by (E). When $R+L\ge n$, the cap permits the full input. For the uncapped relative-error variant of §2 at fixed $K,L$, the same order follows by induction on the fixed number of bands, since $\log r=O_{K,L}(1+\log S)$ at every stage.

Given any such overall precision cap $P$, the bit cost is at most
$$
             [\,2^{K+L}(P+L+1+\ell(n))\,]^{O(K+1)} .
 \tag{H}
$$
In fact there are fewer than $2^{L+1}$ possible words per block. Each exponent in the small lists is at most $2^{K+1}(r+2L)$. Discard longer total lengths before computing the affine inverse. Its operands have $O(2^{K+1}(r+2L))$ bits. Duplicate removal, the modular search of PC §4 and full-input fallback when $n\le P$ all fit (H). The search uses the logarithm of the clock bound in its bit cost.

In particular $\log P_{\rm real}=O(K^2\log(1+L)+K\log S)$, and the logarithm of the time bound is $O(K^3\log(1+L)+K^2\log S+KL)$. For fixed $K$, the procedure takes polynomial time in $1+\log n$ even for $L=O(1+\log(1+\log n))$, and takes $n^{o(1)}$ bit operations for $L=o(\log n)$.

### A second pass uniform in the copy length

For $g\ge2$ use $m_0=b+g-1$ bands in the first pass and let $P_0$ be their last endpoint. Assume there was no winning vote and no full-input fallback. For $g=1$ take $m_0=0$, $P_0=r_0$. In either case at most one counted group has $z\ge2^{P_0}$. If such a group exists there are $g$ counted groups, each consuming at least two blocks including its following zero block. Hence the large group itself contains at most $a_*=1+(K\bmod 2)$ blocks. One may take
$$
       G=(P_0+3L)\left[K2^K+
                     (1+2^{47}L\ell(B))^{a_*}\right].
 \tag{I}
$$

To verify (I), the groups with $z<2^{P_0}$ each have length at most $2^K(P_0+3L)$. For the remaining group write the endpoint as $2^v y$ with $y<2^{P_0}$ odd and $1\le v\le B$. At a backwards step let $D$ be the length already inverted inside that group and $a'$ its number of ones. The endpoint of the current block equals $(2^D 2^v y-c')/3^{a'}$, where $0\le c'\le3^D$. For $A=3^j-2^l$ and $c$ as in PC (8) this gives
$$
 F(Y)=U2^v+V,\quad
 U=A2^D y/3^{a'},\quad V=c-Ac'/3^{a'}.
$$
The log of each absolute nonzero numerator in this common denominator is at most $2(P_0+D+L)$, as is the log of the denominator. This also bounds the logarithmic height of $-U/V$ when defined. For $V=0$ or unequal valuations the upper bound on $\nu_3(F(Y))$ follows directly. Otherwise $-U/V$ is a 3-adic unit and $2^v(-U/V)\ne1$ by $F(Y)\ne0$. Apply the estimate of §1 with second base $-U/V$, allowing either sign, and factor out $-V$. This gives
$$
        ml\le Lmj\le 2^{47}L\ell(B)(P_0+D+L).
$$
Thus each inversion multiplies the bound on $P_0+D+L$ by at most $1+2^{47}L\ell(B)$. This proves (I).

For fixed $K$ and variable $L$, write $M=1+\log(1+\log n)$. Use $m_1=2b+1$ in the second pass, or $m_1=2b$ when $b=g$. The total prefix length is bounded by the smaller of $n$ and
$$
 C_K L H\max\left\{
       (C_K H S)^{m_0},
       \big(C_K H(M+\log(1+L))\big)^{m_1}\right\}.
 \tag{J}
$$
If $r_0+L\ge n$ read the entire input immediately. Otherwise (G) with $m_0$ bounds $P_0$ whenever the second pass is used. Consequently $\log(2G+2)=O_K(M+\log(1+L))$ by (I). The same bound holds for $\log(2G+r+2)$ by induction in (E) for the fixed number of new bands. Bound (H) remains valid since $\ell(G)$ is polynomial in $2^{K+L}(P+L+1+\ell(n))$. This proves (J) and specializes to the exponents of PC Theorem 3 when $L$ is fixed.
