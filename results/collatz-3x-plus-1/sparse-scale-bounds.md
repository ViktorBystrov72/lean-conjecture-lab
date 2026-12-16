# Counting odd runs by charging distinct height levels

For the shortcut map $T(2z)=z$, $T(2z+1)=3z+2$ write $R(x,t)$ for the number of **nonempty** runs of ones among the parities of $x,\ldots,T^{t-1}x$. We allow an arbitrary positive integer $x$ and every integer $t\ge0$. The empty word has no runs. No assumption about repeated states is needed.

Two results use the same elementary argument after the exceptional lengths have been counted.

* With the published interval theorem of [Evertse and Ferretti](https://doi.org/10.4007/annals.2013.177.2.4), the leading constant for the upper bound on logarithmic time per run is $\log_2(357)\log_2(17/10)<13/2$. In particular $2/13$ works in the reciprocal lower bound, with an explicit threshold.
* Under a separate simultaneous interval estimate from the [research manuscript on varying rational systems](polynomial-intervals.md), the logarithmic time is $O(k^{8/9}(1+\log k)^{1/9})$ for at most $k$ odd runs. The second result is a conditional application. The simultaneous estimate has not been established by the Lean proof.

This note refines the fixed-system argument in [A positive expansion for runs](sparse-positive-runs.md). It also gives an explicit integer specialization of the [polynomial time estimate](polynomial-time-and-prefix.md). The [Lean guide](sparse-scale-roots.md) lists the complete hypotheses and the checks at the boundary between the two results.

## 1. Which quantities are bounded

Write $h(x)=\log_2(x+1)$, $o=o(x,t)$ for the odd count, and $y=T^t x$. The estimates below hold for each applicable pair $(U,k)$ in this table. Any larger $k$ can be used throughout.

| Setting | $U$ | Minimum admissible $k$ in the statement |
| --- | --- | --- |
| Arbitrary prefix | $\log_2(1+t/h(x))$ | $R(x,t)$ |
| First visit to 1 at shortcut time $t$ | $\log_2(1+(t+o)/h(x))$ | $R(x,t)$ |
| Nonempty closed walk of shortcut length $p$ | $\log_2(1+p/(5+16\log_2 p))$ | Number of cyclic odd runs |
| Failure of the separation test below | $\log_2(1+p/(5+16\log_2 p))$ | $R(x,t)$ |

For separation let $r\ge0$ be an integer, $p=t+r>0$ and $X=2^r x$. The test requires both
$$
  \operatorname{sgn}(y-X)=\operatorname{sgn}(3^o-2^p),
  \qquad |y-X|>X/(32p^{15}).                                      \tag{1}
$$
The last row applies when either requirement fails. This includes the corresponding [record returns](sparse-separation.md). The ordinary first-visit clock in the second row counts one extra step per odd input.

Write $A=17/10$, $\alpha=\log_2 A$, $\beta=\log_2 357$, $C_*=\alpha\beta$. Denote $\lfloor\log_2 j\rfloor$ and $\lceil\log_2 j\rceil$ for positive integers by $L(j)$ and $J(j)$ respectively, with $L(0)=J(0)=0$ for the integer formulas. Put $[a]_+=\max(0,a)$.

**Theorem 1 (fixed systems).** For every integer $m\ge1$ put
$$
 N_f(m)=2^{89}357^m m^{16}+14+J(m)\le 2^{90}357^m m^{16}.
$$
Each row satisfies
$$
 U\le 15+(\lceil k/m\rceil+1)\alpha+14N_f(m).                      \tag{2}
$$
For $2^n\le\max(k,U)$, $n\ge1$ an integer,
$$
 [n-57-18J(n)]_+ U\le C_* k .                                     \tag{3}
$$
If $2^n\le U$, replace $18$ by $17$. Consequently
$$
 U\le (C_*+o(1))\frac{k}{\log_2 k},\qquad
 k\ge (1/C_*-o(1))\,U\log_2 U
$$
in the limits $k\to\infty$ and $U\to\infty$, respectively. The estimates are uniform over the other parameters. For any fixed $c<1/C_*$ and sufficiently large $p$, every positive closed walk has at least
$$
 c\log_2 p\log_2\log_2 p
$$
cyclic odd runs. The same lower bound applies to $R(x,t)$ for failures of (1). For prefixes use $t$ in place of $p$ and for first visits use $t+o$, with thresholds depending also on $h(x)$. Section 5 gives explicit thresholds. The hypotheses in the table impose no least-period condition.

**Theorem 2 (simultaneous systems, conditional).** Assume the restricted interval estimate in Section 4. The same rows satisfy
$$
 [U-17]_+^9\le 2^{107}(1+L(k))k^8.                                \tag{4}
$$
When $U\ge1$, one may replace $1+L(k)$ by $1+2\log_2 U$. For the actual clock or length $s=t,t+o,p,p$ in the four rows, respectively, suppose $v=\log_2 s\ge68$. In the first two rows also require $v\ge 2\log_2 h(x)$. Then
$$
 v^9\le 2^{127}(\log_2 v) k^8.                                    \tag{5}
$$
In particular the lower bound has order $(\log s)^{9/8}/(\log\log s)^{1/8}$. Formula (5) specifies the uniform range for that assertion. It gives no universal upper bound on the number of runs.

## 2. A common count of length indices

A pair of runs means $1^{b_i}0^{a_i}$. We allow empty initial ones or final zeros. At all internal boundaries the preceding zero count is positive. It is harmless to allow further empty groups of ones. For $q$ pairs set
$$
 e_i=\sum_{j\le i} a_j,\qquad o_i=\sum_{j\le i}b_j,\qquad
 e=e_q,\quad o=o_q,\quad t=o+e.
$$
Let $x_i$ be the consecutive endpoints, $x_0=x$, $x_q=y$. Set $\epsilon=2^{-11}$, $\gamma=\log_2 3$, $\rho=\gamma-1$. We call a length exceptional for $m$ if some positive start and some such description with $q\le m$ satisfy
$$
              h(y)+\epsilon t>A h(x).                              \tag{6}
$$
We will bound the number of distinct indices $L(t)$ of these lengths. The count is simultaneous over the starts, the lengths and $q\le m$.

### 2.1. One bit per zero run

The exact identity for a pair is
$$
 2^{b_i}(2^{a_i}x_i+1)=3^{b_i}(x_{i-1}+1).
$$
It gives $2^{b_i}\mid x_{i-1}+1$. Since $x_i\ge1$,
$$
 2^{a_i}(x_i+1)\le 2(2^{a_i}x_i+1),\qquad
 h(y)\le h(x)+\gamma o-t+q .                                     \tag{7}
$$
Thus the cost of replacing $\log_2 x_i$ with $\log_2(x_i+1)$ is bounded once for the whole run of zeros, however long.

On odd inputs $h$ increases by $\rho$ and on even inputs it decreases by at least $\rho$. For a single pair $b_1\le h(x)$, so $h(y)+\epsilon t\le(1+\rho+\epsilon)h(x)\le A h(x)$. We use $11/7<\gamma<317/200$ from $2^{11}<3^7$ and $3^{200}<2^{317}$. In particular (6) requires $q\ge2$ and $t>0$.

If $t<2^{14}q$ we include the entire range $0\le L(t)<14+J(m)$. Now take $t\ge2^{14}q$. With $f=e/t$ write
$$
 j=\min(4095,\lfloor4096f\rfloor),\quad
 F_e=(j+1)/4096,\quad F_o=(4096-j)/4096,
$$
$$
 a=27F_e/19,\qquad b=5F_o/49,\qquad
 c=1-F_e-a-\gamma b-1/1024 .
$$
Here $F_e\ge f$, $F_o\ge1-f$, their excesses summing to $1/4096$. We claim
$$
                  h(x)<tc.                                        \tag{8}
$$
Indeed (6)–(7) give $h(x)/t<(10/7)(\gamma(1-f)-1+q/t+\epsilon)$. With exact shares instead of $F_e,F_o$ and before subtracting $1/1024$, the margins over $(10/7)(\gamma(1-f)-1)$ are
$$
 10/7-27/19,\qquad 1-5\gamma/49-10(\gamma-1)/7
$$
at $f=1,0$. Both are at least $1/400$. The share enlargement costs at most $(46/19)/4096$, and
$$
 \frac{46}{19\cdot4096}+\frac1{1024}
        +\frac{10}{7}\left(\frac1{16384}+\frac1{2048}\right)<\frac1{400}.
$$
This proves (8) and in particular $0<c\le1$ for each profile used.

### 2.2. Integer coordinates and local bounds

Take $e_0=o_0=0$ and the $q$ coordinates
$$
 z_0=(x+1)3^o,\qquad
 z_i=(2^{e_i}-2^{e_{i-1}})2^{o_i}3^{o-o_i}\quad(1\le i<q).
$$
All are positive. The pair identity gives
$$
             \sum_{i=0}^{q-1}z_i=2^{o+e_{q-1}}(2^{a_q}y+1).       \tag{9}
$$
To see this, after using the identity for pair $i<q$, add the corresponding correction $z_i$ to change the endpoint term to $2^{e_i+o_i}(x_i+1)3^{o-o_i}$. At the last pair there is no correction. This proves (9) including the possible case $a_q=0$.

Round $e_i/t$ and $o_i/t$ down to the nearest multiples $A_i$ of $a/q$ and $B_i$ of $b/q$ respectively. Take the coordinate forms at $\infty$ and $3$. At $2$ replace the first row by the sum of the coordinates. Set
$$
 \begin{aligned}
 \ell_{i,\infty}&=A_i-\rho B_i+a/q+c\,\mathbf1_{i=0},\\
 \ell_{i,3}&=\gamma(B_i+b/q),\\
 \ell_{i,2}&=-A_{i-1\bmod q}-B_i-(1-F_e)\mathbf1_{i=0}.
 \end{aligned}                                                     \tag{10}
$$
With $|p|_p=p^{-1}$ the local logarithms $\log_2|L_{iv}(z)|_v$ are at most $t\ell_{iv}$ plus $o\gamma,-o\gamma,0$ at $\infty,3,2$, respectively. At infinity use (8) for the initial coordinate and $2^{e_i}-2^{e_{i-1}}\le2^{e_i}$ for the others. At $3$ use the factor $3^{o-o_i}$. At $2$ each noninitial coordinate is divisible by $2^{e_{i-1}+o_i}$, and (9) supplies the power $2^{e_{q-1}+o}$ for the first row, with $o\ge t(1-F_e)$. The common offsets cancel in the product.

The even-count list is cyclically shifted at $2$, so
$$
 \sum_{i,v}\ell_{iv}=a+\gamma b+c-(1-F_e)=-1/1024 .
$$
The ranges at the three selected places are at most $3,2,3$ using $0\le A_i,B_i$, $A_i+B_i\le1$, and $0<c\le1$. Put $Q=2^{8t}$ and $w_{iv}=(\ell_{iv}-\bar\ell_v)/8$, where $\bar\ell_v$ is the mean over $i$. These weights sum to zero at each place, and the sum of their ranges is at most 1. Elsewhere use coordinates and weights zero. Since $z$ is integral the other local factors are at most one. Hence
$$
 H_Q(z)=\prod_v\max_i\bigl(|L_{iv}(z)|_v Q^{-w_{iv}}\bigr)
                   \le Q^{-1/(8192q)}.                             \tag{11}
$$
No nonempty subsum of $z$ vanishes.

### 2.3. The published fixed-system estimate

Apply J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), 513–590, [Theorem 1.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4), (1.7) and [Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55). Our forms are independent at each place. The row replacing a coordinate has coefficient one on that coordinate. The weight normalization implies the required upper bound on the sum of the local maxima. The distinguished proper subspace is defined by zero subsums, so positivity excludes it. With $\delta=1/(8192q)$ the fixed systems giving (11) admit the [explicit dyadic translation](sparse-height-increments.md) of the interval theorem. For any one system at most
$$
                        2^{76}4^q q^{16}
$$
indices $L(t)$ occur. For detail, the initial interval costs at most $2^{11}q^2$ indices, and there are at most
$$
 10^5 4^q q^{10}(8192q)^2\ln(6q\cdot8192q)\le 2^{59}4^q q^{14}
$$
other intervals. Each bounds the ratio of the largest to the smallest occurring $t$ by $8192q\ln(6q)\le49152q^2$, hence costs at most $2^{16}q^2$ indices. These coarse bounds suffice and require no locations for the interval endpoints.

In grid units the lists in (10) are weakly increasing and bounded by $19q/27$ and $49q/5$. Their number is bounded by
$$
 \binom{q+\lfloor19q/27\rfloor}q
 \binom{q+\lfloor49q/5\rfloor}q
 \le ((159/50)\cdot28)^q .
$$
Indeed for a list bound $sq$ the binomial theorem at weights $1/(1+s),s/(1+s)$ gives the factor $((1+s)(1+1/s)^s)^q$. Use
$$
 (46/27)^{27}(46/19)^{19}\le(159/50)^{27},\qquad
 (54/5)^5(54/49)^{49}\le28^5.
$$
Including the $4^q$ from the interval theorem gives a base at most $357$. The $4096$ profiles cost $2^{12}$, so the total at dimension $q$ is at most $2^{88}357^q q^{16}$. This bound at least doubles with each increase of $q$. Summing up to $m$ and adjoining the short indices proves the asserted count $N_f(m)$.

## 3. From length indices to distinct height levels

Let $E$ be any finite set containing all the indices $L(t)$ in (6) for $q\le m$. The argument here costs at most $14|E|$ bits on the entire word. It permits repeated visits to the same state and arbitrarily many groups whose lengths have the same index.

Use the potential $V(s,z)=h(z)+\epsilon s$, with $s$ the elapsed time. A pair multiplies $V$ by at most $7/4$, by the single-pair bound in Section 2.1. Every segment of length $u$ increases $V$ by at most $3u/4$, by the bound on $h$ per input.

Consider a group of at most $m$ pairs, starting with potential at most $R\ge1$. Fix any real $Z\ge AR$ strictly below the final potential. Take the shortest prefix ending at a pair boundary with potential above $Z$. For its length $u$ and start $z$,
$$
 V(s,z)\le R,\qquad Z<V(s+u,T^u z)\le(7/4)Z .
$$
It follows that $h(T^u z)+\epsilon u>A h(z)$, since $(A-1)\epsilon s\ge0$. Hence $L(u)\in E$. Also
$$
 Z < Z/A+3u/4,\qquad \epsilon u\le (7/4)Z,
 \qquad Z/2<u\le4096Z .
$$
Thus for $2^j\le Z<2^{j+1}$ one has $L(u)-12\le j\le L(u)+1$. Define
$$
 B_E=\{j\ge0:\ j\text{ an integer},\
                  i-12\le j\le i+1\text{ for some }i\in E\}.
$$
It has cardinality at most $14|E|$. The use of truncated subtraction in Lean gives the same set for $i<12$.

The following argument avoids any assumption that actual potentials increase. For an upper bound $R\ge1$ put
$$
 b(R)=\#\{j\in B_E:R<2^{j+1}\},\qquad F(R)=R\,2^{b(R)}.
$$
Choose the least $D\ge0$ such that $R'=AR\,2^D$ bounds the final potential of the group. Each $Z_i=AR\,2^i$ for $0\le i<D$ has index in $B_E$ by the preceding crossing argument. These $D$ indices are distinct. Their dyadic intervals have upper endpoints strictly above $R$ and at most $R'$. Therefore $b(R')\le b(R)-D$ and
$$
                         F(R')\le A F(R).
$$
This is a comparison for selected upper bounds. $F$ need not be increasing. Across a jump that multiplies the actual potential by at most $M\ge1$, using $R'=MR$ gives $F(R')\le M F(R)$ because $b$ is nonincreasing.

For a word of $k$ pairs split at pair boundaries into $g=\lceil k/m\rceil$ groups. Start at $R=h(x)$. Since $R\le F(R)\le 2^{14|E|}R$ for every $R$, the final potential gives
$$
 t\le 2048 A^g 2^{14|E|}h(x),\qquad
 \log_2(1+t/h(x))\le 12+g\alpha+14|E|.                            \tag{12}
$$

### 3.1. Removing initial zeros

For a prefix write $x=2^u z$, $t=u+v$ where $u=\min(t,\nu_2(x))$. Then $v=0$ or $z$ is odd. The remaining word has a representation with exactly $R(x,t)$ pairs. The endpoint and odd count are unchanged. This includes the case of no odd inputs. Since $h(x)\ge\max(u,h(z))$,
$$
 \log_2(1+(u+v)/h(x))\le1+\log_2(1+v/h(z)).
$$
One more bit suffices for the ordinary first-visit clock since $o\le v$. This proves the first two rows of (2) with $N_f(m)$ replaced by $|E|$, allowing any $k\ge R(x,t)$. For the separation test move $u$ into the target shift. Then $v+(r+u)=p$ and $2^{r+u}z=X$, so (1) is literally unchanged. This removes the initial zeros for that row as well.

### 3.2. The minimum and the join

We recall the [separation argument](sparse-separation.md#a-small-input-forced-by-a-near-return) to keep track of the constants. The [two-logarithm estimate](approximations.md) gives
$$
                  1\le16p^{15}|p\ln 2-o\ln 3|.
$$
Let $a=p^{15}$, $B=3^o x$, $D=2^t y$, $Z=2^p x$, so $D\ge B$. When $3^o>2^p$, the inequality $\ln z\le z-1$ gives $D-Z\ge Z/(16a)$ and (1) holds. Equality of the powers is impossible. In the decreasing case $Z-B\ge Z/(17a)$ by applying the same logarithmic inequality to $Z/B$. Failure of (1) implies $Z-D\le Z/(32a)$, in particular $X\le2y$.

If all true inputs were at least $16p^{16}$, the identity
$$
 B/D=\prod_{\text{odd inputs }w} 3w/(3w+1)
$$
would give $48a(D-B)\le D$ by bounding the product below by one minus the sum of the individual deficits. Then $D\ge Z$ is impossible, since $48a(D-Z)+(48/17)Z>D$ in that range. With $D<Z$ the two bounds give $a(Z-B)\le Z/32+D/48<Z/17$, another contradiction. Thus some input is less than $16p^{16}$.

After removing initial zeros as above, apply this argument to the remaining word and its updated shift. Rename its length, source and shift $t,x,r$. A minimum $z$ among the states, including both endpoints, occurs at a pair boundary because each pair first increases and then decreases. Thus $h(z)\le5+16\log_2 p$. Cut at that boundary and process the suffix first, then the prefix. Their total group count is at most $g+1$. At the join $x\le2y$ gives $V(s,x)\le2V(s,y)$, with elapsed time unchanged. Use the same $B_E$ on both portions. It follows that
$$
 t\le4096 A^{g+1} 2^{14|E|}h(z).
$$
Moreover $r\le 1+h(y)$ and $h(y)\le h(z)+2t/3$, so $p\le2(h(z)+t)$. These estimates imply
$$
              \log_2(1+p/(5+16\log_2 p))
                  \le 15+(g+1)\alpha+14|E|.
$$
For a closed walk rotate to a minimum. The input there is odd, the preceding input is even, and the number of pairs equals the cyclic run count. The argument with $r=0$ gives the same small minimum directly. Equation (12) then gives the stronger bound $12+g\alpha+14|E|$ for that row.

## 4. Alternative input for varying systems

This section states the separate assumption used for Theorem 2. It specializes [Theorem 1 of the manuscript on varying rational systems](polynomial-intervals.md#1-the-estimate) to dimensions at most $m$, $\lambda=1/(8192m)$ and matrices of height parameter $H=1$. All entries are zero or one in this specialization. Define
$$
 P(m)=2^{84}m^8(103+J(m^{13})),\qquad
 N_s(m)=
 \begin{cases}
 0&m<2,\\
 3P(m)&m\ge2 .
 \end{cases}
$$
Indeed the parameters $g,E,M,U$ of that manuscript, with $M$ denoting its auxiliary block count, become $2^{-18}m^{-4},2^{30}m^4,2^{72}m^8,103+J(m^{13})$.

**Simultaneous interval assumption.** For each $m\ge2$ there is a set $S_m$ of at most $P(m)$ nonnegative integers, chosen before any of the following data. Let $2\le q\le m$, take any linearly independent coordinate or sum rows at each of the three selected places and weights of sum zero at each place with total range at most one. Use the other places as in Section 2.2. For this individual system and weights there is a proper rational subspace $W$ given by vanishing subsums such that
$$
 \begin{gathered}
  Q>1,\qquad \ln Q\ge2^{P(m)},\qquad z\in\mathbb Q^q\setminus W,\qquad
 H_Q(z)\le Q^{-1/(8192m)}\\
 \Longrightarrow \quad \lfloor\log_2\ln Q\rfloor\in S_m .
 \end{gathered}                                                     \tag{13}
$$
Here a system is allowed to depend on $Q$ because $S_m$ is common to all systems. The subspace can depend on the system and the weights. In Lean the space is allowed to be defined by any family of zero subsums. The disjointness in EF is unnecessary. The order of quantifiers on $S_m$ is crucial. Taking an unrestricted union of the conclusions of the published fixed-system theorem does not justify (13).

Assuming (13), take the same $Q,z,w$ as in (11). We have $q\le m$, and the subspace is avoided by positivity. For $i=L(t)$,
$$
           2^{i+2}\le4t\le\ln Q\le8t<2^{i+4}.
$$
Thus the index at (13) is $i+2$ or $i+3$. Adjoin $0,\ldots,P(m)-1$ to the two backward translates of $S_m$, retaining only nonnegative indices. This covers all exceptional lengths. Indeed $i\ge P(m)$ implies the required cutoff and also excludes short words by $14+J(m)\le P(m)$. The single-pair case gives no exceptional lengths. We have obtained a common set of size at most $N_s(m)$, so Section 3 gives (2) with $N_s(m)$ in place of $N_f(m)$.

## 5. Fixed-system optimization

The elementary inequalities $2^8\le357$, $357^{27}\le2^{229}$ and $(17/10)^{64}\le2^{49}$ give $8\le\beta\le229/27$ and $\alpha\le49/64$, in particular $1\le C_*<13/2$. Multiplying (2) by $\beta m$ and using $m\lceil k/m\rceil\le k+m$ gives
$$
 \beta m U\le C_* k+H_m,\qquad
 H_m=2^{47}(\beta m)(8m)^{16}357^m.
$$
Here $15+2\alpha+14N_f(m)\le2^{95}357^m m^{16}$, which accounts for the power of two in $H_m$.

For an integer $s\ge1$ suppose $2^n\le sU$. Put $b=47+17J(n)+J(s)$. If $n\le b+10$ the following left side is zero. Otherwise take $m=\lfloor(n-b)/\beta\rfloor\ge1$. Then
$$
 s H_m\le 2^b357^m\le 2^n,\qquad
 n-b-10+1\le\beta m,
$$
since $8m\le\beta m\le n$. Subtracting $H_m\le U$ gives
$$
                      [n-b-10]_+ U\le C_* k.                      \tag{14}
$$
Taking $s=1$ proves the stronger version for $2^n\le U$. If $2^n\le k$ and $nU\le k$ then (3) follows from $C_*\ge1$. In the remaining case use $s=n$ in (14).

For explicit asymptotic thresholds let $0<\eta\le1/2$ and $M_\eta=\lceil128^2/\eta^2\rceil$. For $2^{M_\eta}\le v\le\max(k,U)$ put $n=\lfloor\log_2 v\rfloor$. The elementary inequality $J(n)^2\le4n$ gives $66+21J(n)\le128\sqrt n\le\eta n$. For example $(a+b)^2\le2a^2+2b^2$ gives the first comparison after substituting $a=66$ and $b=21J(n)$ and using $n\ge1$. Thus (3) implies
$$
                 (1-\eta)\log_2 v\, U\le C_* k .                  \tag{15}
$$

For a desired $c<1/C_*$ take
$$
 \eta=\min(1/2,(1-C_*c)/4),\qquad
 P_0(C,c)=2^{\,2^{M_\eta+1}+\lceil4C/\eta^2\rceil}.
$$
Use $C=21$ for both return rows and $C=h(x)$ for both forward rows. Write the relevant length as $s$ and $z=\log_2 s$. If $s\ge P_0(C,c)$ then the denominator $w$ of $s/w$ in $U$ satisfies $1\le w\le Cz$. Since $(\log_2 w)^2\le4w$, we have $\log_2 w\le\eta z$. Hence $U\ge(1-\eta)z\ge z/2\ge2^{M_\eta}$, and $\log_2 U\ge\log_2 z-1\ge(1-\eta)\log_2 z$. Using $v=U$ in (15) proves
$$
 C_* k\ge(1-\eta)^3 z\log_2 z\ge C_*c\, z\log_2 z .
$$
This proves Theorem 1, including $c=2/13$. The threshold is only a sufficient one.

## 6. Simultaneous-system optimization

Continue under (13). Put
$$
 S=2^{97}(1+L(k)),\quad m=2^{\lfloor L(\lfloor k/S\rfloor)/9\rfloor},
 \qquad B_k=\lfloor k/m\rfloor+14N_s(m).
$$
Then $U\le17+B_k$ by (2) with $N_s$ and $\alpha\le1$. For $m\le k$ we have $J(m^{13})\le13(1+L(k))$, so $14N_s(m)\le S m^8$. If $k<S$, then $m=1$ and $B_k=k$, giving $B_k^9\le S k^8$ directly, also at zero.

If $k\ge S$, put $b=S m^9$. The integer choice gives $b\le k<2^9 b$, in particular $m\le k$. Now $m B_k\le k+b$ and
$$
 (k+b)^9\le k^9+(2^9-1)k^8b\le2^{10} k^8b .
$$
This uses $b^j k^{9-j}\le bk^8$ for $1\le j\le9$. Cancelling $m^9$ gives
$$
                 B_k^9\le2^{107}(1+L(k))k^8.                       \tag{16}
$$
This proves (4). For $U\ge1$ and $k\le U^2$, $L(k)\le2\log_2 U$. If $k>U^2$ then $[U-17]_+^9\le U^{16}\le k^8$. This proves the asserted replacement. Consequently, for $U\ge34$,
$$
                       U^9\le2^{118}(\log_2 U) k^8 .
$$
The same inequality holds for any smaller argument at least $34$, since the right side of (2) bounds all smaller arguments too. When $v=\log_2 s\ge68$, the forward hypothesis gives $v/2\le U$. In the return rows $2\log_2(5+16v)\le v$ for $v\ge68$. Indeed if $2^j\le v<2^{j+1}$ with $j\ge6$, then $5+16v\le2^{j+6}$ and $2(j+6)\le2^j$. Again $v/2\le U$. Using the last display at $v/2$ proves (5).

## 7. Integer cutoffs for calculation

The following cutoffs use only integer arithmetic. Set $b_e(k)=\min(k,1+\lceil2k/3\rceil)$ and $r=[L(k)-57-18J(L(k))]_+$. The fixed and simultaneous exponents are
$$
 b_f(k)=
 \begin{cases}
 b_e(k)&r=0,\\
 \min\{b_e(k),\lceil13k/(2r)\rceil\}&r>0,
 \end{cases}
 \qquad b_s(k)=\min\{b_e(k),17+B_k\}.
$$
The first uses Theorem 1, the second uses (13). If $r=0$ the first search has a separate elementary proof of completeness. This includes $k<2^{57}$. The same holds for the second search when $k<2^{97}$ because $B_k=k$ there.

For $0<x<2^n$, let $b$ be the applicable exponent and $M=2^b n$. Every prefix with $R(x,t)\le k$ satisfies
$$
 o+n\le M,\quad t+n<2M,\quad t+o+2n<3M,\qquad
                       T^j x<2^M\quad(0\le j\le t).                \tag{17}
$$
For the elementary part of the bound use [the geometric estimate](sparse-valley-search.md#1-two-choices-of-an-exponent). Remove initial zeros, preserving the odd count and the bit bound on the start. On the resulting at most $k$ pairs the fixed estimate with $n$ in (3) replaced by $L(k)$ gives $rU\le C_*k$ when $r>0$. The simultaneous estimate gives $U\le17+B_k$. In either case $\log_2(1+t'/h(z))\le b'$ on the remaining word of length $t'$ from $z$, using the corresponding nonelementary exponent $b'$. Thus $o+n\le t'+n\le2^{b'}n$. Taking the better of this and the elementary estimate proves the first inequality of (17). Since $2^t T^t x\le4^o x$ and $T^j x\le2^o x$ throughout the prefix, the other inequalities follow.

The [exact run decoder](sparse-run-search.md#2-reading-whole-runs-from-the-binary-input) returns the ordinary first time if the first visit uses at most $k$ odd runs. Its correctness and failure criterion are elementary. Formula (17) bounds the operands. A [leading-bit panel](prefix-clocks.md) may use odd-count cutoff $M-n$ under its stated separation, precision and completion assumptions. Initial halvings still count toward the time.

For any positive closed walk of length $p$ with at most $k$ cyclic odd runs we have
$$
                        p<(296+64b)2^b .
$$
Use [the minimum and Farey cutoff](sparse-valley-search.md) with the updated admissible exponent. The proof of soundness of each positive answer is independent of the interval inputs. Completeness of a negative answer needs the applicable bound on $b$. The estimates $b_f(k)\le(13/2+o(1))k/\log_2 k$ and $[b_s(k)-17]_+^9\le2^{107}(1+L(k))k^8$ describe growth with the run budget. They neither give a practical new numerical exclusion range nor bound the run count needed to reach 1 from an arbitrary start.
