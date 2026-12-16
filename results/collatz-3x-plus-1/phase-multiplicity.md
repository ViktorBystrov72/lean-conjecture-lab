# Terminal concentration and the multiplicity of first-arrival odd counts

16 December 2026 · Research manuscript

We give an exact criterion for a loss of lower Rényi dimension in the limiting terminal correction measure $F_4$. It suffices to inspect the empirical corrections on a sparse family of successful integers. A loss at **any** order $q>1$, including the maximum-mass order, requires exponentially many different first-arrival odd counts in the bit length, even within a single small correction interval. The converse criterion concerns empirical concentration. Many different counts alone are not asserted to suffice.

The inputs are [Integer clocks](integer-clocks.md), IC, [Record cuts](record-cuts.md), RC, [Record transfer](record-transfer.md), RT, and [Terminal interval masses](terminal-gauge.md), TG. We use neither mixed moduli nor a bound on the duration of arbitrary successful paths. The new arguments are on paper and have not been refereed or formally verified.

## 1. The measures

Use $T(2x)=x,\ T(2x+1)=3x+2$. Put $\gamma=\log_2 3,\ \lambda=2-\gamma,\ \sigma=\lambda/2$. For a successful integer $v\ge3$ with first shortcut time $t(v)$ to 1 and odd count $d(v)$, write
$$
 k_v=t(v)-2,\qquad w_v=3^{d(v)}2^{-k_v},\qquad
 B(v)=4-w_vv .
$$
Then $T^{k_v}v=4$ and there is no other visit to 4. By the [first-arrival identity](residue.md),
$$
 1/2<v3^{d(v)}2^{-t(v)}\le1,\qquad
 2/v<w_v\le4/v,\qquad 0\le B(v)<2 .
 \tag{1}
$$

For $b\ge2$ integral use the empirical **subprobability**
$$
 P_b=2^{-b}\sum_{\substack{2^b\le v<2^{b+1}\\v\to1}}\delta_{B(v)} .
$$
Let $P_b^{\rm unit}$ retain $3\nmid v$. For a fixed $0<\delta<\sigma$, let $P_b^\star$ retain only the successful $3\nmid v$ in
$$
 \mathcal V_4=\{1,2,3,4\}\cup
 \{v>4:T^i v>v^{1-\delta}\text{ for all }1\le i\le\lfloor\log_2 v\rfloor\}.
$$
The normalization $2^{-b}$ is unchanged. Write $H_2$ for binary entropy in bits and put
$$
 \chi_\delta=1-H_2((1-\delta)/\gamma)>0,\qquad
 \chi=1-H_2(1/\gamma)=\lim_{\delta\downarrow0}\chi_\delta .
$$
RC §2 gives
$$
 \|P_b^\star\|_1\ll_\delta 2^{-\chi_\delta b}.
 \tag{2}
$$

For a finite positive measure $\mu$, write $\|\mu\|_{q,n}$ for the $\ell^q$ norm of the vector of masses of the half-open dyadic cells of length $2^{-n}$. The notation $\|\mu\|_1$ means total mass. For $1<q\le\infty$ put $s=1-1/q$, with $1/\infty=0$. We use
$$
 \underline D_q(F_4)=
 \liminf_{n\to\infty}\frac{-\log_2\|F_4\|_{q,n}}{sn},
 \qquad -\log_2 0=+\infty .
$$
The measure $F_4$ is a probability supported in $[0,2]$. In particular $\|F_4\|_{q,n}\gg 2^{-sn}$.

**Theorem 1.** For any fixed $0<\delta<\sigma$ and $C>1/\chi_\delta$,
$$
 \boxed{\displaystyle
 \underline D_q(F_4)
 =\min\left\{1,\
 \liminf_{n\to\infty}
  \frac{-\log_2\sup_{n\le b\le Cn}\|P_b^\star\|_{q,n}}{sn}
 \right\}.}
 \tag{3}
$$
One may replace $P_b^\star$ by either $P_b^{\rm unit}$ or $P_b$, and one may use all $b\ge n$ in any version.

## 2. Extending the empirical mass

Recall the inverse words to a target $v$, with letters $g_i\ge1$,
$$
 S_i=\sum_{j\le i}g_j,\quad W_i=3^i2^{-S_i},\quad
 B_i=\tfrac13\sum_{j\le i}W_j,\quad z_i=(v-B_i)/W_i .
$$
A word is legal when all $z_i$ are integers. It describes a path with one odd input per letter and total $S_i$ shortcuts from its odd source. The weight at depth $i$ is $W_i$. By IC §§7–8, the image of all weights at depth $D$ to 4 under $B_D$ converges weakly to $h(4)F_4$ with $h(4)>0$.

Fix $b\ge n$, $b\ge2$. At each successful unit $v$ of this octave extend its path to 4 to a common sufficiently large inverse depth $D$ by adding a word of length $D-d(v)$ at $v$ from RT (1). There are finitely many $v$'s, so $D$ can exceed every $d(v)$ by the required fixed amount. The added total weight is at least a positive constant. All added odd inputs are greater than $4v$, and every intermediate even value before $v$ is at least $2^{b+1}$, since the last such value in a chain is twice its endpoint. Thus $v$ is recovered as the first entrance below $2^{b+1}$ in the extended path. Distinct extensions have distinct starts. This is valid also for even $v$, when the first divisions from $v$ toward 4 join the adjacent letter as in RC §2.

The full weight is $w_v$ times the added weight. By affine composition, RC (10), the full correction equals
$$
 B(v)+w_v B',\qquad
 0\le B'\le\tfrac1{12}\sum_{i\ge1}2^{-\lambda i/2},
$$
where the bound follows from RT (1). For a cell $I$ of level $n$, extend the paths of all units with $B(v)\in I$. The full corrections are in a closed enlargement of $I$ of length $O(2^{-n})$, and their combined weight is at least $c_0 P_b^{\rm unit}(I)$ by (1). Take the upper limit in $D$ on this closed set and use weak convergence. Cover the enlarged set by a fixed number of neighboring dyadic cells. Their overlaps are bounded uniformly in $I$. Hence
$$
 \|P_b^\star\|_{q,n}\le\|P_b^{\rm unit}\|_{q,n}
 \ll\|F_4\|_{q,n}\qquad(b\ge n).
 \tag{4}
$$
This argument uses $3\nmid v$. No inverse odd path of positive depth ends at a multiple of three.

To include other $v$'s write $v=2^h u$ with $u$ odd. A power of two contributes at most $2^{-b}$ to the norm. Otherwise $u\ge3$, and $y=(3u+1)/2$ is a unit. For successful $v$, $y\ge5$ and
$$
 B(v)=B(y)+w_y/2 .
 \tag{5}
$$
Indeed the single odd shortcut has additive term $1/2$, followed by multiplier $w_y$. For each $h$, the map to $y$ is injective and $y$ has octave index $j\in\{b-h,b-h+1\}$, $j\ge2$. At resolution $l=\min(j,n)$ the shift in (5) is at most a bounded number of cells. Coarsening the empirical contributions to that resolution, then using (4), bounds their level $n$ norm by a fixed multiple of
$$
 2^{j-b}\|F_4\|_{q,l}
 \le 2^{j-b+s(n-l)}\|F_4\|_{q,n}.
$$
Here one coarse cell contains $2^{n-l}$ fine cells. Summing over $h,j$ gives
$$
 \|P_b\|_{q,n}\ll_q
 \begin{cases}
 \|F_4\|_{q,n},&1<q<\infty,\\
 (1+n)\|F_4\|_{\infty,n},&q=\infty .
 \end{cases}
 \tag{6}
$$
Indeed for $j\ge n$ the coefficients sum geometrically, while for $j<n$ they are $2^{n-b}2^{-(1-s)(n-j)}$. This proves the inequality from left to right, $\le$, in (3) for every version.

## 3. Grouping the contributions at the first failed record

For the reverse bound consider the full image of words to 4 at depth $D$. By TG (13) it is dominated by the sum over successful $v\in\mathcal V_4,\ v\ge3,\ d(v)\le D$, of the measures
$$
 w_v\,\big(B(v)+w_v B_{D-d(v)}\big)_*\xi_{v,D-d(v)} .
 \tag{7}
$$
Here $\xi_{v,j}$ counts the legal words from target $v$ with weight $W_j$ restricted to
$$
 W_i\le\min(1,2v\,2^{-\delta i}),\qquad 1\le i\le j .
$$
It has mass $O_\delta((1+\log v)^2)$ by RC (7), and $B_j\ll_\delta 1+\log v$ by summing the restriction. The sum over all $v$ of these mass bounds times $w_v$ is finite by RC (11). At any fixed $v$ divisible by three, (7) is zero for all $D>d(v)$. Thus those components can be omitted after taking the limit. For the remaining $v$'s one has $v\ge4$, so the octaves $b\ge2$ suffice. These assertions use that 4 is not periodic and cannot be reached from 1 or 2.

Fix a cell level $n$ and an octave $b\ge2$, and put $l=\min(b,n)$. For finite $q>1$ each summand in this octave, for sufficiently large $D$ depending on $b,n$, has norm at level $n$ bounded by
$$
 C_q(1+b)^{C_q}\,2^{-b}
 \left(2^{-(n-l)}\sqrt{1+n-l}\right)^s.
 \tag{8}
$$
This follows from TG (12) on the preimage mesh of length $2^{-n}/w_v\asymp 2^{-(n-b)}$ if $b<n$, using the total mass for coarse lengths. For $b\ge n$ use just the total mass. Constants may also depend on $\delta$.

For $q=\infty$ the same estimate holds with $\sqrt{1+n-l}$ replaced by $1+n-l$. We include the argument to avoid a loss of exponent. At preimage length $\eta=2^{-m}\le1/2$, TG §2.1 gives a bound $O(\eta)$ for one total of the delayed prefix. Summing up to $O(m+1+\log v)$ totals suffices, with a remainder $O(\eta)$. Explicitly in TG (5) use $D_0=\lceil C_0(m+1+\log_2 v)\rceil,\ m_0=\lfloor(1-\tau)D_0\rfloor$. Keep $B_{m_0}$ in the interval enlarged by $\eta$ to account for later contributions. At the base depth $D_0$, sums $S_{m_0}>C_1 D_0$ cost $O(2^{-D_0})$ by RC (4). The delayed comparisons for that same event cost $O_A(\eta (D')^{-A})$ at each later depth $D'$, exactly as in TG (5), because the real range of $B_{m(D')}$ is still $O(\eta)$. This proves the remainder estimate. Mesh lengths between powers of two cost only a bounded factor. Thus the desired maximum bound is $O((m+1+\log v)\eta)$ before the weight $w_v$.

Group the terms of (7) according to the level $l$ cell $J$ containing $B(v)$. Use the triangle inequality and (8) within a group. Every such component has support in
$$
 B(v)+[0,C(1+b)2^{-b}].
$$
Consequently at most $O(1+b)$ groups have support meeting any one level $n$ cell. Hölder's inequality at each cell, or taking the maximum for $q=\infty$, and the factor $2^{-b}$ in (8) now give the following bound for the norm of the entire octave:
$$
 C_q(1+b)^{C_q}
 \left(2^{-(n-l)}\,f_q(n-l)\right)^s
 \|P_b^\star\|_{q,l},\qquad
 f_q(j)=
 \begin{cases}
 \sqrt{1+j},&q<\infty,\\
 1+j,&q=\infty .
 \end{cases}
 \tag{9}
$$
The powers of $1+b$ here are independent of $n$. For the maximum norm this uses $m+1+\log v\ll(1+b)(1+n-l)$.

For any fixed finite collection of octaves the estimates hold simultaneously for all sufficiently large $D$. The terms in other octaves have the summable majorant $C(1+b)^2 2^{-\chi_\delta b}$ for total mass, using the RC §2 count of **all** failing records, including multiples of three. The full measures converge weakly to $h(4)F_4$ and the limiting cell boundaries have zero mass. Use the triangle inequality, pass to the limit at fixed $n$ on a finite collection of octaves, then enlarge that collection. This proves the bound for $\|F_4\|_{q,n}$ by the sum of (9), up to a fixed constant.

To prove (3) let $0<\alpha<1$ be strictly below the empirical lower limit there. At each sufficiently large $l$,
$$
 \sup_{l\le b\le Cl}\|P_b^\star\|_{q,l}\le2^{-s\alpha l}.
$$
For $b\le n$ use this at $l=b$, and for $n<b\le Cn$ at $l=n$. Finitely many small $b$'s cost $O_q((1+n)^{C_q}2^{-sn})$. The sum up to $Cn$ is $O_q((1+n)^{C_q}2^{-s\alpha n})$ by (9). The rest is $O((1+n)^2 2^{-\chi_\delta Cn})$ by total mass, with $\chi_\delta C>1$. Thus $\underline D_q(F_4)\ge\alpha$. Taking the supremum over such $\alpha$, and using nonnegativity for a zero lower limit, proves the missing direction of (3). The larger empirical families and unrestricted suprema lie between the two established bounds by (4), (6). $\square$


## 4. A dimension drop forces many different long clocks

Let $R_b^\star$ count the distinct integers $d(v)$ among starts contributing to $P_b^\star$, and put
$$
 \beta_\delta=\limsup_{b\to\infty}\frac{\log_2(1+R_b^\star)}b.
$$
Use $\beta$ for the corresponding exponent over all successful starts in the octave.

**Theorem 2.** At every $1<q\le\infty$, writing $D=\underline D_q(F_4)$ and $s=1-1/q$,
$$
 D\ge\min\left\{1,\frac{\chi_\delta}{s(\chi_\delta+\beta_\delta)}\right\},
 \qquad
 D\ge\min\left\{1,\frac{\chi}{s(\chi+\beta)}\right\}.
 \tag{10}
$$
More precisely, if $D<1$, then for every
$$
 0<\beta'<\chi_\delta\left(\frac1{sD}-1\right)
 \tag{11}
$$
there exist arbitrarily large $b$, and $n\le b$ with $n\gg_\delta b$, such that the successful units in $\mathcal V_4$ in this octave whose $B(v)$ belongs to **one** level $n$ cell realize at least $2^{\beta' b}$ different values of $d(v)$. The conclusion remains valid for a given $\beta'<\chi(1/(sD)-1)$ after choosing sufficiently small fixed $\delta>0$.

**Proof.** For any fixed $d$, (1) gives at most two possible $t$'s on the octave since
$b\le t-\gamma d<b+2$. At fixed $d,t$, the correction $4-w_vv$ varies on a grid of spacing $w_v\asymp2^{-b}$. Thus an interval of length $2^{-n}$ for $n\le b$ contains at most $C_0 2^{b-n}$ starts for any one count $d$. For each such cell $I$ we have
$$
 \#\{d(v):v\ \text{counted in }P_b^\star(I)\}
 \ge c_0 2^n P_b^\star(I).
 \tag{12}
$$

If $D<1$, choose $D<D'<1$. By (3) infinitely often there exist $n\le b\le Cn$ with $\|P_b^\star\|_{q,n}\ge2^{-sD'n}$. Since this norm is at most the total mass, (2) gives $sD'n\ge\chi_\delta b-O_\delta(1)$. In particular $D\ge\chi_\delta/s>0$ when $D<1$. The interpolation inequality
$$
 \|P_b^\star\|_{q,n}\le
 \|P_b^\star\|_{\infty,n}^{s}\|P_b^\star\|_1^{1/q}
$$
therefore gives some cell $I$ with
$$
 P_b^\star(I)\gg_\delta 2^{-D'n+\chi_\delta b/(q-1)} ,
 \tag{13}
$$
where the second exponent contribution is zero for $q=\infty$. By (12) the base-two logarithm of the number of counts there is at least
$$
 (1-D')n+\chi_\delta b/(q-1)-O_\delta(1)
 \ge\chi_\delta\!\left(\frac1{sD'}-1\right)b-O_{\delta,D',q}(1).
$$
Let $D'$ decrease to $D$ to get (11) and the first inequality of (10). Since $\beta_\delta\le\beta$, sending $\delta\downarrow0$ proves the second inequality. $\square$

In particular any dimension drop would require successful integer inputs $v$ with $d(v)$ at least a fixed positive power of $v$ along an unbounded sequence. More is true. If there are $M$ distinct nonnegative counts in a cell, at least $\lfloor M/2\rfloor$ are at least $\lfloor M/2\rfloor$. Hence for every exponent strictly below the right side of (11), one can require exponentially many different counts above the corresponding exponential threshold by starting with a slightly larger exponent. This is a necessary consequence of a dimension drop, not a claim that such a drop occurs.

## 5. A sufficient condition for the sharp logarithmic entropy term

For fixed finite $q>1$, if
$$
 (q-1)\beta_\delta<\chi_\delta ,
 \tag{14}
$$
then the full Rényi entropy in bits obeys
$$
 H_q(F_4,\mathcal D_n)=n-\tfrac12\log_2 n+O_q(1).
 \tag{15}
$$
Constants may depend on the fixed choice of $\delta$. In particular if the number of distinct successful counts in the octaves is $2^{o(b)}$, then (15) holds for every fixed finite $q>1$ and $\underline D_\infty(F_4)=1$. The same implication holds assuming $2^{o(b)}$ distinct counts only on the selected units for one fixed $\delta$.

Indeed (12) gives $\|P_b^\star\|_{\infty,l}\ll R_b^\star 2^{-l}$ for every $l\le b$. By (2) and interpolation,
$$
 \|P_b^\star\|_{q,l}
 \ll_\delta 2^{-sl}(R_b^\star)^s 2^{-\chi_\delta b/q}.
$$
Insert this into (9) and sum over $b$. By (14) the series
$\sum_b (1+b)^{C_q}(R_b^\star)^s 2^{-\chi_\delta b/q}$
converges. Thus $\|F_4\|_{q,n}\ll(2^{-n}\sqrt n)^s$. The reverse bound follows from the cover in TG (19)–(20), which carries a positive constant mass on $O(2^n/\sqrt n)$ cells, by Hölder. This proves (15). At $q=\infty$ use (10) directly.

For comparison, the unconditional range of TG (2) is $0<q<1/H_2(1/\gamma)$, including Shannon entropy. The quantity $R_b^\star$ above counts different clocks, even when some clocks have many representatives. The trivial bound from the number of failing records gives $\beta_\delta\le1-\chi_\delta$. It recovers the unconditional range at $q>1$ by (14) and $\delta\downarrow0$. The point of (3), (10) and (14) is to isolate a concrete additional obstruction at higher orders. They do not give a subexponential estimate for $R_b^\star$ or settle the remaining entropy orders.
