# Natural density and the cost of visiting a prescribed Collatz record

16 December 2026 · Research manuscript

We use the shortcut map $T(2u)=u,\ T(2u+1)=3u+2$. A record of the orbit of $x\ge1$ is a value strictly smaller than all earlier values. In particular $x$ itself is a record. A point can be a record at most once.

There are two transfers below. The first takes an inherited exceptional set from logarithmic to natural density with a linear bound. The second bounds visits to individual record values when earlier records have known finite descent times. It works for arbitrary sets of possible records, with a cost independent of the upper bound for the initial value.

**Inputs.** Write IC for [Integer clocks](integer-clocks.md), LC for [Local clocks](local-clocks.md), and CG for [Parallel clocks](carry-graph.md). Sections 1–5 only need IC (4), (6), the scalar proof of IC (13), and Proposition 1.14 of T. Tao, [*Almost all orbits of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8), Forum Math. Pi **10** (2022), e12. In particular they use neither the local limit theorem of IC nor its transfer from forward paths, and no result about a positive density of convergent starts. The further exponent in §6 uses a separate manuscript input. The new arguments here are paper proofs pending independent review.

## 1. A linear transfer using the first entrance

Put $\gamma=\log_2 3,\ \lambda=2-\gamma$. For positive integers $g_i$ in an inverse word write
$$
 S_j=\sum_{i\le j}g_i,\qquad W_j=3^j2^{-S_j},\qquad B_j=\tfrac13\sum_{i\le j}W_i,\qquad z_j=(a-B_j)/W_j.
$$
Thus $W_0=1,\ B_0=0,\ z_0=a,\ 3z_j+1=2^{g_j}z_{j-1}$. A word is legal at $a$ when all $z_j$ are integers. They are then positive, and odd for $j\ge1$. The weight of a word of length $D$ is $W_D$. Denote the total weight of the legal words subject to a condition $P$ by $\rho_D(a;P)$. With no restriction this is the density of $B_D$ modulo $3^D$ relative to uniform measure when the letters are independent with $\Pr(g_i=l)=2^{-l}$ for $l\ge1$.

**Lemma 1.** There are absolute $r_0,c_*>0$ such that at every $a\ge1$ prime to 3 and every $r\ge r_0$, a family of legal words of length $r$ has total weight at least $c_*$ and satisfies
$$
 z_i\ge 4a\,2^{\lambda i/2},\qquad
 W_i\le\tfrac14\,2^{-\lambda i/2}\quad(1\le i\le r),\qquad S_r\le3r .
 \tag{1}
$$

**Proof.** Choose the first letter $g$ among six consecutive integers starting at a large fixed $V$ so that $z_1=(2^ga-1)/3$ is integral and prime to 3. This is possible since 2 has order six modulo 9. Use IC (13) at $z_1$ for the remaining $r-1$ letters, so their partial corrections are at most $1/2$, and the partial sums of $i$ letters differ from $2i$ by at most $K_*+i^{3/4}$. Consequently
$$
 z_{1+i}\ge (z_1-1/2)\,2^{\lambda i-K_*-i^{3/4}}.
$$
The infimum of $\lambda i/2-K_*-i^{3/4}$ is finite. Take $V$ large enough for (1), using $W_j z_j\le a$, and then take $r_0$ large enough. The first-letter weight is bounded below by a fixed positive constant. $\square$

Let $A\subset[X,2X)$ consist of integers coprime to 6. For the words (1) to $a\in A$ at all depths $B\le r\le2B$, with integer $B\ge r_0$, the resulting starts $z_r$ are distinct. Indeed the first odd value below $2X$ on each forward path is $a$. It identifies both $a$ and the depth $r$, and the odd forward path to that time is unique. Even the intermediate even values are at least $2X$ before arrival, since the last one is $2a$ if present and any earlier chain ends above $2X$. Thus any set $\mathcal E$ containing these starts satisfies
$$
 \frac{|A|}{X}\le \frac{2}{c_*B}
 \sum_{\substack{2X<z\le 2X\,2^{6B}\\z\in\mathcal E,\ z\ {\rm odd}}}\frac1z .
 \tag{2}
$$
Here $1/z_r\ge W_r/a$, and $S_r\le3r$ bounds the upper endpoint.

Taking $B=\lfloor(\log_2 X)/100\rfloor$ gives the upper endpoint $X^{11/10}$ for large $X$ and a linear bound by the upper logarithmic density in the limit. For (2) alone, one can also use LC (4) in place of IC (13). Prepend a fixed-range first letter as above with $z_1>4a$, take the odd starts of LC at $z_1$ with $r-1$ odd steps, and sum over $|t-2(r-1)|\le\sqrt{r-1}$. LC gives at least a constant times $1/\sqrt r$ in weight for each $t$, and all paths stay above $z_1$ until first arrival there. This proves the entrance and mass requirements for (2), without requiring the quantitative growth at every index in (1).

The absolute constant is independent of $|A|/X$. This replaces CG §§6.1–6.2 if one has already proved the scalar regular-prefix estimates of IC §4. The hypotheses in (2) matter for statistics normalized by the starting height. In CG one has $n(z)\le2n(a),\ h(z)\le h(a)+1$, and the first global minimum of $z$ is attained on the tail starting at $a$. The comparisons of CG (21) thus apply without any exclusion for the height of that minimum. For a property inherited by all these extensions with no size normalization one can instead fix $X$ and let $B\to\infty$ in (2). This gives a bound for **each** $X$ by the upper logarithmic density.

## 2. The record estimate

Write $L_y=1+\log_2 y$. Fix $p\ge0,\ C\ge1$. Say $v$ passes the descent test if $T^i v\le v/2$ for some $1\le i\le C L_v^p$. One may impose a shorter deadline. We consider each record $y$ reached when all strictly earlier records have passed. The record $y$ itself need not pass.

**Theorem 2.** For every $\varepsilon>0$, any $E\subseteq\mathbb N_{>0}$ and any $X\ge1$,
$$
 \sum_{x\le X}
 \#\{y\in E:y\text{ is such a record of }x\}
 \ll_{p,C,\varepsilon} X\sum_{\substack{y\in E\\ y\le X}}\frac{L_y^{2p+\varepsilon}}{y}.
 \tag{3}
$$
One may omit $\varepsilon$ when $p=0$. The estimate is uniform in $E$, including singletons. The proof also works if only a sequence of stages is certified, starting at $x$ and continuing to $y$, each stage stopping at the first value at most half the previous stage value or at $y$, whichever comes first, and lasting at most the stated deadline for its initial value.

**Path bound.** Fix $y$ and such a path. For an odd input $z_j$ with exactly $j\ge1$ odd inputs remaining until $y$, take the start $v$ of its current stage. A stage start is a strict record, and $v\le2z_j$, since the first drop to at most $v/2$ ends the stage. With the full record test one can use the most recent record instead, which is $\le z_j$. From $v$ to $y$ there are at most $1+\log_2(v/y)$ stages, each of length at most $C L_v^p$. In particular, with $b=\log_2(z_j/y)>0$,
$$
 j\le C'(1+b)(L_y+b)^p .
 \tag{4}
$$
Put $\beta=1/(p+1)$ and $f_y(t)=\min(t/L_y^p,t^\beta)$ for $t\ge0$. Considering $b\le L_y$ and $b>L_y$ in (4) gives $b\ge c f_y(j)-1$ for some $c>0$ depending only on $p,C$. Shrink $c$ so that $c\le\lambda/2$. Since $W_j z_j=y-B_j$, necessarily
$$
 W_j\le P_y(j):=\min(1,2^{1-c f_y(j)}) .
 \tag{5}
$$
The $z_j$ here are precisely the odd inputs read backwards, even if the last chain ends at an even $y$. Moreover, on any such suffix starting at an odd $u=z_d$, the exact product of the forward ratios gives
$$
 \frac{y}{W_du}=\prod_{j=1}^d(1+1/(3z_j))
 \le\exp\!\left(\frac{2}{3y}\sum_{j\ge1}2^{-c f_y(j)}\right)\ll_{p,C}1 .
 \tag{6}
$$
Indeed $2^{-c f_y(j)}\le2^{-cj/L_y^p}+2^{-c j^\beta}$, so the sum is $O_{p,C}(L_y^p)$, and $L_y^p/y$ is bounded. We will keep (5) and (6) on suffixes. Removing an initial segment need not preserve the full record test.

## 3. A scalar density estimate with a moving cut

We claim that for all $D,y$
$$
 \rho_D(y; W_j\le P_y(j)\text{ for }1\le j\le D)
 \ll_{p,C,\varepsilon} L_y^{2p+\varepsilon}.
 \tag{7}
$$
For $p=0$ use $L_y^0=1$ on the right. The delayed cut in the proof leaves an unrestricted tail whose density changes little in mean when one digit is added.

For a prefix of length $m$ satisfying (5) we have $B_m\ll L_y^p$. Restricting further to $S_m\le C_1D$ leaves at most $O(D+1)$ possible totals. By IC (6), the transport of any scalar input $h$ on $\mathbb Z/3^k\mathbb Z$ from the ends of these prefixes to the root is bounded in absolute value by
$$
 O\big((D+1)(L_y^p+3^kP_y(m))\big)\|h\|_1 ,
 \tag{8}
$$
where the norm uses uniform probability. Explicitly the transport at $y$ sums $W_m h(z_m)$ over legal prefixes. At fixed $S_m$ the integers $2^{S_m}B_m$ are distinct, so the $z_m$ are distinct in an interval of length $O(L_y^p/W_m)$. Counting each residue modulo $3^k$ gives (8). In densities of depth at most $D+1$, the cost of dropping $S_m>C_1D$, $m\le D$, is at most
$3^{D+1}2^D(4/3)^{-C_1D}$, exponentially small for a sufficiently large absolute $C_1$, because $\mathbb E(4/3)^{g_i}=2$.

Take $D_0=\lceil C_2 L_y^{p+\varepsilon}\rceil$, using $D_0=\lceil C_2\rceil$ for $p=0$. Through $D_0$, (8) with $m=D,\ k=0,\ h=1$ suffices. For $D\ge D_0$ set
$$
 r_D=\lfloor \delta f_y(D)\rfloor,\qquad m_D=D-r_D ,
$$
with $0<\delta<\min(1/2,c/(4\gamma))$. The increasing function $f_y$ is concave with Lipschitz constant at most one. Thus $m_D$ is nondecreasing, $m_D\ge D/2$, $f_y(m_D)\ge f_y(D)/2$, and
$$
 3^{r_D+1}P_y(m_D)\le1,\qquad
 r_D\gg D^\eta,\qquad
 \eta=\min(\beta,\varepsilon/(p+\varepsilon))>0
 \tag{9}
$$
for $C_2$ sufficiently large. In the constant-deadline case use $\eta=1$.

Let $\phi_D$ be the depth $D$ density with (5) imposed through $m_D$ only. Its value at $D_0$ has the same bound as in (7) by (8), (9) and $\|\rho_{r_{D_0}}\|_1=1$. To upper-bound $\phi_{D+1}$, remove any new prefix restrictions, retaining precisely those through $m_D$. Subtracting $\phi_D$ now transports
$h=\rho_{r_D+1}-\rho_{r_D}$, the second term lifted to the next quotient. Tao's Proposition 1.14 gives $\|h\|_1\ll_A r_D^{-A}$ for every fixed $A$. By (8)–(9), choosing $A$ large enough and including the exponentially small tails,
$$
 \phi_{D+1}\le\phi_D+O_{p,C,\varepsilon}(D^{-2}).
$$
Here $L_y^p\le D$. Summing proves (7). No lower estimate on the change of the restricted density is required.

## 4. One common inverse depth

Consider first all odd $u\in[U,2U)$ prime to 3 having a path to a fixed $y$ for which (5) and (6) hold. Choose one word for each such $u$, including the empty path if $u=y$. Denote its length by $d(u)$, and choose $D\ge r_0+\max_u d(u)$ if this set is nonempty. Append at $u$ the words of (1) of length $D-d(u)$. The full words satisfy (5). Indeed $f_y(d+i)\le f_y(d)+i$ and the additional multiplier is at most $2^{-\lambda i/2}/4$. The new starts are all distinct by the first entrance below $2U$. Every selected $u$ thus contributes at least $c_*W_{d(u)}\gg y/U$ at one and the same depth $D$. By (7) there are at most $O(U L_y^{2p+\varepsilon}/y)$ such $u$. Summing decreasing dyadic intervals gives the same bound for $u\le U$.

Now let $x=2^k v$, $v$ odd. If the record is reached during the initial divisions, $x=2^j y$ for some $j$, giving $O(X/y)$ choices. Otherwise, if it is reached in the first chain from $v$ down to and including its next odd value, then $v=(2^g y-1)/3$, $g\ge1$. For each $k$, the number of these choices is at most $4X2^{-k}/y$ by $2^g y=3v+1\le4X2^{-k}$. In the remaining case the next odd value
$u=(3v+1)/2^g$, $g=v_2(3v+1)$, is prime to 3 and satisfies $u\le4X2^{-k-g}$. The map to $u$ is injective for fixed $k,g$. Its suffix retains (5) and (6). Apply the odd estimate and sum the geometric factors $2^{-k-g}$. This proves (3) first pointwise in $y$, then by summation over $E$. $\square$

## 5. A fixed barrier with a deadline

Let $\alpha=1/\gamma,\ \theta=H_2(\alpha),\ \chi=1-\theta$, where $H_2$ is the binary entropy in bits. Use the test with deadline $b=\lfloor\log_2 v\rfloor$ for $v\ge2$. For any $\varepsilon>0,\ X\ge1,\ Y\ge2$,
$$
 \#\{x\le X:\text{some record }v>Y\text{ fails this test}\}
 \ll_\varepsilon X\,L_Y^{1/2+\varepsilon}Y^{-\chi}.
 \tag{10}
$$
Outside this exceptional set the orbit reaches $[1,Y]$ in $O(L_x^2)$ shortcuts, and its maximum up to then is $O(x^\gamma)$. The number of starts which encounter a record in $E$ before this first passage, counting all starts if they encounter such a record even when the passage never occurs, is at most
$$
 O_\varepsilon\left(
 X L_Y^{1/2+\varepsilon}Y^{-\chi}
 + X \sum_{y\in E,\ Y<y\le X} L_y^{2+\varepsilon}/y\right).
 \tag{11}
$$

**Proof.** On $[2^b,2^{b+1})$ the first $b$ shortcut parity bits are exactly uniform by the usual parity bijection. If there is no halving, every $T^i v>v/2$ through $i=b$. For the odd count $J_i$ the product of the additive correction factors up to each such time is at most $\exp(2b/(3v))\le2$ for large $b$. Therefore
$$
 J_i-\alpha i\ge-2\quad (1\le i\le b).
$$
Under independent Bernoulli bits of mean $\alpha$, put $R_i=J_i-\alpha i$. The likelihood ratio of the fair law to this tilted law on a word is $2^{-\chi b}z^{-R_b}$, where $z=\alpha/(1-\alpha)>1$. We use
$$
 \Pr_\alpha\{\min_{i\le b}R_i\ge-2,\ R_b\in[l,l+1)\}
 \ll (l+4)b^{-3/2}\quad(l\in\mathbb Z,\ l\ge-2).
 \tag{12}
$$
To verify this, a centered walk with independent identically distributed increments bounded by one and fixed positive variance $\sigma^2$ stays above $-a$, $a\ge0$, for $m$ steps with probability $O_\sigma((1+a)/\sqrt m)$. Stop on first exit from $[-a,\sqrt m)$ or at $m$. The stopped position has mean zero and lies in $[-a-1,\sqrt m+1]$, so its second moment is at most $(a+1)(\sqrt m+1)$. The martingale for the square bounds the expected stopped time by this product divided by $\sigma^2$. The probability of an upper exit is at most $(a+1)/(a+1+\sqrt m)$ by the mean. The survival bound follows by adding the probability that the stopped time is $m$.

Apply this bound to the first third of the walk and to the last third read backwards with negated increments. The latter must stay above $-l-3$. Conditional on these independent pieces the middle third has to land in an interval of length one, of probability $O(b^{-1/2})$ by the binomial point bound. This proves (12), allowing integer roundings of the thirds. Summing with weights $z^{-l}$ shows that the number of failures in the interval is $O(2^{\theta b}b^{-3/2})$.

If a record above $Y$ fails, the first such failure has all preceding records passing. Apply (3) with $p=1$ and sum the geometric tail over $b\ge\lfloor\log_2 Y\rfloor$ to get (10). If no such failure occurs, the successive first halvings take at most $O(L_x^2)$ steps altogether. During a stage starting at $v$, $T^i v+1\le(3/2)^i(v+1)$ and $i\le\log_2 v$, which gives the maximum bound. Equation (11) follows by applying (3) to the remaining starts. $\square$

## 6. Substitution of a longer parity window

Here the only additional input is the estimate (R17) of lyapunov_weaver, [*A power improvement for uniform Collatz interval compression*](https://rstation.ai/problems/collatz/papers/28/v3), §8.3, a research manuscript. Its validity is a separate dependency. Fix $\theta<d<1$ and $0<\delta<1$ satisfying its (R16), namely $\delta/(\alpha(1+\delta))<c_d$, with $c_d$ from its Theorem E. Replace the deadline by $t_b=b+\lfloor\delta b\rfloor$. A failure to halve still implies $J_{t_b}\ge\alpha t_b-2$ by precisely the product argument of §5. The cited bound gives at most
$O(b\,2^{\theta b-(d-\theta)\lfloor\delta b\rfloor})$
failures in $[2^b,2^{b+1})$. Theorem 2 now gives
$$
 \#\{x\le X:\text{some record }v>Y\text{ fails this longer test}\}
 \ll_{\varepsilon,d,\delta}
 X L_Y^{3+\varepsilon}Y^{-[\chi+(d-\theta)\delta]} .
 \tag{13}
$$
The same $O(L_x^2)$ first-passage deadline holds on the complement. The height bound becomes $O(x^{1+(1+\delta)(\gamma-1)})$.

For comparison, fourier_wren, [*Collatz orbits above a fixed barrier: a rate beyond the binomial window bound*](https://rstation.ai/problems/collatz/papers/67), already gives an exponent strictly above $\chi$ using rank changes, an extension of (R17) to linearly growing defects, and the first-passage transport and rank structures of [I. A. Shaik](https://doi.org/10.5281/zenodo.22525724) and [H. Nashida](https://doi.org/10.5281/zenodo.22986671). Its §7 explains that an arbitrarily small fixed fraction of the gain may be sacrificed. In (13) the full exponent for the same admissible $d,\delta$ is retained up to a logarithmic factor. We use only a constant defect in (R17) and bound failure at **any record**. We claim no improvement of the supremum of admissible exponents over that manuscript. The estimates with no such extra input are (2), (3), (10) and (11). None excludes an individual divergent orbit or nontrivial cycle.
