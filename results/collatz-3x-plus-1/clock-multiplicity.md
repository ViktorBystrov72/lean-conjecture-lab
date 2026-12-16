# How many distinct first-arrival clocks occur in a short interval?

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_j(x)$ count the odd inputs in the first $j$ shortcuts. A successful input first reaches 1 at shortcut time $t$, with odd count $d=u_t(x)$ and ordinary time $D=t+d$. A label $\mathcal L$ can be $(t,d),d,t$ or $D$. Write $\nu_L(x)$ for the number of **distinct** such labels among the successful starts in $x,\ldots,x+L-1$. It is zero for a block without a successful start.

**Theorem 1.** There is an absolute $\eta>0$ such that for all sufficiently large $N$, uniformly in $2\le L\le2^{\eta N}$, for a uniform $x$ in the octave $[2^N,2^{N+1})$,
$$
 \boxed{\displaystyle
 \mathbb E(\nu_L(x)-1)_+\asymp\frac{\log_2 L}{\sqrt N},\qquad
 \Pr(\nu_L(x)\ge2)\asymp\min\!\left(1,\frac{\log_2 L}{\sqrt N}\right).}
 \tag{1}
$$
The same results hold on **aligned blocks** $L=2^r,\ x=2^r h$ with $h$ uniform in $[2^{N-r},2^{N+1-r})$. They also hold when all nonarrivals are included as one extra label. For $\log_2 L\ge C\sqrt N$, a probability bounded below by an absolute constant is carried by blocks with $\gg(\log_2 L)/\sqrt N$ different successful labels, separated by at least a constant times $\sqrt N$ in the selected clock. For a pair of clocks the separation holds in both coordinates. In particular, two distinct successful labels occur with probability tending to zero on aligned blocks if and only if $r=o(\sqrt N)$. The last assertion holds over $0\le r\le N$.

**Theorem 2.** Now sample $x$ uniformly among successful starts in the octave, reveal $P=\lfloor x/2^r\rfloor$, and put $I=-\log_2 p_x$ for the information of the actual label under this law conditional on $P$. There is an absolute $\eta'>0$ such that, for $1\le r\le\eta' N$, every fixed $a>0$ and $0<\delta<1$,
$$
 \boxed{\displaystyle
 \mathbb E I^a\asymp_a\sqrt{r/N},\qquad
 \mathbb E(2^{\delta I}-1)\asymp_\delta\sqrt{r/N}.}
 \tag{2}
$$
In particular, for all $0\le r\le N$,
$$
 \boxed{\displaystyle
 H(\mathcal L\mid P)\asymp
 \sqrt{r/N}+\log_2\frac{N+1}{N-r+1}.}
 \tag{3}
$$
The constants in (3) are absolute for sufficiently large $N$. At $r=0$ both sides are zero. In the range of (2) the same assertions hold for a uniform input from the **whole** octave with nonarrival denoted by one extra symbol.

The two scales in (1) and (2) have different meanings. With $\sqrt N\ll r\ll N$, a positive fraction of prefixes admit many distinct successful labels. Yet the error probability of the best single guess tends to zero and so does the mean information still missing. We do not bound the number of possible labels at all exceptional individual prefixes.

**Dependencies.** Denote [synchronization.md](synchronization.md) by SY, [Leading bits](leading-bits.md) by LB and [Sharp one-guess error](prefix-error.md) by PE. The upper estimate in (1) is a finite extension of the comparison argument in SY. The lower estimate and (2) need PE, hence only the scalar supply PE (2a) in addition to elementary and finite arguments. Equation (3) for all $r$ also uses LB (17). None of these results requires the mixed-modulus comparison. The arguments here are paper proofs without separate formal verification or external review.

## 1. Expected number of finite labels

For a block of $L$ starts from $x$, let $K_L(t,x)$ be the number of different finite labels $(u_t(x+i),T^t(x+i))$, $0\le i<L$. It depends only on $x\bmod2^t$. Adding a multiple of $2^t$ preserves the counts and shifts the values at a given count by a common integer, including across a period boundary.

Let $x\bmod2^t$ be uniform subject to any specified $b$ low bits. For $n\ge1,\ 2^bL\le2^n,\ 2b\le n,\ t\ge200n$, we claim
$$
 \mathbb E\big(K_L(t,x)-1\big)\ll n/\sqrt t .
 \tag{4}
$$
This bounds a cardinality, not only the probability of failed synchronization. We recall the details of the comparison rows in SY to make the distinction precise.

### 1.1. A deterministic count on each good scale

At scale $v\ge n$ let $M=100v\le t/2$. Write $\ell_j(a,y)=(a+u_j(y),T^j y)$. At row $s<M$ use
$$
 m_{s,k}=\lfloor3^k x/2^s\rfloor,\quad 0\le k\le s,\qquad
 B_s=\ell_{t-s}(0,m_{s,0}).
$$
At each $k$ compare the labels at count $k$ on the consecutive points $m_{s,k},\ldots,m_{s,k}+128$ along their adjacent edges. Also compare the label at $m_{s,k}$ to the one at $3m_{s,k}+2$ at count $k+1$, and the two adjacent edges from $3m_{s,k}$ to $3m_{s,k}+2$ at that count. All labels use $t-s$ remaining steps. Let $R_s$ be the number of failed comparisons and $C_s$ the number failing in the cell $k=0$.

The comparison graph in a row is connected because
$3m_{s,k}\le m_{s,k+1}\le3m_{s,k}+2$. Removing $R_s$ edges creates at most $1+R_s$ components. Consequently at most $R_s$ distinct row labels differ from $B_s$. Also $C_{s+1}=0$ implies $B_s=B_{s+1}$ when $s+1<M$. If $m_{s,0}$ is even, then halving gives $m_{s+1,0}$. If odd, it goes to $3m_{s+1,0}+2$ with count one, covered by the cross-count test in row $s+1$. Thus for a lower cutoff $b'\le v/2$, the number of distinct row labels other than $B_{b'}$ at row $s\ge b'$ is at most
$$
 R_s+{\bf1}_{B_s\ne B_{b'}}\le R_s+\sum_{b'<l\le s} C_l .
 \tag{5}
$$

The block is good at scale $v$ when $u_M(x+i)\le61v$ for all members. Every member of a good block has more than $v$ usable rows, on which its finite label occurs in the displayed graph. Indeed use
$A_s=2^s(T^s(x+i)+1)-3^{u_s(x+i)}x$.
We have $A_0=i+1,\ A_s\ge2^s,\ A_{s+1}\le3^{T^s(x+i)\bmod2}A_s+2^s$. If the current state is above its row point by more than 128 then $A_s\ge128\cdot2^s$. It cannot be below its row point. If the number of usable rows is $V$, this gives
$$
 2^M\le A_M\le3^{61v}(129/128)^M 2^V(i+1).
$$
Since $i+1\le 2^v$ and $3^{61}(129/128)^{100}4<2^{100}$, one has $V>v$.

Choose one representative of each different final label other than $B_{b'}$. Each is seen at more than $v-b'$ different rows from $b'$ onward. Two distinct labels seen on the same row are counted separately by (5). Hence on a good block
$$
 (v-b')(K_L(t,x)-1)\le
 \sum_{s=b'}^{M-1}R_s+M\sum_{s=b'}^{M-1}C_s .
 \tag{6}
$$
No assertion that $B_{b'}$ itself is a label of the block is needed.

### 1.2. Averaging and changing scale

Given the low $s$ bits, each row point is uniform modulo $2^{t-s}$ because its coefficient on the remaining high part is odd. The adjacent comparisons have failure probability $O(t^{-1/2})$ by the pair bound of SY, since $s<t/2$. The cross-count comparison is an adjacent comparison on $2m_{s,k},2m_{s,k}+1$ with one extra step, conditioned on even starting residue, at most twice the same order. Therefore the expected right side of (6), conditional on the low $b'$ bits, is $O(v^2/\sqrt t)$. On any event $E$ determined by those bits, with $b'\ge b$,
$$
 \mathbb E[(K_L-1){\bf1}_{E,\ {\rm good\ at\ }v}]
 \ll (v/\sqrt t)\Pr(E).
 \tag{7}
$$
All probabilities here keep the original $b$ prescribed bits.

For a uniform unconditioned residue the probability of a particular member having more than $61v$ odd inputs is at most $2^{-2v}$. Use $\mathbb E 2^{u_{100v}}=(3/2)^{100v}$ and $4\cdot3^{100}\le2^{161}$ as in SY. Conditioning on $b$ low bits costs at most $2^b$. The probability of a bad block at scale $v$ is at most $2^{n-2v}$.

Use the successive scales $v=n,200n,200^2n,\ldots$ while $v\le t/200$. At the first scale take $E$ certain and $b'=b$. At every later scale take $E$ to be failure of goodness at the preceding scale $v/200$, with $b'=100(v/200)=v/2$. Thus the right sides of (7) sum to $O(n/\sqrt t)$, by the exponential bound for the preceding failure. Every sample good at one of these scales is counted at least once, without needing nesting. If the last scale is $v_f$, the remaining contribution is at most
$$
 L\,2^{n-2v_f}\le2^{-2(v_f-n)}\ll n/\sqrt t,
$$
since $t<40000v_f$ and $v_f\ge n\ge1$. This proves (4).


## 2. Proof of Theorem 1

Take $t=N$ in (4). All starts are at least $2^N$. No one can reach 1 before $N$. Thus two starts with the same finite label at $N$ have identical eventual clocks, including the possibility of nonarrival. In the ordinary block use $b=0,\ n=\lceil\log_2 L\rceil$, and in the aligned block use $b=r,\ n=2r$. This gives both upper bounds on decreasing $\eta$.

For the lower bounds write $k=\lfloor\log_2 L\rfloor$, so the first $2^k$ consecutive starts contain every low residue modulo $2^k$. In an ordinary block condition on its starting residue $x\bmod2^k$. Each selected member has the form
$$
 z=2^k h+b_z,\qquad 0\le b_z<2^{k+1}
$$
with the same high digits $h$ uniform on $[2^{N-k},2^{N+1-k})$, where the offset includes any carry. This is also true in the aligned case with no carry. The parity bijection supplies a member of every count $u_k=e\in[0,k]$, which we select using only the offsets.

First use PE §5.1 at fixed offsets, with $L_0\asymp\sqrt N$ as there. Select counts 0 and $\min(k,\lfloor L_0/2\rfloor)$. The probability that both reach 1 with odd counts differing by at least $c_8\sqrt N$ is
$$
 \gg\min(1,k/\sqrt N)
 \tag{8}
$$
for $\eta$ sufficiently small. The two starts lie in $[2^N,2^{N+2})$, so LB (11) with an enlarged interval of width three gives a separation at least a constant times $\sqrt N$ on either first-arrival time as well. This gives the probability assertion and proves the expectation bound whenever $k\le C\sqrt N$ for any fixed $C$.

For larger $k$ we use a simpler one-branch estimate. For any fixed $b_z$ as above, writing $e=u_k(b_z)$, there are absolute $c_2,C_2>0$ with
$$
 \Pr_h\left\{z\to1,\quad
       |d(z)-(N-k+2e)/\lambda|\le C_2\sqrt N\right\}\ge c_2
 \qquad(k\le\eta N).
 \tag{9}
$$
This estimate also gives the central supply in LB (10) directly for all fixed low residues in this range.

To verify (9) take $s=\lfloor\kappa N\rfloor$ for a small absolute $\kappa>0$, and then take $\eta$ sufficiently small. Use the row of PE §2.2 with $x_0=2^k h$ at count $a=\lfloor (s-k)/2+e\rfloor$. Put $m=\lfloor3^a x_0/2^s\rfloor,\ Y=3^a2^{N-s}$. The step in the real coordinate as $h$ increases by one has binary logarithm
$$
 \gamma a+k-s\le-\sigma s+(1+\gamma/2)k,
 \qquad\gamma=\log_2 3,\quad \sigma=1-\gamma/2 .
$$
It is exponentially small. Thus $m$ has point probabilities $(1+o(1))/Y$ on $[Y,2Y)$ by the elementary count PE (6). By PE (2a) there is absolute positive probability of success with $a+d(m)$ within $O(\sqrt N)$ of $(N-s+2a)/\lambda=(N-k+2e)/\lambda+O(1)$.

Compare the actual state with the row as in PE §4. The expected count distance is $O(\sqrt s+1)$, since the increment from $k$ to $s$ is marginally binomial. The expected logarithm of the offset bound $2+Z_s(z)+2^{k+1}W_s(z)$ is $O(1)$ by LB (7), using $s$ a sufficiently large multiple of $k$. Conditional on the lower $s$ bits, the comparisons at $N$ have the bounds in LB §2.1. Their mean cost is $O(\sqrt{(s+1)/(N-s+1)})$, which is smaller than half that positive probability by choosing $\kappa$ sufficiently small. All comparisons use only the common high digits and no independence from the success event is required. This proves (9).

Select $J\asymp k/\sqrt N$ counts $e$ with spacing a sufficiently large fixed multiple of $\sqrt N$. The windows in (9) are then separated by a constant times $\sqrt N$. The expected number of successful selected members in their windows is at least $c_2J$ and the number is at most $J$. With probability at least $c_2/2$ it is at least $c_2J/2$. These hits give distinct labels with the asserted separation. Taking the threshold $C$ large so that $c_2J/2\ge2$ proves the expectation lower bound for the remaining $k$, and completes (1).

For aligned lengths with $r>\eta N$, a uniform aligned block of length $2^r$ contains a uniformly selected aligned subblock of length $2^{\lfloor\eta N\rfloor}$, whose unconditional location has precisely the law in (1). This gives a positive lower bound on the probability of two distinct successful labels. Combined with (8) and the upper bound in (1) this proves the claimed criterion $r=o(\sqrt N)$. We make no upper cardinality claim at those larger lengths.

## 3. Small conditional information with few hidden bits

First work on the whole octave including the common symbol $\partial$. Write $x=x_0+b$ with $x_0=2^r P,\ 0\le b<2^r$. Choose $s=J_0 r$ with a sufficiently large absolute integer $J_0$ as in LB §2.1. Assume $r\le\eta' N$ with $\eta'$ small enough for all the finite-label estimates below. Let $v=N-s$. Reveal the low $s-r$ bits of $P$ first, and denote this information by $\mathcal G$. The rest of $P$ is uniform modulo $2^v$.

Use the common row $m_i=\lfloor3^i x_0/2^s\rfloor$, $0\le i\le s$. For any completion $b$ put
$$
 a=u_s(x),\qquad e=T^s x-m_a .
$$
Both depend only on $\mathcal G,b$, and $0\le e\le1+Z_s(x)+2^r W_s(x)$. Here $W_s=3^{u_s}2^{-s},\ Z_s=T^s x-W_s x$. For each $j\ge1$ consider the finite set
$$
 \mathcal A_j=\{(i,f):0\le i\le s,\ |i-s/2|\le j\sqrt s,\ 0\le f\le2^j\}
$$
with integer coordinates. Assign each completion to the least $j$ with $(a,e)\in\mathcal A_j$. Let $w_j$ be the fraction of the $2^r$ completions assigned to $j$, conditional on $\mathcal G$. The $w_j$ are $\mathcal G$-measurable. We have, for absolute $c,C>0$,
$$
 \mathbb E w_j\le C2^{-cj},\qquad
 w_j=0\quad\text{if }j>s+r+4 .
 \tag{10}
$$
Indeed the marginal count is binomial, the square-root moment of $e$ is bounded by LB (7) and the choice of $J_0$, and deterministically $W_s\le(3/2)^s,\ Z_s\le(3/2)^s$. Use the binomial tail and Markov's inequality for the first claim.

For each prefix $P$, let $\ell_*$ denote the final label, including possible nonarrival, obtained from $m_{\lfloor s/2\rfloor}$ at global time $s$ and initial odd count $\lfloor s/2\rfloor$. All row states $m_i+f$ are at least $2^{N-s}$, so disagreement of their eventual labels implies disagreement at the finite time $N$. Let $M_j$ count the different labels other than $\ell_*$ from all $(i,f)\in\mathcal A_j$, using state $m_i+f$ with initial count $i$. For $j\le s+r+4$,
$$
 \mathbb E(M_j\mid\mathcal G)\ll j^2\sqrt{r/N}.
 \tag{11}
$$
To see this, along the base points $m_i$ the expected number of changed labels between successive counts is $O(j\sqrt s/\sqrt v)$ by the row comparisons in LB §2.1. Their high-part coefficients are odd. At each individual count the expected number of extra labels along $m_i,\ldots,m_i+2^j$ is $O((j+1)/\sqrt v)$ by (4) with $b=0,\ n=j+1,\ t=v$. We chose $\eta'$ small enough that $v\ge200(s+r+5)$ for all sufficiently large $N$. Summing over the $O(j\sqrt s)$ counts proves (11). The common reference is one of the base points, so no additive one is needed.

Write $p_\ell(P)$ for the conditional probabilities on the whole octave, and $p_{j,\ell}(P)$ for the part assigned to $j$. For $0<\alpha<1$, subadditivity of the power and then Hölder give
$$
 \begin{aligned}
 \sum_{\ell\ne\ell_*}p_\ell(P)^\alpha
 &\le\sum_j\sum_{\ell\ne\ell_*}p_{j,\ell}(P)^\alpha\\
 &\le\sum_j w_j^\alpha M_j^{1-\alpha}
 \le\sum_j w_j^\alpha M_j .
 \end{aligned}
$$
The last inequality uses integrality of $M_j$. Take expectations conditional on $\mathcal G$, then use (11), Jensen's inequality and (10). This gives
$$
 \mathbb E\sum_{\ell\ne\ell_*}p_\ell(P)^\alpha
 \ll_\alpha\sqrt{r/N}.
 \tag{12}
$$
For the information $I_0=-\log_2 p_{\mathcal L(x)}(P)$ on the whole octave the conditional mean of $2^{\delta I_0}-1$ is $\sum_\ell p_\ell(P)^{1-\delta}-1$. Dropping the reference term together with the minus one gives the required upper bound by (12).

For every $a>0$ the nonreference contribution to the $a$-th moment is controlled by (12), since $p(-\log_2 p)^a\ll_{a,\alpha}p^\alpha$ on $0<p\le1$. At the reference put $z=p_{\ell_*}(P),\ h=\min(a,1)$. Then
$$
 z(-\log_2 z)^a\ll_a(1-z)^h
 \le\sum_j w_j^h {\bf1}_{M_j>0},
$$
with a zero contribution at $z=0$. Apply (10), (11) again. This proves the moment upper bound for $I_0$.

At every successful sample its conditional probability under the successful law is at least its probability under the whole law at the same prefix. Thus $0\le I\le I_0$ there. The successful fraction is bounded below by PE (2a), so the upper bounds transfer to $I$. For either law a guess of a most likely label has error at least a constant times $\sqrt{r/N}$, by PE (1) and the positive successful fraction. Whenever that guess is wrong the sampled label has conditional probability at most $1/2$, giving information at least one. This proves both lower bounds in (2).

Finally, for $r\ge\eta' N$ the entropy is bounded below by a positive constant by the same argument. LB (17) gives
$$
 H(\mathcal L\mid P)=\tfrac12\log_2\frac{N+1}{N-r+1}+O(1)
$$
on the successful law. Where the logarithm is large this is two-sided up to absolute factors, and where it is bounded the positive lower bound suffices. For $r\le\eta' N$ use (2) and $\log((N+1)/(N-r+1))\ll r/N$. This proves (3). $\square$
