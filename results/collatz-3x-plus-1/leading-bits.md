# How many leading bits determine the two Collatz clocks?

16 December 2026 · Research manuscript

A typical successful input is drawn uniformly from the successful integers in one binary octave. We consider predictors given only an initial string of its most significant bits. We prove two thresholds. Exact prediction with probability tending to one, even allowing any fixed list size, requires all but a vanishing fraction of the bits. At any fixed positive fraction of visible bits, a bounded list suffices for each fixed error tolerance. More generally we determine the order of the optimal list size throughout the range of prefix lengths.

## 1. Statements

Use $T(2u)=u,\ T(2u+1)=3u+2$. Let $u_j(x)$ count odd inputs before shortcut time $j$. A successful $x$ first reaches 1 at shortcut time $t$, with $d=u_t(x)$ and ordinary time $D=t+d$. The label $L$ can be any of
$$
 (t,d),\quad d,\quad t,\quad D .
$$
When needed assign the common symbol $\partial$ to unsuccessful inputs. Put $\gamma=\log_2 3,\ \lambda=2-\gamma$. For
$$
 x\in[2^N,2^{N+1}),\quad 0\le m\le N,\quad r=N-m,\qquad
 P_m(x)=\lfloor x/2^r\rfloor
$$
the observation is the leading 1 and $m$ more bits. Thus $r$ low bits are hidden.

**Theorem 1.** A deterministic prediction based on $P_m$ is the label of
$$
 x_* = 2^r P_m(x)+1\quad(r\ge1).
 \tag{1}
$$
For $r=0$ take $x_*=x$. In a uniform octave, counting also unsuccessful inputs,
$$
 \Pr\{L(x)\ne L(x_*)\}\ll\sqrt{r/N}\qquad(N\ge1).
 \tag{2}
$$
This holds simultaneously for the labels and the success indicator. The proxy has an explicitly skipped prefix
$$
 u_r(x_*)=\lceil r/2\rceil,\qquad
 T^r x_*=3^{\lceil r/2\rceil}P_m(x)+1+(r\bmod2).
 \tag{3}
$$
In particular if $r=o(N)$, the probability of agreement tends to one, also among successful inputs. For these $r$ one can compute a prediction of the exact first-arrival triple on $1-o(1)$ of successful inputs by the parallel circuit of CG applied to $x_*$, using only the visible bits. Its answer for $x_*$ is certified, and its use as a prediction for $x$ can be wrong. There is no negative certificate of nonarrival.

**Theorem 2.** Suppose along an infinite sequence $r\ge\delta N$ for a fixed $\delta>0$. For every fixed $K\ge1$, any predictor using just $P_m$ and outputting at most $K$ candidate labels misses at least a fixed positive fraction of the successful inputs along that sequence, for all sufficiently large $N$. The constant may depend on $K,\delta$. This applies even to randomized prediction with independent randomness and unlimited preprocessing. Together with Theorem 1 it gives an if and only if criterion for vanishing error with a fixed list size.

**Theorem 3.** For the uniform law on successful starts in the octave, let $p_x$ be the conditional probability of the actual label $L(x)$ given $P_m(x)$, with this same law. Uniformly for $0\le m\le N$,
$$
 -\log_2 p_x=\tfrac12\log_2\frac{N+1}{m+1}+O_{\mathbb P}(1).
 \tag{4}
$$
For every fixed $0<\epsilon<1$, the minimum list size needed to cover probability $1-\epsilon$ on that law has order
$$
 \asymp_\epsilon\sqrt{\frac{N+1}{m+1}}.
 \tag{5}
$$
Section 5 gives an explicit construction, first with a table and then in §5.1 **without any table**, by deterministic logspace-uniform circuits of polynomial size and polylogarithmic depth. There is no claim of a serial speedup over iteration.

**Inputs.** Write SY for the project theorem [synchronization.md](synchronization.md), CG for [Parallel clocks](carry-graph.md), IC for [Integer clocks](integer-clocks.md), RC for [Record cuts](record-cuts.md) and TG for [Terminal interval masses](terminal-gauge.md). The finite bound (2) uses only SY and elementary estimates. Its circuit version uses the path control of CG or RC. Theorem 2 uses IC §§1–8 and the regular inverse mass in IC §4. Theorem 3 uses the unconditioned case of TG Theorem 2. No mixed-modulus theorem is needed here. The separate [sharp lower bound for one guess](prefix-error.md) needs only a scalar central supply, with an alternative to the argument of §3.1 given there. The new arguments are paper proofs, without external review or a new Lean verification.

## 2. Pair synchronization at a common prefix

For $j\ge0$ define the finite label $\ell_j(a,y)=(a+u_j(y),T^j y)$. Equality of two labels persists under all further shortcuts. We first show that for fixed low residues $0\le b,b'<2^r$, $1\le r\le t_0\le N$, and a uniform high part $h$ in $[2^{N-r},2^{N+1-r})$, the starts $x=2^rh+b,\ x'=2^rh+b'$ satisfy
$$
 \frac{j}{\sqrt{j^2+3(t_0-r)}}\le
 \Pr_h\{\ell_{t_0}(0,x)\ne\ell_{t_0}(0,x')\}
 \ll \min\!\left(1,\frac{j+\sqrt r}{\sqrt{t_0}}\right),\qquad
 j=|u_r(b)-u_r(b')|.
 \tag{6}
$$
Use $T(0)=0$ for the residue calculation and interpret the lower bound as zero at $j=0$.

### 2.1. Upper bound

For $0\le l\le s$ put $W_{l,s}=3^{u_s-u_l}2^{l-s}$, $Z_{l,s}=T^s x-W_{l,s}T^l x$, and write $Z_s=Z_{0,s}$. The unrestricted fair-bit multiplier has square-root mean factor
$\vartheta=(1+\sqrt3)/(2\sqrt2)<1$. Choose a fixed integer $J$ so large that $\sqrt3\,\vartheta^{J-1}<1$. If $t_0<2Jr$ the upper bound follows by increasing the constant. Otherwise take $s=Jr,\ v=t_0-s$.

The first $r$ parities are fixed on each branch. After them the intermediate value is $3^{u_r(b)}h+T^r b$ or its counterpart for $b'$, by the affine recursion. Multiplication by an odd number permutes the unused binary residues, so the next $s-r$ parities are marginally independent fair bits on each branch. No independence of the two branches is claimed. In particular, putting $a=u_s(x),\ a'=u_s(x')$,
$$
 \mathbb E |a-a'|\ll j+\sqrt r,\qquad
 \mathbb E\sqrt{Z_s(x)}+\mathbb E\sqrt{Z_s(x')}
       +\mathbb E\sqrt{2^r W_{0,s}(x')}\ll1 .
 \tag{7}
$$
For the second assertion, $Z_r\le(3/2)^r$, $2^r W_{0,r}\le3^r$, and $\mathbb E\sqrt{W_{r,s}}=\vartheta^{s-r}$. The remaining correction $Z_{r,s}$ has uniformly bounded square-root moment by summing the geometric series for its separate additive terms, using $\sqrt{u+v}\le\sqrt u+\sqrt v$. Compose the two affine parts.

Condition on the first $s$ low bits of both starts. They share the same high part above them, still uniform modulo $2^v$. Use one comparison row as in SY, with
$$
 m_k=\lfloor3^k x/2^s\rfloor,\qquad 0\le k\le s.
$$
Each $m_k$ is conditionally uniform modulo $2^v$, since the common high part is multiplied by $3^k$. Write
$$
 T^s x=m_a+e,\qquad T^s x'=m_{a'}+e'.
$$
These integer offsets are fixed under the conditioning. They satisfy
$$
 |e|\le1+Z_s(x),\qquad
 |e'|\le1+Z_s(x')+2^r W_{0,s}(x').
$$
By SY (1), comparing each displaced value to the corresponding $m_k$ at count $k$ costs conditional failure probability at most
$C\log(2+|e|+|e'|)/\sqrt{v+1}$ in total. Indeed apply the block estimate on the interval between the two integers, translating its start by a fixed offset if necessary. Identical points need no test.

Between successive counts, compare $\ell_v(k,m_k)$ to $\ell_v(k+1,3m_k+2)$. This is the adjacent test on $2m_k,2m_k+1$ with one more step, so its failure probability is at most twice the unrestricted pair bound of SY. Next compare $3m_k+2$ to $m_{k+1}$ at the same count $k+1$, using the length-three block starting at $3m_k$, since $3m_k\le m_{k+1}\le3m_k+2$. The additional cost is $O(1/\sqrt{v+1})$. We need only the $|a-a'|$ successive counts between the actual counts, which are fixed by the conditioning. Summing and then averaging gives
$$
 \Pr(\text{failure})\ll
 \frac{\mathbb E|a-a'|+\mathbb E\log(2+|e|+|e'|)}{\sqrt{v+1}} .
$$
Use (7) and $v\ge t_0/2$ to conclude.

### 2.2. Lower bound and sharpness for the finite label

After step $r$ the two remaining branches have the form
$(a,3^a h+y)$ and $(a+j,3^{a+j}h+y')$ after sorting, with common uniform high digits. This is the initial-gap situation in SY. To recall the moment argument, the count gap $G$ either stays put or changes to $G-1,G+1$ with equal probabilities when positive. An active step from zero gives one. Thus $\mathbb E G_i$ is nondecreasing and the conditional increment of $G^3-G$ is at most $3G$. Starting at $j\ge1$, at $l=t_0-r$ this gives
$\mathbb E G_l^3\le(j^2+3l)\mathbb E G_l$.
Hölder's inequality yields $\Pr(G_l>0)\ge \mathbb E G_l/\sqrt{j^2+3l}$, proving (6).

If the first low residue is uniform and the other is fixed with $u_r(b')=\lceil r/2\rceil$, or if the two low residues are independently uniform, the mean gap is $O(\sqrt r)$ and the gap is at least $c\sqrt r$ with probability bounded away from zero. For example use the second and fourth moments of the centered binomial sum or its independent difference. Thus the averaged disagreement probability at $t_0$ is of order $\sqrt{r/t_0}$. For any prediction of the finite label from the high part only, two independent low completions must agree whenever both predictions are correct with common prediction randomness. This gives a matching lower bound up to a factor two for the error of the best predictor of that finite label. This lower bound by itself makes no claim about the eventual first-arrival clocks.

### 2.3. The first arrival

Take $t_0=N,\ b'=1$. The parities of the residue 1 alternate, which gives (3). No number in the octave can first reach 1 before step $N$, because $T^i x\ge2^{-i}x$. If the labels at $N$ agree, either both first reach 1 then, or the entire later path and the two accumulated clocks agree, including nonarrival. This proves (2). Positive lower success probability in every large octave follows from the argument of §3.1 below.

For the circuit prediction assume $r=o(N)$. Up to $N$, the proxy has $r$ alternating parities and then $N-r$ independent fair bits in its marginal law. Thus its maximum absolute imbalance up to $N$ is $O_{\mathbb P}(\sqrt N)$. Its maximum $2^{\kappa(i-s)}W_{s,i}$ up to $N$ is $O_{\mathbb P}(N^2)$ by CG (7) on the fair part and a constant bound on the alternating part. After synchronization at $N$, the total clocks agree and the remaining multipliers are those of the actual path. For successful inputs RC (20) therefore gives total proxy time at most $5n$, maximum imbalance at most $\lceil\sqrt n\rceil h$, and weighted multiplier on any interval at most $2^{10h}$ outside a set of proportion $o(1)$, where $n=N+1,\ h=\lceil\log_2(2n)\rceil$. For the last assertion, an interval straddling $N$ has product $O_{\mathbb P}(N^4)$. The original CG choice $4096h$ of look-ahead suffices. The circuit is one-sided on its actual input $x_*$. It does not check the agreement event in (2).

## 3. Necessity of revealing all but a vanishing fraction

### 3.1. Uniform supply of central successful units

There are absolute $c_0,C_0>0$ such that for every sufficiently large real $Y$
$$
 \#\{y\in[Y,2Y):3\nmid y,\ y\to1,\ |d(y)-\log_2Y/\lambda|\le C_0\sqrt{\log_2 Y}\}
 \ge c_0Y .
 \tag{8}
$$
For a proof, take all integers $d$ within $\sqrt{\log_2 Y}$ of $\log_2Y/\lambda$ and put $t_1=\lceil\log_2Y+\gamma d\rceil,\ z=2^{t_1-\gamma d}/Y\in[1,2)$. For each $t\in\{t_1,t_1+1\}$ first arrivals at $t,d$ are precisely the paths with clocks $t-2,d$ to 4. Write $V=1-B/4$ for the limiting correction variable at 4, and $V(y)=y3^d2^{-t}$ on actual paths. By the [first-arrival identity](residue.md), $1/2<V(y)\le1$. In the first slice the condition $Y\le y<2Y$ is $V(y)\ge1/z$, and in the second it is $V(y)<1/z$. These are complementary intervals for the common atomless limiting law. IC (1), including the interval and modulo-three versions, gives a main scale $\asymp Y/\sqrt{\log_2Y}$ on each of the two slices before the interval restriction. The errors after restriction are uniformly little-oh of that scale. The sum is therefore bounded below by a constant times the same scale. Sum the disjoint odd counts $d$ to get (8).

### 3.2. Low-bit count groups

We may reduce the number $r$ of hidden bits, since giving the predictor more bits can only help. Along the sequence in Theorem 2 take $r=\lfloor\min(\delta/2,1/4)N\rfloor$. Write $x=2^r h+b$, where $h$ and $b$ are independent and uniform in their respective ranges. Condition on $u=u_r(b)$ with
$$
 |u-r/2|\le C_1\sqrt r
 \tag{9}
$$
for any fixed $C_1$. Then $h$ is still uniform. Set $Y=3^u2^{N-r}$. For every ternary unit $y\in[Y,2Y)$, the conditional probability of $T^r x=y$ is at least $c_1/Y$ for large enough $N$. Crucially $c_1>0$ can be independent of $C_1$, with a threshold depending on $C_1$.

Indeed $T^r x=3^u h+v,\ 0\le v=T^r b<3^u$ by IC (29). Thus $h=\lfloor y/3^u\rfloor$ and $v=y\bmod3^u$ are fixed, with $3\nmid v$. The number of odd residues $b$ in the required group mapping to $v$ is
$$
 \frac{2^r}{3^u}\rho_{u,r}(v)
$$
by IC (5), since an inverse odd source to $0<v<3^u$ with this total is automatically below $2^r$. Here the second index denotes the exact sum of the inverse letters. On every ternary unit $v$, IC (12), (13) give uniformly in (9)
$$
 \rho_{u,r}(v)\ge c_2\pi_u(r),\qquad
 \pi_u(r)=2^{-r}\binom{r-1}{u-1}.
$$
To see the uniformity of $c_2$, take the fixed regular restriction of IC (13), whose limiting mass has an absolute positive lower bound on all units. In (12) the additive error is $o(1/\sqrt u)$, while $\pi_u(r)\gg_{C_1}1/\sqrt u$. Hence half the absolute lower bound works eventually for each fixed $C_1$. The total number of residues of either parity with $u_r(b)=u$ is $\binom ru$. Divide by that number and by $2^{N-r}$ for the high part, and use $\binom{r-1}{u-1}/\binom ru=u/r\ge1/3$ eventually. This proves the conditional lower bound.

Since $r<N$, on these groups a first arrival to 1 occurs only after the cut. By (8) and the preceding lower bound there exist $c_3,C_3>0$, independent of $C_1$, such that
$$
 \Pr\left\{x\to1,\quad
 \left|d(x)-\frac{N-r+2u}{\lambda}\right|\le C_3\sqrt N
 \,\middle|\, u_r(x)=u\right\}\ge c_3 .
 \tag{10}
$$
Indeed $d(x)=u+d(y)$, and $u+(\log_2Y)/\lambda=(N-r+2u)/\lambda$.

### 3.3. A packing argument that does not condition on universal success

First take the target label $d$. Choose an integer $J>2K/c_3$. Inside a sufficiently large fixed band (9), choose $J$ disjoint intervals of values $u$, each of width comparable to $\sqrt r$, separated so that all the corresponding windows in (10) lie in disjoint sets $D_1,\ldots,D_J$ of odd counts. This is possible since $r$ is a fixed positive fraction of $N$ up to rounding and the center moves by $2/\lambda$ per unit of $u$. For example choose $J$ fixed disjoint intervals of the standardized variable $(u-r/2)/\sqrt r$ with sufficiently large fixed gaps. Each group has probability at least some $c_4(\delta,K)>0$ for all large $N$ by the binomial central limit theorem.

The law of the predicted list, depending only on $h$ and independent randomness, is the same in each group. The sum over $j$ of its probabilities of meeting $D_j$ is at most $K$. For some group the corresponding probability is below $c_3/2$. In that group (10) supplies at least $c_3/2$ probability of success and a missed label. Multiplication by $c_4$ proves a lower bound as a fraction of the whole octave and hence also as a fraction of the successful starts.

For any successful input in the octave,
$$
 N\le t-\gamma d<N+2,\qquad N\le D-(1+\gamma)d<N+2
 \tag{11}
$$
by the first-arrival identity. Thus any specified $t$ gives at most two possible $d$, and any specified $D$ gives at most one. A list of $K$ labels of any indicated kind supplies a list of at most $2K$ candidate odd counts. This proves Theorem 2.

## 4. Conditional information at every resolution

Take the uniform probability on successful starts in the octave. By (8) this conditioning has probability bounded away from zero. From CG (1) or RC (20), for every prescribed small error probability, a sufficiently large fixed $C$ gives
$$
 |d-N/\lambda|\le C\sqrt N
 \tag{12}
$$
outside that error. Indeed $u_t=t/2+O_{\mathbb P}(\sqrt N)$ and $t=N/\sigma+O_{\mathbb P}(\sqrt N)$. By (11) there are only $O_C(\sqrt N)$ possible pairs $t,d$ on this event. Each has $t-2=2d+O_C(\sqrt d)$ and $2^{t-\gamma d}\asymp2^N$. The **full** pair fiber to 4, before the octave restriction, has size $\asymp_C 2^N/\sqrt N$ by IC (1). Its sum of sizes over all these pairs is $O_C(2^N)$.

For such a full pair, the coordinate $B=4-4x3^d2^{-t}$ maps the high-prefix cells of width $2^{N-m}$ to a translated or reflected mesh of width comparable to $2^{-m}$, with point spacing comparable to $2^{-N}$. By TG (4) at $Q=1$, for a uniform member of this pair the number of members in its same high-prefix cell is
$$
 \asymp_{\mathbb P,C}
 \frac{2^N}{\sqrt N}\max(2^{-m}\sqrt{m+1},2^{-N}\sqrt N)
 \asymp_{\mathbb P,C}2^{N-m}\sqrt{\frac{m+1}{N+1}}.
 \tag{13}
$$
Indeed $2^{N-m}\sqrt{(m+1)/(N+1)}\ge1$. Mesh lengths between powers of two follow either from balls and bounded overlap, or directly from the mesh proofs of TG. Reflection can exchange open and closed endpoints, which is handled by using the matching convention for cells. For bounded $m$ the same claim follows by counting the bounded number of cells meeting the support and using the total fiber size. These arguments give uniformity also when $m$ varies with $N$, by considering subsequences on which $m$ is bounded or tends to infinity.

A prefix cell meeting the octave is contained in it. The absolute number of exceptional starts in the restricted pair is bounded by the number in the full pair. Since the full sizes in (12) sum to $O_C(2^N)$, the same two-sided estimate (13) holds for the actual pair of a random successful start in the octave. This deduction does not divide by a possibly small proportion of one fiber meeting the octave.

The denominator for the conditional probability is the number of successful starts in that prefix cell. It is at most $2^{N-m}$. The number of successful starts in cells containing fewer than $t_0\,2^{N-m}$ successful starts is at most $t_0\,2^N$, by counting all $2^m$ cells. By (8), the denominator is therefore $\asymp_{\mathbb P}2^{N-m}$. This proves (4) for the pair label.

A specified $d$ in the octave gives at most two possible $t$, and the other multiplicities are bounded by (11). If several pair labels are merged into one, the conditional probability of the sampled label increases by a factor at least one. The probability that this factor exceeds $R$ is at most $2/R$, since in each merged class at most two sublabels have probabilities less than $1/R$ of the class probability. This proves (4) for every label.

Write $S=\sqrt{(N+1)/(m+1)}$. In each prefix, the list of conditional masses at least $c/S$ has size at most $S/c$. For sufficiently small fixed $c=c(\epsilon)>0$ this covers probability $1-\epsilon$ by (4). Conversely the sampled label has mass at most $C'/S$ except on probability less than $(1-\epsilon)/2$ for sufficiently large fixed $C'=C'(\epsilon)$. Any list of size $K$ can then cover at most $(1-\epsilon)/2+KC'/S$. This proves (5). The next construction does not require knowing the actual conditional probabilities.

## 5. An explicit prefix list without any unknown low bits

For each large $m$ build a one-dimensional mesh of width $2^{-m}$ on $[0,4]$. Put $M_0=\lfloor m/4\rfloor$. For each depth $1\le i\le M_0$, enumerate all legal inverse words to 4 of length $i$ and total $S_i\le m$, and form the union
$$
 U_{i,m}=\bigcup_w [B_i,B_i+L W_i].
$$
Use a sufficiently large absolute integer $L$, for example $L=4$ since $1/[3(2^{\lambda/2}-1)]<4$. Retain every mesh cell meeting at least $\epsilon_0 M_0$ different such unions, with a fixed sufficiently small rational $\epsilon_0>0$. Denote the retained set of cells by $E_m$.

The two needed facts are
$$
 |E_m|_{\rm cells}\ll 2^m/\sqrt m,\qquad
 \Pr_{t,d}\{B\notin E_m\}=o(1)
 \tag{14}
$$
uniformly among the full pairs satisfying (11)–(12) as $m,N\to\infty$. Here $\Pr_{t,d}$ is uniform in a full pair. For the first assertion $W_i\ge2^{-m}$ on every enumerated word, so TG (17)–(19) apply with the smaller unions and with $M_0\asymp m$.

For the second assertion use IC (23) and §8 to retain $|S_i-2i|\le K+i^{3/4}$ through $d$ with arbitrarily small loss when $K$ is fixed large. Also, as in TG (26), one may require for some fixed $M$
$$
 \sum_{i=1}^{M_0}g_i{\bf1}_{g_i>M}\le(\lambda/8)M_0
$$
outside $o(1)$ probability. The proof there needs only $M_0\to\infty$ and room for $M_0$ letters after every fixed record split, which holds since $M_0\le N/4$ and $d\sim N/\lambda$. On the retained words $S_{M_0}\le3M_0\le m$. With $A_i=S_i-(\gamma+\lambda/2)i$, the future minimum $b_i=\min_{i\le j\le d}A_j$ has $b_{M_0}\ge\lambda M_0/3$ and $b_0\le0$. Positive increments satisfy $A_i=b_i$ and $b_{i+1}-b_i\le g_{i+1}$. Thus at least $\lambda M_0/(8M)$ indices $1\le i<M_0$ have $A_i=b_i$ for large $M_0$. For each, $B_d-B_i\le W_i/[3(2^{\lambda/2}-1)]$. Take $\epsilon_0<\lambda/(8M)$. This proves (14), first for a fixed loss and then by increasing $K$. Initial divisions of an even start leave $B$ unchanged. An explicit conservative choice is $M=64,\ \epsilon_0=1/(64M)$, since the proof of TG (26) requires only $\mathbb E_{\rm iid}(g{\bf1}_{g>M/2})<\lambda/256$, and this mean is $(M/2+2)2^{-M/2}$.

There are at most $2^m-1$ compositions of positive totals at most $m$, summing over all lengths. Test legality and compute the dyadic interval endpoints by integer arithmetic on $O(m)$ bits. For each depth sort the cell intervals hit by its words and merge overlaps, then use a difference array to count the number of different depths meeting each cell. Thus the table takes $2^m\operatorname{poly}(m+1)$ bit operations and the same upper bound on storage. One may include boundary cells on both sides of an exact mesh boundary throughout.

For a query $P_m$, use the entire compatible input interval $I=[2^rP_m,2^r(P_m+1))$. Scan the central band (12) and the possible $t$ in (11). Keep the pair only when
$$
 \{4-4z3^d2^{-t}:z\in I\}\cap E_m\ne\varnothing .
 \tag{15}
$$
The image has length comparable to one cell, with absolute comparison constants, so each query for a pair accesses a bounded number of table entries. All comparisons are available with integer powers of 2 and 3. One can center the band at the least $d\ge0$ with $4^d\ge2^N3^d$, rounding the width upward by an extra integer, and take a fixed integer width multiplier. A bounded number of candidate times is obtained from the binary length of $3^d$. No trajectory from the query input or its unknown suffix is used in (15).

For a fixed pair, a retained cell can meet the image of only $O(1)$ high-prefix intervals. Under a uniform input the fraction passing (15) is $O(1/\sqrt m)$. Thus the expected list size is $O_C(\sqrt{N/m})$, and (8) bounds the conditional expectation on successful starts by the same order. By (14) and the full-fiber summation in §4 the loss within the band is $o(1)$. For each fixed tolerance take $C$ sufficiently large in (12) and cap the list at a sufficiently large multiple of $S$, using Markov's inequality. For bounded small $m$, keep the whole band, increasing the implied constant in (5). The constants for a given tolerance need not be effective. This proves the constructive upper bound in Theorem 3.

The estimates in (2) and (5) express different requirements. At $m$ proportional to $N$, with a fixed fraction still hidden, (5) allows a bounded number of candidates for a fixed tolerance. Theorem 2 shows that no fixed bound on that number makes the error tend to zero in this regime. If the hidden fraction tends to zero, (1) gives a single asymptotically correct prediction. None of these statements allows one to certify an arbitrary guessed label from a proper prefix alone.

### 5.1. Polynomial size and parallel queries without the table

In fact one can remove the exponential table, including when $m$ grows linearly with $N$. At every fixed error tolerance the upper bound in (5) is attained by deterministic logspace-uniform circuits of polynomial size and polylogarithmic depth, using only the visible bits. The constants in the family may depend on the tolerance. They do not depend on $N,m$. We do not need the mixed-modulus estimate.

For one central pair $t,d$ consider all
$$
 1\le i\le M_0,\qquad i\le s\le m,\qquad W=3^i2^{-s}.
$$
The image of $I$ in (15) meets $[B_i,B_i+4W]$ for a word of sum $s$ and odd source $z$ exactly when
$$
 z\in 3^{d-i}2^{s+2-t} I+[0,4].
 \tag{15a}
$$
Indeed $B_i=4-Wz$. The interval in (15a) has length at most 8 by (11), $W\ge2^{-m}$. Here $d\ge i$ for all sufficiently large $N$, so both endpoints are dyadic and the bounded list of integers in the interval is obtained by multiplication and binary shifts. Allowing either endpoint at equality is harmless.

Test only these $O(1)$ positive odd integers $z$ at each $i,s$. Use the one-sided circuit of CG §§1–3 on $z$, with time budget and count width both $m+2$, look-ahead $\ell=\lceil\log_2(2m)\rceil^2$, and correction budget $\ell+8$. Require an answer of first-visit clocks $(s+2,i)$. This is a certificate of an actual legal word to 4 of sum $s$ and length $i$. Every tested integer uses at most $m+4$ bits on valid pairs. One may also use exact full forecasts $\lfloor z3^a2^{-j}\rfloor$ at every state, with independent computation in parallel, since only polynomial size is required.

Keep a pair if at least $\epsilon_0 M_0$ different $i$ have a certificate, and cap the list as in §5. For each $i$ this test implies that the image of $I$ meets $U_{i,m}$ in §5, up to endpoints. With $t,d$ fixed, different input prefixes have image intervals of equal length comparable to $2^{-m}$ with pairwise disjoint interiors. Every component of $U_{i,m}$ has length at least $2^{-m}$, so at most $C 2^m |U_{i,m}|$ prefixes can meet this union. Sum over $i$ by TG (17) and divide by $\epsilon_0 M_0$. The passing fraction for that pair is $O(1/\sqrt m)$, just as before. This argument does not require the same cell to meet all the unions.

We verify that the additional certificate tests preserve (14) for the actual pair. For the uniform full pair in (11)–(12), except for $o(1)$ probability as $m,N\to\infty$, every shortcut interval of length $\ell$ in the forward path of any of the first $M_0$ inverse sources to 4 and on to 1 has multiplier at most $1/2$. We give the proof since control on the scale $\log N$ would not suffice for arbitrarily slowly growing $m$.

Use TG (23) at $Q=1$ to reduce a failure event on the first $M_0$ letters to an upper estimate on the scalar weight at depth $D$ there. There is room since $M_0\le N/4$ and $d\sim N/\lambda$. Use TG (13), discarding all except finitely many fixed $v,k$ at arbitrarily small cost by TG (14) and RC (7). In the earlier word to a fixed $v$, write $l$ for a large even integer comparable to $\log m$. Use consecutive disjoint aligned blocks of $l$ letters beginning after an even index comparable to $l/\tau$, where $\tau$ is from TG (6). Test every full such block through $M_0$, requiring sum at least $(\gamma+\lambda/2)l$. The block sum is known under the partial revelation in TG (6), and the independent probability of failure is $O(e^{-c l})$ by a Chernoff bound. Thus the total failure mass is at most
$$
 O_v(m e^{-c l})+\sum_{b\ge l}O(b^{-2})=o(1)
$$
on taking the fixed multiplier in $l$ large enough. Here $b$ ranges over starting indices. The argument covers all retained $v,k$, each fixed before $m\to\infty$, with $D-u_k(v)\ge M_0$ eventually.

Any consecutive set of $h$ letters among the first $M_0$ of the full word now has sum at least $(\gamma+\lambda/2)h-O_{v,k}(\log m)$. Only the first $O(\log m)$ letters, the two incomplete blocks and a fixed part from the split need be lost. Additional divisions at the split only increase the sums. A shortcut interval of length $q$ with $j\ge1$ odd inputs contains the complete division letters for at least the first $j-1$ of these inputs. Thus
$$
 q\ge(\gamma+\lambda/2)(j-1)-O_{v,k}(\log m),\qquad
 \log_2(3^j2^{-q})\le-c' q+O_{v,k}(\log m)
$$
with some absolute $c'>0$, also allowing $j=0$. At $q=\ell$ the desired upper bound follows. As the discarded mass can be arbitrarily small, TG (23) proves the assertion. This argument concerns only the auxiliary paths from the first $M_0$ odd sources, and includes the last two divisions from 4.

For every actual covering word from §5 with $S_i\le m$, the corresponding source therefore passes the sufficient condition of CG §2 with the specified budgets. No count band has been removed. The probability of losing the actual pair within (12) tends to zero, uniformly in growing $m$, by the full-fiber summation of §4. Combining this with the previous passing-fraction bound proves the polynomial-size construction. As in §5, for bounded $m$ use the whole central band.

For clarity, one can generate every candidate $d,t=O(N)$ in parallel, retaining the central ones by comparisons $4^d\ge2^N3^d$, (11) and integer square-root bounds. The constants for the cap and width can be rounded upwards to integers. The powers of three, shifts, comparisons, parallel count reductions, the auxiliary graphs and the final sorted list all have polynomial size and polylogarithmic depth. Their loops can be indexed by a fixed number of logarithmic counters, using the uniform arithmetic and sorting constructions of CG §3. This gives logspace uniformity for each fixed tolerance and specified visible length. The procedure checks only auxiliary candidates. It cannot certify that the hidden suffix leads to any particular member of the list.

## 6. Quantitative information bound and Shannon entropy

We strengthen (4) to a uniform exponential tail in bits. In this section $\mathbb P$ is the uniform law on successful starts of the octave, $N\ge2$, and $S=\sqrt{(N+1)/(m+1)}$. There are absolute constants $c,C>0$ such that for every indicated label and every $z\ge0$,
$$
 \mathbb P\{|\log_2(S p_x)|>z\}\le C2^{-cz}.
 \tag{16}
$$
Consequently, with success included in the choice of sampling law,
$$
 \boxed{\displaystyle H(L\mid P_m)=\tfrac12\log_2\frac{N+1}{m+1}+O(1).}
 \tag{17}
$$
This is conditional Shannon entropy in bits. The error in the information variable in (4) also has bounded moments of every fixed positive order. Tightness in (4) alone would not justify (17).

### 6.1. A record cut with bounded cost in bits

Use the first record $v$ from RC §2 with $a=4,\ \delta=\lambda/4$, that is, the first record at most 4 or failing the drop to $v^{1-\delta}$ within $\lfloor\log_2 v\rfloor$ shortcuts. Cut the path there. Write $k,u$ for the shortcut time and odd count from $x$ to $v$, and $L_v=1+\log_2 v$. Since the first visit to 4 precedes the first visit to 1, this cut exists. For large octaves $v\ge3$, and every such $v$ is nonperiodic since it reaches the cycle $1,2$ and is outside it. The remaining clocks are fixed by $v$, however long they may be.

The possible values $v$ lie in the set $\mathcal V_4$ of RC. By RC (7), (16), (17) and (8) of the present note,
$$
 \mathbb P\{v=w\}\ll L_w^2/w,\qquad
 \mathbb P\{L_v>B\}\ll 2^{-cB},\qquad
 \sum_{w\in\mathcal V_4} L_w^A/w<\infty\quad(A>0).
 \tag{18}
$$
The exponential tail and the sum follow from the count of failures of the rank test in RC §2. Up to the cut we have deterministically
$$
 k\le(N+1)/\delta,\qquad
 k-\gamma u=\log_2 x-\log_2 v+O(1),\qquad
 W_j\le\min(1,2v\,2^{-\delta j})\quad(1\le j\le u)
 \tag{19}
$$
for the inverse letters to $v$, omitting initial divisions of $x$. These follow from the geometric stage lengths of RC §2 and the product in RC (16). The product formula includes the initial divisions, which have no additive factors. In particular at fixed $v,u$ only a bounded number of $k$ are possible.

We will use the uniform concentration
$$
 \mathbb P\{|u-N/\lambda|>C z\sqrt N\}\ll e^{-c z^2}\quad(z\ge1).
 \tag{20}
$$
Here is a proof to specify the quantitative tail. Use the windows of RC §5 with $l_j=N\alpha^{-j},\ \alpha=1.001$, stopping at the last $J$ with $l_J\ge L_0 z^2$, where $L_0$ is a fixed large constant. If $N<L_0 z^2$, a sufficiently large constant in (20) suffices by (19). Require passage to the next level within $\lceil l_j/8\rceil$ steps and maximum absolute prefix imbalance at most $z\sqrt N(l_j/N)^{1/3}$. The top test goes from the original input to $2^N$. There is no need to reach a level beyond the last one. For uniformly counted integer candidates in $(2^{l_j-1},2^{l_j}]$, the proportion failing is at most
$$
 C e^{-c l_j}+C\exp\!\big(-c z^2 (N/l_j)^{1/3}\big).
$$
Use the passage bound of RC (21), the parity discrepancy there and the exponential maximal inequality for independent fair signs. Apply RC (15) to the failing candidate set, using $p(1+\log(1/p))^2\ll\sqrt p$. Sum the resulting bounds over the geometric ranks, including the top test directly. The total error is $O(e^{-c' z^2})$ on the whole octave, hence also on the conditioned law by (8).

Before this last passage, or up to the cut if earlier, the total prefix imbalance is $O(z\sqrt N)$ by summation. If the cut is later, the passage value is itself a record and the remaining length to the cut is at most $l_J/\delta\ll z^2\ll z\sqrt N$ by RC §2. Thus $|2u-k|\ll z\sqrt N$ outside the stated error. Now use $\lambda u=(2u-k)+(k-\gamma u)$, (18)–(19) and $z\sqrt N\ge z^2$ in the nontrivial range. This proves (20).

### 6.2. A local estimate for every possible clock before the cut

Write $A=(v,k,u)$ for the augmented label. We may exclude $u<c_1 N$ or $L_v>\nu N$ at cost $O(e^{-c'N})$ by (18), (20), taking a small fixed $c_1>0$ and a sufficiently small $\nu>0$ below. On the remaining triples $u\asymp N,\ k=O(N)$, with no further centrality restriction. Let $e=\lfloor(1-\tau)u\rfloor,\ l=\lfloor(u-e)/2\rfloor,\ D'=e+l$ for a sufficiently small fixed $\tau>0$.

Use $P_e(v)$ as in RC (6) with $c_0=\delta$. For an event $\mathcal E$ on the first $e$ inverse letters, and each fixed admissible triple $A_0=(v,k,u)$, we have
$$
 \mathbb P\{A=A_0,\mathcal E\}
 \le \frac{C}{v\sqrt N}\big(\rho_{D'}(v;P_e(v),\mathcal E)+O_B(N^{-B})\big)
 \quad(B>0).
 \tag{21}
$$
The constant is uniform in this event and triple. In particular $\mathbb P\{A=A_0\}\ll L_v^2/(v\sqrt N)$.

To prove this, write $x=2^h y,\ y$ odd. At fixed $h$, the total of the $u$ inverse letters is $s=k-h$. Drop the source interval and cut-choice condition while keeping $P_e(v)$ and $S_e\le s\le k$. For small enough $\tau$ and then small enough $\nu$, on these prefixes
$$
 3^{u-e}W_e\le 2^{-c_2N},\quad B_e\ll L_v,\qquad
 B_i-B_e\le 2^{-c_2N}\quad(e\le i\le u)
 \tag{22}
$$
for some $c_2>0$, by $W_e\le2v\,2^{-\delta e}$ and the worst possible multiplier $(3/2)^{i-e}$. Hence one may repeat IC (22) for this restricted family. More explicitly, use IC (7) on the tail of length $u-e$, projecting to its first $l$ ternary digits and retaining the exact sum. IC (6) with $O(N)$ possible prefix totals and (22) costs a polynomial factor. The last $u-e-l$ free letters have maximum sum probability $O(1/\sqrt N)$. Replace that probability by its maximum and drop the total restriction on the resulting depth $D'$ terms. This bounds the restricted density at $v,s$ by
$C\rho_{D'}(v;P_e(v),\mathcal E)/\sqrt N+O_B(N^{-B})$.
Counting odd sources multiplies it by $2^{k-h}3^{-u}$. Sum $2^{-h}$, then divide by the size of the successful octave, which is $\gg2^N$. The identity $2^{k-\gamma u-N}\asymp1/v$ from (19) proves (21), with a spare power in the error.

Moreover $P_e(v)$ implies the **full** restriction $P_{D'}(v)$ with parameter $\delta/2$ instead of $\delta$. For $i>e$ use $W_i\le2v\,2^{-\delta e}(3/2)^{i-e}\le\min(1,2v\,2^{-\delta i/2})$, by the same choices of constants. Thus on the right of (21) we may use the larger measure $\xi_{v,D'}$ of TG §2 at parameter $\delta/2$ for events on the earlier letters. When using (22) to compare $B_{D'}$ with $B_e$, do that comparison before enlarging the measure. The mass bound follows from RC (7).

### 6.3. Large joint atoms

Write $\pi_x=\mathbb P\{P_m=P_m(x),A=A(x)\}$ for the mass of the sampled augmented atom. We claim, uniformly for $T\ge1$,
$$
 \mathbb P\{2^m S\,\pi_x>T\}\ll T^{-c_3}.
 \tag{23}
$$
Always $\pi_x\le C2^{-m}$ by (8). Thus we may assume $T\le C S=O(\sqrt N)$. The exclusions before (21) are negligible. For $m\ge\nu N$ the claim follows by enlarging the constant, since then $S$ is bounded.

For $m<\nu N$, at a fixed triple $A_0$ the number of prefix atoms of mass exceeding $T/(2^m S)$ is at most
$$
 C\,\frac{2^m L_v^2}{v\sqrt{m+1}\,T}
 \tag{24}
$$
by the mass bound in (21). In the coordinate $B_u=v-x3^u2^{-k}$ the prefixes at this triple correspond to intervals of length
$\eta_v=3^u2^{N-m-k}\asymp v2^{-m}$.
For small enough $\nu$, $2^{-c_2N}\le\eta_v$ eventually. In (21) use the event that $B_e$ lies in the union of these heavy intervals enlarged by one neighbor on each side. By (22) the corresponding scalar measure can be bounded by $\xi_{v,D'}$ on the union for $B_{D'}$ enlarged by two neighbors on each side.

The norm of the vector of $\xi_{v,D'}$ masses on this mesh is at most
$$
 C L_v^{C'}\big(\eta_v\sqrt{m+1}\big)^{1/2}
 \quad\text{in }\ell^2.
$$
For $\eta_v\le1/2$ this is TG (12) at order two, since $\log_2(1/\eta_v)\le m+O(1)$. Its depth requirement holds after taking $\nu$ small enough, because $m,L_v\le\nu N$ and $D'\gg N$. For $\eta_v>1/2$ use just the total mass. Cauchy–Schwarz with (24) in (21) now bounds the heavy probability for this triple by
$$
 \frac{C L_v^{C''}}{v\sqrt N}\big(T^{-1/2}+N^{-B}\big).
$$
Sum over $|u-N/\lambda|\le C T^{1/4}\sqrt N$ and the bounded number of $k$ for each $v,u$, using (18). The remaining probability is $O(e^{-c\sqrt T})$ by (20). This proves (23).

### 6.4. Small joint atoms

We need a cover uniform enough to sum over variable $v$. Except for $O_B((m+1)^{-B})$ probability for every $B>0$, the possible prefixes at each fixed $A_0$ lie in a set of cardinality at most
$$
 C v^{C'} 2^m/\sqrt{m+1}.
 \tag{25}
$$
Here the exceptional probability is summed over the entire law. For bounded $m$ use all prefixes.

To see this at large $m$, keep the triples allowed in §6.2, and put $M_1=\lfloor m/C_4\rfloor$ with a large fixed $C_4$, so that $M_1\le e$ and $M_1\le D'/2$. Discard $L_v>M_1^{1/3}$ by (18). Apply TG (9), (10) to $\xi_{v,D'}$ with parameter $\delta/2$. For sufficiently large fixed $C_5,M$, except for an error of every inverse power of $M_1$, one has
$$
 S_{M_1}\le C_5 M_1,\qquad
 \sum_{i\le M_1}g_i{\bf1}_{g_i>M}\le (\delta/8)M_1 .
$$
For the estimate on the actual cut words apply (21) to the failures. Sum over the band $|u-N/\lambda|\le C(m+1)\sqrt N$, the bounded number of $k$ and the $v$'s by (18), taking spare powers. Outside the band use (20). The resulting global error is smaller than every fixed inverse power of $m+1$.

Now the full word satisfies $P_u(v)$ at parameter $\delta$ by (19). As in TG §4.2, use $A_i'=S_i-(\gamma+\delta/2)i$ and its future minima through $u$. Since $A_i'\ge\delta i/2-L_v$, the minimum from $M_1$ onward is at least $\delta M_1/3$ for large $m$. The two preceding tests give at least $c_4 M_1$ indices $1\le i<M_1$ with
$$
 B_u\in[B_i,B_i+C_6 W_i],\qquad W_i\ge2^{-m},
$$
where $C_6$ is fixed and we chose $C_4>C_5$. The covering argument of TG (17)–(19) therefore gives at most $C v^{C'}2^m/\sqrt m$ real cells of width $2^{-m}$ for $B_u$. Its dependence on $v$ is polynomial here. In TG §4.1 the per-source sum of multipliers is at most $v/x'$ at a nonperiodic target $v$ from source $x'$. The harmonic sum runs through ranks up to $m+\log_2 v$, and the shallow-depth contribution is at most a constant times $(4/3)^{\log_2 v}$. These are polynomial losses. Each real cell meets at most a constant number of prefix images, since $\eta_v\gg v2^{-m}$. This proves (25).

We deduce that
$$
 \mathbb P\{2^m S\,\pi_x<1/T\}\ll T^{-c_5}\qquad(T\ge1).
 \tag{26}
$$
For a parameter $H_0\ge2$ restrict to $v\le H_0,\ |u-N/\lambda|\le C H_0\sqrt N$, at a cost $O(H_0^{-c})$ by (18), (20). There are at most $C H_0^2\sqrt N$ triples in this range by (19). If $\sqrt{m+1}\le H_0$, use every prefix. Otherwise use the cover (25), whose global loss is $O(H_0^{-c})$. In both cases the remaining number of augmented atoms is at most $C H_0^{C_7}2^m S$ with an absolute $C_7>0$. Taking $H_0=\max(2,T^{1/(2C_7)})$, atoms below the threshold in (26) have total retained mass $O(T^{-1/2})$, as required.

### 6.5. Removing the cut from the information variable

Let $q_x=\mathbb P\{P_m=P_m(x)\}$ and $r_x=\mathbb P\{A=A(x)\mid P_m=P_m(x),L=L(x)\}$. The augmented label determines the final label. Therefore
$$
 S p_x=\frac{2^m S\,\pi_x}{(2^m q_x)r_x}.
$$
We have $2^m q_x\le C$ by (8), and $\mathbb P\{2^m q_x<1/T\}\le1/T$ by counting prefixes. Also $r_x\le1$, and
$$
 \mathbb P\{r_x<1/T\}\le 2/\sqrt T+\mathbb P\{v>\sqrt T\}\ll T^{-c_6}.
$$
Indeed, at fixed $P_m,L$ and $v\le\sqrt T$ there are at most $2\lfloor\sqrt T\rfloor$ possibilities for $A$. The actual pair has multiplicity at most two by (11), and the remaining clocks at $v$ determine the earlier pair by subtraction. Use (18) for the omitted $v$'s. This argument does not bound the duration after $v$. Combining (23), (26) and these bounds proves (16) by a union bound on the logarithms. Taking expectations proves (17).
