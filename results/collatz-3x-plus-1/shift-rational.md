# Rational approximations of binary Collatz shifts

16 December 2026 · Research manuscript

For $T(2x)=x,\ T(2x+1)=3x+2$ write $u_N(x)$ for the number of odd inputs in the first $N$ shortcuts. With $x$ uniform modulo every power of two and $\xi\in\mathbb Z_2$, set
$$
 G_t=u_t(x+\xi)-u_t(x),\qquad J_t=|G_t|,\qquad
 g_N(\xi)=\mathbb E J_N,\qquad g(\xi)=\lim_{N\to\infty} g_N(\xi).
$$
The limit may be infinite. All finite quantities through $N$ depend on $\xi$ only modulo $2^N$. In particular, the estimates below are tests on the low bits of an **integer** shift.

D. Leen, [Exact rates in Collatz synchronization](https://doi.org/10.5281/zenodo.23268751), Theorem 7.3 “Admissible offsets”, identifies the exact domain of absorption as $\mathbb Z[1/3]$ and gives the leading tail coefficient for each fixed nonzero shift there. We study quantitative bounds in the height of the shift or of its approximants, and the growth outside this domain. Write
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad d=\gamma-1,
 \qquad 0<q<q_*=\frac{3d}{4+8d}.
$$
One can take $q=1/5$, and also some $q>1/5$. Implicit constants may depend on $q$.

For a triadic rational in lowest terms define
$$
 H(b/3^k)=k+\log_2(1+|b|),\qquad H(0)=0,\qquad
 H_M(\xi)=\min_{\substack{z\in\mathbb Z[1/3]\\z\equiv\xi\bmod 2^M}} H(z).
$$
The minimum exists because each bounded height set is finite and the integer residue is admissible. In particular $H_M\le M$.

**Theorem 1.** For every $\xi\in\mathbb Z_2$ and $M\ge1$,
$$
 g_M(\xi)\ll\sqrt{H_M(\xi)},\qquad
 g_{M+\lceil\sqrt M\rceil}(\xi)\gg_q H_M(\xi)^q.                    \tag{1}
$$
For $z\in\mathbb Z[1/3]$ we have $H_M(z)=H(z)$ once $M\ge C(1+H(z))$. Thus
$$
 H(z)^q\ll_q g(z)\ll\sqrt{H(z)}.                                  \tag{2}
$$
On this domain no uniform power lower bound in $H$ can have exponent greater than $1/4$. For instance
$$
 z_m=2^m3^{-\lfloor m/2\rfloor},\qquad H(z_m)\asymp m,\qquad
 g(z_m)\ll m^{1/4}\quad(m\ge1).                                  \tag{3}
$$
This obstruction uses denominators that grow with $m$. The corresponding question for integer shifts remains separate.

**Theorem 2.** Suppose the low $N$ bits of a shift agree with those of the reduced rational
$$
 \xi=b/(3^k Q),\qquad k\ge0,\quad Q>1,\quad \gcd(Q,6)=1.
$$
Use the ordinary real absolute value on rationals and set
$$
 A=\max\{2k,\ \sigma^{-1}\log_2^+|\xi|\},\qquad
 D=1+\log_2 Q,\qquad \log_2^+s=\max(0,\log_2 s).
$$
For $A\le N$ the following bound holds, with $s=\lceil A\rceil$ and $l=N-s$,
$$
 l\ll_q \sqrt{1+A}+D+(\sqrt l+D^{1-q})g_N(\xi).                  \tag{4}
$$
In particular, if $A\le(1-\epsilon)N$ and $D\le C N^{1/(2(1-q))}$ for fixed $\epsilon>0,\ C>0$, then
$$
 g_N(\xi)\asymp_{\epsilon,C,q}\sqrt N                             \tag{5}
$$
for all sufficiently large $N$. Uniformly when $A=o(N)$ and $D=o(N^{1/(2(1-q))})$,
$$
 \begin{split}
 g_N(\xi)&=\sqrt{N/\pi}
     +O_q\left(\sqrt{N/\log N}+\sqrt{1+A+D^{1-q}\sqrt N+D}\right),\\
 G_N/\sqrt{N/2}&\ \Longrightarrow\ \mathcal N(0,1).
 \end{split}                                                     \tag{6}
$$
For fixed nontriadic rational $\xi$ the relative error in the first line is $O((\log N)^{-1/2})$. If $D=o(N^{1/(2(1-q))})$ and $A\le (1-\epsilon)N$, a more precise estimate is
$$
 g_N(\xi)=\mathbb E\left|G_s+S_{\lfloor l/2\rfloor}\right|
      +O_q\left(\sqrt{N/\log N}+\sqrt{\sqrt{1+A}+D^{1-q}\sqrt N+D}\right),     \tag{7}
$$
where $S$ is an independent simple symmetric walk from zero. In particular this is at least $\sqrt{l/\pi}-o(\sqrt N)$.

**Inputs.** We use [Phase content](shift-content.md) (SC), [Directional estimates](shift-strips.md) (SS), the additive correction estimate in [Shift capacity](shift-capacity.md) (CA), [A universal return law for late Collatz pairs](shift-entrance.md) (SE) and [A Fourier estimate for the clock of a Collatz pair](shift-spectrum.md) (SP). These and the earlier work of Leen are cited as research manuscripts. The arguments concern the binary process. They assume no convergence theorem for integer inputs and have no external review or formal verification.

## 1. Basic estimates and a common wait

Let $\mathcal F_t$ be the first $t$ binary digits of $x$. At each time the type of the next step, active if the two parities differ and inactive if they agree, is determined by the past. The two positions are affine in the common unused digits with odd coefficients. Thus each branch has conditionally fair next parity. At active times $G$ moves by a fair sign and otherwise stays fixed. Write $M_t$ for the number of active steps before $t$, $V_t$ for the number of times with $J_i>0$ for $0\le i<t$, and call an active step from $J_i=0$ a departure. Conditional drift and conditional variance give
$$
 \mathbb E\,\#\{\text{departures before }t\}=g_t(\xi),
 \qquad \mathbb E G_t^2=\mathbb E M_t\le t.                      \tag{8}
$$
In particular the means $g_t$ increase. Translation of the uniform digits and the triangle inequality make each $g_t$ subadditive and symmetric, and the same holds on the finite domain of its limit.

For deterministic $0\le s<N$, the positive-gap time satisfies
$$
 \mathbb E(V_N-V_s)\ll \sqrt{N-s}\,g_N(\xi).                      \tag{9}
$$
The version from $s=0$ is SC (12). From height $j>0$ the chance of a descent to zero lasting longer than $t$ is $O(\min(1,j/\sqrt t))$, uniformly in the two-adic offsets. Indeed the proof of SC (11) uses only truncated binary valuations at positive levels and applies to every such offset. More explicitly, stop at zero or at $\lceil\sqrt t\rceil$ if $j$ is below that level. The upper exit probability is at most $j/\sqrt t$, and at most $2j$ active visits are expected at each interior level. The waits through the next move have expected lengths bounded by $2+v_2(3^i-1)$ at level $i$, with sum $O(\sqrt t)$ over those levels. Markov's inequality gives the stated tail. The expected initial duration truncated at $N-s$ is therefore $O(j\sqrt{N-s})$. At time $s$ the mean height is $g_s$. Thereafter apply the same bound at height one to every departure, of expected number $g_N-g_s$ in this segment. This gives (9).

Define
$$
 Z_t(y)=T^t y-3^{u_t(y)}2^{-t} y,\qquad \Delta_t=Z_t(x+\xi)-Z_t(x).
$$
The two corrections are dyadic rationals depending just on the two words. The update $Z\mapsto 3^p Z/2+p/2$ for parity $p$ implies $0\le Z_t\le(3/2)^t-1$ and makes $Z_t-t/4$ a martingale. Also CA (20) gives
$$
 \sum_{t=0}^N \mathbb E[\mathbf1_{J_t=0}\sqrt{|\Delta_t|}]\ll g_N(\xi).  \tag{10}
$$
For (10) simply replace $\xi$ by its integer representative modulo $2^N$. Both sides are unchanged since only the finite words enter.

At a time $j$ with $J_j=0$ the known difference of positions is
$$
 D_j'=3^{u_j(x)}2^{-j}\xi+\Delta_j.
$$
If $m=v_2(D_j')<\infty$, then the next $m$ parities agree and the following step is a departure. After those $m$ steps the difference is $3^U b'$ where $b'=2^{-m}D_j'$ is odd in $\mathbb Z_2$, and $U$ is binomial with parameters $m,1/2$ conditional on $\mathcal F_j$. At this later time even after conditioning on the whole history at $j+m$, the first position is uniform at the required binary levels by its odd coefficient. Thus there is an integer $L(m)$ with
$$
 1\le L(m)\le\max(1,\sqrt m),\qquad
 \mathbb E[\#\{\text{departures in }[j,j+m+L(m))\}\mid\mathcal F_j]
       \gg_q (m+L(m))^q .                                       \tag{11}
$$
For large $m$ use SS (17) with $L(m)=\lfloor\epsilon_0\sqrt m\rfloor$ and sufficiently small $\epsilon_0>0$. Its exponent can exceed $q$ by choosing the parameters of SS §6. Take an odd positive representative of $b'$ modulo $2^{L(m)}$ before exposing the $m$ common steps. For bounded $m$ use $L(m)=1$ and the certain departure. The result holds at each bounded stopping time by conditioning on finite histories.

## 2. Height and the triadic domain

Take $z=b/3^k\ne0$ in lowest terms. Let $\tau$ be the time of the $k$-th odd input of the second branch, counting the step made from that input, and take $\tau=0$ if $k=0$. Its parity sequence is fair, so $\mathbb E\tau=2k$. Stopping the second-moment martingale in (8) and the two correction martingales at $\tau\wedge n$, then applying Fatou, gives
$$
 \mathbb E J_\tau^2\le2k,\qquad
 \mathbb E Z_\tau(x),\ \mathbb E Z_\tau(x+z)\le k/2 .
$$
At $\tau$ both positions are affine with integer offsets in the same fresh digits. Indeed in the second branch the factor $3^k$ has cleared the denominator, and the computed numerator is divisible by $2^\tau$ by its parity word. Ordered by count, the positions have the form $X,3^jX+R$ with $R\in\mathbb Z,\ j=J_\tau$. Their affine formulas give
$$
 |R|/3^j\le |z|3^{u_{\rm lo}}2^{-\tau}
                 +Z_\tau(x)+Z_\tau(x+z)
           \le |b|+Z_\tau(x)+Z_\tau(x+z),
$$
since the lower count is at most $k$. The expected number of departures before $\tau$ is $\mathbb E J_\tau$ by optional stopping and $J_{\tau\wedge n}\le\tau$. The subsequent expected number is bounded using SE (15) and concavity. Hence
$$
 g(z)\ll \sqrt k+1+\sqrt{\log(1+|b|+k)}\ll\sqrt{H(z)}.             \tag{12}
$$
Together with $g(0)=0$, taking any minimizing representative proves the upper bound in (1).

For the lower bound write $h=H_M(\xi)$ and suppose first that it is large. At any $j<\lfloor h/4\rfloor$ with $J_j=0$ we must have
$$
 v_2(D_j')<M-j.                                                 \tag{13}
$$
Otherwise $\xi\equiv -2^j\Delta_j/3^{u_j(x)}\bmod 2^M$. The numerator is an integer of magnitude at most $3^j$, so this representative has height at most $(1+\gamma)j+1<h$, a contradiction.

Traverse the times up to $\lfloor h/4\rfloor$ as in SC §5. At positive gap advance by one. At zero gap select the whole interval in (11) and move to its end. By (13) all selected intervals end by $M+\lceil\sqrt M\rceil$. Their lengths $s_i$ are known at selection. Summing conditional expectations in (11) gives
$$
 g_{M+\lceil\sqrt M\rceil}(\xi)\gg_q
       \mathbb E\sum_i s_i^q\ge \mathbb E\left(\sum_i s_i\right)^q .
$$
If the expected number of positive observations before $\lfloor h/4\rfloor$ exceeds half this horizon, then (9) already gives a lower bound of order $\sqrt h$. Otherwise with probability bounded below, at least one quarter of the horizon consists of zero-gap observations, by boundedness of the fraction. Each lies in a selected interval, giving the required lower bound of order $h^q$. This use of a probability bound avoids a loss when $M$ is much larger than $h$. For $0<h=O(1)$, $\xi\not\equiv0\bmod2^M$ forces a departure before $M$. The case $h=0$ is immediate.

For $z=b/3^k$ and a second triadic rational $c/3^i$ of height at most $H(z)$, a congruence modulo $2^M$ implies that the integer $3^i b-3^k c$ is divisible by $2^M$. Its absolute value is at most $2^{1+(1+\gamma)H(z)}$. For the asserted range of $M$ it must vanish, proving $H_M(z)=H(z)$. This completes (2). Conversely $H_M(\xi)$ tends to infinity for $\xi\notin\mathbb Z[1/3]$, by finiteness of bounded height sets. Formula (1) thus also detects the finite domain of $g$.

For every $m\ge0$ and triadic $z$ the first $m$ parities at shift $2^m z$ agree. Conditioning on them gives
$$
 g(2^m z)=\mathbb E_U g(3^U z),\qquad U\sim\operatorname{Bin}(m,1/2).   \tag{14}
$$
This follows first for finite horizons and then by monotone convergence. In particular (12) yields
$$
 g(2^m3^{-i} z)\ll
  \sqrt{1+H(z)+|m/2-i|}+m^{1/4}\qquad(i\ge0),
$$
because $H(3^v z)\le H(z)+(1+\gamma)|v|$ for integers $v$, and $\mathbb E|U-m/2|\le\sqrt m/2$. With $i=\lfloor m/2\rfloor$ and $z=1$ this is (3). $\square$

## 3. Time at equal counts with a residual denominator

Take the rational in Theorem 2. Whenever $J_t=0$, the difference $D_t'$ is nonzero. Indeed multiplying $D_t'=0$ by $2^t3^k Q$ would give $Q\mid 3^{u_t(x)}b$, which is impossible. When $u_t(x)\ge k$, the product $QD_t'$ is a nonzero ordinary integer. It is dyadic rational by the formula for the difference, and belongs to $\mathbb Z_2$, proving integrality.

Call a time $t\ge s=\lceil A\rceil$ unfavorable if $u_t(x)<k$ or $|\xi|3^{u_t(x)}2^{-t}>1$. The expected number of such times, even with no upper time limit, is
$$
 O(\sqrt{1+A}).                                                 \tag{15}
$$
In fact either test, at $t>s$, entails $|u_t(x)-t/2|\ge c(t-s)$, by the definition of $A$. Sum the binomial bound $2\exp(-c'(t-s)^2/t)$ first to $2s+1$ and then beyond it. The first sum is $O(\sqrt{1+s})$ and the second is bounded.

At a favorable zero-gap time let $m=v_2(D_t')$. Since $Q$ is odd we obtain
$$
 m\le \log_2|QD_t'|\le \log_2 Q+\log_2(1+|\Delta_t|).             \tag{16}
$$
In particular if $m>2D$, then $m\ll\sqrt{|\Delta_t|}$.

Starting at $s$, scan up to $N$ as follows.

* At positive gap or an unfavorable time advance one step.
* At any other time with $m>2D$ advance by $m$ steps, stopping the scan if this reaches or passes $N$.
* At the remaining times select the interval of length $h=m+L(m)$ in (11) and advance to its end if it fits by $N$. If it does not fit, stop and charge at most $O(D)$ steps for the remaining portion.

Positive-gap single steps cost no zero time. The unfavorable steps have expected cost (15). The long waits in the second case have expected total length $O(g_N(\xi))$ by (10), (16). For each selected complete interval $h\ll D$, so $h\ll_q D^{1-q}h^q$. Whether it fits is known at selection, and the intervals are disjoint, so (11) bounds their total expected length by $O_q(D^{1-q}g_N(\xi))$. We have proved
$$
 \mathbb E\big[l-(V_N-V_s)\big]
    \ll_q \sqrt{1+A}+D+D^{1-q}g_N(\xi).                         \tag{17}
$$
Add (9) to obtain (4). When $A\le(1-\epsilon)N$ and $D\le C N^{1/(2(1-q))}$, the first two terms on the right of (4) are $o(N)$ and the multiplier of $g_N$ is $O_{C,q}(\sqrt N)$. This gives (5) by (8).

## 4. Asymptotics once the initial portion is removed

Write $E=\sqrt{1+A}+D+D^{1-q}\sqrt N$. By (17) the expected number of zero times in $[s,N)$ is $O_q(E)$. In the range of (7), $l\ge\epsilon N-1$ and $J_s\le N\le l^2$ for all sufficiently large $N$. Conditional on the history at $s$, SP (1) with exponent $1/2$ gives
$$
 |2(M_N-M_s)-(V_N-V_s)|\le e_l,\qquad e_l=C l/\sqrt{\log l},       \tag{18}
$$
outside probability $O(\exp(-c\sqrt l))$.

Use $K=M_N-M_s$ and write $G_N=G_s+S_K$ in an independent active sign stream from $s$. As in [Typical shifts](shift-typical.md) §3 this is a bounded stopping time after supplying the independent inactive choices in advance. Indeed the type of every next step is decided before taking its sign. Let $d_\pm$ be the two nearest outward integer roundings of $(l\pm e_l)/2$, clipped to $[0,l]$, and clip $K$ to this interval to form $K'$. By (17), (18),
$$
 \mathbb E|K-K'|\ll_q E+l\exp(-c\sqrt l)\ll_q E .
$$
The stopped-walk isometry gives $\mathbb E|S_K-S_{K'}|^2=\mathbb E|K-K'|$, by applying it between the smaller and larger stopping times. Hence clipping changes $\mathbb E J_N$ by $O_q(\sqrt E)$.

The endpoints $d_\pm$ are comparable to $l$ for all sufficiently large $N$. Conditional on the history at $s$, optional sampling for $|G_s+S_i|$ puts its expectation at $K'$ between the two deterministic endpoint expectations. At each step the mean increase is at most the largest atom of $S_i$, so replacing these endpoints by $\lfloor l/2\rfloor$ costs $O(e_l/\sqrt l)$. This is $O(\sqrt{N/\log N})$ and proves (7). The deterministic expectation is minimized for an initial gap zero by symmetry and convexity, proving the indicated lower bound.

When $A=o(N)$ one may instead apply this argument from zero, using the cost $s+O_q(E)$ for all zero times through $N$. The simple-walk absolute mean at $\lfloor N/2\rfloor$ is $\sqrt{N/\pi}+O(1)$, giving the first part of (6). In the same range $M_N/N\to1/2$ in probability by (17), (18) and (8). The maximal inequality for the simple walk in any window of radius $\delta N$ about $\lfloor N/2\rfloor$, followed by $\delta\downarrow0$, gives $S_{M_N}-S_{\lfloor N/2\rfloor}=o_{\mathbb P}(\sqrt N)$. This proves the second part. $\square$

## 5. Periods in the low digits

Suppose a positive integer shift $a$ has its low $N$ bits given, from low to high, by an arbitrary block of length $h$ representing $b_0$, followed by repetitions of a block of length $p$ representing $c_0$, allowing a final partial copy. Then
$$
 a\equiv b_0-\frac{2^h c_0}{2^p-1}\pmod{2^N}.
$$
This is the geometric series in $\mathbb Z_2$. Its reduced denominator is $(2^p-1)/\gcd(2^p-1,c_0)$, and the ordinary absolute value of the rational is at most $2^h$. Assume the reduced denominator is **not a power of three**, including the exclusion of denominator one. For $p=O(N^{5/8})$ and $h=o(N)$, choose a fixed $q\in(1/5,q_*)$. Then $A=o(N)$ and $D=o(N^{1/(2(1-q))})$. Formula (6) gives
$$
 g_N(a)\sim\sqrt{N/\pi},\qquad G_N/\sqrt{N/2}\Longrightarrow\mathcal N(0,1).
$$
If instead $h\le(\sigma-\epsilon)N$ the order $\sqrt N$ follows by (5), or the stronger (7) applies. A period can have a reduced denominator $3^k$ with $k>1$, for example $-1/9$ has period six. It is the reduced denominator that matters.

For instance, $a=(2^N-1)/5$ for $4\mid N$ has the low digits of $-1/5$. Thus its finite metric at $N$ has the main term in (6) and its limit metric has order $\sqrt{\log a}$ by monotonicity and (12). In comparison, for $a=(2^N-1)/3$ at even $N$, the value $g_N(a)=g_N(-1/3)$ stays bounded by (12), even though $g(a)\to\infty$ by (2). These statements concern different horizons.

More generally if a sequence of positive integer shifts has such nontriadic periodic low bits with $N\asymp\log(1+a)$, $p=O(N^{5/8})$, $h\le(\sigma-\epsilon)N$, then $g(a)\asymp_\epsilon\sqrt{\log(1+a)}$, with a sufficient size threshold depending also on the period bound. By [Prefix error](prefix-error.md) (11) and §5.4, for $a\le 2^{\eta M}$ with sufficiently small absolute $\eta>0$ this yields probability of order $\sqrt{\log(1+a)/M}$ of two successful orbits with first-hit odd counts separated by at least $c\sqrt M$, for uniform $x$ in the $M$-th octave and $x'=x+a$. This last inference uses the analytic inputs of that paper.

Finally, if a second sequence of shifts agrees modulo $2^N$ with $\xi+z$ for one of the shifts in (6) and any $z$ satisfying $g_N(z)=o(\sqrt N)$, the main term and the normal limit persist. The difference of the signed gaps has mean absolute value $g_N(z)$ by translation. This permits, for example, triadic perturbations of height $o(N)$ by (12), and the perturbations (3) even for $m=O(N)$.
