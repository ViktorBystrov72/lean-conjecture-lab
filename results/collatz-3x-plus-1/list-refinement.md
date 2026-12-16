# Sharp orders for fixed lists and several Collatz clocks

16 December 2026 · Research manuscript

This note sharpens [Fixed lists and several distinct first Collatz clocks](list-error.md), denoted LE. We keep its notation, including $T(2x)=x,\ T(2x+1)=3x+2$, the odd count $u_n$, the first odd count $d$, shortcut time $t$, ordinary time $D=t+d$, and $\beta_b=b(b-1)/4$. All exponents and constants below concern a fixed number $b\ge2$ of branches. Logarithms without a subscript are natural.

**Theorem.** For a ratio $0<x\le1$ and a quantity $F$ in the following table,
$$
 \boxed{\qquad c\,x^{\beta_b}\le F\le C\,x^{\beta_b}.\qquad}       \tag{1}
$$

| Quantity $F$ | Ratio $x$ | Range |
|---|---|---|
| Optimal error with $b-1$ guesses of a first label from the observed prefix | $r/N$ | LE (1), $r\ge r_{b-1}$ |
| Probability of at least $b$ successful first labels, or of the stronger simultaneous separation in all of $d,t,D$ | $\min(1,r^2/N)$ | LE (2), $r\ge r'_b$ |
| $\mathbb E(\nu-b+1)_+^p$, every fixed $p>0$ | $r^2/N$ | LE (3), $r'_b\le r,\ r^2\le c_{b,p}N$ |
| Each of the three-neighbour probabilities of LE (4) and its corollaries | $1/N$ | $b=3$ |

The constants depend only on the fixed parameters of the row. All laws, label choices, one-sided extensions and allowed thresholds are as in LE. In particular the two-guess statement holds already for $r=2$, and the block result covers both aligned and unaligned blocks. The upper bound for the time until the first merger in any given finite collection of $b$ distinct integer translates of a uniform binary input is
$$
                  \Pr(\mathcal D_n)\ll n^{-\beta_b} .                                            \tag{2}
$$
Here the implicit constant may depend on the translates. In (2) a merger means equality of the two pairs consisting of the current count and position.

The proof uses LE §§1–3.1, 5–7 and the power saving SC (1) in [Activity of a Collatz pair](shift-collisions.md). The list argument also uses CM (4) in [Clock multiplicity](clock-multiplicity.md). The transfer to first visits keeps exactly the scalar input in LE §6. These are paper arguments without external review or formal verification.

## 1. The almost harmonic weight

Write $\beta=\beta_b$, $z=a/\sqrt m$ and
$$
 H_m(a)=|V(z)|,\qquad V(z)=\prod_{i<j}(z_j-z_i),\qquad
 W_m(a)=\prod_{i<j}(1+|z_j-z_i|).
$$
The factor $m^{-1/2}$ in $H_m$ is applied to every pair. The letter $H_m$ in this note denotes the weight, distinct from the count range in LE §7. We always have $0\le H_m\le W_m$.

At time $m$ take counts $a_i\in[0,m]$ and positions $3^{a_i}X+c_i$ with integer $c_i$ and fresh uniform binary digits as in LE §1. Write $C(l)$ for the vector at global time $l$. The event $S$ means that the counts stay strictly ordered, in their starting order, throughout $[m,2m]$. An initial tie makes $S$ empty. Write $D$ for the event of distinct finite labels at $2m$. In this section expectations are conditional on the state at time $m$.

Fix $\alpha=1/32$. For $I=S$, and also for $I=D$ under LE (10), we have
$$
 \left|\mathbb E[{\bf1}_{I}H_{2m}(C(2m))]-2^{-\beta}H_m(a)\right|
                  \le C_bm^{-\alpha} W_m(a) .               \tag{3}
$$

### 1.1. Strict order

If there is an initial tie both terms in (3) vanish for $I=S$. Otherwise sort the branches once at the start. In local time $t=0,\ldots,m$ put
$$
 z_t=\frac{C(m+t)-(t/2){\bf1}}{\sqrt m},\quad
 \tau=\inf\{t\ge0:\text{two counts coincide}\},\quad
 X_t=z_{t\wedge\tau}.
$$
All derivatives of $V$ of fixed order, including order zero, along these paths and the segments of their steps are bounded by
$$
  C_b W_m(a)(1+L_t)^{2\beta},\qquad
  L_t=1+\max_{i,\,0\le u\le t}|z_{u,i}-z_{0,i}|,
$$
for segments starting at $t$. This follows by differentiating products of differences and using the bounded step size. $L_m$ has bounded moments of every fixed order by the maximal sign inequality, uniformly in the initial state.

The polynomial $V$ is harmonic. Its Laplacian is alternating of degree below $2\beta$, and every alternating polynomial is divisible by all the pair differences, hence by their product. Thus the Laplacian vanishes. Before the stop the next increment is a vector of signs divided by $2\sqrt m$, with each sign fair and pair products $1-2A^{ij}_t$ determined by the current history $\mathcal F_{m+t}$. Taylor's formula through order two gives
$$
 \mathbb E[V(X_m)]-V(X_0)
   =\frac1{4m}\sum_{i<j}\mathbb E\sum_{t=0}^{m-1}
        \partial_{ij}V(X_t){\bf1}_{t<\tau}(1-2A_t^{ij})
        +O_b(m^{-1/2}W_m(a)).                                 \tag{4}
$$
The diagonal part disappears by harmonicity. The summed remainder uses the preceding moment bound. The first tie gives $V(X_\tau)=0$, and otherwise $V(X_m)=2^\beta H_{2m}(C(2m))$.

For one pair let $B_t=\partial_{ij}V(X_t)$ and
$$
            Q_t=\sum_{0\le v<t\wedge\tau}(1-2A_v^{ij}).
$$
By SC (1) with $\lambda=1/2$ and exponent $\alpha<1/24$, the maximum of $|Q_t|$ through $m$ has second moment $O(m^{2-2\alpha})$. Indeed, apply its simultaneous estimate to the original pair at all times, then evaluate it at the stopped times. The gap is nonzero throughout the steps in the sum. The deterministic maximum is $m$. No conditioning on survival is used.

Summation by parts gives
$$
 \sum_{t<m}B_t(Q_{t+1}-Q_t)
      =B_m Q_m-\sum_{t<m} Q_{t+1}(B_{t+1}-B_t).
$$
Crucially $Q_{t+1}$ is known at time $m+t$. Conditional on that history, the expectation of $B_{t+1}-B_t$ has absolute value at most
$C_b m^{-1}W_m(a)(1+L_t)^{2\beta}$, by Taylor's formula and the centered step. This also holds at and after the stop. Cauchy–Schwarz and the moment bounds give an absolute bound $O_b(m^{1-\alpha}W_m(a))$ for the **expectation** of the entire right side. Equation (4) now proves (3) for $S$.

### 1.2. Labels may survive a count tie

Assume the bound $Z_m^{\max}\le2^{m^{1/4}}$ on the normalized pair offsets in LE (10). Put $l=\lceil m^{3/4}\rceil$. By LE (9) and a union bound, except on an event of probability $O_b(m\,2^{-m^{1/4}/2})$, all offsets during the block are at most $2^{2m^{1/4}}$. On $\tau\le m-l$, at the first tie apply SY (1) from the actual tie history if that pair's position difference satisfies this bound. The remaining bits are uniform with odd multiplier and the difference is an integer. The probability of still having distinct labels at $2m$ is $O_b(m^{1/4}/\sqrt l)=O_b(m^{-1/8})$. Only the bound at the tie is imposed. The exceptional histories were already paid for. The second moment of $W_{2m}/W_m(a)$ is bounded, so the resulting contribution to the weight in (3) is $O_b(m^{-1/16}W_m(a))$.

On $m-l<\tau\le m$, one terminal normalized gap is bounded by twice the sum of the maximal absolute centered displacements of its two coordinates on the last $l$ steps, divided by $\sqrt m$. The maximum over the finitely many pairs has second moment $O_b(l/m)$ by the sign inequality. All remaining factors of $H_{2m}$ together are bounded by $C_b W_m(a)(1+L_m)^{2\beta}$. Cauchy–Schwarz bounds the late contribution by $O_b(m^{-1/8} W_m(a))$. As $S\subset D$, this proves the other case of (3).


## 2. A second weight and iteration

Let $\rho=2^{-\beta}$. Fix $\delta=\rho/8$. For $I=D$ under LE (10), or $I=S$ with arbitrary offsets, the auxiliary weight $U_m=W_m$ satisfies, for sufficiently large $m$,
$$
 \mathbb E[{\bf1}_{I}U_{2m}(C(2m))]
             \le C_b H_m(a)+\delta U_m(a).                      \tag{5}
$$
To check uniformity, argue on arbitrary subsequences as in LE (12) with $A=2$. For a cluster that stays at finite normalized distances retain the factor $V(x)/W_1(x)$ from LE (6) in that formula. Every pair separated by a diverging normalized gap contributes a limiting factor 1 to $H_m/W_m$. Thus the limiting upper bound for the ratio of the left side to $W_m(a)$ is at most $C_b\lim H_m/W_m$, with zero for a limiting tie. For $D$, the early and late tie argument in LE §3.1 applies to $W$. For $S$ no bound on offsets is required. Passing to a subsequence with convergent normalized gaps as in LE always suffices, so (5) follows.

For $I=S$ and for $I=D$ under LE (10), we will also use
$$
 U_m(a)=W_m(a)(1+R_m(a))^p,\qquad
 R_m(a)=\max_i|a_i-m/2|/\sqrt m,                               \tag{6}
$$
for some sufficiently large fixed integer $p=p(b)$. This still satisfies (5) after increasing $C_b$. Indeed, along $R_m\to\infty$ the ratio $(1+R_{2m})/(1+R_m)$ tends to $2^{-1/2}$ in every fixed mean power, by the sign tails. Also $\mathbb E(W_{2m}/W_m)^2\le C_b'$, independently of $p$. Choose $p$ so that $2^{-p/2}\sqrt{C_b'}<\delta/2$. Then uniformly above a sufficiently large fixed threshold of $R_m$, the left side divided by $U_m(a)$ is at most $\delta$. For bounded $R_m$, use LE (5), with terminal polynomial weights by uniform integrability. The killed Gaussian integral (8) of LE with this extra weight is at most $C_{b,p,\mathrm{threshold}}H_m(a)$ in the limit, by the same divided differences and Gaussian integration on bounded starting vectors. A limiting tie again gives zero. For $D$, the tie contributions on these bounded starting sets vanish as in LE §3.1, using uniform integrability with the extra power. This proves (5) by compactness.

### 2.1. Upper iteration

Consider dyadic dates $m=m_0,2m_0,\ldots$. Start with a nonnegative weighted collection of tuples at $m_0$, chosen from that history and kept fixed. Let $h_m,w_m$ be the expected sums of $H_m,W_m$ over the tuples with distinct labels at $m$, using these same weights. We apply (3), (5) after conditioning on the current history. A merged pair remains merged forever. Suppose $w_{m_0}\ll1$ and the contribution of states violating LE (10) at $m$ to either next weighted expectation is at most $e_m\ll m^{C}e^{-c m^{1/4}}$. Then
$$
 \begin{split}
 h_{2m}&\le \rho h_m+Cm^{-\alpha}w_m+e_m,\\
 w_{2m}&\le C h_m+\delta w_m+e_m.
 \end{split}                                                     \tag{7}
$$
Take $K\ge1$ large enough that $C+\delta K\le K\rho$. The envelope $F_m=\max(h_m,w_m/K)$ satisfies
$$
             F_{2m}\le \rho(1+C'm^{-\alpha})F_m+e_m .
$$
After division by $\rho^j$ on date $2^j m_0$, the errors are summable uniformly in $m_0$ above a fixed threshold. The factors have bounded product since $\sum_{j\ge0}(2^j m_0)^{-\alpha}\ll m_0^{-\alpha}$. Consequently at the last dyadic date $m\le n$ one has
$$
                   w_m\ll (m_0/n)^\beta .                         \tag{8}
$$
If the initial expectation is bounded instead by $W_*\ge1$, multiply (8) by $W_*$. This argument bounds the weighted number of tuples that are still distinct at $n$, since $W_m\ge1$.

For a fixed tuple starting at $m_0$ under LE (10), (8) applies with $W_*=W_{m_0}$. At every later scale use LE (9), as in LE §3.2, and the deterministic bound $W_{2m}\ll_b m^\beta$. For a specified finite set of shifts take a sufficiently large fixed initial date. The unconditional square-root means of their pair offsets are bounded by LE (9) also at the initial date. This gives (2). For $b$ independent completions use $m_0=\lceil C_b r\rceil$ as in LE (14). For entire blocks take $m_0=\lceil C_{b,p}r^2\rceil$ and use all the representatives and weights of LE §7.2. LE (21), (22) give exactly the initial moment and exceptional-event bounds in (7), including the power $K_{m_0}^p$. This proves the block and moment upper bounds in (1) in the small-ratio range. For the block probability at larger ratios use the bound one.

### 2.2. Lower iteration with a prescribed terminal window

Start in the normalized box of LE §5 at time $m_0$, with its closure bounded inside strict order. Use survival in strict order and $U_m$ in (6), writing $h_m,u_m$ for the two resulting expectations for a single tuple, with the survival indicator from $m_0$. The lower half of (3) and (5) give
$$
 h_{2m}\ge\rho h_m-Cm^{-\alpha} u_m,\qquad
 u_{2m}\le C h_m+\delta u_m .
$$
There are no exceptions for large offsets. Choose $K$ so that $u_{m_0}\le K h_{m_0}$ uniformly in the starting box and $C+\delta K\le K\rho/2$. For $m_0$ large, $CKm_0^{-\alpha}\le\rho/2$. Thus $u_m\le K h_m$ persists by induction. The lower factors divided by $\rho$ have a product bounded below since the relative errors are summable and each is at most $1/2$. Consequently
$$
                     h_m\gg (m_0/m)^\beta .                      \tag{9}
$$
Here $h_{m_0}$ is bounded below by a positive constant.

The function $H_m/U_m$ is uniformly small when $R_m$ is large or a normalized gap is small. Choose a fixed compact subset of the open ordered chamber in normalized centered coordinates such that this ratio is at most $1/(2K)$ outside it on ordered states. At least $h_m/2$ then comes from that compact set. On it $H_m$ is bounded above, so the probability of arriving in this compact set in strict order is $\gg h_m$.

Choose the last dyadic $m\le q/2$, with $q\ge2m_0$. From the compact set there is a fixed positive conditional probability of reaching any of the finitely many prescribed normalized boxes at $q$ while preserving order, by LE (5) and the compact-time statement after its (8), since $2\le q/m<4$. This proves the sharpened version of LE (18). A bounded number of initial doublings as in that lemma handles starts above its original fixed threshold and below the threshold for (9), provided $q$ is large. The three initial constructions in LE §5 and the transfer in §6 apply without any further change. All losses there are fixed relative factors or exponentially small in a positive power of $N$, so they preserve (1). This gives all lower bounds.


## 3. The list upper bound by successive layers

This replaces LE §4. It avoids increasing the number of branches in the exponent estimate.

As there, write $x=x_0+v$, $x_0=2^r P$, with $0\le v<2^r$. Under the full octave law $P,v$ are independent and uniform. Choose $s=C_0 r$ with $C_0$ a sufficiently large absolute integer. The case $s>N$ is covered by the trivial probability bound with an enlarged constant. Reveal the low $s-r$ bits of $P$, denoting this information by $\mathcal G$. For each completion let $a=u_s(x)$, and define its layer as the smallest integer $j\ge1$ satisfying
$$
  |a-s/2|\le j\sqrt s,\qquad
  0\le e_s(v)=T^s(x_0+v)-\lfloor 3^a 2^{-s}x_0\rfloor\le2^j.       \tag{10}
$$
The layer is determined by $\mathcal G,v$. Under the full law
$$
                 \Pr\{\text{layer}=j\}\ll e^{-cj}.                \tag{11}
$$
Indeed the count has the binomial law, while the square-root mean of $e_s$ is bounded as in LE (16) by $C+2^{r/2}\vartheta^s$, with $\vartheta<1$ from LE (9). No tail estimate conditional on $\mathcal G$ is needed.

For fixed $\mathcal G,j$, keep **all** completions in layers at most $j$. In what follows probabilities and moments for this collection use just the remaining uniform bits of $P$. Let $K_l$ be its number of distinct finite labels at $l$, $B_l$ its count range, and $E_l$ its maximum displacement as in (10) with time $l$ and the actual count at $l$. If the collection is empty the subsequent upper bounds are trivial. Otherwise these displacements are always nonnegative by $x\ge x_0$ and the nonnegative affine correction. We claim
$$
 \Pr(K_N\ge b\mid\mathcal G)
    \ll_b (1+j)^{4\beta}(r/N)^\beta
                       .                                         \tag{12}
$$

### 3.1. Moments for all retained completions

Set $L=j+1$. At $s$ the retained states fit within at most $G\le 2j\sqrt s+2$ consecutive counts, each having displacements in $[0,2^j]$. In particular $K_s\le G(1+2^j)$. At each count the base $\lfloor 3^a 2^{-s}x_0\rfloor$ has odd coefficient on the unused digits. For $t\ge 200L,\ s+t\le N$, use CM (4) on the consecutive displacements at each count, and the adjacent-count comparison of LE (23) between successive bases. This gives
$$
             \mathbb E(K_{s+t}\mid\mathcal G)
                 \le1+C G L/\sqrt t
                 \le1+C\sqrt s L^2/\sqrt t .                    \tag{13}
$$
Each comparison uses exactly the future $t$ steps. Extra states introduced for these comparisons are discarded afterward.

Uniformly over $\mathcal G$, for $l\ge C s L^4,\ l\le N$, we have
$$
 \mathbb E(K_l\mid\mathcal G)\ll1,\qquad
 \Pr(B_l>y\sqrt l\mid\mathcal G)\ll e^{-c y^2}\quad(y\ge1),\qquad
 \mathbb E(\sqrt{E_l}\mid\mathcal G)\ll1 .                        \tag{14}
$$
The first assertion follows from (13). For the second, make cuts at $s+t_i$ where $t_i=\lfloor(l-s)/2^i\rfloor$ down to a last $t_i\in[200L,400L]$. The earliest range is at most $G+400L=O(\sqrt l)$. On the block from $s+t_{i+1}$ to $s+t_i$, one representative of each earlier class suffices. Given that history, each representative has a marginal binomial increment. As in LE (21), the probability of a range increase exceeding $y\sqrt l\,2^{-i/4}$ is at most $C(1+2^{i/2})\exp(-c y^2 2^{i/2})$ by (13). Sum the thresholds and the probabilities.

For the third assertion choose representatives at $l'=s+\lfloor a_0(l-s)\rfloor$, with $a_0>0$ small and fixed. The real displacement from the unrounded reference $3^{u_l}2^{-l}x_0$ evolves by the multiplier $3^p/2$ and the additive term $p/2$ at parity $p$. At $s$ it lies in $[0,2^j]$, so at $l'$ it is at most $(1+2^j)(3/2)^{l'-s}$. Given the history through $l'$, the square-root mean at $l$, allowing also the final rounding, is at most
$$
 C+C\, 2^{j/2}(3/2)^{(l'-s)/2}\vartheta^{l-l'} .
$$
Choose $a_0$ small and $C$ in $l\ge CsL^4$ sufficiently large. This bound and the expected number of representatives at $l'$ are both $O(1)$. Members of a class at $l'$ have identical displacement at $l$. This proves (14).

For every fixed $p>0$ we also have
$$
        \mathbb E(K_l^p\mid\mathcal G)\ll_p 1
                      \qquad(l\ge C_p s L^4,\ l\le N).           \tag{15}
$$
Indeed at the cut $l''=\lfloor l/2\rfloor$ the comparison LE (23) applies with count range $B_{l''}$, maximum displacement $E_{l''}$ and reference $x_0$. Its exceptional event has conditional probability $O(e^{-cl})$ by (14) at $l''$. The deterministic bound $K_l\le G(1+2^j)$ absorbs that event to every fixed order, by increasing $C_p$. On the good event the conditional expectation of $K_l-1$ given the history at $l''$ is bounded by
$$
             C\frac{(1+B_{l''})\log(2+E_{l''})}{\sqrt l}.
$$
This bound has uniformly bounded moments of all fixed orders under $\mathcal G$, by (14). Monotonicity of $K_l$ and Hölder as in LE (22) raise the available exponent from $p-1/2$ to $p$ for $p>1$, starting from all $0<p\le1$ by (13). This proves (15).

### 3.2. Counting tuples and choosing guesses

Take $m_0=\lceil C_b' s L^4\rceil$ with $C_b'$ large enough for (14), (15) at the needed orders. If $m_0>N$, (12) follows at once by enlarging its constant. Otherwise select representatives at $m_0$ and use every unordered $b$-tuple of them in (7) with unit weight. The initial expectation is $O_b(1)$ by (14), (15) and
$$
       K_{m_0}^b (1+B_{m_0}/\sqrt{m_0})^{2\beta}
$$
as a majorant. If $E_m\le 2^{m^{1/4}}/4$ then all pairs at $m$ satisfy LE (10), by subtraction of the common real reference as in LE §4. The failure probability is $O(2^{-m^{1/4}/2})$ by (14). On failure the next total weight is at most $C_b m^\beta K_{m_0}^b$, so Cauchy–Schwarz and (15) give the error allowed in (7). This works uniformly for the conditional law given $\mathcal G$. If $K_N\ge b$, at least one selected tuple remains distinct up to $N$. Equation (8) proves (12).

Given the observed $P$, traverse completions by increasing layer and take the eventual labels of the first $b-1$ different finite classes at $N$, or of all if fewer. If a class contributes the nonarrival symbol one can omit it for prediction restricted to successes. This is an information-theoretic finite table, with no assumption on decidability of nonarrival. A miss on a completion of layer $j$ requires $K_N\ge b$ for the layers through $j$. Given $\mathcal G$, the actual completion $v$ is independent of the future digits defining this last event. Consequently the missed mass is at most
$$
 \sum_{j\ge1}\mathbb E\left[
    \Pr(\text{layer}=j\mid\mathcal G)
    \Pr(K_N^{(\le j)}\ge b\mid\mathcal G)\right]
 \ll_b (r/N)^\beta
                     \sum_{j\ge1}(1+j)^{4\beta} e^{-cj}.
$$
Here $K_N^{(\le j)}$ writes the previously implicit layer restriction, and we used (11), (12). The series converges. Divide by the positive successful fraction of LE §6 for the upper estimate under the successful law. This proves the remaining assertion of (1). $\square$

## 4. A boundary moment and the scope of the estimate

Let $\tau$ be the first merger time of three consecutive starts with a common uniform binary input. Then (1) for finite labels implies
$$
 \Pr(\tau>n)\asymp n^{-3/2},\qquad
 \mathbb E\min(\tau,n)^{3/2}\asymp\log(2+n).
$$
Indeed sum the tail against $(i+1)^{3/2}-i^{3/2}$ for $0\le i<n$. Thus $\mathbb E\tau^p<\infty$ holds for positive $p$ exactly when $p<3/2$. The lower bound uses the prescribed negative representatives in LE §5 only to fix a finite binary cylinder. No cyclicity of the positive input is required. For an arbitrary fixed triple the upper bound still holds, without a corresponding lower bound asserted here.

The results concern distributions of labels and finite prefixes of trajectories. They do not yield convergence for every individual start. The constants in (1) are comparison constants. A further asymptotic statement for finite labels is given separately in [The limiting kernel](list-kernel.md).
