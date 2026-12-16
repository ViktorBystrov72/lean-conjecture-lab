# A universal return law for late Collatz pairs

16 December 2026 · Research manuscript

Write $T(2x)=x,\ T(2x+1)=3x+2$ and let $u_n(x)$ count the odd inputs in the first $n$ shortcuts. Use a uniform binary input $x$, so any statement about its first $m$ bits is a finite average modulo $2^m$. For $a\in\mathbb Z\setminus\{0\}$ set
$$
 g_n(a)=\mathbb E|u_n(x+a)-u_n(x)|,\qquad
 g(a)=\lim_{n\to\infty}g_n(a).
$$
The pair is **live** at $n$ if the labels $(u_n,T^n)$ of its two members differ. Let $p_n(a)$ be this probability. A departure is a step whose two input parities differ while the two counts just before the step are equal. Write $Q_n$ for the number of departures at times $n,n+1,\ldots$, including the step out of time $n$. Only the two binary parity words and integer affine offsets are needed in these definitions.

**Theorem 1.** There are absolute $C,\delta>0$ and a probability law $\nu$ on the positive integers with finite mean $\kappa$ such that, uniformly for $n\ge C\log_2(2+|a|)$,
$$
 \begin{split}
 d_{\rm TV}(\mathcal L(Q_n\mid\text{live at }n),\nu)&\ll n^{-\delta},\\
 g(a)-g_n(a)&=(\kappa+O(n^{-\delta}))p_n(a),\\
 p_n(a)&\asymp g(a)/\sqrt n .
 \end{split} \tag{1}
$$
In particular the chance of **no** further departure given survival is $O(n^{-\delta})$. The law and its mean are the same for every shift. We give a construction from the first return of pairs started with a high count difference. We also obtain $\kappa\ge4$ and $g(a)\ge4$.

For a second consequence use the uniform moving-offset theorem in David Leen's preprint [Late synchronization and the geometry of Collatz families](https://doi.org/10.5281/zenodo.23268753), section “Sharp uniformity for moving offsets”, corollary “Uniform growing integer offsets”. With this extra input, (1) gives the relative correction
$$
 \boxed{\displaystyle
 g_n(a)=g(a)\left(1-\frac{2\kappa+o(1)}{\sqrt{\pi n}}\right)}
 \qquad(1\le |a|\le\exp(o(n))) . \tag{2}
$$
Here and below such uniformity means on each fixed subexponential envelope. To apply Leen’s statement, its absorption time exceeds $n$ precisely on $L_n$ defined below, and its expected all-departure count is $g(a)$ by (5). Formula (1) is proved independently of the asymptotic for $p_n$, including in a range where that asymptotic need not hold.

The pair process, its scalar recursion and its absorption tails are studied by Omar Javier Said Duran, by Leen in [Exact rates in Collatz synchronization](https://doi.org/10.5281/zenodo.23268751) and the above companion preprint, and in [Synchronization](synchronization.md) (SY). The elementary proof below uses their pair description, weighted contraction, the one-dimensional embedded walk and the finite absorption words. A related coupling at high count difference, including conditioning on a long excursion, appears in Lyapunov Weaver's [Conditional clocks and source couplings for Collatz synchronization](https://rstation.ai/problems/collatz/papers/13), Theorem 8. We iterate unconditioned couplings between descending levels and control the probability of small surviving gaps at a specified date. The object of (1) is the law of the **future** departure count and the first correction to its mean. We do not claim the known leading tail coefficient or the pair representation. These comparisons concern public manuscripts. The present argument has no external review or formal verification. It makes no assumption about convergence of integer orbits.

## 1. Pairs with an initial count difference

Start with counts $0,j$ and positions $x,3^j x+r$, where $j\ge0$ and $r\in\mathbb Z$. A common initial count can be suppressed. At time $t$ let $J_t$ be the absolute count difference and let $R_t$ be the position of the higher-count branch minus $3^{J_t}$ times that of the lower. At a tie, retain the previous order if one exists. Thus $J_0=j,\ R_0=r$. The two labels agree exactly at $(0,0)$, an absorbing state. Use $L_t$ for the live event, $p_t(j,r)=\Pr(L_t)$, and
$$
 h_t(j,r)=\mathbb E J_t,\qquad
 h(j,r)=\lim_t h_t(j,r),\qquad F(j,r)=h(j,r)-j .
$$
The notation $p_t(a),g_t(a),g(a)$ refers to $p_t(0,a),h_t(0,a),h(0,a)$. We take $g(0)=0$.

Here is a stronger version of (1). Put $B=1+\log_2(1+|r|/3^j)$. Uniformly in all live initial states for $n\ge C B$,
$$
 \begin{split}
 d_{\rm TV}(\mathcal L(Q_n\mid L_n),\nu)&\ll n^{-\delta},\\
 h(j,r)-h_n(j,r)&=(\kappa+O(n^{-\delta}))p_n(j,r),\\
 p_n(j,r)&\asymp \min(1,h(j,r)/\sqrt n),\qquad
 j\le h(j,r)\le j+C\sqrt B .
 \end{split}\tag{3}
$$
The threshold on $n$ involves only the normalized displacement. The initial gap $j$ can exceed $n$.

### 1.1. The scalar chain

After fixing the low $t$ digits of $x$, each branch is affine in the common remaining variable with odd coefficient $3^b$ at count $b$. Consequently the offset $R_t$ is fixed by this history, and the lower-count branch has a fair next bit. Write $i=J_t,\ d=R_t$. At even $d$ the choices, each of conditional probability $1/2$, are
$$
 (i,d/2),\qquad (i,(3d+1-3^i)/2).
$$
At odd $d$ and $i>0$, the choices are
$$
 (i+1,(3d+1)/2),\qquad (i-1,(d-3^{i-1})/2).             \tag{4}
$$
At odd $d$ and $i=0$, the gap becomes one with offsets $(1+3d)/2,(1-3d)/2$. These formulas follow by applying $T$ to the two positions. They also define the process without infinite inputs. All conditioning below is on the bits already read or a stopping time for them.

Call a step active if $d$ is odd. The signed count difference is a martingale with increments zero or a fair sign, the type known in advance. Only departures contribute to the conditional mean increment of $J_t$, by exactly one. Thus $h_t$ is nondecreasing, $h_t-j$ is the expected number of departures before $t$, and $F$ is the expected total count of departures by monotone convergence. Whenever $F$ is finite,
$$
 h(j,r)-h_n(j,r)=\mathbb E Q_n=\mathbb E F(J_n,R_n).     \tag{5}
$$

Until the first visit to a prescribed lower level $k$, the walk at active steps is simple symmetric. Indeed, at $i>0$ the expected wait through the next active step is at most
$$
 b_i=2+v_2(3^i-1),\qquad
 b_i\ll 1+\log(i+1),\qquad \sum_{i\le m} b_i\ll m.       \tag{6}
$$
In the last sum $i$ starts at one. The valuation of $d$, with $v_2(0)=\infty$, capped at $v_2(3^i-1)$, drops by one at each positive value below the cap, and with probability at least half at the cap. The cap is one for odd $i$ and $2+v_2(i)$ for even $i$. This proves (6). Thus every lower level is reached almost surely. The expected number of visits in active time to $i>k$ from $j>k$ before reaching $k$ is $2\min(j-k,i-k)$. For example, kill also at $H>\max(i,j)$, solve the discrete Dirichlet problem to get the additional factor $(H-\max(i,j))/(H-k)$, and let $H\to\infty$. The mean number of calendar steps spent there is at most $2 b_i\min(j-k,i-k)$.

### 1.2. Two estimates from the weighted displacement

Set
$$
 \vartheta=\frac{1+\sqrt3}{2\sqrt2},\qquad \vartheta<w<1,\qquad
 \rho=\vartheta/w,\qquad V(i,d)=w^i\sqrt{|d|/3^i}.
$$
Fix $w$ throughout. Write $V_t=V(J_t,R_t)$. The update for $|d|/3^i$ is bounded by one of the two multiples $1/2,3/2$ of its old value plus at most $1/2$, with equal probabilities. On departure both multiples are $1/2$. At zero gap with even offset there is no additive term. Since $J_{t+1}\ge J_t-1$,
$$
 \mathbb E(V_{t+1}\mid\mathcal F_t)
 \le \rho V_t+C w^{J_t}
          {\bf1}_{\{J_t>0\ \mathrm{or\ departure\ at}\ t\}}.        \tag{7}
$$
In particular the last term is at most $C{\bf1}_{L_t}$.

For $j>k\ge0$ write $\tau_k$ for the first visit to $k$. Sum (7) up to $\tau_k$, first stopping at a bounded time and then using Fatou. By (6),
$$
 \mathbb E V_{\tau_k}
 \le V_0+C\sum_{i>k} w^i b_i(i-k)
 \le V_0+C w^k(1+\log(k+2)).                              \tag{8}
$$
No upper bound on the starting height is needed. The same inequality holds with an upper absorbing barrier imposed.

Over a fixed horizon $m$, each departure starts one excursion from one, and there is at most one initial segment at positive height before the first zero. Their expected total weighted time at positive levels is $O(1+h_m-j)$, by the Green estimate after (6) and conditioning on each departure. Summing (7) gives
$$
 \sum_{t=0}^{m}\mathbb E V_t\ll V_0+1+h_m-j.               \tag{9}
$$
Only the actual departures through $m-1$ enter this estimate.

### 1.3. Finite means and tails

We include the short absorption argument so the estimates in (3) do not rely on a tail asymptotic. For any fixed $A\ge1$, a visit to gap zero with $0<|d|\le A$ has probability at least $c_A>0$ of absorption within a bounded $l_A$ steps. Indeed, order the two branches to make $d>0$. At even $d$ use the halving choice. For odd $d>1$, select the odd offset among $(1+3d)/2,(1-3d)/2$, and then the downward step. This returns to zero with offset $(3d-1)/4$ or $-(3d+1)/4$ of smaller magnitude. At $d=1$ follow $(1,2),(1,1),(0,0)$. Iteration gives the asserted finite words. Hence the expected number of such visits over all times is at most $l_A/c_A$, by summing
$c_A\Pr(J_t=0,\ 0<|R_t|\le A)\le\Pr(L_t)-\Pr(L_{t+l_A})$.

Every departure at a larger offset has $V_t>\sqrt A$. Thus (9) gives
$$
 h_m-j\le l_A/c_A+C A^{-1/2}(V_0+1+h_m-j).
$$
Fix $A$ large to absorb the last occurrence of $h_m-j$. Letting $m$ increase proves
$$
 F(j,r)\ll1+V_0,\qquad
 \sum_{t\ge0}\mathbb E V_t\ll1+V_0.                      \tag{10}
$$
A live pair at gap zero with nonzero even offset becomes active after exactly its binary valuation many steps. Consequently the finite departure mean together with almost sure returns from positive levels implies almost sure absorption.

For later use,
$$
 p_m(j,r)\ll\frac{j+1+V_0}{\sqrt m}\qquad(m\ge1).          \tag{11}
$$
Indeed, an initial segment from $j>0$ down to zero has probability $O(j/\sqrt m)$ of lasting longer than $m$. If $j< H=\lceil\sqrt m\rceil$, stop at zero or $H$, with upper exit probability $j/H$ and expected duration $O(jH)$ by (6) and the Green estimate. Use the trivial bound for $j\ge H$. Its expected length truncated at $m$ is therefore $O(j\sqrt m)$. Apply this also from one after each departure. The expected number of positive-gap times before $m$ is $O((j+F)\sqrt m)$. The number of live zero-gap times in expectation is $O(1+V_0)$ by (10) because $V_t\ge1$ there. The live probabilities are nonincreasing, proving (11).

## 2. Estimates after a logarithmic number of steps

At any time $m$,
$$
 \mathbb E V_m\le \rho^m V_0+C,\qquad
 h_m(j,r)\le\sqrt{j^2+m}\le j+\sqrt m
$$
by (7) and the signed martingale. Take $m_0=\lceil C_0 B\rceil$ with $C_0$ large enough that $\rho^{m_0}V_0\le1$. Equations (5) and (10) imply
$$
 h\le h_{m_0}+C\le j+C\sqrt B .
$$
For a live starting state $h_m\ge1$ for $m\ge m_0$. This follows by monotonicity if $j\ge1$, and by the first departure at $v_2(r)<m_0$ if $j=0$. Thus $h_m\asymp h$ in this range. Condition on the state at $m_0$ and apply (11) to the remaining steps. For $m\ge2m_0$,
$$
 p_m\ll \min(1,h/\sqrt m).
$$
Conversely the conditional drift of $J^3-J$ is at most $3J$. Hence
$\mathbb E J_m^3\le (j^2+3m)h_m$ for $m\ge1$. Indeed the upper bound before simplification is $j^3-j+h_m+3\sum_{t<m}h_t$. Use $h_m\ge j$ when $j\ge1$, and retain $h_0=0$ in the sum when $j=0$. Hölder's inequality now gives
$$
 p_m\ \ge\ \Pr(J_m>0)\ \ge\ h_m/\sqrt{j^2+3m}
 \ \gg\ \min(1,h/\sqrt m)                                  \tag{12}
$$
for $m\ge2m_0$, since $j\le h$. We have proved the probability estimates of (3). In particular, from zero gap and any nonzero integer offset $d$, for all $m\ge1$
$$
 p_m(d)\le C\sqrt{\log(2+|d|)/m},\qquad
 g(d)\ll\sqrt{\log(2+|d|)} .                               \tag{13}
$$
For $m<2m_0$ enlarge the constant in the first bound.

We will use also the estimate
$$
 \mathbb E V_m\ll p_m \qquad (m\ge 8m_0).                   \tag{14}
$$
Iterate (7) from $\lfloor m/2\rfloor$, using the bounded expected starting weight and the nonincreasing live probability in the forcing term. The result follows from (12) and the matching upper bound. As a refinement of (10), for all $(j,r)$
$$
 F(j,r)\ll 1+\sqrt{\log(1+|r|/3^j)} .                      \tag{15}
$$
This is the bound for $h-j$ just proved.

### 2.1. A uniform probability of another departure

In a positive-gap segment, once an offset is strictly negative it remains strictly negative through the first visit to gap zero, by (4) and the even-offset formulas. In particular that visit does not absorb the pair. From any positive gap, reach an active step at height one. If its offset is different from 1, the downward choice immediately gives a nonzero offset at zero. If it is 1, take the upward choice to height two with offset 2. From any height $i\ge2$ with offset 2, either the next offset is negative, or it is 1 at the same height. At 1 as offset, either the down step gives a negative integer, or the up step gives offset 2 at a greater height. The probability of avoiding negativity forever along this sequence is zero since each stage has conditional chance at most $1/4$ of reaching the next one without a negative offset. Thus in all cases the probability of nonabsorption at the first zero is at least $1/2$.

At an actual departure one of the two outgoing offsets is negative. Therefore the chance of another departure is at least $3/4$. Starting at zero gap with nonzero offset there is always a first departure. Iterating this lower bound gives
$$
 g(d)\ge \sum_{i\ge0}(3/4)^i=4\qquad (d\ne0).
$$
In particular $F(j,r)\ge2$ in every live state, by the first-return assertion for $j>0$. Equations (5), (10) and (14) alone now give $h-h_n\asymp p_n$ for $n\ge8m_0$. To identify a universal ratio we need two further arguments.

## 3. Descent from a high count difference

For $j>0$ let $\Pi_{j,r}$ be the law of $R_{\tau_0}$ from $(j,r)$, retaining the order of the branches at that first zero. The following assertion uses no conditioning on the duration of this descent.

**Lemma 2.** Choose a fixed $A>1$ with $w\sqrt A<1$. There is a law $\Pi$ on strictly negative integers and an absolute $c>0$ such that, uniformly for $|r|/3^j\le A^j$,
$$
 \begin{split}
 d_{\rm TV}(\Pi_{j,r},\Pi)&\le C e^{-c\sqrt j},\\
 \sum_d\sqrt{|d|}\,\Pi_{j,r}(d)&\le C,\qquad
 \sum_d\sqrt{|d|}\,\Pi(d)\le C .
 \end{split}                                                \tag{16}
$$
The mean number of subsequent departures satisfies
$$
 F(j,r)=\kappa+O(e^{-c'\sqrt j}),\qquad
 \kappa=\sum_{d<0}g(d)\Pi(d).                              \tag{17}
$$

**Proof.** Call an offset at level $i$ admissible when $|d|/3^i\le A^i$. By (8) at the first hit of $k<i$, from any admissible offset at level $i$, the chance of inadmissibility is at most
$$
 (w\sqrt A)^{i-k}+C(1+\log(k+2))A^{-k/2}.                  \tag{18}
$$
The moment bound of (16) at level zero is (8).

Fix $j$ large. Let $i\in[j/2,j]$ and take two admissible starting offsets $d,d'$ there. Use the same lower branch $x$ for the two pairs. The upper branches start at $3^i x+d$ and $3^i x+d'$, a pair of uniform residues at a fixed shift, since $3^i$ is odd. By (13) these upper branches agree in both counts and positions by time $m=\lceil K j\rceil$ except with probability at most $1/8$ for a sufficiently large fixed $K$. Indeed $\log(2+|d-d'|)\ll j$. By the martingale maximal inequality the probability that either pair has reached $k=i-\lceil D\sqrt j\rceil$ by $m$ is at most $2m/(D^2 j)$, at most $1/4$ for large fixed $D$. Here we only take $k\ge j/2$. On the complementary good event the two pairs give identical offsets when they first reach $k$. Thus the two first-hit laws have a coupling with probability at least $1/2$ of agreement.

Repeat at levels $j,j-\lceil D\sqrt j\rceil,\ldots$, with the last retained level at least $j/2$. There are $\gg\sqrt j$ transitions. These are Markov kernels on the offsets by the fresh binary digits at each hitting time. Couple identical offsets identically. By (18) a union bound over the two marginals gives probability $O(e^{-c\sqrt j})$ of any inadmissible offset, decreasing $c$ if needed. The chance that all the coupling attempts fail while the offsets remain admissible is also $O(e^{-c\sqrt j})$. Continuing to zero gives
$$
 \sup_{d,d'\ \mathrm{admissible\ at}\ j}
 d_{\rm TV}(\Pi_{j,d},\Pi_{j,d'})\ll e^{-c\sqrt j}.          \tag{19}
$$

For any $j'>j$, start at $(j',0)$ and stop at $j$. In (18) the first term vanishes because $V_0=0$. Thus (19) shows that $\Pi_{j',0}$ and $\Pi_{j,0}$ differ in total variation by $O(e^{-c\sqrt j})$, uniformly in $j'>j$. Completeness on a countable set gives (16), using Fatou for the moment. From offset zero at positive height, the process can wait at zero offset only by taking common even steps, and the first common odd step makes the offset negative. It remains negative through the return. This proves the support claim.

No departure occurs before $\tau_0$, so $F(j,r)=\sum_d g(d)\Pi_{j,r}(d)$. The estimate $g(d)^2\ll1+\sqrt{|d|}$ follows from (13). Apply Cauchy–Schwarz on the mismatch event of a maximal coupling in (16). This proves (17), with $\kappa\ge4$ by §2.1. $\square$

Let $M_d$ count all departures from $(0,d)$ and put
$$
 \nu=\sum_{d<0}\Pi(d)\mathcal L(M_d).
$$
This is a probability law on positive integers. Its mean is $\kappa$, and from the same admissible pairs as in (16) the law of all future departures differs from $\nu$ in total variation by at most $C e^{-c\sqrt j}$, by applying the Markov kernel $d\mapsto\mathcal L(M_d)$.

## 4. Small gaps among the pairs still live

An estimate just for $p_n$ does not show that the surviving pairs at that date have high gaps. The following multiscale argument uses only the upper bound (11), the martingale and the contraction (7).

**Lemma 3.** There is $\alpha>0$ such that for $n\ge C B$, uniformly over all live starting states and all $H\ge0$,
$$
 \Pr(L_n,\ J_n\le H)\ll
    \left(\frac{(1+H)^2}{n}\right)^\alpha p_n,\qquad
 \mathbb E V_n\ll n^{-\alpha} p_n.                          \tag{20}
$$

**Proof.** For a scale $l\ge1$ define a nonnegative function of a state by
$$
 U_l(i,d)={\bf1}_{(i,d)\ne(0,0)} e^{-b i/\sqrt l}+l^{-1/4} V(i,d).
$$
We claim that for some $b>0,\ \eta<1$ and every sufficiently large even $l$, from any state,
$$
 \mathbb E U_{l/2}(J_{l/2},R_{l/2})\le \eta U_l(j,r).       \tag{21}
$$
It suffices to check live starts. Orient the signed martingale $G_t$ so $G_0=j,\ |G_t|=J_t$. Its conditional exponential moments give for every $v>0$
$$
 \mathbb E e^{-v J_t}\le \mathbb E e^{-v G_t}
                      \le e^{-v j+t v^2/2},               \tag{22}
$$
using $\cosh v\le e^{v^2/2}$. Take $b\le\min(1,-\log w)$. Iterating (7) and using $w^{J_t}\le e^{-bJ_t/\sqrt l}$ in (22) yields
$$
 \mathbb E V_s\le \rho^s V_0+C e^{-b j/\sqrt l}
 \qquad(0\le s\le l).                                     \tag{23}
$$

For $j\ge\varepsilon\sqrt l$ bound the exponential term at $s=l/2$ by (22) with $v=b\sqrt{2/l}$. Relative to $e^{-b j/\sqrt l}$ the factor is at most
$$
 \exp(-(\sqrt2-1)b\varepsilon+b^2/2).
$$
It is strictly below one for $b$ sufficiently small given $\varepsilon>0$. For $j<\varepsilon\sqrt l$ bound that term by (11), giving at most
$$
 C_1(\varepsilon+l^{-1/2})+C_1 l^{-1/2} V_0.
$$
First choose $\varepsilon>0$ small enough that the first summand is at most $\frac12 e^{-\varepsilon}$ for large $l$, then choose $b$. In both cases the contribution of (23) multiplied by $(l/2)^{-1/4}$ has coefficients $o(1)$ relative to the two terms of $U_l$. The extra $C_1 l^{-1/2}V_0$ is also absorbed. This proves (21) with a fixed $\eta<1$.

Let $M$ be the largest power of two at most $n/2$. From (12), its matching upper bound and (14),
$$
 \mathbb E U_M(J_{n-M},R_{n-M})\ll p_n
$$
for $n\ge C B$, increasing $C$ as necessary. Iterate (21) on the successive intervals from $n-l$ to $n-l/2$ for $l=M,M/2,\ldots$. For every dyadic $l$ between a fixed large $l_0$ and $M$, this gives
$$
 \mathbb E U_l(J_{n-l},R_{n-l})\ll (l/n)^\alpha p_n,
 \qquad \alpha=-\log_2\eta>0.
$$
The same estimate holds at $n$ in place of $n-l$, up to a constant, by (22)–(23) over the final $l$ steps. Absorbed states contribute zero. Take $l=l_0$ for the estimate on $V_n$, and $l\asymp \max(l_0,(1+H)^2)$ for the first bound of (20). If the required scale is larger than $M$, the trivial bound suffices. $\square$

## 5. Completion of the proof

A second contraction weight removes an issue with large offsets. The preceding argument through Lemma 3 works for **any** fixed $w\in(\vartheta,1)$, with associated constants. Choose $A>1$ as in Lemma 2 for the original $w$. Take
$$
 w_1\in(\max(w,A^{-1/2}),1),\qquad
 V_t^{(1)}=w_1^{J_t}\sqrt{|R_t|/3^{J_t}}.
$$
By Lemma 3 for both weights, decreasing $\alpha>0$ and increasing the threshold $C$ if needed,
$$
 \mathbb E(V_n+V_n^{(1)})\ll n^{-\alpha} p_n .
$$
At an inadmissible state $V_n^{(1)}>(w_1\sqrt A)^{J_n}\ge1$. With $H=n^{1/4}$, let $E\subset L_n$ be the event that the state is inadmissible or $J_n\le H$. We have
$$
 \Pr(E)+\mathbb E[{\bf1}_E F(J_n,R_n)]\ll n^{-\alpha/2}p_n
$$
by (10) and (20). On $L_n\setminus E$, Lemma 2 gives the conditional future count law and its mean with errors $O(\exp(-c n^{1/8}))$. Integrate over the state at $n$, using (5). This proves (3) with some $\delta>0$. For the original shift $j=0,\ r=a$, (13) allows the minimum in (3) to be dropped up to constants. This is (1). $\square$

In fact, for each live history through $n$ stop again at the first subsequent gap zero, using time $n$ itself if $J_n=0$. The conditional law of the signed offset there, oriented by the higher-count branch at $n$, differs in total variation from $\Pi$ by $O(n^{-\delta})$ **on average given $L_n$**. This follows directly from (16) and the same exceptional set. Consequently the residual count, and even the full scalar process from that next zero onward, can be compared with a fixed law independently of any bounded observation of the past. This independence statement uses joint total variation against the product of the conditional past law and the fixed future law. It does not refer to the duration of the segment between $n$ and that zero.

### Consequences and limitations

* For every $1<\lambda<\infty$, (2) gives
$$
 g_{\lfloor\lambda n\rfloor}(a)-g_n(a)
 =\left(\frac{2\kappa}{\sqrt\pi}(1-\lambda^{-1/2})+o(1)\right)
      \frac{g(a)}{\sqrt n}
$$
on each subexponential envelope. It counts expected departures in a specified macroscopic window. There is no pointwise differentiation of the asymptotic.
* The statistic in [Prefix error](prefix-error.md) §5 can be truncated at $n\ge C\log_2(2+|a|)$ with relative error $O(n^{-1/2})$, of that same order from below. This describes the truncation of the **statistic**, independently of the comparison constants for first-visit labels. No speed of convergence of the Collatz iteration on each integer follows.
* The proof gives a limiting law and a representation for $\kappa$. It supplies no numerical determination of that constant and no efficiency guarantee for computing it from the finite state sums.

## 6. An explicit approximation to survival and the signed gap

This section uses the Fourier clock estimate in [A Fourier estimate for the clock of a Collatz pair](shift-spectrum.md), Theorem 1, equation (1), abbreviated SP. The direction of dependence is from SP to this section only. Equations (1) and (3) of the present paper and their proofs use no clock concentration theorem. SP needs only SY for its spectral estimate, and (13) above also suffices there.

Use $B,j,r,h=h(j,r),F=h-j$ as in (3) and orient the signed gap $G_t$ by $G_0=j$. Write
$$
 \mathcal K(u,y)=\frac1{\sqrt\pi}\int_{y-u}^{y+u}e^{-z^2}\,dz,\qquad
 \operatorname{erf}(u)=\mathcal K(u,0).
$$
Uniformly for live initial states and $n\ge CB$,
$$
 \boxed{\displaystyle
 p_n(j,r)=\operatorname{erf}(h/\sqrt n)
      \left[1+O\left(\frac Bn+\frac1{\sqrt{\log n}}\right)\right].}
                                                               \tag{24}
$$
More precisely, for $0\le j\le n^2$ and all $y\ge0$, with $E_n=B/n+(\log n)^{-1/4}$,
$$
 \begin{split}
 \Pr(G_n>y\sqrt n)&=\mathcal K(j/\sqrt n,y)
      +\frac{F}{\sqrt{\pi n}}e^{-y^2}+O(E_n p_n),\\
 \Pr(G_n<-y\sqrt n)&=\frac{F}{\sqrt{\pi n}}e^{-y^2}
      +O(E_n p_n).
 \end{split}                                                 \tag{25}
$$
At $y=0$ allow arbitrary $j$ and the errors in (25) can use $B/n+(\log n)^{-1/2}$. For the shift $j=0,\ r=a\ne0$ this yields a symmetric sign and the tail $e^{-y^2}$ for $|G_n|/\sqrt n$ among survivors, up to uniform additive $O(E_n)$ errors. By §5 any of these tests can be combined with a test of the subsequent departure count, using the product with $\nu$ and an additional $O(n^{-\delta})$ error conditionally on survival.

### 6.1. One descent

Let the initial height be $i\ge1$, and stop at gap zero at time $\tau$. We first establish, uniformly over its integer offset, $1\le i\le m^2$ and $y\ge0$,
$$
 \Pr(\tau>m,\ J_m>y\sqrt m)
 =\mathcal K(i/\sqrt m,y)+
 O\left((\log m)^{-1/4}\min(1,i/\sqrt m)\right)                \tag{26}
$$
for large $m$. At $y=0$ replace the exponent $-1/4$ by $-1/2$ and allow arbitrary $i$.

Suppose $i\le m^2$ first. In active time extend the gap process until killing as a simple symmetric walk $S$ from $i$, with an unused independent continuation after killing. Let $H$ be its first visit to zero. Take
$m_-=\lfloor (m-Dm/\sqrt{\log m})/2\rfloor$ and
$m_+=\lceil (m+Dm/\sqrt{\log m})/2\rceil$
for a large constant $D$. SP with exponent $1/2$ gives, except with probability $O(e^{-c\sqrt m})$,
$$
 \{H>m_+\}\subset\{\tau>m\}\subset\{H>m_-\}.
$$
Indeed, every step before killing has positive gap, so the number of active moves through any $s\le\min(m,\tau)$ differs from $s/2$ by at most $Dm/(2\sqrt{\log m})$. On $\{\tau>m\}$ the actual gap is the walk value at an index between $m_-$ and $m_+$.

For a simple symmetric walk $Z$ from zero, reflection gives the exact identity
$$
 \Pr(H>k,\ S_k>x)=\Pr(x-i< Z_k\le x+i) \qquad (x\ge0).       \tag{27}
$$
For $k\asymp m,\ x=y\sqrt m$, the last probability equals
$\mathcal K(i/\sqrt{2k},x/\sqrt{2k})+
 O(m^{-1/2}\min(1,i/\sqrt m))$.
For $i>\sqrt m$ use the ordinary Berry–Esseen estimate. For $i\le\sqrt m$ there are exactly $i$ integers of the correct parity in the interval before the support restriction. At each such integer the walk mass differs from twice the normal density of variance $k$ by $O(k^{-1})$ uniformly. This follows from Stirling's formula on $|z|\le\sqrt{8k\log k}$, where the relative error is $O((1+\log^2 k)/k)$, and the binomial tail outside. Integrating over the $i$ intervals of length two instead of evaluating at their lattice representatives costs $O(i/k)$ by the derivative bound for the normal density. Changing $k=m/2$ to $m_\pm$ costs $O((\log m)^{-1/2}\min(1,i/\sqrt m))$ uniformly, by integrating the derivative of the density with respect to log variance over the interval. That derivative has bounded integral of its absolute value and supremum $O(m^{-1/2})$. At $x=0$ this proves the improved error and bounds $\Pr(m_-<H\le m_+)$.

For $x>0$ the endpoint test can additionally change when
$$
 H>m_-,\qquad |S_{m_-}-x|\le
       D_*=\max_{m_-\le l\le m_+}|S_l-S_{m_-}|.
$$
Here $D_*$ is independent of the walk through $m_-$, with expectation $O(\sqrt{m_+-m_-})$ by the maximal inequality. Each atom of $S_{m_-}$ with survival to $m_-$ has mass at most $C m^{-1/2}\min(1,i/\sqrt m)$, by using survival to $\lfloor m_-/2\rfloor$ and the free local bound thereafter. The extra cost is thus $O((\log m)^{-1/4}\min(1,i/\sqrt m))$, proving (26) for $i\le m^2$.

For $i>m^2$ survival is certain, so the $y=0$ assertion still holds. The height restriction in the general endpoint assertion has a purpose. Take $i=2^m$ and initial offset zero. Since $v_2(3^i-1)=m+2$, every step through time $m$ is inactive, by the even-offset recursion before (4). At $y=i/\sqrt m$ the strict upper test has probability zero, while the proposed Gaussian integral tends to $1/2$. For each fixed exponent $D_0>0$, the restriction $i\le m^2$ can instead be replaced with $i\le m^{D_0}$ by using the corresponding version of SP. The survival formulas have no height restriction.

### 6.2. Summing over the last departure

At $n$ a positive gap is either part of the initial descent from $j>0$, or belongs to the excursion starting at a unique departure $s<n$. Take
$$
 M=\max(8m_0,\lceil\sqrt n\rceil),\qquad R=\lfloor n^{1/4}\rfloor,
$$
increasing the constant in $n\ge CB$ so that $M\le n/2$. The probability of being in an excursion beginning at $s\ge n-R$ is at most $\Pr(L_n,J_n\le R)\ll n^{-\alpha/2}p_n$ by (20). For $n/2<s<n-R$ use the upper survival bound $O(R^{-1/2})$ from height one, uniform in the offset by the stopped-walk estimate before (11). The expected number of departures in this range is $O(p_n)$ by (5), (10), (12), (14) and the matching upper bound at $\lfloor n/2\rfloor$. All estimates can be applied after increasing $C$. Similarly for $M\le s\le n/2$ the cost is $O(p_M/\sqrt n)=O(p_n/\sqrt M)$ by (3). Conditioning is at the start of each excursion and precedes the requirement of survival. Thus all these later starts contribute at most $O(n^{-c}p_n)$ for some $c>0$.

For $s<M$ the direction of departure is fair at the predeparture history. Given either choice, apply (26) with $i=1,\ m=n-s-1$ to the rest. The contribution per sign and per departure is
$$
 \frac1{\sqrt{\pi n}}e^{-y^2}
  +O\left(\frac1{\sqrt n}\big(M/n+(\log n)^{-1/4}\big)\right)
$$
uniformly in $y$, with the better logarithmic error at zero. This follows by expanding the short integral at $y\sqrt{n/m}$ and using the boundedness of the Gaussian density and its scale derivative. The expected number of departures before $M$ is $F-O(p_M)$ by (5), (10) and (14). Moreover $F/\sqrt n\ll p_n$ by (3), (15) and $n\ge CB$. Adding the initial descent (26) proves (25) in its indicated range, with no height restriction at zero.

The mass at a live zero gap is $O(n^{-\alpha}p_n)$ by (20). At $y=0$, therefore,
$$
 p_n=\operatorname{erf}(j/\sqrt n)+\frac{2F}{\sqrt{\pi n}}
        +O((B/n+(\log n)^{-1/2})p_n).
$$
To combine the two leading terms use
$$
 F\ll 1+\sqrt B\,e^{-c j^2/B}.                              \tag{28}
$$
Indeed $F=h_{m_0}-j+O(1)$, and $h_{m_0}-j=2\mathbb E(-G_{m_0})_+$ by the signed martingale. The tail estimate from (22) for that signed martingale and integration prove (28).

The difference between the two leading terms together and $\operatorname{erf}(h/\sqrt n)$ is at most
$C(F/\sqrt n)\min(1,h^2/n)$
by integrating $1-e^{-v^2}$ from $j/\sqrt n$ to $h/\sqrt n$. When $h\le\sqrt n$ this divided by $p_n$ is $O(Fh/n)=O(n^{-1/2}+B/n)$ by (28). When $h>\sqrt n$ and $j\ge\sqrt n/2$, the same estimate follows from $F/\sqrt n\ll n^{-1/2}+\sqrt{B/n}e^{-c n/(4B)}$. The remaining case requires $B\gg n$ by (15), and the trivial bound suffices. As $p_n\asymp\operatorname{erf}(h/\sqrt n)$, this proves (24). $\square$

For $j=0$, (24) and (1) now prove (2) with an explicit additive error $O(B/n+(\log n)^{-1/2})$ in place of $o(1)$ in its numerator, using SP in place of the asymptotic from Leen. The correction is uniform through the same range as (24), though small relative error requires $B=o(n)$.
