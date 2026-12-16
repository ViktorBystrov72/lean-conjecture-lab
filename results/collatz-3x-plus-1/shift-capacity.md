# A deterministic polynomial-time estimate of the Collatz count metric

16 December 2026 · Research manuscript

Write $T(2x)=x,\ T(2x+1)=3x+2$, with $T(0)=0$, and let $u_n(x)$ count odd inputs before shortcut time $n$. For an integer $a\ge1$ put
$$
 g_N(a)=2^{-N}\sum_{0\le x<2^N}|u_N(x+a)-u_N(x)|,\qquad
 g(a)=\lim_{N\to\infty}g_N(a).
$$
We give a triangular recurrence on $O(N^2)$ sites for a deterministic number $C_N(a)$ satisfying
$$
 \boxed{\qquad c C_N(a)\le g_N(a)\le C C_N(a)\qquad(a\ge1,\ N\ge1). \qquad}
 \tag{1}
$$
Here and throughout $c,C>0$ denote absolute constants, not necessarily the same at each occurrence. The recurrence uses exact rational arithmetic with size polynomial in $N+\log(a+1)$. It also has polynomial-size Boolean circuits of polylogarithmic depth. No Collatz orbit is evaluated in it.

By [Prefix error](prefix-error.md) (PE) §5.4, taking $N=\lceil C_8\log_2(a+1)\rceil$ with a sufficiently large absolute $C_8$ gives $C_N(a)\asymp g(a)$. Thus the bit complexity of estimating $g(a)$ within absolute factors is polynomial in the bit length of $a$. For example it suffices for this use of PE to make $\sqrt a\,((1+\sqrt3)/(2\sqrt2))^N\le1$ and $N>v_2(a)$. For uniform $x$ in $[2^m,2^{m+1})$, PE (11) then gives absolute $\eta,c_*>0$ such that for all sufficiently large $m$, uniformly in $1\le a\le2^{\eta m}$,
$$
 \Pr\{x,x+a\to1,\ |d(x+a)-d(x)|\ge c_*\sqrt m\}
 \asymp C_N(a)/\sqrt m ,
 \tag{2}
$$
where $d$ counts odd inputs up to the first hit of 1. This estimates an average over starts. It gives no individual first-arrival algorithm.

The proof of (1) uses elementary probability and the finite block synchronization bound of [Synchronization](synchronization.md) (SY). Its two-sign steering argument builds on PE §3. The white observations are related to those in [Phase content](shift-content.md) (SC). The proof needs no triangle packing estimate and no hypothesis on convergence of integer trajectories. Formula (2) uses the additional inputs of PE. This manuscript has not been refereed or formally verified.

## 1. The recurrence and its dual

Use times $0\le t\le N$ and transverse positions $z\in\mathbb Z$. Write
$$
 p_t(z)=2^{-t}\binom{t}{(t+z)/2},
$$
with value zero unless $|z|\le t$ and $t+z$ is even. Call a reachable site $(t,z)$ white if
$$
 \left\|a\,3^{(t+z)/2}/2^t\right\|>1/8 ,
 \tag{3}
$$
where $\|\cdot\|$ denotes distance to the nearest integer. Let $W$ denote the set of all white sites. In particular there are none at time zero.

The universal kernel $K_n(v)$ is defined as follows. Take independent fair signs $\xi_1,\xi_2,\ldots$, put $S_i=\sum_{j\le i}\xi_j$, and form a second walk $Y_i=\sum_{j\le i} A_j\xi_j$. Take $A_1=1$ and let $A_j$ for $j\ge2$ be independent fair bits, independent of all signs. Put
$$
 K_n(v)=\Pr(S_n=v,\ Y_j\ne0\ \text{for all }1\le j\le n).
 \tag{4}
$$
In particular $K_0(v)={\bf1}_{v=0}$. The kernel includes the sign of the initial departure from zero.

For any set $E$ of reachable sites compute $q_t(z)=0$ off $E$, and on $E$ set, in increasing order of time,
$$
 q_t(z)=p_t(z)-\sum_{s<t}\sum_y q_s(y)K_{t-s}(z-y).
 \tag{5}
$$
Define $\mathcal C(E)=\sum_{t,z}q_t(z)$ and $C_N(a)=\mathcal C(W)$.

All these quantities have a direct finite probability interpretation. Run the sign walk from $S_0=0$. Whenever it is at a site of $E$ with no excursion in progress, initiate an excursion of the second walk as in (4), using the next sign for its forced first step and fresh independent selectors afterwards. During the excursion require no site tests. End it at the first return to zero. A new excursion can be initiated at the return time itself. Charge an initiation even at time $N$, allowing a further sign if needed. The probabilities of initiation are $q_t(z)$. Indeed either an earlier excursion is still in progress at $t$ or the site is available. The alternatives for the earlier start are disjoint. This proves (5), nonnegativity and
$$
 (Kq)_t(z):=\sum_{s\le t}\sum_y q_s(y)K_{t-s}(z-y)\le p_t(z)
 \quad\text{with equality on }E.
 \tag{6}
$$

There is a useful reverse inequality. For any starting site $(t,z)$ take fresh signs for the future walk from that site to time $N$. Scan this path backwards, initiating excursions on $E$ by the same rule, with fresh selectors. For a step from $i$ back to $i-1$ use the sign of the original forward increment at $i$ in the excursion sum. Set $\psi_t(z)$ equal to the probability of a reverse initiation at $t$. The scan includes the site at $t$ itself. Then $\psi$ is nonnegative, supported on $E$, and for **all** starting sites, even those unreachable from $(0,0)$,
$$
 (K^{\mathsf T}\psi)_t(z):=\sum_{s\ge t}\sum_y K_{s-t}(y-z)\psi_s(y)\le1
 \quad\text{with equality on }E.
 \tag{7}
$$
In fact, given the position $y$ at $s>t$, reverse initiation there depends only on subsequent signs and auxiliary choices. The signs between $t$ and $s$ conditioned on their sum are exchangeable, so the joint probability of the endpoint $y$ and survival back to $t$ for a newly started reverse excursion is $K_{s-t}(y-z)$. This proves (7) by the same disjointness argument. Equations (6) and (7) give
$$
 \mathcal C(E)=\langle p,\psi\rangle.
 \tag{8}
$$
Two consequences will be used repeatedly.

* If $f\ge0$ and $Kf\ge p$ on $E$, then $\mathcal C(E)\le\sum f$, by pairing with $\psi$. Sources $f$ may include unreachable positions at times $0,\ldots,N$.
* If $f\ge0$ is supported on $E$ and $Kf\le p$ everywhere, then $\sum f\le\mathcal C(E)$, again by pairing with $\psi$.

Thus $\mathcal C(E)$ is the minimum mass of a nonnegative source whose convolution dominates $p$ on $E$. We call it the capacity of $E$ for this kernel.

### 1.1. The kernel and the computation

For an independent simple symmetric walk $B$ we have the exact formula
$$
 K_n(v)=\frac{p_n(v)}{n}\,\mathbb E|v+B_n|\qquad(n\ge1).
 \tag{8a}
$$
Indeed temporarily take $A_1$ to be a fair independent bit as well. This halves the probability in (4), since survival requires $A_1=1$. In the modified model $B_n=\sum_{i\le n}(2A_i-1)\xi_i$ is independent of $S$ and $2Y_n=S_n+B_n$. Given the two totals, the selected increments $A_i\xi_i$ are exchangeable and take values in $\{-1,0,1\}$. Their probability of having all partial sums nonzero is $|Y_n|/n$ by cyclic rotation. To see the rotation count when the sum is $h>0$, extend the increments periodically in both directions, so the cumulative path rises by $h$ per period. The times starting strictly positive partial sums are exactly the last visits to each integer height, since upward steps cannot skip a level. There are $h$ such times per period. Reverse the signs for $h<0$, and for $h=0$ survival is impossible. This proves (8a).

Alternatively, to compute (4) propagate masses at states $(i,S_i,Y_i)$, deleting paths returning to zero at positive times. There are $O(N^3)$ states and at most four successors per state. Formula (5) takes $O(N^4)$ arithmetic operations by direct summation. All probabilities in (4) and (5) have dyadic denominators dividing $2^{2N}$ by their path interpretations. Products and intermediate sums use $O(N+\log(N+1))$ bits. The tests (3) are integer comparisons using modular powers. This proves the stated sequential complexity without simulating any random path.

For the circuit assertion, fix $N$ and the input bit length. The arrays $K,p$ and the powers of three can be built into the circuit in polynomial construction time. The tests (3) need only integer multiplications and bit tests. With $P_W$ the diagonal mask of $W$, (5) is $(I+B)q=P_Wp$ where $B=P_W(K-I)$ as a matrix on reachable sites. This $B$ strictly increases time, so $B^{N+1}=0$. The inverse is the product of $I+(-B)^{2^j}$ for $0\le j<\lceil\log_2(N+1)\rceil$. Compute the powers by squaring. In each path product the time differences sum to at most $N$, so the dyadic denominators still divide $2^{2N}$. A bound of $(O(N^2))^{O(N)}$ on the number of path terms suffices for polynomial bit lengths throughout. Binary addition and multiplication and balanced summation of polynomially many integers have polynomial size and polylogarithmic depth, for example by carry lookahead and summing shifted partial products. The $O(1+\log N)$ matrix stages preserve these bounds.

## 2. The actual excursions

Reveal the bits of $x$ from low to high and let $\mathcal F_t$ be the history through the first $t$ bits. Use enough fair bits for any longer horizon needed in the proof. Set
$$
 G_t=u_t(x+a)-u_t(x),\quad J_t=|G_t|,\quad S_t=2u_t(x)-t .
$$
Conditional on $\mathcal F_t$, the two positions are affine in the same remaining integer with odd coefficients equal to powers of three. Thus $\xi_{t+1}=S_{t+1}-S_t$ is a fair sign and the step type is predictable. On a step with opposite parities, called active, $G$ changes by $-\xi_{t+1}$. On any other step it stays fixed. A departure means an active step from $J_t=0$. Before the sign of that step is drawn its occurrence is already known. The conditional drift of $J_t$ equals its indicator. Consequently
$$
 D_t(z)=\Pr(S_t=z,\ \text{departure at }t),\quad 0\le t<N,
 \qquad \sum_{t,z}D_t(z)=g_N(a).
 \tag{9}
$$
Set $D_N(z)=0$.

The key comparison, proved in §3, holds given any history **just before the sign of a departure**. With $s$ the time of that departure and $n\ge1$, the conditional joint probability
$$
 \Pr\{ S_{s+n}-S_s=v,\ J_{s+i}>0\ (1\le i\le n)\mid\mathcal F_s\}
 \tag{10}
$$
is at most $C K_n(v)$ and, for all $n$ above an absolute constant, at least $c K_n(v)$. Uniformity includes the endpoints $v=\pm n$. Conditioning also on the initial sign would in general invalidate the lower bound.

For later use, (10) implies
$$
 \begin{split}
 \Pr(S_t=z,\ J_t>0)&\le C (KD)_t(z),\\
 (KD)_t(z)&\le C p_t(z).
 \end{split}
 \tag{11}
$$
Indeed the excursion containing a positive gap has a unique initiating departure. Sum (10) over those disjoint events. For the bounded ages where the lower comparison is not needed, including age zero, use $K_j\le p_j$, $D_{t-j}\le p_{t-j}$ and convolution of the ordinary walk masses. Each such age contributes at most $p_t(z)$.

### 2.1. Two properties of the selector

Starting from the departure, write $A_i$ for the indicator of an active step and renumber the signs from 1. Then $A_1=1$ and while the excursion survives the absolute gap is $|\sum_{j\le i}A_j\xi_j|$. We record properties holding for both this selector and that of (4). In temporary laws the conditional means of the signs can depend on their types and past history. Independent selector bits, when present, are kept fair and revealed before their corresponding signs.

First, if each sign at an inactive step has conditional probabilities at least $\epsilon>0$ for both outcomes, then at any positive gap $j$ the expected time through the next active step is at most $C_\epsilon w_j$, where
$$
 w_j=2+v_2(3^j-1),\qquad \sum_{j\le H}w_j\ll H .
 \tag{12}
$$
For the actual selector sort the positions by counts and write their fixed affine offsets as $X,Y$ in that order. The quantity $Y-3^j X$ is even exactly at an inactive step, when it changes to either its half or $(3(Y-3^j X)+1-3^j)/2$. Its binary valuation capped at $v_2(3^j-1)$ drops by one at each positive value below the cap and drops with probability at least $\epsilon$ at the cap. This includes a zero offset difference, taken to have infinite valuation. The valuation of $3^j-1$ is $1$ for odd $j$ and $2+v_2(j)$ for even $j$, giving the sum estimate. For (4) the mean waiting time is bounded absolutely.

Second, while active signs are fair, the conditional chance of at least one inactive step in each next triple of steps is bounded below by an absolute positive constant, with arbitrary inactive signs. For the actual selector this is PE §3.1. At an active step with even signed gap the two affine coefficients are equal modulo four. Exactly one choice for the next input bit makes the following step inactive. Indeed if the respective offsets $X,Y$ are even and odd and the coefficients are $U,V$, twice the two possible next differences are $X-3Y-1$ and $3X+3U+1-Y-V$, differing by $2$ modulo four. Interchange the positions for the other parity order. An active step at odd signed gap makes the next gap even. This proves the triple bound. For the independent selector it follows at once. When estimates beyond an exit are needed we continue the actual pair, or the independent selectors, without stopping. These properties are unchanged if all signs are negated.

## 3. A survival estimate with a prescribed sum of signs

In this section both selectors, with $A_1=1$, are treated together. Write
$$
 S_i=\sum_{j=1}^i \xi_j,\qquad Y_i=\sum_{j=1}^i A_j\xi_j,
 \qquad H_n=\{Y_i\ne0,\ 1\le i\le n\}.
$$
For all sufficiently large $n$ and all $v$ with $p_n(v)>0$ we prove
$$
 \Pr(H_n\mid S_n=v)\asymp n^{-1/2}+|v|/n.
 \tag{13}
$$
The constants are independent of the initial pair history. This proves both comparisons of (10) at large ages. For bounded positive ages the upper comparison follows since $K_n(v)\ge 2^{1-n}p_n(v)$ by taking all subsequent selectors zero.

### 3.1. Exit estimates and a bridge bound

Suppose the first sign has been fixed and orient $Y$ so it is then $1$. Until it reaches $0$ or an integer $L\ge2$, take each oriented active sign to be positive with probability $P$, write $Q=1-P,\ \rho=Q/P$, and assume both active probabilities and both inactive probabilities are at least $\epsilon>0$. The walk at active times has upper exit probability and expected visits to $j$ before exit given respectively by
$$
 \frac{1-\rho}{1-\rho^L},\qquad
 \frac{1-\rho^{L-j}}{P(1-\rho^L)}\quad (1\le j<L).
 \tag{14}
$$
At $\rho=1$ take the limits $1/L$ and $2(L-j)/L$. These formulas follow from the two-point difference equation or by substituting in the occupation recurrence. The visits are bounded by $1/P$. By (12) the actual time through the exit has mean $O_\epsilon(L)$, including the initial step. The upper exit probability is $O_\epsilon(|2P-1|+1/L)$ and at least $2P-1$ if $P\ge1/2$. For the upper bound when $P>1/2$, use $1-\rho^L\gg\min(1,L(1-\rho))$. When $P\le1/2$ use monotonicity in $P$. In particular for fair signs, choosing $L\asymp\sqrt n$ and using Markov's inequality for the exit time gives
$$
 \Pr(H_n)\ll n^{-1/2}.
 \tag{15}
$$

We will also use a bound valid for any predictable selector on a bridge of $m$ signs with prescribed sum $m b$. In this case
$$
 \mathbb E\max_{k\le m}\left|\sum_{i=1}^k A_i(\xi_i-b)\right|\le C_0\sqrt m .
 \tag{16}
$$
The unrevealed bridge signs are exchangeable. If $U_i=\sum_{j\le i}(\xi_j-b)$, the conditional mean of $\xi_i-b$ given the past is $-U_{i-1}/(m-i+1)$. The martingale part after selection has expected maximum $O(\sqrt m)$ by the $L^2$ maximal inequality. The sum of the expected absolute drifts is at most $\sum_{i=1}^m \mathbb E|U_{i-1}|/(m-i+1)\ll\sqrt m$ since sampling without replacement gives
$$
 \mathbb E U_{i-1}^2=(i-1)(m-i+1)(1-b^2)/(m-1)
$$
for $m>1$. The case $m=1$ is immediate. Additional fresh selector randomness is independent of this bridge.

### 3.2. The upper bound

Negate the signs if necessary and put $b=v/n\ge0$. When $b>1/2$ the upper bound is immediate. Otherwise replace the signs by independent signs of mean $b$. This does not change their law given the total. On the first $\lfloor n/2\rfloor$ steps the bridge law has density $O(1)$ relative to this tilted law. Indeed the maximum remaining sum probability is $O(n^{-1/2})$ and the probability of the required full sum under the tilt is $\gg n^{-1/2}$ by Stirling's formula. This argument also covers independent selector bits. Under the tilted law, conditional on either first sign, the oriented active drift is $b$ or $-b$. Apply (14) with $L=\lceil\sqrt n\rceil$. Survival through the first half requires either the upper exit or delay of the exit to the end of that half. Their total probability is $O(b+n^{-1/2})$, as required.

### 3.3. The lower bound away from the central range

Again take $b=v/n\ge0$. First fix a small absolute $\delta>0$ so that $\sum_{l\ge1}(2\delta^{1/3})^l<1/6$. For $b\ge1-2\delta$ the full bridge has at most $\delta n$ negative signs. Except for probability less than $1/6$, every suffix has fewer than a third negative signs. Indeed any specified $k$ of its sites are all negative with probability at most $\delta^k$, and we sum the union bound over suffix lengths.

Stop before the first sign for which the remaining negative proportion is at least a third. Until that stop the chance of a positive sign is at least $2/3$. The first sign is positive with probability at least $2/3$ and, starting at one, the chance of hitting zero before the stop and horizon is at most $1/2$, by the supermartingale $2^{-Y}$ stopped on exit. The same calculation is valid at inactive steps where $Y$ is unchanged. Subtracting the probability of an exceptional suffix gives $\Pr(H_n\mid S_n=v)\ge1/6$. This includes both extreme endpoints by sign reversal.

Next consider $B_0/\sqrt n\le b\le1-2\delta$ for a large fixed $B_0$ to be chosen. Work under independent signs of mean $b$ and require a positive first sign. Stop at time $\tau$ of exit from $(0,L)$ after that sign, where $L=\lceil A\sqrt n\rceil$ with $A>4C_0$ fixed. By (14) upper exit has probability at least $b$ given the first sign, and $\mathbb E\tau\ll_\delta L$. Also $\mathbb E|S_\tau-b\tau|^2\ll_\delta L$ under this initial condition, by the stopped martingale of the subsequent signs. Thus for $B_0$ sufficiently large, including the cost of the first sign,
$$
 \Pr_{\rm tilt}\{Y_\tau=L,\ \tau\le n/2,\ |S_\tau-b\tau|\le\sqrt n\}\ge b/4.
 \tag{17}
$$
Indeed the two losses given the initial sign are $O_\delta(L/n)$.

At any such history the remaining sum required is within $\sqrt n$ of its tilted mean and has the correct parity. Its tilted probability is $\gg_\delta n^{-1/2}$ for large $n$ by Stirling's formula. Conditional on this remaining sum the bridge mean is nonnegative since $b\ge B_0/\sqrt n$ and at least half the steps remain. By (16) the probability of hitting zero is at most $C_0\sqrt n/L<1/4$, as the selected mean increments are nonnegative. Thus the joint tilted probability of survival and the endpoint is $\gg_\delta b/\sqrt n$. Divide by the tilted endpoint probability $O_\delta(n^{-1/2})$ to obtain (13) here.

### 3.4. The central lower bound

Now $|v|\le B_0\sqrt n$. We first arrange that the selected sum is large and positive while the total sum is close to $v$. We then expose the last quarter of the bridge. Constants below are fixed before $n$ grows.

Start with fair signs and require a positive first sign. Take $L_0=\lfloor\lambda\sqrt n\rfloor$ with small fixed $\lambda>0$. Stop as in (14) at $0$ or $L_0$. With probability $\gg n^{-1/2}$ the upper exit occurs by time $n/8$ and $|S|\le\sqrt n$ there. Indeed the conditional upper exit probability is $1/L_0$, the mean duration is $O(L_0)$ and the stopped second moment of $S$ is $O(L_0)$. Thus the two losses are $O(L_0/n)$, small relative to $1/L_0$ for small $\lambda$.

Condition on any retained history. Write $n_1=\lfloor n/2\rfloor,\ n_2=\lfloor3n/4\rfloor$. Fix a large absolute $M$ so that over all remaining steps through $n_2$, the two martingales formed by subtracting the predictable drifts from $Y$ and $S$ have maxima in absolute value at most $M\sqrt n$ except for total probability at most $1/10$, by the maximal inequality. This holds for all the temporary sign laws used next, with the martingales started at the retained history. Choose $A>8(M+C_0+1)$, and then choose $D_1$ sufficiently large.

Until $n_1$ or the first hit of $0$ or $L=\lceil A\sqrt n\rceil$, give active signs mean $D_1/\sqrt n$, leaving inactive signs fair. Afterwards all active signs are fair. With probability at least $9/10$ the upper target is hit by $n_1$ without hitting zero first. In fact, extending this phase until exit, the lower exit probability is at most $\exp(-2D_1 L_0/\sqrt n)$ by the biased walk formula. The expected number of visits to any level before exit is at most $\sqrt n/D_1$, since a walk with positive drift $D_1/\sqrt n$ on the whole line has that expected number of visits when started at the level. This follows by computing its return probability $1-D_1/\sqrt n$. By (12) the expected time to exit is $O(L\sqrt n/D_1)$. Markov's inequality gives the required probability by taking $D_1$ sufficiently large.

Inactive signs remain fair until $n_1$. At $n_1$ choose their subsequent drift to be $D_2/\sqrt n$ or $-D_2/\sqrt n$ towards $v$, until $S$ hits $v$, and zero thereafter. If already there use zero. Choose the constant $D_2$ sufficiently large in terms of $B_0,D_1,M$. With probability $1-O(e^{-cn})$ there are at least $c_1n$ inactive signs in this last phase through $n_2$ for an absolute $c_1>0$. This follows by applying the bounded-difference martingale inequality to indicators for successive disjoint triples using §2.1. On the event of the two martingale bounds, $|S_{n_1}-v|\le(1+D_1+M+B_0)\sqrt n$. Hence if there were no hit, the signed drift would exceed this distance plus $2M\sqrt n$, a contradiction. The walk cannot jump over the target. After the hit the drift of $S$ vanishes. After the earlier upper hit the drift of $Y$ vanishes. Thus with probability bounded below by an absolute positive constant under the temporary law we have
$$
 H_{n_2},\qquad Y_{n_2}\ge (A-2M)\sqrt n,\qquad |S_{n_2}-v|\le 2M\sqrt n .
 \tag{18}
$$
In particular $Y$ remained positive after the upper hit on these bounds.

The likelihood ratio relative to fair signs through $n_2$, starting at the retained history, is a product of factors $1+\theta_i\xi_i$ with predictable $|\theta_i|\le\max(D_1,D_2)/\sqrt n$. The conditional second moment of the product is at most $\exp(\max(D_1,D_2)^2)$ by iteration. Cauchy–Schwarz transfers (18) to a uniform positive conditional probability under fair signs. Crucially this transfer is made after the initial event of probability $\gg n^{-1/2}$.

On (18) the remaining fair sum has probability $\gg_M n^{-1/2}$ of equaling $v-S_{n_2}$. On this final bridge even the total adverse drift of selected signs is at most $2M\sqrt n$. By (16) and the choice of $A$, survival has conditional probability at least $1/2$. Thus the fair joint probability of survival and the endpoint is $\gg n^{-1}$. Since $p_n(v)\ll n^{-1/2}$, this proves the remaining lower bound in (13) and completes the proof of (10).

## 4. Additive corrections and the lower inequality in (1)

For either branch put
$$
 Z_t(y)=T^t y-3^{u_t(y)}2^{-t}y,\qquad
 \Delta_t=Z_t(x+a)-Z_t(x),\qquad
 B_t=a3^{u_t(x)}2^{-t}.
$$
At equal counts $J_t=0$ the position difference is the known integer
$$
 T^t(x+a)-T^t x=B_t+\Delta_t .
 \tag{19}
$$
We prove the uniform estimate
$$
 \sum_{t=0}^N\mathbb E[{\bf1}_{J_t=0}\sqrt{|\Delta_t|}]\ll g_N(a).
 \tag{20}
$$

At each time order the corrections by their branch counts, breaking ties arbitrarily, and set $V_t=3^{-J_t} Z_{\rm hi}-Z_{\rm lo}$. At $J_t>0$ the counts cannot strictly reverse in one step. Let $b$ be the next parity of the low-count branch and $b'$ that of the high-count branch. The update $Z\mapsto3^bZ/2+b/2$ gives, up to sign at a tie,
$$
 V_{t+1}=\tfrac12 3^b V_t+\tfrac12(b'3^{-J_{t+1}}-b).
$$
At zero gap with equal parities there is no additive term. On departure, putting the even branch first for this computation gives $|V_{t+1}|\le |V_t|/2+1/6$. Thus with $\vartheta=(1+\sqrt3)/(2\sqrt2)<1$,
$$
 \mathbb E(\sqrt{|V_{t+1}|}\mid\mathcal F_t)
 \le\vartheta\sqrt{|V_t|}+{\bf1}_{\{J_t>0\ \mathrm{or\ departure}\}} .
$$
Choose $\vartheta<w<1$. Using $w^{J_{t+1}}\le w^{J_t-1}$ pointwise before taking the conditional expectation gives a contraction with factor $\vartheta/w$ for $w^{J_t}\sqrt{|V_t|}$.

If $M_j$ denotes the expected number of active steps from $J=j$ before $N$, counting crossings between adjacent levels gives
$$
 2M_0-M_1=2\Pr(J_N>0),\qquad
 M_j-M_{j+1}=2\Pr(J_N>j)\quad (j\ge1).
$$
In particular $M_j\le2M_0=2g_N(a)$ for positive $j$. The expected number of entrances to $j>0$ by $N$ equals $M_j+\Pr(J_N=j)$. At each entrance use (12), extending the signs if necessary. Since $\Pr(J_N>0)\le g_N(a)$, the sum of the expected weighted error terms is bounded by a constant times
$$
 g_N(a)+\sum_{j\ge1} w^j w_j (M_j+\Pr(J_N=j))\ll_w g_N(a).
$$
Summing the contraction from $V_0=0$ proves (20).

Let $f_t(z)={\bf1}_{(t,z)\in W}\Pr(J_t=0,S_t=z)$. By (19), a white point with $J_t=0$ has $|\Delta_t|>1/8$, so $\sum f\ll g_N(a)$ by (20). For the remaining part of the mass at white sites use the first inequality of (11). Thus on $W$,
$$
 p\le f+C KD\le K(f+CD).
$$
The first consequence of (8) and (9) imply $C_N(a)\ll g_N(a)$. This includes observations at time $N$.

## 5. Most departures occur near a white observation

We show there is an absolute integer $H$ such that the expected number of departures at $t<N$ with
$$
 (s,S_s)\in W\quad\text{for some }\max(0,t-H)\le s\le t+1
 \tag{21}
$$
is at least $g_N(a)/2$. Dependence on the sign at $t+1$ in this pathwise condition will be removed in §6.

### 5.1. A comparison on a run without white observations

Fix a large constant $K_0$. At any departure $s$ with $|\Delta_s|\le K_0$ and $(s,S_s)\notin W$, compare the actual second position $T^s(x+a)$ with
$$
 Y^*=T^s x+m_s,\qquad m_s=\text{the nearest integer to }B_s .
$$
The difference is fixed given $\mathcal F_s$ and bounded by $K_0+1$ by (19). The lower of the two positions is conditionally uniform modulo $2^h$ for any needed $h$, by its odd affine coefficient of the remaining digits. By SY (1) applied to a block of bounded length there is a fixed $h\ge1$ such that with conditional probability at least $7/8$ their positions and additional odd counts agree after $h$ further steps. For this comparison extend the fair input as needed.

On any run $s,\ldots,t+1$ without white observations write $m_i$ for the nearest integer to $B_i$. If $b_i$ is the next parity of the first branch, then $2B_{i+1}=3^{b_i}B_i$, so
$$
 |3^{b_i}m_i-2m_{i+1}|\le 3/8+2/8<1.
$$
This integer difference vanishes. Hence $m_i$ is even at each step in the run through $t$, and the virtual position begun at $Y^*$ follows exactly the first branch's parities with position $T^i x+m_i$. If the comparison succeeds at $s+h$, no departure can occur at $t\ge s+h$ while the run extends through $t+1$. The probability bound on the comparison is imposed before any condition on the future run.

### 5.2. Long gaps between departures

Write $t_1<t_2<\cdots$ for the actual departure times before $N$. If there is a first one, $t_1=v_2(a)$ and $(t_1+1,S_{t_1+1})$ is white, since the phase there is a half-integer.

For two consecutive departures $s<t$ with $t-s>R$, consider the first zero gap time $j>s$. It exists by $t$. A return taking more than $R/2$ steps has conditional probability $O(R^{-1/2})$ at $s$ by (15). Otherwise $m=t-j>R/2$ is the waiting time at the zero gap. At any such return the signed position difference $D'$ is known. If $D'=0$ there are no further departures. Otherwise the next departure is exactly $j+v_2(D')$, since each intervening common parity multiplies $D'$ by an odd number and divides by two. Thus $m$ is known at $j$ whenever a later departure exists.

Discard returns with $|\Delta_j|>K_1$ for a second large constant $K_1$. Their expected number is $O(K_1^{-1/2})g_N(a)$ by (20). For the other returns the correction difference during the common wait obeys
$$
 \Delta_t=\Delta_j 3^U 2^{-m},\qquad
 U\sim\operatorname{Bin}(m,1/2)\quad\text{conditional on }\mathcal F_j .
$$
The event that $m>R/2$ is determined at this conditioning time, and so is $t<N$. Therefore the conditional probability that $|\Delta_t|\ge1/4$ is at most $2\sqrt{K_1}\,\vartheta^{R/2}$. If $|\Delta_t|<1/4$, the integer in (19) is odd at departure. Multiplying $B_t$ by either $1/2$ or $3/2$ gives distance greater than $1/8$ from the integers. Thus $(t+1,S_{t+1})$ is white.

The number of returns used here is at most the number of departures. By conditioning at each departure or return, the expected number of consecutive pairs $s<t$ with $t-s>R$ and no white observation at $t+1$ is at most
$$
 C\left(R^{-1/2}+K_1^{-1/2}+\sqrt{K_1}\,\vartheta^{R/2}\right)g_N(a).
 \tag{22}
$$

### 5.3. Assembling the observations

Set $H=hR$ with $R$ a large integer. For a departure $t_i$ failing (21), inspect the last $\min(h,i-1)$ gaps between successive departures up to $t_i$. If one exceeds $R$, take the most recent such gap, ending at $t_j$. Then $t_j+1$ lies in the window (21) for $t_i$. Hence this gap is counted in (22), and the same gap can be used at most $h$ times.

Otherwise these gaps all have length at most $R$. If $i\le h$ this contradicts the white point at $t_1+1$. If $i>h$, take $s=t_{i-h}$. There are no white observations from $s$ through $t_i+1$, and $t_i\ge s+h$. Therefore either $|\Delta_s|>K_0$ or the comparison of §5.1 failed. Each such $s$ is used at most once. Their expected number is at most $(C K_0^{-1/2}+1/8)g_N(a)$ by (20) and the conditional comparison bound.

First take $K_0$ large enough to make the last coefficient at most $1/4$ and fix $h$ accordingly. Then take $K_1$ large enough and finally $R$ large enough so that $h$ times the coefficient of (22) is at most $1/4$. This proves the claim about (21).

## 6. Thickening the set and the upper inequality in (1)

Let $E$ consist of the reachable sites $(t,z)$ with $0\le t<N$, $|z|\le t/2$, satisfying at least one of the following deterministic conditions.

* A site $(t-j,y)\in W$ can reach $(t,z)$ by $j$ signs for some $0\le j\le H$.
* At least one of $(t+1,z-1)$ and $(t+1,z+1)$ belongs to $W$.

Every departure in (21) lies at a site in $E$ unless $|S_t|>t/2$. The sum of the latter probabilities over all $t$ is bounded absolutely by the binomial tail estimate. Thus
$$
 \tfrac12 g_N(a)\le O(1)+\sum_{(t,z)\in E}D_t(z)
 \le O(1)+C\mathcal C(E).
 \tag{23}
$$
The second inequality follows from the second part of (11) and the second consequence of (8), applied to the deterministic restriction $D{\bf1}_E/C$. We have not conditioned the departure law on its next sign.

It remains to prove $\mathcal C(E)\ll_H\mathcal C(W)$. For every $m\ge0$ and reachable $v$, (13) for the independent selector and positivity at bounded ages give
$$
 K_m(v)\asymp p_m(v)\left((1+m)^{-1/2}+|v|/(1+m)\right).
 \tag{24}
$$
If $0\le j\le H$ and $b$ is the sum of $j$ signs, then
$$
 K_{m+j}(v+b)\gg_H K_m(v).
 \tag{25}
$$
Indeed $p_{m+j}(v+b)\ge2^{-j}p_m(v)$, and the factor in parentheses in (24) decreases at most by a constant depending on $H$, using $|v|\le|v+b|+H$.

Use $q$ for the solution at $W$. In the first case defining $E$, (25) and (6) give
$$
 (Kq)_t(z)\gg_H (Kq)_{t-j}(y)=p_{t-j}(y)\gg_H p_t(z).
$$
The last comparison holds because $|z|\le t/2$. Given $S_t=z$, any specified final $j$ signs leading from $y$ to $z$ have probability bounded below in terms of $H$ for $t\ge8H$, by sampling without replacement. For the bounded remaining $t$ use positivity at reachable sites.

For the second case, shift every source of $q$ at $(s,y)$ to $(s-1,y-b)$ for $b=1$ or $-1$, separately for the two choices. There are no time-zero sources of $q$ because $W$ has no time-zero site. Denote the two translated sources by $q^{(b)}$. Some translated sites may be unreachable, which is allowed in (7). At any site with $(t+1,z+b)\in W$ we have
$$
 (K q^{(b)})_t(z)=(Kq)_{t+1}(z+b)=p_{t+1}(z+b)\ge p_t(z)/2.
$$
Thus a constant multiple of $q+q^{(1)}+q^{(-1)}$ covers $p$ on $E$. The first consequence of (8) proves the desired capacity estimate.

Finally if $N\le v_2(a)$ the two parity words agree throughout and $W$ is empty. Otherwise $C_N(a)\ge1$ since the whole reachable row at $v_2(a)+1$ is white and all previous rows are empty. Absorb the bounded term of (23) in this case. This proves (1). $\square$

The comparison uses absolute constants, which may be very large. The recurrence computes its own rational value exactly. Equality with $g_N(a)$, sharp asymptotic constants and a uniform lower bound $g(a)\gg\sqrt{\log(a+1)}$ are not asserted.
