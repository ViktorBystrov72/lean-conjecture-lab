# Sharp one-guess error for the first Collatz clocks from leading bits

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$. Write $u_j(x)$ for the number of odd inputs in the first $j$ shortcuts. On a successful input $x$ denote the first hit of 1 by $t$, the odd count by $d=u_t(x)$, and the ordinary time by $D=t+d$. Take any label
$$
 L=(t,d),\quad d,\quad t,\quad\text{or}\quad D .
$$
Use a uniform input in the binary octave $[2^N,2^{N+1})$. The observation is $P=\lfloor x/2^r\rfloor$, leaving $r$ low bits hidden. Define the one-guess risk
$$
 R_{N,r}(L)=\inf_g\Pr\{g(P)\ne L(x)\mid x\to1\}.
$$
The infimum allows independent randomness and unlimited preprocessing.

**Theorem.** For all sufficiently large $N$ and all $1\le r\le N$,
$$
 \boxed{\displaystyle R_{N,r}(L)\asymp\sqrt{r/N}.}
 \tag{1}
$$
At $r=0$ the risk is zero. The upper bound is attained up to constants by taking the label of $2^rP+1$, allowing a failure symbol for a proxy that does not reach 1. This statement concerns information, with no computation bound for a nonterminating proxy.

**Dependencies.** Use the elementary rows in §2 of [Leading bits](leading-bits.md), abbreviated LB, and [synchronization.md](synchronization.md), abbreviated SY. For the lower bound we need a positive fraction of successful inputs with central counts. Section 2.1 below derives this from [Parallel clocks](carry-graph.md), CG §8, and [Record cuts](record-cuts.md), RC (20), so the only specialized published analytic input needed is Tao's Proposition 1.14 through those scalar arguments. No local limit law or mixed-modulus comparison is needed. The new proof is on paper without external review or a new formal verification.

A discrepancy of finite labels at a deadline need not imply a discrepancy of first-arrival labels. A further difficulty is that the two continuations might not both reach 1. We handle this by comparing a finite family of continuations via its largest multiplier and finding two members with a positive chance of simultaneous success. The argument requires only a positive lower bound for the successful fraction.

## 1. Two completions of a prefix

Take
$$
 x=2^r h+b,\quad x'=2^r h+b',
$$
where $h$ is uniform on $[2^{N-r},2^{N+1-r})$ and $b,b'$ are independent uniform low residues, independent of $h$. All probabilities before explicit conditioning are for this experiment. We will prove
$$
 \Pr\{x,x'\to1,\ |d(x)-d(x')|\ge2\}\gg\sqrt{r/N}
 \tag{2}
$$
for $1\le r\le\eta N$ with some fixed small $\eta>0$. The first-arrival identity in LB (11) gives
$$
 N\le t-\gamma d<N+2,\qquad N\le D-(1+\gamma)d<N+2,\qquad
 \gamma=\log_2 3,\quad\lambda=2-\gamma.
$$
Thus (2) implies disagreement for every indicated label. The two guesses are identical if the independent prediction randomness is shared. At least one is then incorrect on the event in (2). Hence $R_{N,r}(L)$ is at least half the probability there. The infimum risk is nondecreasing in $r$, so this suffices for (1) at every $r$ by the upper bound LB (2) and the positive successful fraction in (2a) below.

Write $\ell_l(a,y)=(a+u_l(y),T^l y)$. Agreement of these finite labels persists. Agreement at global time $N$ implies agreement of the eventual first clocks when neither path can reach 1 before $N$. This also handles nonarrival.

We will also use the proof with two prescribed offsets. In (2) take $k=r,\ x_0=2^k h,\ x_1=x,\ x_2=x'$. More generally take $x_i=2^k h+b_i$, $i=1,2$, with fixed $0\le b_i<2^{k+1}$, allowing a carry, and with $h$ uniform in $[2^{N-k},2^{N+1-k})$. For the two random completions use $H_0=0$. For fixed offsets use $H_0=u_k(b_1)+u_k(b_2)-k$, so $|H_0|\le k$. Denote by $\mathcal F_l$ the offsets and the $l-k$ low bits of $h$ through time $l\ge k$. This information fixes each branch's first $l$ parities.

## 2. A common row with an earlier conditioning time

### 2.1. Central successful inputs on each real octave

We only need LB (8) without the unit requirement. It has a proof from the scalar estimates alone. By CG §8 the basin of 1 has positive lower natural density, say at least $2c_0'>0$. Thus there are $\gg Y$ successful integers in $[c_0'Y,Y]$ for large $Y$. By RC (20) all but an arbitrarily small fixed fraction of $[1,Y]$ that are successful and lie in this interval have
$$
 d=\log_2 Y/\lambda+O(\sqrt{\log_2 Y}).
$$
Indeed at a first hit, $t=n/(1-\gamma/2)+O_{\mathbb P}(\sqrt n)$, $2d-t=O_{\mathbb P}(\sqrt n)$ outside a set small relative to all starts, and $n=\log_2 Y+O(1)$ on this interval. Multiply each retained start by the least nonnegative power of two placing it in $[Y,2Y)$. These multiplications preserve $d$, and the number of possible powers is bounded. We have therefore proved
$$
 \#\{y\in[Y,2Y):y\to1,\ |d(y)-\log_2Y/\lambda|\le C_0\sqrt{\log_2Y}\}
 \ge c_0Y
 \tag{2a}
$$
for absolute $c_0,C_0>0$. No information about the fraction of nonarrivals beyond this supply is needed.

### 2.2. Choosing two branches conditionally on fewer digits

Put $\sigma=1-\gamma/2$. Choose $0<\theta<\sigma/2$ and
$$
 s=\lfloor\kappa N\rfloor,\qquad q=\lfloor\theta\kappa N\rfloor
$$
with a sufficiently small fixed $\kappa>0$, and require $k\le q/16$. Choose $J>2/c_0$ and constants $1\le A_1<\cdots<A_J$. For $l=q,s$ set
$$
 a_i(l)=\left\lfloor(l+H_0)/2+A_i\sqrt N\right\rfloor,\qquad a_i=a_i(s).
$$
These integers lie in $[0,l]$ at their respective times for large $N$. Define
$$
 Y_i=3^{a_i}2^{N-s},\qquad
 m_i=\lfloor3^{a_i}x_0/2^s\rfloor
     =\left\lfloor m_J/3^{a_J-a_i}\right\rfloor .
 \tag{3}
$$
The event $E_i$ is that $m_i$ reaches 1 and its total odd count with initial count $a_i$ belongs to
$$
 I_i=\left[\frac{N-s+2a_i}{\lambda}-2C_0\sqrt N,\,
           \frac{N-s+2a_i}{\lambda}+2C_0\sqrt N\right].
 \tag{4}
$$
Choose the successive $A_i$'s sufficiently far apart for these intervals to have mutual distance at least $c_8\sqrt N$ with some fixed $c_8>0$. The common centering by $H_0$ preserves separations up to bounded rounding errors. We claim there exists a pair $i<j$, chosen using just $N,H_0$, such that
$$
 \Pr(E_i\cap E_j\mid\mathcal F_q)\ge c_1,\qquad
 c_1=1/(2\binom J2).
 \tag{5}
$$

First take $y$ uniform on the integers in $[Y_J,2Y_J)$. Then $\lfloor y/3^{a_J-a_i}\rfloor$ is exactly uniform on $[Y_i,2Y_i)$ by constant fiber cardinalities. Apply (2a), since $a_i+\log_2 Y_i/\lambda=(N-s+2a_i)/\lambda$ and $\log_2 Y_i\le2N$. Each corresponding event has probability at least $c_0$. Their expected number exceeds two. Since $\binom{h}{2}\ge h-1$, some pair has intersection probability at least $1/\binom J2$.

Conditional on $\mathcal F_q$, write $x_0=2^q H+b$, $0\le b<2^q$, where $H$ is uniform on the integers in $[2^{N-q},2^{N+1-q})$. Put $\Delta=3^{a_J}2^{q-s}$. Uniformly in the allowed shifts
$$
 \log_2\Delta\le-\sigma s+(1+\gamma/32)q+O(\sqrt N)\le-cs
$$
for large $N$ with some $c>0$. For each integer $Y_J\le y<2Y_J$ there are $\Delta^{-1}+O(1)$ choices of $H$ with $m_J=\lfloor\Delta(H+b/2^q)\rfloor=y$. Indeed $H$ must belong to a half-open interval of length $\Delta^{-1}$, and $b/2^q<1$ introduces no external integers at the endpoints of the full range. As $2^{N-q}\Delta=Y_J$,
$$
 \Pr(m_J=y\mid\mathcal F_q)=(1+O(\Delta))/Y_J.
 \tag{6}
$$
The relative estimate holds for every subset of that octave. Applied to the selected joint event this proves (5). The distinction between conditioning at $q$ and comparing at $s$ is essential.

## 3. Reaching two prescribed count intervals

For each $i<j$ as above and each fixed $0<\epsilon<1$, on taking $\kappa>0$ sufficiently small and then $\eta>0$ sufficiently small, we have
$$
 \Pr\{|u_q(x_1)-a_i(q)|\le\epsilon\sqrt N,\quad
       |u_q(x_2)-a_j(q)|\le\epsilon\sqrt N\}
 \gg\sqrt{r/N}\qquad(1\le r\le\eta N).
 \tag{7}
$$
For fixed offsets as in §1, assume $1\le j_0=|u_k(b_2)-u_k(b_1)|\le L_0/2$, where $L_0=\lfloor\rho\sqrt q\rfloor$ for the small constant $\rho>0$ in §3.2. In that case the same event, after ordering the branches by initial count at $k$, has probability $\gg j_0/\sqrt N$ provided $k\le\eta N$. The constants can be chosen for all the finitely many pairs at once.

### 3.1. The two possible types of step

At time $l\ge k$ put
$$
 G_l=u_l(x_2)-u_l(x_1),\qquad H_l=u_l(x_1)+u_l(x_2)-l.
$$
Here $G_l$ is signed. Given $\mathcal F_l$, the next values to be processed have the form
$$
 X+3^a z,\qquad Y+3^{a'}z,\qquad a=u_l(x_1),\quad a'=u_l(x_2),
$$
with the same remaining high digits $z$. Here $X,Y$ absorb any fixed carries from the offsets. The low bit of $z$ is fair while $l<N$. If $X,Y$ have different parity the step is active and $G$ moves by a fair sign while $H$ stays fixed. If their parities are equal the step is inactive and $H$ moves by a fair sign while $G$ stays fixed. The type is known before the sign is drawn.

At a positive gap $g=a'-a$ the expected number of steps up to and including the next active move is at most
$$
 2+\delta_g,\qquad \delta_g=v_2(3^g-1),\qquad
 \sum_{g\le L}\delta_g\ll L ,
 \tag{8}
$$
as long as inactive signs are fair. This is the waiting argument in SY. Indeed the step is inactive exactly when $Y-3^gX$ is even. During an inactive step that difference becomes one of
$(Y-3^gX)/2,\ (3(Y-3^gX)+1-3^g)/2$.
The binary valuation capped at $\delta_g$ drops by one below the cap and drops with probability $1/2$ at the cap, with infinite valuation allowed at zero. Also $\delta_g=1$ for odd $g$ and $2+v_2(g)$ for even $g$, proving the sum bound.

We also need a bound in the other direction. If active signs are fair, then in every three consecutive steps the conditional probability of at least one inactive step, given the past before those three steps, is at least $1/2$. Indeed, from an active step at an even signed gap, exactly one of the two children is inactive. To check this put $A=3^a,\ B=3^{a'}$, so $A\equiv B\bmod4$. If $X$ is even and $Y$ is odd, twice the two possible differences of the next offsets, first branch minus second, are
$$
 X-3Y-1,\qquad 3X+3A+1-Y-B.
$$
Their difference is $2\bmod4$ since $X+Y$ is odd and $3A-B\equiv2\bmod4$. Interchange the branches in the opposite parity case. An active step at an odd gap produces an even gap. These facts prove the three-step assertion for either sign of $G$.

### 3.2. Building an initial positive gap

For two random completions, $k=r$ and there is a positive absolute probability that
$$
 c\sqrt r\le G_r=j_0\le C\sqrt r,\qquad |H_r|\le C\sqrt r .
 \tag{9}
$$
The two low count variables are independent $\operatorname{Bin}(r,1/2)$. Use their second and fourth moments as in LB §2.2, symmetry and a sufficiently large $C$.

Fix residues satisfying (9). For prescribed offsets, reorder if needed so the gap at $k$ is positive and start directly with that gap, using $k$ in place of $r$ and centering the sum process by subtracting $H_0$. Put $L_0=\lfloor\rho\sqrt q\rfloor$ for a small absolute $\rho>0$. By taking $\eta$ small we may assume $r\le q/16,\ j_0\le L_0/2$. Stop at gap 0 or $L_0$. In the embedded chain of active steps this is a simple symmetric walk. The probability of hitting $L_0$ first is $j_0/L_0$. The expected visits to each $g\in(0,L_0)$ before stopping are
$$
 2\min(j_0,g)(L_0-\max(j_0,g))/L_0\le2j_0 ,
$$
as follows from the one-dimensional difference equation with zero boundary. By (8) the mean number $\tau$ of actual steps until stopping is at most $C_2 j_0 L_0$. For this estimate one can supply an infinite stream of fair digits and retain only events decided by time $q$. The centered sum $H_l-H_r$ is a martingale with conditional squared increments at most one. Stopping first at bounded times and using Fatou gives
$$
 \mathbb E(H_{r+\tau}-H_r)^2\le\mathbb E\tau .
$$
Markov's inequality, first choosing $\rho$ small and then $C_3$ large, shows that with probability at least $j_0/(2L_0)$ the gap reaches $L_0$ by time $\lfloor q/4\rfloor$ and $|H-H_0|\le C_3\sqrt q$ at that time of hitting. Indeed the costs for $\tau>q/8$ and $|H_{r+\tau}-H_r|>C' L_0$ are at most $8C_2(L_0^2/q)j_0/L_0$ and $(C_2/(C')^2)j_0/L_0$.

### 3.3. From the initial gap to the prescribed counts

Condition on any history retained in §3.2 up to this hitting time. Write
$$
 G^*=a_j(q)-a_i(q),\qquad H^*=a_i(q)+a_j(q)-q-H_0 .
$$
Both targets lie between $c_4\sqrt N$ and $C_4\sqrt N$ for suitable positive constants, and $G^*>L_0$ for small $\kappa$. Reduce $\epsilon$ if necessary to be less than $c_4/4$. In this paragraph the letter $H$ in the walk estimates means the centered process $H_l-H_0$, while $H_q$ in the final count identities denotes the original sum. We construct a temporary probability law on the remaining signs through step $q$.

Until time $\lfloor q/2\rfloor$ or until the gap reaches 0 or $G^*$, give active signs mean $b=D_1 G^*/q>0$, keeping inactive signs fair. After this phase keep all active signs fair. For fixed $D_1,\kappa$, $b<1/2$ for sufficiently large $N$. In the active walk the probability of reaching 0 before $G^*$ is at most
$$
 ((1-b)/(1+b))^{L_0}\le e^{-2bL_0}.
$$
Before either exit the expected visits to any positive level are at most $1/b$. Indeed on the whole line, starting at the level, the probability of returning after departure is $1-b$, by the biased-walk hitting probabilities. Using (8) gives expected elapsed time at most $C_5 G^*/b=C_5 q/D_1$ in the untruncated phase. Choose $D_1$ large and then $\kappa$ small. Markov's inequality and the lower bound on $b L_0$ imply probability at least $9/10$ of reaching $G^*$ by $\lfloor q/2\rfloor$. After the hit the gap is a martingale with bounded increments. The probability of hitting in that phase but moving farther than $\epsilon\sqrt N/4$ from $G^*$ by time $q$ is $O(q/(\epsilon^2 N))$ by the maximal inequality.

All inactive signs until $\lfloor q/2\rfloor$ are fair. From then until $H$ hits $H^*$ give the inactive signs mean $b'=D_2\sqrt N/q>0$, then return to fair signs. If $H$ is already at or above its target at the start of this phase, keep the signs fair. Choose a fixed $D_2>64(C_4+1)$. Throughout the procedure after the hit of $L_0$, the martingale obtained by subtracting the predictable drift from $H$, centered at its initial value there, has maximum absolute value at most $\epsilon\sqrt N/8$ except for probability $O(q/(\epsilon^2N))$. In particular on this event $H$ at $\lfloor q/2\rfloor$ is below $H^*$ for small $\kappa$, since its initial magnitude is at most $C_3\sqrt q$.

By the three-step assertion of §3.1 and the bounded-difference martingale inequality applied to successive disjoint triples in the last half, with probability $1-O(e^{-c_5q})$ there are at least $q/32$ inactive steps in this half. If all these signs receive the drift $b'$, the drift sum exceeds the distance needed to hit $H^*$, even allowing the martingale error. Thus the target is hit, and thereafter the deviation from it at time $q$ is at most $\epsilon\sqrt N/4$ on the same event. The walk cannot jump over the target. Choose $\kappa$ small enough for the two maximal errors above to have sum less than $1/4$. Under the temporary law the probability of (7) after the retained history is then at least $1/2$, using $2u_q(x_1)=q+H_q-G_q,\ 2u_q(x_2)=q+H_q+G_q$.

Finally let $\mathcal R$ be the likelihood ratio of this temporary law to the fair law after the retained history. Each one-step factor is $1+\theta_l\xi_l$, where $\xi_l$ is a fair sign under the original law and $\theta_l$ is predictable with $|\theta_l|\le C_6\sqrt N/q$. Hence by conditioning successively
$$
 \mathbb E_{\rm fair}\mathcal R^2\le (1+C_6^2 N/q^2)^q
 \le \exp(C_6^2 N/q)=O_\kappa(1)
$$
with the fixed targets and drifts understood. Cauchy–Schwarz transfers the positive probability to a positive constant under fair digits, uniformly in the history. Multiply by the probabilities of (9), when applicable, and §3.2. This proves (7).

## 4. Return to the two actual inputs

Choose $J,A_i,\theta$ as in §2. Fix $\epsilon>0$ small enough in terms of $c_1$ and the row comparison bound below. Then take $\kappa$ small enough for §§2–3 and the following estimates, and take $\eta$ small enough for $k\le\eta N$ to imply all the required bounds on $k$.

Apply §3 to the chosen pair of indices from (5), at time $q$ with tolerance $\epsilon/3$. Denote the event in (7) by $A\in\mathcal F_q$. Conditional on $\mathcal F_q$, each branch has a $\operatorname{Bin}(s-q,1/2)$ increment of its odd count through $s$, by its odd affine coefficient on the remaining high digits. No independence of the increments is claimed. Since $a_i(s)-a_i(q)=(s-q)/2+O(1)$, and likewise for $j$, the event $C\in\mathcal F_s$ that both counts at $s$ are within $\epsilon\sqrt N$ of their respective targets satisfies
$$
 \Pr(A\cap C^c)\ll(\kappa/\epsilon^2)\Pr(A)\le(c_1/4)\Pr(A)
$$
by Chebyshev's inequality, for sufficiently small $\kappa$.

Put $W_s(y)=3^{u_s(y)}2^{-s},\ Z_s(y)=T^s y-W_s(y)y$. Let $Z$ be the event that both additive corrections at time $s$ are at most $2^{N^{1/4}}$. For each marginal start $\mathbb E\sqrt{Z_s}\ll1$ by the geometric estimate in LB §2, also for fixed offsets if $s$ is a sufficiently large multiple of $k$. Thus $\Pr(Z^c)=o(N^{-1/2})$. On $C$ the product $2^{k+1}W_s$ is at most one eventually on each branch, since its logarithm in base two is at most $k+1-\sigma s+\gamma k/2+O(\sqrt N)$.

Conditional on $\mathcal F_s$, compare either actual branch to the row $\lfloor3^a x_0/2^s\rfloor$ first at the actual count $a=u_s$. Its fixed offset has magnitude at most $1+Z_s+2^{k+1}W_s$. Move along the row to $a_i,a_j$, respectively. The common high part above $s$ is still uniform modulo $2^{N-s}$, with odd coefficient $3^a$ at count $a$. If $D_0$ is failure of at least one of the finite comparisons at $N$, by SY (1) and LB §2.1, on $C\cap Z$
$$
 \Pr(D_0\mid\mathcal F_s)\le
 C_7\,\frac{1+N^{1/4}+\epsilon\sqrt N}{\sqrt{N-s+1}}\le c_1/4.
$$
The constant is independent of $\kappa,\epsilon$ for $s<N/2$.

Use (5) before revealing the digits between the cuts. Integrate the last bound on $A\cap C\cap Z$ without conditioning on $E_i\cap E_j$. We obtain
$$
 \Pr(A\cap E_i\cap E_j\cap C\cap Z\cap D_0^c)
 \ge(c_1/2)\Pr(A)-o(N^{-1/2})\gg\Pr(A).
$$
The actual starts are at least $2^N$, and $m_i,m_j\ge2^{N-s}$. None can hit 1 before global time $N$, since every shortcut decreases the input by at most a factor two. Thus both actual starts reach 1 with counts in the separated windows. This proves (2) and hence (1). It also proves the conditional version for fixed offsets used in §5. $\square$

The lower bound still holds when the predictor is told that the input is successful. It concerns a single proposed label. It gives no optimal vanishing-error rate for lists of size two or more and no bound on an individual trajectory.

## 5. Individual shifts and neighboring successful clocks

The preceding proof gives a finite statistic for the probability of a large discrepancy at a fixed shift. For $a\ge1$ put
$$
 k=\lceil C_8\log_2(a+1)\rceil,\qquad
 g_k(a)=2^{-k}\sum_{b=0}^{2^k-1}|u_k(b+a)-u_k(b)|,
 \tag{10}
$$
where $T(0)=0$, and $C_8$ is a sufficiently large absolute constant. The sums are periodic in $b$ with period $2^k$. We use the sum as a mathematical statistic, with no enumeration needed in the proof.

**Theorem.** There exist absolute $\eta_1,c_8>0$ such that for a uniform $x\in[2^N,2^{N+1})$, uniformly in $1\le a\le2^{\eta_1 N}$ and all sufficiently large $N$,
$$
 \begin{aligned}
 &\Pr\{x,x+a\to1,\ |d(x+a)-d(x)|\ge c_8\sqrt N\}\\
 &\qquad\asymp \Pr\{L(x+a)\ne L(x)\}\asymp g_k(a)/\sqrt N.
 \end{aligned}
 \tag{11}
$$
Use the common symbol $\partial$ for nonarrival in the second probability. One may instead restrict that probability to pairs of successful inputs. Conditioning also on $x+a<2^{N+1}$ does not affect the estimates. We have $1\le g_k(a)\le\sqrt k$, and for every $0<\zeta<1$,
$$
 g_k(a)\asymp_\zeta \sqrt{\log(2H)}
 \quad\text{for all but } O_\zeta(H^\zeta)
 \text{ integers }a\in[H,2H),\quad H\ge2 .
 \tag{12}
$$
In particular there are $\asymp 2^N/\sqrt N$ adjacent pairs in an octave whose two inputs both reach 1 and whose odd counts differ by at least $c_8\sqrt N$. Their first-arrival times on both clocks also differ by at least a constant times $\sqrt N$. The upper bound covers all adjacent pairs with any disagreement of the corresponding labels.

### 5.1. The fixed-offset estimate

In §§2–4 take $L_0=\lfloor\rho\sqrt q\rfloor$, $k\le\eta_2 N$ with sufficiently small $\eta_2>0$, and
$$
 x_1=2^k h+b_1,\qquad x_2=2^k h+b_2,\qquad 0\le b_1,b_2<2^{k+1}
 \tag{13}
$$
with $h$ uniform on $[2^{N-k},2^{N+1-k})$. The proof above gives probability $\gg j_0/\sqrt N$ of two successes with odd counts differing by at least $c_8\sqrt N$ whenever $1\le j_0=|u_k(b_2)-u_k(b_1)|\le L_0/2$. The constants are uniform in the offsets.

### 5.2. The shift statistic

For uniform $x$ and fixed $a$, let $G_l=u_l(x+a)-u_l(x)$ for $l\le N$. Its increments at each step are either zero or a fair sign, with the choice of type predictable from the earlier low bits. This remains true across carries, because adding $a$ changes the next bit by a fixed bit modulo two after those earlier bits are fixed. Hence $G$ is a martingale, and
$$
 \mathbb E G_k^2=\mathbb E\#\{\text{active steps before }k\}\le k,\qquad
 \mathbb E|G_k|^3\le(1+3k)\mathbb E|G_k|.
 \tag{14}
$$
For the cubic inequality use the increment of $|G|^3-|G|$ as in LB §2.2, starting at zero. The expected absolute value is nondecreasing. At $l=v_2(a)+1\le k$ the absolute gap is one, since the earlier parities agree and the next two are opposite. This proves $1\le g_k(a)\le\sqrt k$.

Take $\eta_1$ small enough that $k\le\eta_2N$ and $4(1+3k)/L_0^2\le1/2$. By (14),
$$
 \mathbb E\big[|G_k|{\bf1}_{1\le|G_k|\le L_0/2}\big]\ge g_k(a)/2.
$$
Conditioning on $b=x\bmod2^k$, apply §5.1 with $b_1=b,\ b_2=b+a$. This proves the lower bound in (11).

For the upper bound, compare the two actual values at time $k$ to the common row $\lfloor3^i x/2^k\rfloor$. The expected number of intervening counts is $g_k(a)$. The fixed offsets after conditioning on $b$ have magnitudes bounded by $1+Z_k(x)$ and $1+Z_k(x+a)+aW_k(x+a)$. Both parity words are marginally uniform. In the notation of LB §2.1, choose $C_8$ so large that $\sqrt a\,\vartheta^k\le1$, whence $\mathbb E\sqrt{aW_k(x+a)}\le1$. The expected logarithms of the offset bounds are $O(1)$. Apply the same comparisons as in LB (6) with $N-k$ steps left. The resulting finite disagreement probability is at most $C(1+g_k(a))/\sqrt N$, giving the upper bound. The event of leaving the original octave costs at most $a2^{-N}=o(N^{-1/2})$. On all other pairs a gap of at least $c_8\sqrt N$ implies a gap of order at least $\sqrt N$ in either time by LB (11). This proves (11).

### 5.3. Only a small set of shifts can have small average gap

Let $l=\lfloor\log_2 H\rfloor$. For $x\bmod2^l$ and $a\bmod2^l$ independent uniform, $x$ and $x+a$ have independent uniform parity words through $l$. Their number of active steps has distribution $\operatorname{Bin}(l,1/2)$, being the number of differing parities. Choose $0<\beta<1/2$ with binary entropy $H_2(\beta)<\zeta$. By the binomial bound the number of residues $a$ for which more than half the $x$'s have fewer than $\beta l$ active steps is $O(2^{H_2(\beta)l})$. Each residue is used only a bounded number of times in $[H,2H)$.

For every other shift, $\mathbb E G_l^2\ge\beta l/2$. By (14) and Cauchy–Schwarz,
$$
 \mathbb E G_l^2\le
 (\mathbb E|G_l|\ \mathbb E|G_l|^3)^{1/2}
 \le\sqrt{1+3l}\ \mathbb E|G_l|.
$$
Monotonicity gives $g_k(a)\ge\mathbb E|G_l|\gg_\zeta\sqrt l$. The reverse bound follows from $k=O(\log(2H))$. This proves (12).

### 5.4. A metric on integer shifts

For a uniform binary residue at every level the limit
$$
 g(a)=\lim_{l\to\infty}\mathbb E|u_l(x+a)-u_l(x)|
$$
exists and satisfies $g_k(a)\le g(a)\ll g_k(a)$ for $a\ge1$. Indeed the upper proof in §5.2 bounds $\Pr(G_l\ne0)\ll g_k(a)/\sqrt l$ for $l\ge2k$. The cubic estimate (14) and Hölder give $\mathbb E|G_l|\le\sqrt{1+3l}\Pr(G_l\ne0)$. Use monotonicity to pass to the limit.

Set $g(0)=0,\ g(-a)=g(a)$. Then $g(b-c)$ is a translation-invariant metric on $\mathbb Z$. The triangle inequality holds by the ordinary triangle inequality at each finite level, using periodicity to shift $x$. In fact this metric is of negative type, since $|v-w|=\int_{\mathbb R}|{\bf1}_{v>t}-{\bf1}_{w>t}|^2\,dt$. For finitely many real coefficients $c_j$ with $\sum_j c_j=0$, expand the square under the integral at finite depth, average over $x$, and take limits to obtain $\sum_{i,j} c_i c_j g(a_i-a_j)\le0$. The exact relation
$$
 2g(2a)=g(a)+g(3a)
 \tag{15}
$$
follows by conditioning on the first common parity. For even starts the shift halves, and for odd starts it becomes $3a$. In both cases the new starting residue is uniform at the next level. Equations (11)–(12) thus express the size of clock discrepancies through a metric defined without first visits or convergence assumptions. No estimate $g(a)\gg\sqrt{\log a}$ for every growing shift is asserted.
