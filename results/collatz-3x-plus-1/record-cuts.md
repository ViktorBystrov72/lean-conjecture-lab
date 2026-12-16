# Collatz paths cut at the first record that fails a local test

16 December 2026 · Research manuscript

This note gives two alternative proofs in the clock argument. The first proves tightness at a fixed integer root, [IC](integer-clocks.md) (17), directly on finite inverse words. The second proves the natural-density upper estimates [CG](carry-graph.md) (1) directly on the integers. Neither uses first-passage stabilization. They are separate applications of a scalar density estimate.

The only specialized published input used here is Proposition 1.14 of T. Tao, [*Almost all orbits of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8), Forum Math. Pi **10** (2022), e12. We recall the counting estimate IC (6) in §1. For the natural-density assertions we also use the regular extensions of [RT](record-transfer.md) (1). The proof of that lemma uses only the scalar argument of IC §4 and the same proposition of Tao. In particular the logic is independent of IC §5, of any local limit theorem and of CG §§5–8. All new arguments are paper proofs pending independent review.

## 1. A scalar bound at every depth

Take $T(2u)=u,\ T(2u+1)=3u+2$, and let $u_k(x)$ count odd inputs in the first $k$ shortcuts. Put
$$
 \gamma=\log_2 3,\quad \lambda=2-\gamma,\quad \sigma=\lambda/2,\quad
 L_v=1+\log_2 v .
$$
Use positive division letters, with the independent reference law $\Pr(g_i=l)=2^{-l},\ l\ge1$. As in IC (4), for the inverse word to $v$,
$$
 S_i=\sum_{j\le i}g_j,\quad W_i=3^i2^{-S_i},\quad
 B_i=\tfrac13\sum_{j\le i}W_j,\quad z_i=(v-B_i)/W_i.
$$
The word of length $D$ is legal if $B_D\equiv v\bmod3^D$, or equivalently if all the $z_i$ are integers. They are then positive and odd for $i\ge1$. Each letter describes $g_i$ forward shortcuts from $z_i$ to $z_{i-1}$, with just the first input odd. The last destination $z_0=v$ may be even.

Let $\rho_D(v;P)$ sum $W_D$ over legal words obeying $P$, with no normalization. Without restrictions this is the density of $B_D\bmod 3^D$ relative to uniform probability. Write $\rho_0=1$. Tao's estimate gives $\|\rho_{r+1}-\rho_r\|_1\ll_A r^{-A}$ at every fixed order $A>0$, after lifting the second term to the finer quotient. A prefix $w$ of length $m$ transports $h$ on $\mathbb Z/3^k\mathbb Z$ to $W_m h(z_m)$ at $v$ if legal and to zero otherwise. Denote this operation by $\mathcal T_w$. If $B_m$ ranges over an interval of length $M$, $W_m\le\Omega$, and $S_m$ takes at most $J$ values, IC (6) gives
$$
 \left\|\sum_w\mathcal T_w h\right\|_\infty
 \le J(M+3^k\Omega)\|h\|_1 .
 \tag{1}
$$
Indeed for fixed $S_m=s$ the integers $2^sB_m$ are distinct, by recovering the last gap from the binary valuation after subtracting $3^{m-1}$ and iterating. The preimages $z_m$ are distinct integers in an interval of length $M/W_m$. Count each class modulo $3^k$ there and multiply by $W_m$.

Fix $0<c<\lambda/2$ and $A_0\ge1,\ H\ge1$. For nested prefix restrictions $P_m$ assume
$$
 W_j\le A_0\ \ (1\le j\le m),\qquad
 W_j\le2^{-cj}\ \ (H\le j\le m).
 \tag{2}
$$
One may impose any other restrictions, provided membership implies membership of all shorter prefixes. Let $0<\tau< c/(4(\gamma+c))$, $m_D=\lfloor(1-\tau)D\rfloor$. For an event $E$ on the first $i\le m_D$ letters put
$\phi_D=\rho_D(v;P_{m_D},E)$.
For $D\ge C_{c,\tau}H$ and every fixed $A>0$,
$$
 \phi_{D+1}\le\phi_D+O_{c,\tau,A}(A_0 D^{-A}),\qquad
 \rho_D(v;P_D)\ll_{c,\tau} A_0 H^2\quad(D\ge0).
 \tag{3}
$$
All constants are independent of $v,H,A_0,E$.

For the first bound remove the new restrictions after $m=m_D$ in $\phi_{D+1}$, then subtract $\phi_D$. The difference transports $h=\rho_{D+1-m}-\rho_{D-m}$. Here $B_m\ll_c A_0 H$ and $3^{D+1-m}W_m\le 2^{-cD/2}$ for large $D$. Truncate to $S_m\le C_1D$ for a large absolute $C_1$. In either density the omitted mass is at most
$$
 3^{D+1}2^D(4/3)^{-C_1D}\ll 2^{-D},
 \tag{4}
$$
by $\mathbb E(4/3)^{g_i}=2$. Now (1) with $J=O(D)$ and Tao's bound with spare powers give the first assertion. For $D\le D_0=\lceil C_{c,\tau}H\rceil$, use $m=D,\ k=0,\ h=1$ in (1) and the truncation (4) to bound the fully restricted density. At $D_0$ the same estimate $O_{c,\tau}(A_0H^2)$ holds for $\phi_{D_0}$ by (1) with $h=\rho_{D_0-m_{D_0}}$, of norm one. Sum the first assertion. This proves (3), including the same upper bound for $\phi_D$ when $D\ge D_0$. In particular, whenever $D\ge D_0'\ge C_{c,\tau}H$ and $i\le m_{D_0'}$,
$$
 \rho_D(v;P_D,E)
 \le \rho_{D_0'}(v;P_{m_{D_0'}},E)+O_{c,\tau,A}(A_0(D_0')^{-A}).
 \tag{5}
$$

We will use the nested restrictions
$$
 P_m(v)=\{W_j\le\min(1,2v\,2^{-c_0j})\text{ for }1\le j\le m\}
 \tag{6}
$$
for a fixed $c_0>0$. They satisfy (2) with $A_0=1,\ c<\min(c_0/2,\lambda/2)$ and $H=C L_v$. Thus
$$
 \sup_{D\ge0}\rho_D(v;P_D(v))\ll_{c_0} L_v^2.
 \tag{7}
$$

## 2. A decomposition of every finite word

Choose $0<\delta<\sigma$. For $w\ge2$, $b=\lfloor\log_2 w\rfloor$, test whether
$$
 T^i w\le w^{1-\delta}\quad\text{for some }1\le i\le b.
 \tag{8}
$$
Put $\theta_\delta=H_2((1-\delta)/\gamma)<1$, using binary entropy in bits. The number of failures in $[2^b,2^{b+1})$ is $O_\delta(2^{\theta_\delta b})$. Indeed a failure satisfies
$$
 \frac{T^b w}{w}=3^{u_b(w)}2^{-b}
 \prod_{\substack{0\le i<b\\T^i w\ {\rm odd}}}
 \left(1+\frac1{3T^i w}\right),\qquad
 \prod\le \exp\big(b/(3w^{1-\delta})\big)\le2
$$
for large $b$. Thus $u_b(w)\ge ((1-\delta)b-O(1))/\gamma$. The first $b$ bits of parity are uniform on the whole octave, so the binomial tail gives the assertion.

Fix any positive integer $a$ and set
$$
 \mathcal V_a=\{1,\ldots,a\}\cup
 \{v>a:v\text{ fails (8)}\}.
$$
On any finite path ending at $a$, take the first strict record from the start which belongs to $\mathcal V_a$. Here a strict record is smaller than all earlier values, and the starting point is a record. The selected record $v$ exists since the first value at most $a$ is a record. Its predecessors in the record list are all above $a$ and satisfy (8).

For any value $z$ before $v$, let $w\le z$ be the most recent record. Starting at $w$, stop at the first value at most $w^{1-\delta}$, or at $v$ if it occurs first. If the stage did not end at $v$, the end is another strict record, so continue. The total number of shortcuts from $w$ to $v$ is at most $(\log_2 w)/\delta$ by geometric summation of the ranks $\log_2 w$. Hence an odd input $z_j$ with $j$ odd inputs remaining on the path to $v$ satisfies
$$
 z_j>v,\qquad j\le(\log_2 z_j)/\delta .
$$
The inverse word to $v$ therefore satisfies (6), for instance with $c_0=\delta$.

Let $k$ be the number of remaining shortcuts from $v$ to $a$. Put
$$
 r=u_k(v),\qquad w_{v,k}=3^r2^{-k},\qquad b_{v,k}=a-w_{v,k}v.
$$
For each $D\ge0$, splitting all legal words to $a$ at this record gives the **upper bound**
$$
 \rho_D(a)\le
 \sum_{v\in\mathcal V_a}
 \sum_{\substack{k\ge0:T^k v=a\\r\le D}}
 w_{v,k}\,\rho_{D-r}(v;P_{D-r}(v)).
 \tag{9}
$$
The same bound holds with any restriction on the complete word carried through to the summands.

To check the split, at fixed $v,k$ the earlier word has $D-r$ odd inputs and the remaining path from $v$ is fixed. If $v$ is even, let $l=\min(k,v_2(v))$. The first $l$ shortcuts after $v$ are divisions. In inverse order the fixed part from $a$ to $T^l v$ has $r$ letters, and $l$ is added to the first letter of the earlier inverse word if it is nonempty. In particular the odd count adds, the weights multiply, and the real correction has the form
$$
 B_{\rm full}=b_{v,k}+w_{v,k} B_{\rm earlier}.
 \tag{10}
$$
If there were no earlier odd input, then an odd source must equal $v$, so the empty word causes no ambiguity. Depth zero is immediate. Each word on the left has been accounted for and the enlargement on the right need not enforce the choice of the first record.

For each fixed $v$, visits to $a$ either occur at most once or repeat periodically after the first. In a period at $a$ the multiplier is strictly less than one by the positive additive term of a period. The first multiplier is at most $a/v$. Consequently for every $s>0$
$$
 \sum_{k:T^k v=a} w_{v,k}^{s}\ll_{a,s}v^{-s},\qquad
 \sum_{v\in\mathcal V_a}\sum_{k:T^k v=a} w_{v,k}^{s} L_v^C<\infty
 \quad(s>\theta_\delta,\ C\ge0).
 \tag{11}
$$
This counts possible returns to any periodic root without any supposition on the list of cycles. By (7)–(9) we already have $\sup_D\rho_D(a)<\infty$.

## 3. Replacing the fixed-root tightness argument

For a fixed $v$, $\vartheta>0$, set
$$
 G_D(K,\vartheta)=\{|S_j-2j|\le K+\vartheta j^{3/4}\text{ for }1\le j\le D\}.
$$
We prove
$$
 \lim_{K\to\infty}\sup_{D\ge0}
 \rho_D(v;P_D(v),G_D(K,\vartheta)^c)=0.
 \tag{12}
$$
Choose $\tau$ small enough that (3) holds also with $3\tau$ in place of $\tau$. For $i\le D$, put $e=\lfloor(1-\tau)i\rfloor$, $D_i=\lceil i/(1-\tau)\rceil$. If $D\ge D_i$, use (5) at $D_i$ for an event on the first $i$ letters, and retain restrictions only through $e$. Otherwise keep the original depth $D$ and also drop restrictions after $e$. We now have a depth $D'\in[i,D_i]$ with $3^{D'-e}W_e\le1$ for $i\ge C L_v$, since $\tau$ was chosen small.

Apply this comparison to
$$
 \left|S_i-S_e-2(i-e)\right|>i^{2/3}.
$$
The tail event has probability $O_\tau(\exp(-c' i^{1/3}))$ in the independent law by a Chernoff bound. Its restricted tail density has that $L^1$ norm. With (1) and (4), the cost at $v$ is
$O(i L_v\exp(-c' i^{1/3}))+O_A(i^{-A})$
for each $A$, uniformly in $D$. Likewise
$$
 \rho_D(v;P_D(v), S_i>C_3 i)\ll_A i^{-A}
 \qquad(D\ge i\ge C L_v)
 \tag{13}
$$
for large absolute $C_3$, by using the same depth comparison and (4) directly at $D'$. Constants can depend on $\delta,c,\tau$.

Take $i_0\ge C L_v$. Except for $O_A(i_0^{-A})$ mass, all block bounds hold for $i_0\le i\le D$ and $S_{\min(i_0,D)}\le C_3 i_0$. If $D<i_0$ the latter follows by the same exponential moment estimate at depth $D$. For each $j$, descend by $i\mapsto\lfloor(1-\tau)i\rfloor$ from $i=j$ until below $i_0$. Summing over these geometric lengths gives
$$
 |S_j-2j|\le (C_3+2)i_0+C_\tau j^{2/3}.
$$
This implies (12). In fact all constants after taking $i_0\ge C L_v$ are uniform in $v$.

By (7), (11), we may discard all except finitely many $v,k$ in (9) with arbitrarily small loss independently of $D$. Each remaining fixed suffix adds only a fixed amount to deviations of prefix sums, including the shift $l$ at an even split. Apply (12) to the earlier word. This proves
$$
 \boxed{\displaystyle
 \sup_D\rho_D(a)<\infty,\qquad
 \lim_{K\to\infty}\sup_D \rho_D(a;G_D(K,\vartheta)^c)=0
 \quad(a\in\mathbb N_{>0},\ \vartheta>0).}
 \tag{14}
$$
This is IC (17), obtained before taking limits in the integer-root density and with no use of its own positivity.

## 4. Natural density of records in an arbitrary set

Let $Y\ge2$, $E$ any subset of the integers in an interval between $Y$ and $2Y$, with either convention on endpoints, and $p=\min(1,|E|/Y)$. Interpret every expression $p(1+\log(1/p))^b$ as zero at $p=0$.

**Theorem.** For absolute $C,\eta>0$, uniformly in $X\ge1,\ Y,\ E$,
$$
 \frac1X\#\{x\le X:\text{a strict record of }x\text{ belongs to }E\}
 \le C\big[p(1+\log(1/p))^2+Y^{-\eta}\big].
 \tag{15}
$$
The estimate applies in particular to the first entrance at most $2Y$ from a starting point above $2Y$, since that entrance lies in $(Y,2Y]$. The more precise bound (19) below distinguishes the residue densities of particular targets.

### 4.1. A counting principle at one target

Suppose we count paths ending at a specified $v$ such that every odd input $z_j$ before $v$, with $j$ odd inputs remaining, satisfies $z_j\ge2^{\delta j}$. On a suffix starting at an odd $u=z_d$, the exact product gives
$$
 W_d\ge c_\delta v/u,\qquad
 v/(W_du)=\prod_{j=1}^d(1+1/(3z_j))\le\exp\!\left(\tfrac13\sum_{j\ge1}2^{-\delta j}\right).
 \tag{16}
$$
Suppose the same suffix satisfies a system of bounds $P_d$ on its $W_j$, preserved by the extensions of RT (1). If $\rho_D(v;P_D)\le B(v)$ for every sufficiently large $D$, then the number of such paths counted by their **distinct starts** $x\le X$ is
$$
 \ll_\delta (X/v)(1+B(v)).
 \tag{17}
$$
Indeed for odd starts $u\in[U,2U)$ prime to 3, choose one such path each and append the extensions of RT (1) to a common large inverse depth $D$, as in RT §4. The starts of these extended paths are distinct by their first odd entrance below $2U$. The mass contributed by each $u$ is $\gg W_d\gg_\delta v/U$. Sum over dyadic intervals for $u$. General starts reduce to these as follows. Write $x=2^k w$ with $w$ odd. A target reached during the initial divisions has $x=2^jv$, giving $O(X/v)$ starts. If reached in the first chain from $w$ to the next odd value inclusive, $2^g v=3w+1\le4X2^{-k}$ for some $g\ge1$, giving $O(X2^{-k}/v)$ choices at fixed $k$. Otherwise pass to $u=(3w+1)/2^g,\ g=v_2(3w+1)$. This odd unit is at most $4X2^{-k-g}$, with an injective map at fixed $k,g$. All the stated suffix bounds are retained. The geometric sum proves (17).

In particular, with the record test (8), the first failure at $v$ has all earlier records passing, so the argument of §2 gives (16) and (6) with $c_0=\delta$. The extensions of RT (1) have $W_i'\le2^{-\lambda i/2}/4$, preserving (6). Thus (7), (17) give a cost $O_\delta(XL_v^2/v)$. This argument also works for the **first** failure of any stricter test implying (8).

### 4.2. Stronger control beyond a short initial scale

Fix, for instance, $\delta=\sigma/2$. In addition to (8) impose at $w\ge2$
$$
 \max_{t\le b}|2u_t(w)-t|\le\epsilon b,\qquad b=\lfloor\log_2 w\rfloor,
 \tag{18}
$$
with a sufficiently small fixed $\epsilon>0$. The number of failures of the combined test at rank $b$ is $O_\epsilon(2^{(1-\eta_0)b})$ for some $\eta_0>0$ by the parity bijection, Chernoff bounds and §2. By §4.1 and summation over ranks, the probability for $x\le X$ of a failing record $w\ge Y$ is $O(Y^{-\eta})$ with some $\eta>0$. Indeed the first failing record is then also at least $Y$.

Now let $v\in E$ be a record with all earlier records passing the combined test. For an odd input $z_j$ with $t$ shortcuts remaining before $v$, let $w\le z_j$ be its most recent record. Decompose the path from $w$ into stages ending at the first drop to at most the power $1-\delta$ of the stage start or at $v$. The sum of stage ranks is at most $(\log_2 w)/\delta$. The part beginning at $z_j$ uses subintervals of these stages, each contributing at most twice the right side of (18). Since $z_j\le 2^t v$, we obtain
$$
 \log_2 W_j\le -\sigma t+(\gamma\epsilon/\delta)\log_2 w
 \le -(\sigma-\omega)t+\omega\log_2 v,\qquad \omega=\gamma\epsilon/\delta .
$$
Therefore impose $W_j\le\min(1,v^\omega 2^{-\sigma j/2})$, taking $\omega<\sigma/2$. These bounds are preserved by RT (1). They imply (2) with $A_0=1,\ c=\sigma/4$ and $H=1+(4\omega/\sigma)\log_2(2Y)$. Fix $\tau$ for this $c$ first, and then choose $\epsilon$ small enough that $m=\lfloor(\log_2 Y)/8\rfloor\ge C_{c,\tau}H$ for large $Y$.

Use (5) at $D_0'=m$. We must retain the restriction $W_j\le1$ through $m_*=\lfloor(1-\tau)m\rfloor$. Write
$$
 s_m(v)=\rho_m(v;W_j\le1\text{ for }1\le j\le m_*).
$$
By (17) and (5), after including the failure probability the left side of (15) is bounded by
$$
 \ll Y^{-\eta}+\frac1Y\sum_{v\in E}(1+s_m(v)).
 \tag{19}
$$
The summand $1$ handles the initial divisions and first chain, and absorbs the error of (5). In particular no uniform bound on unrestricted integer values of the limiting density has been used.

### 4.3. Integrating the restricted density over the octave

Choose integer $K\ge1$. Impose also $W_j\le2^{-cj}$ for $K\le j\le m_*$. The resulting density is $O(K^2)$ uniformly in $m$ for $m\ge C_{c,\tau}K$, by (3) for the delayed density. The discarded part has $L^1$ norm $O(e^{-c'K})$ on $\mathbb Z/3^m\mathbb Z$, since $S_j<(\gamma+c)j$ is exponentially unlikely for the independent letters. Its average over $E$, still divided by $Y$, is at most a constant times that norm since $3^m\le Y$. For $m<C_{c,\tau}K$, the same $O(K^2)$ bound for a fully restricted depth $m$ follows from (1), (4) with $k=0,\ W_m\le1$. For the delayed density $s_m$ an extra argument is needed because its last $m-m_*$ letters are unrestricted.

One convenient choice is to discard **all** late restrictions $W_j\le1$ on $m_*<j\le m$ only after estimating their cost. Equivalently, replace $s_m$ by $\rho_m(v;W_j\le1,\ 1\le j\le m)$. Their nonnegative difference has mean $O(e^{-c''m})$ by the same Chernoff bound at $j>m_*$, so its contribution to (19) is $O(Y^{-\eta'})$ for some $\eta'>0$. This replacement works in both regimes of $K$. Thus
$$
 \frac1Y\sum_{v\in E}s_m(v)
 \ll pK^2+e^{-c'K}+Y^{-\eta'}.
$$
Take $K=\lceil C'(1+\log(1/p))\rceil$ for a sufficiently large constant, and decrease $\eta$. This proves (15). $\square$

A direct corollary of RT (3) is useful when $p$ is very small. If we count only records whose predecessors have reached half their own value in at most $C_0 L_w$ shortcuts, the right side of (15) can be replaced by $O_{\varepsilon,C_0}(p(1+\log(1/p))^{2+\varepsilon})$ with **no** additive error. For $p\ge Y^{-\eta}$ use (15). For $p<Y^{-\eta}$ use RT (3) and $L_Y\ll 1+\log(1/p)$.

## 5. A direct window proof of CG (1) in natural density

Use $y_i=T^i x,\ u_i=u_i(x),\ W_{s,i}=3^{u_i-u_s}2^{s-i},\
 Z_{s,i}=y_i-W_{s,i}y_s,\ Z_i=Z_{0,i}$.
Let $m(x)$ be the global minimum and $\tau_x$ its first occurrence. Define
$$
 M=\max_{i\le\tau_x} Z_i,\qquad Q=\max_{i\le\tau_x}|2u_i-i|,\qquad
 R_\kappa=\max_{0\le s\le i\le\tau_x}(\log_2 W_{s,i}+\kappa(i-s)),
 \quad \kappa=1/256 .
$$
Write $n=\lfloor\log_2 x\rfloor+1$. We will prove
$$
 m(x)=O_{\mathbb P}(1),\quad
 M=O_{\mathbb P}(n),\quad Q=O_{\mathbb P}(\sqrt n),\quad
 2^{R_\kappa}=O_{\mathbb P}(n^2),\qquad
 \tau_x=n/\sigma+O_{\mathbb P}(\sqrt n).
 \tag{20}
$$
All assertions are over all positive starts in natural density, with no convergence assumption.

Take a uniform start in $[2^N,2^{N+1})$, put $\alpha=1.001,\ l_j=N\alpha^{-j},\ X_j=2^{l_j}$, and let $J$ be the largest $j\ge0$ with $l_j\ge L_0$, for a large fixed $L_0$. For $0\le j\le J$ let $b_j$ be the first shortcut time with $y_{b_j}\le X_j$, when it exists. This is a record in $(X_j/2,X_j]$. Unlike passage to an odd value, passage here cannot overshoot by a factor greater than two.

Take $K_j=\lceil l_j/8\rceil,\ \zeta=1/10000,\ A\ge1$, and set
$$
 H=A N,\qquad U_j=A\sqrt N(l_j/N)^{1/3},\qquad
 V_j=\min(A N^2,2^{\zeta l_j}).
$$
At a candidate $v\in(X_j/2,X_j]$, $0\le j<J$, test its next $K_j$ shortcuts for the following properties.

* A value at most $X_{\min(j+2,J)}$ occurs in this window.
* On every subinterval $[s,i]$ of the window,
  $Z_{s,i}\le H,\ |2(u_i-u_s)-(i-s)|\le U_j,\ 2^{\kappa(i-s)} W_{s,i}\le V_j$.

At the top apply the same tests with the parameters for $j=0$ to the original start, requiring passage to $X_1$. For large $N$ we have $J\ge2$.

The fraction of failing candidates at rank $j$, and the probability of failure in the top test, are
$$
 \ll 2^{-c l_j}+l_j/H+l_j/U_j^2+l_j/\sqrt{V_j}.
 \tag{21}
$$
Indeed the discrepancy from independent fair parity bits is $O(2^{K_j-l_j})$ by counting whole periods. For a passage by $K_j$ it suffices that $W_{0,K_j}\le2^{-K_j/8}$ and $Z_{K_j}\le2^{l_j/2}$. These have exponentially small failure probabilities by a binomial tail and the first estimate of CG (7), and
$2^{1+l_j-K_j/8}+2^{l_j/2}<2^{l_j/\alpha^2}$
for large $l_j$. The other tests are exactly CG (7), using only martingale inequalities for independent bits. No fresh parity law after passage is assumed.

A failure at an actual $b_j$ implies a visit to a record in the set of failing candidates, whether or not earlier tests passed. Apply (15), using $p(1+\log(1/p))^2\ll\sqrt p$. The octave of starts contributes at most a factor two when (15) is used on $[1,2^{N+1}]$. Summing (21) after this transfer gives a total failure probability
$$
 O\big(A^{-1/4}+2^{-c_1 L_0}\big)
 \tag{22}
$$
for some $c_1>0$. Indeed $l_j/H=(l_j/N)/A$, $l_j/U_j^2=(l_j/N)^{1/3}/A^2$, and $l_j/\sqrt{V_j}\le (l_j/N)/\sqrt A+l_j2^{-\zeta l_j/2}$. All the resulting square roots sum geometrically or exponentially. On success the top test supplies the first passages and the subsequent tests inductively give all the others.

Partition $[0,b_J]$ into the initial segment $[0,b_0]$ and the pieces $[b_j,b_{j+1}]$. Each pair of consecutive pieces is contained in a tested window. A complete noninitial piece has
$$
 2^{\kappa(b_{j+1}-b_j)} W_{b_j,b_{j+1}}
 \le 2^{\kappa K_j+1}X_{j+1}/X_j
 \le 2^{-c_2 l_j}
 \tag{23}
$$
for large $L_0$, with any fixed $c_2<1-1/\alpha-\kappa/8$, for example $c_2=1/3000$. Here $W_{s,i}\le y_i/y_s$ by positivity. An interval meeting three or more pieces has at least one whole intermediate piece. Its two incomplete ends cost at most $2^{(1+\alpha)\zeta l_j}$ together if $j$ indexes the first whole intermediate piece, including the case of an initial left end. Since $c_2>(1+\alpha)\zeta$, its weighted multiplier is below $1/2$ after increasing $L_0$. Any interval meeting at most two pieces has weighted multiplier at most $A N^2$ by the tests. This proves the multiplier bound to $b_J$. Summing the $U_j$, with the top term included twice, gives $Q=O(A\sqrt N)$ up to $b_J$.

For the correction, the top window gives $Z_i\le H$ up to $b_1$. For $i\in[b_j,b_{j+1}]$, $1\le j<J$, the previous window gives $Z_{b_{j-1},i}\le H$. Moreover
$$
 W_{b_{j-1},i}\le 2X_j V_j/X_{j-1}<1/2.
$$
The affine composition identity yields $Z_i\le2H$ by induction over pieces.

Now $y_{b_J}\le2^{\alpha L_0}$. From this finite set of possible values the time to the first global minimum and the height up to that time have a finite maximum depending on $L_0$, by well-ordering alone. If necessary truncate the previous path earlier at its first global minimum. For a remaining tail the correction is at most the actual height, and its contributions to length, imbalance and $R_\kappa$ are bounded in terms of $L_0$. First fix $L_0,A$, let $N$ grow, then increase the two fixed constants in (22). We have proved the first four assertions of (20).

Finally the states before $\tau_x$ are distinct. An earlier repetition would already have traversed the period containing the minimum. Thus the accumulated logarithmic correction
$\sum_{i<\tau_x,\ y_i\ {\rm odd}}\log_2(1+1/(3y_i))$
is $O(1+\log(1+\tau_x))$ by the harmonic sum. Taking logarithms of the exact product at $\tau_x$, the bound on $Q$ first gives $\tau_x=O_{\mathbb P}(n)$ by absorbing that logarithm. The bound on $m(x)$ then gives the last assertion in (20), as in CG (23). The dyadic estimates imply the assertions on $[1,X]$ by enlarging the last partial octave and summing over smaller octaves. This proves (20).

## 6. The longest interval with insufficient contraction

For any fixed $b>0$ define
$$
 \Lambda_b(x)=\max\{i-s:0\le s<i\le\tau_x,\ W_{s,i}>b\},
$$
where the maximum of the empty set is zero. Put
$$
 \alpha_* = 1/\gamma,\qquad \chi=1-H_2(\alpha_*)>0,\qquad
 a_n=\frac{\log_2 n-\tfrac12\log_2\log_2 n}{\chi}\quad(n\ge2).
$$
Then, in natural density,
$$
 \boxed{\displaystyle \Lambda_b(x)=a_n+O_{\mathbb P,b}(1).}
 \tag{24}
$$
The same assertion holds for $\ge b$ in the definition. This concerns the subinterval criterion in CG, not a necessary condition for its algorithm to succeed.

### 6.1. Upper tail

In independent fair bits, a length $l$ interval passes $W>b$ precisely when the odd count is at least $\lfloor\alpha_*(l+\log_2 b)\rfloor+1$. The binomial point bound from Stirling's formula and the geometric ratio of successive probabilities above this threshold give
$$
 p_l(b)=\Pr(W>b)\asymp_b l^{-1/2}2^{-\chi l}
 \tag{25}
$$
for large $l$. At any fixed threshold the change for $\ge$ is at most a bounded number of lattice steps. The probability of any such interval of length at least $L$ in a window of $K_j$ bits is at most $C_b l_j L^{-1/2}2^{-\chi L}$ by summing over lengths and starting positions.

Use §5 with one extra test forbidding such an interval in each window. For intervals meeting at least three pieces (23) bounds the multiplier by $2^{-(c_2-(1+\alpha)\zeta)L_0}$, which can be made smaller than any given $b$. The union of the new window errors, including parity discrepancies and the transfer (15), is
$$
 O_b\!\left(\sqrt{N L^{-1/2}2^{-\chi L}}+2^{-c_1 L_0}\right).
$$
For $L=\lceil a_n+u\rceil$ this is $O_b(2^{-\chi u/2})+O(2^{-c_1 L_0})$ as $N\to\infty$ on an octave, for fixed $u>0$.

To include the finite tail after $b_J$, first choose $L_0,A$ for (22). Let $T_0,G_0\ge1$ bound the length and the maximum multiplier on every subinterval of that tail. Use the new window tests before $b_J$ at length $L-T_0$ and threshold $b/G_0$. Although $G_0$ may depend on $L_0$, the discrepancy and $Y^{-\eta}$ terms in the transfer are independent of this threshold. An interval crossing $b_J$ with $L-T_0$ or more preceding steps must begin in a piece whose rank tends to infinity with $N$. Indeed the total length of all pieces of bounded rank is bounded by the geometric sum of their $K_j$. If it meets at least three pieces before $b_J$, the first complete intermediate rank also tends to infinity, so the product in (23) is eventually below $b/G_0$. The other intervals are covered by the new tests or lie entirely within the finite tail. Letting $u$ grow for the fixed $L_0,A$ proves the upper bound.

### 6.2. Lower tail

Use the first $K=\lfloor N/3\rfloor$ independent fair bits of a uniform start on the octave. We may assume $\tau_x\ge K$ at a cost $o(1)$, since otherwise $m(x)\ge2^{N-K}$ contrary to (20). Count the length $L=\lfloor a_n-u\rfloor$ windows satisfying $W>b$ among these $K$ bits. If $I_s$ is the indicator at $s$, then for $1\le j<L$
$$
 \mathbb E(I_s I_{s+j})\ll_b p_L(b)e^{-c_3 j}.
 \tag{26}
$$
In fact, conditional on the first window passing, the excess of its odd count over the threshold has a geometric upper tail uniformly in large $L$. This follows from the same ratio as in (25). Conditional on the count, the first $j$ bits removed by the shift have hypergeometric sum with mean at least $(\alpha_*-O_b(1/L))j$. The $j$ new bits are independent with mean sum $j/2$. Take $\Delta=(\alpha_*-1/2)/5$. Except with probability $O_b(e^{-c_3j})$, the excess is less than $\Delta j$, the removed sum is at least $(\alpha_*-\Delta)j$, and the new sum is at most $(1/2+\Delta)j$. These estimates follow from the geometric bound and Hoeffding's inequalities for sampling without replacement and for independent bits. The second window must then fail. This proves (26).

Nonoverlapping windows are independent. Thus the variance of the count is at most a constant times its mean, which is comparable to $2^{\chi u}$ for large $N$ at fixed $u$ by (25). Chebyshev's inequality bounds the probability of no such window by $O_b(2^{-\chi u})$. This proves the lower tail, and the same octave summation as in §5 gives (24).

### 6.3. Application to the parallel clock

For the sufficient condition of CG §2 one may take **any** integer $L=a_n+\omega(1)$ with $L=O(\log n)$, keeping its correction budget $C=L+8$. For a simple logspace-uniform choice take
$$
 L=32\,\lceil\log_2(2n)\rceil .
$$
Indeed $\gamma<8/5$ gives $\alpha_*>5/8$, and the binary entropy bound $1-H_2(t)\ge2(t-1/2)^2/\log 2$ gives $\chi>1/32$. Thus $L-a_n\to\infty$, and with probability $1-o(1)$ every interval of length $L$ ending by the global minimum has multiplier at most $1/2$. The other sufficient conditions of CG follow from (20). This only reduces the sufficient look-ahead constant. It leaves both the circuit size order and its one-sided correctness unchanged.
