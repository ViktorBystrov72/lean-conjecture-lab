# Typical shifts and an arcsine law for finite Collatz labels

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_t(x)$ count odd inputs in the first $t$ shortcuts. For two inputs $x,x'$ put
$$
 G_t=u_t(x')-u_t(x),\qquad J_t=|G_t|,\qquad
 L_t=\{(u_t(x),T^t x)\ne (u_t(x'),T^t x')\}.
$$
A pair is live on $L_t$. Equality of the labels persists. We use two experiments.

* **Fixed shift.** Take $x$ with independent fair low bits and $x'=x+a$, for an integer $2^r\le a<2^{r+1}$. Write $g_t(a)=\mathbb E J_t$ and $g(a)=\lim_t g_t(a)$.
* **Two completions.** Take $x=2^r H+b,\ x'=2^r H+b'$ with $b,b'$ independent uniform residues in $[0,2^r)$ and $H$ an independent common input with fair low bits. Use $g_t^*=\mathbb E J_t,\ g^*=\lim_t g_t^*$.

The limits exist by the argument below. The finite statistics through $N\ge r$ have exactly the same laws if $x$ in the first experiment is uniform on the integers in $[2^N,2^{N+1})$, or if $H$ in the second is uniform on $[2^{N-r},2^{N-r+1})$. Indeed the first $N$ parities depend only on the low $N$ bits. When the final counts agree, the difference of positions is independent of the common higher bits. This also accounts for carries in the fixed shift experiment.

Set
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
 n=\lfloor r/\sigma\rfloor,\qquad
 A_{r,N}=\frac2\pi\arcsin\sqrt{\min(1,r/(\sigma N))}.
$$
All asymptotics refer to $r\to\infty$. Constants are absolute. The logarithm in error terms may use any fixed base greater than one.

**Theorem 1.** For every shift in this octave,
$$
 g(a)\le \sqrt{(r/\sigma-v_2(a))/\pi}
                    +O\big(\sqrt{r/\log r}\big).                       \tag{1}
$$
Except for a fraction $O(\exp(-c\sqrt r/\log r))$ of these shifts,
$$
 g(a)=\sqrt{r/(\pi\sigma)}+O\big(\sqrt{r/\log r}\big).                 \tag{2}
$$
The same formula holds for $g^*$. All three assertions hold also at the finite time $n$.

There is a conditional version. Fix the low residue $a\equiv b_0\bmod 2^k$, with $0\le k\le r$. Let $S$ be a simple symmetric walk from zero independent of $x$ and put
$$
 D_{r,k}(b_0)=\mathbb E\left|
     u_k(x+b_0)-u_k(x)+S_{\lfloor(n-k)/2\rfloor}\right|.
$$
This quantity plus $O(\sqrt{r/\log r})$ is an upper bound on $g(a)$ throughout the class. If $k\le \sigma r$, then
$$
 g(a)=D_{r,k}(b_0)+O\big(\sqrt{r/\log r}\big)                         \tag{3}
$$
outside the same exceptional **fraction of the class** as in (2), uniformly in $b_0,k$.

**Theorem 2.** Uniformly in $N\ge r$, in the two-completion experiment and for every fixed shift outside the exceptional set of (2),
$$
 \boxed{\displaystyle
 \Pr(L_N)=A_{r,N}\left(1+O\big((\log r)^{-1/4}\big)\right).}            \tag{4}
$$
The same estimate holds for $\Pr(G_N\ne0)$. For **every** shift in the octave, the right side of (4) is an upper bound. When $N\ge 2n$ the exponent $-1/4$ can be replaced by $-1/2$. The exceptional set does not depend on $N$.

In particular for $r=o(N)$ the leading term in (4) is $(2/(\pi\sqrt\sigma))\sqrt{r/N}$. This is a probability for finite labels. In both octave experiments neither start can reach 1 before $N$, since $T(y)\ge y/2$ for positive $y$. Hence (4) bounds the probability of disagreement of eventual first-visit clocks, including a failure symbol for nonarrival. The reverse implication from finite disagreement need not hold. See [Prefix error](prefix-error.md) (PE), in particular (11) and §5.4, for separate estimates requiring joint success. Together with (2) those estimates give, for typical fixed shifts and $r\le c_0 N$ with $c_0>0$ small enough, probability of order $\sqrt{r/N}$ that both starts reach 1 and their first-hit odd counts differ by at least $c_1\sqrt N$ for a suitable $c_1>0$.

**Inputs and scope.** We use [A Fourier estimate for the clock of a Collatz pair](shift-spectrum.md) (SP) and [A universal return law for late Collatz pairs](shift-entrance.md) (SE). In SE we need (5), (15), (24) and the small-gap estimate (20), or equivalently for our purposes the survival statement at zero threshold in §6. We give a proof of (4) also via the single descent estimate SE (26). The pair method and survival estimates for shifts are developed in the preprints by D. Leen, [Exact rates in Collatz synchronization](https://doi.org/10.5281/zenodo.23268751) and [Late synchronization and the geometry of Collatz families](https://doi.org/10.5281/zenodo.23268753). The latter includes the leading survival asymptotic for moving integer offsets with $\log(1+|a|)=o(N)$ in terms of the expected number of departures. PE §5.3 already gives a large family of shifts of the maximal order. Our aim is the leading constant for the metric, the transition when $r$ and $N$ are comparable, and a path description. The arguments for the two theorems concern fair binary digits and require no hypothesis about convergence of integer orbits. The manuscripts cited as inputs and the present results should be treated as research arguments. No formal verification or external review is claimed.

## 1. The remaining displacement at the cut

For a branch $y$ write
$$
 Z_t(y)=T^t y-2^{-t}3^{u_t(y)}y .
$$
This is a nonnegative real rational depending just on its parity word, even when $y$ is given by fair binary digits. The updates are $Z/2$ and $(3Z+1)/2$ with equal marginal probabilities, conditional on the branch's own past. Thus
$$
 \sup_t\mathbb E\sqrt{Z_t(y)}\ll1,\qquad
 0\le Z_t(y)\le (3/2)^t-1.                                       \tag{5}
$$
Indeed the coefficient in the square-root recurrence is at most $(1+\sqrt3)/(2\sqrt2)<1$. Each branch has fair independent parities by the odd coefficient of the unused digits.

At any $t\ge r$ condition on the input digits already used, including $b,b'$ in the second experiment. Order the branches by count, with an arbitrary tie rule. Write their positions as $X,3^j X+R$ for $j=J_t$. Here the lower-count position $X$ has fresh fair bits and $R$ is a fixed integer. The affine formulas give
$$
 |R|/3^j\le 2^{r+1}3^{u_{\rm lo}}2^{-t}+Z_t(x)+Z_t(x'),             \tag{6}
$$
where $u_{\rm lo}$ is the smaller count. We used $|x'-x|\le2^{r+1}$.

At $t=n$, put $B=1+\log_2(1+|R|/3^j)$. Then
$$
 B\ll n,\qquad \mathbb E B\ll\sqrt n .                              \tag{7}
$$
For the first term of (6) its logarithm is at most $O(1)+\gamma(u_n(x)-n/2)$. The expected positive part is $O(\sqrt n)$ by the binomial variance. The two other terms have bounded expected logarithms by (5).

In both experiments the signed count gap is a martingale. At a step with different parities it moves by a fair sign, and on other steps it stays still. Before $r$ in the two-completion experiment the two fresh parity bits are independent. At every other step the fact of a difference is known from the past by the affine representation. A **departure** is a step with different parities from equal counts. The increase in the mean absolute gap equals the probability of a departure. Thus the limiting means exist, possibly a priori infinite. By SE (5), (15), conditionally at time $n$ the expected number of remaining departures is
$$
 F(j,R)=h(j,R)-j\ll\sqrt B ,
$$
where $h$ is the limiting mean absolute gap from this state. At $(0,0)$ take $h=F=0$. Consequently
$$
 0\le g(a)-g_n(a)\ll n^{1/4},\qquad
 0\le g^*-g_n^*\ll n^{1/4}.                                      \tag{8}
$$

## 2. Activity and long waits at zero

Put $A_t={\bf1}_{\{\text{different parities at step }t\}}$ and
$$
 M_l=\sum_{t<l} A_t,\quad
 V_l=\sum_{t<l}{\bf1}_{J_t>0},\quad
 R_l^0=\sum_{t<l}{\bf1}_{J_t=0}A_t .
$$
Use $R_l^0$ only for a count of departures. In either experiment, except on a set of probability $O(n^{-12})$,
$$
 R_n^0\ll \sqrt{n\log n}.                                       \tag{9}
$$
In fact $R_n^0=J_n-\sum_{t<n}\operatorname{sgn}(G_t)(G_{t+1}-G_t)$, with sign zero at zero. Apply the bounded-difference martingale inequality to the signed gap and to the displayed sum.

In the fixed shift experiment SP (1) gives
$$
 \max_{l\le n}|2M_l-V_l|\ll n/\sqrt{\log n}                       \tag{10}
$$
outside a set of probability $O(e^{-c\sqrt n})$. In the two-completion experiment we use (10) for differences from $r$, conditional on the history at $r$. Indeed $n-r\asymp n$, the initial gap is at most $r$, and the offsets are arbitrary. Before $r$ the indicators are independent Bernoulli variables of mean $1/2$, so
$\max_{l\le r}|2M_l-l|\ll n/\sqrt{\log n}$ with the same probability bound. The same estimates hold through $\lfloor Cn\rfloor$ for each fixed $C\ge1$, changing the constants.

We next bound time at zero, allowing an exceptional set of shifts. Let
$$
 m=\lfloor\sqrt r/\log r\rfloor,\qquad H_0=\lceil r^{3/4}\rceil.
$$
Consider a $t$ at which $J_t=0$ and the next $m$ parity letters coincide on the two branches. Call this event $E_t$. First choose $a$ uniformly in the octave subject to $a\equiv b_0\bmod 2^k$ with $k\le\sigma r$, independently of $x$.

* For $k\le t\le r-m$, fix $x$ and the low $t$ bits of $a$. The next $m$ bits of $a$ are uniform. The second position at $t$ therefore ranges uniformly modulo $2^m$, by its odd coefficient. Its next $m$ parities give a bijection on these residues. Hence $\Pr(E_t)\le2^{-m}$.
* For $r+H_0\le t\le n-H_0$, let $u=u_t(x)$ and $W=3^u2^{-t}$. Outside a set of probability $O(e^{-c\sqrt r})$ we have $|u-t/2|\le c_2 H_0$ for a sufficiently small fixed $c_2>0$. It follows that
$$
 2^k W\le1,\qquad 2^r W\ge 2^{2m},                              \tag{11}
$$
since $\log_2 W=-\sigma t+\gamma(u-t/2)$. On $E_t$ the position difference is a multiple of $2^m$, by the parity bijection. It equals $aW+Z_t(x+a)-Z_t(x)$. By (5), except for probability $O(2^{-m/4})$, this implies
$$
 \operatorname{dist}(aW,2^m\mathbb Z)\le 2^{1+m/2}.               \tag{12}
$$
For fixed $x$ obeying (11), the progression of all $aW$ in the class has step $2^kW\le1$ and length, measured as the number of terms times the step, at least $2^{2m}$. In each period of length $2^m$ the permitted part has length $O(2^{m/2})$ in at most two intervals. Counting progression points in these intervals, including the two possibly incomplete periods, gives fraction $O(2^{-m/2})$. This counting ignores all other restrictions on $a$.
* In the two-completion experiment only the second range is needed. Conditional on $x$, the difference $b'-b$ ranges through an interval of $2^r$ consecutive integers, and (11) with $k=0$ gives the same estimate. The two applications of (5) are marginal, before any conditioning on $x$.

A union bound over the indicated times gives probability $O(e^{-c m})$. In the fixed shift experiment apply Markov's inequality to the conditional probability given $a$. By decreasing $c$, outside a fraction $O(e^{-cm})$ of the class the same probability bound holds for the remaining randomness in $x$. In particular, for $k=0$ we fix one such exceptional set for all subsequent conclusions. Call shifts outside it typical.

When no indicated $E_t$ occurs, every zero time in the inspected ranges is followed by a departure within $m$ steps, counting the current step as the first one. Each departure accounts for at most $m$ such times. By (9) the number of zero times in $[k,n)$ in the fixed shift case, or $[r,n)$ for two completions, is therefore
$$
 O(H_0+m+mR_n^0)=O(n/\sqrt{\log n}) .
$$
We conclude from (10) that, for all shifts outside the exceptional fraction of the class and with error probability $O(n^{-12})$,
$$
 \max_{k\le l\le n}|2(M_l-M_k)-(l-k)|\ll n/\sqrt{\log n}.         \tag{13}
$$
For two completions (13) holds with $k=0$. For **every** fixed shift and $0\le k\le r$ the upper inequality in (13) follows from (10) alone, with the absolute value removed.

## 3. Stopping in active time

From time $k$ in the fixed shift experiment supply one independent stream for active signs and another for inactive choices. The past determines which stream to use. We can reveal the entire inactive stream initially for the purpose of counting active moves. After $i$ active signs we can determine whether there is a next active step before $n$, without inspecting the next sign. Thus $K=M_n-M_k$ is a bounded stopping time for the active walk with this enlarged initial information. For two completions take $k=0$ and also supply in advance the independent indicators before $r$. These indicators and the successive conditional signs generate two independent parity words there. In particular no conditioning on the number of moves at the end of the experiment is needed.

Let $d_0=\lfloor(n-k)/2\rfloor$, $e=\lceil C n/\sqrt{\log n}\rceil$ and $d_\pm=d_0\pm e$. For large $n$, $d_-\asymp n$ since $k\le r$. The submartingale $|G_k+S_i|$ has conditional expected one-step increase $\mathbf1_{S_i=-G_k}$. Conditional on the history at $k$, the expected increase at a deterministic $i\ge d_-$ is $O(n^{-1/2})$ by the free walk atom bound. Stop between $d_-$ and $d_+$ by clipping $K$ to these endpoints. Optional sampling puts the resulting expectation between the deterministic expectations at the endpoints. On (13) clipping changes nothing for sufficiently large $C$, and elsewhere it costs $O(n)$ per path. Hence
$$
 \mathbb E J_n=\mathbb E |G_k+S_{d_0}|+O(\sqrt{n/\log n})             \tag{14}
$$
in the two-sided cases of (13). With just the upper inequality, clip $K$ only from above and use optional sampling at $d_+$ to get the corresponding upper bound in (14).

The gap at $k$ depends on $a$ only through $b_0$. Formula (8) gives (3) and its upper bound. For $k=v_2(a)$ we have $G_k=0$, and the simple-walk identity $\mathbb E|S_i|=\sum_{l<i}\Pr(S_l=0)=\sqrt{2i/\pi}+O(1)$ follows from Stirling's formula. This proves (1). Taking $k=0$ in (14) yields (2) and its two-completion counterpart. $\square$

## 4. A comparison at a specified date

We will need more than an upper bound on the number of active steps. An adaptively chosen earlier endpoint of a walk can have a larger upper tail than a deterministic endpoint. The following construction supplies a pointwise upper bound while keeping a nearly deterministic number of moves.

In the fixed shift case start a reflected walk $Y_0=0$ with update
$$
 Y_{i+1}=\max(0,Y_i+\xi_{i+1})
$$
at each of these times.

1. At every active step with $J_t>0$ use the fair sign $\xi=J_{t+1}-J_t$.
2. At every departure use a fresh independent sign.
3. Among the inactive steps with $J_t=0$, make one update at every second such step, with a fresh independent sign.

The signs at the selected updates are independent and fair. One can use an independent stream for all updates, along with a separate stream for the remaining pair choices, including the actual direction of each departure. The decision to make an update and its type precede the sign. Thus the total update count $K'$ through $n$ is a stopping time for the update stream when the remaining stream is exposed in advance, just as in §3. Induction on calendar time gives
$$
 J_n\le 1+Y_{K'},\qquad
 K'=M_n+\left\lfloor(n-V_n-R_n^0)/2\right\rfloor .
$$
At positive gap a move changes the two by the same sign before reflection, and on a step from zero the new gap is at most one. By (9), (10), outside probability $O(n^{-12})$ one has $|K'-\lfloor n/2\rfloor|\le e$ for a sufficiently large constant in $e$, for every fixed shift.

Let $Z$ be a centered Gaussian of variance $n/2$ and set $f_l(x)=\operatorname{erf}(x/\sqrt l)$ for $x\ge0$, $l>0$, where $\operatorname{erf}(s)=2\pi^{-1/2}\int_0^s e^{-v^2}\,dv$. We claim that for typical shifts and for two completions,
$$
 \begin{split}
 \sup_{z\ge0}|\Pr(J_n>z)-\Pr(|Z|>z)|&\ll(\log n)^{-1/4},\\
 |\mathbb E f_l(J_n)-\mathbb E f_l(|Z|)|
 &\ll \sqrt{n/l}\,(\log n)^{-1/2}\qquad(l\ge n).                 \tag{15}
 \end{split}
$$
For every shift both bounds hold in the upper direction, removing the absolute values. For the two-sided first estimate use $J_n=|S_{M_n}|$ and (13) with $k=0$. For the upper version use $1+Y_{K'}$. At a deterministic time $i$, the reflected walk has the law of the maximum of a simple walk through $i$, by reversing increments in $S_i-\min_{j\le i}S_j$. For every positive integer $v$, the reflection principle gives
$$
 \Pr(Y_i\ge v)=\Pr(S_i\ge v)+\Pr(S_i\ge v+1).
$$
Thus its tails differ from those of $|S_i|$ by at most a single atom and both laws have largest atom $O(i^{-1/2})$.

Take $d_0=\lfloor n/2\rfloor$ and $d_\pm=d_0\pm e$ in what follows. From $d_-$ to $d_+$ the absolute walk varies from its initial value by at most the maximum absolute partial sum of the intervening signs. The reflected walk varies by at most twice that quantity, by the running minimum formula. This bound is independent of the process through $d_-$ and has expectation $O(\sqrt e)$ by the maximal inequality. Hence changing the time from $d_0$ to any point in the window affects a tail test only within a random interval about its threshold of expected length $O(\sqrt e)$ at $d_-$. The atom bound costs $O((1+\sqrt e)/\sqrt n)$, also allowing for the added unit in the upper comparison. The exceptional event costs $O(n^{-12})$. The ordinary normal approximation at $d_0$ proves the first estimate. The same proof works at times $r\le N\le n+n^{3/4}$ with $n/2$ in the Gaussian variance replaced by $N/2$ and with the original error size. For $N\le n$ use (13) at $N$, and for $N>n$ the additional moves are at most $n^{3/4}$. We need this last observation only in the two-sided cases.

For the second estimate use the stopped walks of §3 and of this section, clipped to $[d_-,d_+]$. At a strictly positive level the conditional drift of $f_l$ on either the absolute or reflected walk is bounded in absolute value by $C/l$ by the second derivative. At zero it is $O(l^{-1/2})$. Telescoping the conditional drifts from $d_-$ to the clipped time and also to $d_0$ gives a bound
$$
 O\left(e/l+e/\sqrt{nl}\right)\ll \sqrt{n/l}/\sqrt{\log n}
$$
by the deterministic atom bound. Undoing the clipping costs $O(n^{-12}n/\sqrt l)$ by the derivative bound. Adding one costs $O(1/\sqrt l)$.

For completeness, replacing the deterministic value of either walk by $|Z|$ here costs $O(\sqrt{\log n}/\sqrt l)$. The distribution functions differ by $O(n^{-1/2})$ by the reflection identity and Berry–Esseen, including the rounding of $d_0$. Integrate this bound against $f_l'$ up to $C\sqrt{n\log n}$, then use the Gaussian and simple-walk exponential tails beyond this point, choosing $C$ large. This proves (15).

## 5. Survival and the arcsine formula

Let $N=n+l$ with $l\ge n^{3/4}$. Condition at $n$ as in §1. We claim that in either experiment, for all shifts, and for $P_N$ denoting either $\Pr(L_N)$ or $\Pr(J_N>0)$,
$$
 P_N=\mathbb E f_l(J_n)
       +O\left(\min(1,\sqrt{n/l})\,(\log n)^{-1/2}\right).          \tag{16}
$$
Indeed on $l\ge C B$ use SE (24), and for the positive-gap probability also SE (20) at zero. The result differs from $f_l(h(j,R))$ by
$$
 O\left(B/l+f_l(h(j,R))(\log l)^{-1/2}\right).
$$
The probability of the omitted set $l<CB$ and the mean of the first error term are both $O(\sqrt n/l)$ by (7). Since $\mathbb E J_n^2\le n$ by the martingale increments, (8) gives $\mathbb E h(j,R)\ll\sqrt n$. Finally replacing $h$ by $J_n$ costs $O(n^{1/4}/\sqrt l)$ by the derivative bound and (8). All these errors fit in (16).

There is an alternative using just the first descent and the elementary estimates in SE §§1–2. From height $j>0$, survival to $l$ without reaching zero has probability $f_l(j)+O((\log l)^{-1/2}\min(1,j/\sqrt l))$ by SE (26) at zero threshold. Take the descent time $\tau=0$ if $j=0$. The chance of a first zero in $((1-\epsilon)l,l]$ is $O((\epsilon+(\log l)^{-1/2})\min(1,j/\sqrt l))$ by differencing this estimate, with integer rounding and $\epsilon=n^{-1/8}$. At an earlier zero the conditional probability of remaining live is at most $C\sqrt{1+\log(1+|R_\tau|)}/\sqrt{\epsilon l}$ by SE (13). By SE (8) and concavity,
$$
 \mathbb E\big[\sqrt{1+\log(1+|R_\tau|)}\mid j,R\big]\ll\sqrt B .
$$
In detail, the expected $\sqrt{|R_\tau|}$ is $O(1+\sqrt{|R|/3^j})$, and $\log(1+|d|)\le2\log(1+\sqrt{|d|})$. The same bound holds for $j=0$. Thus the early-zero term is $O(n^{1/4}/\sqrt{\epsilon l})$ after averaging, which also suffices for (16). This argument only needs the zero-threshold case of the descent estimate, directly from SP (1) by comparison with simple-walk hitting times.

For $l\in[n^{3/4},n]$, integrate the first bound in (15) against $f_l'$. For $l\ge n$ use its second bound. With the respective error terms and directions, the main quantity in (16) becomes
$$
 \mathbb E f_l(|Z|)
 =\Pr\{|\sqrt l\,Z_2|\le |\sqrt n\,Z_1|\}
 =\frac2\pi\arctan\sqrt{n/l}
 =\frac2\pi\arcsin\sqrt{n/N},                                    \tag{17}
$$
where $Z_1,Z_2$ are independent standard normals. This follows by rotational symmetry. The expression is comparable to $\min(1,\sqrt{n/l})$. Replacing $n$ in the numerator of the arcsine by $r/\sigma$ changes the angle by a relative $O(n^{-1/2})$ at most, by direct differentiation for $N\ge2n$ and the square-root continuity at one otherwise.

For $r\le N\le n+n^{3/4}$ we have $A_{r,N}=1+O(n^{-1/8})$. The first comparison of §4 at time $N$ gives $\Pr(J_N>0)=1+O((\log n)^{-1/4})$ in the two-sided cases. This is a lower bound for $\Pr(L_N)$. The upper bound one applies throughout. This proves Theorem 2. $\square$

## 6. The limiting path

For a sequence of typical shifts or for two completions let $\mathcal T=\inf\{t:L_t^c\}$ be the absorption time in the fair-bit experiment. Write $B_s^0$ for standard Brownian motion and
$$
 \mathcal H=\inf\{s\ge1:B_s^0=0\}.
$$
With linear interpolation of the gap and uniform convergence on compact intervals as the path topology,
$$
 \left(\left(\frac{G_{ns}}{\sqrt{n/2}}\right)_{s\ge0},
                  \frac{\mathcal T}n\right)
 \ \Longrightarrow\
 \left((B_{s\wedge\mathcal H}^0)_{s\ge0},\mathcal H\right).         \tag{18}
$$

To see this let $\tau_n=\inf\{t\ge n:J_t=0\}$. Use the active stream of §3 from time zero. The interpolated active walk $S_{ns/2}/\sqrt{n/2}$ converges to standard Brownian motion by the invariance principle. The start of the test for the first zero in active time is $2M_n/n\to1$ in probability by (13). The first-zero map after this test time is almost surely continuous at the limiting path and time. Indeed $B_1^0\ne0$ almost surely, it has a fixed nonzero sign on each closed subinterval from 1 strictly before the hit, and it takes both signs arbitrarily soon after the hit by the strong Markov property. The hit is finite almost surely. The walk has unit increments, so a crossing of zero in its interpolation includes a lattice hit.

Up to $\tau_n$, the calendar time change $2M_t/n$ differs from $t/n$ by $o_{\mathbb P}(1)$ uniformly through each fixed multiple of $n$. This uses (13) up to $n$ and (10) thereafter, since every intervening gap is positive. At a nonzero gap the next active step is almost surely finite by SP (7). Hence the first walk zero at or after $M_n$ corresponds to $\tau_n$. More explicitly on a bounded interval, if no hit has occurred by its end, the first active zero cannot precede the scaled endpoint by more than the time-change error. Applying this on increasing compact intervals gives joint convergence of $\tau_n/n$ and the path stopped there to the right side of (18).

After $\tau_n$ the nonnegative submartingale $\mathbf1_{\{\tau_n\le t\}}J_t$ has terminal expectation on each finite horizon bounded by the expected number of departures from $n$ onward. This is $O(n^{1/4})$ by (8). Its maximum divided by $\sqrt n$ converges to zero in probability. The unrestricted path has the same limit. Finally $\Pr(J_n=0)=o(1)$ by (15), and otherwise $\mathcal T\ge\tau_n$. Theorem 2 gives the same limiting distribution for $\mathcal T/n$ as for $\tau_n/n$, by (17) or Brownian reflection. For dates below $r$ use monotonicity of survival. These ordered variables thus differ by $o_{\mathbb P}(1)$ after scaling, since any joint subsequential limit has ordered coordinates with identical laws. This proves (18).

The path and absorption time in (18) refer to a continuing supply of fair input bits. The identification with integer octaves at the beginning of this paper is a finite-horizon statement. Extending it beyond the available digits of a fixed integer would require another argument.

## 7. Fixed low digits in the survival estimate

There is a version of Theorem 2 parallel to (3). For a fixed low residue $b_0\bmod 2^k$ with $0\le k\le r$ use an independent standard normal $Z_0$ and set
$$
 Z_{n,k}=u_k(x+b_0)-u_k(x)+\sqrt{(n-k)/2}\,Z_0,\qquad
 A_{r,N,k}(b_0)=
 \begin{cases}
  1,&N\le n,\\
  \mathbb E f_{N-n}(|Z_{n,k}|),&N>n.
 \end{cases}
$$
Then (4) holds with this new main term in the upper direction throughout the class, and in both directions outside the exceptional fraction of (3) when $k\le\sigma r$. The two error exponents have the same ranges as before. In particular, taking $k=v_2(a)$ gives a uniform upper bound with the main term
$$
 \frac2\pi\arcsin\sqrt{(n-k)/(N-k)}\quad(N>n),
$$
and main term one otherwise.

For the two-sided comparison start the walk at $G_k$ and use the window of §3. For the upper comparison start the reflected walk at $j=J_k$, counting only updates from $k$ onward. Equation (10) applied at both endpoints and (9) put this updated count within $e$ of $\lfloor(n-k)/2\rfloor$. For deterministic $i$ from level $j$, reversal and reflection give
$$
 \Pr_j(Y_i\ge v)=\Pr(S_i\ge v-j)+\Pr(S_i\ge v+j+1)
 \qquad(v\ge1).
$$
Indeed after reversal the event tests the maximum of $j+S_i$ and $\max_{l\le i} S_l$. Reflecting the paths reaching $v$ but ending below $v-j$ gives the second term. This differs from the corresponding tail of $|j+S_i|$ by at most one atom. All atom and drift bounds of §4 remain uniform, since $n-k\asymp n$. For the integrated normal approximation, one may first compare the signed laws centered at $j$ on $[j-C\sqrt{n\log n},j+C\sqrt{n\log n}]$ with their tails outside and use the Lipschitz test $f_l(|\cdot|)$. The reflection correction costs $O(l^{-1/2})$ by summing the individual atom discrepancies against test increments. This proves (15) with $Z_{n,k}$. In the two-sided short-horizon comparison $N-k\gg n$ for every $N\ge r$ since $k\le\sigma r$.

For $l=N-n>0$, the new main term is comparable to $\min(1,\sqrt{n/l})$. Its lower bound follows since translating a centered normal decreases its mass in every symmetric interval, and its upper bound from $\mathbb E G_k^2\le k$. When $l\le n^{3/4}$ it is at least $1-O(n^{-1/8})$ by (17) with $n-k$ in place of $n$. Thus the comparison with (16) proves the assertion in every range.
