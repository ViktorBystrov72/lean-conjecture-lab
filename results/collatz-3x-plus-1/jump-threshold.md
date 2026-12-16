# The jump needed by a parallel first-arrival certificate

We determine the typical minimum jump in the state graph of
[the exact-clock test, §2](balanced-clock.md). We use the full
first-arrival layer and the transfer estimates of
[A Brownian bridge at an exact first-arrival clock](full-clock-law.md),
abbreviated FCL. All logarithms without subscripts are natural.

## 1. Three thresholds

Let $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$.
Write $u_i$ for the odd input count before time $i$, and put
$$
 W_i=3^{u_i}2^{-i},\qquad Z_i=T^i x-W_i x,\qquad
 q=\log_3 2,\qquad I=q\log(2q)+(1-q)\log(2(1-q))>0.
$$
Fix $0<b\le1/4$. Give equal probability to all positive starts in
$$
 \mathcal D_d(b)=\{x\in\mathbb N:(1-b)(4/3)^d<x<(4/3)^d,\quad
             \text{first visit to 1 at }2d,\quad u_{2d}=d\},
$$
where time is measured in shortcuts. At $b=1/4$
this takes **every** start with $\lceil\log_{4/3}x\rceil=d$ and
these two first-arrival clocks. The ordinary first visit is at $3d$.

Use a list of possible triples $(i,a,c)$ representing
$\lfloor x3^a/2^i\rfloor+c$, for $0\le i\le2d$, $0\le a\le i$
and $0\le c\le H$, discarding zero values. Each link follows
at most $L$ shortcuts to the next listed state with updated odd
count, giving priority to the first visit to 1. A premature visit,
a missed link or a wrong terminal count prevents acceptance.
Both $H$ and $L$ are positive integers.

* Let $J_d$ be the least $L$ accepted by the original rule $H=L+1$.
* Let $J_d(H)$ be the least $L$ accepted at a separately prescribed cap $H$.
* Let $S_d$ be the least $L$ for which every length-$L$ piece
  has $W_{i+L}/W_i\le1/2$, the sufficient condition from that test.

Then
$$
 \begin{aligned}
 J_d&=\frac{\log d-\tfrac52\log\log d}{I}+O_{\mathbb P}(1),\\
 J_d(H)&=\frac{\log(d/H)-\tfrac32\log\log(d/H)}{I}
                                    +O_{\mathbb P}(1),\\
 S_d&=\frac{\log d-\tfrac12\log\log d}{I}+O_{\mathbb P}(1).
 \end{aligned}
 \tag{1}
$$
The middle line holds uniformly for $H_0\le H\le d^{1-\epsilon}$
with $H_0$ an absolute constant and any fixed $0<\epsilon<1$.
For each line, writing $M$ for the variable and $m$ for its
displayed center,
$$
 \limsup_{d\to\infty}\Pr(|M-m|>y)\ll_{b,\epsilon} e^{-Iy}
                    \qquad(y\ge0).
 \tag{2}
$$
This concerns the random start, with no randomization in the test.
In particular a **constant** number of possible corrections per
pair $(i,a)$ suffices for a logarithmic jump with probability
tending to one. Section 7 reduces the number of pairs as well.
Section 8 gives the same thresholds with $d$ replaced by the bit
length for the set of all convergent inputs in a binary interval.

**Exact failure criterion.** At time $i$ the real state on the
true orbit must use $a=u_i$ and the unique integer $c=\lceil Z_i\rceil$.
Every reached link follows that orbit. List the times 0 and $2d$
together with the intermediate times satisfying $Z_i\le H$.
The terminal need not be represented because a first visit has
priority. The links succeed exactly when all gaps in this list
are at most $L$. Thus failure on $\mathcal D_d(b)$ is precisely
$$
 \exists i,\quad 1\le i\le 2d-L,\qquad
            \min_{0\le j<L} Z_{i+j}>H.
 \tag{3}
$$
This criterion is monotone in both $L$ and $H$. No monotonicity
of the sufficient condition defining $S_d$ is used.

## 2. Estimates for independent bits

Use independent fair bits $B_i$ at shortcut inputs, with
$A_i=3^{B_i}/2$. Start with $Z_0=0$ and update by
$Z_{i+1}=A_iZ_i+B_i/2$. A superscript specifying a reset means
that this recursion starts from zero at that time.

### 2.1. The cost of entering a high state

Uniformly in $i$ and $x\ge0$,
$$
 \Pr(Z_i>x)\le\frac{15}{x+8}.
 \tag{4}
$$
Indeed $Z_i$ is dominated by $Y_0=0$, $Y_{i+1}=1+A_iY_i$.
For $x<7$ the inequality is trivial. For $x\ge7$ the induction
for $Y_i$ follows from
$$
 \mathbb E\frac{A_i}{x-1+8A_i}
   =\frac{x+5}{(x+3)(x+11)}\le\frac1{x+8}.
$$

For $H\ge1$ and $h=\lceil C\log(H+2)\rceil$ with $C$ sufficiently
large,
$$
 \Pr(Z_h\ge2H)\asymp H^{-1}.
 \tag{5}
$$
For the lower bound use
$$
 Z_h=\frac13\sum_{0\le j<h:\,B_j=1}\prod_{j\le k<h}A_k .
$$
Read the factors backwards until the first product at least $6H$.
The crossing factor is odd and the overshoot product is at most
$9H$. Tilt each factor by the density $A$ of mean one. The new
probability of an odd bit is $3/4$, with positive mean log factor
since $3^3>2^4$. By a binomial tail the chance of crossing by $h$
under this law is at least $1/2$ for large enough $C$, uniformly in
$H$. On each first-crossing prefix the reciprocal likelihood is at
least $1/(9H)$. Summing these disjoint events proves (5).

### 2.2. A centered walk estimate

Use fresh independent input bits, write $V_j$ for the sum of the
first $j$ log factors, $V_0=0$, and set
$$
 \theta=\log_3\frac q{1-q}\in(0,1),\qquad k_n=(n+1)^{-3/2}.
$$
Here $1/2<q<3/4$. Tilting each factor by
$A^\theta/\mathbb E A^\theta$ makes the probability of an odd bit
$q$, so $V$ is centered under the tilted law $\Pr_*$.
One has $\mathbb E A^\theta=e^{-I}$, either by direct substitution
or by taking the tilted expectation of the log likelihood.
For $v\ge0$ and an integer $j\ge0$ we use
$$
 \Pr_*\left(\min_{i\le n}V_i\ge-v,\quad
                  V_n+v\in[j,j+1)\right)
       \ll (1+v)(1+j)k_n .
 \tag{6}
$$

For clarity, a bounded centered walk of positive step variance has
probability at most $C(1+v)/\sqrt m$ to remain above $-v$ until
time $m\ge1$. Stop it at time $m$ or on leaving
$(-v-1,\sqrt m)$. With step bound $c_0$, the upper exit probability
is at most $(v+1+c_0)/\sqrt m$ by the stopped mean. The second
moment at stopping is at most $(v+1+c_0)(\sqrt m+c_0)$, since a
centered variable in $[-a,b]$ has second moment at most $ab$.
The square martingale bounds the expected stopping time by this
quantity divided by the variance. On survival there is an upper
exit or the stopping time equals $m$, proving the bound. The same
argument works with reversed signs.

Now split the $n$ steps into three nearly equal consecutive parts,
absorbing bounded $n$ in the constant. The first part must survive
above $-v$. The reversed partial sums of the final part must stay
below $j+1$ since they are $V_n-V_{n-i}$. Given these two parts the
middle sum belongs to an interval of length one, of probability
$O(n^{-1/2})$ by the maximum of a binomial mass. Independence gives
(6). Summing it against $e^{-\theta V_n-nI}$ yields
$$
 \Pr\left(\min_{i\le n}V_i\ge-v\right)
    \ll (1+v)e^{\theta v}e^{-nI}k_n .
 \tag{7}
$$
At $v=0$ the order is also a lower bound. Under the tilt require
exactly $\lceil qn\rceil$ odd bits, with probability $\gg n^{-1/2}$
by Stirling's formula. The endpoint lies in $[0,\log 3)$.
For every ordering a cyclic shift starting after a minimum of
the partial sums has nonnegative partial sums. The conditional
law is shift invariant, so survival has conditional probability
at least $1/n$. Undoing the tilt proves the lower bound for $n\ge1$.

### 2.3. Survival with the additive correction

The additive update matters for a fixed cap over a growing number
of steps. For a process started at $Z_0=He^u$, $u>0$, write
$p_n(u)=\Pr(Z_i>H,\ 1\le i\le n)$. There are absolute $H_0,C$
such that for $H\ge H_0$,
$$
 p_n(u)\le C(1+u)e^{\theta u}e^{-nI}k_n .
 \tag{8}
$$
To prove this, write $u_i=\log(Z_i/H)=u+V_i+D_i$, $D_0=0$.
The increment $\delta_i=D_{i+1}-D_i$ is zero for an even bit
and $\log(1+e^{-u_i}/(3H))$ for an odd bit. Thus up to the first
failure $0\le\delta_i\le e^{-u_i}/(3H)$.

Use an independent uniform variable on $[1,2]$. Split surviving
paths by the first time $t$ that $D_t$ crosses this variable.
Paths with no crossing by $n$ have $V_i\ge-u-2$ throughout, so
(7) gives a contribution at most
$C_0(1+u)e^{\theta u}e^{-nI}k_n$.
For a crossing at $1\le t\le n$ all previous states survive,
$D_t\le3$, and $\min_{i\le t}V_i\ge-u-3$. Given the first $t$
bits the probability of that crossing is at most $\delta_{t-1}$.
Since $u_t-u_{t-1}\le \log(3/2)+1/3$ on survival,
$\delta_{t-1}\ll H^{-1}e^{-u_t}$.

Assume inductively (8) at shorter lengths with constant $C$.
For the remaining $n-t$ steps use it at $u_t$, and change the
first $t$ steps to the centered law. Since
$e^{-\theta V_t}e^{\theta u_t}\le e^{\theta(u+3)}$, the
contribution for this $t$ is at most
$$
 \frac{C C_1}{H} e^{\theta u-nI} k_{n-t}
 \mathbb E_*\!\left[
    (1+u_t)e^{-u_t}\,
    \mathbf1_{\{\min_{i\le t}V_i\ge-u-3,\ u_t>0,\ D_t\le3\}}
               \right].
$$
On this event $w=u+3+V_t\ge0$ and $w-3\le u_t\le w$.
By (6) summed in unit intervals of $w$, the expectation is
$O((1+u)k_t)$, using $\sum_{j\ge0}(1+j)^2e^{-j}<\infty$.
Splitting at $n/2$ gives $\sum_{t=1}^n k_t k_{n-t}\ll k_n$.
Consequently the induction closes if $C\ge2C_0+1$ and $H_0$
is sufficiently large, independent of $u,n$. This proves (8).
The auxiliary uniform variable is only a way to count the
increments of $D$ in the proof.

## 3. A run of unlisted states

Define $\eta_{L,H}=H^{-1}e^{-IL}L^{-3/2}$.
Under fair bits with $H\ge H_0$, for any specified $i$ and any
earlier deterministic reset to zero, the probability of
$Z_i,\ldots,Z_{i+L-1}>H$ is
$$
 O(\eta_{L,H}).
 \tag{9}
$$
Indeed condition on $Z_i>H$ in the bins
$\log(Z_i/H)\in[j,j+1)$, $j\ge0$. Use (4) for their masses,
then (8) on the independent future. The series
$\sum_{j\ge0}(1+j)e^{-(1-\theta)j}$ converges.

For the opposite direction let $F_i$ be the witness consisting of
a rise to at least $2H$ on the preceding $h$ bits from a zero reset,
as in (5), followed by nonnegative partial log products on the
next $L-1$ bits. It forces the run regardless of the earlier
nonnegative value. By (5) and the lower and upper estimates at
$v=0$ in (7), its probability is $\asymp\eta_{L,H}$.
For $1\le a<L$ we have
$$
 \Pr(F_i\cap F_{i+a})\le
 \Pr(F_i)\Pr\left(\min_{j\le a}V_j\ge0\right).
$$
Indeed keep only the rise for the first witness, the first $a$
steps of its survival, and the full survival of the second witness.
These three parts are independent. For $L\le a<L+h$, keep $F_i$
and only the survival of the second witness. At larger separations
the witnesses are independent. By (7), if
$h e^{-IL}L^{-3/2}=O(1)$ and $h+L=o(N)$, the number of witnesses
wholly in $N$ bits has variance $O(N\eta_{L,H})$ and expectation
$\asymp N\eta_{L,H}$. Chebyshev's inequality gives
$$
 \Pr(\text{no such witness in }N\text{ bits})
     \ll (N\eta_{L,H})^{-1}.
 \tag{10}
$$
In (1) and at any fixed distance from its centers the two
requirements hold for $N$ a positive fixed fraction of $d$.

## 4. Failure of the sufficient condition

Write $E_i$ for the occurrence of more than $q(L-1)$ odd bits
among the $L$ bits starting at $i$. Precisely these windows have
$W_{i+L}/W_i>1/2$. For fair bits,
$$
 \Pr(E_i)\asymp\eta'_L:=e^{-IL}L^{-1/2}.
 \tag{11}
$$
At $r_0=\lfloor q(L-1)\rfloor+1$ the binomial mass has this order
by Stirling's formula. For all sufficiently large $L$ the ratio of
successive masses above that threshold is bounded away from one.
In particular the conditional excess above $r_0$ has an exponential
tail uniformly in $L$.

For $1\le a<L$ we claim $\Pr(E_{i+a}\mid E_i)\ll e^{-ca}$.
Fix a sufficiently small $\delta>0$ with $q>1/2+3\delta$.
Except at conditional cost $O(e^{-ca})$, the first count
$r$ lies between $r_0$ and $r_0+\delta a$. The departing $a$ bits
have a hypergeometric odd count $D$, with population fraction
$r/L\ge1/2+2\delta$ for large $L$. The entering $a$ bits have
an independent binomial count $G$ of parameter $1/2$. For the
second event one needs $D-G\le\delta a$. For $\lambda>0$,
$$
 \mathbb E(e^{-\lambda D}\mid r)
    \le(1-r/L+(r/L)e^{-\lambda})^a .
$$
Indeed the expectation is the average product of $a$ distinct
entries from $r$ copies of $e^{-\lambda}$ and $L-r$ copies of 1.
For nonnegative entries this average is at most the $a$th power
of their mean. Averaging any two entries preserves their sum and
increases their product, hence cannot decrease the elementary
symmetric average. Repeatedly averaging the largest and smallest
entries proves the bound. Multiplying by
$e^{\lambda\delta a}((1+e^\lambda)/2)^a$ gives an exponentially
small bound by Markov for small fixed $\lambda$, since the log
derivative per step at zero is at most $-\delta$.
This proves the claim, enlarging constants for bounded $L$.
The same variance argument as before, using independence at
separations at least $L$, gives
$$
 \Pr(\text{no }E_i\text{ in }N\text{ bits})\ll(N\eta'_L)^{-1}
             \qquad(1\le L\le N/2).
 \tag{12}
$$

## 5. From fair bits to the full clock layer

We give the transfer in detail. Bounds based on a prefix alone
suffice to force a failure somewhere. For an upper bound against
all failures one must also treat the end of the actual path.

### 5.1. The first part and reduction to local windows

Choose a small fixed $c_1>0$ as in FCL §5,
$p=\lfloor c_1d\rfloor$, $r=\lfloor c_1d/5\rfloor$, $m=d-r$.
By FCL (1), (12) and the binary parity bijection, the probability
of any event in the first $p$ bits on our layer is at most a
constant depending on $b$ times the probability for fair bits.
In particular (10) and (12) above bound the probability of
success for a specified jump. Also by time $\lfloor p/2\rfloor$
there have been more than $r$ odd departures except at exponentially
small cost, by the binomial tail.

Suppose $L\asymp\log d$ and either $H\ge H_0$ or we test (11).
For the former case take $H_0$ large enough also that
$1/(3H_0)<a_0/2$, where $a_0=\log2-(\log3)/2>0$.
Outside an event of probability $o(1)$, FCL (4) gives, on every
shortcut interval $J$ of length $l$,
$$
 \log\prod_{i\in J}A_i
   =-a_0l+\tfrac12(\log3)D(J)
   \le C_2\log(d+2)-a_0 l/2 .
 \tag{13}
$$
The affine sum for $Z_i$ therefore bounds it uniformly by
$C(d+2)^{C_2}$. Choose $B=\lceil C_3\log(d+2)\rceil$ with
$C_3$ sufficiently large. If $i\ge B$, resetting the correction
to zero at time $i-B$ changes it by at most 1 at **each** time
from $i$ onwards, by (13) applied to the product after the reset.
Thus (3) requires an occurrence of the following local event.

* In a window of $R=B+L-1$ input bits, reset to zero at the
  beginning. At times $B,\ldots,B+L-1$ the correction exceeds
  $H-1$.

For this use require $H$ at least one larger than the constant in
(8), increasing the $H_0$ of (1) if needed. By (9) this local event
has probability $O(\eta_{L,H})$ in fair bits. The cases $i<B$
are already controlled in the initial $p$ steps using (9) with
the real zero at time 0. For (11) the local event is just $E_i$
with $R=L$, of probability $O(\eta'_L)$. In what follows write
$\zeta$ for the corresponding one-window bound $\eta_{L,H}$ or
$\eta'_L$. In both cases $R\asymp L$, with constants allowed to
depend on $\epsilon$ in (1).

The probability of any of the early failures or any such window
in the first $p$ bits is $O_b(d\zeta)$. For large $d$, every
remaining window lies wholly in the last $m$ odd-to-odd letters
on the event of more than $r$ odd inputs by time $\lfloor p/2\rfloor$.
Indeed those letters start at the $(r+1)$st odd input and
$R<p/2$. This property of the final part depends only on the first
$m$ inverse letters.

### 5.2. The last part

For fixed external $P=2d$ let $\mathcal U$ be the event, on odd
starts first reaching 1, of such a local window wholly in the last
$P$ shortcuts, or the entire path if shorter. The reset is internal
to the window. This event persists under extension on the source
side. By FCL (8), (9), the fraction in our layer witnessing the
event in the last $m$ letters is
$$
 \ll_b\overline\lambda(\mathcal U)+o(1).
 \tag{14}
$$
Indeed write $x=2^jz$ with $z$ odd. For $j\le d/10$ apply FCL (9)
at remaining shortcut count $2d-j$, with first $m$ inverse letters
containing the witness. The extra free letters in that bound permit
dropping the last one for FCL (8) with the witness still present.
Sum with weights $2^{-j}$, discard larger $j$ by divisibility, and
divide by FCL (1).

We need
$$
 \limsup_{d\to\infty}\overline\lambda(\mathcal U)
         \ll \limsup_{d\to\infty}P\zeta .
 \tag{15}
$$
Use the passage segments of FCL §2.1, with its
$\alpha=1.001$, $m_j=\alpha^j m_0$, $X_j=2^{m_j}$, passage times
$b_j$ and local observation lengths $n_j=\lceil m_j/8\rceil$.
We spell out the additional coverage for an event crossing a join.
For $j\ge2$ one may compare the **two** consecutive full segments
$[b_j,b_{j-2})$ to the local model beginning from $N_{j+1}$,
since they are determined by the landing at $X_j$. Both segments
fit inside the first $n_j$ bits of that model outside exponentially
small cost. The same proof as in FCL §2.1 works, using
$\alpha^2-1/128<\alpha^{-2}$. For an initial segment and the
next one use the initial model directly, and for a lone final
full segment use the one-segment comparison. The total of
the comparison errors and exceptional passage probabilities
is $O(m_0^{-c})$ by FCL (6). Only scales $m_j\ll P$ can meet the
last $P$ steps, since at the end of each segment the value still
requires $\gg m_j$ steps to reach 1. The sum of the corresponding
$n_j$ is $O(P)$. The union bound over positions in those local
fair-bit models therefore costs $O(P\zeta)$ for all windows
contained in one or two consecutive segments. Fixing the very
first parity odd costs at most a factor two. No distributional
assumption about bits immediately following a passage is needed.

An uncovered window either meets the final part after $b_0$,
of length at most $C(m_0)$ on paths reaching 1, or crosses
at least two joins. In the latter case it contains a whole segment
of length at most $R$, hence of scale $O(R)$ by the two-sided
segment bounds. All subsequent segment lengths sum to $O(R)$
by geometric growth. For fixed $m_0$ and $R\to\infty$, every
uncovered window thus lies in the last $P'=\lceil C_4 R\rceil$
steps with a fixed absolute $C_4$.

Apply FCL (5) with this **new** external horizon and $\rho=1$.
Outside a set of upper logarithmic density at most
$O(e^{-cK^2})+o(1)$ for each large fixed $K$, every interval in
those steps has $|D(J)|\ll K\sqrt{P'}$. In particular each
product of length $L$ or $L-1$ has log bounded above by
$-a_0(L-1)+O(K\sqrt R)$. This rules out (11).
For the reset event the correction anywhere in the window is
at most $R\exp(O(K\sqrt R))=\exp(o(L))$ by its affine sum.
During a claimed run above $H-1$, the positive addition to its
log relative to the log product is at most $1/(3(H-1))$ per step.
Choose the constant in (1) large enough that this is at most
$a_0/2$. After the $L-1$ steps the log correction would be negative
for large $d$, a contradiction.

As in FCL §2.2 the passage estimates on logarithmic windows give
the upper logarithmic density bound at fixed $P$. Take $d\to\infty$
first, then $m_0,K\to\infty$. This proves (15), and hence by
(14) and §5.1
$$
 \limsup_{d\to\infty}\Pr(\text{failure at }L)
            \ll_b\limsup_{d\to\infty}d\,\zeta
 \tag{16}
$$
for either local test with $L\asymp\log d$.
Here failure for the sufficient condition means that some window
violates it.

## 6. Locating the thresholds

First use $L=\lfloor m+y\rfloor$, with $m$ the corresponding
center in (1) and $y\ge0$ fixed. In the first line take
$H=L+1$, so $\eta_{L,H}\asymp e^{-IL}L^{-5/2}$. In the second
line use $\eta_{L,H}$ directly, and in the third use $\eta'_L$.
In all cases $\limsup d\zeta\ll e^{-Iy}$ including integer
rounding. The event $M>m+y$ implies failure at that $L$,
so (16) gives the upper tail.

For the first two lower tails take $L=\lceil m-y\rceil$.
By monotonicity of acceptance, $M<m-y$ implies success at $L$.
Apply (10) with $N=p$ and the initial-bit comparison of §5.1.
The resulting bound is $O_b((d\eta_{L,H})^{-1})$ and its limsup
is $O_b(e^{-Iy})$. For the sufficient condition, success might
occur at a smaller length and fail at $L$. Sum (12) for all
$1\le l\le L$ to bound this probability by
$$
 \ll_b \frac1d\sum_{l=1}^L e^{Il}\sqrt l
       \ll_b d^{-1}e^{IL}\sqrt L .
$$
The same lower-tail estimate follows. This proves (1) and (2).

In particular the gap between the two original thresholds is
$$
 S_d-J_d=\frac{2\log\log d}{I}+O_{\mathbb P}(1).
$$
This statement compares the two minimum jumps on the same path.
Every use of a growing list of windows was before taking a limit
or inside a single hereditary event with fixed external horizon.

## 7. A smaller state list

Fix $H\ge H_0$ independent of $d$ and take, for example,
$L=\lceil(\log d)/I\rceil$. The unrestricted list succeeds with
probability tending to one by (1). Keep only states satisfying
$$
 |2a-i|\le K\sqrt{2d},\qquad K>0\ \text{fixed}.
$$
Then the probability of success of the restricted list converges to
$$
 \Pr\!\left(\sup_{0\le t\le1}|\mathbb B(t)|\le K\right),
 \tag{17}
$$
where $\mathbb B$ is a standard Brownian bridge. If the actual
path stays in the band, every link from the unrestricted successful
test is still present. Conversely, on success the path is in the
band at all visited states and can differ from the band by at most
$L$ between them. Now $L/\sqrt{2d}\to0$ and FCL (2) gives (17).
The absolute maximum has no atom at $K>0$ since each one-sided
maximum has a continuous law, by reflection for Brownian motion
conditioned to end at zero.

The list has $O_K(d^{3/2})$ states. With $K=K(d)\to\infty$ one
gets probability tending to one and $O((1+K(d))d^{3/2})$ states.
An integer multiple of $\lceil\log_2(d+2)\rceil$ sufficiently
large works as the jump as well. Following links still has the
polynomial size and polylogarithmic depth justification of
[the original construction](balanced-clock.md). The state count
alone does not measure the total number of Boolean gates.

## 8. The minimum jump without prescribing the clocks

Let $\mathcal C_n$ consist of all $x\in[2^{n-1},2^n)$ whose orbit
reaches 1. Write $\tau$ for the first shortcut time at 1.
Use the three minimum jumps of §1 up to $\tau$, with the actual
terminal time and count, dispensing with the proposed time.
Under the uniform law on $\mathcal C_n$, (1) and (2) hold with
$d$ replaced throughout by $n$. Also
$$
 |\mathcal C_n|\gg 2^n,\qquad
 \Pr(\tau>5n)=o(1),\qquad
 \max_{i\le\tau}|2u_i-i|=O_{\mathbb P}(\sqrt n).
 \tag{18}
$$
This version can be used with a search horizon $5n$ known
from the input bits alone. The facts in (18) also follow from
the methods of [the companion paper on parallel recovery](carry-graph.md).
We include a proof to give the quantitative transfer at the
minimum-jump thresholds.

### 8.1. Uniformly charging a set of targets

We use [Exact Collatz clocks](local-clocks.md), abbreviated LC.
For an event $E$ on first arrivals at 1, assume that it persists
when the path is extended on the source side by a path strictly
above its old start. This includes a witness in a fixed number
of final steps and a witness in an arbitrary suffix. With
$\overline\lambda$ as in FCL §2, counting only odd starts in that
logarithmic density, for every $X\ge1$ we have
$$
 X^{-1}\#\{x\in[X,2X):3\nmid x,\ x\in E\}
       \ll\overline\lambda(E).
 \tag{19}
$$
The constant is independent of $X$ and $E$. Moreover $x$ may be
even.

Fix $X,E$. For each such $x$, take LC (4) in the odd class at
target $x$ and clocks $h,s$, where $B\le h\le2B$,
$|s-2h|\le\sqrt h$, with $B$ arbitrarily large. These extensions
have all values **before** reaching $x$ at least $2x$.
Indeed at each nonempty complete inverse prefix the real offset
is at most $1/32$ and the multiplier at most $3/32$ by LC §4.
Other values between these endpoints are at least twice the
next endpoint. The initial $O(\log h)$ forward steps are at
least the new start divided by $2^{O(\log h)}$, hence exceed
$2x$ by LC (3) for large $B$.

Thus $x$ is the first point strictly below $2X$. The new starts
are distinct across all choices of $x,h,s$ since this first
entrance determines all three. Each contributes to the reciprocal
sum at least $3^h2^{-s}/x$. There are
$\gg 2^s/(3^h\sqrt h)$ of them per choice and all are at most
$2^{7B}$ for $B$ large relative to the fixed $X$. The sum over
$s,h$ is $\gg B/x$ per target. Divide by $7B\log 2$ and take a
limsup as $B\to\infty$, which proves (19). This is why the
constant in (19) does not deteriorate for a small exceptional set.

For the first assertion in (18), put $X=2^{n-1}$ and take
integers $d$ within $\sqrt n$ of $\log_{4/3}X$.
Set $t=\lfloor\log_2(2X3^d)\rfloor$ and
$Y_d=2^t3^{-d}\in(X,2X]$. If $Y_d<16X/15$ then
$Y_{d+1}=4Y_d/3>16X/15$, since the only other possibility
$2Y_d/3$ lies below $X$. For $\gg\sqrt n$ of these $d$ one
therefore has $Y_d\ge16X/15$ and $|t-2d|=O(\sqrt d)$.
By LC (3), (4) at target 1 there are $\gg X/\sqrt n$ first
arrivals in $[X,2X)$ for each of these $d$. The odd counts
make the sets disjoint. This proves the denominator bound.

### 8.2. Time and discrepancy

Write $x=2^k v$ with $v$ odd and $z=T(v)$. At fixed $k$ the map
to $z$ is injective, $z$ is a unit modulo three, and
$z\in[Y,2Y)$ for $Y=3X/2^{k+1}$. For fixed $k$ and large $n$
these first $k+1$ steps occur before the visit to 1. In any
estimate using (19) at $z$, the resulting fraction among all
$x\in[X,2X)$ thus costs $O(2^{-k}\overline\lambda(E))$.
Sum over any fixed finite range of $k$, and let its upper
endpoint tend to infinity at the end. The discarded fraction
is bounded by the geometric tail by divisibility.

Put $\gamma=\log_2 3$, $\sigma=1-\gamma/2>1/5$.
For any fixed $\delta>0$ the event that a suffix of length
$l\ge N$ has $|D|>\delta l$ has upper logarithmic density
tending to zero as $N\to\infty$. This follows directly from
the arbitrary suffix bound
$C\sqrt{l\log(l+2)}+C(m_0)$ in FCL §2.2, with $m_0$ sent
to infinity last. Such a witness persists under extension.
Choose $\delta$ small enough for $\sigma-\gamma\delta/2>1/5$.
If $t=\tau(z)$, the exact ratio of successive values gives
$$
 \sigma t=\log_2 z+\tfrac{\gamma}{2}(2u_t(z)-t)
     +\sum_{i<t:\,T^i z\ {\rm odd}}\log_2(1+1/(3T^i z)).
$$
The sum is $O(\log(t+2))$ since the positive integers before
the first visit are distinct. If $t>5n-k-1$, this forces a
discrepancy greater than $\delta t$ for large $n$ at fixed $k$.
Indeed $\log_2 z\le n+1$ and $\log(t+2)=o(t)$.
Apply (19) to that suffix event, sum over $k$ as above and
use the positive denominator. This proves the time bound in (18).

For $P=5n$, transfer FCL (5) with $\rho=1$ by (19).
At fixed $k$, on paths of length at most $P$ from $x$ the
whole path from $z$ lies in the last $P$ steps. The first $k+1$
steps of $x$ contribute at most $k+1$ to any discrepancy.
Consequently the probability that some interval $J$ up to
$\tau(x)$ violates
$$
 |D(J)|\le C K \sqrt{|J|\log(eP/|J|)}
 \tag{20}
$$
on paths of length at most $P$ has limsup $O(e^{-cK^2})$
for every large fixed $K$. The fixed initial cost is absorbed
since the right side is at least $C K\sqrt{\log(eP)}$.
As before first sum a fixed range of $k$, increasing the
absolute $C$ once, and then remove the restriction. This proves
the last part of (18). It also gives (13) with $d$ replaced by $n$
and a constant depending on $K$.

### 8.3. Transferring local tests

For a lower tail of the minimum jump it suffices to observe the
first $\lfloor n/3\rfloor$ input bits. They are exactly independent
fair bits on all integers of $[2^{n-1},2^n)$ by the parity
bijection. No such integer can reach 1 so soon for large $n$,
because one step decreases it by at most a factor two. Passing
to $\mathcal C_n$ costs at most an absolute factor by (18).
Thus the lower tails of §6 apply without change.

For upper tails, work up to time $P=5n$ on (20), taking $K$
large and fixed, and first restrict to $k\le k_0$ with $k_0$
fixed. The same reset as in §5.1 now takes
$B=\lceil C(K)\log(n+2)\rceil$ preceding bits. Any tested window
beginning before step $k_0+1$ or needing a reset before time zero
is covered by the independent initial bits. For the latter cases
use (9) directly with reset at the real start. This costs
$O((B+k_0+L)\zeta)$, tending to zero at the thresholds of §6.
Every remaining witness occurs entirely after the first $k+1$
steps and implies $\mathcal U$ of §5.2 for $z$. Apply (19) and
then (15) with $P=5n$. The coefficient of $P\zeta$ in (15)
is independent of the reset length constant $C(K)$, since it
comes from counting positions in the $O(P)$ local bits.
The final $O(R)$ part of that proof costs zero in the limsup for
each fixed $K$, by applying FCL (5) with a separate parameter
tending to infinity. Send $k_0,K$ to infinity. We obtain (16)
with $n$ in place of $d$ and hence all the upper tails asserted
in §8.

For later use the same argument covers a window with at least
$\beta L$ odd inputs for fixed $1/2<\beta<1$. Its fair-bit cost
is at most $\exp(-L I_\beta)$ where
$I_\beta=\beta\log(2\beta)+(1-\beta)\log(2(1-\beta))$.
The final $O(R)$ part in §5.2 rules it out by the discrepancy
bound since $(2\beta-1)L\gg_\beta L$. Thus on either population,
with scale $N=d$ or $N=n$ respectively, for $L\asymp\log N$,
$$
 N\exp(-L I_\beta)\to0
 \ \Longrightarrow\
 \Pr(\text{some length-}L\text{ piece has at least }\beta L
                         \text{ odd inputs})\to0.
 \tag{21}
$$

## 9. Scope and sources

The test never needs to know in advance whether a start converges.
Its typical minimum jump is evaluated under the two specified
conditional laws. Failure gives no evidence of nonconvergence.
The argument is on paper. For a deterministic reduction in the
number of listed pairs see [Sparse state lists](sparse-graph.md).

* The first-passage estimates come from
  [T. Tao, Forum of Mathematics, Pi 10 (2022), e12](https://doi.org/10.1017/fmp.2022.8),
  Proposition 1.11 in [arXiv v7](https://arxiv.org/abs/1909.03562v7),
  through FCL. LC supplies the pointwise supply of extensions.
* [The companion paper on parallel recovery](carry-graph.md)
  gives the circuit with shared forecasts, and a natural-density
  proof via overlapping passage windows for the first global minimum.
  The estimates here concern the least jump for the correction cap
  and for the sufficient condition on all windows.
* Stopped likelihoods for large multiplicative excursions appear
  in the research manuscripts [rStation 215](https://rstation.ai/problems/collatz/papers/215)
  and [rStation 340](https://rstation.ai/problems/collatz/papers/340).
  We also need a run above a barrier for the affine recursion,
  with a fixed cap allowed in (8), and a transfer to complete
  first-arrival paths. No assertion of priority is intended.
