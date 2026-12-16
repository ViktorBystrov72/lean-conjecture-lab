# Local time up to the first failed Collatz descent test

## 1. A bridge with its terminal integer retained

Use $T(2x)=x$, $T(2x+1)=3x+2$ and
$$
 \begin{split}
 y_i&=T^ix,\quad B_i=y_i\bmod2,\quad u_i=\sum_{j<i}B_j,\quad
 S_i=2u_i-i,\quad W_i=3^{u_i}2^{-i},\quad Z_i=y_i-W_i x,\\
 h(v)&=\inf\{j\ge1:T^jv<v\},\qquad
 r_L(x)=\min\{i\ge0:h(y_i)>L\}.
 \end{split}
$$
An empty infimum is infinite. At $s=r_L(x)$ write $d=u_s$,
$a=y_s$ and call $a$ the candidate. Use $\nu=\log_2 3$,
$\lambda=2-\nu$ and let $p_L$ be the probability that
$\nu u_i-i>0$ through $1\le i\le L$ on fair independent bits.
This last event, tested from an integer $v$, is $\mathcal B_L(v)$.
Let $q_*=1/\nu$ and $I=q_*\log(2q_*)+(1-q_*)\log(2(1-q_*))$.
We take
$$
 s\to\infty,\qquad \frac{2d-s}{\sqrt s}\to z\in\mathbb R,\qquad
      L=(\log d-\tfrac32\log\log d)/I+O(1).
 \tag{1}
$$
Here and below unmarked logs are natural. Write
$\Lambda=2^s3^{-d}$. Fix $0<\delta<1$ and $c_0,G>0$.
Choose uniformly from starts satisfying the specified $s,d$,
one class modulo an odd $Q$, and one of the two conditions

* **A terminal interval** with $Y\le a<2Y$,
  $\exp(c_0s^\delta)\le Y\le\exp(Gs)$.
* **An input bound** with $1\le x\le X$,
  $H=X/\Lambda$, $\exp(c_0s^\delta)\le H\le\exp(Gs)$.

In **either** case one may condition further on any set
$E$ of candidate integers of probability at least $s^{-B}$
in that sample, with fixed $B>0$. The set may vary with
the parameters and may test the entire orbit from $a$.
For example, under the input bound one may prescribe a
central date for the remaining first arrival at 1. Its
probability has order $(\log H)^{-1/2}$ by
[Restart clocks](restart-clocks.md), ReC (8), and
[Minimum local time](minimum-local-time.md), ML (21), (25).

Write $V_j^0$ for $\#\{0\le i<j:S_i=0\}$ and $M_j$ for
the number of these visits with $Z_i<1$. These marks test
exactly the intermediate positions
$T^{2k}x=\lceil x(3/4)^k\rceil$, $u_{2k}=k$. Use
$$
 \begin{split}
 A_s(i/s)&=S_i/\sqrt s,\qquad
 L_s(j/s,h/\sqrt s)=s^{-1/2}\#\{0\le i<j:S_i=h\},\\
 H_s(j/s)&=s^{-1/4}(M_j-pV_j^0).
 \end{split}
 \tag{2}
$$
Interpolate linearly in each variable, and use uniform norms
including over all real levels of $L_s$. Here $p=F(1)$ for
the stationary correction distribution of
[Local time](local-time.md), LT (6). Denote the positive
asymptotic standard deviation of the return rewards in
[Cut fluctuations](cut-fluctuations.md), CF (6), by $\sigma$.
To avoid confusion, $H_s$ denotes a process while $H$ is a
number.

**Theorem 1.** There is $\kappa>0$ such that on either sample
above, uniformly for odd $Q\le e^{\kappa s}$ and all classes,
$$
       \mathcal X_s=(A_s,L_s,H_s)
          \ \Longrightarrow\
       \mathcal X_z=(\mathbb B_z,L^{(z)},
                   \sigma\widetilde W(L_\cdot^{(z),0})).
 \tag{3}
$$
Here $\mathbb B_z$ is a Brownian bridge from zero to $z$ in
unit time, $L^{(z)}$ its continuous occupation density, and
$\widetilde W$ a standard Brownian motion independent of the
bridge. All fixed moments of the three sup norms are bounded
with **the same** $\kappa$. Thus expectations converge for
every continuous test of polynomial growth in the norms.
The exponent may depend on the fixed parameters, including
$B$ if the extra condition is used.

Even in the conditional sample one can keep the full
terminal integer in the following sense. For each such test $f$,
$$
   \sum_{a_0\ge1}
   \left|\mathbb E[
       \mathbf1_{\{a=a_0\}}(f(\mathcal X_s)-\mathbb E f(\mathcal X_z))]
   \right|\longrightarrow0.
 \tag{4}
$$
This concerns a fixed test of the path. It gives no claim
of total variation on paths or of a relative estimate at
each fixed terminal.

A pointwise consequence outside a small set is useful.
For any fixed $B>0$, $\varepsilon>0$ and such $f$, eventually
in either original sample
$$
     \Pr_a\left(\left|\mathbb E[f(\mathcal X_s)\mid a]
                        -\mathbb E f(\mathcal X_z)\right|
                                >\varepsilon\right)<s^{-B}
 \tag{4a}
$$
in the modulus range chosen for $B$. Indeed if the exceptional
set had probability at least $s^{-B}$ along a subsequence, use
it as $E$ in (4). Its normalized sum of absolute errors would
be at least $\varepsilon$, a contradiction. When $\log Q=o(s)$
this applies at every fixed power. The probability here weights
each terminal by the number of selected starts reaching it.

In particular the exact-cut measure putting mass $s^{-1/2}$
at every marked time $i/s$ converges jointly to
$p\,dL_t^{(z),0}$. Also
$$
 \begin{split}
    \frac{M_s-pV_s^0}{\sqrt{V_s^0}}&\Longrightarrow
                                          \mathcal N(0,\sigma^2),\\
 s^{-1/2}\,\mathbb E(M_s-pV_s^0)^2&\longrightarrow
      \sigma^2\int_0^\infty e^{-l^2/2-|z|l}\,dl .
 \end{split}
 \tag{5}
$$
The normal limit in the first line is independent of the
limiting bridge and field. The second line is an assertion
about the discrete samples. At $z=0$ its limit is
$\sigma^2\sqrt{\pi/2}$. No inverse moments of $V_s^0/\sqrt s$
are used.

## 2. Transfer of observations

We use [Candidate law](candidate-law.md), CL (9), with its
uniform reference bridge of length $s$ containing $d$ ones.
Write $\mathbb E_*$ for that expectation, $\mathbb E_0$ for
fair independent bits, and $\mathcal G$ for CL (6). This
event requires $\nu u_s-s$ to be a strict record low and
excludes all positive barriers of length $L$ inside the word.
Under (1) its probability is bounded below by ReC (9).

Before any additional condition $E$, let $\mathcal I=[Y,2Y)$
or $(0,H]$ in the respective cases, and write $R=Y$ or
$R=H$ for its length. Fix $0<\eta<\min(\delta,1/4)$,
$k_0=\lfloor s^\eta\rfloor$ and
$q=k_0+\lfloor\zeta k_0\rfloor$ with $\zeta$ as in CL §2.
Let $\beta_q$ be the reverse offset in CL (2). Define a
reference measure on terminal integers and binary strings
by assigning to $a_0$ the following measure on strings,
$$
 d\mathfrak m_{a_0}=
  \frac{\mathbf1_{\{a_0\in\mathcal I\}}\mathbf1_{\mathcal B_L(a_0)}
              3^q\mathbf1_{\{\beta_q\equiv a_0\bmod3^q\}}}
       {R p_L\,\mathbb P_*(\mathcal G)}
                \mathbf1_{\mathcal G}\,d\mathbb P_* .
$$
For every allowed weight $F_0$ of CL (9) and fixed $D>0$
$$
 \sum_{a_0}\left|\mathbb E[
           \mathbf1_{\{a=a_0\}}F_0]-\int F_0\,d\mathfrak m_{a_0}\right|
                                               \ll_D s^{-D}.
 \tag{6}
$$
Here the exponent permitted in $Q$ can depend on $D$ and the
bounds specifying the weight. In the first case use CL (9)
and normalize by its total at $F_0=1$, evaluated by CL (12).
This costs $O(1/p_L)=O(s)$ by
[Critical descent](critical-descent.md), CD (9).
In the second use ReC (11). Equation (6) applies
to any function of modulus at most one depending on a fixed
number of heights $S_i$ together with $O(\log s)$ neighboring bits at each
specified time. It also applies to a product of local factors
of modulus at most one differing from one by
$O(s^{-\alpha})$ with fixed $\alpha>0$ as in CL §2.

For example every even moment of a sum of bounded local
observations can be transferred by expanding first and using
(6) on at most a fixed power of $s$ terms. Choose the power
$D$ sufficiently large, also allowing $s^B$ for conditioning
on $E$. For a centered sum reassemble the nonnegative even
power before dropping any further indicator in an upper bound.

### 2.1. A version without a centrality assumption

Here is an unnormalized version used for large deviations
in §§5–6. Suppose $d\asymp s$, $s-\nu d\asymp s$,
$L=O(\log s)$, $p_L\asymp 1/s$ and the same bounds on
$\log Y$ as in §1. For $Q=1$ and a fixed number of local
observations as above, for every $D>0$,
$$
 \frac1{Y\Lambda}
    \sum_{\substack{r_L(x)=s,\ u_s=d\\Y\le a<2Y}} F_0
     =p_L\mathbb E_0[
        F_0\mathbf1_{\mathcal G}\mathbf1_{\{u_s=d\}}]+O_D(s^{-D}).
 \tag{7}
$$
We give details about the changed normalization. The comparison
is the one in [Descent dates](descent-dates.md), DD §4, with
heights retained as in CL §2. At every projection of CL §2
use the fair **subprobability** restricted to $u_s=d$.
It equals twice the independent geometric mass restricted to
$U_{d+1}=s+1$ in CL notation. Thus there is no inverse
binomial mass in the transfer. Indeed each word now has
weight $2^{-s}$ and $3^d 2^{-s}=1/\Lambda$ exactly.

Use only the larger cutoff $m_{\rm big}$ of CL §2.1.
The first failing record through the high candidate, if
present, has value at least $Y$, so
[Record cuts](record-cuts.md), RC §4.2, applied to the
input bound $2Y\Lambda$, costs $O(Y^{-\eta_0})$ in this
normalization for some $\eta_0>0$. The stage argument of
TC §3.1 in [Terminal cap](terminal-cap.md) gives CL (10) on
all surviving words. It uses $\log a=O(d)$ and the lower
bound on $m_{\rm big}$ relative to $\log a$, both still valid.
Apply the lifts of CL §§2.2–2.3 with the same product
excluding the barriers and with the prescribed local data.
All total and edge labels still cost at most a fixed power
of $s$. There is no conditioning loss now, and all free
block lengths are $\gg s^\delta$. Thus the combined loss
is $O_D(s^{-D})$ at every prescribed power, as there.
At the first depth CL (12) supplies $p_L$. Substituting
the unrestricted record test for the initial regularity
condition costs $O(e^{-c m_{\rm big}})$ by the unconditioned
geometric tail. This proves (7).

For nonnegative polynomials in the observations, with
polynomially many terms of polynomial sizes, expand (7)
at a higher power and then drop $\mathcal G$ as in (6).
In particular these upper bounds are valid with
$1\le x\le X$, $a\ge Y_*$ when
$\log Y_*\gg s^\delta$, $\log X=O(s)$, in normalization
$1/X$ instead of $1/(Y\Lambda)$. Indeed
$a\le X/\Lambda+d/3$ by ReC §2. Cover from $Y_*$ up by
doubling intervals, allowing the last one to overshoot.
The factors $Y\Lambda/X$ sum to $O(1)$ whenever the set
is nonempty. In this use, estimates with a factor $p_L$
on the right are upper bounds up to a fixed constant.

### 2.2. Conditioning on an arbitrary terminal set

Expose the first $q$ reverse letters in CL (2), with total
$u=U_q$. They fix the last $u$ bits of the forward string
and the residue $\beta_q\bmod 3^q$. Replace the full record
test by the test $\mathcal R_q$ through those letters only,
and discard $u>3q$. Both changes cost less than any inverse
power of $s$ in total mass, even after conditioning on $E$.
Indeed the reference probability of a discrepancy is
$O(\sqrt s\,e^{-c q})$ by the geometric tails in CL §3.
Summed over $a_0$, the nonnegative coefficient in front of
$\mathbf1_{\mathcal G}d\mathbb P_*$ in (6) is bounded by a
constant pointwise by the Chinese remainder estimate CL (12).
This also bounds the loss on any terminal subset before
division by its probability.

Retain only exposed strings passing $\mathcal R_q$ and having
no positive length-$L$ barrier wholly in those $u$ bits.
For each such string the preceding part is a uniform bridge
of length $s-u$ with $d-q$ ones before the other barriers
are checked. Its standardized endpoint tends to $z$ uniformly
since $q=o(\sqrt s)$. Let $C$ be the event of passing the
checks crossing the join, meaning none of the corresponding
barriers occurs. It depends on at most the last $L$ preceding
bits and the fixed string. Its conditional probability is
at least $1/\mu+o(1)$ uniformly, where $\mu$ is the mean
first descent time of the fair walk $\nu u_i-i$. Indeed a
strict record low at the join relative to those preceding
$L$ positions guarantees $C$. The last $L$ bits have fair
likelihood ratio $1+o(1)$ uniformly in their assignments,
by the complementary binomial formula. Apply TC (21).

The barriers wholly in the preceding part which use any
of these last $L$ bits cost $O(Lp_L)=o(1)$ in probability
by the same binomial bound and a union bound. This cost is
uniform for **each** fixed exposed string, before restricting
to $C$. Freeze the last $L$ preceding bits. The remaining
bridge of length $s-u-L$ is still central uniformly in all
the frozen bits. By CD §4 the probability of no barrier
wholly inside it is $e^{-s p_L/\mu}+o(1)$, uniformly by
subsequences, since $(u+L)p_L=o(1)$. Consequently the
probability of passing all remaining checks is
$$
             \Pr(C)e^{-s p_L/\mu}+o(1)\gg1 .
 \tag{7a}
$$
In this formula the probability is on the preceding bridge
given the exposed reverse letters. It gives domination of the
checked preceding law by a constant times the ordinary bridge
of length $s-u$. The dependence on $a_0$ has been confined
to the distribution of the exposed letters. In particular,
after restricting the sum in (6) to any allowed set $E$ and
normalizing, we have a positive mixture of these checked
bridges, with arbitrarily small inverse power errors for the
admissible tests. No independence of a crossing check from
the adjacent bits was used.

For estimates on the processes it now suffices to use positions
before $s_0=s-3q-L$, keeping the processes constant thereafter.
The uniform costs are at most $(3q+L)/\sqrt s$ for the path
and field, and $(3q+L)/s^{1/4}$ for the centered process, all
deterministically $o(1)$. Every preceding bridge includes
these positions. Thus the probability and moment bounds
transferred by (6) below are on this shortened interval.

## 3. Truncating the mark and bounding increments

For $k=\lceil C_k\log s\rceil$ let $Z_i^{[k]}$ be the
correction built from the preceding $k$ bits starting at
zero. Put
$$
   \widehat f_i(h)=
   \mathbf1_{\{i\ge k,\ S_i=h\}}\big(\mathbf1_{\{Z_i^{[k]}<1\}}-p\big),
$$
using zero for $i<k$. Define $\widehat H_s$ by these rewards
at $h=0$ in place of the original ones in (2).

### 3.1. A local exceptional event

For each prescribed $D>0$ we can take $C_k$ sufficiently
large that all the tests $Z_i<1$ and $Z_i^{[k]}<1$ at
$k\le i<s_0$ agree outside a set of probability $O_D(s^{-D})$
in the samples of (6), including after restricting to $E$,
with the modulus range appropriate to that power. The same
statement through the full interval holds in the fair law
and reference bridge, and with this absolute mass bound in
(7). On the respective time ranges the difference of the
two normalized processes is at most $k s^{-1/4}$ off this
exception.

For precision, call a string exceptional if either of two
kinds of local event occurs. First, on some interval of
length $l=\lceil C_l\log s\rceil$ the multiplier exceeds
$e^{-c_1 l}$, with fixed small $c_1>0$. Second, some
$Z_i^{[k]}$ is within $s^{-D'}$ of 1. Choose $C_l$ large
enough for the first event to have any prescribed small
inverse power probability under fair bits by the binomial
tail and the union bound. Outside that event divide each
interval into full blocks and a remainder of length less
than $l$. The trivial bound $(3/2)^l$ on that remainder
gives, for a constant $C_2$,
$$
            W_i/W_j\le s^{C_2}e^{-c_1(i-j)}\quad(j\le i),
                  \qquad \max_i Z_i\ll s^{C_2}.
$$
For the second inequality sum the affine expansion. Thus
$Z_i-Z_i^{[k]}=(W_i/W_{i-k})Z_{i-k}\le s^{-D'}$ after
taking $C_k$ large relative to $D',C_2$. By LT (7)–(9)
the fair probability for each test in the second event is
$O(s^{-\alpha_0 D'}+\rho^k s^{D'/2})$ for some
$\alpha_0>0,\rho<1$. Choose $D'$ then $C_k$ sufficiently
large. Both exceptional events are unions of $O(s)$ tests
on logarithmic windows. We can pay the $O(\sqrt s)$ cost
of conditioning the fair law to a central endpoint. For (6)
use (7a) on the preceding bridge at each exposed string and
apply (6) separately to the windows. For (7) use the fair
upper bound directly after dropping the indicators. The argument
works for any prescribed inverse power. It will be useful
that the exceptional event itself is a union of local tests,
independent of the absolute level $h$.

### 3.2. A fair estimate for the centered sum

Let $J$ be an interval of $l_0\ge1$ positions. For every
positive integer $r$, uniformly in integer $h$,
$$
        \mathbb E_*\left|\sum_{i\in J}\widehat f_i(h)\right|^{2r}
          \ll_r l_0^{r/2}+(\log s)^{2r}.
 \tag{8}
$$
Here choose $C_k$ sufficiently large for the moment order.
We first give the fair estimates on the two halves used
to prove (8).

For the first half use a forward fair walk. Begin at the
first visit to $h$ in $J$, if any. From that visit the
successive return excursions are independent with the law
of CF §2. Couple the true affine chain at these visits
to a stationary chain using the same excursions and a fresh
initial value of law $F$. After $j$ returns the distance
is at most $(3/4)^j$ times the initial distance. With
probability $1-O(s^{-D})$ this initial distance is at most
a fixed power of $s$ for any prescribed $D$. This follows
by a union bound from $\mathbb E_0 Z_i=i/4$ and LT (7).
By LT (8) and a union bound on the first $s$ stationary
marks, after $C_D\log s$ returns the threshold tests all
agree up to the end of $J$, with the same type of error.
We can extend the excursions beyond the observation horizon
and set the sum to zero on no hit. The first $O_D(\log s)$
terms and the truncation in §3.1 cost at most
$O_{r,D}((\log s)^{2r})$ in the moment, using $D>2r+2$
for the exceptional probabilities.

For the last half use backward fair reading from a given
right-end height. Provide fresh independent bits beyond
the left end to form stationary marks. At the first backward
hit the unused bits are independent. The rewards are then
given by the reversed stationary chain of
[Visit concentration](visit-concentration.md), VC §§2, 3.2.
This is the argument of CF §4.2, including for a subinterval
of this half by first fixing the bits to its right. The
stationary marks agree with the truncated ones throughout
the tested interval except with probability $O(s^{-D})$ by
LT (7)–(9). Only the left extension is needed to define the
auxiliary chain.

In both directions let $M_0$ be the number of visits in $J$
and $U_j$ the sum through $j$ stationary rewards. LT (11)
and integration of VC (5) give
$$
      \mathbb E M_0^b\ll_b l_0^{b/2},\qquad
      \mathbb E\max_{j\le m}|U_j|^{4r}\ll_r m^{2r}
 \tag{9}
$$
for positive integers $b,m$, allowing an endpoint change
of one visit. For the second estimate the stationary sequence
continues independently of the chosen time horizon in the
sense that it is generated from an infinite sequence of fresh
excursions. We do not require independence of $M_0$ and
the rewards. For $M_0\le m_*= \lceil\sqrt{l_0}\rceil$,
(9) bounds the $2r$th moment of the stopped sum by
$O_r(m_*^r)$. For $2^{j-1}m_*<M_0\le 2^jm_*$ use
Cauchy–Schwarz and (9) to obtain a bound
$O_{r,b}((2^jm_*)^r2^{-jb/2})$. Take $b>2r$ and sum.
This proves the required estimates on fair halves.

Under the reference bridge the first half and the last
half with $k$ extra preceding bits each have density
bounded by a constant relative to fair bits, by the
complementary binomial bound. For the last half the level
in backward reading uses the known right endpoint $2d-s$.
Since the truncated sum there is a function of those bits
and that endpoint alone, this proves (8) on each half.
Split an interval crossing the midpoint into two pieces.

### 3.3. Tightness and moments for one prescribed order

Let $C_J(h)=\#\{i\in J:S_i=h\}$. For any integer $r\ge1$,
any mesh interval $J=[i,j)$ of length $l_0>0$, and levels
$h,h'$ the reference estimates are
$$
 \begin{split}
  \mathbb E_* |S_j-S_i|^{2r}
      +\mathbb E_* C_J(h)^{2r}&\ll_r l_0^r,\\
  \mathbb E_* |C_J(h)-C_J(h')|^{2r}
                    &\ll_r |h-h'|^r s^{r/2}.
 \end{split}
 \tag{10}
$$
Use the fair sign moments and LT (11)–(13) on each half,
reading the second backwards from its fixed height.
Changing the endpoint convention costs at most one per
level, absorbed when $h\ne h'$.

By (6), (7a) and the expansion following (6), (8), (10)
apply in our samples through $s_0$ with a modulus exponent
for each specified order. Use the estimates on each preceding
bridge, whose length is comparable to $s$. The first
$O(\log s)$ terms are harmless by §3.1. In particular for
the true process on mesh points through $s_0$,
$$
 \mathbb E|H_s(j/s)-H_s(i/s)|^{2r}
    \ll_r s^{-r/2}
       \min\{l_0^{2r},\,l_0^{r/2}+(\log s)^{2r}\}
    \ll_r (l_0/s)^{r/4}.
 \tag{11}
$$
For the last inequality use the first bound up to
$l_0=(\log s)^4$ and the second above it.
For $A_s$ and for $L_s$ at fixed level the corresponding
time bound is $O_r((l_0/s)^r)$ by (10). At fixed time
the $2r$th moment of the field difference between levels
$v,v'$ is $O_r(|v-v'|^r)$. These estimates extend by linear
interpolation, splitting at mesh points if necessary and
using that a fraction $\theta$ of one mesh increment gains
$\theta^{2r}$ in its moment.

For clarity, on a unit rectangle in the two field coordinates
there are $O(2^{2j})$ adjacent increments at dyadic scale
$2^{-j}$. The $L^{2r}$ norm of their maximum is
$O_r(2^{-j(r-2)/(2r)})$ by (10). Summing over scales for
$r>2$ controls the supremum and gives tightness by the
vanishing tail of the series. For a path the same argument
uses $O(2^j)$ increments, so $r>4$ also suffices for (11).
For levels outside a compact interval the field is zero
unless the path norm reaches within one mesh spacing of
that interval's boundary. The path norm has bounded
arbitrarily high fixed moments in the corresponding
modulus ranges. To control the field norm moment of any
specified order, use Cauchy–Schwarz on each unit strip
with the larger strip moment and this path tail, then
sum over strips. Thus for each prescribed order the sup
norm moment is bounded in some exponential modulus range.
Taking a single sufficiently large fixed order already
gives tightness on the full domain.

## 4. Identification and retention of the terminal integer

Use characteristic functions at finitely many times of
$(A_s,\widehat H_s)$ through $s_0$, with constant extension.
The path factors can be written as a product over single
signs with coefficients $O(s^{-1/2})$ in the exponent.
The other factors use $S_i$ and $k$ preceding bits, with
coefficients $O(s^{-1/4})$. They therefore satisfy (6)
with $\alpha=1/4$. The modulus exponent can be chosen
independent of the frequencies and the number of fixed
times by CL (9), since these change only the constant in
the small-factor bound.

On each of the bridges of length $s-u-L$ in §2.2, the joint
reference result of CF §§2–4 and CD §§4, 8.1 applies. The
limiting path and centered process are independent of the
Poisson process of long descending ladder intervals. Absence
of positive barriers is the event of zero such intervals
visible through length $L$, as in TC §5. On every subsequence
take a further one with $s p_L/\mu$ convergent. The empty
event has limiting probability bounded away from zero and
can be tested at the integer count by a cutoff at $1/2$.
Thus the conditional transform given absence of internal
barriers has the limit for the first and third coordinates
in (3), uniformly in all the frozen bits. Here the product
of the length with $p_L$ changes by $o(1)$ and the walk
endpoint changes by $o(1)$ after scaling. The difference in
mesh lengths and the final $O(q+L)$ positions have vanishing
cost by the bounds in §2.2 and CF (9), or directly by the
bounded single increments and the deterministic bound on
the number of omitted positions.

Average with the indicator of $C$. The omitted preceding
barriers cost $o(1)$ uniformly for each exposed string, and
(7a) bounds the new denominator below. We conclude that
the transform differs from the indicated limit by $o(1)$
uniformly on these checked bridges. By positivity of the
mixture in §2.2 we can take absolute differences **before**
summing over $a_0\in E$. Equation (6), at power $D>B$,
transfers this statement to the original sample after the
conditioning. Restore the true marks by §3.1 and the terminal
part by §2.2.

This proves the transform version of (4). To see why it
extends to all bounded continuous tests, take arbitrary
weights $0\le w_s(a)\le1$ on the conditioned sample.
The resulting subprobabilities are tight by §3.3.
Along any subsequence with their masses converging to
$\theta$ the transforms determine the joint law of the
path and centered process as $\theta$ times the proposed
law. The occupation identity of LT §6 passes to all
subsequential limits. In fact for a compactly supported
continuous $g$ the discrete integral of $g$ against
$L_s(t,\cdot)$ differs from $\int_0^t g(A_s(r))\,dr$
by an error tending uniformly to zero by uniform continuity
and interpolation. Thus the continuous field in a limit
is uniquely determined by the path, including under the
subprobabilities. This gives the desired conclusion for
all the weights $w_s$. Choose the positive and negative
error sets of the test, treating real and imaginary parts
separately, to obtain (4). Taking the constant weight one
gives (3). Tests of polynomial growth follow by higher
moments and truncation, with the common range proved below.

The cumulative exact count divided by $\sqrt s$ equals
$pL_s(t,0)+s^{-1/4}H_s(t)$ on the interpolated mesh.
This proves the measure assertion. The law of $L_1^{(z),0}$
has tail $\exp(-l^2/2-|z|l)$ for $l\ge0$ by ML §6, and
in particular is positive almost surely. The continuous
mapping theorem gives the first line of (5), since dividing
the independent Brownian noise at this clock by its square
root gives a normal independent of the path. The second
line follows by taking the second moment of $H_s(1)$.

## 5. A single modulus range for all fixed moments

The issue is that expanding an arbitrarily high power in
(6) could shrink the permitted exponent. We give details
of a comparison with a fixed saving, following
[Occupation moments](occupation-moments.md), OM §6. Here
the high terminal condition gives an additional tool,
namely (7) even when the cut changes the standardized
endpoint by a growing amount.

Put
$$
      T_s^*=\|A_s\|_\infty+\|L_s\|_\infty+\|H_s\|_\infty .
$$
First we record an unconditioned bound for use on a suffix.
In the range of §2.1 let $\Sigma_1$ give mass $1/X$ to
$x\le X$ with the specified $s,d$ and $a\ge Y_*$, where
$\log Y_*\gg s^\delta$ and $\log X=O(s)$. In estimates
with a nonempty sample $\log X\asymp s$. Further restrictions
may be imposed for the upper bounds. For any fixed $P>0$
and $D>0$ we have
$$
 \int (1+T_s^*)^P\,d\Sigma_1
   \ll_{P,D} p_L s^{-1/2} e^{-c_3(2d-s)^2/s}+s^{-D}
 \tag{12}
$$
with $c_3>0$. For the centered process in this upper bound
one may replace level zero by any prescribed integer $h$,
centering by $p$ at every visit to $h$. One may also use
the truncated rewards at any such level with $C_k$ sufficiently
large depending on $P,D$.

### 5.1. A Gaussian factor outside the central range

To prove (12) let $b_*=2d-s$. For any variable $F_1$
depending on one half and at most $k$ extra bits of the
other half, and on a fixed endpoint parameter $b_*$,
$$
  \mathbb E_0\left[|F_1|\mathbf1_{\{S_s=b_*\}}\right]
   \le (\mathbb E_0|F_1|^2)^{1/2}
      \left(\frac{C}{\sqrt s}\Pr_0(S_s=b_*)\right)^{1/2}
   \ll (\mathbb E_0|F_1|^2)^{1/2}
                       s^{-1/2}e^{-c_3 b_*^2/s}.
 \tag{13}
$$
Indeed condition on the indicated bits. The probability
of completing them is bounded by $C/\sqrt s$ and has
expectation $\Pr_0(S_s=b_*)$. Use Cauchy–Schwarz and the
binomial bound $\Pr_0(S_s=b_*)\ll s^{-1/2}e^{-2c_3 b_*^2/s}$.
The latter follows, for example, by splitting into halves.
One half must have displacement of absolute value at least
$|b_*|/2$. Use its exponential tail and the maximal atom
bound on the other half.

Apply (7), expanding each even power of an increment of
(2) with the truncated marks. Split the increments at the
midpoint before taking the powers, using the triangle
inequality. On the second half read the walk relative to
its prescribed endpoint, which is permissible under
$\{S_s=b_*\}$. The fair estimates for (8), (10) at twice
the order apply in (13) with constants uniform in that
endpoint. For the count difference use the individual level
bounds when $|h-h'|>\sqrt s$. For the path use increments,
which have the ordinary fair law up to reversal of sign.
Hence the normalized increment bounds of §3.3 hold in
$\Sigma_1$ with an extra factor
$$
                       p_L s^{-1/2}e^{-c_3 b_*^2/s}
$$
and an additive error smaller than any requested inverse
power. The mass has the same bound by (7) with the weight
one. Restore true marks by §3.1 at a high enough power.

Here is one way to carry the additive errors through the
suprema. Include $s^{-D'}$ in the preceding factor and divide
the measure by the resulting sum. Any nonzero mesh distance
is at least $1/s$ in time or $1/\sqrt s$ in space. For the
finitely many moment orders needed for the dyadic argument,
we can take all additive errors smaller than $s^{-D'}$
times the smallest nonzero mesh power occurring there.
Thus after division the bounds of §3.3 hold exactly up to
constants on the mesh, hence by interpolation everywhere.
Use that argument on the finite measure of bounded mass,
taking $D'\ge D$, to obtain (12).

For later use, even with any one fixed logarithmic truncation
$k$ tending to infinity sufficiently fast for a specified
order, the truncated process admits (12) without restoration
of the true marks. The constants may depend on the chosen
order. In applications at successively higher orders below
one can choose $C_k$ anew.

### 5.2. Controlling the two pieces at a fixed power of the modulus

Keep the high range of (12) and give each retained start in
a prescribed odd class weight $Q/X$, obtaining $\Sigma_Q$.
Take $\log X\asymp s$ with fixed comparison constants.
For fixed $B\ge0$ we will use a single $\kappa_B>0$,
independent of $P$, such that for $Q\le e^{\kappa_B s}$
$$
 \int (1+T_s^*)^P\,d\Sigma_Q
    \ll_{P,B} p_Ls^{-1/2}e^{-c_3(2d-s)^2/s}+s^{-B-5}.
 \tag{14}
$$
In the central samples of §1 restricted further by $E$,
the first term on the right can be replaced by a constant
times the unrestricted-class mass of that restricted sample
at $Q=1$. In the terminal interval sample use $X=2Y\Lambda$
and restrict $a$ to that interval. In the input sample use
$Y_*=H^{1/2}$, losing only $O(H^{-1/2}+Q/X)$ in mass, since
$x\le\Lambda a$. This loss is harmless at every fixed power.
We prove below that the resulting bound gives the assertion
for the original normalized samples.

Let $m_2=\lfloor c_2' s\rfloor$ be small enough that
$m_2\le(\log_2 X)/8$, and $m=\lfloor c_1' s\rfloor$ much
smaller. Use $m$ small enough also that $d-m\gg s$ and
$s-\nu d-m\gg s$. Split the string at $m$. On each piece
use the maximum discrepancy relative to its start, the
maximum visit count at a single level, both divided by
$\sqrt s$, and the maximum absolute partial sum of the
truncated rewards there divided by $s^{1/4}$. Truncate using
only the preceding $k$ bits **within** the piece, skipping
the first $k$ positions. The specified levels for the
centered sums on relative walks are zero in the first
piece and $-S_m$ in the second. Denote the sum of the three
statistics in each piece by $F_1,F_2$ respectively. Outside
the exception of §3.1,
$$
           T_s^*\le F_1+F_2+2k s^{-1/4}.
 \tag{15}
$$
This follows by splitting each count or partial sum at
$m$ and translating the levels. Conversely each $F_i$
is at most $2T_s^*+2k s^{-1/4}$ there, by subtracting
prefixes. The exceptional probability for $\Sigma_Q$ at
arbitrary powers will be justified in §5.3.

First compare
$$
                \int \min\{(1+F_i)^P,s\}\,d\Sigma_Q
 \tag{16}
$$
with the corresponding integral in $\Sigma_1$, also retaining
any terminal restriction used in the sample. Use
[Prefix projection](prefix-projection.md), PP (2), (7a),
with a fixed saving $A=B+9$. For $F_1$ cut at $m_2$,
disclosing the first $m$ bits. For $F_2$ cut at $m$, so
$S_m$ and the entire later word are known. First choose
$c_1'$ sufficiently small to permit the disclosure at the
larger cut, then choose $\kappa_B$ sufficiently small for both
comparisons. The logarithmic truncation in $F_i$ imposes no
condition on PP's window constants, since $F_i$ is computed
from the disclosed data.

For either cut at $m'$ the earlier tests of $r_L$ are exact
additive comparisons outside $x\le X^{1/2}$, by TC (14).
The product in PP excludes all barriers inside the first
$m'$ positions. Test those crossing the cut by the edge bits
and $T^{m'}x$. The continuation and the accumulated count
then specify the rest of the membership test including the
individual terminal $a$ and any condition on it. This is
PP §6 on the part $s\ge m'$. The total cost for the integrals
in (16) is $O_B(s^{-B-8})$ after the truncation factor $s$.
For $\Sigma_1$ the comparison of $F_i$ with $T_s^*$ and
(12) give the right side of (14), using §3.1 at high order.
In the central samples with the further condition $E$, the
same argument uses the already proved individual-order bound
in §3.3 at $Q=1$, as soon as $E$ has enough mass there.

In detail, without the truncation factor the same PP
comparison gives error $O_B(s^{-B-9})$ between the masses
of any specified terminal set for $\Sigma_Q$ and $\Sigma_1$,
up to the negligible lower edge. In both samples of §1 the
mass before $E$ is comparable to $s^{-3/2}$ by CL (5) or
ReC (4). If the relative probability of $E$ is at least
$s^{-B}$ in the original sample then its $\Sigma_1$ mass is
equivalent to its $\Sigma_Q$ mass and its relative probability
at $Q=1$ is at least $s^{-B-1}$ eventually. Thus §3.3 applies
there with the enlarged exponent $B+1$. This establishes
the conditional assertion for (16).

### 5.3. Removing the bounded truncation

For each fixed $\beta>0$ and $D>0$ we can arrange
$$
          \Sigma_Q\{F_1+F_2>s^\beta\}
             +\Sigma_Q\{\text{exception in §3.1}\}
                                    \ll_{\beta,D} s^{-D}
 \tag{17}
$$
without any further dependence of $\kappa_B$ on the power.
Here the constants defining the logarithmic buffers can
depend on $\beta,D$. For the first piece the parity bijection
gives the fair law up to exponentially small absolute mass
on the first $m+k+l$ bits before imposing any other conditions,
where $l$ is the shorter block length in §3.1. This covers
also the local tests crossing the cut. The fair estimates
of §3 at sufficiently high order, with the one- and
two-dimensional supremum arguments there, give (17) for
this part by Markov.

For the other piece put $r=u_m$, $y=T^m x$,
$Y_r=X3^r2^{-m}$, $U=2Y_r$. Outside a cost $O(s^{-D-2})$
under $Q/X$ one has
$$
            |2r-m|\le s^{2/3},\qquad Z_m\le s^K ,
$$
where $K$ is a sufficiently large fixed number depending
on $D$. This follows on the first $m$ bits from the fair
sign tail and $\mathbb E_0 Z_m=m/4$. For each retained
$r$, $\log U\asymp s$ and $y\le U$. At fixed $r,y$ the
possible $x$ lie in an interval of length $s^K 2^m3^{-r}$.
Their number in the class times $Q/X$ is at most
$$
                   s^K/Y_r+Q/X\ll s^K/U .
 \tag{18}
$$
Here $Q3^r2^{-m}\le1$ follows from $r=m/2+O(s^{2/3})$
and the small fixed choice of $\kappa_B$.

Necessarily $r_L(y)=s-m$ with $d-r$ odd inputs and the same
high candidate. These new counts satisfy
$d-r\asymp s$ and $s-m-\nu(d-r)\asymp s$ by the choices of
$m$ and the assumed linear bounds. Hence we can apply (12)
with input bound $U$ to those **unrestricted** $y$, with
the designated level $m-2r$. The scale $s-m$ is comparable
to $s$. The estimate at sufficiently high order makes the
mass with $F_2>s^\beta/2$ less than $s^{-D-K-3}$ up to
a constant, on choosing the truncation constant for that
order. All local exceptions wholly in the second piece
satisfy the same bound by (7) and §3.1. Choose the buffer
constants large enough for all the finitely many uses,
first fixing $K$, then the moment orders, then the buffers.
There are at most $s+1$ values of $r$. Equation (18)
therefore proves (17).

Finally choose $\beta$ with $\beta P<1$ and take $D>B+P+10$.
Off the events of (17) the truncation in (16) is inactive
for large $s$, and (15) applies. On the other events use
$T_s^*\ll s^{3/4}$. This proves (14) and its conditional
version. After dividing by the sample mass, at least a
constant times $s^{-3/2-B}$ in the conditional case, all
fixed norm moments are bounded with the same exponent.
We can decrease that exponent once to fit the transform
and tightness arguments of §§3–4. This proves Theorem 1.

## 6. Stopping on one date or with a logarithmic weight

We give two consequences on populations for which the odd
count or the magnitude of the candidate can vary.

### 6.1. A single candidate date

Use DD (1), (2), so
$$
 n=\log_2 X,\quad D_0=n/\lambda,\quad
 c\in\{2,3\},\quad\ell_c=c-\lambda,\quad
 j=s+(c-2)d,\quad z_j=\frac{\lambda j-cn}{\ell_c\sqrt{2D_0}},
 \qquad
 L=(\log D_0-\tfrac32\log\log D_0)/I+O(1).
$$
Take $1\le x\le X$ in one prescribed odd class $b\bmod Q$
with $Q\le X^\kappa$, at the specified candidate date $j$.
Choose a sufficiently small fixed $\kappa>0$ as before.
For a path $\mathbb W$ write $L^{\mathbb W}$ for its
continuous occupation density. In both cases below the limit
of $\mathcal X_s$ is
$$
                (\mathbb W,L^{\mathbb W},
                    \sigma\widetilde W(L_\cdot^{\mathbb W,0})),
 \tag{19}
$$
where the driving $\widetilde W$ is independent of $\mathbb W$.

* For $j/(cD_0)\to u\in(0,1)$ take all candidates at that date.
  Then $\mathbb W$ is ordinary Brownian motion. The additional
  coordinates in DD (20) have joint limit
  $(\mathbb W(1),(\ell_c/c)\mathbb W(1))$.
* For $z_j\to z\in\mathbb R$ take the high candidates
  $a\ge Y_0=\exp(n^{1/8})$ at that date. Then $\mathbb W$
  has Brownian law conditioned on $\mathbb W(1)>z$. The
  coordinates in DD (21) have joint limit
  $(\mathbb W(1),(\ell_c/c)(\mathbb W(1)-z))$.

In both cases $x/X$ and $a/(X3^d2^{-s})$ also converge
jointly in law to the same uniform variable on $[0,1]$,
independent of (19). The path, field and centered process
in (19) have convergence of every fixed norm moment.
The two conclusions persist with a fixed extra requirement
$h(a)>L+k$ for $k\ge0$.

Indeed DD (5)–(7), (20), (21) give the scalar assertions
including the uniform variables, and sample mass comparable
to $1/n$ under $Q/X$. Let $b_*=(cd-j)/\sqrt{2j/c}$. First
keep $b_*$ in a compact set and in the second case require
$b_*\ge z+\epsilon$ for a fixed $\epsilon>0$. Then
$s\sim 2j/c$, $(2d-s)/\sqrt s=b_*+o(1)$ and
$$
       \log_2 H=n-\lambda j/c+
                              (\ell_c/c)b_*\sqrt{2j/c}
$$
is comparable to $n$ or to $\sqrt n$, respectively.
Theorem 1 applies on each such pair with the input bound.
The extra condition on $h(a)$ retains a fixed positive
fraction uniformly there. This follows from ReC (5) with
the first $L+k$ bits, TC (14) above $3^{L+k}$ and
$p_{L+k}/p_L\gg_k1$ by CD (9). Excluding $a<Y_0$ costs
less than any inverse power of $n$ on these pairs by
$x\le\Lambda a$. All limiting bridge expectations are
continuous in the endpoint, for example by applying (3)
on a diagonal sequence of samples approximating any
converging sequence of endpoints. The same argument gives
uniformity on the compact set. Equation (4) permits any
bounded weight of the integer $a$ at a given pair, so we can
retain $a/H$. Its difference from $x/X$ is at most
$d/(3H)$ there. Mix the bridge laws using DD (20), (21)
and then remove the compact cutoff and $\epsilon$ by those
scalar limits. A Brownian bridge to an independent standard
normal endpoint gives Brownian motion, and restricting the
endpoint gives its conditional version. This proves the
claimed weak convergences.

For the moments, on the early dates the excluded small
candidates have mass $O(X^{-c_4})$ by DD §5 for some
$c_4>0$. On both date ranges the high candidates satisfy
$d\asymp s\asymp n$ and $s-\nu d\asymp n$ outside a mass
smaller than any inverse power. Indeed use DD (9), (12)
with the fixed tolerance sufficiently small. The fixed
exponential range needed for this use follows directly
from DD §3. First failing marks above $X^{\epsilon_1}$
have a power saving even after paying $Q$, and the
remaining ones use ML (11) with $\gg n$ odd inputs.
Both savings are independent of the desired moment order,
since the resulting error for marks above $Y_0$ is
$O(Y_0^{-c_5}+X^{-c_5})$ for some $c_5>0$. This controls
all fixed powers of the trivial bound $O(n^{3/4})$.
For each remaining $d$ use (14) with $B=0$, $Y_*=Y_0$.
Summing the Gaussian factors costs $O(\sqrt n)$ since
$2d-s=cd-j$. As $p_L\asymp 1/n$, the resulting bound is
$O_P(1/n)$ in the unnormalized measure, as needed.
Higher moments give uniform integrability.

### 6.2. A high cap with weight $1/x$

Take $s=2d$, the horizon in (1), and a fixed interval
$0\le v<w<\infty$. Use the weights in TC (2) normalized
to probability, with
$$
                 \max(d,R_0^{vd})<a\le R_0^{wd},
                         \qquad R_0=4/3 ,
$$
and optionally $h(a)>L+k$ for any fixed $k\ge0$.
Take $Q\le e^{\kappa d}$ odd with $\kappa>0$ sufficiently
small. Then (3) holds with $z=0$, jointly with a uniform
limit on $[v,w]$ of $\log_{R_0}(a)/d$ independent of the
processes.

For $v>0$, cover by doubling intervals with at most a
partial last interval. On each full interval $[Y,2Y)$
we can replace $1/x$ by $(1+O(d/Y))/(a\Lambda)$ uniformly
by the record bound. Use (4) for bounded continuous tests,
including the weight $Y/a$ and the terminal conditions in
the remaining sum. Before those conditions the unweighted
sample mass times $1/(Y\Lambda)$ is $O(1/(Qs^{3/2}))$
by CL (5). Thus each interval contributes at most $O(1/d)$
in the TC normalization and its absolute decorrelation
error is $o(1/d)$ uniformly, including the partial interval
by (4). Sum over $O(d)$ intervals. TC (3) supplies the
height distribution and the positive denominator, since
$2dp_L/\mu$ is bounded above and away from zero.
For $v=0$ first cut at $R_0^{\epsilon d}$ for
$\epsilon>0$, then let $\epsilon$ tend to zero using TC (3)
for the discarded mass. This last assertion is weak
convergence. No moment estimate for the low part of this
weighted sample is needed.

## 7. References and limits

The Collatz estimates used above are paper proofs in
[CL](candidate-law.md), [ReC](restart-clocks.md),
[PP](prefix-projection.md), [DD](descent-dates.md),
[TC](terminal-cap.md), [CD](critical-descent.md),
[CF](cut-fluctuations.md), [VC](visit-concentration.md),
[OM](occupation-moments.md), [ML](minimum-local-time.md),
[LT](local-time.md) and [RC](record-cuts.md).
For the published mixing method see
[T. Tao, *Almost all orbits of the Collatz map attain
almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12. For classical
occupation limits see [A. N. Borodin, *On the Asymptotic
Behavior of Local Times of Recurrent Random Walks with Finite
Variance*](https://doi.org/10.1137/1126082).

These results use a high scale at the candidate. In particular
the argument for the fourth-root moments does not apply just
by taking $a=1$ as a fixed terminal in CF (1). For that
setting see [Fourth-root moments](fourth-root-moments.md).
[Large corrections](large-corrections.md), §8.2, treats
extreme corrections on the high populations, specifying
when the comparison omits an end segment.
A first failed test need not locate the true minimum. The assertions give
no exclusion of exceptional individual trajectories.
