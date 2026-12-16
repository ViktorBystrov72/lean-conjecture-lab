# A Poisson law at the threshold for local Collatz descents

## 1. The finite test and its transition

Use $T(2k)=k$, $T(2k+1)=3k+2$ and $y_i=T^ix$. Write
$u_i$ for the odd count up to time $i$, $S_i=2u_i-i$,
$s$ for the first shortcut time of the global minimum $a$,
and $d=u_s$. For $i<s$ let
$$
 h_i=\min\{k\ge1:y_{i+k}<y_i\},\qquad J_s=\max_{i<s}h_i .
$$
Every such $h_i$ is at most $s-i$. At a positive integer
horizon $L$, let $r_L$ be the first index with no strict
descent in the following $L$ steps. In particular
$r_L=s$ if and only if $J_s\le L$. This is the test in
[Local descent](local-descent.md), LD. Use an empty maximum
of zero when $s=0$.

Fix $a\ge1$ prime to three with $\min_i T^ia=a$,
$|s-2d|\le C\sqrt d$, $d\to\infty$. The sample consists
of all starts with this first minimum and pair of clocks.
Allow any fixed interval of the terminal correction
$a-x3^d2^{-s}$ retaining positive limiting mass, and a single
starting class modulo any odd $Q$ with $\log Q=o(d)$.
Use equal probabilities. In particular this covers the full
layer $\mathcal D_d$ of [Full clock law](full-clock-law.md),
FCL, with $a=1,s=2d$ and terminal correction below $1/4$.

For independent fair bits $B_1,B_2,\ldots$ define
$$
 \nu=\log_2 3,\quad q=1/\nu,\quad
 V_k=\nu\sum_{i=1}^k B_i-k,\quad
 \tau=\min\{k\ge1:V_k<0\},\quad
 p_L=\Pr(\tau>L),\qquad \mu=\mathbb E\tau.
 \tag{1}
$$
Here $V_0=0$, $p_0=1$. No nonempty increment of this walk
can be zero, and its drift is negative. The constants are
unrelated to the stationary mark probability in
[Local time and exact cuts](local-time.md), LT. Write
$$
 I=q\log(2q)+(1-q)\log(2(1-q)),\qquad
 l_d=\frac{\log d-\tfrac32\log\log d}{I},\qquad
                   \theta_s=\frac{s p_L}{\mu}.
 \tag{2}
$$
Logarithms without a base are natural.

**Theorem.** Uniformly over positive integers $L$,
$$
                 \Pr(J_s\le L)=\exp(-\theta_s)+o(1).
 \tag{3}
$$
The transition occurs at $L=l_d+O(1)$. For bounded
$L-l_d$ the intensity is
$$
 \theta_s=\frac{2 I^{3/2}}{\mu}\,e^{-I(L-l_d)}
                            \big(\mathcal H(qL)+o(1)\big),
 \tag{4}
$$
where $\mathcal H$ is the bounded positive periodic function
in (9). Its discontinuities form a dense countable set.
Keeping $p_L$ in (3) includes this arithmetic variation.

Here are two more precise conclusions in the transition band.

* If $\theta_s\to\theta$, the strict record positions $i<s$
  with $h_i>L$, divided by $s$, converge as a point process
  to a Poisson process of intensity $\theta\,dt$ on $[0,1]$.
  In particular $r_L/s$ tends in law to the minimum of 1
  and an exponential variable of rate $\theta$.
* The total number of positions $i<s$ with $h_i>L$ is
  approximated in total variation by a compound Poisson law.
  Its intensity is $\theta_s$, and its positive integer mark
  $K_L$ in (12) counts failures within a single long descending
  ladder interval of the reference walk. Exactly
  $\mathbb E K_L=\mu$. This accounts for overlapping failures.

When $(2d-s)/\sqrt s\to z$ these limiting point processes
are independent of the limiting path and local times of
[Exact dates, paths and local times](minimum-local-time.md),
ML (15). For a varying mark law take subsequences as specified
in §3. Section 7 applies the result to the weighted, fully
finite test LD (4) without assuming that the proposed terminal
value really is a global minimum.
[Prefix projection](prefix-projection.md), §5, extends (3),
(13), (20) and the independence statements to a single
exponential range of odd $Q\le e^{\kappa d}$.
[Large corrections](large-corrections.md), Theorem 2, also
retains the extreme correction process at balanced visits.

## 2. The first descending ladder interval of the fair walk

Set $a_n=\Pr(V_n>0)$ for $n\ge1$. Then
$$
 \sum_{n\ge0}p_n z^n=
                  \exp\left(\sum_{n\ge1}\frac{a_n}{n}z^n\right).
 \tag{5}
$$
We include a proof of this form of the Sparre Andersen identity.
For fixed $n$ take labeled independent increments. Perturb them
by arbitrarily small independent continuous noises, small enough
to preserve the sign of every nonempty subset sum. This is possible
since there are finitely many possible unperturbed sums at these
lengths, none zero. Almost surely disjoint nonempty subsets now
have different averages.

For any permutation of the labels written as cycles, rotate
each cycle so that its partial sums lie strictly above the
line of its own average at every interior vertex. Subtract
that average and start at the unique cyclic minimum to see
existence and uniqueness. Order the cycles by increasing
average and concatenate them. The cycle boundaries are
precisely the vertices of the lower convex minorant of the
cumulative path, since the segment slopes increase strictly
and the interior points lie above each chord. Conversely this
minorant recovers all the cycles, including their cyclic order.
This is a bijection to linear orders of the labels. Every cycle
has positive sum exactly when all nonempty partial sums of
the linear order are positive, since the first slope is the
smallest prefix average.

For a permutation with $m_j$ cycles of size $j$, the expected
indicator that all cycle sums are positive is $\prod_j a_j^{m_j}$
by independence on disjoint cycles and sign preservation.
The fraction of such cycle types is
$\prod_j(j^{m_j}m_j!)^{-1}$ for $\sum j m_j=n$.
On the linear side the expected indicator is $p_n$ by exchangeability.
Summing over types proves the formal identity (5).

Put $\beta=\log(q/(1-q))$ and define the one-periodic function
$$
        F_0(r)=
  \frac{\exp(-\beta\{-r\})}
       {(1-e^{-\beta})\sqrt{2\pi q(1-q)}} ,
 \tag{6}
$$
where braces mean fractional part in $[0,1)$. Stirling's formula
gives
$$
                  a_n=e^{-In}n^{-1/2}(F_0(qn)+o(1)).
 \tag{7}
$$
Indeed the first binomial mass in the tail has index $\lceil qn\rceil$.
Expanding the entropy exponent to first order gives the factor
$e^{-\beta(\lceil qn\rceil-qn)}$. The ratios of consecutive masses
along the tail tend at each fixed displacement to $e^{-\beta}$
and are bounded by this constant throughout. Sum the geometric
majorant. The estimate is uniform in the fractional displacement.

Write $b_n=e^{In}a_n/n$, $P_n=e^{In}p_n$. Equation (5) gives
$$
 \sum_{n\ge0}P_n=\exp\left(\sum_{n\ge1} b_n\right)<\infty,\qquad
 \mu=\sum_{n\ge0}p_n=\exp\left(\sum_{n\ge1} a_n/n\right).
 \tag{8}
$$
In fact $P_n\asymp n^{-3/2}$ for $n\ge1$. The lower bound
is $P_n\ge b_n$. For the upper one, in each convolution of
$k$ positive indices summing to $n$ some index is at least
$n/k$. Its weight is at most $C(k/n)^{3/2}$. Choose that
index in at most $k$ ways, sum the other weights, then sum
$C k^{5/2}n^{-3/2}(\sum b_i)^{k-1}/k!$.

Differentiating the rescaled generating series gives
$nP_n=\sum_{k=1}^n k b_k P_{n-k}$. The terms $k\le n/2$
contribute $O(n^{-1})$ by the preceding bound. For $k>n/2$
multiply the identity by $\sqrt n$ and first keep $j=n-k$
bounded. By (7) the resulting factor $\sqrt n\,k b_k$ equals
$F_0(q(n-j))+o(1)$. The factors are bounded for all $k>n/2$,
so (8) removes the truncation. Therefore
$$
 \begin{split}
  \mathcal H(r)&=\sum_{j\ge0}P_j F_0(r-qj),\\
  p_n&=e^{-In}n^{-3/2}\big(\mathcal H(qn)+o(1)\big).
 \end{split}
 \tag{9}
$$
The sum is uniformly convergent. The function is bounded
above and away from zero, and has a downward jump at every
$qj\bmod1$. Indeed one summand has this jump, and the remaining
sum is continuous there by uniform convergence and irrationality
of $q$. At all other points it is continuous. Substitution
in (2) proves (4). In particular if $\theta_s$ stays bounded
above and below by fixed positive constants then $L-l_d$ is
bounded, and conversely.

## 3. What is counted in each ladder interval

For *any* path with strictly smaller final value than all
previous ones, write its successive strict lower record times
as $0=i_0<i_1<\cdots<i_m=s$. Then
$$
      h_{i_j}=i_{j+1}-i_j,\qquad
      h_i\le i_{j+1}-i\quad(i_j\le i<i_{j+1}).
 \tag{10}
$$
Thus $J_s$ equals the largest gap of these records and the
first failure before $s$, if any, is the beginning of the
first gap longer than $L$. If $s$ is a global minimum and
there is no such gap, the first failure is $s$. The same
gap comparison holds in
the infinite reference walk for each completed interval.

On the integer paths define two positive measures
$$
 \Pi_s=\sum_{\substack{0\le i<s\\i\ {\rm strict\ record},\ h_i>L}}
              \delta_{i/s},
 \qquad
 \Gamma_s=\sum_{\substack{0\le i<s\\h_i>L}}\delta_{i/s}.
 \tag{11}
$$
Time zero is a strict record by convention. For a reference
excursion from zero until the first strict descent $\tau$ in
(1), define the mark by
$$
      K_L=\#\{0\le i<\tau:
                     \min_{1\le k\le L}(V_{i+k}-V_i)>0\}
                     \quad\text{conditional on }\tau>L .
 \tag{12}
$$
This uses only the excursion itself. For $i+L\ge\tau$ the
test already fails at time $\tau$ if $i<\tau$. Therefore
$1\le K_L\le\tau-L$ under the conditioning. The conditional
tail of $\tau-L$ is bounded by $C e^{-I j}$ at distance $j$
by $p_{L+j}/p_L$ and (9). Before conditioning, the expected
count inside this first excursion is
$$
        \sum_{i\ge0}\Pr(i<\tau)\,p_L=\mu p_L .
$$
Indeed $i<\tau$ depends only on the first $i$ bits,
and the test at $i$ on the next $L$. The count vanishes
when $\tau\le L$. This proves $\mathbb E K_L=\mu$.

In the transition band take any subsequence on which
$\theta_s\to\theta$ and $K_L$ converges in law to a mark $K$.
Such further subsequences always exist by the uniform exponential
tails. We prove joint weak convergence of finite measures
$$
             (\Pi_s,\Gamma_s)\ \Longrightarrow\
       \left(\sum_j\delta_{T_j},\ \sum_j K_j\delta_{T_j}\right),
 \tag{13}
$$
where the $T_j$ are the Poisson points of intensity
$\theta\,dt$ and the $K_j$ are independent marks with law
$K$, independent of the locations. In particular the total
of $\Gamma_s$ is within $o(1)$ in total variation of a
compound Poisson variable of intensity $\theta_s$ and mark
law $K_L$. Indeed both totals converge along the stated
subsequences to the same integer law, and weak convergence
of integer-valued variables to an integer law implies total
variation convergence by truncation to a finite set and
testing half-integer boundaries. The subsequence argument
then gives the claim for the entire band.

## 4. The fair walk and the uniform binary bridge

First use independent fair bits. A test at time $i$ in this
model means
$$
             V_{i+k}>V_i\quad(1\le k\le L).
 \tag{14}
$$
Use it only for $0\le i\le s-L$. For the first measure
in (11) require also $V_i<V_j$ for $j<i$. Let the successive
strict descending ladder intervals of $V$ have lengths
$\tau_1,\tau_2,\ldots$ and left endpoints
$R_j=\tau_1+\cdots+\tau_{j-1}$. These intervals, including
their bit strings, are independent copies of the first one
by independence after a finite stopping time. Up to time $s$
at most $s+1$ intervals need be considered. By (8), (9)
and the maximal second-moment inequality,
$$
   \max_{j\le s+1}|R_j-\mu(j-1)|=o_{\mathbb P}(s),
          \qquad \max_{j\le s+1}\tau_j=O_{\mathbb P}(\log s).
 \tag{15}
$$

At the deterministic locations $\mu(j-1)/s$ in $[0,1]$
take independent indicators of probability $p_L$, with
independent conditional marks $K_L$ when selected. This gives
(13) in the limit. For example at bounded nonnegative
continuous tests $f,g$, the Laplace functional is a product
of factors
$$
        1-p_L\big(1-e^{-f(t)}
                                   \mathbb E e^{-K_L g(t)}\big)
$$
at those points. Since $p_L=O(1/s)$ the logarithm tends
by Riemann summation to
$-\theta\int_0^1(1-e^{-f(t)}\mathbb E e^{-K g(t)})\,dt$.
Uniformity of the integrands follows from the common bound
on the mean mark. This identifies the asserted independent
marking.

Use the actual indicators $\mathbf1_{\{\tau_j>L\}}$ and their
marks in this deterministic construction. Moving the points
to $R_j/s$ and distributing each mark over its individual
positions in the interval does not affect the weak limit,
by (15) and tightness of the total mark. End effects disappear:
a deterministic location within distance $\delta$ of 1 has
a selected point there with probability in aggregate $O(\delta)+o(1)$,
and away from that strip the actual and deterministic inclusion
rules agree with probability tending to one. We used (10) to
exclude any additional failures in shorter intervals. This
proves (13) in the fair law.

The limit is independent of the rescaled sign walk
$A_s(i/s)=S_i/\sqrt s$ with continuous interpolation.
To see this, generate the first $s+1$ ladder intervals
by independent indicators for $\tau_j>L$ and independent
draws from their long and short conditional laws. Use all
the short draws to make a second walk, including at indices
where the original used a long draw. This second walk is
independent of the indicators and all long draws. The number
of replacements is bounded in probability, and the total
length of the replaced and replacing strings is
$O_{\mathbb P}(\log s)$ by (15) and the bound $L=O(\log s)$.
Both walks cover time $s$ since every interval has positive
length. After deleting the differing strings the remaining
bits agree in order. At any common time the numbers of shared
bits read therefore differ by at most the total deletion
length. Since each sign has magnitude one, the sup distance
of the scaled walks is $o_{\mathbb P}(1)$. The deterministic
point construction above depends only on indicators and long
draws. The fair invariance principle and the two approximations
give the asserted independence.

Now condition on $u_s=d$, uniformly among strings of length
$s$ with this total. For any fixed $t<1$ all the tests at
positions up to $st$ involve only bits through $st+L$.
On the prefix of any fixed larger fraction $t'<1$, the
likelihood ratio for this conditioning is bounded and
converges on compact normalized heights to the Gaussian
bridge likelihood ratio, by the binomial formula as in
[Cut fluctuations](cut-fluctuations.md), §4. It changes
only the limiting walk, to the bridge ending at $z$,
because the point measures are independent of it.
For the last $\delta s$ positions the probability of any
test (14) succeeding is $O(\delta)+o(1)$ by a union bound:
each window of $L$ bits has probability at most $C p_L$
by the complementary binomial bound. Thus (13) holds also
on the uniform binary bridge, jointly and independently of
the limiting bridge path. The path tightness at the terminal
end follows by reversal as in the same reference.

## 5. Comparing true records with the additive walk

For the integer path use $V_i=\nu u_i-i$. In this section take
$L-l_d$ bounded. Choose $D=\lceil C_1\log s\rceil$ with
$C_1$ large and $D>L$. With probability tending to one, for
every $j<i\le s$ with $i-j\ge D$ we have
$$
                       V_i-V_j\le-c_1(i-j)
 \tag{16}
$$
for an absolute $c_1>0$. Indeed
$V_i-V_j=-(1-\nu/2)(i-j)+(\nu/2)(S_i-S_j)$.
Use FCL (4), or ML §3.3 at a general fixed minimum.
The same event holds on the uniform binary bridge by a union
bound with the sign tail, allowing a factor $O(\sqrt s)$
for the total. On (16) strict descending records of $V$ at
each time can be tested using only the preceding $D$ steps,
or all its past when shorter.

For the actual trajectory ML (14) gives, on every subinterval,
$$
       2^{V_i-V_j}\le y_i/y_j<2\cdot2^{V_i-V_j}.
 \tag{17}
$$
The ratio after removing the multiplier is a product of
factors $1+1/(3y_k)$ on odd inputs, with the full product
less than two. Thus all the long comparisons of (16) are
strict descents of the actual trajectory too. For a short
comparison of $k\le D$ steps from a state $y_j>3^D$,
the direction is exactly the sign of $V_{j+k}-V_j$.
For a positive change the multiplier alone suffices. For
a negative change it is at most $1-2^{-k}$, since its
numerator at denominator $2^k$ is integral. The additive
correction is at most $(3/2)^k-1$, strictly smaller than
$2^{-k}y_j$.

For $s-j\ge M=\lceil C_2\log s\rceil$ with $C_2$ large
enough, (16), (17) imply
$y_j>a\,2^{c_1(s-j)}/2>3^D$ for large $s$.
Consequently at all $i\le s-M$, a true failure $h_i>L$
is equivalent to (14), and the true record requirement
is equivalent to the last-$D$ test on $V$.

### 5.1. The last logarithmic number of steps

The estimate we need at the end is
$$
              \max_{0\le j\le M}|S_s-S_{s-j}|
                                  =O_{\mathbb P}(\sqrt M)
 \tag{18}
$$
on the integer sample. Here $M$ can be any fixed multiple of
$\log s$ rounded up. Apply [Window comparison](window-comparison.md),
WC (2), to reverse positions from $\lceil\sqrt M\rceil$ through
$M$. As in [Concentration of visits](visit-concentration.md),
VC §4.1, cut into octaves starting at $\lceil\sqrt M\rceil$,
split each into the same sufficiently large fixed number
of cells, and group cells by their index and the octave
number modulo 5. Each of the fixed number of groups satisfies
WC (2). In one group consider the sum of the absolute maxima
of relative walk increments on its cells. It is observed
from the bits in the group. Its reference expectation is
$O(\sum_j\sqrt{l_j})=O(\sqrt M)$, where $l_j$ are the
respective cell lengths. Indeed the last $M$ bits on the
reference bridge have bounded density relative to fair bits
by the complementary binomial bound, and the fair maximal
inequality applies on each cell. Use Markov and WC on each
group, then add the $\lceil\sqrt M\rceil$ omitted terms
trivially. This proves (18).

Since $L\asymp\log s$ in the band, (18) gives
$V_{i+L}-V_i<-1$ on every available length-$L$ window in
this last part with probability tending to one. Thus (17)
gives a true descent and (14) cannot hold there either.
Positions with $i+L>s$ can never be failures. We may
increase $C_2$ by any fixed factor in this argument.

### 5.2. Removing a small terminal fraction

For $0<\delta<1/4$ the integer paths satisfy
$$
      \limsup_{s\to\infty}
      \Pr(\exists i\ge (1-\delta)s,\ i<s:\ h_i>L)
                                        \ll_C \delta .
 \tag{19}
$$
By the preceding argument only positions with $s-i\ge M$
need consideration. Use the same octave partition on reverse
positions from $M$ to $\lceil\delta s\rceil$, extending each
cell by $L$ to the left in reverse time, truncating to valid
bits. Choose $C_2$ sufficiently large and the fixed subdivision
sufficiently fine so the extended cells of any one group still
satisfy WC (2). For example take $L/M<\epsilon/10$ with the
$\epsilon$ of WC, use more than $10/\epsilon$ cells per octave
and take every fifth octave. The event of any success of (14)
in the unextended cells of that group is observable. In the
reference law the union bound over all these positions costs
$O_C((\delta s+1)p_L)=O_C(\delta)+o(1)$. Apply WC per group
and add the costs. The unconditioned $o(1)$ events in §5
are already common to all positions. This proves (19).

## 6. Joining the cell laws on the integer paths

Use the variation of WC proved in
[Cut fluctuations](cut-fluctuations.md), §5. For each fixed
$r$ one may observe up to $r$ deterministic windows, without
the separation condition, of sufficiently small relative length
$\epsilon_r$ and with distances to the terminal time tending
to infinity. The total variation conclusion holds for these
observations together, including the actual heights on each
window. The choice $\log Q=o(d)$ works for all fixed $r$.

We give details of the transfer since separate convergence
on a few intervals does not by itself imply a Poisson process.
Fix $\delta>0$ and work on $[0,1-\delta)$ first.
Let $f,g$ be continuous nonnegative tests there, obtained by
restriction from $[0,1]$. Optionally take a factor $F$ in
$[0,1]$ that is a bounded continuous function of a fixed
number $h$ of path evaluations $S_{\lfloor st\rfloor}/\sqrt s$
at times $t<1$.

Fix an integer $m\ge1$. Partition this time interval into
finitely many half-open cells of positive length, so short
that any $m+h$ of the corresponding bit windows, with $D$
preceding and $L$ following bits included where available,
meet the bound with $\epsilon_{m+h}$ for large $s$.
For the extra path evaluations take singleton windows.
At time zero the height is fixed. The number of cells may
depend on $m$ and $\delta$, and is fixed when taking the
limit in $s$. On one cell $I_j$ put
$$
         U_j=1-\exp\left(-\int_{I_j} f\,d\Pi_s
                                   -\int_{I_j}g\,d\Gamma_s\right).
$$
All these variables lie in $[0,1]$. On integer paths and
the reference bridge the local tests of §5 give these variables
from the extended windows outside exceptional sets of
probability $o(1)$. On the reference side use (14) and the
record test truncated to $D$. Consequently every expectation
$\mathbb E(F\prod_{j\in J}U_j)$ with $|J|\le m$ differs
between the two models by $o(1)$ for this fixed partition.

Approximate $\prod_j(1-U_j)$ by its inclusion-exclusion
expansion through order $m-1$. The absolute remainder is
bounded by the elementary symmetric sum of order $m$ in
the $U_j$, by the Bonferroni inequalities for independent
Bernoulli variables of the indicated probabilities conditional
on their values. This is a deterministic inequality on $[0,1]$.
After taking expectations it suffices to bound the remainder
in the reference model, since its order-$m$ expectations
are also transferred. In the reference limit the boundaries
of the cells carry no atoms almost surely. By (13) in that
model, $U_j$ is bounded in the limit by the indicator that
there is a Poisson point in $I_j$. Both limiting measures
have the same supporting points. The limiting expected
elementary symmetric sum is therefore at most
$$
              \mathbb E\binom{\operatorname{Pois}(\theta)}m
                         =\theta^m/m!.
$$
This bound is independent of the partition. Let $m$ increase,
choosing the partition anew before each limit in $s$.
The two Laplace functionals with the factor $F$ agree in
the limit. Equation (19) and its reference analogue let
$\delta$ decrease to zero.

These identities determine joint weak convergence. For example
the Laplace transforms at constant tests give tightness of
the total masses by continuity at zero, and the paths are
tight by ML (15). On the compact time interval, bounded mass
gives relative compactness of positive measures. The Laplace
functionals and the finitely many path evaluations determine
each subsequential law by approximation and continuity.
The local-time field is tight and determined by the path
by LT §6 and ML §3.3. This proves (13) jointly with the
claimed independent bridge and its occupation field. The
same assertion with a terminal correction retained follows
by using each fixed positive-mass interval, then a finite
grid and atomlessness as in WC (5).

By (10), the event $J_s\le L$ is exactly absence of points
of $\Pi_s$. Convergence of its integer total to a Poisson
variable gives (3) on the transition band. Likewise the first
such point, or 1 on the empty event, gives the asserted law
of $r_L/s$, using the avoidance probabilities on $[0,t]$
for $t<1$. Outside the band one can compare monotonically
with $L=\lfloor l_d+B\rfloor$ or $\lceil l_d-B\rceil$ at
fixed $B$, then let $B\to\infty$ using (9). The same
comparison applies to $\exp(-\theta_s)$. This proves (3)
along all sequences of $L$, hence uniformly. For a compact
range of scaled end heights, take subsequences of those
heights first. No limiting height is needed in (3).

## 7. A formula using only a finite test

Use exactly the notation of LD (1)–(5) in this section,
in particular $R=4/3$, $s=2d$ and
$$
 H_d(A)=
 \frac{2Q\sqrt{\pi d}}{\log R}
 \sum_{\substack{x\equiv b\bmod Q,\ r_L(x)=2d,\ u_{2d}=d\\
                  T^{2d}x\in A\cap[1,d]}} \frac1x .
$$
It uses only inputs $x\le dR^d$ and shortcut times through
$2d+L$. For odd $Q$ with $\log Q=o(d)$,
$L\ge\lceil\log_2(d+1)\rceil$ and any set $A$ of positive
integers,
$$
                H_d(A)=e^{-2d p_L/\mu}\xi(A)+o(1),
 \tag{20}
$$
uniformly in $A$, the class and the indicated lengths.
Here $\xi$ is the natural distribution of the global minimum
in ML (26)–(28), which does not assume all orbits converge.

It suffices to handle the transition band by LD (5) and (9)
above. As in LD §4, for any fixed finite set of terminal values
only actual first minima prime to three can survive for large
$d$. At each such minimum $a$ apply (3) on its fixed central
pair. The same limit with the weight $1/v(x)$ in ML (14)
follows by the terminal interval version and uniform
approximation on $[1/2,1]$. This multiplies the full weighted
answer by $e^{-2d p_L/\mu}$ up to $o(1)$. The power tail
LD (9) and the probability tail of $\xi$ remove the finite
restriction, uniformly in $A$. This proves (20). In
particular in the transition band $H_d(A)/H_d(\mathbb N_{>0})$
still tends to $\xi(A)$ in absolute error.

Normalize the weights on any fixed $A$ with $\xi(A)>0$.
In the transition band the polynomial moment limits of
[Occupation moments](occupation-moments.md) (2), §5 hold
with $z=0$ here as well. Indeed its §5 upper bounds before
normalization use only the lower cutoff on $L$ in this
section. Equation (20) keeps the normalizing mass bounded
away from zero, giving the same uniform integrability.
The weak limit is unchanged by §6, the bounded terminal
weight and the same tail truncation as above.

Formula (20) also holds when restricting to the sparse
verification of LD §5 with $K(d)\to\infty$ in that section.
For fixed scaled width $K>0$ there is the additional factor
$\Pr(\sup|\mathbb B|\le K)$ for a standard Brownian bridge.
Indeed the discrepancy-window exceptional probabilities
of LD §5 are $o(1)$ on each full pair, the success sandwich
there allows an error in the width tending to zero under
scaling, and the bridge maximum has no atoms. The joint
independence established in §6 gives the factor on the
transition band. In the other regimes use LD (5) and its
band version. A restriction to sparse verification here
is a per-input test. No fast summation over the exponentially
large range of starts is obtained from the formula.

Theorem (20) identifies the transition without needing
the fate of any single unbounded candidate record. In
particular it does not show that the limiting proportion
with minimum exceeding 1 vanishes.

## 8. Joint convergence with the centered cuts

There is a further independence statement. In the joint limit
of (13) and [Cut fluctuations](cut-fluctuations.md), CF (3),
the marked Poisson process is independent of both the bridge
and the Brownian motion driving the centered counts. Thus, for
example, restricting the integer sample to $J_s\le L$ in the
transition band leaves CF (3), (4) unchanged. Separate
convergences of the marginals would be insufficient here.

### 8.1. Rare windows and the zero excursions in the fair law

In the fair law the proof of CF §3 splits the mean-zero sign
walk into excursions from zero to zero. Those are different
from the descending ladder intervals of $V$. For fixed
$0<\epsilon<1/4$ call a zero excursion long if its duration
exceeds $\epsilon s$. Among the first $\lceil K\sqrt s\rceil$
zero excursions replace the long ones in the reward process
by fresh short ones, as there. In CF (8) the reward process
in the number of returns changes by $o_{\mathbb P}(1)$ for
each fixed $\epsilon,K$ on compact clock intervals within
the chosen horizon. This replacement process is independent
of the long indicators and all the long zero-excursion data.
CF §3 also approximates the walk itself by concatenating
the long zero excursions. We show that these same data
approximate both point measures in (11) in the fair model.

Write $r=\lceil\epsilon s\rceil$. The probability that (14)
occurs at some $i\le 2s$ within $r$ positions of a zero of
the sign walk is $O(\sqrt\epsilon)+o(1)$ as $s\to\infty$.
For $i<2r$ use $2r p_L$. For each $i\ge2r$ reveal the bits
from step $i-r+1$ to step $i+r$, counting steps from 1.
They determine (14) for large $s$, and $S_{i-r}$ is independent
of them with maximum atom $O((i-r+1)^{-1/2})$. The number of
values of $S_{i-r}$ permitting a zero in the window is at most
one plus the range of its walk. Given (14), that range has
expectation $O(\sqrt r+L)$: the $L$ tested steps have range
at most $L$, and on both sides the unused signs are fair.
Thus the sum for $i\ge2r$ is
$O(p_L(\sqrt r+L+1)\sqrt s)=O(\sqrt\epsilon)+o(1)$.

On each retained long zero excursion compute (14) and the
preceding-$D$ record test only at positions at least $D$
from both ends. Use the locations after concatenation and
the cutoff $s-L$ on these locations. All these operations
use only the indicated long data. To check the approximation,
outside probability $O(1/K)+O(K\sqrt\epsilon/\delta)$ the
chosen zero excursions cover the time interval through
$(1+\delta)s$ and the deleted durations total at most
$\delta s$, by the same estimates as CF §3. Here
$0<\delta<1/2$. Also (16) holds through $2s$ with probability
tending to one by the same sign bound. A true success of
(14) away from the zero neighborhoods just excluded lies
inside a long excursion, at distance at least $D$ from its
ends. Conversely every test performed in a retained excursion
uses unchanged bits, and the record decision agrees with
the global one by (16). Possible extra successes beyond the
original terminal cutoff have probability $O(\delta)+o(1)$
by the union bound over $\delta s+O(1)$ positions. Apart
from these exceptions the two lists of point masses agree
up to displacements at most $\delta$ in scaled time. Their
total masses are tight by §4.

Choose $K$ large, then $\delta$ small, then $\epsilon$ small.
The approximation of all three objects, the walk and both
point measures, can be made arbitrarily close in probability.
The modified reward process is independent of their joint
approximation. The bounded Lipschitz comparison of CF §3
therefore proves independence of the driving motion in CF (7)
from the joint limit in §4 above. The clock change in CF §3
is a function of the limiting path and its local times.
This proves the additional assertion in the fair model.
For the uniform binary bridge use again the likelihood ratio
on prefixes, together with (11) of CF and the endpoint
bound in §4 above. This changes only the limiting path law
and its associated local-time clock.

### 8.2. Transfer of the additional independence

Take a joint subsequential limit of the two point measures,
the walk and the centered process under the integer law.
Existence follows by the previously proved marginal tightness.
Call its coordinates $\Pi,\Gamma,A,H$. By §6 the supporting
points of $\Pi,\Gamma$ are the same, and their number $N$
has Poisson law of mean $\theta$. By CF (3) the path and
centered process have the moments and exponential moment
bounds there.

Fix a polynomial $P$ in finitely many values of $A,H$ before
time 1, of total degree $r$, and nonnegative continuous
tests $f,g$. Work first on $[0,1-\delta)$ as in §6.
For each order $m$ of inclusion-exclusion choose both the
point-measure partition of §6 and the path partition of
CF §7 fine enough for $m+r$ observed windows, including
all the required logarithmic buffers. Within cells the
centered increments use the truncated marks of CF (9).
For any at most $m$ distinct point-measure cells and at
most $r$ centered increments and path evaluations in the
other partition, their limiting joint law agrees with
the reference limit. Indeed the comparison in CF §5
applies to this fixed number of windows, and the cutoff
and truncation errors have probability tending to zero
or tend to zero in the sup norm. Boundaries of the cells
carry no limiting atoms.

In the limiting law expand $P$ into products of path values
and increments as in CF §7. Integrability follows from
the known marginal moments. Thus every mixed expectation
of $P$ times a product of at most $m$ distinct $U_j$ of
§6 agrees with the reference limit, where the point process
is independent by §8.1. The error from using the partial
inclusion-exclusion expansion in either limiting law is
at most
$$
       \mathbb E\!\left[|P|\binom Nm\right]
             \le \|P\|_2\,\left(\mathbb E\binom Nm^2\right)^{1/2}
                          \longrightarrow0 .
$$
Indeed the binomial coefficient vanishes eventually for
each finite $N$ and its square is bounded by $4^N$.
This bound uses the original polynomial in the path values,
so it is independent of the partitions. Let $m$ grow and
then remove the terminal cutoff by integrability.
All polynomial moments of the path evaluations weighted
by the joint Laplace functional of the measures now factor.
The finite-dimensional path laws are moment determinate
by CF §7, also after this bounded weighting. Continuity of
the paths and uniqueness of Laplace functionals prove the
asserted independence. This argument again uses moments
only after passing to a joint weak limit.

## 9. Sources and scope

The combinatorial identity (5) belongs to the work of
[E. Sparre Andersen, *On the fluctuations of sums of random
variables II*](https://doi.org/10.7146/math.scand.a-10407),
*Mathematica Scandinavica* **2** (1954), 194–222.
We have given the argument to handle the lattice signs and
normalization directly. For integer trajectories the inputs
are [LD](local-descent.md), [ML](minimum-local-time.md),
[FCL](full-clock-law.md), [WC](window-comparison.md),
[VC](visit-concentration.md) and [CF](cut-fluctuations.md).
The published first-passage and mixing estimates in the
companion arguments are from [T. Tao, *Almost all orbits
of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12.

The descent horizon in this note tests true decreases of a
state at every earlier position. Its extremes differ from
those of the correction cap or the all-window multiplier
test studied in [Jump thresholds](jump-threshold.md).
The deterministic finite test is discussed in LD §5.
[CollatzRecordGaps.lean](../../ConjectureLab/CollatzRecordGaps.lean)
formalizes the gap comparison (10) in the namespace
`ConjectureLab.Collatz.Balanced.RecordGaps`. The results
`gap_iff`, `Gap.interior`, `Gap.drop_iff` and `all_iff`
identify consecutive records and bound the waits at all
positions. The results `first_iff` and `chain_iff_gaps`
apply this to LD. The short comparison of §5 holds even at
$y_j=3^k$ for a $k$-step test, by `short_iff` and `barrier_iff`.
The probability results here are paper proofs without a
claim of priority or of excluding all exceptional orbits.
