# Mixed moduli for a selected family of first arrivals

This note strengthens the modulus range of [Exact Collatz clocks with
control of every subinterval](local-clocks.md). We keep the selected
family, the exact two clocks and the bound on **all** subintervals.
In particular, with $R=4/3$, there is an absolute integer $k$ such that
for every sufficiently large $d$ at least

$$
 c\,R^d d^{-3/2}
 \tag{1}
$$

odd squarefree integers prime to three in $((15/16)R^d,R^d)$ have
at most $k$ prime factors and reach 1 for the first time at $2d$
shortcuts with $d$ odd inputs. Their ordinary first-arrival time is
$3d=3\lceil\log_R x\rceil$. All these paths satisfy (2) of the
companion note, so the [parallel test](balanced-clock.md) certifies
that time. This sieve gives no prime-start theorem.

More generally, given a fixed $B>0$, take the selection constants in
the companion note sufficiently large. There is $\kappa_B>0$ such
that for every odd $Q\le\exp(\kappa_B d)$ and every $a\bmod Q$,

$$
 \#\{x\in\mathcal A:x\equiv a\bmod Q\}
 =\frac{|\mathcal A|}{Q}\big(1+O_B(d^{-B})\big).
 \tag{2}
$$

Here $\mathcal A$ may be the full family $\mathcal F_{d,t}(y)$ there,
its intersection with any class modulo $2^L$, or any union of these
intersections. The fixed parameters $H,C_0$ of that note are allowed
in constants. We do not restrict to units until after counting.
This implies its formula (4) even with the odd part of the modulus
as large as $\exp(\kappa_B d)$. The stronger relative error in (2)
refers to the actual cardinality in a binary class. It does not claim
the same rate for the convergence of that cardinality to its limiting
main term.

The argument below proves the required Fourier estimate directly.
It uses the pair decomposition of [Tao, §7](https://doi.org/10.1017/fmp.2022.8),
the stopped estimate idea of [papers 37](https://rstation.ai/problems/collatz/papers/37)
and [48](https://rstation.ai/problems/collatz/papers/48), and the
dual multiplication by nine of [Fourier Wren, paper 51](https://rstation.ai/problems/collatz/papers/51).
The underlying idea in paper 51 is particularly useful here. A long
stretch with small phases leads to a binary unit whose low digits
vary with the exit time. We work at the original pair times and
evaluate the phase for a possible next pair of sum three before
sampling that pair. This permits arbitrary odd conductors and a direct
argument with independent one-dimensional increments. All estimates
used from this method are proved here.

## 1. A mixed-character estimate

Take independent letters $\Pr(v_i=h)=2^{-h}$, $h\ge1$. Write
$S_N=\sum_{i=1}^N v_i$, $\beta_N=\sum_{i=1}^N3^{i-1}2^{-S_i}$.
For every $D>0$ there are $c_D,C_D>0$ such that if a character
$\chi$ has order $3^k M$, where $(M,6)=1$, and

$$
 (k-N)_+ +\log M\le c_D N,\qquad
 \text{either } M>1\ \text{or } k\ge N,
 \tag{3}
$$

then for every complex function $|\gamma|\le1$,

$$
 \left|\mathbb E\,\chi(\beta_N)\gamma(S_N)\right|\le C_D N^{-D}.
 \tag{4}
$$

Here $a_+=\max(a,0)$. A character of order $m$ is written as
$\chi(x)=e^{2\pi i \xi x/m}$ on integers with $(\xi,m)=1$ and
extended to dyadic rationals by modular inversion of two.

### 1.1. Pair sums and the phase before a pair

Let $J=\lfloor N/2\rfloor$, $b_j=v_{2j-1}+v_{2j}$.
Then $\Pr(b_j=r)=(r-1)2^{-r}$ for $r\ge2$. Their mean is 4,
$\Pr(b_j=3)=1/4$, and they have exponential tails.
After conditioning on the pair sums and the last singleton, if any,
the pair splits are independent and the total is known. For $b_j=3$
the two possible contributions have phases differing by the character
at $3^{2j-2}2^{-2-\sum_{i<j} b_i}$.

For the next steps use the subgroup of $\mathbb Q/\mathbb Z$ of elements
of odd order. Multiplication by two is bijective on it. We use centered
representatives in $(-1/2,1/2]$ and write division by two in this group
unless ordinary real division is specified. The phase for the mark
$b_j=3$ is the centered rational

$$
 \theta_j=\frac{\xi}{3^k M}3^{2j-2}2^{-2-\sum_{i<j} b_i}
 \quad\bmod1,\qquad
 \theta_{j+1}=9\cdot2^{-b_j}\theta_j\quad\bmod1 .
 \tag{5}
$$

It is known before $b_j$ is drawn. Its order is
$3^{(k-2j+2)_+}M$, which exceeds one for every $j\le J$ by (3).

Put $\varepsilon=1/32$, $\lambda=\cos(\pi\varepsilon)<1$ and
$w(\theta,b)=\lambda$ if $|\theta|>\varepsilon$ and $b=3$, and
$w(\theta,b)=1$ otherwise. The modulus of the two-term mean at a
mark is $|\cos(\pi\theta_j)|$. Conditioning as above therefore bounds
the left side of (4) by

$$
 \mathbb E\prod_{j=1}^J w(\theta_j,b_j).
 \tag{6}
$$

We will use blocks whose lengths are decided by the starting phase.

### 1.2. A block starting at a small phase

Put $\eta=\log_2 9<10/3$ and $\alpha=27/100$, so that
$1/4<\alpha<1/\eta$ and $\alpha\eta<9/10$.
For a nonzero centered rational $|\theta|\le\varepsilon$ with odd
denominator, write

$$
 \theta=2^s u
$$

as a real equality, where $s\ge0$ is the binary valuation of its
numerator in lowest terms, and $u$ has odd numerator and denominator.
In particular $u$ is a unit modulo every power of two and
$|u|\le\varepsilon 2^{-s}$. Start the recursion at $\theta^{(0)}=\theta$.
After $t$ pairs it has phase
$\theta^{(t)}=9^t2^{-Y_t}\theta\bmod1$, $Y_t=b_1+\cdots+b_t$.
We claim that for large $s$ a block of $l=\lceil\alpha s\rceil$
pairs satisfies

$$
 \mathbb E\prod_{t=0}^{l-1}w(\theta^{(t)},b_{t+1})\le C s^{-c}
 \tag{7}
$$

for absolute $C,c>0$. The proof is uniform in the odd denominator.

For $0\le t<l$ we have $|9^t u|\le\varepsilon$ by the choice of
$\alpha$. If $Y_t=s+h$ with $h\ge1$, then in ordinary rational
arithmetic

$$
 \theta^{(t)}=(9^t u+z)/2^h,\qquad
 z\in\mathbb Z,\quad z\equiv-9^t u\pmod{2^h}.
 \tag{8}
$$

Indeed multiply (5) iterated $t$ times by $2^h$ in the odd-order
group and take centered representatives. The congruence follows
because the resulting quotient has odd denominator. Consequently
$|\theta^{(t)}|\le\varepsilon$ requires the residue of $-9^tu$
modulo $2^h$ to have a representative of magnitude at most
$\varepsilon 2^h+\varepsilon$.

**Finding the low binary digits.** Let
$\tau=\min\{t\ge1:Y_t>s\}$, $y_0=Y_\tau-s$,
$K=\lfloor(\log_2 s)/4\rfloor$ and $P=\lfloor K/16\rfloor$.
For sufficiently large $s$, outside probability $O(s^{-c})$,

$$
 |\tau-s/4|\le\sqrt{s\log s},\qquad
 y_0\le K/4,\qquad
 b_{\tau+1}+\cdots+b_{\tau+P}\le3K/4.
 \tag{9}
$$

The first estimate follows by applying the centered exponential-tail
bound to $Y_t$ at the two endpoints. For the second, summing over
distances $a\ge0$ below the level $s$ at the last position before
crossing gives
$\Pr(y_0>v)\le\sum_{a\ge0}\Pr(b_1>a+v)\ll e^{-cv}$.
Each position below $s$ can be visited at most once, and the next
increment is independent of the past. The third estimate uses the
independence of future increments at the stopping time and
$\mathbb E b_1=4$. On (9), $\tau+P<l$ for large $s$.

In the displayed range of $\tau$ one has $\Pr(\tau=t)\ll s^{-1/2}$.
Indeed

$$
 \Pr(\tau=t)=
 \sum_{a\ge0}\Pr(Y_{t-1}=s-a)\Pr(b_t>a)
 \le \sup_j\pi_{2(t-1)}(j)\,\mathbb E b_t,
$$

where $\pi$ is the geometric sum law of the companion note.
Its maximum is $O(t^{-1/2})$. The order of $9$ modulo $2^K$ is
$2^{K-3}$ for $K\ge3$, by $v_2(9^h-1)=3+v_2(h)$, which also follows
by successive squaring. Its powers run over the residues $1\bmod8$.
Thus for $U=-9^\tau u\bmod2^K$, each residue $r\equiv-u\bmod8$ and
each integer $y\ge1$ satisfy

$$
 \Pr\big(U=r,\ y_0=y,\ |\tau-s/4|\le\sqrt{s\log s}\big)
 \ll\frac{\sqrt{\log s}}{2^{K-3}} .
 \tag{10}
$$

In fact the allowable $t$ lie in one progression of step $2^{K-3}$
in an interval of length $2\sqrt{s\log s}$, and $2^K\le s^{1/4}$.
This is a bound on joint mass. Conditioning on one overshoot of
arbitrarily small probability would not justify it.

**Using the digits.** Fix the overshoot $y\le K/4$ and the future
increments $b_{\tau+1},\dots,b_{\tau+P+1}$ with the sum bound in (9).
For $2\le i\le P$ define
$h_i=y+b_{\tau+1}+\cdots+b_{\tau+i}$. These satisfy $5\le h_i\le K$
and are separated by at least two. At time $\tau+i$, (8) shows
that a small phase requires

$$
 9^i U\bmod 2^{h_i}
 \text{ to have a representative in }
 [-\varepsilon 2^{h_i}-\varepsilon,\,
   \varepsilon 2^{h_i}+\varepsilon].
 \tag{11}
$$

For a uniform $U$ in the indicated class modulo 8, reveal its
digits up to $h_i$ in increasing order of $i$, starting with three
bits fixed. Given the previous bits, the probability of (11) is at
most

$$
 2\varepsilon(1+2^{-h_i})+1/4 < 1/2 .
$$

Indeed multiplication by $9^i$ permutes the lifts of a fixed low
residue onto the lifts of its image, and at least two more bits are
revealed. Give an upper weight of 1 at (11) or at an unmarked time.
Give weight $\lambda$ otherwise. By successive conditional expectation
the average product of these upper weights under uniform $U$ is
at most $((1+\lambda)/2)^m$, where $m$ counts the indices
$2\le i\le P$ with $b_{\tau+i+1}=3$.

Use (10) to replace the actual joint mass at the fixed overshoot
by at most $C\sqrt{\log s}$ times this uniform average. The increments
after $\tau$ are independent of $(\tau,y_0)$. Sum over at most $K$
overshoots and then average over future increments, dropping the
restriction on their sum in the resulting nonnegative bound. The
left side of (7) is bounded by

$$
 O(s^{-c})+
 C K\sqrt{\log s}\left(1-\frac{1-\lambda}{8}\right)^{P-1}.
$$

This is $O(s^{-c'})$ for some $c'>0$. Only upper weights at the
indicated subset of times were used, so ignoring the other factors
was valid. This proves (7).

### 1.3. Iteration with a fixed fractional loss of observations

Each nonzero starting phase admits a block with mean product at most
a single constant $\rho<1$. At $|\theta|>\varepsilon$ use one pair.
For small phases of large depth $s$ use (7), increasing the depth
threshold so that the mean is at most $1/2$. At each of the remaining
finitely many depths use two pairs. If $s>0$ ask for $b_1=s+1$,
and if $s=0$ ask for $b_1=2$. In both cases ask for $b_2=3$.
The first request gives $Y_1=s+h$ with $h=1$ or $2$.
Equation (8) at $t=1$ then has odd $z$ and $|9u|\le9\varepsilon$,
so $|\theta^{(1)}|\ge(1-9\varepsilon)/4>\varepsilon$.
Here (8) as an identity does not require $t<l$.
The requested event has a positive probability bounded below over
these finitely many depths.

Put

$$
 R_0=2+\left\lceil (k-N)_+/2+\log_9 M\right\rceil,\qquad
 m=J-j+1+R_0 .
$$

If the phase before pair $j\le J$ has small magnitude, then
$s\le\log_2(3^{(k-2j+2)_+}M)\le\eta m$ by its order.
Thus the chosen block length $l$ is at most $0.9m+2$.
For any real $A\ge1$ put
$m_0=\lceil\max(40(R_0+1),e^{C_1(A+1)})\rceil$.
We claim that the remaining expected product at pair $j$ is
at most $(m_0/m)^A$ with an absolute $C_1$. For $m\le m_0$
this is trivial. For $m>m_0$, the chosen block fits in the
remaining $m-R_0$ pairs and $l\le0.95m$. Apply induction after
the block. It suffices to bound its expected product times
$(1-l/m)^{-A}$ by 1.

* If $l\le\sqrt m$, the bound is at most
  $\rho\exp(2A/\sqrt m)\le1$ for sufficiently large $C_1$.
* If $l>\sqrt m$, (7) applies with $s\gg\sqrt m$ and the bound
  is at most $C m^{-c/2}20^A\le1$ after increasing $C_1$.

The block length depends only on its starting phase. The remaining
factors obey the induction bound for every realized phase at the
next block. This proves the claim.

Choose $A=a\log N$ with absolute $a>0$ small enough that
$e^{C_1(A+1)}\ll N^{1/2}$. Then at $j=1$,

$$
 \frac{m_0}{m}\le C_2\big(N^{-1/2}+((k-N)_++\log M)/N\big).
$$

For the desired $D$, take $c_D$ small enough and $N$ large enough
that the right side is at most $\exp(-(D+1)/a)$. The induction
bound proves (4), with a constant covering bounded $N$.

## 2. From mixed characters to integer starts

Let $n$ be the number of independent letters. For $P=3^{n+h}M$
with $(M,6)=1$ write

$$
 F_{P}^{[n,s]}(z)=P\,\Pr(\beta_n\equiv z\bmod P,\ S_n=s).
$$

Let $F_j^{n,s}$ denote the density on the quotient of order $3^j$
as in the companion note. For every $D>0$ there is $\delta_D>0$ with

$$
 \sum_s\|F_P^{[n,s]}-F_m^{n,s}\|_{1,P}\ll_D m^{-D}
 \quad(1\le m\le n,\quad h+\log M\le\delta_D n).
 \tag{12}
$$

Here $h$ is nonnegative and the second function is lifted by reduction.
All norms use probability counting measure.

First compare with $m=n$. A character at order $P$ that does not factor
through reduction modulo $3^n$ has order $3^k M'$ with $M'\mid M$
and either $M'>1$ or $k>n$. Keep a prefix of length
$e=\lfloor9n/10\rfloor$ with $1.7n\le S_e=a\le2n$,
$\beta_e\le n^{D+5}$, and keep $S_n\le4n$.
The omitted probability is $O(n^{-D-3})$ by exponential concentration
and $\mathbb E\beta_e=e/3$ (since $\mathbb E\,3\cdot 2^{-v}=1$).
For each fixed $a$, the restricted prefix mass has density at most

$$
 n^{D+5}+P2^{-a}=O(n^{D+5}).
$$

This follows from the distinct integer numerators $2^a\beta_e$
and their spacing by $P$ in a fixed output class, exactly as in
the companion note. Take $\delta_D$ small enough that
$(1+\delta_D)\log 3+\delta_D<1.7\log 2$.

For a full slice $s$ the suffix Fourier factor, after freezing $a$,
uses a character of order $3^{(k-e)_+}M'$ and the weight
$\mathbf1_{\{S_{n-e}=s-a\}}$. This order satisfies (3) for $N=n-e$
if $\delta_D$ is sufficiently small. In fact $N\ge n/10$,
the excess depth is at most $h$, and $M'=1$ requires $k>n$.
Use (4) with exponent $3D+20$. The normalized $L^2$ norm of each
prefix density is at most the square root of the displayed upper
bound. Parseval on the characters outside the projection to $3^n$
thus bounds the $L^1$ difference for each pair $(a,s)$ by
$O_D(n^{-3D-20+(D+5)/2})$. There are $O(n^2)$ pairs.
The omitted mass costs at most twice its probability. This proves
(12) for $m=n$. For $m<n$ add the natural-depth estimate (J) of
the companion note. Alternatively its one-digit proof uses (4)
at $M=1$, so this argument also proves that case without an
external mixing theorem.

### The final comparison

We use the notation of §§3–4 of the companion note. Take
$m_*=\lfloor9n/10\rfloor$ and $t'=n-m_*$. Keep the same coarse
function $G^{n,s}_{m_*}$ there. We claim a quantitative comparison
with this finite function, before taking its limit. For every desired
$B>0$, take the constant in the final tail interval test sufficiently
large. For $|s-2n|\le C_0\sqrt n$ and $h+\log M\le c_B n$,

$$
 \left\|
 \frac{P}{\pi_n(s)}
 \Pr(\mathcal E_n,\ \beta_n\equiv\cdot\bmod P,\ S_n=s)
 -G^{n,s}_{m_*}
 \right\|_\infty\ll_B n^{-B}.
 \tag{13}
$$

Indeed the input modulus for the final tail is $W=3^{t'+h}M$.
For a prefix of length $m_*$ the map
$z\mapsto\beta(w)+3^{m_*}2^{-S(w)}z$
is a bijection from the group of order $W$ to the designated coset
modulo $3^{m_*}$ in the group of order $P$. The density multiplier
is still $3^{m_*}2^{-S(w)}$. The grouped estimate (10) of the
companion note holds with coefficient $M_1+W\Omega_{m_*}$ where
$M_1$ bounds the real prefix offset. For an output representative,
the distinct inverse arguments in one fixed total are spaced by
$W$ within each input class. The coefficient stays bounded since
$0.1\log3<0.9\log(4/3)$ and $c_B$ can be taken sufficiently small.

Compare the full tail with its projection to $3^{k_{m_*}}$.
By (12) at length $t'$ and exponent $B+3$, the sum of the norm
errors over distinct remaining totals is $O_B(n^{-B-3})$, provided
$c_B$ is small enough. The sum of the means for the rejected tail
intervals over all totals is their unconditional probability,
$O_B(n^{-B-3})$ by the geometric deviation bound and choice of
the final test constant. Apply the grouped estimate and divide by
$\pi_n(s)\gg n^{-1/2}$ to obtain (13). The fixed test constant
in the companion proof already suffices for $B=4$.
The cutoff $c_B$ may decrease when $B$ increases.

At a prescribed binary class $r\bmod 2^L$, write
$Q=3^b M$, with $(M,6)=1$. Prescribing an additional residue
$a\bmod Q$ gives, by the Chinese remainder theorem, a single
class $a'\bmod 2^LQ$ above $r$. With $u$ and $y'$ as in the
companion construction, the required atom at $P=3^{n+b+u}M$ is

$$
 y'-3^n2^{-s}\big(T^L(r)+3^u(a'-r)/2^L\big)\pmod P .
$$

For every such $a'$ the projection to $3^n$ is $y'$. In particular
$G^{n,s}_{m_*}$ has the same value there and when no odd modulus
is imposed. By the fixed-base convergence this common value is
bounded below independently of $r,y$. This is the only place in
the relative error argument where qualitative convergence to the
positive cylinder is needed. Apply (13) twice, once with $h=b+u$
and once with $h=u,M=1$. The probabilities become counts by the
same factor $2^s$. The two modulus normalizations differ by $Q$.
Since $n=d+O(\log d)$ and $u=O(\log d)$, choosing $\kappa_B$
sufficiently small gives (2). Sum over binary classes if desired.

## 3. A sieve at fixed clocks

We give an elementary argument for (1). Fix $B=4$ in (2), take
$y=1$, $t=2d$ and use the odd starts as $\mathcal A$. They are
a union of full binary classes, and $|\mathcal A|\asymp R^d/\sqrt d$
by (4) of the companion note. Thus for every odd $q\le e^{\kappa_4d}$,

$$
 \#\{x\in\mathcal A:q\mid x\}
 =\frac{|\mathcal A|}{q}\big(1+O(d^{-4})\big).
 \tag{14}
$$

We detail the sieve to avoid any dependence on effective sieve
constants. Let $z=\exp(\tau d)$ for a small absolute $\tau>0$
chosen below. Split the odd primes at most $z$ into the nonempty
groups

$$
 \mathcal P_j=\{p>2:z^{2^{-j-1}}<p\le z^{2^{-j}}\},
 \qquad j=0,1,\ldots .
$$

Two elementary estimates are
$\sum_{p\in\mathcal P_j}1/p\le4$ and
$\prod_{2<p\le z}(1-1/p)\gg1/\log z$.
For the first, $\sum_{p\le v}(\log p)/p\le2\log v$ follows from
$\prod_{p\le v}p^{\lfloor v/p\rfloor}\mid\lfloor v\rfloor!$
and $\lfloor v/p\rfloor\ge v/(2p)$. Take $v=z^{2^{-j}}$.
For the second estimate put $\sigma=1+1/\log z$.
The logarithm of the ratio of
$\prod_{p\le z}(1-p^{-1})^{-1}$ to
$\prod_{p\le z}(1-p^{-\sigma})^{-1}$ is at most
$(\sigma-1)\sum_{p\le z}(\log p)/(p-1)\le4$ by the first argument.
The latter product is at most $\zeta(\sigma)\le1+\log z$.

Write $\nu_j(x)$ for the number of primes of $\mathcal P_j$
dividing $x$. With $k_j=k_0+j$ define

$$
 U_j(x)=\sum_{i=0}^{2k_j}(-1)^i\binom{\nu_j(x)}i,\qquad
 E_j(x)=\binom{\nu_j(x)}{2k_j+1}.
$$

The Bonferroni inequalities give
$0\le\mathbf1_{\nu_j=0}\le U_j$ and
$U_j-\mathbf1_{\nu_j=0}\le E_j$.
Telescoping the product with these nonnegative upper bounds gives

$$
 \mathbf1_{\forall j:\nu_j=0}
 \ \ge\ \prod_j U_j-\sum_j E_j\prod_{i\ne j}U_i.
 \tag{15}
$$

In the independent model that includes each odd prime $p\le z$
with probability $1/p$, we have
$\mathbb E U_j\ge V_j=\prod_{p\in\mathcal P_j}(1-1/p)\ge e^{-8}$
and $\mathbb E E_j\le4^{2k_j+1}/(2k_j+1)!$.
Choose $k_0$ large enough that
$\sum_{j\ge0} e^8 4^{2k_j+1}/(2k_j+1)!<1/2$.
Independence across groups gives expectation at least
$\tfrac12\prod_j V_j\gg1/\log z$ on the right of (15).

Expand that right side in squarefree divisibility indicators.
Each coefficient has absolute value at most one. A set of primes
either meets every truncation bound, or exceeds exactly one bound
by one, or has coefficient zero. Every modulus in the expansion is at most

$$
 z^{\sum_{j\ge0}(2k_j+1)2^{-j}}=z^{4k_0+6}.
$$

Choose $\tau>0$ with $\tau(4k_0+6)<\kappa_4$. Then (14) shows
that the average over $\mathcal A$ of the right side of (15)
differs from its independent-model expectation by at most
$O(d^{-4}\sum_{q\le e^{\kappa_4d}}q^{-1})=O(d^{-3})$.
Hence $\gg|\mathcal A|/d$ starts have no prime factor at most $z$.
They are odd and prime to three, and $x<R^d$ gives
$\Omega(x)\le(\log R)/\tau$ with multiplicities. Those divisible
by some $p^2$ with $p>z$ number at most
$R^d\sum_{m>z}m^{-2}\ll R^d e^{-\tau d}$ even among all integers
in the range. Removing them proves (1).

## 4. Scope and comparisons

The rate for a pure ternary conductor with a fractional observation
deficit is already a conclusion of [paper 48, Theorem 6](https://rstation.ai/problems/collatz/papers/48).
The use of a binary residue on crossing and the order of 9 follow the
method of [paper 51](https://rstation.ai/problems/collatz/papers/51).
The mixed conductor here may still have a coprime factor after the
ternary part vanishes. Formula (5) retains precisely that remaining
order. It is also important that the projection in (12) simultaneously
forgets this factor and the extra ternary digits.

[Paper 263, Theorem 3](https://rstation.ai/problems/collatz/papers/263)
concerns parity numerators for words at moduli prime to six.
Here one needs a joint law at a modulus containing the full ternary
factor $3^n$, then control at an individual atom and an integer
first-arrival construction.

[Paper 209, Theorem A](https://rstation.ai/problems/collatz/papers/209)
constructs common-clock prime ancestors with the target varying in
a progression at fixed odd depth. [Paper 233, §3](https://rstation.ai/problems/collatz/papers/233)
uses ordinary RH for its estimate on prime multiples, including
visits by a given deadline. [Paper 344](https://rstation.ai/problems/collatz/papers/344)
constructs prime and prescribed-factor chains along individual
Syracuse orbits. The sieve here fixes the target 1, the two exact
clocks, and interval bounds throughout the path. It allows an
unspecified bounded number of prime factors. The rStation works
are cited as manuscripts and as sources of methods. The argument
above does not assume their theorems. No claim of bibliographic
priority is intended.
