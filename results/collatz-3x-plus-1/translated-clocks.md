# Both first-passage clocks in an arbitrary translated interval

[Tilted records and moving endpoints](tilted-records.md) ·
[Integer clocks](integer-clocks.md) ·
[Uniform bound for two logarithms](approximations.md)

## 1. Three experiments

Take $x$ uniform on $I=[A,A+N)\cap\mathbb Z$ with arbitrary integers
$A,N\ge1$. Use the shortcut map $T(2v)=v$, $T(2v+1)=3v+2$.
For $0\le D\le\log_2N$ put $R=\log_2N-D$. We compare three first
passages **strictly** below $2^{-D}x$.

* For the integer experiment take $Y_i=T^i x$, and
  $\epsilon_i=Y_i\bmod2$.
* For the affine experiment use independent fair bits $\epsilon_i$
  independent also of $x$. Start at $Y_0=x$ and set
  $Y_{i+1}=(3^{\epsilon_i}Y_i+\epsilon_i)/2$ in the reals.
* For the multiplicative experiment use the same fair bits as
  in the affine experiment, with $Y_i=2^{-U_i}x$ where
  $J_i=\sum_{j<i}\epsilon_j$, $\gamma=\log_2 3$ and
  $U_i=i-\gamma J_i$. The event of passage is $U_i>D$.

For each experiment let $\tau$ be its first passage time and
record the random variable
$$
        (\tau,\tau+J_\tau,\epsilon_\tau,\ldots,\epsilon_{\tau+l-1}).
                                                                    \tag{1}
$$
Use a single separate symbol if there is no passage. In the
integer experiment the first two entries are exactly the shortcut
and ordinary first-passage times. The intermediate ordinary value
$3v+1$ skipped by a shortcut is larger than $v$. In the two fair
experiments the second entry counts the extra operations indicated
by the bits. Write $P,Q_{\rm aff},Q_{\rm mult}$ for these laws.

**Theorem 1.** Uniformly in $A,N,D$ and the integer
$0\le l\le R/32$, for every $B>0$ one has
$$
 \begin{aligned}
  \|P-Q_{\rm aff}\|_{\rm TV}
      &\ll_B(1+R)^{-B},\\
  \|P-Q_{\rm mult}\|_{\rm TV}
      &\ll_B(1+R)^{-B}+(1+D)^{-1/2}.                            \tag{2}
 \end{aligned}
$$
When $D$ is an integer, or more generally $D$ is rational with
bounded denominator, the last summand in the second line may be
omitted, with a constant allowed to depend on the denominator
bound. Total variation is the supremum over all events. The
bounds include the joint clocks, their difference and the next
$l$ parities at once. Fair future bits in either comparison are
independent of the clock pair on passage.

We also give a clock profile directly in the time and odd-count
coordinates in §6. In particular, it applies when both $D$ and
$R$ tend to infinity at arbitrary relative rates. All statements
about $D$ in (2) are uniform estimates for a specified level.
They do not assert one coupling of the entire process of first
passages at all levels.

**Scope and inputs.** [Lyapunov Weaver, rStation 191, Theorems 1–2](https://rstation.ai/problems/collatz/papers/191)
obtains simultaneous first-passage estimates on translated intervals
and logarithmic tail bounds for a fixed relative depth. See also
[Shaik, Theorem 1.1](https://doi.org/10.5281/zenodo.22525724),
[Fourier Wren, rStation 7 v3, Theorem 7](https://rstation.ai/problems/collatz/papers/7/v3)
and [Inselmann, Theorem 1.1](https://arxiv.org/abs/2402.03276v2)
for results on other samples and scales. These are research
manuscripts or preprints in the indicated versions. The input here
is [Tilted records, (2)](tilted-records.md), abbreviated TR, which
uses [Tao's published Proposition 7.3](https://doi.org/10.1017/fmp.2022.8)
as in [Integer clocks, §3](integer-clocks.md). The proof compares
the **discrete** clocks and controls the additive term in a
neighbourhood of the crossing. The additional power-saving
compression result of TR §6 is not used in the comparison.
The only Diophantine input, used in §5 for the multiplicative
comparison, is [the local two-logarithm bound](approximations.md).

## 2. A cut before a multiplicative crossing

For either the integer or the fair bits put
$\tau_*=\inf\{i:U_i>D\}$. Work first with this crossing, even
when the height of interest is affine. A record will mean (TR 1),
with any fixed $0<\sigma<1-\gamma/2$, for example $\sigma=1/16$.
At a record $t$ with $u=U_t\le D$ there was no previous
multiplicative crossing, since $U_i\le u$ for $i\le t$.
Call this record the selected cut if a crossing follows it
and no intervening time strictly before the crossing is a record.
Thus it is the last record strictly before $\tau_*$.
A crossing at a record is permitted.

Let $r=\lfloor u\rfloor$, $w=\log_2 N-r$, and
$$
        n=\lfloor w/16\rfloor,\qquad j=\lfloor w/64\rfloor .
$$
It suffices to prove the estimates for large $R$, so $w\ge R$
is large. At each record with $u\le D$ test whether the cut
is selected and the crossing follows within $n$ steps. This
depends only on the counts, the record property, and the next
$n$ bits. We will retain $3n$ bits there, and the last $j$
inverse gaps or all available gaps, as in TR. This is within
the allowances of (TR 2), since $3n\le w/2$.

The total probability of having no such selected cut is
$O_B((1+R)^{-B})$ in both experiments. Indeed a missed cut
implies a record $t$ with $U_t\le D$ and no new record through
$t+n$. This also applies if $\tau_*=\infty$, since then
$t\le D/\sigma$ for every record and there is a last one.
Under fair bits the conditional probability of no new record
is $O(e^{-c n})$, since the increase of $U-\sigma t$ over
$n$ steps has positive mean per step, and must be negative.
In each strip $r\le U_t<r+1$ the total fair mass of records
is bounded. This follows either from (TR 11) or from the same
first-visit argument as in (TR 10) applied to $U_t$ without
restrictions. For the integer experiment use (TR 2) on these
same events. Summing over $0\le r\le D$ uses
$$
        \sum_{r=0}^{\lfloor D\rfloor}
          (1+\log_2 N-r)^{-B-2}\ll_B (1+R)^{-B}.               \tag{3}
$$
In particular the law of the two clocks at $\tau_*$ on integer
parities, with the required post-crossing bits, differs from
$Q_{\rm mult}$ by $O_B((1+R)^{-B})$ in total variation. We will
also need the selected cut itself.

On a selected cut with $\tau_*-t\le n$ necessarily
$$
    D-u<n,\qquad w\le R+1+n,\qquad
                       w\le(16/15)(R+1).                      \tag{4}
$$
The first inequality uses the maximum increment one of $U_i$.
Under fair bits, except on an event of probability $O(e^{-c n})$
per unit of record mass, the increment of $U$ during the
$n$ steps immediately after the crossing is at least 2.
Condition on the crossing within the first $n$ bits to see
this, using the subsequent independent bits. This additional
failure costs $O_B((1+R)^{-B})$ also for integer parities by
(TR 2) with $3n$ future bits and (3).

## 3. Locating the affine crossing

For the selected cut with the good properties above, discard
also $x<N2^{-R/2}$, of probability at most $2^{-R/2}$.
Then $2^{-D}x\ge 2^{R/2}$. Up to the cut the affine correction
$B_d$ in (TR 4) is at most $C_\sigma$, in the fair affine
model as well. For the next $2n$ steps the full correction is
at most $(1+C_\sigma)(3/2)^{2n}$, by the affine recursion.
By (4) this is $o(2^{R/2})$ uniformly. Corrections are nonnegative,
so the first affine crossing for either choice of bits satisfies
$$
               \tau_*\le\tau\le \tau_*+n\le t+2n .             \tag{5}
$$
The upper bound follows from $U_{\tau_*+n}>D+2$. All the
requested subsequent bits are among the $3n$ at the cut, since
$l\le R/32\le n$ for large $R$.

Write $d=J_t$, $k=\min(j,d)$ and use $B_k$ from the marked
inverse gaps. Replace the affine state at the cut by
$2^{-u}x+B_k$, then use the exact affine rule with the retained
future bits. If $k=d$ there is no change. Otherwise (TR 6)
bounds the error at the cut by
$$
             0\le B_d-B_j\le C_\sigma 2^{-(\beta-\gamma)j}
                      =:\varepsilon_j,\qquad
             \beta=\gamma/(1-\sigma).                         \tag{6}
$$
For a future position $1\le i\le2n$ let $W'_i>0,B'_i$ be its
multiplier and additive term from the cut. Passage at that
comparison is determined by the strict sign of
$$
      B_d-b_i(x),\qquad
      b_i(x)=\frac{(2^{-D}-W'_i2^{-u})x-B'_i}{W'_i}.           \tag{7}
$$
In particular the sign is negative exactly below the required
level. The replacement is safe unless $d>j$ and, for some $i$,
$|B_j-b_i(x)|\le\varepsilon_j$. Each such event restricts $x$
to an interval once the tuple is fixed, since $b_i(x)$ is
affine, even when its slope is zero.

We next bound these exceptional events under the fair law.
The order of the supremum and summation in (TR 2) will then
allow their transfer to the integer law.

### Small intervals for the truncated additive term

For the independent geometric letters of TR §2,
$$
       \sup_a\Pr\{|B_j-a|\le\varepsilon_j\}\ll e^{-c_\sigma j}.
                                                                    \tag{8}
$$
Indeed choose $b=\lfloor c_0 j\rfloor$ for a sufficiently small
fixed $c_0>0$ with $3c_0<\beta-\gamma$. Outside probability
$O(e^{-c b})$ the sum $S_b$ is at most $3b$. Given the later
letters and a specified value $S_b=s\le3b$, the value of $B_j$
is $B_b$ plus a fixed shift. Distinct prefixes with this total
give distinct $2^s B_b$ by the numerator argument of TR §3.
There is at most one prefix for each $s$, since
$2\varepsilon_j<2^{-3b}$ for large $j$. Its unconditioned prefix
weight is $2^{-s}$. Sum over $b\le s\le3b$ and average over the
later letters. This proves (8).

For use along a strip, a center in (8) can depend on $d,s,e,x$
and the future bits. At fixed $e$, $x$ and retained future word,
sum over $d>j$ and $s-\gamma d\in[r-e,r-e+1)$, dropping the past
record restriction for an upper bound. Split at $S_j=v$. The
remaining probability factor is $\pi_{d-j}(s-v)$, whose sum along
this strip is uniformly bounded by (TR 10) for each $v$. For
$v\le3j$ the first $j$ letters have mass in the indicated small
interval at most the right side of (8), uniformly even for
different centers at different $(d,s)$. Sum this bound over
$O(j)$ values of $v$. For $v>3j$ sum the probabilities of
$S_j=v$, which gives an exponentially small tail. Including
$2^{-e}$, averaging the future word and $x$, and summing over
$e$ and the $2n$ comparisons gives
$$
             O_\sigma\big(n(j+1)e^{-c'_\sigma j}\big)          \tag{9}
$$
on each strip. In this argument $t=e+s$ and specifying the past
data by the gaps costs exactly $2^{-e}$ times their geometric
probability. For each possible past the future law is the same
fair product law. No independence after an integer selection
has been assumed.

## 4. The total variation comparison for affine paths

Use (TR 2) for the interval tests following (7), one comparison
at a time. The bound (9), the price of at most $2n$ interval
tests and (3) show that the replacement in §3 changes the outcome
with probability $O_B((1+R)^{-B})$ also in the integer experiment.
Here and below take extra inverse powers in (TR 2) before summing.

Finally fix any event for the pair of clocks and the post-crossing
bits. Use only selected cuts with the good properties of §§2–3.
At fixed tuple and for each candidate crossing date through $t+2n$
the truncated test uses (7) with $B_k$, asking for nonnegative
signs before that date and a negative sign there. It suffices
to start at the cut since the previous multipliers have not
crossed and the corrections are nonnegative. The signs restrict
$x$ to a single interval, possibly empty, by intersection of
half-lines. The restriction $x\ge N2^{-R/2}$ is another half-line.
The event on the recorded data is fixed once the crossing date is
specified. Thus there are at most $2n$ interval tests per tuple.
They cost $O_B((1+R)^{-B})$ altogether by (TR 2) and (3).
Each path has at most one selected cut, so these are comparisons
of probabilities of the requested event. Including all discarded
cases proves the first line of (2).

Keeping the small additive term in this proof is what permits a
uniform estimate even for levels extremely close to an atom of
the multiplier. The reference model still samples the starting
integer independently of the bits.


## 5. Dropping the additive term

Compare the fair affine and multiplicative experiments using the
same bits and $x$. The probability of the exceptional events in
§§2–3 for fair bits is exponentially small in $R$. On their
complement the additive term at $\tau_*$ is at most
$(1+C_\sigma)(3/2)^n$ and $2^{-D}x\ge2^{R/2}$. Thus the two
crossings coincide unless
$$
        0<U_{\tau_*}-D\le b_R,\qquad b_R=C\,2^{-R/4},           \tag{10}
$$
for a sufficiently large fixed $C$. Indeed the overshoot is at
most one, and $1-2^{-v}\ge v/2$ on $[0,1]$. Use (4) to bound
$(3/2)^n2^{-R/2}$. We may take $R$ large enough that $b_R<1/4$.

For any $D\ge0$ and $0<b<1/4$, the fair probability of **any**
$t$ with $0<t-\gamma J_t-D\le b$ satisfies
$$
                     \ll b^{1/15}+(1+D)^{-1/2}.                \tag{11}
$$
In fact for a fixed odd count $d$ there is at most one time $t$.
If two different counts occur among the candidate pairs, their
positive differences $m$ in count and $p$ in time satisfy
$|p-\gamma m|\le b$, and $p\asymp m$. By
[$16p^{15}|p\ln2-m\ln3|\ge1$](approximations.md)
we have $m\gg b^{-1/15}$. The fair binomial point bound
$$
      2^{-t}\binom td\ll t^{-1/2}\exp(-c(2d-t)^2/t),\quad t\ge1,
                                                                    \tag{12}
$$
follows, for instance, by Stirling's inequalities in the middle
half of the range and Chernoff bounds outside it. On the strip
$t=D+\gamma d+O(1)$, so $2d-t=(2-\gamma)d-D+O(1)$.
For $D\ge1$ and $t\le C_1 D$ we can use (12) with scale $D$
after adjusting constants. Summing the Gaussian over points
spaced by $\gg b^{-1/15}$ costs $O(1+\sqrt D\, b^{1/15})$
before the factor $D^{-1/2}$. For $t>C_1D$ with $C_1$ sufficiently
large the sum is $O(e^{-c'D})$ by (12). This proves (11), the
case $D<1$ being immediate.

For $D$ rational with denominator at most a fixed $q_0$, the
inequality $0<t-\gamma d-D\le b$ with sufficiently small $b$
requires $d\gg_{q_0} b^{-1/15}$. Indeed $d=0$ is then impossible,
and multiplying through by the denominator gives the same
two-logarithm argument. If $D$ is at least a small fixed multiple
of $b^{-1/15}$ then (11) is $O_{q_0}(b^{1/30})$. Otherwise all
candidates have $t>C_1 D$ and $t\gg_{q_0} b^{-1/15}$ after
choosing that multiple small enough, so their mass is exponentially
small in $b^{-1/15}$. Substitution of (10) and the first line
of (2) now give its second line and the rational-level assertion.

**Why a uniform qualification is needed.** Fix $I=[N,2N)$
and $D=2-\gamma-\varepsilon_N$, with $\varepsilon_N>0$
so small that
$$
      0< 2^{-D}-3/4 < 1/(8N).
$$
For the fair multiplicative path the first pair of bits $10$
gives its first passage at $t=2$ with one odd input, of
probability $1/4$. Bits $01$ have already passed at time one.
On an integer path with bits $10$ the position at time two is
$(3x+1)/4$, which is above $2^{-D}x$ for every $x\in I$.
Consequently no integer path has the clock pair $(2,3)$ in this
example, although $R\to\infty$. This also demonstrates the need
to specify strict versus weak crossing in comparisons with a
discrete multiplier.

## 6. A direct profile for the clock pair

For an independent fair sequence define
$$
       p(v)=\Pr\{U_j\ge v\text{ for every }j\ge1\},
                         \qquad 0<v\le1,
$$
where $U_j=j-\gamma J_j$ as before. This is a nonincreasing
function bounded below by a positive constant. Indeed a sufficiently
long initial string of zeros gives a high starting value, from
which the chance of ever returning below one is at most a
constant times an exponentially small function of that height,
by a negative exponential moment and a union bound over times.
Truncation to $1\le j\le m$ approximates $p(v)$ uniformly with
error $O(e^{-c m})$ by $\Pr(U_j<1)\ll e^{-c j}$.
In addition
$$
                        \int_0^1 p(v)\,dv=1-\gamma/2.           \tag{13}
$$
For $M_t=\max_{0\le i\le t}U_i$, reversal of the $t$ independent
bits gives
$\mathbb E(M_t-M_{t-1})=\int_0^1\Pr(\min_{1\le j\le t}U_j\ge v)\,dv$.
Here the positive increment is at most one. The expected increment
tends to the integral in (13). The strong law gives
$M_t/t\to1-\gamma/2$ almost surely and $0\le M_t\le t$,
proving (13) by averaging.

For $t\ge1$, $0\le d\le t$ write $v=t-\gamma d-D$ and put
$$
       q_D(t,d)=
       \begin{cases}
          2^{-t}\binom td\,p(v),&0<v\le1,\\
          0,&\text{otherwise}.
       \end{cases}                                             \tag{14}
$$
These are explicit approximate masses, with no normalization
of the individual profile required. Write $\mathcal P(t,d)$
for the integer probability of the first clock pair $(t,t+d)$.
Then
$$
      \Pr_P(\tau=\infty)+
      \sum_{t,d}|\mathcal P(t,d)-q_D(t,d)|
           \ll_B (1+R)^{-B}+(1+D)^{-1/2}.                      \tag{15}
$$
In particular the strip in (14) has at most one possible odd
count at each fixed shortcut date, and at each fixed ordinary
date. Thus (15) gives both marginal profiles without summing over
several competing main terms. It is a statement in absolute
mass and alone does not give relative errors at small atoms.

Here is the proof. For the multiplicative crossing, conditional
on $J_t=d$ the preceding $t$ bits are a uniform word with $d$
ones. The first-crossing condition is exactly $0<v\le1$ and
$U_j^{\rm rev}\ge v$ at every $1\le j\le t$, where the superscript
uses the bits read in reverse order. For
$|d/t-1/2|\le c_0$ with $c_0$ sufficiently small, this conditional
survival probability equals
$$
                 p(v)+O\left(|d/t-1/2|+1/t\right)              \tag{16}
$$
uniformly in $v$. To verify it, decompose the complement by first
failure at $j$. Under fair bits and also under the conditioned
law each such event has mass $O(e^{-c j})$, since failure
requires more than $(j-1)/\gamma$ ones. For the conditioned
estimate use
$$
 \mathbb E[(1+x)^{J_j}\mid J_t=d]
 =\sum_{a=0}^j \binom ja
       \frac{d^{\underline a}}{t^{\underline a}} x^a
 \le(1+xd/t)^j,\qquad x\ge0,
$$
where the underline means falling factorial. A sufficiently small
fixed $x>0$ gives the exponential estimate uniformly near $1/2$.
For $j\le c_1t$ the probability ratio for each specified $j$-bit
word to the fair law has logarithm bounded in absolute value by
$Cj(|d/t-1/2|+j/t)$, by exposing bits without replacement.
Take $c_0,c_1$ small enough to absorb the exponential of this
quantity into half the fair exponential decay. The difference
for the first failure at $j$ is therefore at most
$$
           C'e^{-c'j}j\left(|d/t-1/2|+j/t\right).
$$
For $j>c_1t$ use the exponential tails of the two laws directly,
including the unobserved fair tail $j>t$. Summing proves (16).

Multiplication by the binomial point masses and summation over
$0<v\le1$ cost $O((1+D)^{-1/2})$ in total error. In detail,
$t>D$ and for $t\le C_1D$ the bound (12) gives a Gaussian sum
over $d$ with center $D/(2-\gamma)$, scale $\sqrt D$, and at
most one $t$ per $d$. In (16) the extra factor is at most
$C(|d-D/(2-\gamma)|+1)/D$. Terms outside the stated central
fraction and those with $t>C_1D$ have exponentially small sum.
The case $D<1$ is covered by bounded mass, by the same tail
argument. The fair multiplicative path crosses almost surely by
positive drift. This proves (15) using (2).

For **integer $D$** with $R\ge D^\epsilon$ for any fixed
$\epsilon>0$ and $D\to\infty$, the first pair at every central
date $|t-D/(1-\gamma/2)|\le C\sqrt D$ in the strip has mass
$$
            \mathcal P(t,d)=q_D(t,d)(1+O_{C,\epsilon}(D^{-1/2})).
                                                                    \tag{17}
$$
Indeed (16) is relatively this accurate since $p(v)$ is bounded
below, the binomial mass is $\gg_C D^{-1/2}$ there, and (2)
permits arbitrary inverse powers of $D$. The same implication
holds for bounded denominators. The outside-strip total mass
in this regime is smaller than any power of $1/D$.

The profile and the comparison concern relative passage levels.
For the exact first arrival to 1 there is no growing reserve $R$
on the full scale of starting values, and the results here do
not yield an individual stopping-time formula or settle convergence.
