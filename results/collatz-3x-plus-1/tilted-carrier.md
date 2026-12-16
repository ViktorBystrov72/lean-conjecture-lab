# A sparse set of Collatz starts carrying the remaining first-arrival times

[An indexed table for individual inputs](sparse-clock-table.md) ·
[Interval compression](tilted-compression.md) ·
[Information in the density](record-information.md) ·
[Expansion at a record](record-expansion.md)

[The longer test, §6](tilted-energy.md#6-a-smaller-set-carrying-the-remaining-clocks)
gives exponent $469/500$ for this carrier and $15/16$ for a subset
obtained by increasing the deadline.

## 1. Results

Use $T(2v)=v$ and $T(2v+1)=3v+2$,
$J_i(x)=\#\{0\le j<i:T^j x\text{ odd}\}$ and $\gamma=\log_2 3$.
Set
$$
  \delta=10^{-5},\qquad M=2^{20},\qquad
  \eta=9399/10000,\qquad \chi=1-\eta,\qquad \sigma_0=1-\gamma/2.
$$
A record is an upper record of
$R_i=U_i-\delta i$, $U_i=i-\gamma J_i$, including time zero.
Let $L(y)$ be its first positive record time on starting from
$y$, or infinity. Set
$$
     k_0(y)=\max\big(0,\lceil\tfrac43\log_2(y/M)\rceil\big),
     \qquad
     k(y)=
       \begin{cases}
          k_0(y)& y\text{ odd},\\
          \max(1,k_0(y))& y\text{ even}.
       \end{cases}
$$
The set and the three clocks at its first visit are
$$
 \begin{gathered}
       \mathcal V=\{y\ge1:L(y)>k(y)\},\qquad
       \mathcal U=\{y\in\mathcal V:3\nmid y\},\\
       a=\min\{i:T^i x\in\mathcal V\},\quad b=J_a(x),\quad
                     r(x)=T^a x .
 \end{gathered}                                                     \tag{1}
$$
The three clocks are $a,b,a+b$. The test in (1) is finite,
including when $L=\infty$. Every odd $y\le M$ belongs to
$\mathcal V$, and no even $y$ belongs. No verification of universal
arrival up to $M$ is needed.

**Theorem 1.** The first visit in (1) always exists. Its time
is a record with
$$
                a=O(1+\log x),\qquad r(x)\le x .
$$
All strictly earlier states exceed $r(x)$ in both maps.
Thus the first-arrival clocks at 1 are obtained **exactly**
by adding these clocks to those from $r(x)$, with nonarrival
preserved. The analogous assertions hold for the first global
minimum. In every interval of $N$ consecutive positive integers,
$$
                \#\{y\text{ in the interval}:y\in\mathcal V\}
                                      \ll N^\eta .                \tag{2}
$$
The step reduction and the sparsity bound involve no density
limit. A deterministic construction in
[Sparse clock table](sparse-clock-table.md) enumerates the
remaining starts up to $N$ in $O(N^\eta\operatorname{polylog}(2N))$
time. It gives constant query time for the reduction in a
word RAM with sublinear preprocessing.

**Theorem 2.** On a uniform start in $[1,X]$ or $[X,2X)$ the
distribution of $r(x)$ converges in the sum of absolute masses to
a probability vector $\beta$ supported exactly on $\mathcal U$,
with
$$
 \begin{aligned}
       &\Pr(r(x)=v)\ll1/v,\qquad \beta_v\asymp 1/v
                                          \quad(v\in\mathcal U),\\
       &\Pr(r(x)>Y)+\sum_{v>Y}\beta_v\ll Y^{-\chi}\qquad(Y\ge1).
 \end{aligned}                                                     \tag{3}
$$
The first upper bound also holds at nonunits. Section 4 gives
an absolutely convergent integral for each $\beta_v$ and rational
finite approximations to the vector. The weights do not require
knowing which starts reach 1.

**Theorem 3.** Section 4 gives a binomial expansion for the complete
joint law of $(a,b,r(x))$. On $[X,2X)$, with $n=\log_2 X$, its
order $J\ge0$ has errors
$$
       O_J((1+n)^{-(J+1)/2}),\qquad
       O_J((1+n)^{-(J+2)/2})                                    \tag{4}
$$
respectively in the sum of absolute masses and in that sum on
one arbitrary finite date $c_1a+c_2b+q(r(x))=l$, for the real
coefficients $c_1,c_2\ge0$ not both zero, with arbitrary real
or infinite offset function $q$. In particular (4) transfers to
the remaining first-arrival observations if their true labels on
$\mathcal V$ are available. The leading order is nonnegative.

For example, to achieve absolute error $O_A((1+n)^{-A})$ in
the whole first-arrival distribution, the unrestricted labels
need only be supplied for
$$
          v\in\mathcal V,\qquad v\le(1+n)^{A/\chi}.               \tag{5}
$$
There are $O_A((1+n)^{A\eta/\chi})$ such integers. The result
does not give the individual labels in (5) or any prescribed
finite-error guarantee with numerical constants.

**Inputs and comparisons.** The first failed descent test and the
use of its distribution to encode clocks come from
[Information in the density](record-information.md), abbreviated
RI. Its test uses halving within $\lfloor\log_2 y\rfloor$ steps.
The set in (1) is different. The bounds in (2)–(3) improve the
sparsity exponent and remove the logarithmic loss in the upper
bound on the individual masses for this new set. We do not
transfer the matching lower tail in RI to (1).

The sparsity input is part 1 of
[Interval compression](tilted-compression.md), with its use of
Schlickewei's theorem and ineffective constants. For the
analytic estimates we use [Tilted records](tilted-records.md)
(TR), [Expansion at a record](record-expansion.md) (RE),
[The integrated record law](rational-restart.md) (RR) and
[Integer clocks](integer-clocks.md) (IC). Their inputs include
the nonnegative estimate of [Tao, Proposition 7.3](https://doi.org/10.1017/fmp.2022.8)
and the tilted record construction in
[Lyapunov Weaver, rStation 191](https://rstation.ai/problems/collatz/papers/191),
an online manuscript. These are paper arguments.

## 2. A deterministic reduction

Suppose $y\notin\mathcal V$ and the first positive record
from $y$ has length $l\le k(y)$. If $0<i<l$ then
$R_i(y)<0$, hence $y'=T^i y\ge y2^{-U_i(y)}>y2^{-\delta i}$.
When $y$ is even $l=1$, so consider odd $y$. Then
$$
    k(y')\ge k(y)-i ,
$$
since $(4/3)\delta<1$ and $k(y)=k_0(y)>0$.
The tilted increment from $i$ to $l$ is positive. Thus
$L(y')\le l-i\le k(y')$. No intermediate point belongs to
$\mathcal V$. Iterating the successful jumps from $x$ therefore
finds its first actual visit to $\mathcal V$, provided the jumps
terminate. Each jump goes to the next record of the full path.

For a record $t$ from any $y$, every suffix of length $j\le t$
has multiplier at most $2^{-\delta j}$. This follows by taking
the difference of the two tilted values. In the additive part
of the affine formula each odd input contributes one third of
the multiplier of the suffix starting there. Consequently
$$
       T^t y\le 2^{-\delta t} y+
                \tfrac13\sum_{j=1}^t2^{-\delta j}
              = C_\delta+2^{-\delta t}(y-C_\delta),\qquad
       C_\delta=\frac1{3(2^\delta-1)}<M-1.                     \tag{6}
$$
The last inequality follows from $\ln2>1/2$. Every successful
jump from $y>M$ decreases the integer. Below or at $M$ any
successful jump is a single halving. The process ends and all
its record values are at most $x$. By (6) any record at
$t\ge\delta^{-1}\log_2 x$ is below $M$. A jump crossing this
time costs at most $2+\tfrac43\log_2 x$, and at most 20 more
halvings are needed. In particular $a<(100010)\operatorname{bitlength}(x)+32$.

To verify the assertion about earlier states, let $v=r(x)$.
Every earlier odd input exceeds $M$. If $v>M$, apply (6) to
the suffix from any strictly earlier state. The terminal point
is a record on each such suffix, so its starting state must be
larger than $v$. If $v\le M$, preceding odd inputs still exceed
$v$, and an earlier even input is larger than the next odd
value. The skipped states in ordinary time exceed their respective
odd inputs. This proves the exact clock shifts.

For (2) first take $M2^j\le y<M2^{j+1}$ with integer $j\ge1$.
A failure has $K=\lceil4j/3\rceil\le k(y)$ and
$$
                \gamma J_i(y)-i>-\delta i\ge-\delta K
                                             \quad(1\le i\le K).
$$
Split this range into $M$ intervals of length $2^j$ and apply
the compression bound to each. Summing the resulting geometric
series gives $O(Y^\eta)$ failures up to $Y$, with $M$ an absolute
constant. For any interval of length $N$, cover its part above
$M2^j$, $j=\lfloor\log_2 N\rfloor\ge1$, by at most two intervals
of length $2^j$ there. Use the same bound and count the lower
part by the initial segment estimate. The case $N=1$ is immediate.

### 2.1. Formal scope

The [Lean modules](../../ConjectureLab/CollatzCarrierTest.lean)
prove the deterministic clock reduction. In the namespace
`ConjectureLab.Collatz.Carrier`, `pass_iff` gives a bounded
integer characterization of the complementary test and
`exists_hit` gives $a<100010n+32$ whenever $0<x<2^n$.
The proof uses a maximum over a finite interval of times and
a rounded additive constant $100000$ in the estimate underlying
(6). The result `Hit.record` proves the record property.
Theorems `Hit.first`, `Hit.clocks`, `Hit.ordinary`, `Hit.reaches`
and `Hit.bottom` give the strict earlier-state bound and the
corresponding exact shifts, including nonarrival. The results
about cardinality, probability laws and computational complexity
are paper proofs.

## 3. Finite upper bounds and positive lower weights

For a fixed $v>2M$ and $x\le X$, a record ending at $v$ must
have $2^{U_a}\le X/(v-C_\delta)\le2X/v$ by (6) with the
actual initial multiplier $2^{-U_a}$ in the affine formula.
For each $j\le\log_2(2X/v)$ apply TR (3) on
$j\le U_a<j+1$ with the singleton endpoint $v$.
The number of sources is $O(2^j)$. Summing this series gives
$O(X/v)$. The smaller $v$ cost a larger absolute constant,
and replacing $X$ by $2X$ treats the octave. Summation on
dyadic shells using (2) proves the finite tail in (3).
Only $x=2^i v$ can first reach a multiple of three $v$, since
every odd shortcut goes to a unit and units remain units.
Each such $v$ has limiting mass zero.

For existence of the limiting vector one may already use RR §6
on the first entrance into $\mathcal V\cap[1,Y]$, counting
nonentry as a symbol. This differs from $r(x)$ only if $r(x)>Y$.
The uniform tail and completeness in the sum of absolute masses
give the limit for the full vector. Section 4 below proves it
again with a formula for the vector.

### 3.1. The lower bound at every eligible integer

We give the change to the proof in RI §3. Fix $v\in\mathcal U$.
Construct inverse words
$$
    z_0=v,\quad 3z_i+1=2^{g_i}z_{i-1},\quad
    S_i=\sum_{j=1}^i g_j,\quad W_i=3^i2^{-S_i}.
$$
Choose $g_1$ in $[G,G+6)$ making $z_1$ a positive unit, using
the order of two modulo nine. Choose a fixed large integer $G$
as below. By IC (13), at every sufficiently large depth $d-1$
there is a family of legal tails at $z_1$ of total tail weight
bounded below by an absolute positive constant, with
$$
    |S'_j-2j|\le K_*+j^{3/4},\qquad B'_j\le1/2
                 \qquad(0\le j\le d-1).
$$
Here primes refer to the gaps after $g_1$, $K_*$ is absolute
and the real correction in a word is $B_i=\frac13\sum_{j\le i} W_j$.
The full weight is obtained by multiplying by $3\cdot2^{-g_1}$.
The inverse values $z_i=(z_1-B'_{i-1})2^{S'_{i-1}}3^{-(i-1)}$
satisfy, for $\lambda=2-\gamma$,
$$
       \log_2(z_i/M)\ge(\lambda/2)i\qquad (1\le i\le d)
$$
after increasing $G$ by an absolute amount, since
$(\lambda/2)j-j^{3/4}$ is bounded below.

For large $i$, take $j=\lfloor\lambda i/16\rfloor$. The first
$l=S_i-S_{i-j}$ steps from $z_i$ contain $j$ odd inputs, with
$$
         l=2j+O(K_*+i^{3/4}),\qquad
         l\le k(z_i),\qquad (1-\delta)l-\gamma j>0 .
$$
The latter two inequalities follow for all sufficiently large
$i$ since $2(1-\delta)>\gamma$ and $k(z_i)\ge2\lambda i/3$.
Thus these ancestors pass. The lower threshold on $i$ is
independent of $G$ since the first letter cancels. For the
remaining finitely many positive $i$, increasing $G$ again gives
$S_i\le k(z_i)$ and $(1-\delta)S_i-\gamma i>0$, since
$S_i=G+O(1)$ and $\log_2(z_i/M)\ge G-O(1)$ there. Every even
state passes in one step. Thus $r(z_d)=v$ and the total full
weight at each large depth $d$ is bounded below absolutely.

As in RI §3.2 take all depths $d\in[B,2B]$ for $B$ a sufficiently
large integer. All resulting starts are distinct because their
path to the first failure determines the whole word and its depth.
They satisfy $z_d\le v2^{6B}$ since $S_d\le3d$ at large $d$,
and $1/z_d\ge W_d/v$. It follows that
$$
             \sum_{x\le v2^{6B},\,r(x)=v}1/x\gg B/v.
$$
For each fixed $v$ the logarithmic density is the natural one by
partial summation. Divide by $\ln(v2^{6B})$ and let $B\to\infty$
to get $\beta_v\gg1/v$ uniformly in $v$. This proves Theorem 2
apart from the additional representation below.


## 4. First failure at exact clocks, to arbitrary order

We give details because forbidding earlier failures is a
restriction on the integer path. An estimate for an unrestricted
root alone would not justify (4).

For each $v\in\mathcal V$ use the inverse notation of RE §2,
with $\delta$ here in place of its $\sigma$. In addition to the
record event $S_i\ge\alpha i$ with $\alpha=\gamma/(1-\delta)$,
require
$$
         z_i=(v-B_i)/W_i\notin\mathcal V\quad (1\le i\le d).
                                                                    \tag{7}
$$
The test is made only on legal words, for which these are positive
odd integers. It depends on the endpoint and the inverse prefix
through $i$. Write $f^V_{d,s}(v,I)$ for the sum of $W_d$ over
these words at total $s$ with $B_d\in I$. Use the same empty
word as in RE. All $v$ outside $\mathcal V$ have zero weight.

### 4.1. Why a late violation costs little

With these changes one still has RE (5), namely for every $B>0$
$$
  \sum_{d,s}(1+s)^B\sup_{v,I}
   \left|f^V_{d,s}(v,I)-\sum_l 2^{-l} f^V_{d-1,s-l}(v,I)\right|
                                      <\infty .                 \tag{8}
$$
In this display $l$ runs over positive integers, and the second
term is zero for $d=0$.

Here is the modification of TR §3.2. Let
$\kappa=\alpha-\gamma$ and
$\kappa'=\kappa-1/(3M\ln2)>0$. In fact $\gamma>1$ and
$M>1/\delta$. If $i$ is the first violation of (7), on the
full record event all $z_j$ with $1\le j<i$ exceed $M$.
By multiplying the odd equations,
$$
       z_i=\frac{v}{W_i}\prod_{j=1}^i(1+1/(3z_j))^{-1}
                    \ge \tfrac34 v\,2^{\kappa' i}.              \tag{9}
$$
The final factor uses $z_i\ge1$. Thus $k(z_i)\gg i$ for all
sufficiently large $i$.

Choose a small fixed $\nu>0$ with
$2\nu<1/2$, $2\nu\gamma<\kappa(1-2\nu)$.
Put $m=\lfloor(1-\nu)d\rfloor$,
$e=\lfloor(1-2\nu)d\rfloor$. For a first violation at
$m<i\le d$, let $l=\lfloor c_0 d\rfloor$ with a sufficiently
small fixed $c_0>0$. For large $d$ one has $1\le l\le i-e$ and
$l\le k(z_i)$ by (9). The first $l$ forward bits at $z_i$ are
determined by $g_i,g_{i-1},\ldots,g_{e+1}$. Since no positive
record occurs through $l$, these bits have more than
$(1-\delta)l/\gamma$ ones. In the independent letter law of
TR, the word in this direction starts with a one and its next
$l-1$ bits are independent fair bits. Indeed successive distances
to a new one have exactly the geometric letter law, and $i-e$
available gaps suffice regardless of their sizes. Since
$(1-\delta)/\gamma>1/2$, the necessary count event costs
$O(e^{-c d})$ in that law, even in union over all $i$ here.
It is an event on the letters beyond $e$, independent of the
earlier inverse prefix and of $v$.

For clarity we spell out how the probabilities enter an estimate
at a *fixed* $v$. Discard $s>20d$ using the exponential tail
of RE §2. Mark the first $\lfloor d/2\rfloor$ gaps, replacing
the real tests at both depths by the tests of the correction
on the mark. The error costs every inverse power as in the
proof of RE (5), since the additional restrictions only
decrease the mass in the two boundary intervals.

First relax (7) to its first $m$ tests, with the full record
event still imposed. At prefix length $e$, the record event
gives $B_e\le C_\delta$ and $3^{d-e}W_e\le1$ for large $d$.
The transport bound TR (9) at $e$ costs $O(d)$ on the retained
totals. Apply it to the nonnegative tail density restricted to
the necessary count event above. Its normalized sum of masses
is exponentially small by that event. This bounds the discarded
part uniformly in $v$. The proof is the same at depth $d-1$
before convolution with the final independent gap, using only
$i\le d-1$ there.

Now relax the record event to its first $m$ tests. As in
TR §3.2, a later violation after the record inequalities through
$e$ requires $S_i-S_e<\alpha(i-e)$ with $i-e\gg d$,
exponentially unlikely since $\alpha<2$. The same transport
estimate applies. For the remaining two terms (7) and the
record restrictions are identical functions of the legal
prefix through $m$ at the specified $v$. Transport the
unrestricted adjacent difference of TR (8) at depth $d-m$
through these prefixes. TR (9) applies because
$3^{d-m}W_m\le1$, the total has $O(d)$ choices and all marks
are fixed. Although (7) varies with $v$, the estimate uses
absolute values on the transported tail differences and may
enlarge the prefix set to all record prefixes at each $v$.
Moving the supremum inside the sum over retained totals costs
at most $O(d)$ as in TR. The polynomial costs and the weight
in (8) are absorbed by the arbitrary orders in TR (8).
This proves (8). This step is where the external analytic
mixing estimate enters.

### 4.2. The support and the clock expansion

Use the adjacent differences in (8) in RE (6) and denote the
resulting coefficients by $C^V_j(v,I)$. The leading one is
a finite nonnegative measure $\nu^V_v$ by RE §2. For every
word obeying (7), (9) holds without the factor $3/4$ at
*every* index, as all preceding odd inputs exceed $M$.
Consequently for an absolute $c>0$,
$$
     v\ge v-B_d=v\prod_{i=1}^d (1+1/(3z_i))^{-1}
          \ge v\exp\left(-\tfrac13\sum_{i\ge1}2^{-\kappa' i}\right)
          = c v.                                                  \tag{10}
$$
This support bound holds for all the interval coefficients
by their definitions, including the empty word.

Take $x$ uniform in $[X,2X)$, $0\le b\le a$, $u=a-\gamma b$
and $I=(v-2X2^{-u},v-X2^{-u}]$. The approximation of order $J$
to the probability at $a,b,v$ is
$$
       Q^V_J(a,b,v)=\frac{2^u}{X}
                     \sum_{j=0}^J C^V_j(v,I)\,P_{a,j}(b)         \tag{11}
$$
with $P_{a,j}$ as in RE §1. Use zero unless
$v\in\mathcal V,\ \delta a\le u$, and the interval $I$
meets $[0,(1-c)v]$. There is no further last-record test.
Indeed (7) excludes every earlier visit to $\mathcal V$,
including the possible initial even string since its values
are even. Conversely by §2 the actual first visit is a record,
so exactly these restrictions apply. RE (8) is therefore
an exact identity with the present coefficients. Its proof
uses the initial even string and telescope at fixed $v,I$,
without reducing $v$ modulo a shorter power of three.

By (8) the polynomial identity and weighted remainder of RE §3
apply verbatim. For each fixed $v$ with $v\le 2X/c$, set
$d_v=\max(0,\log_2(X/v))$. The support forces
$$
                \log_2(X/v)\le u\le\log_2(2X/(cv)).
$$
There are only a bounded number of unit strips and $2^u/X\ll1/v$.
Summing RE (11) over pairs as in RE §4 gives a total error at
this $v$ of
$$
       O_J\big(v^{-1}(1+d_v)^{-(J+1)/2}\big)
$$
and an error on each date of
$O_J(v^{-1}(1+d_v)^{-(J+2)/2})$. At $v>2X/c$ both sides vanish.
A similar application of RE (9) bounds the total absolute mass
of (11) at each $v$ by $O_J(1/v)$. By (2),
$\sum_{v\in\mathcal V,\,v>Y}1/v\ll Y^{-\chi}$.
Use $d_v\ge n/2$ for $v\le\sqrt X$ and this tail above $\sqrt X$.
This proves (4) and Theorem 3. For (5) discard the indicated tail
with (3) and choose $(J+1)/2\ge A$.

### 4.3. Rational approximation of the weights

For $v\in\mathcal V$,
$$
         \boxed{\displaystyle
       \beta_v=\frac1{\sigma_0\ln2}
                    \int \frac{\nu^V_v(dB)}{v-B}.}              \tag{12}
$$
To verify the formula use (11) at $J=0$, fixing $v$ and
letting $X\to\infty$. For a fixed $B$ in (10) the condition on
$u=a-\gamma b$ is
$$
        n-\log_2(v-B)\le u<n+1-\log_2(v-B).
$$
Apply the qualitative Gaussian averaging of RR §§3–4 with
$D=n$ and $u-D$ in this fixed interval of length one. The
argument there does not require the interval to lie below
zero. More explicitly, replace $p_a(b)$ by the Gaussian there
at summed cost $o_v(1)$ as in RR (10), and average the
periodization of $2^{u-n}$ restricted to the displayed interval
using RR (9). Its integral is $1/((v-B)\ln2)$, and the Gaussian
integral contributes $1/\sigma_0$. This is uniform over (10)
for fixed $v$. The errors just proved tend to zero, giving (12).

The measures in (12) may be replaced by their depth-$h$ sums
with total at most $20h$. By (8) the interval discrepancy is
$O_B(h^{-B})$ for every $B>0$, uniformly in $v$. By (10)
integration of $1/(v-B)$ against this difference costs
$O_B(h^{-B}/v)$ by bounded variation. Use $v\le 2^h$ and
sum over $\mathcal V$, losing only a constant by (2).
The tail in (3) costs $O(2^{-\chi h})$. The remaining unscaled
integrals are rational and nonnegative, and normalization
cancels $1/(\sigma_0\ln2)$. This gives an approximation to the
probability vector in the sum of absolute masses with error
$O_B(h^{-B})$, using $2^{O(h)}$ bit operations. Indeed each
word is a subset of at most $20h$ positions, each inverse state
has $O(h)$ bits for these endpoints and each test (7) uses
$O(h)$ steps on $O(h)$-bit integers. Even unreduced rational
sums with products of denominators stay within the stated
exponential bit cost. Use a fixed probability output in case
of zero total at a bounded initial depth.

### 4.4. What this implies for oracle queries

For any predicate on $\mathcal U$ supplied by a membership
oracle, its $\beta$-mass may be estimated to absolute error
$\epsilon$ with at most $O(\epsilon^{-\eta/\chi})$ calls.
Use a cutoff $Y$ a sufficiently large fixed multiple of
$\epsilon^{-1/\chi}$ in (3), ask about all eligible $v\le Y$,
and approximate the weights as above. Here
$\eta/\chi=9399/601$. This bounds oracle calls only. It does
not bound the arithmetic work by the same power. As in RI,
a fixed sufficiently large integer bound for the implicit
constants can be built into an algorithm for this existence
statement. No numerical bound for it has been extracted.

In particular the success density is
$\sum_{v\in\mathcal U}\beta_v\mathbf1_{\{v\to1\}}$, since
$r(x)$ preserves success. Analogous identities hold for any
eventual behavior unchanged on taking a forward tail.
The query estimate concerns this different support. The
lower bounds for worst-case oracles on the support in RI §5
are not lower bounds for oracles on (1).


## 5. The last record on a path avoiding a finite interval

There is a second, intrinsic description of the exceptional
mass. In this section only, write $\tau$ for the tilt,
$A$ for a barrier and
$$
 R_i(y)=i-\gamma J_i(y)-\tau i,\qquad
 \mathcal E_A=\{y:T^i y>A\text{ for all }i\ge0\},\qquad
 \mathcal S_A=\{y\in\mathcal E_A:R_i(y)<0\text{ for all }i>0\}.
$$
Use either row of the following table.

| $\tau$ | $A$ | $B(y)$ |
|---|---:|---:|
| $1/16$ | $8$ | $144(\operatorname{bitlength}(y)+1)$ |
| $10^{-5}$ | $2^{20}$ | $200000(\operatorname{bitlength}(y)+1)$ |

For both rows define the finite set of tests
$$
 \mathcal C_A=\{y>A:T^i y>A,\ R_i(y)<0\ (1\le i\le B(y))\}.
$$
The set of integers passing these tests may be infinite.
For every $y>A$ let
$$
     j(y)=\arg\max_{1\le i\le B(y)} R_i(y),\qquad
     F(y)=T^{j(y)} y.                                           \tag{13}
$$
All tilted heights at different indices are distinct since the
tilt is rational and $\gamma$ is irrational. In particular the
maximizer is unique.

**Theorem 4.** Write $\nu_z^\tau$ for the record measure RE (7)
using tilt $\tau$ without the extra restriction (7) of the
present paper. Then
$$
 \boxed{\displaystyle
     \operatorname{dens}(\mathcal E_A)
        =\frac1{\sigma_0\ln2}
           \sum_{z\in\mathcal S_A}\int\frac{\nu_z^\tau(dB)}{z-B}
        \asymp\sum_{\substack{z\in\mathcal S_A\\3\nmid z}}\frac1z .}
                                                                    \tag{14}
$$
The series is positive term by term at units and absolutely
convergent. In the first row the left side is exactly $1-p$,
where $p$ is the density of arrival at 1. Indeed all starts
through 8 reach 1, as follows from halving and the shortcut
paths $3,5,8$ and $7,11,17,26,13,20,10,5$.
For the second row the same identification uses a finite
verification through $2^{20}$, covered for example by the
computation in [Barina (2025)](https://doi.org/10.1007/s11227-025-07337-0).
The identity about $\mathcal E_A$ itself requires no such input.

Membership in $\mathcal S_A$ is equivalent to remaining
indefinitely in $\mathcal C_A$ under (13). Each step within
$\mathcal C_A$ satisfies $F(y)\le(3y+1)/2$. A directed cycle
of (13) inside $\mathcal C_A$ gives a Collatz cycle avoiding
$[1,A]$, and every Collatz cycle avoiding that set gives such
a directed cycle. An escaping orbit exists if and only if
there is a nonrepeating infinite path of (13) inside
$\mathcal C_A$. In the second row $\mathcal C_A\subseteq\mathcal V$,
so the number of candidate vertices through $Y$ is $O(Y^\eta)$
and the tail of (14) is $O(Y^{-\chi})$.

**Proof.** Put
$$
 c_A=\tau-\frac1{3(A+1)\ln2}>0 .
$$
For the first row $c_A>1/144$, for the second $c_A>1/200000$,
using $\ln2>2/3$. For $y\in\mathcal E_A$ the exact forward
product gives
$$
     R_i(y)=\log_2\frac{y}{T^i y}
        +\sum_{\substack{0\le j<i\\T^j y\ \mathrm{odd}}}
            \log_2(1+1/(3T^j y))-\tau i
                  \le \log_2 y-c_A i .                         \tag{15}
$$
Hence all heights after $B(y)$ are below $-1$ and even below
$R_1(y)\ge1-\gamma-\tau>-1$. This proves the horizon in (13)
on $\mathcal E_A$. The path has a unique last record, and its
endpoint belongs to $\mathcal S_A$ by taking differences of
tilted heights. If $y\in\mathcal S_A$, the maximizer among
positive times is the first strictly future time whose height
exceeds all subsequent heights. Its value $F(y)$ therefore
belongs to $\mathcal S_A$ as well. Conversely if all successive
vertices in (13) lie in $\mathcal C_A$, concatenate the finite
segments. On each segment the states exceed $A$ and every
strictly positive partial tilted sum is negative, including
the terminal one. Thus the initial state belongs to $\mathcal S_A$.

Each vertex of $\mathcal C_A$ is odd since an even input
has $R_1>0$. Viewed from $Ty$, the endpoint in (13) is a
record at time $j(y)-1$, possibly zero. Apply (6) with $\tau$
to get $F(y)\le Ty$, since $Ty>A$ and
$1/(3(2^\tau-1))< A$ in both rows. This proves the growth
bound. A directed cycle gives a closed walk by concatenation.
Conversely start on any Collatz cycle avoiding $[1,A]$ and take
the last record as above, then iterate (13) inside the finite
orbit. A repetition gives a cycle. A nonrepeating infinite
path of (13) cannot be on an eventually periodic integer orbit.
Any unbounded positive integer orbit escapes to infinity,
since visiting a finite set infinitely often forces repetition.
Conversely on an escaping orbit start far enough along the path
to stay above $A$, take its last record, and iterate (13).

For (14) take $H=1$ in RR with tilt $\tau$. The RE and RR proofs
use only $0<\tau<\sigma_0$, replacing $16h$ by $\lceil h/\tau\rceil$
and the record constants accordingly. For $x\in[X,2X)$ and
$x\in\mathcal E_A$, a record with $u>\log_2 X$ would have
endpoint below
$$
         2+\frac1{3(2^{\gamma/(1-\tau)-\gamma}-1)}<A .
$$
Indeed $2^{\gamma/(1-\tau)-\gamma}=\exp(\tau\ln3/(1-\tau))$
and $\ln3>1$. This is impossible. The cut at $H=1$ is therefore
the actual last record on this path. In the reverse direction,
if its endpoint $Z$ belongs to $\mathcal S_A$, no earlier
state can have been at most $A$, since (6) applied to the
suffix would imply $Z\le A$. Thus $\mathcal E_A$ is exactly
the event $Z\in\mathcal S_A$. RR (3) permits this arbitrary test
on integers, and gives its density by dyadic subdivision.

For $z\in\mathcal S_A$ one has $\omega(z)=0$ and $z-B>2$ on
the support of the measure. Integrating (1) of RR over
$1/(z-B)\le w<2/(z-B)$ proves the equality in (14).
The comparison follows from RR §7, which bounds the total
measure above and away from zero on units, and from
$z-B\asymp z$ here. In the second row $B(y)\ge k(y)$, so
(2) and dyadic summation give the claimed tail. The first row
also has a power tail, by the shell bound RR (7). This proves
Theorem 4.

### 5.1. Many positions on an exceptional orbit

For a path $y\in\mathcal E_A$ let $N_t$ count the positions
$i\in[0,t)$ with $T^i y\in\mathcal S_A$. Write
$D_i=\max_{j\ge i}R_j(y)$, finite and attained by (15).
Then $D_i-D_{i+1}>0$ exactly at these positions, and
$D_i-D_{i+1}\le\gamma-1+\tau$ since $D_{i+1}\ge R_{i+1}$.
Consequently
$$
     N_t\ge\frac{D_0-D_t}{\gamma-1+\tau}
          \ge\frac{c_A t-\log_2 y}{\gamma-1+\tau}.             \tag{16}
$$
For an escaping orbit the lower asymptotic fraction can use
$\tau/(\gamma-1+\tau)$, by starting after the last visit to
any fixed larger barrier in (15), with the same tilt. The test
of all future heights stays the same on that tail.

For a cycle above $A$ with $s$ shortcut states and $d$ odd
inputs, $R_{j+s}=R_j+(1-\tau)s-\gamma d$ and the same relation
holds for $D_j$. Thus at least
$$
                     \frac{\gamma d-(1-\tau)s}{\gamma-1+\tau}
$$
positions in one lap belong to $\mathcal S_A$. These positions
are all odd. The identity (14) weights only the states from
which there is never a further positive record. It does not
give a finite test for remaining in $\mathcal C_A$ indefinitely.
In particular the positive series and the finite reduction
leave the possible exceptional paths open.
