# Removing an odd starting modulus while testing a Collatz prefix

## 1. A comparison with an arbitrary continuation

Use the shortcut $T(2a)=a$, $T(2a+1)=3a+2$. On the first
$m$ steps put $B_i=T^i x\bmod2$ for $0\le i<m$ and
$$
 u_j=\sum_{0\le i<j}B_i,\qquad
 S_j=2u_j-j,\qquad V_j=\nu u_j-j,\qquad \nu=\log_2 3.
$$
Let $r=u_m$, $y=T^m x$. For a bounded complex weight $W$ of
the first $m$ bits, write
$$
 \mathcal L_{Q,b}(r,y,\sigma;W)=
 \frac QX\sum_{\substack{1\le x\le X,\ x\equiv b\bmod Q\\
             u_m=r,\ T^m x=y,\ \text{edge bits}=\sigma}}W.
 \tag{1}
$$
The edge bits are the first and last $H$ bits, with
$0\le H\le C_0\log m$. Put $\mathcal L_1=\mathcal L_{1,0}$.
All logarithms without a base are natural.

We allow the following two types of factors in the **same**
weight. The parameters $C_0,C_1,C_2,\alpha$ are positive and
fixed. The factors and all bit windows are specified before
observing the start.

* At each $0\le i\le m$ take a factor $w_i$ depending only on
  $S_i$ and the bits with $|j-i|\le H$ in the string. Require
  $|w_i|\le1$ and $|w_i-1|\le C_1m^{-\alpha}$.
* For $1\le L\le C_0\log m$ let $p_L$ denote the probability
  that $V_j>0$ for $1\le j\le L$ under independent fair bits.
  Suppose $mp_L\le C_2$. Fix $0\le D\le C_0\log m$. For any
  $0\le i\le m-L$ define
  $$
       E_i=\{V_{i+k}>V_i\quad(1\le k\le L)\},\qquad
       A_i=\{V_j>V_i\quad(\max(0,i-D)\le j<i)\}.
  $$
  A further factor $\phi_i$ of modulus at most one can be
  any function of the two indicators, equal to one when
  $E_i$ fails. In particular the product can rule out every
  $E_i$ or give a Laplace weight to failures and to failures
  at local records.

Take $W$ to be the product of all these factors, using ones
for missing factors. With the second type absent no assumption
on $L$ is needed.

**Theorem.** For each $A>0$ there is a constant
$\kappa>0$ depending only on $A,C_0,\alpha$ such that, for
$m\to\infty$, $m\le(\log_2 X)/3$, uniformly over odd
$1\le Q\le e^{\kappa m}$ and all classes $b$,
$$
 \sum_{r,y,\sigma}
  |\mathcal L_{Q,b}(r,y,\sigma;W)
            -\mathcal L_1(r,y,\sigma;W)|\ll m^{-A}.
 \tag{2}
$$
The implied constant may also depend on $C_1,C_2$. In
particular one fixed exponential range works for every fixed
frequency of a characteristic function, and for every fixed
bound on $mp_L$. The exponent can decrease with the requested
power of saving.

Without the weights this compares the joint distribution of
the odd count, the actual endpoint and the edge bits in total
variation. With or without the weights, (2) allows any additional
bounded test of these data. The complete subsequent trajectory
is a function of $y$. No estimate of its length or behavior is
required. The initial parity bits need not have comparable laws
after they are **all** included in (1).

For the unweighted comparison with an arbitrary continuation
and a translated input interval see
[Integer clocks](integer-clocks.md), IC (34a). We use
[Mixed moduli](mixed-moduli.md), MM, §§1–2. The extension
in this note preserves products of tests over the whole
prefix. Section 4.1 also retains entire strings on both
sides of a middle interval. A single constant in the exponent
suffices in the applications of §§5–6 to the critical descent
test and fourth-root fluctuations. For a further class of
weights detecting extreme corrections at visits to a fixed
level see [Large corrections](large-corrections.md), §6.

## 2. A Fourier bound in the presence of local factors

Let $g_1,\ldots,g_N$ be independent geometric letters with
$\Pr(g_i=j)=2^{-j}$ for $j\ge1$. Write
$$
 U_i=\sum_{j=1}^i g_j,\qquad
 \beta_i=\sum_{j=1}^i3^{j-1}2^{-U_j}.
$$
The reverse bit string is the concatenation of $0^{g_i-1}1$
in increasing $i$. The forward string is its reversal.
Use $c m\le N\le m$ with a fixed $c>0$ and prescribe a total
$U_N=t\le m$. Embed the string in a deterministic interval
of $t$ steps of the weight in §1. Give its left endpoint a
specified starting height. Use any subcollection of the factors
whose needed bits lie inside the interval, and require any
specified individual bits at fixed positions there. Let the
resulting product, including these indicators, be $W'$.
For the first type of factors the height is computed from the
given starting height and the bits. For the second type only
differences of heights occur.

For every $B>0$, uniformly for characters $\chi$ as in MM (3)
with a sufficiently small constant there,
$$
      \left|\mathbb E\,
         \chi(\beta_N)\mathbf1_{\{U_N=t\}} W'\right|
                    \ll_{B,c,C_0,C_1,C_2,\alpha} m^{-B}.
 \tag{3}
$$
Specifically the character order is $3^k M$, $(M,6)=1$,
$(k-N)_++\log M\le c_B N$ and $M>1$ or $k\ge N$.
The choice of $c_B$ may depend also on $c,C_0,\alpha$,
and will be independent of $C_1,C_2$. Characters on dyadic
rationals use the inverse of two modulo the odd order.

### 2.1. The free choices and the possible failures

As in MM §1.1 expose the successive sums of pairs of letters,
and the last letter if unpaired. Expose also the splits of
all pairs whose sum is different from three. Call these
exposed data the conditioning data. The remaining choices
are independent fair bits. Each chooses between the three-bit
strings $101$ and $011$ in reverse time, hence between
$101$ and $110$ in forward time. The locations of the
triples and the total are already fixed. Each choice changes
just one interior height of $V$ by $\nu$, leaving all the
others unchanged. The affected heights are distinct for
distinct pairs.

Call a tested position $i$ possible if its event $E_i$
holds for at least one assignment of the remaining choices.
Let $P$ count possible positions, taking it to be zero if
$U_N\ne t$. Then there is an absolute $b_0>0$ such that
$$
                         \mathbb E e^{b_0P}\ll_{C_2}1 .
 \tag{4}
$$
Indeed every possible position satisfies, for **every**
assignment, $V_{i+j}-V_i\ge-2\nu$ for $1\le j\le L$.
Let $q_h$ denote the fair probability of this relaxed barrier
through $h$. By prepending a fixed number $k_0$ of ones with
$k_0(\nu-1)>2\nu$,
$$
                q_h\le2^{k_0}p_{h+k_0}\le2^{k_0}p_h ,
             \qquad B_0=\sum_{h\ge1}q_h<\infty.
$$
The series converges by the negative drift and the exponential
binomial tail at the final position.

The reverse letters can be generated by fair bits stopped at
the $N$th one. On $U_N=t\le m$ all the windows in question
are contained in the first $m$ of those bits. In the reversal
of these $m$ bits let $P'$ count **all** relaxed windows of
length $L$. Thus $P\le P'$ in this coupling, without any
conditioning cost for $U_N=t$.

For $r'\ge1$ in the expansion of $\mathbb E\binom{P'}{r'}$,
list the tested starts in increasing order and group them
into runs by cutting at each gap at least $L$. Each last
start in a run must pass the length-$L$ test. Each earlier
start must pass just the test through the gap to its successor.
These necessary tests use disjoint bits. For $k$ runs, choose
their last starts in at most $m^k/k!$ ways. For each extra
start on the left of a run, summing the probability over
possible positive gaps below $L$ costs at most $B_0$. This
overcounts by allowing incompatible placements. Consequently
for $0<u<1/B_0$,
$$
            \mathbb E(1+u)^{P'}
       \le \sum_{k\ge0}\frac1{k!}
                \left(\frac{m q_L u}{1-u B_0}\right)^k .
$$
Since $mq_L\le2^{k_0}C_2$, this proves (4) with $b_0$
independent of $C_2$. Hence for a constant $K$ depending
only on $B$ we may discard $P>K\log m$ at cost $O(m^{-B-1})$.

A subcube is a set of assignments obtained by fixing some
of the independent choices and leaving all the others free.
After fixing the choice affecting $V_i$, if there is one,
each comparison in $E_i$ or $A_i$ is a restriction on at
most one remaining choice. It follows that $E_i$ and
$E_i\cap A_i$ are each a disjoint union of at most two
subcubes. Any prescribed string of individual bits is itself
a subcube condition or is impossible. Writing the values of
$\phi_i$ as a function of the two indicators, its expansion is
$$
  1+(\phi_i(1,0)-1)\mathbf1_{E_i}
      +(\phi_i(1,1)-\phi_i(1,0))\mathbf1_{E_i\cap A_i}.
$$
Intersections of subcubes are subcubes or empty. The entire
product of second-type factors and bit restrictions is thus
a linear combination of subcube indicators with sum of
absolute coefficients at most $9^P$. This cost is polynomial
on the retained conditioning data.

### 2.2. The oscillating choices and the small factors

Let $\varepsilon=1/32$, $\lambda_0=\cos(\pi\varepsilon)<1$.
Among pairs of sum three let $J$ count those for which the
centered phase in MM (5) has absolute value greater than
$\varepsilon$. These phases are determined by the pair sums.
For each such choice the mean of its character factor has
modulus at most $\lambda_0$. For any $B'>0$ the bound on the
**nonnegative product** in MM (6), proved in MM §§1.2–1.3, gives
$$
                      \mathbb E\lambda_0^J\ll_{B'}N^{-B'}
 \tag{5}
$$
under the conductor assumption with its constant sufficiently
small. This use of the nonnegative product is important, since
a bound on the final complex average alone would not give (5).

Choose $\lambda_0<\lambda'<1$ sufficiently close to one that
$$
                  (\lambda')^{-(2H+6)}\le m^{\alpha/2}
$$
for all sufficiently large $m$. Put $k=\lceil K_1\log m\rceil$
with $K_1$ large enough that
$9^{K\log m}(\lambda')^k\le m^{-B-2}$. By (5) with
$B'>B+2+K_1|\log\lambda_0|$, discarding $J<k$ costs
$O(m^{-B-1})$. The choices of $K,K_1,B'$ have not used
$C_1$ or $C_2$.

For each remaining set of conditioning data select any $k$
of the $J$ choices using only these data, then freeze all
remaining choices outside the selected set. Each subcube
in §2.1 still enforces a subcube or is empty. A selected
choice fixed by the subcube gives a factor of modulus $1/2$
when averaged with its indicator. A free selected choice
gives a factor at most $\lambda_0$. This uses the factorization
of the character over the pair splits.

Only $O(k(H+1))$ first-type factors can be affected by the
selected choices. Each such factor depends on at most $2H+6$
of them. Indeed the height $S_i$ changes at only one position
per triple and the changed bits are in that same triple.
The unaffected factors cost at most one. Expand each affected
factor as $1+(w_i-1)$. In a term containing $l$ differences
we may give up the character saving on at most $(2H+6)l$
choices and bound the product of differences by
$(C_1m^{-\alpha})^l$. On the other choices the subcube and
character bounds still apply by independence. Summing the
expansion, the modulus for this subcube is at most
$$
    (\lambda')^k
       \left(1+C_1m^{-\alpha}(\lambda')^{-(2H+6)}\right)^{O(k(H+1))}
                         \le (1+o(1))(\lambda')^k .
$$
Multiplication by $9^P$ and the two exceptional bounds prove
(3). The estimates are uniform in the individual factors
and specified heights.

## 3. Projection of a fixed binary length

For fixed $r$ let $\mathbb E_m$ use independent fair bits of
length $m$, and define
$$
       F_{P,r,\sigma}(z)=
       P\mathbb E_m[ W\,\mathbf1_{\{u_m=r,\ \text{edges}=\sigma,\
                                   \beta_r\equiv z\bmod P\}} ] .
$$
Here $\beta_r$ is computed from the reverse string as in §2,
ignoring the zeros after its last one. It is the correction
in $T^m x=3^r2^{-m}x+\beta_r$. Use $\beta_0=0$.
For $P=3^r Q$ with $Q$ odd, lift the density at $3^r$
to $P$ by reduction. With normalized counting measure on
each group,
$$
          \sum_{r,\sigma}
           \|F_{P,r,\sigma}-F_{3^r,r,\sigma}\|_{1,P}
                                        \ll_A m^{-A}.
 \tag{6}
$$
We give the details of the projection since (3) is a
character estimate and (6) sums errors over a large group.

The contribution from $r\notin[m/3,2m/3]$ is exponentially
small by the binomial bound, since the two norms cost at
most twice the probability before taking absolute values.
For a retained $r$, write the forward string as $l$ initial
zeros followed by the reversal of $r$ geometric letters
of total $m-l$. Its fair mass is exactly the geometric
mass at this total times $2^{-l}$. Split the letters at
$e=\lfloor9r/10\rfloor$, $N=r-e$. In the geometric law omit
$$
                U_e<1.7r\quad\text{or}\quad \beta_e>m^{B_1}.
$$
The unconditional cost is $O(e^{-c_1 m}+m^{1-B_1})$
by geometric concentration and $\mathbb E\beta_e=e/3$.
In (6) the omissions cost at most twice this per $r$ after
summing over $l$ and the edge bits. Take $B_1>A+5$.

Fix $l$ and $U_e=v$. We have
$$
               \beta_r=\beta_e+3^e2^{-v}\beta_N',
$$
where the prime denotes the independent remaining letters.
The two forward pieces have fixed lengths and numbers of
ones. Their starting heights are determined by these data.
Fix the bits on both sides of each join out to distance
$2(H+D+L+1)$, or the available length if shorter, as well
as the required outer edge bits. When no second-type factors
are used put $D=L=0$ here. There are $m^{O_{C_0}(1)}$ possible
labels. Every factor crossing a join is then known, including
the height at its center. All other factors split between
the two groups and the fixed initial zeros. Thus each case
is a product of two separate weights and a known factor of
modulus at most one. The prescribed bits on each side are
part of its weight. This also applies to the truncated past
of $A_i$ at the very beginning.

For the first $e$ letters at fixed $v$ the unnormalized
weighted density on $P$ has $L^1$ norm at most one and
supremum norm at most
$$
               m^{B_1}+ P2^{-v}\ll m^{B_1}.
$$
In fact the numerators $2^v\beta_e$ are distinct integers
at a fixed total, and distinct ones in a fixed residue class
are spaced by $P$. Distinctness follows by removing the last
term $3^{e-1}$, then recovering each preceding exponent of
two by valuation. The second term in the bound is small
since $v\ge1.7r$ and $\log Q\le\kappa m$ with $\kappa$
sufficiently small.

For a character not factoring through $3^r$, its order is
$3^j M$ with $(M,6)=1$ and either $M>1$ or $j>r$.
The remaining group of $N$ letters has character order
$3^{(j-e)_+}M$. Its excess depth plus $\log M$ is
$O(\log Q)$, and $N\ge m/30$. Hence (3) bounds its Fourier
factor by $O_B(m^{-B})$, with $\kappa$ sufficiently small.
The required total is $m-l-v$. By Parseval the $L^2$ norm
outside the projection to $3^r$, and therefore its $L^1$
norm, is $O_B(m^{B_1/2-B})$ in this case. Indeed the
squared Fourier coefficients of the first group sum to
at most its squared $L^2$ norm, which is $O(m^{B_1})$.
Choose $B$ sufficiently large for all the powers above
and the $O(m^3)$ triples $r,l,v$. Summation proves (6)
with the dependence of $\kappa$ stated in §1.

## 4. Averaging over the endpoint

For a given $m$-bit string with $r$ ones the endpoint in
the class of starts in (1) runs precisely through
$$
 y\equiv \beta_r+3^r2^{-m}b\pmod {3^r Q},\qquad
             \beta_r< y\le \beta_r+Y_r,\qquad
                       Y_r=X3^r2^{-m}.
 \tag{7}
$$
Indeed the inverse relation gives an integral start in the
class, and the parity bijection modulo $2^m$ gives this
exact bit string. Equivalently the prescribed affine
numerator mod $2^m$ has a unique solution as $3^r$ is odd.
The restriction to positive starts gives precisely the
displayed interval. The argument permits $3\mid Q$.

Replace the interval in (7) by $0<y\le Y_r$. Since
$0\le\beta_r\le(3/2)^m-1$, the number of integers in the
symmetric difference is at most $2((3/2)^m+1)$ per word.
The resulting error in (2) is $O(Q3^m/X)$, exponentially
small in $m$. On this common interval the weighted masses
for the given $r,y,\sigma$ are
$$
 \begin{aligned}
 &Y_r^{-1}F_{3^r Q,r,\sigma}(y-3^r2^{-m}b),\\
 &Y_r^{-1}F_{3^r,r,\sigma}(y).
 \end{aligned}
$$
The two arguments agree after projection to $3^r$.
The interval contains at most $1+Y_r/(3^r Q)$ complete
or partial periods. The ratio $3^r Q/Y_r=2^m Q/X$ is
exponentially small. Summing absolute differences thus
costs at most $1+2^m Q/X$ times (6), proving (2).

### 4.1. Translated intervals and two additional strings

Let $I$ be any interval of positive reals of length $X$
and retain also the complete first $h_1$ and last $h_2$
bits, with $M=m-h_1-h_2\ge c m$ for some fixed $c>0$.
In (1) replace $[1,X]$ by $I$ and include both strings
in the observed data. For each $A>0$ there is $\delta>0$
depending only on $A,C_0,\alpha,c$ such that if
$$
                    h_1+\log Q\le\delta M
$$
then the left side of (2), summed also over both new
observations, is
$$
             \ll (1+2^m Q/X)m^{-A}+(2^m+Q)/X.
 \tag{7a}
$$
There is no restriction on the location of $I$. This
version does not require $m\le(\log_2 X)/3$.

First extend (6) with the strings retained. Freeze these
strings, having $a_1,a_2$ ones, respectively, and let the
middle string have $b'$ ones. The correction over the
whole string equals
$$
     \beta_{\rm end}+3^{a_2}2^{-h_2}\beta_{\rm mid}
              +3^{a_2+b'}2^{-h_2-M}\beta_{\rm start}.
$$
Every correction here is computed for its own string.
On fixing $b'$, all needed initial heights are known.
Factors wholly in the middle obey §1 with $M$ as length,
enlarging the constants by fixed factors. In particular
$Mp_L$ is bounded. The factors confined to the ends and
all factors reaching across a join are determined by the
two frozen strings, the counts and the first and last
$2(H+D+L+1)$ bits of the middle string. Use these edge
bits in its version of (6). The product of these remaining
factors has modulus at most one. The factor at an index
whose past test is cut by a join is included among them.

At full modulus $3^{a_1+b'+a_2}Q$ the middle correction
is carried by an affine bijection from the group of order
$3^{b'+a_1}Q$ to a single coset modulo $3^{a_2}$.
This commutes with reducing away $Q$ and preserves the
sum of absolute masses. Compare both middle densities,
at $3^{b'+a_1}Q$ and at $3^{b'+a_1}$, with their common
projection to $3^{b'}$, using (6) twice. This is allowed
by the bound on $h_1+\log Q$. Sum the resulting errors
over $b'$ and the middle edge bits, then over the two
frozen strings with their probabilities $2^{-h_1-h_2}$.
This proves the extended (6).

For the interval error use the argument of IC §10.2.
Replace membership of $x$ in $I$ by membership of the
endpoint in $3^r2^{-m}I$. A positive integer endpoint
in the required class always gives a positive start,
since each integral inverse step from a positive integer
is positive. For an odd inverse departure this uses
$(2^g y-1)/3>0$, $g\ge1$. The true shift in the starting
coordinate is $2^m3^{-r}\beta_r\le2^m$, since
$\beta_r\le(3/2)^r-1$. Thus changed starts lie within
$2^m$ of an endpoint of $I$. Each start has just one string,
so even after summing over the extra observations their
combined cost is $O((2^m+Q)/X)$. Period summation on
$3^r2^{-m}I$ with the extended (6) proves (7a).

## 5. Fourth-root fluctuations and the critical Poisson law

The following conclusions in the earlier notes hold on the
larger range
$$
                              Q\le e^{\kappa_* d},\qquad Q\ \text{odd},
 \tag{8}
$$
with a fixed absolute $\kappa_*>0$.

* On a central pair at a fixed admissible minimum, the joint
  functional limit and ratio in [Cut fluctuations](cut-fluctuations.md),
  CF (3), (4).
* The transition, point processes and independence statements
  of [Critical descent](critical-descent.md), CD (3), (13),
  §§6, 8, including the joint statement with the noise of CF.
  The ratio $r_L/s$ and the total variation approximation of
  the integer count of failures follow as in CD.
* The weighted finite test CD (20), its sparse verification
  and the upper-regime and critical-band conditional path and
  noise laws as in CF §8.3 and CD §§7–8.
* In CF §8.1 for a central date, all starts or a whole octave,
  one can use $Q\le X^{\kappa_*}$ after decreasing the constant.

These statements keep the populations and normalizations of
the cited results. In particular the terminal interval on a
pair is fixed with positive limiting mass. The conclusions
for the noise here are weak convergence statements. No estimate
on its discrete high moments is needed.

### 5.1. Reducing a pair to the unconditioned starting class

Use $a$ fixed with $3\nmid a$ and $T^i a\ge a$ for all $i$,
$s=2d+O(\sqrt d)$ and $Y=2^s3^{-d}$. Consider
$$
       T^s x=a,\qquad T^i x>a\ (0\le i<s),\qquad u_s=d.
 \tag{9}
$$
By [Exact dates, paths and local times](minimum-local-time.md),
ML (14), we have $aY/2<x\le aY$. A cut by the terminal
correction $a-x/Y$ is an interval in this range. Put
$\lambda=2-\nu$ and $m=\lfloor\lambda d/8\rfloor$.
Apply (2) at the endpoints $X$ of this interval, rounding
if needed. Then $m\le(\log_2 X)/3$ for large $d$. On the
interval, every value through $m$ exceeds $a$ since it is
at least $x2^{-m}$. Thus (9) is specified by $r,y$ there,
using first arrival at $a$ from above in $s-m$ more steps
with $d-r$ further ones. When subtracting the two initial
ranges, use this same test on both. Multiplication by
$X\sqrt d/Y$ costs $O_a(\sqrt d)$, so we can use (2)
with $A=4$. The uncut and fixed positive-mass cut counts
in this normalization have nonzero limiting lower bounds
by ML (15).

Write $Z_i=T^ix-x3^{u_i}2^{-i}$. Replace each indicator
$\mathbf1_{\{Z_i<1\}}$ in CF (2) by the truncated indicator
from the last $k=\lceil C_3\log s\rceil$ bits, using
correction zero at the beginning of this truncated string.
One can omit the first $k$ positions. CF §6 proves that
the normalized difference tends to zero in probability
in sup norm. This part of its proof uses only the separated
lists of [Window comparison](window-comparison.md), WC (2),
and the discrepancy control of ML. In particular it is valid
for (8) with $\kappa_*$ sufficiently small. The tightness
proof in that section also uses only the separated lists
or one short interval at a time, so it applies in this range.
The stronger comparison for arbitrarily many windows in CF §5
is needed in the original proof for **identification**, which
we replace below. The path and occupation field already have
the stated tightness and joint convergence by ML (15).

Take any characteristic function of finitely many values
of the scaled path and the truncated process in CF (2).
Use grid times, the rounding error being $o(1)$. The part
of the exponent using the sign path can be written as a
sum of terms $c_i(2B_i-1)/\sqrt s$ with bounded coefficients.
For the noise process the terms are
$$
         c_i' s^{-1/4}\mathbf1_{\{S_i=0\}}
            \left(\mathbf1_{\{Z_i^{[k]}<1\}}-p\right)
$$
with bounded coefficients, where $Z_i^{[k]}$ is the truncated
correction and $p$ is the stationary probability in CF.
Consequently the complex exponentials of all terms at
$i<m$ are first-type factors in §1 with $\alpha=1/4$,
$H\ge k$ and $C_1$ depending on the fixed frequencies.
The remaining terms are determined by $r,y,\sigma$ since
the final $H$ prefix bits are available.

For the joint statement take also the Laplace functional
of the two positive point measures of CD (11), with bounded
continuous nonnegative tests $f,g$. In the critical band
$L-l_d=O(1)$ one has $mp_L=O(1)$ and $L\ll\log m$ by CD (9).
Use $D=\lceil C_4\log s\rceil$ as in CD §5. Outside probability
$o(1)$ the two measures can be formed from
$\mathbf1_{E_i\cap A_i}$ and $\mathbf1_{E_i}$, respectively,
through $i=s-L$, with $A_i$ using this past length $D$.
Indeed CD (16), (17) give both comparisons except on the last
$O(\log s)$ positions. On those positions CD §5.1 excludes
both the actual and additive failures with probability
tending to one. These steps use ML and WC in their exponential
ranges. For $i\le m-L$ the factor
$$
             \exp\left(-f(i/s)\mathbf1_{E_i\cap A_i}
                       -g(i/s)\mathbf1_{E_i}\right)
$$
is of the second type. For $i>m-L$ the factor is determined
by $r,y,\sigma$ when $H\ge D+L+1$.

We may fix $H=O(\log m)$ with an absolute implied constant,
large enough for all the uses above. This constant does not
depend on the eventual fixed width of the critical band.
The comparison (2) therefore shows that the joint transform
on (9) agrees up to $o(1)$ with that for $Q=1$ after
normalization. This step uses the exact truncated observables
in (2) and the vanishing exceptional probabilities **on the
pair** for replacing them by the actual ones. An unconditioned
$o(1)$ error alone would not suffice.

For $Q=1$ the result is CF (3) and CD (13), §8. The path
and noise are tight as proved above. Tightness of the masses
of the two point measures follows from the convergence of
their Laplace transforms at constant tests, along any
subsequence with converging intensity and mark law. These
further subsequences always exist in the band by CD §3.
On a compact time interval, bounded total masses give
relative compactness of positive measures. The joint
transforms identify the limit, including independence.
The occupation field is determined by the limiting path by
[Local time and exact cuts](local-time.md), LT §6. This gives
the full joint assertion without requiring separate control
of its finite-dimensional transforms. Positivity of the
limiting local time at zero gives CF (4). For CD (3) outside
the transition use the same monotonicity argument as CD §6.

### 5.2. Mixing terminal values and dates

The argument with $X$ at both endpoints also gives an
unnormalized comparison for arbitrary moving intervals
of the terminal correction. Equivalently use the grid
of small limiting masses and atomlessness in ML (15).
At a central date the retained pairs in ML §§4–5 have
$d\asymp\log X$. The discarded mass is controlled by ML (7)
and its scalar estimates, valid for small fixed powers of
$X$. Hence the bounded-test argument in CF §8.1 works in
the stated larger range, after choosing the common exponent
sufficiently small. Subtraction gives the octave version.

For the weighted test at $s=2d$, [Local descent](local-descent.md),
LD (9) already permits exponential odd classes and bounds
the discarded large terminal values. For a fixed terminal
$a$ the finite test retains exactly the true first minimum
with no earlier failure, or is eventually empty, as in
LD §4. Apply §5.1 with the bounded continuous weight
$1/v(x)$, $v(x)=x/(aY)$, by terminal interval approximation.
The event of zero earlier failures can be tested at the
integer count with cutoff $1/2$. This proves CD (20) and
the claimed conditional laws. The sparse test still uses
the sandwich by the path maximum in LD §5. Outside the
critical band LD already supplies the upper and lower
regimes, and the upper-regime conditional noise statement
follows by discarding a vanishing fraction on each pair.

## 6. A finite candidate with a possibly very large terminal value

For a positive integer $L$ write
$$
  h(v)=\inf\{i\ge1:T^i v<v\},\qquad
             r_L(x)=\min\{i\ge0:h(T^i x)>L\}.
$$
Use $\inf\varnothing=\infty$. Let $n=\log_2 X$,
$m=\lfloor n/8\rfloor$, $s=r_L(x)$, $a=T^s x$, and put
$$
        \mathcal D(x)=(s,u_s,h(a),a\mathbf1_{\{s\ge m\}}).
$$
These data exist by the first occurrence of the global minimum.
They include the result of every further no-drop test at
the candidate, even whether it is the true minimum.

Suppose
$L\le C_0'\log n$ and $np_L\le C_2'$ for fixed constants.
For every $A>0$, some $\kappa_A>0$ depending only on
$A,C_0'$ gives, for odd $Q\le X^{\kappa_A}$,
$$
 \sum_{\mathbf v}
 \left|\frac QX\#\{x\le X:x\equiv b\bmod Q,\
                               \mathcal D(x)=\mathbf v\}
       -\frac1X\#\{x\le X:\mathcal D(x)=\mathbf v\}\right|
                               \ll_{A,C_0',C_2'} n^{-A}.
 \tag{10}
$$
All sums over starts here use positive integers. There is
no upper bound on the date. From $s=m$ on, the comparison
retains the individual integer candidate, even on the false
part. At $s=0$ that candidate would reveal the starting
class itself, so such a total variation statement through
all dates with the full candidate would in general be false.

For $x>X^{1/2}$ every value
up to $m$ exceeds $3^L$ for large $X$. The other starts
cost $O(X^{-1/2}+Q/X)$. Hence for $i<m$ the test
$h(T^i x)>L$ is equivalent to $E_i$ by the short comparison
[Terminal cap](terminal-cap.md), TC (14), including windows
ending beyond $m$. On the part $r_L\ge m$ use the product
ruling out the $E_i$ for $i\le m-L$ and check the remaining
$i<m$ by the last $L$ bits and $y$. If the checks pass, the
clocks and candidate are
$$
           (m+r_L(y),\,r+u_{r_L(y)}(y),\,T^{r_L(y)}y).
$$
Applying (2) and summing over this deterministic map gives
(10) on that part, since a map or a restriction of the
observed data cannot increase the sum of absolute differences.

On $r_L<m$ the earliest successful $E_i$ is determined by
the first $m+L$ bits. Put $D_0=\lfloor n/8\rfloor$. At every
$i<m$ the current value is at least $X^{3/8}>3^{D_0}$ on
the retained starts. The first $m+D_0$ bits therefore
determine also $h(a)$ unless $h(a)>D_0$. The parity
bijection and oddness of $Q$ compare these bits with
independent fair bits at total error $O(2^{m+D_0}Q/X)$.
The fair probability of any barrier of length $D_0$ starting
before $m$ is at most $m p_{D_0}$, exponentially small by
the binomial bound. This proves (10) also on the early part.

### 6.1. Consequences for the date and cap laws

In [Descent dates](descent-dates.md), DD, all conclusions
hold for odd $Q\le X^{\kappa_*}$ with one fixed sufficiently
small $\kappa_*>0$. Indeed apply (10) with $A=4$ and use the
statements of DD for $Q=1$. For $s<m$ the candidate exceeds
$\exp(n^{1/8})$ and is false outside exponentially small
mass by the last paragraph. Thus no individual value is
required there. The true profile with the actual minimum
and the high and false parts with both clocks are transferred
with room in their errors, uniformly also in the additional
no-drop horizon. For the extra input cutoff $x\le zX$ with
fixed $0<z\le1$ use (10) there after decreasing $\kappa_*$
once. The threshold $\exp(n^{1/8})$ is kept unchanged as
in DD §7. The height limits use the same deterministic
affine relation as there.

Likewise TC (3)–(5) hold for $Q\le e^{\kappa_* d}$ odd.
For fixed $G>0$ their inputs have
$$
              R^d/2 < x\le R^{(G+1)d},\qquad R=4/3
$$
for large $d$, by TC §2 and LD §3. For each initial range
with upper endpoint $X$ between those bounds use the
argument of (10) with **the same**
$m=\lfloor\lambda d/8\rfloor$ for all $X$. We have
$m\le(\log_2 X)/3$, $mp_L=O(1)$ and only need $s=2d>m$.
Thus at these clocks, even retaining any terminal set and
the extra no-drop test, the difference between the count
times $Q$ and the unrestricted count is $O(X d^{-4})$.
The constants for (2) work simultaneously at all the upper
endpoints. Partial summation for the weights $1/x$ costs
at most another factor $O_G(d)$ after division by $X$,
and TC (2) has an additional $O(\sqrt d)$ normalization.
The total comparison error is $O_G(d^{-5/2})$. This
transfers the asserted limits from $Q=1$.

## 7. Sources and limitations

For the pair phase method see [T. Tao, *Almost all orbits
of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12, §7.
The nonnegative estimate (5) in this note uses the proof in
[MM](mixed-moduli.md), with the antecedents discussed there,
including the research manuscripts
[rStation 37](https://rstation.ai/problems/collatz/papers/37),
[48](https://rstation.ai/problems/collatz/papers/48) and
[51](https://rstation.ai/problems/collatz/papers/51).
The applications use the unrestricted paper proofs in
[CF](cut-fluctuations.md), [CD](critical-descent.md),
[LD](local-descent.md), [TC](terminal-cap.md) and
[DD](descent-dates.md), together with the scalar and tightness
results in [ML](minimum-local-time.md), [WC](window-comparison.md)
and [LT](local-time.md).

Polynomial accuracy in (2) concerns removal of the odd
modulus. It does not give such a rate in the underlying
weak limits. No uniform comparison for arbitrary properties
of the entire prefix is claimed, and no classification of
exceptional Collatz orbits is assumed or proved.
