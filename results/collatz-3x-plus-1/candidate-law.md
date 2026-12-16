# The integer selected by the first failed Collatz descent test

## 1. An approximation retaining every terminal integer

Use the shortcut $T(2v)=v$, $T(2v+1)=3v+2$ and put
$$
 \begin{split}
  y_i&=T^i x,\quad B_i=y_i\bmod 2,\quad u_i=\sum_{j<i}B_j,\quad
       S_i=2u_i-i,\quad V_i=\nu u_i-i,\qquad \nu=\log_2 3,\\
  h(v)&=\inf\{k\ge1:T^k v<v\},\qquad
    r_L(x)=\min\{i\ge0:h(y_i)>L\}.
 \end{split}
$$
Use $\inf\varnothing=\infty$. A first global minimum exists
and qualifies for the finite test, so $r_L$ is defined on every
positive start. On independent fair bits let
$$
    \tau=\min\{i\ge1:V_i<0\},\quad
    \mu=\mathbb E\tau,\quad p_L=\Pr(\tau>L),\qquad
                    \omega=p_L/\mu .
$$
Set $q_*=1/\nu$, $I=q_*\log(2q_*)+(1-q_*)\log(2(1-q_*))$
and $l_d=(\log d-\tfrac32\log\log d)/I$. Unsubscripted
logarithms are natural.

Take $s\to\infty$, $|s-2d|\le C\sqrt s$ and $L=l_d+O(1)$
an integer. In particular $p_L\asymp1/s$ by
[Critical descent](critical-descent.md), CD (9). Write
$$
           \Lambda=2^s3^{-d},\qquad
           b_{s,d}=2^{-s}\binom{s}{d}.
$$
For fixed $0<\delta<1$ and $c,G>0$, take
$$
        \exp(c s^\delta)\le Y\le\exp(Gs),\qquad
                    \mathcal I=[Y,2Y)\cap\mathbb N .
$$
At every $a\in\mathcal I$ count
$$
        N(a)=\#\{x\ge1:x\equiv b\bmod Q,\quad
                   r_L(x)=s,\quad u_s=d,\quad y_s=a\}.
 \tag{1}
$$
All these starts satisfy $x\le 2Y\Lambda$. The symbol
$\mathcal B_L(a)$ means the first $L$ bits of $a$ have
$V_i>0$ through $L$. It depends only on $a\bmod 2^L$
and holds on a proportion $p_L$ of the residues.

To define the other factor in the answer take independent
$\Pr(g_i=j)=2^{-j}$, $j\ge1$, and put
$$
 U_i=\sum_{j=1}^i g_j,\quad W_i=3^i2^{-U_i},\quad
 \beta_i=\tfrac13\sum_{j=1}^i W_j,\quad
 \sigma_k(a)=3^k\Pr\big(\beta_k\equiv a\bmod3^k,\
                               W_i<1\ (1\le i\le k)\big).
 \tag{2}
$$
Fractions use the inverse of two. These are explicit functions
of $k$ ternary digits. Write
$$
 \begin{aligned}
    m_Y(a)&=\frac{\mu e^{s\omega}}{p_L}
                            \frac{Q\,N(a)}{Y\Lambda b_{s,d}},\\
    \pi_{Y,k}(a)&=\frac{\mu}{Y p_L}
                      \mathbf1_{\mathcal B_L(a)}\sigma_k(a).
 \end{aligned}
 \tag{3}
$$

**Theorem 1.** Fix $0<\eta<\min(\delta,1/4)$ and take
$k=\lfloor s^\eta\rfloor$. There is a $\kappa>0$ such
that uniformly over odd $Q\le e^{\kappa s}$, classes $b$,
and **all** subsets $E\subseteq\mathcal I$,
$$
         \sum_{a\in E}|m_Y(a)-\pi_{Y,k}(a)|
            \le o(1)\pi_{Y,k}(E)+O(k/s).
 \tag{4}
$$
Here $\pi_{Y,k}(E)=\sum_{a\in E}\pi_{Y,k}(a)$, and the
$o(1)$ is uniform in $E$. The small additive term means
the comparison still has error $o(s^{-1/2})$ on sets with
$\pi_{Y,k}(E)=O(s^{-1/2})$. In particular
$$
       \sum_{a\in\mathcal I}N(a)
          \sim \frac{Y\Lambda}{Q} b_{s,d}\,\omega e^{-s\omega}.
 \tag{5}
$$
The distribution of the selected integer, conditional on
(1) with $a\in\mathcal I$, has sum of absolute errors $o(1)$
from $\pi_{Y,k}$. In this last assertion one can use **any**
$k\to\infty$ with $3^k2^L=o(Y)$.

The limit of the $\sigma_k$ is a nonconstant density on
the 3-adic integers of integral $1/\mu$. In §5 this gives
a sharp assertion for the bits of the trajectory **after**
the candidate. On $Y=2^b$ with $b$ an integer, the next
$t$ parities, $L\le t\le b$, have asymptotically the law
of fair bits conditioned on $\mathcal B_L$ in total
variation if and only if $b-t\to\infty$. Here and in §5
we relabel the starting residue to avoid conflict with the
binary length $b$.

The result concerns an aggregate over the high terminals
in (1). No relative estimate at every single $a$ is claimed.
[Terminal cap](terminal-cap.md), TC, and
[Descent dates](descent-dates.md), DD, give aggregated
counts. The new issues in (4) are to retain the individual
integers, to control the early part of the reverse word,
and to avoid an additive $o(1)$ on a rare terminal event.

## 2. The binary word and its spatial projections

Use a uniform reference string of length $s$ containing
$d$ ones, with probability $\mathbb P_*$ and expectation
$\mathbb E_*$. In reverse order the string is
$$
         0^{g_1-1}1\,\cdots\,0^{g_d-1}1\,0^{g_{d+1}-1}
$$
under the law in (2) conditional on $U_{d+1}=s+1$.
This is [Window comparison](window-comparison.md), WC (3).
For this string put
$$
 \begin{split}
  \mathcal R&=\{V_s<V_i\text{ for all }i<s\}
             =\{W_i<1\ (1\le i\le d)\},\\
  E_i&=\{V_{i+j}>V_i\ (1\le j\le L)\},\qquad 0\le i\le s-L,\\
  \mathcal G&=\mathcal R\cap\bigcap_{i=0}^{s-L} E_i^c .
 \end{split}
 \tag{6}
$$
The equality in the first line uses the fact that a reverse
suffix multiplier can increase only on reading a one.
For a given $a\in\mathcal I$, the counted words are precisely
those satisfying $\mathcal B_L(a)$, $\mathcal G$ and
$$
               \beta_d\equiv a-3^d2^{-s}b\pmod{3^d Q}.
 \tag{7}
$$
Indeed the candidate is a strict record by
[Local descent](local-descent.md), LD §2. Every earlier
position has a strict drop within the lesser of $L$ and its
distance to $s$. For positions less than $L$ from $s$ use
the terminal record itself. Since $a>3^L$, the short
comparison TC (14) converts the drops and the terminal test
to (6) and $\mathcal B_L$. Conversely a word with (7)
gives the integral start
$$
                         x=\Lambda(a-\beta_d).
 \tag{8}
$$
The event $\mathcal G$ gives a strict multiplier drop
from every earlier position within the same shorter horizon.
Backward induction from $a$ gives the actual drops and
all earlier values larger than $a$, by the proof of TC §3.
Here the affine numerator of the correction over $j$ steps
is less than $3^j\le a$ for $j\le L$. The argument needs
no equality $s=2d$. In particular $0\le\beta_d\le d/3$
on (6) with the strict record, and each input determines
one word.

We give a projection estimate which also permits observations
for use in [Stopped local time](stopped-local-time.md).
For a weight $F$ on the bits let $N(a;F)$ be (1) with
that weight. One may take $F=1$ throughout for Theorem 1.
For the more general estimate allow either or both of the
following types of factors.

* A product of first-type weights in
  [Prefix projection](prefix-projection.md), PP §1, with
  length $s$ in place of $m$, fixed $\alpha>0$ and window
  radius $O(\log s)$.
* An arbitrary function of modulus at most one of the
  integer heights $S_i$ and the bits within $C_0\log s$
  of each of at most $r$ fixed positions, with $C_0,r$
  fixed.

Take a small fixed $\zeta>0$ as in TC §3.1, put
$q_m=m+\lfloor\zeta m\rfloor$ and $q=q_k$. For every
fixed $D_1>0$, allowing a sufficiently small exponent
$\kappa>0$ in the modulus depending on the fixed bounds,
$$
 \sum_{a\in\mathcal I}\left|
 \frac{Q\,N(a;F)}{Y\Lambda b_{s,d}}-
 \frac{\mathbf1_{\mathcal B_L(a)}}Y\,3^q
       \mathbb E_*[
        \mathbf1_{\{\beta_q\equiv a\bmod3^q\}}
                                \mathbf1_{\mathcal G} F]\right|
                          \ll_{D_1}s^{-D_1}.
 \tag{9}
$$
The exponent is independent of the constant in the small
factor bound $|w_i-1|\le C_1s^{-\alpha}$ of PP. Importantly
the error is summed in absolute value **before** testing
the values of $a$.

### 2.1. A preliminary cutoff at a larger depth

Write $\sigma_0=1-\nu/2$, $c_2=\sigma_0/2$ and take
$0<\zeta<c_2/(16(\nu+c_2))$. Put $m_*=\lfloor(1-2\zeta)d\rfloor$.
For a starting depth $m_0$ write $i_0=\lfloor m_0/2\rfloor$ and
$$
 \mathcal P_m(m_0)=
  \{W_i<1\ (1\le i<i_0),\
                  W_i\le 2^{-c_2 i}\ (i_0\le i\le m)\},
                     \qquad m_0\le m\le m_* .
 \tag{10}
$$
At $m=m_*$ this implies $\mathcal R$, since the largest
factor per remaining letter is $3/2$. We use in turn
$$
           m_0=m_{\rm big}
             =\lfloor\min(\log_2 Y,d)/16\rfloor,\qquad m_0=k .
$$
For large $s$ we have $k<m_{\rm big}$.

For the first choice the loss of actual paths on imposing
$\mathcal P_{m_*}(m_{\rm big})$ is smaller than every
inverse power of $s$ in the normalization of (9).
Here are the precise uses of the record argument of TC.
Set $X_0=2Y\Lambda$. We have $\log X_0\asymp_G s$.
With fixed $0<\delta_0<(2-\nu)/2$ and a sufficiently
small fixed tolerance, test TC (6), (7) at the earlier
strict records. If any fails, the first such value $v$
is at least $Y$. For $v>X_0^{\epsilon_1}$ with $\epsilon_1$
sufficiently small, [Record cuts](record-cuts.md), RC §4.1,
and TC (8) bound the total without congruence by
$O(X_0^{1-c_3})$ for some $c_3>0$. The error stays
exponentially small on multiplying by $Q/X_0$ for
$\kappa$ sufficiently small.

At smaller failing marks, apply the initial parity cut and
the fixed-clock estimate of
[Exact dates, paths and local times](minimum-local-time.md),
ML §2, as in TC §2. In detail, outside another power saving
in $X_0$ the first $\lfloor(\log_2 X_0)/8\rfloor$ shortcuts
precede the mark and include $\gg\log X_0$ odd inputs.
The two clocks $s',d'$ to the mark are fixed by $v,s,d,L$
by TC (9). On choosing $\epsilon_1$ small, ML (11) and
summation over initial halvings give
$$
       Q\,\#\{\text{retained starts at }v\}
         \ll (1+\log v)^2\,2^{s'-\nu d'}/\sqrt s .
$$
TC (10) gives $2^{s'-\nu d'}\ll X_0/v$. By TC (8) the sum
over $v\ge Y$ costs $O(Y^{-c_4})$ after normalization by
$X_0/\sqrt s\asymp Y\Lambda b_{s,d}$. All these estimates
permit a sufficiently small fixed $\kappa$.

On the remaining words the stage argument of TC §3.1
applies to every suffix, since $\log_2 a\ll_G d$ and
$i_0\gg_G\log_2 a$ for $m_{\rm big}$. Thus a small enough
fixed tolerance gives (10) through $m_*$. This last
lower bound on $i_0$ would in general fail at $m_0=k$.
We will obtain the smaller cutoff by positivity after
averaging the terminal integer.

### 2.2. An estimate for the free letters of a lift

We record the weighted version of the one-step projection
needed below. At a new depth $l$ of a ternary lift let
$m$ be the current restriction depth in (10),
$N=l-m\gg_\zeta l$. Use $l=d$ also for the last comparison
adjoining $Q$. Thus $l\ge k$, $s^\eta\ll N\le s$. The
free group consists of letters $m+1,\ldots,l$. For a
fixed total $t\le C_5 N$ of this group, prescribed boundary
bits of length $O(\log s)$ and fixed starting height and
time, use the restrictions in $F$ internal to this group
and all the factors $1-\mathbf1_{E_i}$ internal to it.
At the finitely many given positions one may also fix
bits and heights. For every $B>0$ the sum of absolute
spatial mass differences at this total between
$$
              3^N\ \text{and }3^{N-1},
                 \qquad\text{or}\qquad 3^N Q\ \text{and }3^N
 \tag{11}
$$
is $O_B(N^{-B})$. In the second case $l=d$ and
$\log Q\le c_B N$ with sufficiently small $c_B$. Spatial
masses here are for the offset of the free group alone,
using the independent geometric law and the specified
weights, with the lower density lifted as in PP (6).

To check this apply PP §3 to $N$ letters of specified total
$t$ with no extra initial zeros. Split at $\lfloor0.9N\rfloor$
letters, discarding a total below $1.7N$ there or an offset
above a sufficiently high polynomial as in PP §3. The
prefix density is polynomially bounded. At the inner
split, $O(\log s)=O_\eta(\log N)$ boundary bits and
the totals determine every factor crossing that split.
The remaining character estimate is PP (3), applied with
a length parameter equal to a sufficiently large constant
times $N$, so the total $t$ is covered. The assumptions
on the weights hold since $L=O(\log s)$, $s p_L=O(1)$,
$N\gg s^\eta$ and $s^{-\alpha}\le N^{-\alpha}$.
A specified height at one of the fixed positions also
fits PP (3). Conditional on the pair sums and the splits
except those of sum three, that height depends on at most
one free choice. Thus the prescribed heights and bits
again give a subcube or an empty set in that proof.
For the first comparison in (11) the characters removed
have order exactly $3^N$, permitted in PP (3) after the
inner split. The second comparison is precisely the
mixed-order case. Parseval as in PP §3 and summation
over the polynomially many internal totals and boundary
labels prove (11). Prescribing the whole bounded collection
of observed heights and bits before summing their test
costs at most another fixed power of $s$, which can
also be absorbed into the requested power of $N$.

### 2.3. Transferring the weights and removing the restrictions

For either $m_0$ use the procedure in TC §4.1. Start with
$\mathcal P_{m_0}(m_0)$ at depth $q_{m_0}$, lift from
$q_m$ to $q_{m+1}$ one digit at a time keeping the old
restriction, then impose $\mathcal P_{m+1}(m_0)$. At the
end lift to $d$ with $\mathcal P_{m_*}(m_0)$ fixed and
adjoin $Q$. Use throughout the weight
$$
                F\,\prod_{0\le i\le s-L}(1-\mathbf1_{E_i}).
$$
The global record condition is automatic at the last
restriction. At a lift to depth $l$, split after $m$ letters.
For the first $m$ letters,
$$
     \beta_m\le d,\qquad Q'3^{l-m}W_m\le1,
$$
where $Q'=1$ except for $Q'=Q$ at the last comparison.
These are TC (20), valid since $l\le(1+\zeta)(m+1)$
or $m=m_*$ and $\kappa$ is sufficiently small.
The transfer at a given prefix total thus has coefficient
at most $d+1$ by the distinct inverse arguments in WC §3.2.

For clarity, at fixed prefix and free totals the later
letters have a prescribed remaining total. The time and
integer height at the two ends of the free group are
determined. Exposing $O(\log s)$ boundary bits on this
group makes the factors across its boundaries functions
of the outside strings and these labels. The internal
factors of the free group then depend only on the indicated
totals, the labels and the fixed external parameters, so
the sum of absolute differences in (11) applies before
summing over the distinct inverse arguments. The outside
weights have modulus at most one. There are $O(s^2)$
choices of the two totals, polynomially many edge labels,
and the conditioning cost for $U_{d+1}=s+1$ is $O_C(\sqrt s)$.
For $t>C_5N$ use the unconditioned geometric tail before
transfer, paying at most $O_C(\sqrt s)\,3^l Q'$ times
that tail. Taking $C_5$ sufficiently large gives an
exponential saving in $N$. This proves arbitrary power
accuracy through all the lifts by choosing $B$ sufficiently
large in (11).

The cost of imposing (10) at one new letter is bounded
without any weights. At $i=m+1$ use $e=\lfloor(1-\zeta)i\rfloor$
as in TC §4.1. We have $e\ge i_0$ for large $s$.
The preceding bound on $U_e$ forces a failure at $i$ to
have $U_i-U_e<(\nu+c_2)(i-e)$. The probability on this
free tail is exponentially small in $i$. The transfer
coefficient at $e$ is at most $d+1$, since
$3^{q_i-e}W_e\le1$ by the choice of $\zeta$. The
polynomial costs of the totals and conditioning leave a
summable exponential error. This argument starts at
$i>m_0\ge k$, so all the restriction costs combined
are smaller than every inverse power of $s$.

At the initial depth $l_0=q_{m_0}$, use the Chinese
remainder theorem. Uniformly in the word,
$$
 \frac{3^{l_0}}Y\sum_{\substack{a\in\mathcal I,\
                   \mathcal B_L(a)\\a\equiv\beta_{l_0}\bmod 3^{l_0}}}1
            =p_L+O(3^{l_0}2^L/Y).
 \tag{12}
$$
The error is exponentially small in $s^\delta$ for both
choices of $m_0$. The symmetric difference of the initial
restriction with $\mathcal R$ requires a lower deviation
of $U_i$ at some $i\ge i_0$, with reference probability
$O(\sqrt s\,e^{-c_6 i_0})$ by geometric tails. Thus the
replacement by $\mathcal R$ costs less than any prescribed
inverse power in **summed absolute error** by (12). This
step uses the positive bound on the absolute value of the
discarded integrand.

Consequently (9), with $q=q_{m_0}$, holds for either
choice of $m_0$ when the actual paths on the left are
restricted by $\mathcal P_{m_*}(m_0)$. At each start the
normalization is exact since $3^d/\binom{s}{d}$ equals
$1/(\Lambda b_{s,d})$. For $F=1$, summing over $a$
and applying (12) once more, the two restricted masses
both equal
$$
                      p_L\,\mathbb P_*(\mathcal G)
                                 +O_{D_1}(s^{-D_1}).
$$
The restriction with $k$ is stronger than the one with
$m_{\rm big}$. Their actual measures are positive and
nested. By §2.1 this proves that the loss on imposing
the smaller initial depth $k$ is also $O_{D_1}(s^{-D_1})$.
Since $|F|\le1$, we can now drop this restriction in the
weighted estimate. This proves (9).

## 3. The reference word at the shorter depth

Use (9) with $F=1$, $D_1=4$. Let
$\mathcal R_q=\{W_i<1,\ 1\le i\le q\}$. Replacing
$\mathcal R$ by $\mathcal R_q$ in the reference expression
costs $O(\sqrt s\,e^{-c_7 q})$ in reference probability,
since a failure at $i>q$ requires $U_i\le\nu i$.
Discard also $U_q>3q$ with the same kind of bound.
These probability errors pass to (3) without a power
loss by (12) at $q$, since (12) supplies a factor $p_L$
up to a negligible error.

On the retained words keep the tests $E_i^c$ only when
all their bits are among the first $s-U_q$ in forward
time. The loss in reference probability is $O(q/s)$.
Indeed any omitted successful $E_i$ starts in the last
$3q+L$ positions, and any one prescribed window of $L$
bits has probability $O_C(p_L)$ by the complementary
binomial bound. Again (12) controls the summed absolute
error, including on any subset of terminals. Since
$L=O(\log s)$ and $q\asymp k$, the cost in (3) is $O(k/s)$.

Given the first $q$ reverse letters with $U_q=u\le3q$,
the remaining forward string is a uniform bridge of length
$s-u$ with $d-q$ ones. Its probability of no $E_i$ entirely
inside it is
$$
                         e^{-s\omega}+o(1)
 \tag{13}
$$
uniformly in these letters. Indeed $u\le3q=o(\sqrt s)$,
so the shifted clocks are central in the same bounded
range up to a fixed enlargement. Apply the reference
limit CD §4 to the total number of successes. The empty
event has probability $e^{-(s-u)\omega}+o(1)$, with
uniformity by subsequences, and $u\omega=o(1)$.
This step concerns only the remaining bridge, without
any terminal record condition on it.

The likelihood of the given $q$ letters under the original
bridge, relative to their independent mass, is
$$
       \frac{\Pr(U_{d+1-q}=s+1-u)}
            {\Pr(U_{d+1}=s+1)}=1+o(1)
 \tag{14}
$$
uniformly for $u\le3q$, by the central geometric local
limit [Local clocks](local-clocks.md), LC (6).
Multiplying these two uniform estimates by the **positive**
weights on each terminal gives a relative $o(1)$ error
against $\pi_{Y,q}$, since $s\omega$ stays bounded. The
omitted independent tail $U_q>3q$ costs exponentially
little by (12). This proves (4) with $q$ in place of $k$.

## 4. The ternary density

Give $\mathbb Z_3$ Haar probability measure and lift all
functions on ternary residues by reduction. There is a
nonnegative function $\sigma$ such that for every $A>0$
$$
       \|\sigma_k-\sigma\|_{L^1(\mathbb Z_3)}\ll_A k^{-A},
                \qquad
       \int\sigma=1/\mu,\qquad
       \sigma=0\quad\text{on }3\mathbb Z_3\ \text{a.e.}
 \tag{15}
$$
We give the proof to specify the meaning of this density.
In comparing $\sigma_{j+1}$ with $\sigma_j$, restrict the
record test to the first $e=\lfloor j/2\rfloor$ letters
in both. The $L^1$ errors are exponentially small by the
lower tails of $U_i$ for $i>e$. For the remaining law
condition on the first $e$ letters. The translation by
$\beta_e$ and multiplication by $3^e2^{-U_e}$ carry
the distribution of the remaining offset bijectively
to a coset in the larger ternary group. This commutes
with reduction to depth $j$ and preserves the sum of
absolute errors. Apply the one-digit marginal projection
of LC (J) on $j+1-e$ letters. This costs $O_B(j^{-B})$
for arbitrary $B$ before averaging over the first $e$
letters. Summing the differences proves the convergence
and rate.

Every $\sigma_k$ vanishes on multiples of three because
$\beta_1$ is a unit and all subsequent terms vanish
modulo three. Its integral is the probability that
$W_i<1$ for $i\le k$. Generate the letters by fair bits
through the $k$th one. Between two ones the multiplier
only decreases, so this probability tends to the chance
that $V_j<0$ at every positive step of the infinite fair
walk. It equals $1/\mu$ by TC (21). This proves (15) and
in particular nonconstancy. The missed mass in this last
limit is also exponentially small in $k$ by the same
geometric tails.

For any function $f$ on ternary residues at depth $h$,
$$
 \frac1{Y p_L}\sum_{a\in\mathcal I}
       \mathbf1_{\mathcal B_L(a)}|f(a)|
       \le (1+3^h2^L/Y)\|f\|_1 .
 \tag{16}
$$
Each ternary residue has the required number of
representatives up to one for each of the $2^L p_L$
allowed binary residues. There is also the corresponding
lower bound, with a minus sign in the factor. Taking
$h=q$ and $f=\sigma_q-\sigma_k$ proves (4) as stated
by (15), with the negligible change absorbed in $O(k/s)$.
Taking $f=\sigma_k$ gives $\sum_a\pi_{Y,k}(a)=1+o(1)$,
so (5) follows. For any other depth $k'\to\infty$ with
$3^{k'}2^L=o(Y)$ use (16) at the larger depth with
$f=\sigma_{k'}-\sigma_k$. This proves the last assertion
of Theorem 1. At no point is evaluation of the limiting
$L^1$ function at a specified ordinary integer required.

## 5. How much of the following trajectory is random?

Take $Y=2^b$ with $b$ an integer tending to infinity.
Choose the start uniformly from the union in (1) over
$\mathcal I$, under the same odd starting class. Only in
this section $b$ denotes a bit length. Let $\Delta_t$ be
the total variation distance of the first $t$ parity bits
starting **at** the selected $a$ from $t$ independent fair
bits conditioned to pass $\mathcal B_L$, for $L\le t\le b$.

**Theorem 2.** We have
$$
                    \Delta_t\to0
                         \quad\Longleftrightarrow\quad b-t\to\infty .
 \tag{17}
$$
More precisely, for fixed $h=b-t\ge0$, on every subsequence
where $2^t\to\theta$ in $\mathbb Z_3^\times$,
$$
 \Delta_t\longrightarrow
   \frac12\int_{\mathbb Z_3}
        \left|\frac{\mu}{2^h}
               \sum_{j=0}^{2^h-1}\sigma(z+\theta j)-1\right|\,dz
                   \ \ge\ 2^{-h-2}.
 \tag{18}
$$
The prefixes of a trajectory correspond bijectively to
residues $a\bmod2^t$. In the comparison law each residue
$\rho$ satisfying $\mathcal B_L$ has mass $1/(2^t p_L)$.

If $h=b-t\to\infty$ take a ternary depth $k'\to\infty$
with $3^{k'}=o(2^h)$. This also gives $3^{k'}2^L=o(Y)$.
For every $\rho$, the integers
$$
                     a=2^b+\rho+2^t j,\qquad 0\le j<2^h,
 \tag{19}
$$
run through full ternary periods with at most one incomplete
period. By nonnegativity their average of $\sigma_{k'}$ is
$(1+O(3^{k'}/2^h))\int\sigma_{k'}$. Thus the residue
masses of $\pi_{Y,k'}$ agree with the comparison law in
total variation up to $o(1)$ by (15). Theorem 1 proves
the sufficient condition.

For fixed $h$ first replace the distribution of $a$ by
$\pi_{Y,j_0}$ for a **fixed** large depth $j_0$. The
sum of absolute errors has limsup $O_A(j_0^{-A})$ by
(4), (15), (16), after also using (5). On the allowed
residues the ratio to the comparison mass is now exactly
$$
                  \frac{\mu}{2^h}\sum_{j=0}^{2^h-1}
                           \sigma_{j_0}(2^b+\rho+2^t j).
$$
Under the comparison measure, $2^b+\rho$ is asymptotically
uniform modulo $3^{j_0}$ by the Chinese remainder theorem,
since $2^{t-L}\to\infty$. On the indicated subsequence
$2^t\equiv\theta\bmod3^{j_0}$ eventually. Take the mean
absolute discrepancy from one, divide by two and then
send $j_0\to\infty$ using (15) and invariance of Haar
measure under translation. This proves the limit in (18).

For the lower bound test the difference of densities in
(18) against $\exp(2\pi i z/3)$, using the reduction of
$z$ modulo three. Under $\mu\sigma(z)\,dz$ the real part
of this character has expectation $-1/2$, since its law
is supported on units. The average over the $2^h$ shifts
has multiplier of modulus $2^{-h}$, as the direction is
a unit and $2^h$ is not divisible by three. Hence the
$L^1$ norm of the difference is at least $2^{-h-1}$.
If $h$ fails to tend to infinity one may first take a
constant-$h$ subsequence and then a convergent subsequence
of the units $2^t$. The lower bound proves necessity.
For $t<L$ the corresponding comparison with the marginal
of the conditioned fair law follows by projecting at $L$.

## 6. Sources and limitations

The analytic inputs on the integer paths are
[TC](terminal-cap.md), [RC](record-cuts.md), [ML](minimum-local-time.md),
[WC](window-comparison.md), [PP](prefix-projection.md),
[LC](local-clocks.md) and [CD](critical-descent.md).
The unconditioned ternary projection has its published
antecedent in [T. Tao, *Almost all orbits of the Collatz
map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12, Proposition
1.14 in [arXiv v7](https://arxiv.org/abs/1909.03562v7).
For a comparison of unweighted endpoint laws after
a specified time see also
[Integer clocks](integer-clocks.md), IC §10.2.

These are distributional paper arguments. The parity
condition in (17) is essential because the selection itself
imposes the barrier. The obstruction in (18) already uses
the simplest ternary digit. No conclusion about the fate
of every positive trajectory follows from the theorem.
