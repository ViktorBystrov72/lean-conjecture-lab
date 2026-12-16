# Moments of visits and exact cuts at fixed Collatz clocks

## 1. Statement

Write $T(2k)=k$, $T(2k+1)=3k+2$. At the first global minimum
$a=m(x)$ of the orbit let $s$ be the number of shortcuts,
$d$ the number of odd inputs and $j_c=s+(c-2)d$, $c=2,3$.
Use $u_i$ for the odd count before time $i$,
$S_i=2u_i-i$, $Z_i=T^ix-x3^{u_i}2^{-i}$. Put
$$
  D_x^*=\max_{i\le s}|S_i|,\qquad
  C_x^*=\max_{h\in\mathbb Z}\#\{0\le i<s:S_i=h\},
 \qquad
  M_x=\#\{0\le i<s:S_i=0,\ Z_i<1\}.
$$
The last count tests exact intermediate positions as in
[Local time and exact cuts](local-time.md), LT. Set
$$
       \nu=\log_2 3,\qquad \lambda=2-\nu,\qquad L=c-\lambda.
$$

Consider one of the following distributions, with equal weights.

* **A pair.** Fix $a$ with $m(a)=a$ and $3\nmid a$. Take the
  pair $s,d$ with $|s-2d|\le C\sqrt d$, $d\to\infty$, among
  first minima at $a$. One can also impose any interval of $Z_s$
  retaining a fixed positive fraction. This includes the full
  layer $\mathcal D_d(b)$ of [Full clock law](full-clock-law.md)
  at $a=1,s=2d$.
* **A date.** For $x\le X$ fix $j_c=j$ with
  $|j-cn/\lambda|\le C\sqrt n$, $n=\log_2 X\to\infty$.
  Use all minima together or any restriction retaining a fixed
  positive fraction, for instance a fixed possible unit minimum.

In either case allow a starting class $b\bmod Q$ with $Q$ odd,
$\log Q=o(d)$ or $o(n)$ respectively. Then for each fixed $p>0$,
$$
                \mathbb E\left[
                 \left(\frac{D_x^*+C_x^*}{\sqrt s}\right)^p
                          \right]\ll_p 1 .
 \tag{1}
$$
Constants can depend on the fixed parameters above. For one
specified moment the argument of §§2–4 allows $Q\le\exp(\kappa_p d)$
or $\exp(\kappa_p n)$ with a sufficiently small $\kappa_p>0$.
Section 6 gives a **single** positive exponent for all fixed
moments using a further comparison of the initial part of
the trajectory.

Consequently the joint path and local-time limits of
[Exact dates, paths and local times](minimum-local-time.md), ML,
on these pairs and dates hold also for continuous tests of
polynomial growth in the sup norms. Here use the full populations
or the fixed restrictions for which those weak limits were proved.
This also applies to the marked cumulative counts at zero divided
by $\sqrt s$. For example if the scaled end height
$(2d-s)/\sqrt s$ for a pair, or the date parameter $z_j$ of
ML (2) for a date, tends to $z$, then with $p_0=F(1)$ of LT (6),
for each $r>0$,
$$
 \lim \mathbb E(M_x/\sqrt s)^r
     =p_0^r\,r\int_0^\infty l^{r-1}e^{-l^2/2-|z|l}\,dl .
 \tag{2}
$$
In particular on $\mathcal D_d(b)$ the expectation of $M_x$
is asymptotic to $p_0\sqrt{\pi d}$ and the variance to
$p_0^2(4-\pi)d$. The same equivalents hold with both endpoints
included. These are moments of the actual integer samples.
The claim does not concern the smaller fluctuation scale of
[Cut fluctuations](cut-fluctuations.md).
The separate argument in [Fourth-root moments](fourth-root-moments.md)
handles the positive part at that scale, both signs under
additional controls, and a criterion for the remaining
negative part. For the largest prediction errors at zero
see [Large corrections](large-corrections.md).

Weak convergence of the paths or visits would allow large
contributions from rare starts. The main point here is to
obtain the moment bound before taking the limit. At a cut
before the minimum, the endpoint constraints bound the length
of the remaining path in terms of the discrepancy accumulated
up to the cut. This allows all later orbits from the cut values
to be left unspecified.

## 2. Weighted observation of an inverse block

Fix $0<\delta<\lambda/2$ as in [Record cuts](record-cuts.md),
RC. For an integer target $v\ge1$, possibly even, set
$L_v=1+\log_2 v$. Use independent positive inverse letters
$\Pr(g_i=l)=2^{-l}$ and
$$
 U_i=\sum_{j=1}^i g_j,\quad W_i=3^i2^{-U_i},\quad
 B_i=\tfrac13\sum_{j=1}^i W_j,\qquad
 P_m(v)=\{W_i\le\min(1,2v\,2^{-\delta i})\ (1\le i\le m)\}.
$$
For $D$ letters, total $t$ and a prescribed odd-start class
$b'\bmod Q$, define the positive measure on words by
$$
 \mathcal N(f)=\sqrt D\,3^D Q\,\mathbb E\left[
 f\,\mathbf1_{P_D(v)}
 \mathbf1_{\{U_D=t,\ B_D\equiv v-3^D2^{-t}b'\bmod 3^D Q\}}
 \right].
 \tag{3}
$$
When $t<D$ use the zero measure. The atom gives integrality,
and the odd source $(v-B_D)/W_D$ is in the indicated class.
As in ML (11), this measure on $f=1$ is $O(L_v^2)$ when
$D\ge C L_v$, $Q\le e^{\kappa D}$ odd. This uses the probability
$2^{-t}$ of each word at the specified total.

Fix a positive integer $p$ and $A>0$. There exist constants
$C_0,\eta,\kappa>0$ such that for
$B_*=\lceil C_0 L_v\rceil$, $D\ge4B_*$ and $Q\le e^{\kappa D}$
odd the following hold uniformly in the total and residue.

* If $I=(b_0,b_0+r]$ is a block of indices through $D$ with
  $b_0\ge B_*$, $1\le r\le\eta b_0$, put $U_I=\sum_{i\in I}g_i$.
  Every function of those letters with $0\le f\le(1+U_I)^p$
  satisfies
  $$
        \mathcal N(f)\ll_{p,A} L_v^2\mathbb E_{\rm iid} f
                                  + L_v b_0^{-A}.
   \tag{4}
  $$
* At the initial end,
  $$
                  \mathcal N((1+U_{B_*})^p)\ll_{p,A} L_v^{p+2}.
   \tag{5}
  $$

### 2.1. The delayed restrictions

Take a delay fraction $\tau$ sufficiently small in RC (2), (3)
with its $c_0=\delta$ in RC (6), and put $m(q)=\lfloor(1-\tau)q\rfloor$.
Choose $C_0$ large so the delayed density at depth $q\ge B_*$
obeys
$$
                 3^q\Pr(B_q\equiv v\bmod3^q,\ P_{m(q)}(v))
                               \ll L_v^2 .
 \tag{6}
$$
This is precisely the delayed upper estimate in the proof of
RC (3). At a single lift from $q-1$ to $q$ use the restrictions
through $m=m(q-1)$ and impose the next restrictions only
afterwards. At the final comparison $3^D\to3^D Q$ take $q=D$,
$m=m(D)$. By RC (2) and the choice of $\tau$ we have
$$
                    B_m\ll L_v,\qquad
                  Q'3^{q-m} W_m\le e^{-c_1 q}
$$
on the restricted prefixes. Here $Q'=1$ except at the final
comparison, where $Q'=Q$ and $\kappa$ is taken sufficiently small.
Indeed $W_m\le2^{-c m}$ for $m$ beyond a large multiple
of $L_v$, with some $0<c<\delta/2$ fixed, and
$\tau<c/(4(\nu+c))$ suffices. The offset bound follows by
summing the defining restrictions. In particular $q-m\gg q$,
and for $m\le e<q$ also
$$
                       B_e\ll L_v,\qquad Q'3^{q-e}W_e\le1
 \tag{7}
$$
since $B_e-B_m\le W_m(3/2)^{e-m}$ and $U_e\ge U_m$.

### 2.2. The cost of a lift with a polynomial weight

For (4) start at spatial depth
$q_0=\min(b_0,\lfloor D/2\rfloor)$ retaining the total $t$
throughout. In particular $b_0\le 3q$ at all subsequent depths
for large $D$. For (5) start at $q_0=2B_*$ and take
$I=[1,B_*]$. Use the one-window transfer in
[Window comparison](window-comparison.md), WC §3, with
these delayed restrictions. We give the bounds accounting for
the unbounded size of $f$.

At depth $q$ split the first $q$ letters after $e\ge m$.
If no letter from $I$ lies among the last $\lfloor\eta q\rfloor$
positions, take $e=q-\lfloor\eta q\rfloor$. Otherwise use
$e=m$ and disclose the final $\lceil4\eta q\rceil$ positions
of the free group. They include all of $I$ in that group
since $r\le\eta b_0\le3\eta q$. In (5) the first alternative
always holds. As $q-m\gg q$, WC §3.1 for a sufficiently large
fixed exponent $T$ gives a sum of $L^1$ differences
$O_T(q^{-T})$ over the observations of the free group and
its total. Choose $\eta$ small enough for the disclosure, then
$\kappa$ for the final conductor. The coefficient of the
transfer through the first $e$ letters is $O(L_v)$ at each
prefix total by (7), using exactly the spacing proof of
WC §3.2.

In place of the fixed conditioning factor of WC use the
normalization $\sqrt D$ in (3). The letters of $I$ strictly
after $q$ have number $O(q)$ and at most $D/4$ after choosing
$\eta$ small. For $q\le D/2$, after exposing those letters
there are at least $D/4$ more free letters after $q$,
so the remaining total costs at most $O(D^{-1/2})$ by
[Exact clocks](local-clocks.md) (6). For $q>D/2$ use the
trivial bound one, with $\sqrt D\ll\sqrt q$.
Thus at fixed first $q$ letters the expectation of the weight
over subsequent letters, with the required remaining total
and normalization $\sqrt D$, is bounded by
$$
                      C_p\sqrt q\,((1+U_q)^p+q^p).
 \tag{8}
$$
We used the elementary bound
$\mathbb E(1+U_j)^p\ll_p(1+j)^p$ for independent letters.

Discard $U_q>C_1 q$ at both depths of the comparison.
Before transfer the resulting error is at most
$$
 C_p\sqrt q\,3^q Q'\,
     \mathbb E[((1+U_q)^p+q^p)\mathbf1_{\{U_q>C_1 q\}}]
                    \ll e^{-c_2 q}
$$
for $C_1$ sufficiently large, using
$\mathbb E(4/3)^{U_q}=2^q$ and absorbing the polynomial by
a smaller exponential. On the remaining terms the bound in
(8) is $O_p(q^{p+1/2})$. The free-group total and prefix
total determine the cutoff and the remaining total required.
The retained letters of $I$, together with the prefix and the
later letters, determine $f$. Thus taking absolute values as
in WC (9) is valid even for an arbitrary such $f$. There are
$O(q)$ prefix totals. The whole transfer error is at most
$$
         O_{p,T}(L_v q^{p+3/2-T})+O(e^{-c_2 q}).
$$
Choose $T>A+p+5$. All additional restrictions only decrease
the desired weighted count. The lift errors through $D$ and
the final comparison with $Q$ sum to $O_{p,A}(L_v q_0^{-A})$.

### 2.3. The initial bound

For (4), the atom at $3^{q_0}$ and $P_{m(q_0)}(v)$ are
independent of the tested block before fixing the total.
After both parts are exposed at least $D/4$ letters are left,
so the total probability costs at most $O(D^{-1/2})$.
Equation (6) now gives $O(L_v^2\mathbb E_{\rm iid} f)$
in the normalization of (3). Since $q_0\gg b_0$, this proves
(4) after the one-sided lifts. In (5), use (6) with the
cutoff $U_{q_0}\le C_1 q_0$, where the weight is
$O_p(L_v^p)$. Its complement has exponentially small cost
as in §2.2. This proves (5).

## 3. Path bounds before a failing record

For a binary word write $D^*$ for the maximum absolute value
of its sign walk from zero, and $C^*$ for the maximum number
of visits to one level before the last endpoint. Across a
concatenation each of these quantities is at most the sum of
the corresponding quantities of the pieces. For $D^*$ this
is the triangle inequality. For $C^*$ each piece has its
levels translated by a fixed amount.

A block of $r$ inverse letters in reverse time is the string
$0^{g_1-1}1\cdots0^{g_r-1}1$ with indices relabeled on that
block. Under the independent law it is the fair walk stopped
at the $r$th one. For its reversal in forward time,
$$
          \mathbb E_{\rm iid}(D^*+C^*)^p\ll_p r^{p/2}
                           \qquad(r\ge1).
 \tag{9}
$$
Indeed for the reversed word the maximum absolute discrepancy
is bounded by twice the maximum in the original orientation,
and the maximum visit count changes by at most one through
the endpoint convention. Up to $3r$ bits use the maximal
sign inequality and LT (10) with exponent larger than $p$.
When $U_r>3r$, the bound by $2U_r$ and the exponential tail
of the sum give an exponentially small additional moment,
for example by Cauchy–Schwarz with its $2p$th moment.

In (3) split off $B_*$ initial letters, then take successive
blocks $(b_0,b_0+r]$ with $r=\lfloor\eta b_0\rfloor$, truncated
at $D$. Choose $C_0$ large enough for
$\lfloor\eta b_0\rfloor\ge\eta b_0/2$. The starting indices
increase geometrically. Use (4) with (9), rescaling by $2^p$
to fit its pointwise bound, and use (5) at the initial end.
By Minkowski for the finite measure $\mathcal N$, the resulting
$L^p$ norm is at most
$$
       C_p\left(L_v^{1+2/p}+
            L_v^{2/p}\sum_{\rm blocks} b_0^{1/2}\right)
                    \ll_p L_v^{1+2/p}\sqrt D ,
$$
taking for instance $A=2$. Consequently on the entire path
to $v$ from the odd source in (3),
$$
          \mathcal N\left(\left(1+
                         \frac{D^*+C^*}{\sqrt D}\right)^p\right)
                   \ll_p L_v^{p+2}.
 \tag{10}
$$

Now take the first strict record $v$ failing RC (8),
including 1 as a failure. The starting point is a record
and a global minimum fails, so such a record always exists.
Write $s',D$ for the shortcut and odd counts to $v$.
The deterministic conclusions of RC §2 and ML §2.1 give
$P_D(v)$ for the word after deleting the initial halvings, and
$$
              c_\delta v\,2^{s'-\nu D}\le x\le v\,2^{s'-\nu D}.
 \tag{11}
$$
Let $D_{\rm pre}^*,C_{\rm pre}^*$ be the two statistics on
the prefix ending at $v$, including initial halvings.
For $D\ge4B_*$ and $Q\le e^{\kappa D}$, at any fixed pair
$s',D$,
$$
 Q\sum_x\left(1+\frac{D_{\rm pre}^*+C_{\rm pre}^*}{\sqrt D}\right)^p
     \ll_p \frac{2^{s'-\nu D}}{\sqrt D}L_v^{p+2}.
 \tag{12}
$$
The sum uses starts in the specified class with this first
failure and pair, and may include any further restrictions.
At $l$ initial halvings use $t=s'-l$, $b'=2^{-l}b\bmod Q$
in (10). The two statistics gain together at most $2l$
by concatenation. The weights of the words in (3) give
the factor $2^{s'-\nu D}2^{-l}/\sqrt D$ after removing
the $Q$ normalization. Sum using the finite $p$th moment
of the geometric weights. Every path in the sum has been
included, and relaxing the record choice in (3) is harmless
by positivity.

## 4. The suffix and the sum over records

Let $\mathcal V$ be the set of failing values. For any fixed
$A>0$, with some $\eta_0>0$ depending on $\delta$, RC §§2, 4.1
give
$$
 \sum_{v\in\mathcal V,\ v>Y}\frac{L_v^A}{v}\ll_{A,\delta}Y^{-\eta_0},
 \qquad
 \#\{x\le X:\text{first failure at }v\}\ll_\delta X L_v^2/v .
 \tag{13}
$$
The first estimate uses the exponential saving at each binary rank,
which absorbs any fixed power of the rank. For the second use
RC (7), (16), (17).

For either population in §1 we may discard first failures
$v>X^{\epsilon_0}$, starts $x<X^{3/4}$ and the initial parity
exception of ML §2.3. Here take $X=aY$, $Y=2^{s-\nu d}$
in the pair case and $n=\log_2 X$ in both cases. On the
retained starts $D\ge c_3 n$: the first $\lfloor n/8\rfloor$
steps precede $v$ and at least a quarter of these inputs
are odd. Also $D\le s\ll n$. Choose $\epsilon_0$ small
enough that $D\ge4B_*$, and allow $Q\le e^{\kappa' n}$
for sufficiently small $\kappa'>0$. Then (12) applies.
By (13) and the parity exception bound the discarded count
times $Q$ is $O(X^{1-\eta_1})$ for some $\eta_1>0$
after decreasing $\kappa'$. Even with the trivial bound
$D_x^*+C_x^*\le 2s\ll n$ this is negligible compared to
$X/\sqrt n$ after any fixed polynomial weight in $n$.

### 4.1. Fixed pair

The suffix from $v$ to the first minimum $a$ is determined by
$v$ alone, as every previous state exceeds $v$. Write $r,e$
for its shortcut and odd counts, so $s'=s-r$, $D=d-e$.
By ML (14) on this suffix,
$$
       \log_2(v/a)\le r-\nu e\le\log_2(v/a)+1.
$$
Write $b_*=2d-s$ and $h=2D-s'$. The exact relation
$$
          \lambda r=\nu(b_*-h)+2(r-\nu e)
 \tag{14}
$$
gives $r\ll_C\sqrt d+D_{\rm pre}^*+L_v$ because
$|b_*|\le C\sqrt d$ and $|h|\le D_{\rm pre}^*$.
No bound on the first minimum time as a function of $v$ is
needed. Also
$$
                2^{s'-\nu D}=Y2^{-(r-\nu e)}\le X/v.
$$
The suffix adds at most $2r$ to the sum of the two statistics.
Use (12) and $D\asymp n\asymp d$ to obtain
$$
 Q\sum_{\text{retained starts at }v}
       \left(1+\frac{D_x^*+C_x^*}{\sqrt s}\right)^p
                    \ll_{a,C,p}\frac{X}{\sqrt n}
                                  \frac{L_v^{2p+2}}{v}.
 \tag{15}
$$
Summing (13) including the single value 1 bounds the full
moment sum by $O(X/\sqrt n)$ in this normalization.
The number of starts in the population times $Q$ is
$\gg_{a,C} X/\sqrt n$ by ML (15) and positivity. This proves
(1) on a pair.

### 4.2. One central date

The prefix date $j'=j-j_c(v)=s'+(c-2)D$ is fixed given $v$.
At a choice of $D$ put
$$
        w=s'-\nu D=j'-LD,\quad h=2D-s',\quad
                    b_D=n-\log_2 v-w .
$$
Equation (11) gives $b_D\ge\log_2 c_\delta$ on nonempty
terms, and $2^w=X2^{-b_D}/v$. The exact identity
$$
              j'=\frac{c}{\lambda}w+\frac{L}{\lambda}h
$$
implies, by centrality of $j$,
$$
 r\le j_c(v)=j-j'
        \ll_C \sqrt n+L_v+|b_D|+D_{\rm pre}^* ,
 \tag{16}
$$
where $r$ is the number of remaining shortcuts.
Here $s\asymp n$ since $j/2\le s\le j$. Use (12) at this
pair and bound the suffix contribution by $2r$. The resulting
upper bound is the right side of (15), with constant independent
of the minimum, multiplied by $2^{-b_D}(1+|b_D|)^p$.
These factors sum to $O_{\delta,p}(1)$ over the allowed $D$,
because $b_D$ advances by $L>0$ and is bounded below.
The single-date denominator times $Q$ is bounded below by
a constant times $X/\sqrt n$ by ML (3). Equations (13) and
(16) now prove (1) on this population too.

### 4.3. Consequences of the moment bound

The sup norm of the path plus that of its interpolated
occupation field is $(D_x^*+C_x^*)/\sqrt s$ exactly. The
normalized marked cumulative function has norm at most
$C_x^*/\sqrt s$. For a real exponent use (1) at a larger
integer. Uniform integrability and the joint weak limits
in LT and ML prove the claims about polynomial growth.
For (2) use ML (29) and integrate the survival function
of the local time. At $z=0$ its mean and second moment
are $\sqrt{\pi/2}$ and $2$. Substituting $s=2d$ proves the
expectation and variance equivalents. For any one such
conclusion it suffices to take an exponential modulus
range for one higher moment and for the weak limit.

## 5. A weighted sample using finite local tests

The same moment conclusion holds in the upper regime of
[Local descent](local-descent.md) (5), with $s=2d$ and
$z=0$, for the normalized reciprocal weights there and
$\log Q=o(d)$. A restriction to any fixed set of terminal
values of positive $\xi$ mass is allowed. Here the statistics
are computed up to the candidate time even if the candidate
would later be surpassed.

Indeed take $X=d(4/3)^d$ as in Local descent §3. Every
candidate $a$ is a strict record, and its first failing
record $v$ occurs by time $2d$. The suffix clocks $r,e$
from that record to the candidate are fixed by $v$ and
the test length by Local descent (10). For large $d$,
$a=1$ or $a\ge16384$ by the small-start argument there.
Thus the suffix still satisfies the bound on $r-\nu e$
in §4.1 by [Residue](residue.md) (2), (4) because its inputs
are distinct and exceed $a$. In particular (14) gives the
same estimate for $r$. On retained starts use (12) and
$1/x\le C_\delta 2^{-(s'-\nu D)}/v$ from (11). This gives
$$
  Q\sqrt d\sum_{\text{retained starts at }v}
   \frac1x\left(1+\frac{D_x^*+C_x^*}{\sqrt{2d}}\right)^p
                           \ll_p L_v^{2p+2}/v.
$$
The discarded counts are negligible even with these weights,
since $1/x\le 2d/X$ there and the costs are polynomial in $d$.
Summing (13) and normalizing by the positive limit proves
uniform integrability. The weak limit in Local descent §4,
also with the marks as in LT, proves (2) in this population.
For the bounded transition band see [Critical descent](critical-descent.md)
§7, which uses the same bounds and a positive limiting lower
bound on the normalizing mass.

## 6. One exponential range for all fixed moments

In (1), (2) and §5 one can take $Q\le X^\kappa$ odd with
one absolute $\kappa>0$ independent of the moment order.
Here $X=a2^s3^{-d}$ on a pair, $X$ is the input bound on a
date, and $X=d(4/3)^d$ in §5. This includes the bounded
transition band of [Critical descent](critical-descent.md)
with its positive lower bound for the normalizing mass.
We give the details since merely choosing a higher moment
in §2 would shrink its allowed exponent.

Put $n=\log_2 X$, so $s\asymp n$. Use the unnormalized
measure $\Sigma_Q$ giving mass $Q\sqrt n/X$ per retained
start in the first two cases, and $Q\sqrt n/x$ in §5.
It suffices to bound moments for the full samples before
any optional positive-fraction restrictions. Their total
masses stay bounded above and away from zero by ML (3),
(15), Local descent (5) and
[Prefix projection](prefix-projection.md), PP §5.2.
For the finite test every retained start satisfies
$X/(2d)<x\le X$, and in all cases $s\ll n$. In particular
an exceptional mass smaller than every inverse power of
$n$ under $Q/X$ is negligible for any fixed polynomial
moment even with the displayed weights.

Choose $m_2=\lfloor n/8\rfloor$, $m_1=\lfloor c_0 n\rfloor$
for an absolute $c_0>0$ sufficiently small. Split the string
at $m_1$. Let $F_1,F_2$ be $D^*+C^*$ on its initial and
remaining pieces respectively, both divided by $\sqrt n$,
using relative walks. The full quantity is bounded by
$F_1+F_2$ in this normalization. Each piece has maximum
discrepancy at most twice that of the full walk and maximum
visit count at most that of the full walk.

### 6.1. Bounded truncations

For each fixed $p>0$ we claim
$$
                  \int\min(F_i^p,n)\,d\Sigma_Q\ll_p1,
                      \qquad i=1,2.
 \tag{17}
$$
In both cases use PP (2), (7a) with the same fixed saving
exponent $A=6$. To observe $F_1$ take the cut at $m_2$
and disclose all of the first $m_1$ bits. To observe $F_2$
take the cut at $m_1$ and use its actual endpoint. Choose
$c_0$ so the disclosure fits PP (7a) with middle length
at least $m_2/2$, and then choose $\kappa$ for both cuts.
We explain the sample membership test at either cut $m$,
where the retained data include $r=u_m$ and $y=T^m x$.

For a pair or date we may discard $x\le X^{3/4}$ and
global minima above $X^{1/4}$ with exponentially small
cost, by counting the class and using ML (7) on a date.
The fixed minimum on a pair is below this threshold.
Every state through $m$ exceeds $X^{1/4}$ on the remaining
starts. Thus the test of first minimum, clocks and terminal
cutoff on the retained range is a test of the future from
$y$ and of $r$, with any input cutoff handled by endpoints
of the starting interval. For a date, require the minimum
from $y$ to be at most $X^{1/4}$. It then is the global
minimum of the original orbit.

In §5 require $r_L(y)=2d-m$, the specified remaining odd
count and the terminal condition on that suffix. Every
earlier position $i<m$ must have a strict drop within $L$
steps. For $L\le C_1\log n$ use the second-type factors
of PP §1 to rule out all the corresponding barriers within
the prefix, and test those reaching across the cut using
the edge bits and $y$. The short comparison is exact since
all prefix values exceed $3^L$ outside $x\le X^{3/4}$.
We have $n p_L=O(1)$ in both the stated regimes by Critical
descent (9), with its notation for $p_L$. When $L>C_1\log n$
one may omit the earlier tests at cost $O(n^{-8})$ in
the $Q/X$ normalization for $C_1$ sufficiently large.
Indeed any failure then implies a barrier through
$\lfloor C_1\log n\rfloor$ starting before $m$, outside
the same small starts. Use the parity bijection through
$m+\lfloor C_1\log n\rfloor$ and the exponential binomial
bound. The suffix still uses the original $L$.

Consequently each truncated integral in (17) agrees with
its value for $Q=1$ up to $o(1)$. In the first two cases
the truncation and normalization cost at most $n^{3/2}$
times the comparison error. In §5 apply the comparison
on every initial interval with upper endpoint between
$X/(2d)$ and $X$, keeping both cuts fixed and subtracting
the lower cutoff. All logarithms of these endpoints are
comparable to $n$ and the estimates remain uniform.
Partial summation for $1/x$ adds at most $O(\log(d+1))$
to the multiplicative cost. The $Q=1$ integrals are bounded
by §§4–5 and the piece bounds above. This proves (17).

### 6.2. Rare large values

Fix $0<\beta<1/4$. For either piece and every fixed $B>0$,
$$
                \Sigma_Q\{F_i>n^\beta\}\ll_{\beta,B} n^{-B}
 \tag{18}
$$
with the **same** $\kappa$ after decreasing it by an absolute
factor if needed. For $F_1$ use the parity bijection on
the first $m_1$ bits and the fair maximal and occupation
bounds in §3 at arbitrarily high order. This is a direct
comparison on all starts before imposing sample membership.

For $F_2$ take $m=m_1$. Except for a cost smaller than any
prescribed inverse power under $Q/X$, we have
$$
               |2r-m|\le n^{1/2+\beta/3},\qquad Z_m\le n^K
 \tag{19}
$$
for a sufficiently large fixed $K$ depending on the
prescribed power. The first bound is the fair sign tail,
and the second uses the fair expectation $\mathbb E Z_m=m/4$,
by the one-step recursion. The parity comparison loses an
exponentially small amount. For each retained $r$ put
$Y_r=X3^r2^{-m}$, $U=2Y_r$. Then $y\le U$ and
$\log_2 U\asymp n$. At fixed $y$ the possible starts lie
in an interval of length $n^K2^m3^{-r}$ by (19).
Their number times $Q/X$ is at most
$$
                  n^K/Y_r+Q/X\ll n^K/U .
 \tag{20}
$$
Here $Q3^r2^{-m}\le1$ for all large $n$ by (19) and a
small absolute $\kappa$. The power $K$ in (20) can be
absorbed by a higher **unrestricted** moment below.

In the suffix from $y$ the terminating date is
$$
        j'=j-m-(c-2)r
              \le \frac c\lambda\log_2 U+O(n^{1/2+\beta/3}).
 \tag{21}
$$
Use $c=2$, $j=s$ for a pair and in §5. Indeed in all
cases $j\le cn/\lambda+O(\sqrt n)$, and
$\log_2 U=n-m+\nu r+1$. The difference from the central
date changes by $-((c-\lambda)/\lambda)(2r-m)-c/\lambda$,
independently of the descent horizon.

We show that under the ordinary uniform mass $1/U$ on
$y\le U$, a suffix as in (21) with $F_2>n^\beta$ has
mass smaller than every inverse power of $n$. Use the
first failing strict record $v$ from $y$ as in §3. It
occurs by the end of this suffix. This is immediate for
a first minimum. In §5 the terminal value is a strict
record from $y$, at most $d\le2^L$ for the descent
horizon $L$, and fails the record test. By (13) we may
discard $v>2^{n^{\beta/3}}$ at a cost smaller than every
inverse power. Also discard $y<U2^{-n^{\beta/3}}$ and
the initial parity exception of ML §2.3. The prefix
from $y$ to $v$ has clocks $s',D$ with $D\gg n$ and
$s'\ll n$, so the unrestricted estimate (12) applies
at any fixed moment order.

Write $w=s'-\nu D$ and $h=2D-s'$. By (11),
$$
       w\ge\log_2(y/v)\ge\log_2 U-2n^{\beta/3},\qquad
       s'+(c-2)D=\frac c\lambda w+\frac{c-\lambda}{\lambda}h.
$$
By (21) the remaining number of shortcuts after $v$ is
at most $O(n^{1/2+\beta/3}+D_{\rm pre}^*)$ with the
prefix statistic now taken from $y$. These steps contribute
at most twice this bound to the sum of the two statistics.
Thus $F_2>n^\beta$ forces
$D_{\rm pre}^*+C_{\rm pre}^*\gg n^{1/2+\beta}$ for large
$n$. With any fixed integer $p'$ we can sum (12) for
$Q=1$ over $O(n^2)$ pairs $s',D$ and all $v$ using
$2^w\le U/(c_\delta v)$ and (13). The mass is at most
$$
         C_{p'} n^{2-\beta p'}
             \sum_{v\in\mathcal V} L_v^{p'+2}/v
                           \ll_{p'} n^{2-\beta p'} .
$$
Choose $p'$ after $K$ so this absorbs (20), the $O(n)$
choices of $r$ and all polynomial costs in $\Sigma_Q$.
This proves (18). The choice of the unrestricted moment
order places no further condition on $\kappa$.

Finally choose $\beta$ with $\beta p<1$. Below $n^\beta$
the truncation in (17) is inactive. Above it use (18)
and $F_i\ll\sqrt n$. This proves the uniform full moment
bound and hence all the claimed extensions by uniform
integrability. The proof uses PP for bounded tests only.

## 7. Scope

The proof uses [Record cuts](record-cuts.md),
[Record transfer](record-transfer.md), [Window comparison](window-comparison.md)
and the estimates linked above. The extra odd-modulus range
and the disclosure of a terminal string in a projection use
[Mixed moduli](mixed-moduli.md). The external published input
in the companion arguments is [T. Tao, *Almost all orbits of
the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12.
These are paper proofs. We have not taken moments over unrestricted
dates, where an unusually long path after a small record is no
longer controlled by (14) or (16). The argument also gives no
uniform integrability conclusion for the fourth-root scaling in
[Cut fluctuations](cut-fluctuations.md).
