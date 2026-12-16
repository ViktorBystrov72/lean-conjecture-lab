# Exact dates of the first failed finite descent test

## 1. Two contributions on different scales

Use the shortcut $T(2k)=k$, $T(2k+1)=3k+2$,
$y_i=T^i x$ and $u_i$ the odd count before time $i$. Write
$$
 h(y)=\inf\{k\ge1:T^k y<y\},\qquad
 s=r_L(x)=\min\{i\ge0:h(y_i)>L\},\quad d=u_s,\quad a=y_s .
$$
As usual $\inf\varnothing=\infty$. The candidate $a$ is a strict
record by [Local descent](local-descent.md), LD §2. It is called
true if $h(a)=\infty$, and false otherwise. In the true case $s$
is the first time of the global minimum. In the false case $s$
strictly precedes that time. In particular $s$ exists for every
positive start.

For $1\le x\le X$, optionally in one class $b\bmod Q$ with
$Q$ odd and $\log Q=o(\log X)$, use mass $Q/X$ per start.
Put
$$
 \begin{gathered}
 n=\log_2 X,\quad \nu=\log_2 3,\quad \lambda=2-\nu,\qquad
 D_0=n/\lambda,\quad N=2D_0,\\
 c\in\{2,3\},\quad \ell_c=c-\lambda,\quad
 j=s+(c-2)d,\qquad z_j=\frac{\lambda j-cn}{\ell_c\sqrt N}.
 \end{gathered}
 \tag{1}
$$
Thus $j$ is measured in shortcuts or ordinary steps at the same
candidate. The test horizon $L$ always uses shortcuts. Take
$$
       L=\frac{\log D_0-\tfrac32\log\log D_0}{I}+O(1),\qquad
       \omega=\frac{p_L}{\mu},\qquad \Theta=N\omega ,
 \tag{2}
$$
where $p_L,\mu,I$ are given in
[Terminal cap](terminal-cap.md), TC (1). In particular $p_L$
is the fair probability of positive partial sums through $L$
for the walk $V_i=\nu\sum_{k=1}^i B_k-i$ of independent fair
bits. Its first strict descent has mean $\mu$.
By [Critical descent](critical-descent.md), CD (9), $\Theta$
is bounded above and away from zero. Natural logs are used
in (2).

Denote by $T_{j,d,a}$ the mass on a true candidate with these
three data, and by $F_{j,d}$ the mass on a false candidate with
these two clocks. Write $H_{j,d}$ for the mass on **any**
candidate with the two clocks and $a\ge Y_0=\exp(n^{1/8})$.
These numbers depend on $c,X,Q,b,L$.

Use the atomless finite measures $\mu_a$ of
[Exact dates, paths and local times](minimum-local-time.md),
ML (15), setting them to zero except at positive $a$ prime
to three with $\min_i T^ia=a$. In ML notation
$$
 K_a(t)=2^t\mu_a\{v\in[1/2,1]:av\le2^{-t}\},\qquad
               \Phi_c(r)=\sum_{a\ge1}\sum_{d\in\mathbb Z}
                                        K_a(r-\ell_c d).
$$
The profile is continuous, positive and $\ell_c$-periodic.
For fixed $j,d$ put $s=j-(c-2)d$ and
$B_{s,d}=2^{-s}\binom{s}{d}$ when $0\le d\le s$, zero otherwise.
Define
$$
 \begin{split}
  T^*_{j,d,a}
   &= e^{-\Theta}\frac{e^{-z_j^2/2}}{\sqrt{\pi D_0}}\,
                              K_a(j-n-\ell_c d),\\
  H^*_{j,d}
   &=\omega e^{-\omega s} B_{s,d}\,
                             \mathbf1_{\{j-\ell_c d<n\}} .
 \end{split}
 \tag{3}
$$

**Theorem.** The joint mass of both clocks and the true or
false decision has the following approximation. One may retain
the actual minimum on the true part.
$$
 \begin{aligned}
   \sum_{j,d,a}|T_{j,d,a}-T^*_{j,d,a}|
         +\sum_{j,d}|F_{j,d}-H^*_{j,d}|&=o(1),\\
   \sup_j\left(\sum_{d,a}|T_{j,d,a}-T^*_{j,d,a}|
         +\sum_d|F_{j,d}-H^*_{j,d}|\right)&=o(n^{-1/2}).
 \end{aligned}
 \tag{4}
$$
Here $j,d$ run through integers and $a$ through positive
integers, with zero mass at impossible data. Moreover, for
any fixed $\epsilon>0$,
$$
          \sup_{j\ge\epsilon n}\sum_d|H_{j,d}-H^*_{j,d}|
                                              =o(n^{-1}).
 \tag{5}
$$
In particular, writing $\overline\Phi$ for the upper tail
of a standard normal variable, uniformly on this range,
$$
 \sum_d H_{j,d}=
       \frac{2\omega}{c}\,e^{-2\omega j/c}
        \overline\Phi\!\left(\frac{\lambda j-cn}
                                  {\ell_c\sqrt{2j/c}}\right)
                                                +o(n^{-1}).
 \tag{6}
$$
For any fixed $0<\epsilon<1/2$ on the early dates
$\epsilon cD_0\le j\le (1-\epsilon)cD_0$, one may replace
$H_{j,d}$ by the total mass at $j,d$ or by $F_{j,d}$ in (5)
restricted to these dates. In particular the total mass on
**one** such date is
$$
                       \frac{2\omega}{c}e^{-2\omega j/c}
                                              +o(n^{-1}).
 \tag{7}
$$
On central dates $z_j=O(1)$ the true part has the larger size
$$
           \sum_{d,a} T_{j,d,a}=
                e^{-\Theta}e^{-z_j^2/2}
                 \frac{\Phi_c(j-n)}{\sqrt{\pi D_0}}
                                          +o(n^{-1/2}).
 \tag{8}
$$
Consequently at each central date the conditional probability
of a true candidate tends to one. For $a=1$ the true part is
already an exact first-arrival event for both maps. Formula
(6) on central dates concerns the high candidates. We give no
$o(n^{-1})$ error for **all** false candidates at these dates.

The total true mass is $e^{-\Theta}+o(1)$. The entire early
contribution in (3) is accounted for by false candidates.
All assertions are uniform in the stated classes. In §7 we
allow an additional no-drop test of any length after $L$.
Section 7.1 sharpens (5), (6) down to $j=0$. The comparison
in [Prefix projection](prefix-projection.md), §6.1, also
gives all these laws on $Q\le X^\kappa$ for some fixed
$\kappa>0$ and $Q$ odd.

For an approximation which retains the entire high candidate
at a central pair see [Candidate law](candidate-law.md), (9).
[Restart clocks](restart-clocks.md) compares the remaining
clocks from such a candidate with those from an ordinary
input conditioned on the initial barrier. The path and
occupation field up to the test on individual dates are
treated in [Stopped local time](stopped-local-time.md), §6.1.

## 2. True candidates

Let $T^0_{j,d,a}$ count first global minima with the specified
data, dropping the finite test. By ML (25) and the last
paragraph of ML §5, its profile is $e^\Theta T^*_{j,d,a}$
with both errors of (4) for this part. We justify multiplying
that profile by $e^{-\Theta}$.

First retain finitely many possible unit minima, $z_j$ in a
compact interval and
$$
            d=\lfloor(j-n+\log_2 a)/\ell_c\rfloor+k
$$
for a bounded range of $k\ge0$, as in ML §4.
Then $d=D_0+O(\sqrt n)$, $s=N+O(\sqrt n)$,
$|s-2d|\ll\sqrt d$ and (2) lies in the transition band of CD.
On the full pair at this minimum the test holds with probability
$e^{-s\omega}+o(1)=e^{-\Theta}+o(1)$ by CD (3).
The same estimate holds after cutting by a fixed terminal
interval of positive limiting mass in ML (15). For the
possibly moving bound $x\le X$, the **unnormalized** error
is $o(1)$ in the normalization of ML (15), uniformly in the
terminal cutoff. Indeed use a finite grid of small limiting
masses and monotonicity, bounding any remainder by the full
uncut distribution. Vanishing-mass intervals are covered by
this argument too. Thus on each retained pair the error
compared with $e^{-\Theta} T^0_{j,d,a}$ is $o(n^{-1/2})$
in the present normalization, uniformly by subsequences.

The discarded terms are bounded by the unrestricted costs
for $T^0$ and its profile. Their uniform smallness at the
scale of one date is exactly the truncation argument ML §4,
using its (7), (16), (21), (24). For the total error on all
dates first sum on a compact interval of $z_j$, containing
$O(\sqrt n)$ dates. Then use ML §5 for tightness of $T^0$
and its approximation. This proves both estimates of (4)
for the true part, and its total mass claim. In particular
(8) holds.

## 3. Small false candidates and a uniform discard bound

Use the two tests TC (6), (7), temporarily with fixed parameters
$0<\delta<\lambda/2$ and $\eta>0$ in place of the small tolerance
$\epsilon$ there. As in TC §2, mark the first failing strict
record through the candidate, or the candidate itself if none
fails. Denote the marked value by $v$. Put
$L_v=1+\log_2 v$. Here and below the test of 1 always fails.

For any $Y\ge1$ and any date $j$, the mass on a failing
mark $v>Y$ is bounded by
$$
                O(Y^{-\eta_1}/\sqrt n)+O(X^{-\eta_1})
 \tag{9}
$$
for some $\eta_1>0$. For a **passing** mark $v\le Y_0$
and any set $D$ of its possible values the corresponding
bound is
$$
              O\!\left(\frac1{\sqrt n}
                     \sum_{v\in D,\ v\le Y_0}\frac{L_v^2}{v}\right)
                                 + O(X^{-\eta_1}).
 \tag{10}
$$
To check these bounds apply ML §§2.1–2.3 with the following
date to the marked record, in place of the date there,
$$
              j'= j-r_L(v)-(c-2)u_{r_L(v)}(v).
$$
This is fixed given $v$, since the first finite-test failure
from $v$ occurs at the candidate, even if later values are
smaller. If the marked value itself passed the record tests,
it is the candidate and $j'=j$.

Here are the details relevant to uniformity. The set of
failing values has $\sum_{v>Y} L_v^2/v\ll Y^{-\eta_2}$ by
TC (8). For the first failing record at $v$ the count
without congruences is $O(X L_v^2/v)$ by
[Record cuts](record-cuts.md), RC §4.1. Thus the failing
marks above $X^{\epsilon_1}$ may be discarded at a power
saving for small fixed $\epsilon_1>0$, even after multiplying
by $Q$. Smaller retained marks, including passing candidates
up to $Y_0$, occur after the first $\lfloor n/8\rfloor$
shortcuts, with $\gg n$ odd inputs to the record, outside
the power-saving exceptions of ML §2.3. If $D'$ odd inputs
are used to the record, the shortcut count to it is
$s'=j'-(c-2)D'$. Use ML (11) with $D'\gg n$, choosing
$\epsilon_1$ small enough for its size condition on $L_v$.
The earlier records passed TC (6), which ensures the
hypotheses on the inverse word. Summing the initial halvings
as there gives cost at most
$$
               C\frac{L_v^2}{X\sqrt n}2^{j'-\ell_c D'}
$$
in normalized mass. By TC (10) only terms with
$2^{j'-\ell_c D'}\le X/(c_\delta v)$ can occur.
The powers sum geometrically in $D'$. This proves (9), (10).

For false candidates below $Y_0$, first use just TC (6).
At every fixed $v$, $r_L(v)$ eventually equals its first
global minimum time. Indeed the finitely many earlier positions
all have finite strict-drop times. Since $v$ is a strict record
from the initial start, that minimum would be the global
minimum of the original path. Thus a false candidate cannot
have a failing mark below any fixed cutoff once $L$ is large.
Use (9) and let the cutoff increase. For a passing mark
$v=a<Y_0$ we must have $a>2^L$ and the relaxed barrier
of TC §2 holds. The sum of $L_a^2/a$ over such candidates
is $O((1+n^{1/8})^3p_L)=o(1)$ by the same parity count.
Thus
$$
        \sup_j\{\text{mass at }j\text{ on a false }a<Y_0\}
                                               =o(n^{-1/2}).
 \tag{11}
$$
A true candidate $a\ge Y_0$ has a failing mark at least
$Y_0$ and costs less than every inverse power of $n$ at
any single date by (9). The same negligible bound holds
for all candidates $a\ge Y_0$ with a failing earlier record
when using **both** TC (6), (7). The tolerance $\eta$ can
be chosen arbitrarily small and fixed before taking limits.

## 4. High candidates and an unconditioned projection

Assume $j\ge\epsilon n$ with fixed $\epsilon>0$. For the high
candidates $a\ge Y_0$, discard the negligible exceptional
mass just proved for the two record tests. The stages in
TC §3.1, starting at $x$, then give
$$
        s\le n/\delta,\qquad
             |2d-s|\le2\eta n/\delta .
 \tag{12}
$$
The first bound follows by summing the ranks of those stages.
In particular for the surviving data $s\asymp_\epsilon n$
and $d\asymp_\epsilon n$, since $s\ge j/2$ and we can take
$\eta$ small. There is no restriction on closeness to the
central window of order $\sqrt n$ in the next comparison.

At a specified pair define
$$
                 A=X3^d2^{-s}=2^{\,n-j+\ell_c d}.
$$
The exact formula for the input in terms of the word is
$x=2^s3^{-d}(a-\beta_d)$. On actual high candidates the
short comparison TC (14) and TC (15) give $\beta_d\le d/3$.
For a retained high candidate necessarily $A\ge Y_0-d/3$.
Replacing $x\le X$ by $a\le A$ loses at most
$O(d/A+Q/X)$ in normalized mass per pair, by counting
the possible starts in the class within distance
$Xd/(3A)$ of $X$. Consequently for these candidates one
can use $Y_0\le a\le A$ with negligible error. If $A<Y_0$
use the empty interval.

For a fair word of length $s$ define the subprobability
$$
 \mathbb P_{s,d}(E)=
      2^{-s}\#\{\text{words of length }s\text{ with }d
                                \text{ ones satisfying }E\}.
$$
This is the independent geometric letter measure restricted
to $U_{d+1}=s+1$, **multiplied by two**, in the notation
of TC §4. Its mass is $B_{s,d}$. At $A\ge Y_0$ put
$$
 \mathcal M_{s,d}(E)=
    \frac{3^d Q}{A}\sum_{\substack{Y_0\le a\le A\\
                                   a\ {\rm passes}\ \mathcal B_L}}
      \mathbb P_{s,d}\big(\beta_d\equiv a-3^d2^{-s}b\bmod3^d Q,\
                                               \mathcal P_{m_*},E\big).
 \tag{13}
$$
Here $\mathcal B_L$ is the terminal parity condition of TC §3.
For each $a$ use (17) of TC on its dyadic range
$[Y,2Y)$ starting at $Y_0$ and doubling, truncating the last
range at $A$. This determines $m_0,i_0,m_*$ there.
Take $c_2,\zeta$ as there. For $A<Y_0$ put $\mathcal M_{s,d}=0$.

For each fixed $r\ge1$ and $B>0$, on any $r$ or fewer bit
windows of length at most $3L$ each one has
$$
   \mathcal M_{s,d}(E)=
      p_L(1-Y_0/A)_+\,\mathbb P_{s,d}(\mathcal R,E)+O_{r,B}(n^{-B}),
 \tag{14}
$$
with $\mathcal R$ as in TC (15). The comparison is uniform for
all pairs with $s,d$ comparable to $n$, $0\le d\le s$ and
$s\le n/\delta$. Here are the modifications to TC (19).

* The argument in reverse letters never needs $s=2d$ for
  integrality, (15)–(17) of TC, or the lifts at fixed $a$.
  In TC §4.1 there are still $O(n)$ prefix totals, and the
  normalization now costs only a factor 2 in place of the
  reciprocal probability of a central clock. All depths
  used for the free groups satisfy $q\gg_\epsilon n^{1/8}$.
  Thus the errors to any requested powers still hold,
  even for an atypical prescribed total.
* The weights per terminal in each range are $1/A$ instead
  of $1/a$, with sum bounded by a constant even over all
  ranges. At $q_0$ the same Chinese remainder count gives
  the length of each range divided by $A$, times $p_L$,
  with error $O(3^{q_0}2^L/A)$. This is smaller than every
  inverse power of $n$ since $Y\le A$ and
  $q_0\le(1+\zeta)\log_2 Y/16$. Sum over $O(n)$ ranges.
  The final replacement of $\mathcal P_{m_0}$ by $\mathcal R$
  in the reference measure costs $O(e^{-c_1 n^{1/8}})$ per
  range by geometric tails at $i\ge i_0$ and the factor 2
  just noted.

The restrictions $\mathcal P_{m_*}$ lose only the exceptional
mass already bounded in §3 for actual high candidates. Indeed
$\log_2 a\ll_\epsilon d$ in the stated range. After choosing
$\eta$ sufficiently small, TC §3.1 applies with these comparability
constants and gives exactly (17) there for every remaining
path. In making the choices one can first require
$2\eta/\delta<\epsilon/4$, giving $d\ge\epsilon n/8$,
and then decrease $\eta$ as needed. In the reverse direction
every atom counted in (13) with $\mathcal G$ of TC (15)
gives an actual candidate, by the same reverse induction.
Since $3^d Q2^{-s}/A=Q/X$, this shows that
$H_{j,d}$ equals $\mathcal M_{s,d}(\mathcal G)$ apart from
errors summing over $d$ at this date to less than any
prescribed inverse power of $n$. Here use only the pairs in
(12), charging the remaining observed high candidates to
the exceptional bound.
In particular with no observation (14) gives, on the retained
pairs, the upper bound
$$
            \mathcal M_{s,d}(\mathcal G)
                 \le C p_L B_{s,d}+O_B(n^{-B}).
 \tag{15}
$$

### 4.1. Central pairs and summation at one date

Suppose additionally $|2d-s|\le K\sqrt n$ with fixed $K$.
Then uniformly on such pairs
$$
 \mathcal M_{s,d}(\mathcal G)=
            (1-Y_0/A)_+\,B_{s,d}\,\omega e^{-s\omega}
                                         +o_K(n^{-3/2}).
 \tag{16}
$$
To see this, repeat TC §5 with the same past and future
windows of length $L$ and their count $N'$ in place of $N$
there. On the uniform bridge with total $d$ the likelihood
ratio of any fixed $O_r(L)$ bits relative to fair bits still
tends uniformly to one. The change in the Gaussian exponent
of the complementary binomial mass is
$O_{K,r}(L/\sqrt n+L^2/n)=o(1)$, and the lattice is unchanged.
The cost of conditioning for a long suffix test is
$O_K(\sqrt n)$. With $s p_L$ bounded this gives TC (22)
with parameter $s\omega$, for each fixed factorial moment.
Use (14) on the at most $s^r$ tuples of short windows with
$B>r+3$, and multiply the bridge moments by the reference
mass $B_{s,d}$. Bonferroni bounds with the same limiting
order of truncation as in TC §5 give (16), since
$p_L B_{s,d}=O_\epsilon(n^{-3/2})$ and $\mathcal R$ holds
on the support of (13).

We record two elementary binomial estimates. With $s=j-(c-2)d$,
$$
 \sum_d B_{s,d}\le1,\qquad
 \sum_{d:|cd-j|>K\sqrt n} B_{s,d}\ll_\epsilon e^{-c_3 K^2}
           \quad(\epsilon n\le j\le 2n/\delta,\ K\ge1)
 \tag{17}
$$
for a fixed $c_3>0$ depending also on $\delta$. For the first,
in one infinite fair sequence the accumulated cost at each
step is 1 or $1+(c-2)$, so different pairs at a fixed date
are disjoint events. For the second use
$$
 B_{s,d}\ll (s+1)^{-1/2}
       \exp\big(-c_4(2d-s)^2/(s+1)\big).
$$
This follows by Stirling in $s/4\le d\le3s/4$, and Chernoff
with a slightly smaller exponent elsewhere. Now
$2d-s=cd-j$, $j/2\le s\le j$, so summing the Gaussian bound
proves (17).

The scalar factor $(1-Y_0/A)_+$ in (16) can be replaced
in the sum over $d$ by $\mathbf1_{\{j-\ell_c d<n\}}$.
Indeed for $0<\log A\le2\log Y_0$ there are $O(1+n^{1/8})$
choices of $d$ on a date, each costing $O_\epsilon(n^{-3/2})$
in either main term. At larger $\log A$ the difference of
the factors is at most $1/Y_0$, and for $A\le1$ both vanish.

For each fixed $K$, (16) summed over the $O_K(\sqrt n)$
central choices gives an error $o_K(n^{-1})$. The remaining
sum costs $O_\epsilon(n^{-1}e^{-c_3 K^2})$ plus negligible
errors by (15), (17). Pairs outside (12) for which the
approximation might be nonzero obey the same binomial bound
if $s\le n/\delta$. For $s>n/\delta$ the necessary inequality
$s-\nu d<n$ forces $2d-s$ to be at least a fixed positive
multiple of $s$, since $\delta<\lambda/2$. Hence the total
of these approximations is exponentially small even summed
over all such $s$. Taking $K$ large proves (5), also for
$j>2n/\delta$ where no retained high candidate can occur.

### 4.2. The Gaussian tail at the end of the early range

On $\epsilon n\le j\le 2n/\delta$ and $|cd-j|\le K\sqrt n$,
put $s_0'=2j/c$ and $t=(cd-j)/\sqrt{s_0'}$. Then
$s=s_0'+O_K(\sqrt n)$ and
$$
 B_{s,d}=\frac{2}{\sqrt{2\pi s_0'}}e^{-t^2/2}
                             +o_{\epsilon,K}(n^{-1/2}).
$$
The indicator in (3) is $t>(\lambda j-cn)/(\ell_c\sqrt{s_0'})$,
and $\exp(-\omega s)=\exp(-\omega s_0')+o_K(1)$.
A Riemann sum in $t$ of mesh $c/\sqrt{s_0'}$, uniform in
this lower endpoint, gives the term in (6) after removing
the tails by (17). For $j>2n/\delta$, the normal tail and
the mass in (5) are already $o(1/n)$ uniformly, decreasing
$\delta$ at the outset if needed. This proves (6).

## 5. Early dates and very short paths

For each fixed $0<\epsilon<1/2$, outside a mass $O(X^{-c_5})$
no start can reach a value $\le X^{\epsilon/4}$ by either
date $(1-\epsilon)cD_0$. Here and below $c_5$ can depend
on $\epsilon$. To see this, omit $x<X^{1-\epsilon/4}$.
Omit also the starts with any failing strict record above
$X^{\epsilon/4}$ under TC (6), (7) with sufficiently small
fixed tolerance $\eta$. The first failing record in that
case is also above this threshold, so RC §4.1 and TC (8)
give a power saving even after multiplication by $Q$.
Up to the first hit of the lower interval, say with $t$
shortcuts and $d'$ odd inputs, the stage argument of TC §3.1
now gives $|2d'-t|\le 2\eta n/\delta$. Also
$t-\nu d'\ge(1-\epsilon/2)n$ since the final value is at least
$x3^{d'}2^{-t}$. Hence the date of this hit satisfies
$$
      t+(c-2)d'=\frac{c}{\lambda}(t-\nu d')
                       +\frac{\ell_c}{\lambda}(2d'-t)
                          >(1-\epsilon)cD_0
$$
for small enough $\eta$, a contradiction to an early hit.
The same power saving for all true candidates above
$X^{\epsilon/4}$ follows since the minimum fails TC (6).
This proves the replacements asserted before (7). On the
specified early range the normal tail in (6) tends uniformly
to one, proving (7).

For later use we also give a bound near the initial endpoint.
When $0\le j\le n/4$ we have
$$
             \sum_d F_{j,d}+\sum_{d,a} T_{j,d,a}\ll 1/n.
 \tag{18}
$$
Indeed at a possible pair $s,d$, omit starts
$x\le2^s3^L$ at exponentially small cost. All remaining
values at $s$ are at least $3^L$, so a candidate requires
the fair barrier on the following $L$ bits by TC (14).
The first $s+L$ parity bits are uniform up to exponentially
small error even within the class, since they are in
bijection with residues modulo $2^{s+L}$ and
$2^{s+L}Q/X$ is exponentially small. The probability of
$d$ ones through $s$ and the following barrier is
$B_{s,d}p_L$ in those bits. Dropping all earlier restrictions
only increases the mass. Sum over at most $j+1$ pairs and
use (17) for the first assertion there, which holds at
every nonnegative date. This proves (18).

## 6. The total errors

For the single-date assertion about $F$ in (4), use (11)
for the small false part, (9) for the high true part,
(5) for the high candidates and (18) at short dates.
The sum of $H^*_{j,d}$ is always at most $\omega$ by (17).
This gives the uniform $o(n^{-1/2})$ bound claimed.

For the total error first note that
$$
                   \sum_{j,d} H^*_{j,d}=1-e^{-\Theta}+o(1).
 \tag{19}
$$
Sum instead over $s,d$. For any fixed small $\epsilon>0$,
the inequality $s-\nu d<n$ has binomial probability
$1-O_\epsilon(e^{-c_6 n})$ at $s\le(1-\epsilon)N$,
and $O_\epsilon(e^{-c_6 s})$ at $s\ge(1+\epsilon)N$.
For the first bound use the distance of $n$ above the
mean $\lambda s/2$, at least $\epsilon n$. For the second
use the distance below the mean, a fixed positive fraction
of $s$. In between allow a total $O(\epsilon)$ by (2).
Thus the sum is $\sum_{0\le s<N}\omega e^{-\omega s}+o(1)$
by taking $\epsilon$ small, proving (19).

The total actual false mass is $1-e^{-\Theta}+o(1)$ by §2,
since the class has total mass $1+o(1)$. On any fixed
macroscopic early band
$\epsilon cD_0\le j\le(1-\epsilon)cD_0$ the approximation
to $F$ has total absolute error $o(1)$ by §5 and (5).
By (6) or (17) the sum of its approximating masses on this
band is
$$
               e^{-\epsilon\Theta}
                          -e^{-(1-\epsilon)\Theta}+o(1).
$$
It differs from (19) by $O(\epsilon)+o(1)$. By positivity,
the actual mass of false candidates outside the band is also
$O(\epsilon)+o(1)$. Let $\epsilon$ decrease to zero. This
proves the remaining total error in (4).
In particular the false candidates concentrate on high
terminal values in total mass, without a claim of a uniform
power saving for the small false part at central dates.

## 7. Retesting the candidate and observing its height

Fix $k\ge0$. Require additionally $h(a)>L+k$.
In (4) the true part is unchanged. In (4)–(7) for the
false part and the high candidates multiply $H^*$ and the
right sides of (6), (7) by $p_{L+k}/p_L$. These assertions
hold uniformly even for $k$ varying, taking the ratio to
be zero at $k=\infty$ where the additional condition
means $h(a)=\infty$.

For fixed $k$, the high-part proof just replaces the
terminal event $\mathcal B_L$ by $\mathcal B_{L+k}$ in
(13), (14). The past windows and the factor $e^{-s\omega}$
are unchanged. Thus the predicted ratio applies. All small
false upper bounds still hold by inclusion, and the same
applies to the late and initial tails in the total-error
argument of §6. For increasing $k$, bound the retained
masses by those at a fixed large $k_0$ and use
$p_{L+k}/p_L\ll e^{-I k_0}$ from CD (9) for $k\ge k_0$.
This argument uses boundedness of the original approximating
masses in total, $O(n^{-1})$ at each date for $H^*$, and
the already proved error estimates at $k_0$. It proves
the stated uniform errors in their respective norms.

On an early date along which $j/(cD_0)\to u\in(0,1)$, among
the candidates at that date,
$$
     \frac{cd-j}{\sqrt{2j/c}}\ \Longrightarrow\ G,\qquad
     \frac{\log_2 a-(n-\lambda j/c)}{\sqrt{2j/c}}
                               \ \Longrightarrow\ \frac{\ell_c}{c}G
 \tag{20}
$$
jointly with the same standard normal $G$. In particular
$\log_2 a/n\to1-u$ in probability. For the first coordinate
use (5), (7) and the Riemann sum in §4.2. With conditional
probability tending to one the candidate is high and
$\log_2(x/X)=o(\sqrt n)$ in absolute value. For the latter
statement even the unconditional mass on $x<X2^{-\epsilon\sqrt n}$
is $o(1/n)$ for fixed $\epsilon>0$, by counting the class.
Since $\beta_d\le d/3$ at a high candidate and $d=O(n)$,
the exact formula for the input gives
$$
                \log_2 a=n-j+\ell_c d+o_{\mathbb P}(\sqrt n).
$$
This proves the second coordinate. In particular the
conditional normal limits in (20) persist at each fixed
additional horizon $k$ by the preceding ratio and CD (9).

On a central date $z_j\to z\in\mathbb R$, condition instead
on a **high** candidate at that date. If $G_z$ has the
standard normal law restricted to $(z,\infty)$ and normalized,
then jointly
$$
       \left(\frac{cd-j}{\sqrt{2j/c}},
             \frac{\log_2 a}{\sqrt{2j/c}}\right)
                \ \Longrightarrow\
       \left(G_z,\frac{\ell_c}{c}(G_z-z)\right).
 \tag{21}
$$
Indeed the threshold in §4.2 tends to $z$, and the mass
in (6) is still comparable to $1/n$. The height calculation
in (20) applies, with
$(n-\lambda j/c)/\sqrt{2j/c}\to-\ell_c z/c$.
In both (20) and (21) one may adjoin $x/X$ and
$a/(X3^d 2^{-s})$. Both converge to the **same** uniform
variable on $[0,1]$, independent of the displayed limit.
All these assertions persist for fixed additional horizon $k$.

To check the last statements, keep the same $j,L,k$ and
restrict the input to $x\le yX$ for fixed $0<y\le1$. In
(5) one can use any high threshold with logarithm between
two fixed positive multiples of $n^{1/8}$, by the identical
bounds in §§3–4. Thus use $Y_0$ unchanged at $yX$.
The only change in the main term for the high part in (3),
apart from the normalization factor $y$, is replacing $n$
in the indicator by $n+\log_2 y$. This affects $O_y(1)$
values of $d$ and costs $O_y(n^{-3/2})$ on these dates.
Consequently the conditional probabilities with the extra
input cutoff converge to $y$ times the original limiting
probabilities for any continuity interval of the first
coordinate. At a high candidate on these dates we have
$A\ge Y_0-d/3$ and $a/A=x/X+\beta_d/A$, so the last two
coordinates differ by $o(1)$. The other candidates in (20)
are negligible by §5. This proves the joint assertions.

### 7.1. A renewal correction at the initial dates

Let $\mathcal R$ denote the strict record event for the
additive walk at the last position, as in TC (15), including
the empty word as a record. Write
$$
       U_{s,d}=\mathbb P_{s,d}(\mathcal R),\quad
       U_c(j)=\sum_d U_{j-(c-2)d,d},\quad
       \widehat H_{j,d}=p_L e^{-\omega s} U_{s,d}
                           \mathbf1_{\{j-\ell_c d<n\}} .
$$
Use zero for impossible clock data. Then
$$
          \sup_{j\ge0}\sum_d|H_{j,d}-\widehat H_{j,d}|
                                      =o(n^{-1}).
 \tag{22}
$$
Uniformly over all integers $j\ge0$,
$$
 \sum_d H_{j,d}=p_L U_c(j)e^{-2\omega j/c}
          \overline\Phi\!\left(\frac{\lambda j-cn}
                                  {\ell_c\sqrt{2j/c}}\right)
                                   +o(n^{-1}),
 \tag{23}
$$
where the normal tail is one at $j=0$. In both (22) and
(23) one may use the full mass or the false mass for
$0\le j\le(1-\epsilon)c D_0$ with fixed $0<\epsilon<1$.
Under the additional test of §7 multiply the leading terms
by $p_{L+k}/p_L$, uniformly also in $k$.

The factor $U_c(j)$ is the renewal mass at cost $j$ of
successive strict descending ladder times of the reference
walk, charging each bit $1+(c-2)B_i$. In particular
$$
               U_c(0)=1,\qquad
               U_c(j)=2/(c\mu)+O(e^{-c_7 j})
 \tag{24}
$$
for some $c_7>0$. Indeed these costs strictly increase
along the path, so there is at most one time at each cost.
The cost $D'$ of the first descending ladder interval has
an exponential tail by CD (9), since $D'\le2\tau$.
Its mean is $c\mu/2$ by summing the expected cost at
step $i$ on $\{\tau\ge i\}$, an event determined by the
preceding bits. Its law gives positive mass to 1.
Independence after stopping gives the generating function
$(1-\mathbb E z^{D'})^{-1}$ for the renewal masses.
The only zero of the denominator on $|z|\le1$ is 1,
since equality to one forces $z^{D'}=1$ almost surely
on the boundary. This is a simple zero. Subtracting
$2/(c\mu(1-z))$ leaves an analytic function on a disk
of radius greater than one, proving (24).

Whenever $j\to\infty$ we have
$$
                 \sum_d |U_{s,d}-B_{s,d}/\mu|=o(1).
 \tag{25}
$$
For $|cd-j|\le K\sqrt j$ the bridge conditional probability
of $\mathcal R$ tends uniformly to $1/\mu$. Use the last
$\lfloor s^{1/4}\rfloor$ bits first, where the likelihood
ratio to fair bits is $1+o_K(1)$ uniformly over assignments.
This follows by the same binomial expansion as in §4.1.
Longer suffixes with nonnegative increment have probability
$O_K(\sqrt s\exp(-I\lfloor s^{1/4}\rfloor))$ by the fair
tail and conditioning. Now use TC (21). The complementary
sum over $d$ is $O(e^{-c_8 K^2})$ by the Gaussian estimate
in (17), with $j$ as scale since $j/2\le s\le j$.
This proves (25). Thus (5), (6) and (24) suffice for (22),
(23) if $j/n$ is bounded below by any positive constant.

It remains to treat sequences $j=o(n)$. Take fixed $k\ge0$
first. For $x>X^{1/2}$ every value up to this date exceeds
$3^{L+k}$ and $Y_0$ for large $n$. The first $j+L+k$ bits
are uniform up to an exponentially small error by the parity
bijection, as in (18). By TC (14), (15) the event of the
first failed test at $s$ with these clocks and the additional
terminal requirement is exactly $\mathcal G$ on the first
$s$ bits followed by the barrier through $L+k$ at $s$.
The strict record property makes every required earlier
descent available by time $s$, also when $s<L$. The two
tests use disjoint bits. The resulting fair mass at the
pair is $p_{L+k}\mathbb P_{s,d}(\mathcal G)$.
True candidates here cost exponentially little, since the
same parity comparison permits a terminal test through
$\lfloor n/8\rfloor$ and a union bound over $s\le j$.

At fixed date the different pairs are disjoint in one fair
sequence, as in (17). The sum of losses from replacing
$\mathcal R$ by $\mathcal G$ is therefore at most $j p_L$,
by a union bound on all earlier barrier starts in that
sequence. The factor $e^{-\omega s}$ differs from one by
at most $j\omega$, and the indicator in $\widehat H$ is one.
Together these errors cost $o(1/n)$ after multiplication by
$p_{L+k}$. This proves (22) at these dates. The normal tail
in (23) tends to one and $e^{-2\omega j/c}=1+o(1)$, proving
(23) as well. Monotonicity and CD (9) extend the fixed-$k$
conclusions uniformly as in §7. Every sequence of dates
has a subsequence in one of the two ranges just considered.
This proves the uniform assertions.

Consequently (20) also holds when $j\to\infty$ and $j=o(n)$.
Use (25) and the Riemann sum with scale $j$ in §4.2. For
the input cutoff $x\le yX$ with fixed $0<y\le1$, the
initial-date comparison just proved is unchanged except
for the factor $y$. This gives joint convergence of $x/X$
to an independent uniform variable, hence
$\log_2(x/X)=O_{\mathbb P}(1)$ even for very slowly growing
$j$. The affine identity proves the height assertion in (20).
At a fixed date $j$ the limiting conditional probabilities
of the second clock are $U_{s,d}/U_c(j)$, with the same
independent uniform input coordinate.

## 8. Sources and scope

For the true minimum law and its periodic profiles see
[ML](minimum-local-time.md) and
[All dates](all-dates.md). The supplementary ingredients
are [LD](local-descent.md), [CD](critical-descent.md),
[TC](terminal-cap.md), [RC](record-cuts.md) and the
mixed projection of [Window comparison](window-comparison.md).
For the published mixing antecedent see
[T. Tao, *Almost all orbits of the Collatz map attain almost
bounded values*](https://doi.org/10.1017/fmp.2022.8).
The earlier central profile and the new early contribution
describe different sizes of individual dates. In particular
a central local limit with only an $o(n^{-1/2})$ remainder
would give no relative information on (7). The present laws
are distributional paper results for an input-dependent
finite test. They give no universal upper bound on the date
of the first visit to 1 and make no claim of priority.
