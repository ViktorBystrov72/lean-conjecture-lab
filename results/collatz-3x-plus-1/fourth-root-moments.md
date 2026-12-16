# Fourth-root moments on Collatz first-arrival layers

## 1. The two signs of the centered count

Use $T(2x)=x$, $T(2x+1)=3x+2$,
$$
  y_i=T^ix,\quad B_i=y_i\bmod2,\quad u_i=\sum_{j<i}B_j,\qquad
  S_i=2u_i-i,\quad W_i=3^{u_i}2^{-i},\quad Z_i=y_i-W_i x .
$$
At the first occurrence of the global minimum $a=m(x)$ write
$s$ for the number of shortcuts and $d=u_s$. Let
$\nu=\log_2 3$, $\lambda=2-\nu$, $c\in\{2,3\}$,
$\ell_c=c-\lambda$ and $J_c=s+(c-2)d$. The clocks count
shortcuts and ordinary steps respectively. Consider the two
samples of [Occupation moments](occupation-moments.md), OM.

* At a **pair**, prescribe a fixed $a$ with $m(a)=a$ and
  $3\nmid a$, $d\to\infty$, $|s-2d|\le C\sqrt d$. Put
  $X=a2^s3^{-d}$. A fixed interval restriction on $Z_s$
  retaining positive limiting mass is allowed.
* At a **date**, take $1\le x\le X$ and prescribe
  $J_c=j$, $|j-(c/\lambda)\log_2 X|\le C\sqrt{\log_2 X}$.
  Take all minima together or fix $a$ as in the first sample.

Put $n=\log_2 X$, so $s\asymp n$ on both populations. Give
these starts equal weight, optionally in any prescribed class
modulo an odd $Q\le X^\kappa$ for sufficiently small fixed
$\kappa>0$. In particular at $a=1,s=2d$ the interval $Z_s<b$
gives the layer $\mathcal D_d(b)$ of
[Full clock law](full-clock-law.md), FCL, $0<b\le1$.
The main balanced layer $\mathcal D_d$ uses $b=1/4$.

For intervals $I\subset[0,s)$ of input positions use
$$
 \begin{split}
      V(I)&=\#\{i\in I:S_i=0\},\\
      V_B(I)&=\#\{i\in I:S_i=0,\ Z_i<B\},\qquad M(I)=V_1(I).
 \end{split}
$$
The subscript $B$ on a count is a threshold. In particular
$M$ counts the exact predictions $u_{2k}=k$,
$T^{2k}x=\lceil x(3/4)^k\rceil$. Let $F(B)=\Pr(Z^\infty<B)$
for the stationary correction in
[Local time](local-time.md), LT (6), $p=F(1)\in(0,1)$.
For an additive interval statistic $D$ write
$\|D\|_{\rm int}=\sup_I|D(I)|$ and $D_s=D([0,s))$ when
there is no ambiguity. For the maximal **positive** increment
write $\sup_I D(I)_+$, with $v_+=\max(v,0)$.
Finally put
$$
     J_s^*=\max_{i<s}\min\{k\ge1:y_{i+k}<y_i\},
$$
the longest wait for a strict descent before the minimum.

**Theorem 1.** For all fixed $r>0$ the following quantities
have bounded $r$th moments, with one sufficiently small
$\kappa>0$ independent of $r$.
$$
 \begin{array}{ll}
 \displaystyle
 s^{-1/4}\sup_I (M(I)-pV(I))_+ ,                                  &(1)\\[2mm]
 \displaystyle
 s^{-1/4}\|M-(p/F(B))V_B\|_{\rm int},
                \qquad 1\le B,\quad\log B=O(n^{1/4}),            &(2)\\[2mm]
 \displaystyle
 s^{-1/4}\mathbf1_{\{J_s^*\le C_0 n^{1/4}\}}\|M-pV\|_{\rm int},
                   \qquad C_0>0\text{ fixed}.                   &(3)
 \end{array}
$$
The threshold $B$ may vary with $n$ and the prescribed sample
parameters. In particular (1) and (2) use the full sample.
For (3) one can equivalently take a conditional distribution
if the event retained has probability bounded away from zero.
Section 6 gives an individual-orbit criterion for the missing
negative sign without either restriction.

Here are the limiting laws. Assume the appropriate standardized
endpoint tends to $z$, namely $(2d-s)/\sqrt s$ at a pair and
$(\lambda j-cn)/(\ell_c\sqrt{2n/\lambda})$ at a date.
Let $L^0_t$ denote the occupation density at zero through $t$
of a Brownian bridge from zero to $z$ on $[0,1]$. Use the
variance $\sigma^2$ of [Cut fluctuations](cut-fluctuations.md),
CF (6), and an independent standard Brownian motion $\widetilde W$.
Let $\mathcal H(t)=\sigma\widetilde W(L_t^0)$.
For processes use the interpolated prefix values at times $i/s$.

* The positive increments in (1) have the limit given by
  $\mathcal H$, including all fixed moments. In particular
  $$
   \lim s^{-r/4}\mathbb E[(M_s-pV_s)_+^r]
         =\tfrac12\sigma^r\mathbb E|G|^r\,\mathbb E[(L_1^0)^{r/2}]
   \tag{4}
  $$
  at a pair, where $G$ is standard normal. At a date place
  $s^{-r/4}$ inside the expectation.
* In (2) assume further $B\to\infty$. Then the process
  $s^{-1/4}(M-(p/F(B))V_B)$ tends to $\mathcal H$, with
  convergence of every fixed norm moment. With the original
  coefficient $p$ in place of $p/F(B)$ and
  $B/s^{1/4}\to b\in(0,\infty]$ the process instead tends to
  $$
                \mathcal H(t)+\frac{p}{b\log(27/16)}\,L_t^0.
   \tag{5}
  $$
  At a date the scaling of the deterministic $B$ here uses
  $s/(2n/\lambda)\to1$ in probability.
* If one retains $J_s^*\le L$ for a deterministic
  $L\le C_0 n^{1/4}$ at or above the transition band of
  [Critical descent](critical-descent.md), CD (2), the
  original two-sided process $s^{-1/4}(M-pV)$ tends to
  $\mathcal H$ with convergence of every fixed norm moment.
  Here $L-l_d$ is bounded below on a pair, and one uses
  $l_{n/\lambda}$ on a date. A fixed sufficiently large
  multiple of $\log n$ retains probability tending to one.
  The same moment convergence holds on $\mathcal D_d$ after
  the all-subinterval restriction FCL (4) at its stated
  sufficiently large constant.

All process limits are joint with the path and local times
of CF (3). The moment assertions apply also to continuous
tests with polynomial growth in the indicated norms, using
OM for the path and field. At $z=0$ the second moment limit
in (4) is $\tfrac12\sigma^2\sqrt{\pi/2}$. The two-sided
second moment is $\sigma^2\sqrt{\pi/2}$ in (2) with
$B\to\infty$ and coefficient $p/F(B)$, and in the indicated
conditional law of (3). We do not infer the latter two-sided
moment on every untrimmed sample with the original centering.

Section 5.1 localizes the remaining difficulty. Up to a
remainder vanishing in every fixed moment, one can restore
the original two-sided limit with moment convergence by
subtracting just the visits **after a particular record**
from the centering count, including that record. Section 6
gives exact criteria on individual orbits for omitting this
change, including on each $\mathcal D_d(b)$.

## 2. What can happen after a low record?

At any time $i$ up to the first minimum, the relative
multiplier satisfies
$$
      1\le\frac{y_i}{xW_i}
        =\prod_{j<i:\ B_j=1}\left(1+\frac1{3y_j}\right)<2 .
 \tag{6}
$$
The upper bound follows by monotonicity and
[Minimum local time](minimum-local-time.md), ML (14).
Take any cut before or at the minimum with value $v$.
On the subsequent segment, at any one fixed integer level
$S_i=h$, we have
$$
 \begin{split}
  \#\{i\text{ on the segment}:i<s,\ S_i=h,\ Z_i<B\}
                      &\ll 1+\log v+\log B\qquad (B\ge1),\\
  \#\{i\text{ on the segment}:i<s,\ S_i=h\}
                      &\ll 1+\log v+J_s^* .
 \end{split}
 \tag{7}
$$
The second estimate uses the cut as a starting point for
successive descents. No additional hypothesis on $v$ is
needed for these two deterministic estimates.

Indeed through the first odd input from $v$ there is at
most one visit to that level. If the odd input occurs it is
at most $v$. Thereafter $Z_i/y_i\ge1/(3v+1)$ by (6).
A counted mark forces $y_i<(3v+1)B$. Also $y_i\ge2$
before the minimum, and $xW_i>y_i/2$. At the given level
$$
           xW_i=x\,3^{h/2}(\sqrt3/2)^i
$$
decreases by a factor at most $3/4$ between successive visits.
The first estimate of (7) follows. For the second, from the
cut follow the first strict descent repeatedly until reaching
the minimum. All the starting values of these pieces are at
most $v$ and their lengths are at most $J_s^*$. The affine
updates obey $T(y)+1\le(3/2)(y+1)$, hence all intervening
values are at most $(v+1)(3/2)^{J_s^*}$. Apply the same
geometric bound.

These arguments also apply if one restarts the affine
correction at an earlier cut with any nonnegative value
instead of its actual value. The path and parities in this
statement are kept unchanged. For the first bound a zero
restart maximizes the count, and (6) holds on the shortened
segment from that restart. For the second the correction is
irrelevant.

## 3. Centered counts before the first failing record

We give a moment estimate uniform in the level, in the sense
of a bound for each prescribed level with the same constant.
It does not take a maximum over levels. This distinction avoids
a logarithmic loss. For the record cut use the first strict
record $v$ failing [Record cuts](record-cuts.md), RC (8),
as in OM §3. Use $s',D$ for the shortcut and odd counts to
that record, $L_v=1+\log_2 v$. The initial value is counted
as a record. We will use $s'\le C n$, $D\asymp n$ and
$L_v\le 2n^{1/8}$. For fixed $h$ and $b>0$ on this prefix put
$$
     D_{h,b}(I)=\sum_{i\in I}\mathbf1_{\{S_i=h\}}
                                   (\mathbf1_{\{Z_i<b\}}-F(b)).
$$
Allow also the following restarts. Choose any point of the
prefix and compute the marks from there with any initial
correction in $[0,n^K]$, $K>0$ fixed. Let $\mathcal T_b$
denote the supremum of the absolute interval sums on this
prefix over all such restarts and intervals following the
restart, including the original path. The same fixed $h$
is used in every sum.

**Prefix estimate.** At fixed $s',D,v$ as above, in a class
modulo odd $Q\le e^{\kappa_r n}$, for each fixed $r\ge1$
one has
$$
 Q\sum_x (1+n^{-1/4}\mathcal T_b)^r
     \ll_{r,K} \frac{2^{s'-\nu D}}{\sqrt D}\,L_v^{C_r}
             \qquad(b>0).
 \tag{8}
$$
The sum uses starts with this first failing record and pair.
If $b=b_n\to\infty$, the same estimate for
$(n^{-1/4}\mathcal T_b)^r$ has an extra factor $o(1)$,
uniformly in the other parameters. One sufficiently small
exponent for each prescribed $r$ suffices here. We will use
it at $Q=1$ and, for the last assertion, at one fixed order
in the full class range.

### 3.1. Adding a time coordinate in the block estimate

Use the positive measure $\mathcal N$ of OM (3) on $D$
inverse letters $g_i$ with prescribed total $t$. As there
$U_j=\sum_{i\le j}g_i$. For a block
$I=(b_0,b_0+l]$, $b_0\ge C_0 L_v$, $1\le l\le\eta b_0$,
write $U_I$ for its total. We use an extension of OM (4)
to a function $f$ of the block and a time coordinate $w$,
bounded between zero and $(1+U_I)^P$ for fixed integer $P$.
If $b_0+l\le3D/4$ take $w=U_{b_0}$. Otherwise take
$w=t-U_{b_0+l}$. Then for each fixed $A>0$
$$
       \mathcal N(f)\ll_{P,A}
       L_v^2\sup_w\mathbb E_{\rm iid} f(w,g_I)+L_v b_0^{-A}.
 \tag{9}
$$
The expectation uses independent geometric letters on the
block alone. In this formula $\eta$ and the allowed modulus
exponent may be decreased for $P,A$.

To justify (9) start the lifts of OM §2.2 at
$q_0=\min(b_0,\lfloor D/4\rfloor)$. The bound at this
initial depth follows from OM (6). In the first case
expose letters through $b_0$ and then the block, leaving
at least $D/4$ letters to meet the prescribed total at cost
$O(D^{-1/2})$. In the second case $b_0>D/2$ for small
$\eta$. Expose through $q_0$, then the letters strictly
after the block and then the block. There are at least
$D/4$ unused letters between $q_0$ and the block to pay
for the total. Thus the first term on the right of (9)
works in both cases.

In a lift expose the same final string of the free group
as in OM §2.2. Include the one new boundary sum if internal
to the group, using the fixed vector of totals allowed by
[Window comparison](window-comparison.md), WC §3.1.
The weight is determined by the prefix, the observed labels
and the subsequent letters. The bound (8) of OM on its
size after integration over the latter letters is unchanged
since its envelope uses just $U_I$. At depths $q\le D/2$
one can still leave $D/4$ later letters for that **envelope**
regardless of the value of the new coordinate. The transfer
is applied after taking absolute values on the labels, as
in WC (9), so the dependence of the weight on the earlier
prefix does not require a bound on the number of those
prefixes. We have $q_0\gg b_0$, now with $b_0\le 5q$
at subsequent depths. In the second case of the disclosure
rule use the last $\lceil6\eta q\rceil$ letters instead of
$\lceil4\eta q\rceil$, decreasing $\eta$ accordingly. The
remaining estimates OM (7), (8) give the second term in (9).

We also use, for $C_0 L_v\le b_1\le D/4$,
$$
             \mathcal N((1+U_{b_1})^P)
                      \ll_{P,A} L_v^2 b_1^P .
 \tag{10}
$$
This is the proof of OM (5) with starting depth $2b_1$.
At that depth cut at $U_{2b_1}\le C_1 b_1$ and apply OM (6).
The complementary geometric tail after the factor $3^{2b_1}$
is exponentially small for $C_1$ sufficiently large. The
subsequent lift errors are the same as there since the block
is already in the restricted prefix.

### 3.2. Fair estimates uniform in the mark threshold

In a stationary chain of corrections at returns to a fixed
level in fair bits, let $X_j$ be the mark and
$f_b(X_j)=\mathbf1_{\{X_j<b\}}-F(b)$. For every fixed $r\ge1$
and $m\ge1$, in either order of reading,
$$
 \left\|\max_{l\le m}\left|\sum_{j=1}^l f_b(X_j)\right|\right\|_r
                     \le C_r(b)\sqrt m ,
 \qquad
 \sup_b C_r(b)<\infty,\quad C_r(b)\to0\quad(b\to\infty).
 \tag{11}
$$
The uniform bound is [Visit concentration](visit-concentration.md),
VC (5), §3.2. We explain the vanishing factor. For forward
reading approximate $X_j$ using the last $u$ excursions as
in CF (5). The probability of a threshold disagreement is
$O(\rho^u)$ for some $\rho<1$ independently of $b$, by the
uniform concentration estimate LT (8). The centered truncated
rewards are $u$-dependent. For the difference between
successive centered approximations, split into $u+1$ residue
classes, each a sequence of independent centered variables.
For $m\ge u+1$, the maximal $L^2$ norm of their summed
prefixes is at most $C\sqrt{(u+1)m}\rho^{u/2}$ by Doob's
inequality. The same bound for $m<u+1$ follows by the
triangle inequality. Summation gives an arbitrarily small
error relative to $\sqrt m$ uniformly by fixing $u$ large.
For fixed $u$ the centered truncated reward tends to zero
in $L^2$ as $b\to\infty$, and the same decomposition proves
the vanishing factor. Reverse the finite sequence, bounding
each backwards sum by the difference of two forward sums.
Interpolation with the uniform higher moments from VC (5)
proves (11).

Let $k=\lceil C_k\log n\rceil$ and in any block use
$Z_i^{[k]}$ built from the preceding $k$ bits within that
block, omitting positions with fewer such bits. Let $F_I$
be the maximum absolute partial-interval sum of the resulting
centered rewards at $h$ on the block. The time coordinate
in (9) fixes the level relative to one endpoint. Indeed the
right endpoint has forward height $2D-s'-2b_0+U_{b_0}$.
The left endpoint height is also known from the letters
strictly after the block in reverse order, their total,
and the given initial halvings. The resulting estimates are
uniform for both conventions.

For $c n^{1/8}\le l\le C n$ and $k$ sufficiently large in
the indicated logarithmic scale,
$$
       \sup_w\mathbb E_{\rm iid} F_I^r
                 \ll_r l^{r/4}+(\log n)^r .
 \tag{12}
$$
If $b=b_n\to\infty$ the first term has an extra factor $o(1)$.
Here and in applying (9) we keep a fixed value of $w$
before averaging the block letters.

To verify this, at length $j=U_I\le3l$ the forward block
has mass $2^{-j}$ on each string with $l$ ones and first
bit one. Drop this last requirement for a nonnegative
upper bound. The relative level is now determined by the
chosen endpoint convention, $w$ and $j$. On each half
apply the fair-law argument of
[Stopped local time](stopped-local-time.md), SLT §§3.1–3.2,
at twice the desired moment order. In the first half couple
at the first visit, paying $O(\log n)$ initial rewards as
there. In the second read from the fixed endpoint using
stationary marks. All concentration and approximation
bounds there are uniform in $b$ by LT (7)–(9).
The argument bounds the maximum over intervals as well,
since any interval sum is a difference of prefixes and
the estimates SLT (9) use their maximum. For $b_n\to\infty$
use (11) in place of the stationary bound in SLT (9).
The same Cauchy–Schwarz summation over the random visit
count gives the vanishing factor, with the initial logarithmic
cost unchanged.

For each half the unconditioned endpoint estimate SLT (13)
gives the factor $O(j^{-1/2}e^{-c(2l-j)^2/j})$ on these
moment bounds. In the second half include its $k$ preceding
bits in the exposed part. The sum of the factors over
$l\le j\le3l$ is bounded. The tail $U_I>3l$ costs
$O_r(e^{-c' l})$ by the geometric tail and the trivial
bound $F_I\le U_I$. This proves (12).

### 3.3. Joining the blocks

Discard temporarily the first $b_1=\lceil C_2 n^{1/8}\rceil$
letters in reverse order, where $C_2$ is sufficiently large
for (10). They form the **final** part of the forward path.
Partition the remaining letters into blocks starting after
$b_0=b_1$ and increasing the starting index by
$\lfloor\eta b_0/4\rfloor$ each time. Merge the last shorter
remainder with the preceding block. Thus all lengths lie
between $c_\eta b_0$ and $\eta b_0$ for large $n$, and the
starting indices grow geometrically.

Except for $\mathcal N$ mass smaller than any prescribed
inverse power of $n$ we have the following two properties
on every block.

1. Every contained interval of length $l_0=\lceil C_3\log n\rceil$
   has multiplier at most $e^{-c l_0}$ for fixed small $c>0$.
2. Each $Z_i^{[k]}$ computed inside a block stays at distance
   greater than $n^{-D_0}$ from $b$, where $D_0$ is any
   sufficiently large fixed number and $C_k$ is chosen last.

Indeed the two failures in independent letters have arbitrarily
small inverse power probability. For example read the reverse
fair word through $3l$ positions before stopping, testing all
windows, and use SLT §3.1 with the general threshold and the
geometric tail. A reversed window gives the same fair law
for its bits in forward order. Apply (9) to each failure with
a sufficiently large $A$, using $b_0\gg n^{1/8}$. Sum over
the blocks. The modulus exponent is chosen for these finitely
many accuracy requirements.

On the portion before the discarded end the multiplier of
every interval of length $j$ is at most $n^{C_4}e^{-c'j}$
for some $C_4$ and $c'>0$. To see this first use all
complete $l_0$-pieces in each block. Every whole block has
length $\gg n^{1/8}$, so the trivial cost $(3/2)^{l_0}$
of its remainder is absorbed by decreasing the decay rate.
Only the two partially used blocks then contribute polynomial
losses. The initial halvings only decrease multipliers.
By the affine expansion, every correction started anywhere
in this portion at a value in $[0,n^K]$ is polynomially
bounded. After $k$ steps the contribution from the correction
$k$ positions earlier is below $n^{-D_0}$ by increasing
$C_k$. The true and truncated tests therefore agree whenever
all $k$ positions are after the restart and within the block.

Write $l_{\rm in}=s'-t$ for the initial halvings. We have
simultaneously over the allowed restarts
$$
         \mathcal T_b\le
      l_{\rm in}+U_{b_1}+O((\log n)^2)+\sum_I F_I .
$$
On the exceptional set use $\mathcal T_b\le C n$.
By (9), (10), (12), Minkowski and
$\sum_I l^{1/4}\ll n^{1/4}$, for any fixed $r\ge1$
$$
    \|\mathcal T_b\|_{L^r(\mathcal N)}
          \ll_{r,K} L_v^{C_r}
                  (l_{\rm in}+n^{1/8}+(\log n)^2+n^{1/4}).
$$
For real $r$ one can use a larger integer order and the mass
bound OM (3). When $b_n\to\infty$ the last term has a uniform
$o(1)$ factor. The geometric sum over $l_{\rm in}$ is the
one in OM (12), since each word at fixed $t$ has weight
$2^{-t}$ and its odd start belongs to the class obtained
by dividing out $2^{l_{\rm in}}$. The factor at each
$l_{\rm in}$ when passing from $\mathcal N$ to $Q$ times
counting measure is $2^{s'-\nu D}2^{-l_{\rm in}}/\sqrt D$.
This proves (8), including its last assertion.

## 4. From the prefix to full samples

Apply the record decomposition of OM §§3–4. Outside counts
smaller than every inverse power of $n$ in the $Q/X$
normalization, the first failing record satisfies
$$
                L_v\le2 n^{1/8},\qquad D\asymp n,\qquad
                s'\le C n .
 \tag{13}
$$
For clarity, very large failures $v>X^{\epsilon_0}$ cost
a power saving in $X$ even after paying a small power $Q$,
by OM (13). Discard also $x<X^{3/4}$ and the initial parity
exception of ML §2.3. For smaller failures $D\gg n$ on the
retained paths. OM (12) at a fixed order, with
$\epsilon_0$ sufficiently small, and OM (13) discard the
range $v>2^{n^{1/8}}$ with a saving smaller than every
inverse power. This last use only needs the count bound,
and holds for one fixed exponential modulus range.

Write $r_v$ and $e_v$ for the remaining clocks from $v$
to its first global minimum. On a pair the prefix clocks
$s'=s-r_v$, $D=d-e_v$ are fixed. On a date the prefix
date $j'=j-J_c(v)$ is fixed. In both cases by OM (11)
$$
      2^{s'-\nu D}\le C X/v .
$$
On a date sum these powers geometrically over $D$, since
$s'-\nu D=j'-\ell_c D$. Finally the failing values satisfy
$$
    \sum_{v\ {\rm failing}}\frac{L_v^A}{v^{1-\epsilon_0'}}<\infty
 \tag{14}
$$
for every fixed $A$ and some small $\epsilon_0'>0$, by OM
(13). The denominators $Q$ times the sample sizes are
$\gg X/\sqrt n$ by ML (3), (15). In particular the record
$v$ is tight, and moments of every fixed power of $L_v$
on (13) are bounded.

Use (8) for the part up to $v$. After $v$, (7) bounds
the positive discrepancy by $O(L_v)$, the absolute
discrepancy in (2) by $O(L_v+\log B)$ and that in (3)
by $O(L_v+n^{1/4})$ on its indicated event.
Splitting any interval at the mark and summing (8) with
(14) proves (1)–(3) with an exponential range for each
fixed order. In particular all fixed orders are valid
at $Q=1$.

We also obtain, as $B\to\infty$,
$$
             s^{-1/4}\|V_B-F(B)V\|_{\rm int}
                                 \ \longrightarrow\ 0
                                      \quad\text{in probability}.
 \tag{15}
$$
For the prefix use (8) at one fixed order with its vanishing
factor. For the remaining part use tightness of $v$.
For bounded $v$ the deterministic times $r_v$ have a finite
maximum by well-ordering alone. No estimate on how this
maximum grows is needed here. This step proves convergence
in probability, and gives no bound on unrestricted moments
of the unmarked remainder at this scale.

## 5. Uniformity in the order and moment convergence

We explain the single choice of the exponent in (1)–(3).
As in OM §6, use mass $Q\sqrt n/X$ per start, before
normalizing. For an upper bound first drop the optional
terminal interval or minimum restriction on a date.
On a pair keep its fixed minimum. The normalization by the
retained positive fraction costs only a constant.

Choose $m_2=\lfloor n/8\rfloor$ and $m=\lfloor c_1n\rfloor$
much smaller. Split the path at $m$. Outside exponentially
small exceptional mass the minimum is strictly after $m_2$,
by $x>X^{3/4}$ and $m(x)<X^{1/4}$ as in OM §6.1.
On each piece take the corresponding statistic of (1),
(2) or (3), at the original level zero and divided by
$n^{1/4}$. Use the absolute interval supremum for (3)
under its restriction. The second piece uses relative
level $-S_m$ and takes the supremum over initial corrections
$z\in[0,n^K]$ at that cut. Denote the two bounds by $F_1,F_2$.
For any required inverse power cost we can choose fixed $K$
so that $Z_m\le n^K$ outside that cost, since for fair bits
$\mathbb E Z_m=m/4$ and the first $m$ bits have exponentially
small comparison error by the parity bijection. There the
full statistic is bounded by a constant times $F_1+F_2$.

For each $P\ge1$ compare the integrals of
$\min\{(1+F_i)^P,n\}$ with $Q=1$. Use
[Prefix projection](prefix-projection.md), PP (2), (7a),
at saving exponent 6 with $m_2$ and the first $m$ bits
disclosed for $F_1$, and at cut $m$ for $F_2$. Choose
$c_1$ sufficiently small for the first disclosure and then
$\kappa$ for both comparisons. At the second cut the supremum
over $z$ is a function of the retained level and suffix,
and the comparison bound is independent of $K$.
The first-minimum and clock tests are made exactly as in
OM §6.1. For (3) require the descent bound on the remaining
path from the cut. Violations before the cut cost
$O(n^{-8})$ under $Q/X$, since they imply a positive
barrier of length $\lfloor C_2\log n\rfloor$ before or
across the cut on the retained large starts. Choose $C_2$
sufficiently large for the fair binomial estimate, using
$\lfloor C_2\log n\rfloor<C_0 n^{1/4}$ eventually.
The shortcut comparisons follow from
[Terminal cap](terminal-cap.md), TC (14), and the parity
bijection covers the additional logarithmic bits. All these
errors absorb the cost $n^{3/2}$ of the truncated integrals.

The $Q=1$ integrals are bounded by §4. Indeed $v$ occurs
after $m_2$ on (13) with the initial exceptions removed, and
(8) and (7) already include the allowed restarts. We now
show that, for each $\beta>0$ and each required $A>0$,
the mass where $F_1+F_2>n^\beta$ is $O(n^{-A})$ without
any further dependence of $\kappa$ on $A,\beta$.
For $F_1$ use the fair first $m$ bits even before restricting
the sample. Apply SLT §3 at arbitrarily high fixed orders
for the centered marks at thresholds 1 and $B$, uniformly
by LT (8) and VC (5). For (2) the unmarked counts cancel
since the two centering constants are $p$ and $F(B)$.
The fair bounds use only the first-half forward argument
there. They imply the assertion by Markov, including
the extra $\sqrt n$ factor.

For $F_2$ use $r=u_m$, $y=T^m x$, $U=2X3^r2^{-m}$.
Discard $|2r-m|>n^{2/3}$ and $Z_m>n^K$ with sufficiently
small mass as above. We have $\log U\asymp n$ and the
possible starts at fixed $r,y$ satisfy
$$
             (Q/X)\#\{x\}\le 2n^K/U+Q/X\ll n^K/U
 \tag{16}
$$
by the interval length $n^K2^m3^{-r}$ and
$Q3^r2^{-m}\le1$ for small fixed $\kappa$.
Under the unrestricted mass $1/U$ on $y\le U$ consider
only those suffixes ending at their first minimum by
$C n$ steps, as required by the sample. In (3) keep the
descent bound there. Use the first failing record $v$
from $y$. By RC §4.2 and the parity bound we may discard
$L_v>2n^{1/8}$, $y<U^{3/4}$ and an initial parity exception
at less than any inverse power cost. Thus (13) is valid
for the new prefix from $y$. For each of its $O(n^2)$
clock pairs and each $v$, apply (8) at $Q=1$ with the
prescribed level $m-2r$ and any sufficiently high order
$P'$. The remainder after $v$ has the bound (7) appropriate
to (1), (2) or (3), also for the restarted marks.
As $2^{s'-\nu D}\ll U/v$, the resulting unrestricted
moment integral for $F_2$ is $O_{P',K}(n^2)$ by (14).
This estimate pays no modulus cost. Choose $P'$ after
$K,A,\beta$ so that Markov at $n^\beta/2$ pays also for
(16), the $O(n)$ choices of $r$, and the $\sqrt n$
normalization. This proves the rare-event assertion.

Take $\beta P<1$. Off these rare sets the bounded truncations
are inactive for large $n$. On them use the trivial
$O(n^{3/4})$ bound for the normalized statistic, requesting
a sufficiently high power for their probabilities. This
proves the common range of (1)–(3).

By CF (3), §8 and PP §5, $s^{-1/4}(M-pV)$ converges
in law to $\mathcal H$ on the indicated pairs and dates.
At the transition CD §§6, 8 and PP §5 give the same limit
under the absence of longer waits. For a date apply those
estimates at the finitely many retained pairs in ML §4,
then the tail bounds there. On those pairs $d\sim n/\lambda$,
$s\sim 2n/\lambda$ and the no-failure probability is
$e^{-2np_L/(\lambda\mu)}+o(1)$, uniformly bounded below
in the band, with $p_L,\mu$ as in CD (1). The limit does
not change if $L-l_d$ tends to $+\infty$, since the discarded
fraction vanishes by CD (3). Subsequence selection handles
the whole stated range. In the FCL (4) case every length
$C_3\log n$ interval has multiplier at most $1/2$ for
sufficiently large $C_3$. By (6) this gives an actual strict
descent. Positions nearer the end descend by the minimum
itself. Thus (3) applies and this event has probability
tending to one.

Equation (15) gives the weak limit in (2) since
$F(B)\ge p$. For (5) write
$$
   s^{-1/4}(M-pV_B)
      =s^{-1/4}(M-pV)-p s^{-1/4}(V_B-F(B)V)
        +p\,s^{1/4}(1-F(B))\,V/\sqrt s .
 \tag{17}
$$
The last coefficient uses the tail in §7 below.
For moment bounds use (2) and the difference between its
centering coefficient and $p$, bounded by $O(1/B)$,
together with OM (1). The joint limits and all indicated
moment convergences now follow by uniform integrability.
At time one the law is conditionally centered normal with
variance $\sigma^2 L_1^0$ for the unshifted limit. This
gives (4), including the factor $1/2$. At $z=0$ the local
time has mean $\sqrt{\pi/2}$ by ML §6.

### 5.1. The remaining contribution comes from one deterministic suffix

Use the first failing record $v$ of §3 and its time $s'$.
Let $J_{\rm pre}$ denote the longest wait for a strict descent
at a strict record before $s'$, with empty maximum zero.
The next strict record occurs by $s'$. We first show that
with one fixed positive exponent in $Q\le X^\kappa$,
$$
            \Pr(J_{\rm pre}>t)\le C n^C e^{-c t}
                          \qquad (t\ge1).
 \tag{17a}
$$
It suffices to take $C_1\log n\le t\le C_2 n$ with
$C_1$ large and $s\le C_2 n$, increasing the polynomial
factor for smaller $t$. Any earlier strict record $w$
passes RC (8), so $h(w)>t$ implies $w>2^t$, where
$h(w)=\inf\{j\ge1:T^jw<w\}$. Take $l=\lfloor c_1 t\rfloor$
with $c_1>0$ small enough that $3^l<2^t$ and $l\le n/4$.
Then $h(w)>t$ requires a positive additive barrier through
$l$ bits by TC (14). Its fair probability is $O(e^{-c_2t})$
by the final binomial tail.

Here is an elementary count at these high records. For
ordinary starts $y\le U$ with $\log_2 U\asymp n$, the
number reaching $w$ as a strict record by $C_2 n$ steps
is $O(n^3 U/w)$. Indeed at the prescribed clocks $k,r$,
the correction is at most $r/3$. Each odd input contributes
one third of the multiplier from that input to the record,
which is less than one since the final value is strictly
smaller. Thus $y$ lies between
$(w-r/3)2^k3^{-r}$ and $w2^k3^{-r}$. Since $w>2^t\gg n$
and $w\le U$, a nonempty interval of this kind contributes
$O(nU/w)$ integers. Sum over the $O(n^2)$ possible clocks.
On each binary octave above $2^t$, at most an
$O(e^{-c_2t})$ fraction can pass the barrier test, by
the parity bijection modulo $2^l$ on the whole octave,
enlarging the first partial octave. Hence the sum of $1/w$
over the offending records up to $U$ is $O(n e^{-c_2t})$.
The union of the corresponding starts has ordinary mass
$O(n^4e^{-c_2t})$ under $1/U$.

To see (17a) in a starting class, first work with mass
$Q/X$ on all starts. Cut at $m=\lfloor n/8\rfloor$.
For records earlier than $m$ the required barrier at
any one position is observed on the first $m+l$ bits.
Their law is fair up to exponentially small error for
small $\kappa$, so a union bound suffices. For later
records use $r=u_m$, $y=T^m x$ and $U=2X3^r2^{-m}$.
Outside exponentially small mass $|2r-m|\le c_3m$
with fixed small $c_3>0$ and hence $Q3^r2^{-m}\le1$.
Also $y\le U$ since $Z_m\le(3/2)^m$ and
$X2^{-m}\ge(3/2)^m$. Discard $Z_m>e^{c_2t/2}$ at cost
$O(n e^{-c_2t/2})$ plus an exponentially small error by
the fair first moment. At the remaining starts (16) with
$e^{c_2t/2}$ in place of $n^K$ bounds the mass at each
$r,y$ by $O(e^{c_2t/2}/U)$. Every later strict record
is a record also from $y$, including the initial position
if it occurs at the cut. Use the ordinary count just proved,
then sum over $r$. The normalization to the actual sample
costs only $O(\sqrt n)$. This proves (17a).

At each strict record through $s'$ the correction is
$O(n)$ by the same suffix multiplier bound. Between two
records $1+Z_i$ grows by at most $3/2$ per step. Hence
$$
       \max_{i\le s'}\log(1+Z_i)
                    \le C\log n+J_{\rm pre}\log(3/2).
$$
In particular this maximum divided by $\log n$ has bounded
moments of all fixed orders. With $B=\exp((\log n)^2)$
all corrections before $s'$ are below $B$ except with probability
smaller than every inverse power of $n$.

For $I\subset[0,s)$ put $V_{\rm post}(I)=V(I\cap[s',s))$.
Then for every fixed $P\ge1$,
$$
  \left\|s^{-1/4}
      \big\|V_B-V+V_{\rm post}\big\|_{\rm int}\right\|_{L^P}
              \ll_P \frac{1+(\log n)^2}{n^{1/4}} .
 \tag{17b}
$$
Indeed off the preceding exceptional set the difference
counts only marks below $B$ on the suffix from $v$.
Use (7) and the bounded fixed moments of $L_v$ from §4.
Exceptional sets in (13) and (17a) cost a negligible
amount even with the trivial bound $s$. Since
$p/F(B)-p=O(1/B)$ by §7, Theorem 1 gives the same process
limit with all fixed norm moments for
$$
         s^{-1/4}(M-pV+pV_{\rm post})
                           \ \Longrightarrow\ \mathcal H .
 \tag{17c}
$$
Here use the endpoint assumption of Theorem 1 for convergence
in law. The moment bounds are uniform throughout the central
bands. In particular for any prescribed $P\ge1$, boundedness
of the $P$th moments of $s^{-1/4}(pV_s-M_s)_+$ is equivalent
to boundedness of those of $s^{-1/4}V_{\rm post}([0,s))$.
This follows by adding or subtracting the process in (17c)
at its last time. The visit count in this last condition
is determined by $v$ and the discrepancy height at that cut.
The normalized count tends to zero in probability by
tightness of $v$. The issue of large moments is separate.

## 6. A deterministic criterion for the negative sign

For any positive integer $v$ put
$$
    r(v)=\min\{i:T^iv=m(v)\},\qquad
    C^*(v)=\max_{h\in\mathbb Z}
                   \#\{i<r(v):S_i(v)=h\}.
$$
In particular this is defined for escaping trajectories
as well. Use the convention $C^*(v)=0$ for $r(v)=0$.

**Theorem 2.** For either fixed $c=2$ or $3$ the following
statements are equivalent.

1. For all $X\to\infty$ and every fixed central band of dates
   of §1, with all minima and $Q=1$, the random variables
   $s^{-1/4}(pV_s-M_s)_+$ have uniformly bounded moments of
   every fixed positive order.
2. For every $\epsilon>0$ there exists $C_\epsilon<\infty$
   such that **every** positive integer $v$ satisfies
   $$
                 C^*(v)\le C_\epsilon v^\epsilon
                                          \sqrt{1+r(v)}.
    \tag{18}
   $$

Condition 1 can equivalently use $s^{-1/4}\|M-pV\|_{\rm int}$
and then gives full moment convergence on these dates.
The implication from (18) gives the two-sided moment
bounds on both central dates and central pairs of §1,
with one sufficiently small fixed exponent $\kappa>0$
for all moments and odd $Q\le X^\kappa$.

**Sufficiency.** On paths retained in (13), the remaining
visits to zero from $v$ are bounded by $C^*(v)$.
Write $D_x^*=\max_{i\le s}|S_i|$, $e_v=u_{r(v)}(v)$.
On the suffix, (6) gives
$r(v)-\nu e_v\le1+\log_2 v$ since its final value is
at least one. Thus
$$
  \lambda r(v)=\nu(S_s-S_{s'})+2(r(v)-\nu e_v)
                           \le 2\nu D_x^*+2L_v .
$$
By (18), for each $P\ge1$ the $P$th power of
$C^*(v)/n^{1/4}$ is bounded by a constant times
$$
   v^{P\epsilon}\left(1+L_v+D_x^*/\sqrt n\right)^{P/2}.
$$
Choose $2P\epsilon<\epsilon_0'$ in (14). The same
summation as in §4 with the count bound alone gives
a bounded expectation of $v^{2P\epsilon}$ on (13).
All fixed powers of the other factor have bounded
expectations by §4 and OM (1), §6, with a single modulus
range. Cauchy–Schwarz and (17c) now prove sufficiency,
using the trivial bound on the discarded starts.
Higher moments give convergence for continuous tests
of polynomial growth.

**Necessity.** First take $3\nmid v$, let $r=r(v)$,
$e=u_r(v)$ and choose $h$ attaining $C^*(v)$. The case
$r=0$ is immediate. Take an integer $k$ of the parity of
$h$ with
$$
 k\asymp (1+r+\log_2 v)^2,\qquad 2D-k=-h,\qquad
 X=v2^k3^{-D}.
$$
In particular $D\sim k/2$ as the parameters grow and
$|2D-k|\le r\ll\sqrt k$. By
[Local clocks](local-clocks.md), LC (3), (4), uniformly
in the target $v$, there are
$\gg 2^k3^{-D}/\sqrt k$ distinct predecessors $x\le X$
at these clocks, all reaching $v$ from strictly above.
Their minima occur after $s=k+r$ shortcuts and $D+e$ odd
inputs. They lie on the common date
$j=k+r+(c-2)(D+e)$. Indeed
$$
 \lambda j-c\log_2 X=
   \ell_c(2D-k)+\lambda(r+(c-2)e)-c\log_2 v=O(\sqrt k),
$$
and $\log_2 X\asymp k$. This is a fixed central band.
By ML (3) the fraction of the date sample supplied by
these predecessors is at least $c_5/v$.

On the suffix from $v$ their zero count is exactly $C^*(v)$
by the choice $S_k=-h$. Their marked suffix count is
$O(1+\log v)$ by (7). Therefore on this entire subfamily
$$
      p C^*(v)\le C_6(1+\log v)
                 +\sup_I(M(I)-pV(I))_+ +(pV_s-M_s)_+ .
$$
Take any fixed $P\ge1$, raise to that power, integrate
over the subfamily and bound the two random terms on the
whole date sample, by (1) and condition 1. Since $s\asymp k$,
$$
        C^*(v)\ll_P 1+\log v + k^{1/4} v^{1/P}.
$$
Choosing $1/P<\epsilon$ and absorbing powers of $\log v$
proves (18). Bounded parameters cause no difficulty since
there are only finitely many such $v$.

For $3\mid v$ remove the initial halvings and, if the
minimum was not already reached, the first odd step.
The part through that odd input has at most one visit
per level. The next value $v'$ is a unit modulo 3 and
at most $2v$, with $r(v')\le r(v)$. Its walk levels are
translated by a fixed amount. Thus (18) for units implies
(18) for all starts. This proves the equivalence.

### 6.1. Every fixed balanced first-hit layer

On $\mathcal D_d(b)$, for every fixed $0<b\le1$, the corresponding
criterion for all fixed moments of the negative part of
the centered count, namely powers of $s^{-1/4}(pV_s-M_s)_+$, is
$$
 \#\{i<r(v):S_i(v)=S_{r(v)}(v)\}
          \ll_{\epsilon,b} v^\epsilon\sqrt{1+r(v)}
   \quad\text{for all }v\text{ reaching }1
                         \text{ with }Z_{r(v)}(v)<b .
 \tag{19}
$$
The criterion is necessary already at $Q=1$ and sufficient
throughout the common exponential range of §5.1. This
includes the main layer $b=1/4$. At $b=1$ the restriction
on the terminal correction is automatic.

For sufficiency the zero count on the suffix from $v$ is
exactly the count in (19) since $S_s=0$. Also
$Z_{r(v)}(v)\le Z_s(x)<b$ by nonnegativity of the initial
correction carried into the suffix. Proceed as above.

For necessity fix $v$ as in (19). The gap
$b-Z_{r(v)}(v)$ need not have a uniform positive lower
bound. If there is no odd input before reaching 1 the
count is bounded by one. Otherwise remove the initial
halvings and the first odd input, leaving a value $v'$
prime to three with $v'\le2v$. The deleted input positions
meet every walk level at most once. The remaining level
test is exactly the terminal-level test from $v'$ because
all heights have been translated by the same integer.
Write $r'=r(v')$ and $e'=u_{r'}(v')$. The correction of
the deleted segment is **exactly** $1/2$. Hence
$$
       Z_{r(v)}(v)=Z_{r'}(v')+\tfrac12\,3^{e'}2^{-r'}<b .
$$
Apply the predecessor construction above at $v'$ with
$h=S_{r'}(v')$. All its selected prefixes have correction
less than $1/16$. Every concatenated path thus has final
correction smaller than $b$ and its first hit of 1 occurs
at $s=k+r'=2d$, $d=D+e'$. Further,
$$
       (4/3)^d=2^k3^{-D}\,2^{r'-\nu e'},\qquad
                    v'\le 2^{r'-\nu e'}<2v'
$$
by [Residue](residue.md), (2). These predecessors supply
a fraction $\gg_b1/v'$ of $\mathcal D_d(b)$ by FCL (1).
The preceding moment argument at $v'$ now bounds its
terminal-level count by
$O_{\epsilon,b}((v')^\epsilon\sqrt{1+r'})$. Restore the
at most one deleted visit to get (19). Neither (18) nor
(19) itself is assumed or proved unconditionally here.

## 7. Tail constant of the real correction

We give the short renewal proof for this particular
two-point recursion, in the spirit of
[C. M. Goldie, *Implicit Renewal Theory and Tails of Solutions
of Random Equations*](https://doi.org/10.1214/aoap/1177005985),
*Annals of Applied Probability* **1** (1991), 126–166.
See also [P. Kevei, *A note on the Kesten–Grincevičius–Goldie
theorem*](https://arxiv.org/abs/1512.07262).
For the law in LT (6) we claim
$$
                   1-F(x)\sim\frac1{x\log(27/16)} .
 \tag{20}
$$
All logs in this section are natural. Let $Z$ have that
stationary law and take an independent pair $(A,D)$ equal
to $(1/2,0)$ or $(3/2,1/2)$ with equal probabilities.
Then $Z$ and $AZ+D$ have the same law. Define
$$
   f(t)=e^t\Pr(Z>e^t),\qquad
   g(t)=e^t\big(\Pr(AZ+D>e^t)-\Pr(AZ>e^t)\big).
$$
The density tilt by $A$ is a probability since $\mathbb E A=1$.
Under the tilt the two probabilities are $1/4,3/4$ and
$m=\mathbb E[A\log A]=\log(27/16)/4>0$. Moreover $g\ge0$
and $\int g=\mathbb E D=1/4$ by Tonelli applied to the
interval between the two nonnegative variables. Let $R_j$
be the sum of $j$ independent tilted $\log A$ increments,
$R_0=0$, and $U=\sum_{j\ge0}\mathop{\rm Law}(R_j)$.
The recursion gives
$$
                 f(t)=g(t)+\mathbb E_{\rm tilt} f(t-R_1),
                         \qquad f=U*g .
$$
Indeed after $j$ iterations the remainder is
$e^t\Pr(A_1\cdots A_j Z>e^t)$ under the original measure.
It tends to zero by the negative original logarithmic drift
and almost sure finiteness of $Z$.

Here is a direct proof that $U$ has uniformly bounded mass
on unit intervals and that $(U*w)(t)\to m^{-1}\int w$
for every continuous compactly supported $w$. Under the
tilt,
$$
       R_j=(\log3)K_j-j\log2,\qquad
                    K_j\sim\operatorname{Bin}(j,3/4).
$$
At fixed bounded distance of $t$ there are $O(1)$ possible
values of $K_j$. By the binomial bound as in SLT (13),
the probability for $j\ge1$ is at most
$C j^{-1/2}\exp(-c(t-mj)^2/j)$. For $t\le0$ this is summable
uniformly. For $t>0$ the terms $j<t/(2m)$ or $j>2t/m$
are bounded by $C e^{-c'(t+j)}$.
In the intervening range the sum is bounded by a Gaussian
sum on the mesh $t^{-1/2}$, and the contribution of
$|j-t/m|>K\sqrt t$ tends uniformly to zero as $K\to\infty$
in the limiting sense. The $j=0$ term is harmless.

For $|j-t/m|\le K\sqrt t$, Stirling's formula gives
$$
   \mathbb E_{\rm tilt} w(t-R_j)=
   \frac{\log3}{\sqrt{2\pi \sigma_0^2 j}}\,
        e^{-(t-mj)^2/(2\sigma_0^2 j)}
      \sum_{k\in\mathbb Z}w(t+j\log2-k\log3)+o_K(t^{-1/2}),
 \qquad \sigma_0^2=(\log3)^2\,3/16 .
$$
In the sum the argument of $w$ is bounded on its support,
so the Gaussian replacement is uniform. The periodic sum
has mean $\int w/\log3$. Since $\log2/\log3$ is irrational,
its averages along consecutive integers $j$ tend to this
mean uniformly in the initial phase, by approximation by
trigonometric polynomials. Divide the central range into
blocks of $\lfloor t^{1/4}\rfloor$ indices and freeze the
Gaussian factor on each. In the variable $(j-t/m)/\sqrt t$
this factor times $\sqrt t$ has a uniform continuous limit
on the compact range, so the resulting total error vanishes.
The Riemann integral of that limit on the whole real line is
$$
       (\log3)\sqrt{\frac{m}{2\pi\sigma_0^2}}
                    \int_{\mathbb R} e^{-m^3 u^2/(2\sigma_0^2)}\,du
                                  =(\log3)/m .
$$
Taking $K\to\infty$ proves the asserted renewal limit.

For fixed $\epsilon>0$ use
$w(t)=\int_0^\epsilon g(t-u)\,du$. This is continuous and
the sum of its suprema on integer unit intervals is finite,
bounded by $(\lceil\epsilon\rceil+2)\int g$. The uniform
unit-interval bound on $U$ extends the limit to this $w$
by compact truncation. Consequently
$$
             \int_0^\epsilon f(t-u)\,du\longrightarrow
                               \epsilon/(4m),
$$
and the same holds for $f(t+u)$. For $0\le u\le\epsilon$,
$f(t-u)\ge e^{-u}f(t)$ and $f(t+u)\le e^u f(t)$ by
monotonicity of the tail. Letting $\epsilon\downarrow0$
squeezes $f(t)$ to $1/(4m)$. The law is atomless by LT (8),
so the endpoint convention in $F$ does not matter. This
proves (20). [Large corrections](large-corrections.md)
uses (20) to obtain the extremal process at balanced
visits and the law of the largest integral error.

## 8. Inputs and scope

The argument uses the manuscript estimates [OM](occupation-moments.md),
[ML](minimum-local-time.md), [RC](record-cuts.md),
[WC](window-comparison.md), [PP](prefix-projection.md),
[VC](visit-concentration.md), [SLT](stopped-local-time.md),
[CF](cut-fluctuations.md), [LT](local-time.md),
[CD](critical-descent.md), [TC](terminal-cap.md),
[FCL](full-clock-law.md) and [LC](local-clocks.md).
For the published origin of the mixing argument see
[T. Tao](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12.
The deterministic estimate (7) explains why bounds on
exact predictions can be stronger than those for every
visit without a mark restriction. The equivalences do not
decide whether a single trajectory can escape or enter
a nontrivial cycle.
