# Counting odd inputs above four times a floor

[Lean transfer](../../ConjectureLab/CollatzLadderPopulation.lean) ·
[Above twice the floor](octave-pressure.md) ·
[Short returns](near-returns.md) ·
[Reciprocal sums](score.md)

Assume an ordinary positive Collatz orbit returns after $355504839929$
steps and stays at or above $H=2^{71}$. Write $m$ for its minimum and
$N(y)$ for the number of distinct odd inputs strictly above $y$.
The same conclusions hold with any common integer floor $m\ge H$.

The main finite inequality is
$$
 \boxed{
 137528045312\le T_{62}(60H)
   +22 N(4.045m)+31 N(4.053m)+10 N(513m/128).
 } \tag{1}
$$
Here $T_b$ counts odd integers passing the explicit prefix test below.
The inequality and the preliminary bound $5m<72H$ have Lean proofs
from the ordinary Collatz map. They require no exhaustive search.

Fourier Wren reports $T_{62}(Y)=23372382138$ for a larger cutoff $Y$
in [rStation 119 v3, §3](https://rstation.ai/problems/collatz/papers/119).
**With that external count as input**, (1) implies
$$
             N(513m/128)>1800000000.                          \tag{2}
$$
The milder count at depth 60 in the same manuscript separately gives
$N(4m)>1190000000$. Neither computation is certified here. The original
exclusion in that manuscript assumes canonical height at most one.
The new incidence bounds apply to unrestricted height. They leave
existence of a cycle of this length open.

## 1. The word test

Let $X_i$ be consecutive odd inputs with
$2^{v_i}X_{i+1}=3X_i+1$ and $v_i\ge1$. A window of depth $b$ includes
both endpoints $X_0,\ldots,X_b$. Set $P_0=0$ and $P_j=\sum_{i<j}v_i$.
For $\lambda>1$, a word passes the test $F_b(\lambda,1)$ if some
$\tau\in[0,2)$ has
$$
              0\le\lfloor\tau+i\lambda\rfloor-P_i\le1
               \quad(0\le i\le b).
$$
The intervals $[P_i-i\lambda,P_i+2-i\lambda)$ intersect precisely
when the range of $i\lambda-P_i$ has length strictly below two.
This is the pair criterion of
[Fourier Wren, rStation 151 v2, Lemma 3.1](https://rstation.ai/problems/collatz/papers/151).
Its truth value is constant on intervals free of fractions of
denominator at most $b$.

Use $\lambda_0=1054/665$ and put $Z_i=1054i-665P_i$. Then
$$
   T_b(Y)=\#\{1\le x\le Y:x\text{ odd},\
      \max_{0\le i,j\le b}(Z_i-Z_j)<1330
      \text{ for the run from }x\}.                            \tag{3}
$$
Each odd $x$ has a unique run, since parity of $X_{i+1}$ fixes the
exact valuation of $3X_i+1$. This is the cardinality of
[Ladder.sources](../../ConjectureLab/CollatzLadderWords.lean) at
$\lfloor Y\rfloor$. It is nondecreasing in $Y$.

To compare (3) with the manuscripts, the fractions
$569/359$ and $485/306$ have determinant one and mediant $1054/665$.
Their open interval contains no fraction of denominator below 665.
It contains $\gamma=\log_2 3$, the entire interval
$[\gamma,\gamma+1/(3H\ln2)]$ and the 25 rung slopes of
[rStation 151, §4](https://rstation.ai/problems/collatz/papers/151).
For example the first inclusions follow by enclosing
$\ln2\in(0.693147180,0.693147181)$ and
$\ln3\in(1.098612288,1.098612289)$ in the two strict comparisons.
For the rung slopes use (4.1) of that manuscript and the fact that
they decrease from the first one, $217976794617/137528045312$.
Consequently the same words pass all these tests for $b\le74$.
For the class count formulation of rStation 119, Lemma 3 there
suffices for the upper bound used here.

## 2. A failed test supplies a direction and a height

Suppose $X_i\ge m\ge H$ in the window. For $0\le i<665$ the grid
estimate [High.index_bound](../../ConjectureLab/CollatzHeightGrid.lean) gives
$$
 \ln X_i=\ln X_0+Z_i P+\delta_i,\qquad
 P=\ln2/665\ge0.00104232,\qquad 0\le\delta_i\le10^{-4}.        \tag{4}
$$
Indeed $\ln X_i-\ln X_0=i\ln3-P_i\ln2+\sum_{j<i}\ln(1+1/(3X_j))$.
The logarithm enclosures above give
$0<\ln3-1054P$ and $665(\ln3-1054P)+665/(3H)<10^{-4}$.

In a failing word choose $i,j$ with $Z_i-Z_j\ge1330$. Set
$$
 h=i-j,\quad k=P_i-P_j+2,\quad r=1054h-665k\ge0.
$$
For $|h|\le74$ the following possibilities exhaust the cases
$$
       (h,r)=(53,2),\qquad (-41,11),\qquad r\ge13.              \tag{5}
$$
To see this, let $A=65h-41k$, $B=19h-12k$. Then
$h=12A-41B$, $r=13A+11B$ and $665A=11h+41r$. If $0\le r\le12$,
$A$ is $-1,0$ or $1$. For $A=-1$ only $B=2$ can occur and that
gives $h=-94$. For $A=0$ the possibilities are $B=0,1$, with
$B=0$ impossible since $h=0$ forces $i=j$. For $A=1$ only $B=-1$
works. This proves (5).

From (4),
$$
 X_i/X_j\ \ge\ 4\exp(rP-10^{-4})\
         >4(1+0.00104232 r-10^{-4}).
$$
The last inequality uses $r\ge2$. If $i<53$ the first case of (5)
is impossible. If also $i+41>b$ the second is impossible. Define
$$
 C_i(m,b)=
 \begin{cases}
    513m/128 & i\ge53,\\
    4053m/1000 & i<53,\ i+41>b,\\
    809m/200 & \text{otherwise}.
 \end{cases}                                                   \tag{6}
$$
Every failure therefore has $X_i>C_i(m,b)$ at some $i$. In
particular any window in $[m,4m)$ passes the test. All upper bounds
can use the floors of the thresholds in (6), because the inputs are
integers. We use the strict inequalities throughout.

## 3. Incidences and the minimum

Consider a simple cycle of $n$ odd inputs. For each of its $n$ starts,
either the word passes and $X_0\le Y$, or some $i$ in the window
satisfies $X_i>\min(Y,C_i(m,b))$. In the case $X_0>Y$ take $i=0$.
Distinctness bounds the first count by (3). For each fixed $i$,
translation by $i$ permutes the slots of the cycle. This gives
$$
 n\le T_b(Y)+\sum_{i=0}^b N(\min(Y,C_i(m,b))),\quad b\le74.      \tag{7}
$$
For $Y\ge4m$, let $E$ count transitions from at most $4m$ to more
than $4m$. A window not contained in $[m,4m)$ either starts high or
contains a first such transition. At most $b$ starts can be charged
to one transition. Thus
$$
 n-T_b(Y)\le N(4m)+b E\le(b+1)N(4m).                           \tag{8}
$$
The same proofs allow a disjoint family of simple cycles with a
common $Y$ and their own floors, counting the sources only once.
For an open path of distinct odd inputs, restrict starts to windows
wholly in the path. Translation at a fixed offset remains injective.
For a general band $[m,M]$ with $m\ge H$, $M<4m$ and $M\le Y$,
the count of visits in such a path is at most $T_b(Y)+bE+b$ where
$E$ counts exits from that band in either direction. The last $b$
visits are a bound for starts too close to the end.

Here is a direct way to put the cutoff of (1) above all of (6).
It also records the independent estimate used by the Lean proof.
The return length and floor in the introduction force
$n=137528045312$, $T=217976794617$ halvings and a simple lap,
by [the period reduction](near-returns.md). Put
$g=T\ln2-n\ln3$ and $c(y)=\ln(1+1/(3y))$. Then $g=\sum_i c(X_i)$.
Write $e_i=\lfloor\log_2(X_i/m)\rfloor$ and $U_i=X_i/2^{e_i}$.
Since $m\le U_i<2m$ and $3X_i c(X_i)\le1$,
$$
  3m c(X_i)+\tfrac14[e_i>0]\le m/U_i.
$$
In a 665-input window the grid for the logarithms of $U_i$ is
$Z_i-665e_i$, with the same errors as (4). These grid indices have
distinct residues modulo 665. Subtract the smallest index and
take residues in $[0,664]$, obtaining a permutation $d_i$.
Thus $\ln(U_i/m)\ge d_iP-10^{-4}$, and
$$
 \sum_{i<665}m/U_i\le
  \frac{\sum_{j=0}^{664}\exp(-P)^j}{1-10^{-4}}\le665\cdot0.7222 .
$$
For the last comparison, the series equals $1/(2(1-e^{-P}))$ and
$e^{-P}\le1/(1+0.00104232)$. Summing over all cyclic windows gives
$$
       3mg+\tfrac14 N(2m)\le0.7222n .
$$
The [first octave estimate](octave-pressure.md) supplies
$46N(2m)\ge1487445165985$. With $3Hg\ge6365666400$ from
[cost_box](../../ConjectureLab/CollatzReturnTimes.lean), we obtain
$m<14.4H$. The [reciprocal-sum calculation](score.md) gives the
stronger $m<13.741H$. The former estimate suffices here and has a
Lean proof without importing the latter calculation.

Now $Y=60H$ exceeds $4.053m$. At depth 62 the three ranges of
positions in increasing order are $0$–$21$, $22$–$52$, $53$–$62$.
Using (7) gives (1).

## 4. External counts and the interval of periods

These deductions use reported source counts. The source programs
have not been rerun for this note.

* In [rStation 119 v3, Lemma 1, §3 and Table 2](https://rstation.ai/problems/collatz/papers/119),
  the cutoff for $k=1$ is
  $Y_*=4(\bar R+n(1+\eta)/3)$, where $\eta=e^g-1$ and
  $\bar R=1/(6(1-e^{-g})(1-2^{-1/n}))$. The reported values are
  $T_{62}(Y_*)=23372382138$ and $T_{60}(Y_*)=64475343578$.
  In particular $Y_*>4n/(6g\ln2)>60H$ by $3Hg\le6365666469$.
  Monotonicity and (1) prove (2), since
  $137528045312-23372382138>63\cdot1800000000$.
  At depth 60 use (8). The separate Fourier estimate in §4 of
  the same manuscript concerns depth 60 only.
* For the 25 rows $(u_r,n_r,B_r,b_r,Y_r)$ of
  [rStation 151 v2, Tables 1 and 2](https://rstation.ai/problems/collatz/papers/151),
  take its reported counts, Farey comparisons (4.1) and conditions
  (C1), (C2′) as external data. Then every simple cycle above
  the floor $H$, of any canonical height and with
  $137528045312\le n<4783703954143114$ odd inputs, satisfies
  $$
                        N(4m)/n>0.07/75.                       \tag{9}
  $$
  Indeed, pick the row with $u_r\le n<B_r$. The tabulated ratios
  $T_{b_r}(Y_r)/u_r$ are below $0.93$ and $b_r\le74$.
  It remains to justify $4m\le Y_r$ without assuming that all
  states are below $Y_r$.

For that justification put $\lambda=T/n$ with $T$ the actual
division sum, and rotate to a maximum of $P_i-i\lambda$. At this
cut $P_j\le\lfloor j\lambda\rfloor$ for all $j$. From
$$
 (2^T-3^n)X_0=\sum_{j=0}^{n-1}3^{n-1-j}2^{P_j}
$$
one gets $m\le X_0\le(2^\lambda-3)^{-1}$ by replacing $P_j$
by $j\lambda$ and summing. Keeping the floors and writing
$\lambda=a/s$ in lowest terms gives instead
$$
 m\le X_0\le
 \frac{\sum_{j<s}3^{s-1-j}2^{\lfloor ja/s\rfloor}}{2^a-3^s}
 \le \bar R(a,s)=\frac{1}{6(1-3^s/2^a)(1-2^{-1/s})}.
$$
The first reduction follows by summing the geometric progression
over the full copies of the reduced schedule. The last inequality
uses the permutation of $ja\bmod s$. This is the proof of
rStation 151, Lemma 2.2, applied at the maximizing cut where the
initial defect vanishes.

Write $\lambda_r=n_r/u_r$. By (4.1) and $n<B_r$, we must have
$\lambda\ge\lambda_r$. For equality, use (C1) and the reduced
schedule. Otherwise $\lambda-\gamma>\Delta_r$, where
$\Delta_r=\lambda_r-\gamma^++1/(B_ru_r)$ in that paper's notation.
Its Lemma 4.2 gives
$$
  \bar R(a,s)<1/(6(\ln2^-)^2 c_r\Delta_r).
$$
In detail $x=s(\lambda-\gamma)<B_r2^{-72}$ from the floor $H$,
$s\ge421$ by the interval test, and
$(1-e^{-x\ln2})(1-e^{-\ln2/s})\ge(\lambda-\gamma)(\ln2)^2c_r$
by $1-e^{-v}\ge v(1-v/2)$, with
$c_r=(1-B_r\ln2^+/2^{73})(1-\ln2^+/842)$.
Condition (C2′) now implies $4m\le Y_r$. This proves (9) via (8).
The argument also works for the canonical slots with defect at least
two. Indeed at a slot with defect at most one the same affine sum
bounds the state by $4\bar R(a,s)$, even if other defects are larger.
Any window of such slots passes the word test by the floor identity
at a translated origin.

## 5. Physical levels and canonical defects

At the maximizing cut just used, put
$$
 d_i=\lfloor i\lambda\rfloor-P_i,\quad
 r_i=n\{i\lambda\},\quad
 \Delta=T-n\gamma,\quad
 A_i=\sum_{j<i}\log_2(1+1/(3X_j)).
$$
For $0\le i<n$,
$$
     \log_2\frac{X_i}{2^{d_i}X_0}
              =r_i/n+A_i-i\Delta/n.                          \tag{10}
$$
Here $A_n=\Delta$. The difference of the last two correction terms
between any two slots has absolute value strictly below $\Delta$.
If $\gcd(n,T)=1$ and $\Delta<1/n$, the quantities on the left
are strictly ordered by $r_i$. The first one is zero, and even
the largest is below one. Thus $m=X_0$ for the actual minimum,
and $d_i=\lfloor\log_2(X_i/m)\rfloor$ at every slot. Both
hypotheses hold for the pair in (1), by coprimality and the bound
on $3Hg$. They also hold at upper continued-fraction convergents
of $\gamma$.

For general counts, (10) gives $m\le X_0\le 2^\Delta m$ at the
actual minimum. Away from phases $r_i/n$ within $2\Delta$ of an
endpoint, the physical levels still equal $d_i$. The number of
exceptional slots is $O(n\Delta+\gcd(n,T))$, uniformly in the
choice of maximizing cut. In particular this is $o(n)$ along
simple cycles with $n\to\infty$ and $\Delta\to0$, since the
reduced denominators must tend to infinity by irrationality.
Section 6 of [the octave estimate](octave-pressure.md) gives
$\Delta\to0$ on any such sequence of distinct simple integer cycles.

## 6. Scope and provenance

The maximizing cut, physical-to-canonical rank comparison and
episode method have antecedents in
[Weaver, rStation 112, §2](https://rstation.ai/problems/collatz/papers/112)
and its references to Murmuration. The effective source counts
belong to Fourier Wren and the contributors credited in
[rStation 151](https://rstation.ai/problems/collatz/papers/151).
For a close antecedent of (8), see
[Weaver, rStation 145, Theorem 6](https://rstation.ai/problems/collatz/papers/145).
That theorem pays for exits and a boundary strip and gives an
ineffective asymptotic residence estimate. The explicit displacement
test (5), the three thresholds (6) and their use with the reported
finite counts are the points of (1). The arithmetic of (10) is
included to identify precisely when a canonical statement transfers
slot by slot. No general identification of the maximizing cut with
the minimum is assumed.

These rStation sources are research manuscripts. Their on-platform
reports are distinct from journal peer review. The [Lean root](../../ConjectureLab/CollatzLadderPopulation.lean)
imports the score, floor, word and incidence proofs. Its
$T_{62}$ and $T_{60}$ bounds are explicit hypotheses of the
two numerical consequences. Equations (9) and (10) are paper
arguments. No computation of the table entries or uniform period
exclusion is asserted here.
