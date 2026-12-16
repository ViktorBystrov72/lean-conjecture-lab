# Total variation on separated windows of a Collatz bridge

## 1. A comparison with a uniform binary word

Use $T(2k)=k$, $T(2k+1)=3k+2$. Write $B_i=T^ix\bmod2$,
$u_i=\sum_{j<i}B_j$,
$$
 S_i=2u_i-i,\quad Z_i=T^ix-x3^{u_i}2^{-i},\qquad
       Y=2^s3^{-d}.
$$
Fix a positive $a$ prime to 3 with $T^i a\ge a$ for every $i\ge0$.
One may take $a=1$ throughout. Consider all starts with
$$
 T^s x=a,\quad T^i x>a\ (0\le i<s),\quad u_s=d,\quad
                      |s-2d|\le C\sqrt d .
 \tag{1}
$$
Allow restriction to an interval of the final correction
$Z_s=a-x/Y$ with positive limiting mass, and to a single starting
class $b\bmod Q$ for $Q$ odd, $Q\le\exp(\kappa d)$ with an absolute
$\kappa>0$. Give these starts equal probability. The reference
law is a uniformly random binary string of length $s$ containing
$d$ ones. Under that law write $B_i,u_i,S_i$ for the corresponding
bit, count and walk. In particular it has no arithmetic condition.

**Window theorem.** There are absolute $\epsilon,\kappa>0$ with
the following property. Number the shortcut positions **backwards**,
so position $k$ contains bit $B_{s-k}$, $1\le k\le s$. Take any
deterministic list of integer intervals
$$
 [a_j,b_j]\subset[1,s],\qquad
 b_j-a_j+1\le\epsilon a_j,\qquad a_{j+1}\ge 8b_j .
 \tag{2}
$$
Suppose the smallest $a_j$ tends to infinity. Observe the entire
string of bits on all these intervals, together with the values
of $S_{s-k}$ there. The total variation distance between the joint
laws of these observations on (1) and on the reference string tends
to zero. This is uniform in the windows, the starting residue and
the modulus in the stated range. Equivalently the conclusion holds
along every sequence with the specified restrictions. The same
comparison holds for the unnormalized measures cut by *any*
terminal interval, as made precise in (5) below.

A single interval can have length proportional to $s$. One can
also observe a fixed small part of every third or fourth octave
of the distance to the endpoint in one comparison. The positions
may approach the endpoint on any scale tending to infinity.
There is no assertion about the full string or about the final
bounded number of bits. In particular a first-arrival path has a
fixed last bit for $a=1$. Nor can all the observations for different
choices of the list be combined into one joint approximation.

The input in (1) includes the full layer
$\mathcal D_d(b_0)$ of [Full clock law](full-clock-law.md), FCL,
at $s=2d$, $a=1$, $0<b_0\le1$, by taking $Z_s<b_0$.
For this case we use FCL together with the elementary first-visit
bound of [Residue](residue.md). For general $a,s$ we use the
scalar estimates in [Exact dates, paths and local times](minimum-local-time.md),
ML, §§2–3. The new step is §3, keeping the individual letters of
a whole window through the spatial projections using the extra
digits of [Mixed moduli](mixed-moduli.md), MM (12). In particular
the number of recorded values need not be bounded.

## 2. Encode the string and retain a family of letters

Let $g_1,\ldots,g_{d+1}$ be independent with
$\Pr(g_i=t)=2^{-t}$ for $t=1,2,\ldots$. Put
$$
 U_i=\sum_{j=1}^i g_j,\quad \omega_i=3^i2^{-U_i},\quad
 \beta_i=\sum_{j=1}^i3^{j-1}2^{-U_j},\qquad l=g_{d+1}-1.
$$
Write $\pi_j(t)=\Pr(U_j=t)$ and $\mathbb P_*$ for the law
conditional on $U_{d+1}=s+1$. The reference string in reverse
order is
$$
             0^{g_1-1}1\,0^{g_2-1}1\cdots0^{g_d-1}1\,0^l .
 \tag{3}
$$
Indeed all compositions at this total have the same probability.
The last variable records the number of **initial** halvings in
forward time.

As in [Exact clocks](local-clocks.md), LC §1, put
$y_i=(a-\beta_i)/\omega_i$ for $1\le i\le d$. The string gives a
path in (1) precisely when all $y_i$ are integral and $y_i>a$.
The even states between odd departures exceed the next endpoint,
and the integral $y_i$ are odd. The start is $x=2^l y_d$, and
$Z_s=\beta_d$. At the fixed total the integrality and residue
conditions together are the single atom
$$
         \beta_d\equiv z:=a-3^d2^{-s}b\pmod {3^d Q}.
 \tag{4}
$$
Projecting (4) to $3^q$ for $q\le d$ gives $\beta_q\equiv a$.
The formulas hold also when $3\mid Q$. The start determines its
string at these clocks, so counting strings introduces no
multiplicity.

Take deterministic intervals of **letter indices**
$[A_j,B_j']\subset[1,d]$ with
$$
 B_j'-A_j+1\le\eta A_j,\qquad A_{j+1}\ge 3 B_j',\qquad
                  \min_j A_j\longrightarrow\infty ,
$$
where $\eta>0$ will be sufficiently small. Record every letter in
them, each sum $U_{A_j-1}$, and $l$. Denote the resulting vector
by $\mathcal O$. We first prove a statement for this vector.
Write $\nu_a$ for the image of the measure $\mu_a$ in ML (15)
under $v\mapsto a(1-v)$. At $a=1,s=2d$ this is the measure with
cumulative function $h$ of FCL (1). Then
$$
 \sup_{E,I}\left|
 \frac{Q}{2Y\pi_{d+1}(s+1)}
 \#\{x\text{ in (1)}:x\equiv b\bmod Q,\ \mathcal O\in E,\ Z_s\in I\}
       -\mathbb P_*(\mathcal O\in E)\nu_a(I)\right|\to0 .
 \tag{5}
$$
Here $E$ is any event on the recorded vector and $I$ any interval,
with either convention on boundaries. The normalization on the
left is exact by (3), (4). It is $3^d Q$ times the corresponding
$\mathbb P_*$ probability at that atom. For $E$ the entire space,
(5) is the scalar result of FCL (1), §7.1 or ML (15), since
$$
 2\pi_{d+1}(s+1)\sim
        \frac{\exp(-(s-2d)^2/(4d))}{\sqrt{\pi d}}
$$
uniformly in the central range by LC (6). In particular the
uncut limiting mass is positive and the interval laws have no
atoms. We will first use $I=[0,b_0)$ with $0<b_0\le a/2$.
All record paths have $Z_s<a/2$ by ML (14), or the first-visit
bound when $a=1$.

## 3. Comparing two successive spatial resolutions

Use densities relative to probability counting measure on the
finite group in question. Projection always means marginalizing
the spatial variable, then lifting its density by reduction,
retaining the listed observations.

### 3.1. A free group of letters

For each fixed number $r$ of consecutive blocks the comparison
MM (12) holds with their vector of totals retained. In detail
for $N$ letters let $P=3^{N+h}M$, $h\ge0$, $(M,6)=1$.
For any $D>0$ there is a $\delta>0$, depending on $D,r$, such
that if $h+\log M\le\delta N$ and $1\le m\le N$, then
$$
             \sum_{\sigma}
       \|F_P^{N,\sigma}-F_{3^m}^{N,\sigma}\|_{1,P}
                       \ll_{D,r}m^{-D}.
 \tag{6}
$$
Here $F_P^{N,\sigma}(z)=P\Pr(\beta_N\equiv z\bmod P,\
\text{block totals}=\sigma)$ for independent letters.
To see this, in the pair conditioning of MM (4) reveal the splits
of pairs that straddle a cut. There are at most $r-1$ such pairs.
The whole vector is then fixed. Omitting those discounts in the
nonnegative majorant costs at most $\lambda^{-(r-1)}$ with the
fixed $\lambda$ of MM §1.1. Thus its Fourier estimate holds with
any bounded function of the vector. In the Parseval comparison
of MM §2, freeze both the restricted prefix vector and the output
vector. With total at most $4N$ there are $O_r((N+1)^{2r})$
such choices. The bound for the prefix density is unchanged,
since the scalar total is fixed. Use the Fourier estimate with
$3D+4r+30$ in place of $3D+20$, decreasing $\delta$ to
accommodate it. The discarded mass, summed over labels, still
costs at most twice its unconditioned probability. This proves
the comparison at $m=N$. FCL (15) gives the rest by the triangle
inequality. Only a bounded $r$ will be needed on each free group.

Here is the relevant consequence. Take a word of length $N$
and retain the last $t$ individual letters with $t\le cN$ for
a sufficiently small fixed $c$, in addition to any bounded
number of block totals including their full sum. Compare the
density at $3^N$ with its projection to $3^{N-1}$, or the
density at $3^N Q$ with its projection to $3^N$ when
$\log Q\le cN$. Then the sum over all these observations of
the $L^1$ differences is $O_D(N^{-D})$.

For $t=0$ this follows from (6). Otherwise fix the last $t$
letters and the preceding total $u$. The offset is
$$
       \beta_{N-t}+3^{N-t}2^{-u}\beta_{\rm last}.
$$
Both densities can be compared to the common projection at
$3^{N-t}$, because $N-1\ge N-t$. The translation by the
second term preserves the norm at each depth and vanishes at
$3^{N-t}$. In (6) applied to the first $N-t$ letters the extra
ternary depth is at most $t+v_3(Q)$, and the coprime factor
costs at most $\log Q$. These fit by choosing $c$ small.
If needed split the blocks at $N-t$ before applying (6).
Sum over the last $t$ letters **with their own probabilities**,
of total one. Forgetting some observations only contracts the
sum of norms. This argument avoids a factor for the number
of possible strings in the observed window.

### 3.2. Transfer with a flexible boundary

Fix an integer $H\ge32$. For $H\le m\le m_*=\lfloor9d/10\rfloor$
put $q_m=m+\lfloor m/16\rfloor$. At the atom at depth $q_m$
impose the restrictions
$$
 \mathcal P_m:\quad
     \beta_m<b_0,\quad y_i>a\ (1\le i\le m),\quad
                    1.8i\le U_i\le3i\ (H\le i\le m).
 \tag{7}
$$
They are nested. Integrality through $m$ follows from the atom.
For a lift $q_m\to q_{m+1}$ keep (7) fixed until the new depth,
then impose $\mathcal P_{m+1}$. Lift one ternary digit at a time.
After reaching $q_{m_*}$ lift to $d$, still one digit at a time,
holding $\mathcal P_{m_*}$ fixed. Finally compare the atom at
depth $d$ with (4), using the same prefix. We now bound the cost
of each lift in the measure of the observations $\mathcal O$
with its own spatial normalization and the fixed total of (3).

Use $q$ for the new depth in a ternary step, or $q=d$ in the
last comparison with $Q$. The restriction in force is
$\mathcal P_m$, where $m=m_*$ on the final portion. For all
sufficiently large $m$ we have $q-m\ge q/20$. Also
$$
                3^q2^{-1.8m}\le e^{-c_1q}
 \tag{8}
$$
for an absolute $c_1>0$, since $q\le(17/16)m+2$ or
$m=m_*$ and $\log_2 3<0.9\cdot1.8$.
The estimates remain exponentially small with a factor $Q$
at the final comparison by decreasing $\kappa$.

We split the first $q$ letters after $e$ of them, as follows.
Let $b_*=\lfloor\eta q\rfloor$. Take $\eta$ small and all
depths large enough that $b_*\ge\eta q/2$.

* If none of the last $b_*$ positions through $q$ are observed
  as individual letters, take $e=q-b_*$. The free group of
  length $N=q-e$ has only the totals broken by anchor cuts.
* Otherwise take $e=m$. There is only one observed window meeting
  $[m+1,q]$ by the separation condition. Every observed letter
  there lies among the last $2\eta q+1$ positions, because a
  window touching the last $b_*$ positions has length at most
  $\eta q$. Reveal this entire short final string in §3.1.

In both cases $e\ge m$ and $N\gg q$. There is at most a bounded
number of anchors $A_j-1$ internal to this group, independently
of the total number of windows. For example (6) with at most
six blocks suffices, including the extra split. Fix $D=10$
there, then choose $\eta$ so small that $(2\eta q+1)/(q-m)$
fits the constant $c$ of §3.1 and finally $\kappa$ small
enough also for $\log Q\le cN$. Thus the sum of norms for the
free group is $O(q^{-10})$.

We explain the transfer at an individual atom. Denote by $W$
the larger group size for the free group, $3^{q-e}$ or
$3^{q-e}Q$. For all prefixes of length $e$ under consideration
$$
      \beta_e\le b_0+\omega_m(3/2)^{e-m}\le a+1,\qquad
      W\omega_e\le Q'3^q2^{-1.8m}\le1
$$
for large depths, by (8). Here $Q'=1$ except at the final
comparison, where $Q'=Q$. For each fixed $U_e$ the distinct
inverse arguments in the transfer of LC (10) and MM §2
therefore give coefficient at most $a+2$. In detail the
argument for a prefix is $(z'-\beta_e)/\omega_e$ when integral,
using the output representative $z'$. Their values are distinct
integers in an interval of length at most $(a+1)/\omega_e$
for a fixed total. In each class modulo $W$ their number is
at most $1+(a+1)/(W\omega_e)$. Multiply by $\omega_e$ and
use the probability counting norm on $W$.

Let $D_\sigma$ denote the signed difference of the free
densities for the retained labels of that group, its total
included. On summing absolute errors over the final observations,
a fixed prefix contributes at most the transfer of
$$
         \sum_\sigma |D_\sigma|\,
         \frac{\pi_{d+1-q}(s+1-U_e-|\sigma|)}
              {\pi_{d+1}(s+1)} ,
 \tag{9}
$$
where $|\sigma|$ here denotes the total of that group.
Indeed the prefix fixes its own observations, prefix and free
totals determine the offsets of subsequent anchor sums, and
summing the independent later labels gives just the remaining
total probability. If a full observation has several such
representations this only helps the upper bound by the triangle
inequality. In particular one sums over all the **prefix words**
using the preceding spacing bound after taking absolute values.
There is no further cost for their labels.

The quotient in (9) is $O_C(1)$ when $q\le q_{m_*}$, and
$O_C(\sqrt q)$ in all cases by LC (6). Only $O(q)$ prefix
totals need be used. For clarity, discard $U_e>C_1 q$ for
large absolute $C_1$. The cost at either depth is at most
$$
         O_C(\sqrt q)\,3^q Q'\,2^e(4/3)^{-C_1q}
                         \ll e^{-c_2 q}
$$
by conditioning on the first $q$ letters, bounding the remaining
total probability as in (9), and using
$\mathbb E(4/3)^{U_e}=2^e$. This also covers a boundary $e$
strictly larger than $m$. The total lift cost in the sum of
absolute errors is consequently
$$
                          O_{a,C}(q^{-8}) .
 \tag{10}
$$
This estimate is uniform in $H,b_0$, and in the location and
number of observed windows. Each imposition of an additional
restriction has nonpositive effect on the measure of **every**
event. This one-sided fact will suffice.

## 4. Starting the lifts at a fixed depth

For fixed $m\ge H$ at the initial depth $q_m$, let
$$
 g_m=3^{q_m}\Pr(\beta_{q_m}\equiv a\bmod3^{q_m},\
                                        \mathcal P_m).
$$
This uses independent letters. By FCL §§6–7, or ML §3.2 with
the record restrictions in (7),
$$
             \lim_{H\to\infty}\lim_{m\to\infty}g_m
                       =\nu_a([0,b_0)).
 \tag{11}
$$
Also the normalized mass of actual record paths violating the
growth bounds in (7) through $m_*$ tends to zero as $H\to\infty$
after a limsup in $d$, by FCL (14) or ML (19). This applies to
the class in (4) by FCL (10) or ML §3.1. To include $l$, use those
bounds at the remaining total $s-l$ and sum with the weights
$2^{-l}$. For $l$ exceeding a small fixed multiple of $d$
divisibility suffices, with a smaller $\kappa$ if needed.
Equivalently one can first keep $l$ bounded and use the
geometric tail estimate of ML §3.2. Both scalar facts are used
before observing the windows.

The measure at the initial depth with the fixed total imposed
has, uniformly over $E$, the value
$$
 3^{q_m}\mathbb P_*(\beta_{q_m}\equiv a\bmod3^{q_m},\
                 \mathcal P_m,\ \mathcal O\in E)
                      =g_m\mathbb P_*(\mathcal O\in E)+o(1).
 \tag{12}
$$
To verify this, let $R=A_1-1$ for the first observed window,
or $R=d$ when only $l$ is observed. We may observe the entire
word after $R$ together with $U_R$, since it determines our
observations. Fix the first $q_m$ letters of total $u$.
In the disintegration according to these letters, the weight
relative to their independent probability times the original
$\mathbb P_*$ law of the enlarged observations is
$$
                    \frac{\pi_{R-q_m}(U_R-u)}{\pi_R(U_R)} .
$$
Here the total $U_{d+1}$ is already fixed on both sides.
Under $\mathbb P_*$ one has $U_R=2R+O_{\mathbb P}(\sqrt R)$.
For $R\le(d+1)/2$ compare to the independent law by bounding
the complementary total probability by $O(d^{-1/2})$.
For larger $R$ apply the same comparison to the complement
and use $s=2d+O(\sqrt d)$. Since $R\to\infty$, the displayed
ratio tends to one in probability by LC (6). Its expectation is
$\pi_{d+1-q_m}(s+1-u)/\pi_{d+1}(s+1)\to1$, so it tends to
one in $L^1$ by nonnegativity, using the bounded negative
part of the difference from one. The expectations are uniformly
bounded over $u$ for fixed $m$. Sum over the first $q_m$ letters
by dominated convergence. This proves (12).

Begin at this fixed $m$ and use (10) successively, always
dropping the nonpositive changes when taking an upper bound.
At the end every path in (1) with $Z_s<b_0$ that satisfies the
growth bounds through $m_*$ has been included. This uses
$\beta_{m_*}\le\beta_d$, with no regularity assumption on
rejected words. The sum of the lift errors is $O_{a,C}(m^{-7})$.
Add the scalar exceptional error just discussed and take the
limits in the order $d\to\infty$, $m\to\infty$, $H\to\infty$.
By (11), (12) this proves the desired upper bound in (5) for
$[0,b_0)$, uniformly over $E$. Apply the same upper bound to
the complement of $E$ and use the scalar limit at $b_0$ to
get the lower bound. Finally a fixed finite partition into
intervals of arbitrarily small $\nu_a$ mass, with the scalar
limit at its endpoints, extends the result uniformly to all
$I$ and endpoint conventions. This proves (5).

## 5. Return to intervals of shortcut bits

Choose $0<\gamma<\eta/10$ sufficiently small and
$\epsilon<\gamma/4$. For each interval in (2) use the letter
interval $[h_j+1,k_j]$ where
$$
        h_j=\lfloor(1-\gamma)a_j/2\rfloor,\qquad
        k_j=\min\big(d,\lceil(1+\gamma)a_j/2\rceil\big).
$$
Then $h_j<d$ for large $d$ by $s/d\to2$. The letter intervals
meet the conditions of §2 for large $d$. With reference
probability tending to one, simultaneously for all of them,
$$
 U_{h_j}<a_j,\qquad
                   U_{k_j}\ge b_j\ \text{or}\ k_j=d .
 \tag{13}
$$
Indeed for either index at most $(d+1)/2$ the comparison with
independent letters used in §4 gives $O(e^{-c a_j})$ for a
failure by LC (7). At larger indices the crude cost of
conditioning is $O(\sqrt d)$, absorbed into the exponential
since $a_j\gg d$. These bounds sum to $o(1)$ by (2).
The tests (13) are themselves observable, so (5) transfers
this conclusion to the record paths.

On (13) the vector $\mathcal O$ determines all the required
bits and walk heights. Before the indicated letter interval one
knows its length $U_{h_j}$ in shortcuts and its number $h_j$ of
ones in reverse order. In the last interval with $k_j=d$
one can add the remaining $l$ zeros. The total discrepancy
$2d-s$ is fixed. Thus the desired observations are a function
of $\mathcal O$ except on the negligible event where (13) fails.
Using (5), with arbitrary outputs on this event, proves the
window theorem and its unnormalized assertion.

### 5.1. Two immediate uses

For a single deterministic window of $o(s)$ positions satisfying
(2) and receding from the endpoint, the **bits alone** tend
in total variation to independent fair bits, even when their
number tends to infinity. For $k=o(s)$ prescribed positions
under the reference law, the likelihood ratio relative to
independent bits, given their number $u$ of ones, is
$$
       \frac{\Pr(\operatorname{Bin}(s-k,1/2)=d-u)}
            {\Pr(\operatorname{Bin}(s,1/2)=d)} .
$$
It tends to one in probability by the central binomial
estimate and $u-k/2=O_{\mathbb P}(\sqrt k)$, and in $L^1$
as its mean is one. This proves the claim. At a fixed positive
fraction the conditioning on the total should generally be kept.

At a single position $i$ with $s-i\to\infty$, (5) also compares
the *integer* height $S_i$ in total variation to its law on a
uniform binary bridge, with no smoothing in the height. Its
reference mass at $h\equiv i\bmod2$ is exactly
$$
       \frac{\binom{i}{(i+h)/2}\binom{s-i}{d-(i+h)/2}}
            {\binom{s}{d}} .
$$
This is a sum-of-absolute-errors conclusion. It does not assert
a relative error at an individual vanishing atom.

More generally an event can be tested on each of a fixed number
of lists (2), each with its own observations. If every such
event has reference probability tending to zero then the chance
of any failure also tends to zero on (1), by a union bound.
In [Concentration of visits](visit-concentration.md) this is
used to obtain a sharp transition in the number of visits
needed to see the asymptotic proportion of exact cuts.

### 5.2. An alternative route without first-passage stabilization

One can prove the comparison and the central pair path laws
using the scalar estimate of [Record cuts](record-cuts.md),
RC (14), in place of the harmonic transfer in FCL and ML.
Here are the dependencies in order. In this argument we use
the notation $U_i$ for the letter totals as in §2.

1. For fixed $a$ let $\rho_D(a;E)$ denote the sum of $3^D2^{-U_D}$
   over integral words at $a$ of length $D$ satisfying a test $E$.
   By RC (14) we have
   $$
    \sup_D\rho_D(a)<\infty,\qquad
    \lim_{H\to\infty}\sup_D
     \rho_D\big(a;\ \exists i\in[H,D]:
                          U_i\notin[1.8i,3i]\big)=0 .
    \tag{14}
   $$
   Indeed $|U_i-2i|\le K+i^{3/4}$ implies these bounds for all
   sufficiently large $i$ at fixed $K$. Restricting to record
   words only decreases the weights. RC §§1–3 use the marginal
   mixing input, independently of any path limit.

2. For odd starts use FCL (9), (10) as extended in ML §3.1
   with its cutoff (18). The proof of these two inequalities
   uses the parity bijection and the joint projections of LC
   and MM. The record cutoff uses ML (14), the deterministic
   first-visit bound, so the continuation really is free.
   The right hand weight of FCL (9) is bounded by the first
   estimate of (14) above. When a witness at some index
   $H\le i\le\lfloor9d/10\rfloor$ is required, it is present
   already before the projection, since the free tail has
   length $r<d/10$. Its intermediate weight is therefore at
   most the second quantity in (14) before taking its limit.
   This gives FCL (14) and ML (19) directly. Use FCL (10)
   and sum the initial halvings as in §4. This includes the
   class version of the scalar exceptional estimate used there.

3. Now use the nested restrictions FCL §§6–7 as in ML §3.2.
   Their lift and rejection estimates, the terminal interval
   bound and the scalar identification use just the preceding
   estimates, LC and the elementary local limit for geometric
   sums. Positivity follows from LC (3), (4). This gives the
   scalar law ML (15), the vanishing ML (16), and (11) above.
   At this point §§2–5 give WC in full. No tightness or path
   convergence from ML §3.3 has been used. The same nested
   calculation also gives the finite-dimensional limits of
   the reverse **letter** totals, using FCL (15) and FCL
   §7.1 for odd classes. That calculation precedes any use
   of path tightness.

4. Recover FCL (3), (4) at horizon $s$ directly from WC.
   Take $M=\lceil\sqrt{\log(s+2)}\rceil$ and cut the reverse
   distances from $M$ through $s$ into octaves with fixed
   subdivisions, grouping as in
   [Concentration of visits](visit-concentration.md), §4.1,
   without the extensions. Only the deterministic partition
   is used here. There are a fixed number of lists, with
   lengths $l$ of the cells totaling at most $s$. At most
   a fixed number have lengths in any given dyadic range,
   allowing one shortened cell. Each cell has length at
   most $s/2$. In the reference bridge its bits are dominated
   by the fair law times a constant depending on $C$, by
   the complementary binomial bound. For $j$ a power of two
   with $j\le\rho s$, test all aligned length-$j$ subintervals
   within each cell, with alignment relative to that cell's
   left edge. In total there are at most $s/j$ at that scale.
   For $w_s(j)=\sqrt{j\log(es/j)}$, the reference probability
   of any discrepancy beyond $K w_s(j)$ on the lists is
   $$
               \ll_C\sum_{j=2^i\le\rho s}
                  \frac{s}{j}\big(j/(es)\big)^{K^2/2}
               \ll_C e^{-c K^2}\rho^{c K^2}
   $$
   for $K\ge K_0$ and $0<\rho\le1$. Sum the WC errors over
   lists, once per list. At most two aligned pieces of each
   size suffice for an arbitrary interval inside a cell.
   Joining whole cells and at most two partial cells gives
   the same bound on the discrepancy up to an absolute
   factor by the geometric sum in FCL §2.2. The $O(M)$
   omitted positions cost at most $O(w_s(1))$ on any
   interval. This proves FCL (3), hence (4) and tightness.
   The time change of ML §3.3 now gives the forward bridge
   from the reverse finite-dimensional limits in step 3.

5. For [Local time and exact cuts](local-time.md), LT (15),
   use the same cells, with no extensions. At length $l$ use
   $H_l=H(s/l)^{1/8}$ in LT (10) and external horizon $s$
   in LT (14). These are fair-bit estimates on a single cell
   with arbitrary level, so the complementary binomial bound
   applies as above, using relative levels in the cell.
   The sum of reference exceptional probabilities is
   $O(H^{-2})+o(1)$ by the geometric lengths. Transfer all
   tests in each list by WC. For $0<\alpha<1/2$, the sums
   of $H_l\sqrt l$, $H_l l^{(1-\alpha)/2}$ and
   $\sqrt{H_l}l^{1/4}$ over the cells are respectively
   $O(H\sqrt s)$, $O(Hs^{(1-\alpha)/2})$ and
   $O(\sqrt H\,s^{1/4})$. For the truncated tests omit
   $O(\log s)$ positions at each join so the needed bits
   belong to their own cell. The resulting total cost
   $O(\log^2 s)$ and the initially omitted $M$ positions
   are negligible at all three scales. This proves LT (15).
   The multiplier bound and occupation identification in
   LT §§5.3–6 complete the pair law with the marked field.

Thus Tao's Proposition 1.11 can be omitted on this route
to the pair laws. It gives a separate harmonic comparison
in the original argument. The joint and mixed projection
estimates are still needed here. If one wants their proofs
within the same collection, start with MM §1, which uses
only the elementary laws LC (6), (7) and the pair decomposition.
Its nonnegative bound (6) proved in MM §§1.2–1.3 gives
LC (8) at $M=1$, including the logarithmic excess depth.
Apply the one-digit proof of LC (J) and sum out the total
to obtain the marginal bound needed in RC §1. For FCL (15)
use the same nonnegative bound of MM with at most one
discount removed per cut at cost $\lambda^{-1}$, as in §3.1.
This order avoids using the selected-family result inside
the proof of the Fourier estimate. It retains the methods
and antecedents credited in LC and MM.

## 6. Sources and scope

The paper inputs are [FCL](full-clock-law.md), [ML](minimum-local-time.md),
[LC](local-clocks.md) and [MM](mixed-moduli.md). The scalar and
harmonic comparisons there use [T. Tao, *Almost all orbits of
the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12, especially
Propositions 1.11, 1.14 and 7.3 of
[the corrected version](https://arxiv.org/abs/1909.03562v7).
The argument here uses the mixed-conductor comparison beyond
natural depth, even for $Q=1$. Retaining a short string at
the very end of a lift is the reason for this requirement.
This is a paper proof, with no assertion of priority or of
convergence for arbitrary positive orbits.
