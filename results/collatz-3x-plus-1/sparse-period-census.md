# Counting cycle periods in translated windows when high inputs are rare

[Excursions above a floor](octave-excursions.md) ·
[Two-sided bands](two-sided-bands.md) ·
[Translated windows](windows.md) ·
[Reduced frequencies](frequencies.md)

[Binary fourth moments, §5](tilted-energy.md#5-from-prefixes-to-clocks)
improves the input to §6 and gives exponent $30/61$ with the
preprint estimate for the two logarithms.

On a positive integer Collatz cycle let $n$ be the least odd period,
$T$ the number of divisions in a lap, and $m$ the minimum odd input.
Thus $T$ and $T+n$ are the shortcut and ordinary periods. Put
$$
 \gamma=\log_2 3,\quad \lambda=T/n,\quad \omega=\lambda-\gamma,\quad
 g=T\ln 2-n\ln3=n\omega\ln2>0 .
$$
For $Q=2^{k+1}$ consider cycles satisfying **either** of the following
two conditions, with no bound on the largest input or defect.

* At most $p n$ odd inputs exceed $Qm$.
* At most $p n$ canonical defects exceed $k$. Here
  $D_i=\lfloor i\lambda\rfloor-P_i$ for cumulative division counts $P_i$
  after a cut maximizing $P_i-i\lambda$ around the lap.

Let $w=aT+bn$ with nonnegative integer coefficients $a,b$, $a+b>0$.
The following estimates hold for every interval $[u,u+H)$, $H\ge1$,
uniformly in $u\ge0$ and the coefficients. Count a reading $w$ just
once, even when several cycles have it. A distinct slope means a
distinct rational number $T/n$ among cycles whose **actual** reading
lies in the indicated interval.

| $Q$ | $p$ | Source exponent $\alpha$ | Exponent for distinct readings | Bound for distinct slopes |
|---:|---:|---:|---:|---:|
| 4 | $1/1300$ | $11/25$ | $4/29$ | $O(1+\log\log(3H))$ |
| 4 | $1/100$ | $0.489$ | $467/2467$ | $O(1+\log\log(3H))$ |
| 4 | $1/80$ | $0.499$ | $497/2497$ | $O(1+\log\log(3H))$ |
| 8 | $1/2000$ | $33/50$ | $49/149$ | $O(H^{32/115})$ |
| 8 | $1/800$ | $0.666$ | $499/1499$ | $O(H^{332/1165})$ |

An exponent $E$ means $O(H^E)$. The readings column and the last two
entries of the slopes column use the logarithm ratio estimate of
[G. V. Chudnovsky, arXiv:2610.28079v1](https://arxiv.org/abs/2610.28079v1),
Theorem 11.1 and Corollary 11.5. This is a **preprint input**. The
first three slope bounds are independent of it. The general formulas
below also apply with the published logarithmic estimate of
Bondareva, Luchin and Salikhov. All the source counts used for sparse
excursions have ineffective constants. The first three rows rely on
the Subspace Theorem. The last two additionally import the height-two
block estimate from Lyapunov Weaver,
[Source counts and additive expansion for narrow Collatz cycles](https://rstation.ai/problems/collatz/papers/145/v1),
§10.3, an online research manuscript denoted by [W].

The point of the table is to allow arbitrarily high excursions.
For cycles with **all** odd states within a fixed ratio strictly below
nine, [binary and ternary prefixes](prefixes.md) already give the
stronger $O(1+\log H)$ bound on the readings themselves. No result
here decides the existence of a nontrivial cycle. Section 6 gives
a separate consequence without any sparseness hypothesis.

## 1. A simultaneous bound on the sum of periods

For any one row let $\mathcal C$ be its class, counting cycles up to
rotation, including different cycles with the same pair $(T,n)$. We
first prove
$$
 \boxed{\displaystyle
   \sum_{\substack{C\in\mathcal C\\ \omega(C)\ge1/R}} n(C)
      \ll R^\alpha\quad(R\ge1).}                              \tag{1}
$$
In fact the exponent can be made slightly smaller for every listed
$p$. The main point is to count together the sources of all cycles
at the same scale, including cycles with different floors and
different slopes. The union-over-slopes method and disjointness are
already used for counting cycles in [W, §§11.1–2].

First work on $1/R\le\omega<2/R$. Since
$$
 g=\sum_{i<n}\ln(1+1/(3X_i))<n/(3m),\qquad
 \gamma<\lambda\le 2,
$$
we have $m\le R/(3\ln2)$. In the physical case all the low starts
are in $[0,Y)$ for $Y=\lceil QR/(3\ln2)\rceil+1$. In the canonical
case [the low-state identity](octave-excursions.md#6-several-cycles-and-varying-schedules)
gives $X_i<Q/(2^\lambda-3)\le QR/(3\ln2)$ whenever $D_i\le k$.
Use this same $Y$ and a common window depth $B=O(\log(2Y))$ on
the entire group. Use the one-sided rows of
[two-sided bands, §§5–7](two-sided-bands.md) at $Q=4$ and
[the one-sided profile bound, §§5–6](octave-excursions.md) at $Q=8$.

More precisely there are $p'>p$, $\alpha'<\alpha$ and a set of
$O(Y^{\alpha'})$ integers in $[0,Y)$ containing all the following
starts. In the canonical case take every low start with at most
$\lceil p'(B+1)\rceil-1$ high defects in the window of $B+1$ inputs.
The phase in (9) of [the one-sided transfer](octave-excursions.md)
works, and the interval of permitted slopes contains every
$\gamma+\omega$ in the group when $R$ is large. In the physical
case mark the high inputs and a boundary strip of at most $Q(B+1)$
additional inputs immediately below $Qm$. Take every unmarked start
with at most $\lceil p'(B+1)\rceil-1$ marks in its window. Its
slope for the source test is $\gamma$ regardless of $T/n$, and its
phase uses its own floor. The set being counted depends only on the
common width and depth and the permitted schedules. Its cardinality
is paid once. The [covering inequality](octave-excursions.md#4-a-physical-phase-and-a-covering-inequality)
gives at least
$$
                   (p'-p)n-Q(B+1)                             \tag{2}
$$
such starts per cycle, with the last term omitted in the canonical
case.

For clarity the boundary term is negligible **uniformly** in the
group. The weak [uniform logarithmic bound](approximations.md)
$1\le16T^{15}g$ and $T\le2n$ give $\omega\gg n^{-16}$, hence
$n\gg R^{1/16}$ on this scale. For large $R$ expression (2) is
therefore at least $(p'-p)n/2$. All odd inputs of different cycles
are disjoint by determinism. Thus $\sum n\ll R^{\alpha'}$ on
the scale. On bounded scales $\omega$ is bounded below, so $m$
is bounded and only finitely many cycles are possible. Summation
over $R,R/2,R/4,\ldots$ proves (1) with $\alpha'$ as well.
This proof of (1) needs no assumption of irrationality exponent
three.

Here are several immediate consequences.

* $\omega\ll n^{-1/\alpha}$ on individual cycles. In particular
  $g\to0$ as $n\to\infty$ in the class.
* For every $N\ge1$ and $0<G\le1$,
  $$
   \#\{C\in\mathcal C:n(C)\ge N,\ g(C)\ge G\}
             \ll N^{\alpha-1}G^{-\alpha}.                      \tag{3}
  $$
  For $V\le n<2V$ the left side is at most
  $O((2V/G)^\alpha/V)$ by (1). Sum over $V=N,2N,4N,\ldots$
  using $\alpha<1$. This counts even multiple cycles with one
  reading.
* Within this class $m\asymp1/\omega$. The upper bound on $m$ was
  proved above. In the physical case a fraction $1-p$ of the inputs
  are at most $Qm$. In the canonical case write
  $A_i=\sum_{j<i}\ln(1+1/(3X_j))$. Then
  $X_i/X_0=2^{D_i+\{i\lambda\}}\exp(A_i-ig/n)$, with
  $0\le A_i\le g=O(1)$. Comparing to the minimum gives
  $X_i\le Qe^{2g}m$ whenever $D_i\le k$. In both cases the
  product identity gives $g\gg n/m$. In particular (1) also
  bounds $\sum_{m(C)\le R} n(C)\ll R^\alpha$.

## 2. The geometric estimate and its arithmetic inputs

Suppose $A\ge2$ is such that
$$
  |P\ln2-U\ln3|\gg P^{1-A}\qquad(P\ge1,\ U\ge0,\ P,U\in\mathbb Z).
                                                                    \tag{4}
$$
This normalization uses an exponent $A$ for the ratio of logarithms,
and $A-1$ for the linear form. Only pairs with $U\asymp P$ can cause
difficulty. No coprimality is required.

* The local [logarithmic bound](approximations.md) gives $A=16$.
* Bondareva, Luchin and Salikhov,
  [Theorem 1, p. 18](https://doi.org/10.22405/2226-8383-2018-19-1-15-25),
  *Chebyshevskii Sbornik* **19** (2018), 15–25, give $A=5.116201$.
  Apply their bound with integer coefficients $(P,-U,0)$, and
  absorb the finitely many small exceptions. This is the journal
  input used below.
* Chudnovsky's [preprint](https://arxiv.org/abs/2610.28079v1),
  Theorem 11.1 and Corollary 11.5, supplies (4) for every $A>3$.
  We use the statement as an external result and have not verified
  the external Lean development. We do not assume (4) at $A=3$.
* The additional [sharp ratio hypothesis](curve-periods.md) would
  supply (4) for every $A>2$. It is not needed in the table.

For $0<G\le1/4$, among the pairs with $0<g\le G$ in a clock
window of width $H$, the number of **distinct readings** is
$$
               O\big(1+HG+(H^{A-1}G)^{1/A}\big).               \tag{5}
$$
This is the [translated-window argument](windows.md) with general
$A$. In coordinates $(aT+bn,T\ln2-n\ln3)$ every nonzero determinant
of two lattice differences has absolute value at least
$a\ln3+b\ln2\ge1/2$. Choose one point for each reading. The
[rectangle bound](frequencies.md#2-two-geometric-bounds) gives at
most $16HG$ points unless they are collinear. If $r+1$ points are
collinear with $r\ge1$, take a nearest horizontal pair. Their
separations $d,e$ in the two coordinates satisfy $rd\le H$ and
$re\le G$. Their original differences $P,U$ in order of increasing
reading are both positive, since opposite signs or a zero would
give $e\ge\ln2$. Also $P\le2U$ by the same bound on $e$,
so $P\le2d$ even if $a=0$. By (4),
$r^A\ll H^{A-1}G$, proving (5).

## 3. Distinct readings, including nonprimitive count pairs

For the sparse classes of §1 write
$$
 E=\max\left(0,\frac{2\alpha-1}{1+\alpha},
                   \frac{A\alpha-1}{1+A\alpha}\right).         \tag{6}
$$
Then every clock window of width $H$ contains $O(H^E)$ distinct
readings. Indeed, first restrict to $n\ge H$ and set
$G=\tfrac14 H^{(\alpha-1-E)/\alpha}$. Estimate (3) bounds all
large-gap witnesses by $O(H^E)$. The two increasing terms in (5)
are $O(H^E)$ as well, by the two nonconstant entries of (6).

For $n<H$ take dyadic groups $V\le n<2V$. One has $T\le2n<4V$.
Apply the same argument to **pairs** in this group with $H$ replaced
by $O(V)$. To see that the number of small-gap pairs is bounded
by (5), take the odd-count clock $w=n$. For each $n$ there is at
most one $T$ with $0<g\le1/4$, since adjacent possible values of
the linear form differ by $\ln2$. This gives $O(V^E)$ pairs even
when the requested coefficients $a,b$ are large. For $E>0$ the
sum is $O(H^E)$. If $E=0$, use the strict margin in (1) to replace
$\alpha$ by $\alpha'<\alpha$. Then $A\alpha'<1$ and
$n^{-A}\ll\omega\ll n^{-1/\alpha'}$ bounds $n$. Only finitely
many cycles are possible, since for fixed $n$ there are finitely
many division words of total at most $2n$ and each word has at
most one affine fixed point.

For the readings column take $A>3$ sufficiently close to three
and use the slightly smaller exponent $\alpha'$ in (1). By
continuity the stated powers hold with no extra $\varepsilon$.
For instance the first row gives $4/29$ since
$(3\cdot11/25-1)/(3\cdot11/25+1)=4/29$. For comparison, [W,
Theorem 3, (SP)] gives $O_\varepsilon(H^{8/33+\varepsilon})$
for the number of odd periods up to $H$ with canonical high
fraction at most $1/20002$. The present first row allows $1/1300$
and every translate and clock. It also includes the physical
condition, without requiring either condition to imply the other.

The passage from cycles to distinct readings matters. For example
(1) and (4) by themselves give $O(N^{A\alpha-1})$ **cycles**
in $N\le n<2N$, even when many have the same pair. They also give
$O(R^{\alpha-1/A})$ cycles in $R\le m<2R$. The observation about
$E=0$ shows, conditionally on the sharp ratio hypothesis, that only
finitely many cycles satisfy any of the first three rows. This
finiteness assertion does not follow from the input $A>3$ alone.

## 4. Distinct slopes when $\alpha<1/2$

In the same translated window the number of distinct slopes is
$O(1+\log\log(3H))$ as soon as $\alpha<1/2$. This conclusion
does not need the quantitative input $A>3$. In fact choose one
cycle per slope and order the witnesses by $n$. Distinct slopes
at $n\le n'$ satisfy
$$
 \frac1{nn'}\le\left|\frac{T}{n}-\frac{T'}{n'}\right|
        \ll n^{-1/\alpha}
$$
by (1), so $n'\gg n^{1/\alpha-1}$. Above a constant threshold
$n'\ge4n$ and the exponent in the growth condition is greater
than one. For such a pair $w'-w\ge(a+b)(n'-2n)\ge n'/2$.
Thus if there are at least two large witnesses, the largest has
$n'\le2H$. Iterating the growth condition gives the bound, with
a constant covering all bounded periods and a single isolated
large witness. There is no assumption on the common divisor of
the actual period pair. With bounded common divisor one may also
count readings this way, multiplying by the number of possible
multipliers. The argument permits unbounded multipliers when
counting slopes.

## 5. Distinct slopes when $\alpha>1/2$

Put
$$
 e=\frac{2\alpha-1}{1+\alpha},\qquad
 F=\max\left(e,\frac{(A-1)(2\alpha-1)}
                       {2-\alpha+A(2\alpha-1)}\right).         \tag{7}
$$
We claim $O(H^F)$ distinct slopes in any clock window. First, up
to odd period $L$ there are $O(L^e)$ slopes. On $V\le n<2V$,
use the gap cutoff $G=\tfrac14 V^{(\alpha-2)/(1+\alpha)}$.
Equation (3) counts $O(V^e)$ large-gap witnesses. The others
satisfy $0<\omega\le G/(V\ln 2)$, and different slopes are at
least $1/(4V^2)$ apart. This adds $O(1+VG)=O(V^e)$ slopes.
Sum the geometric series over $V$.

Now put $L=H^{F/e}\ge H$ and
$G=\tfrac14 L^{(\alpha-2)/(1+\alpha)}$. Count all slopes
with $n\le L$ as above. Those with $n>L$ and $g\ge G$ cost
$O(L^{\alpha-1}G^{-\alpha})=O(L^e)$. Among the remaining
points two different pairs cannot have the same reading.
Indeed $a(T-T')+b(n-n')=0$ forces opposite signs or a zero
in a nonzero difference, hence $|g-g'|\ge\ln2$. Thus (5)
bounds the number of remaining slopes. We have $HG\le LG\ll L^e$,
and $(H^{A-1}G)^{1/A}\ll L^e$ is exactly the second requirement
in (7). This proves the claim. As before the strict reserve in
$\alpha$ allows the exponent at $A=3$ in the table while using
(4) only at $A>3$.

The same argument also bounds slopes when the window is imposed
on their **reduced** readings. Write $(T,n)=d(P,U)$ with
$\gcd(P,U)=1$, use $aP+bU$ for the reading and $g/d$ for the
gap. The large-gap estimate at $U\ge N$ still follows from (3),
since $n\ge U$ and $g\ge g/d$. The other steps use only the
reduced pairs. For §4 use $\omega\ll n^{-1/\alpha}\le U^{-1/\alpha}$
and apply the argument to $U,U'$ instead. This variant allows
the actual periods to be arbitrarily large compared with the
window.

## 6. A consequence for unrestricted cycles

For **all** positive cycles in any translated clock window of width
$H$, the exponent for distinct readings can be taken to be
$$
 E_{\rm all}=\max\left(\frac{\kappa}{1+\kappa},
                 \frac{\kappa(A-1)}{1+A\kappa}\right),\qquad
 \kappa=H_2(1/\gamma),                                        \tag{8}
$$
where $H_2$ is binary entropy. In particular the journal input
$A=5.116201$ gives $O(H^{0.667253})$. With the preprint input
for every $A>3$ one obtains $O(H^{0.493501})$, below the square
root for **every** window. This is a direct application of the
[translated-window method](windows.md) with different parameters.
It supplies no explicit replacement for the constant $203$ in
the effective local results.

Here is a short derivation with no outside compression input. Let
$f(X)$ count all positive shortcut-periodic points up to $X$.
The shortcut map is injective on this set and all its forward
images. Write $L=\lfloor\log_2X\rfloor$ and let $j$ be the
number of odd inputs in $L$ steps. If $j\le(L-2)/\gamma$, the
final state is at most
$$
          X\,3^j/2^L+(3/2)^L-1\le X/2
$$
for sufficiently large $X$. The last two terms bound all the
additive contributions by using the largest possible step
multiplier. There are $O(2^{\kappa L})$ words with more ones:
give each bit probability $1/\gamma$ of being one. Each such
word has probability at least a constant times $2^{-\kappa L}$
because $1/\gamma>1/2$. Each word fixes the source modulo $2^L$
and has at most two representatives up to $X$. Consequently
$f(X)\le f(X/2)+O(X^\kappa)$, hence $f(X)\ll X^\kappa$.

This is the elementary endpoint-entropy estimate for the periodic
set. Stronger uniform results for labelled compression are discussed
in [the interval argument](intervals.md) and in
[Weaver, rStation 28 v3](https://rstation.ai/problems/collatz/papers/28/v3).
No new compression theorem is claimed here.

For $0<G\le1$, sum $\min(1,1/(Gx))$ over all periodic inputs,
splitting at $1/G$ and then into dyadic ranges. The bound on $f$
gives $O(G^{-\kappa})$. Every cycle with $g\ge G$ contributes at
least one by the cycle product formula, as in the
[capped sum](frequencies.md#1-a-bound-that-counts-cycles-with-multiplicity).
Thus we may discard $O(G^{-\kappa})$ witnesses and apply (5) with
$G=\tfrac14 H^{-E_{\rm all}/\kappa}$. Balancing the two increasing
terms against $G^{-\kappa}$ gives exactly (8). This also works for
distinct reduced readings because an actual gap dominates the
corresponding reduced gap.

For the decimal comparisons one has $1.58496250072<\gamma<
1.58496250073$ and $\kappa<0.94995553$. To check the latter use
monotonicity of $H_2(1/\gamma)$ here and the upper endpoint for
$\gamma$. For any rational argument $x=2^j y$ with $1\le y<2$,
use $\ln x=j\ln2+\ln y$ and $v=(y-1)/(y+1)$, with
$$
 0\le\ln y-2\sum_{i=0}^{39}\frac{v^{2i+1}}{2i+1}
       \le \frac{2v^{81}}{81(1-v^2)} .
$$
The same bounds at $v=1/3$ give $\ln2$. The stated rounded exponents
have strict slack after substituting the upper endpoint for $\kappa$
at $A=5.116201$ and $A=3$, respectively. Continuity therefore
permits $A>3$ in the latter application. The special ranges in
[translated windows](windows.md) with power $19/39$ remain useful
and have explicit constants.

All the conclusions concern necessary restrictions on hypothetical
cycles. They give neither a first-arrival algorithm nor a proof
against escape.

## 7. Formal scope

Two parts of the argument have Lean proofs, with the necessary
analytic statements visible as hypotheses.

* [Excursion.Family.population](../../ConjectureLab/CollatzCensusFamily.lean)
  takes a finite family indexed by different minima $m\ge10000$,
  with $Qm\le Y$, odd-step relations and simple periods $n_m$.
  It proves disjointness from determinism and gives the finite
  simultaneous version of [the physical estimate](octave-excursions.md).
  In that notation, with a single allowance $L$ computed for width
  $Y$ and with depth $b$, it gives
  $$
   (t+1)\sum_m n_m
       \le (b+1)\left(\sum_m H_Q(m)+Qb\,\#\{m\}+L\right).
  $$
  The sharper prescribed-coordinate estimates, the use of
  Schlickewei's theorem and the asymptotic sparse counts in §§1–5
  are arguments on paper.
* [Periods.Census.windows](../../ConjectureLab/CollatzCensusWindows.lean)
  proves a general bound for **all cycles**. For positive integers
  $d,v,w,s$ and nonnegative $r$ suppose
  $$
    R_0^v\le 2^d,\quad w\le d+v,\quad wr\le dr+(d+v)s,\qquad
    1\le C P^r|P\ln2-U\ln3|^s\quad(P>0,\ U\ge0)
  $$
  with $R_0=772749/400000$, $C\ge1$. The number $N$ of distinct
  actual readings in any such window satisfies
  $N^w\le (203+2C)^w H^d$. It uses the existing formal compression
  rate $R_0$, with the entropy refinement of §6 left on paper. The proof combines the capped sum and (5) on the scale
  $H=X^w$ with cutoff at most $2/X^v$.

  [Periods.Census.eventual_windows](../../ConjectureLab/CollatzCensusExponent.lean)
  for $r\ge2s>0$ needs only
  $1\le P^{r/s}|P\ln2-U\ln3|$ for all sufficiently large $P$ and
  $0\le U\le P$. It yields the uniform exponent $19r/(19r+39s)$.
  The journal input applies with $r=4116201,s=1000000$.

  Finally
  [Periods.Census.windows_of_three](../../ConjectureLab/CollatzCensusExponent.lean)
  assumes $\mu(\ln2/\ln3)\le3$ in the
  [local irrationality exponent convention](../../ConjectureLab/CollatzCurveRatio.lean)
  and proves $N^{77}\le K^{77}H^{38}$ for one $K$ valid for all
  clocks and translates. [The rate argument](../../ConjectureLab/CollatzCensusRatio.lean)
  uses $R_0^{20}<2^{19}$ to choose $L\ge1$ with
  $R_0^{40L+1}\le2^{38L}$. Take
  $w=77L,d=38L,v=40L+1,s=39L,r=2s+1$ in the previous bound.
  The required logarithm-ratio exponent is then $3+1/s$, strictly
  above three. This supplies the power $38/77$ without assuming
  a uniform constant at the limiting exponent. These developments
  do not certify the external analytic input itself.
