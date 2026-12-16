# Ordered pairs raise the folded-height bound to 36.5H

[Folded heights](folded-heights.md) · [Return clocks](near-returns.md) · [Lean theorem](../../ConjectureLab/CollatzFoldPopulation.lean)

Let $C(y)=3y+1$ for odd $y$ and $C(y)=y/2$ for even $y$.
Put $H=2^{71}$ and $K=355504839929$.
Suppose $C^K(x)=x$ and $C^i(x)\ge H$ for $0\le i\le K$.
Write $N_M$ for the number of **distinct odd integers** strictly above $M$
among the inputs $C^i(x)$ with $0\le i<K$.

**Theorem.** Such a return requires
$$
N_{36H}\ge 235943900,\qquad N_{36.5H}\ge 13679010.
$$
The floor and return are explicit hypotheses. These necessary conditions
do not exclude this period.

## Which pairs are ordered?

Consider $n$ consecutive odd inputs of this return, indexed from zero,
with $Y_i\le M$ throughout and $1\le n\le665$.
Let $T_i$ count halvings from the first odd input. Write
$F_i=2^{a_i}Y_i$ with $a_i$ the unique nonnegative integer giving
$M/2<F_i\le M$. The [folded grid](../../ConjectureLab/CollatzHeightPacking.lean)
has indices $t_i=1054i-665T_i+665a_i$. For a minimizing position $k$,
the ranks $r_i=t_i-t_k$ lie in $[0,664]$. The pivot $k$ therefore
fixes every rank by $r_i=(389i+276k)\bmod665$.

Select edges with $r_{i+1}\ge389$. Then $r_{i+1}=r_i+389$ and
$r_i<276$, so selected edges are disjoint. The compulsory halving gives
$a_{i+1}-a_i=T_{i+1}-T_i-1\ge0$. Summing
$$
r_i+665\,\mathbf1_{\{r_{i+1}\ge389\}}=r_{i+1}+276
$$
gives at least $\lfloor276(n-1)/665\rfloor$ selected edges.
Fix $p\ge1$ up to that bound. For each pivot choose $p$ such edges
using only the pivot.

On each chosen edge replace the levels $(a,b)$ by $a$ of weight two
and $b-a$ of weight one. The original pair is recovered by addition.
If the heavy coordinates sum to $j$, the remaining $n-p$ coordinates
have sum at most $s-2j$ for a word of total level at most $s$.
With $L$ labels recording at least the pivot, there are at most
$$
B(s)=L\sum_{0\le j\le s/2}
\binom{p+j-1}{j}\binom{n-p+s-2j}{s-2j}
$$
codes. Equal pivots and levels imply equal halving times since
$t_i-t_k=r_i$ and $T_0=0$.

## Why 53 labels suffice for 45 inputs

For two traces $Y,Z$ with common halving times, subtraction gives
$$
2^{T_{n-1}}(Z_{n-1}-Y_{n-1})=3^{n-1}(Z_0-Y_0).
$$
Thus unequal starts give distinct endpoints whose difference is
divisible by $3^{n-1}$ and even. At $n=48$ the last level already
confines both endpoints to one interval of length at most $M/2$.
For $M\le4\cdot3^{47}$ the code therefore determines the start.
The [48-position estimate](../../ConjectureLab/CollatzFoldCeiling.lean)
uses $p=19$, $L=48$ and $M=36H$ to give $N_{36H}\ge17509923$.

To use shorter words take two traces $Y,Z$ with common pivot and levels.
Write their folded values as $F,G$ and put $\lambda=\log(2)/665$.
The grid inequalities in the two traces give
$$
r_i\lambda\le\log F_i-\log F_k+10^{-4},\qquad
(r_j-r_i)\lambda\le\log G_j-\log G_i+10^{-4}.
$$
Add them and use $G_j\le M<2F_k$. The intermediate rank cancels and
the equal levels at $i$ cancel as well, giving
$$
\log Z_i-\log Y_i\le (665-r_j)\lambda+2\cdot10^{-4}.
$$
If the right side is at most $\delta$, then
$Y_i/Z_i\ge e^{-\delta}\ge1-\delta$, so $Z_i-Y_i\le\delta M$.

Take $n=45$, $p=18$ and $M\le140\cdot3^{44}$. Compare at $i=44$
with the trace of larger start called $Z$. Use $\lambda\le0.00104233$.

* For $k<4$ choose $j=k+41$, of rank 654. For $k\ge12$ choose
  $j=k-12$, of rank 652. Either gives $\delta=0.014$, so the
  difference is below $2\cdot3^{44}$.
* For $4\le k<12$ choose $j=k+29$, of rank 641. Here $\delta=0.026$
  suffices. Also record the last odd input modulo four, a single bit.
  Equal labels then force a difference divisible by $4\cdot3^{44}$,
  while $0.026M<4\cdot3^{44}$.

Thus equal codes force equal starts. Only eight pivots need a second
label, giving $L=45+8=53$.

## Charging the full lap

The [lap argument](../../ConjectureLab/CollatzHeightCeiling.lean)
gives $d=137528045312$ distinct odd inputs, $217976794617$ halvings
and $3Hg\le6365666469$ for $g=217976794617\log2-d\log3$.
Let $A$ be the total level, assigning zero to inputs above $M$.
At most $45N_M$ windows contain such an input. Sum $B(s)$ over
$0\le s<11$ to bound the total deficits below 11 in the remaining
windows. Each input belongs to at most 45 windows, giving
$$
11(d-44)\le \sum_{s=0}^{10}B(s)+45A+11\cdot45N_M.
$$
Lean proves $\sum_{s=0}^{10}B(s)=68424201457$. The
[calibrated weight](../../ConjectureLab/CollatzHeightWeights.lean)
gives $1.42948(d-665)+1.12A\le3Mg+2N_M$. Hence for $M=mH/2$
and integers $1\le m\le90$,
$$
1.42948(d-665)+\frac{1.12}{45}\bigl(11(d-44)-68424201457\bigr)
\le \frac{m}{2}\,6365666469+(2+11\cdot1.12)N_M.
$$
Taking $m=72,73$ and rounding up proves the stated counts.

[Pair selection](../../ConjectureLab/CollatzFoldPairs.lean) ·
[Packing](../../ConjectureLab/CollatzFoldBudget.lean) ·
[Windows](../../ConjectureLab/CollatzFoldWindows.lean) ·
[Grid span](../../ConjectureLab/CollatzFoldSpan.lean) ·
[Labels](../../ConjectureLab/CollatzFoldShort.lean) ·
[Population](../../ConjectureLab/CollatzFoldPopulation.lean)
