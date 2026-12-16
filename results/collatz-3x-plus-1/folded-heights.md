# Counting large odd inputs by folding heights into one octave

[Return clocks](near-returns.md) · [Ordered pairs of levels](folded-pairs.md) · [Lean theorem](../../ConjectureLab/CollatzHeightCeiling.lean)

Suppose the ordinary Collatz map $C$ gives $C^K x=x$ at
$K=355504839929$ with all states at least $H=2^{71}$.
Let $N_M$ count the **distinct odd inputs strictly above** $M$
in this lap. The theorem `High.folded_population` gives

| $M$ | Lower bound on $N_M$ |
|---|---:|
| $31H$ | 2,339,016,995 |
| $33H$ | 1,122,250,368 |
| $34H$ | 595,291,223 |
| $35H$ | 68,332,078 |

The [paired code](folded-pairs.md) reaches $36.5H$.
All these conclusions require the stated floor and return. Neither a
convergence check for lower starts nor a search for a particular cycle
enters the proof.

## The grid after folding

The [return counts](../../ConjectureLab/CollatzHeightPeriods.lean) are
$p=217976794617$ halvings and $d=137528045312$ odd operations.
Since they are coprime, these are the counts for a simple lap.
List the odd inputs as $Y_i$ starting at any odd rotation, and let
$T_i$ count halvings from $Y_0$ up to $Y_i$. Thus $T_0=0$ and
$2^{T_{i+1}-T_i}Y_{i+1}=3Y_i+1$. Write
$$
 g=p\log 2-d\log 3=\sum_{i=0}^{d-1}\log(1+1/(3Y_i)).
$$
The [cost bound](../../ConjectureLab/CollatzReturnTimes.lean) implies
$3Hg\le6365666469$. All unmarked logarithms are natural.

For a threshold $M>0$ assign an input $Y_i\le M$ its unique level
$a_i\ge0$ with $M/2<F_i=2^{a_i}Y_i\le M$. Give larger inputs level
zero. Put $\lambda=\log(2)/665$ and
$$
 t_i=1054i-665T_i+665a_i.
$$
On any window of up to 665 inputs, resetting the indices and times at
its start, the [grid](../../ConjectureLab/CollatzHeightGrid.lean) and
[folded grid](../../ConjectureLab/CollatzHeightLevels.lean) give
$$
 \left|\log F_i-\log F_j-(t_i-t_j)\lambda\right|\le10^{-4}.
$$
Indeed $0\le\log3-1054\lambda$ and even 665 copies of this drift
plus $665/(3H)$ cost at most $10^{-4}$. Folding moves a point by
a multiple of 665 grid steps. The residues of the indices are all
distinct since $\gcd(1054,665)=1$.

## A lower charge for each level

Let $A=\sum_{i<d}a_i$. On a full window choose the **largest** grid
index $t_j$ among inputs at most $M$ and write $r_i=(t_j-t_i)\bmod665$
in $[0,664]$. These ranks are a permutation of $0,\ldots,664$.
When there is no such input use any permutation. For every $Y_i\le M$
we have $r_i\le t_j-t_i$ and $F_j\le M$, hence
$$
 3M\log(1+1/(3Y_i))\ \ge\ b_{r_i}2^{a_i},
 \qquad b_r=(9999/10000)^2\exp(r\lambda).
$$
One factor bounds $\exp(-10^{-4})$ from below and the other bounds
$3Y_i\log(1+1/(3Y_i))$ from below. See
[the charge estimates](../../ConjectureLab/CollatzHeightBlock.lean).

For coefficients $U,V$, choose weights $f_r\le2$ of mean at least
$U$ such that $f_r+Va\le b_r2^a$ for every integer $a\ge0$.
A larger input costs no level and can be charged 2. On a final
incomplete window the level term alone is covered because $2a\le2^a$
and $V\le1.99$. Adding all full windows in a disjoint partition and
the remainder proves
$$
                    U(d-665)+VA\le 3Mg+2N_M.                  \tag{1}
$$

Two choices used in Lean are as follows.

* For $U=1.44,\ V=0.999$, take $f_r=b_r$. The mean follows by a
  geometric sum and the level bound from $2^a\ge1+a$.
* For $U=1.42948,\ V=1.12$, subtract
  $1.12-(9999/10000)^2(1+0.00104232r)$ from $b_r$ for $r<116$.
  The total subtraction is at most $665(1.44-1.42948)$ by arithmetic
  summation. At $a=1$ use $\lambda\ge0.00104232$ and
  $\exp(r\lambda)\ge1+r\lambda$. For $a\ge2$ use $2^a\ge1+3a/2$.

[Rank weights](../../ConjectureLab/CollatzHeightRanks.lean) ·
[Level charges](../../ConjectureLab/CollatzHeightDeficit.lean) ·
[Improved weights](../../ConjectureLab/CollatzHeightWeights.lean)

## A short code bounds the deficit

Take the $d-n+1$ nonwrapping windows of length $n=48$.
At most $nN_M$ of them have an input above $M$. On a remaining window
let the pivot $k$ have the **smallest** grid index. Then
$0\le t_i-t_k<665$. Indeed 665 is excluded by the distinct residues,
and 666 or more would put the folded values more than a factor two
apart since $\lambda>10^{-4}$. Thus $k$ fixes all these differences
by their residues. The levels then fix the $T_i$ since $T_0=0$.

For two windows with the same pivot and levels, subtracting the common
recurrences gives
$$
  2^{T_{n-1}}(Y'_{n-1}-Y_{n-1})=3^{n-1}(Y'_0-Y_0).
$$
If the initial inputs differ, the last inputs differ by at least
$2\cdot3^{n-1}$ by oddness and divisibility. But their common last
level puts them in a half-open interval of length at most $M/2$.
For $M\le4\cdot3^{47}$ this is impossible.
The [decoder](../../ConjectureLab/CollatzHeightPacking.lean) therefore
recovers a distinct initial input from each such code.

With total level at most $s$, the number of
[codes](../../ConjectureLab/CollatzHeightWords.lean) is at most
$n\binom{n+s}{n}$ by stars and bars. A window of total level $b<u$
has deficit $u-b$ and is counted once at each $s=b,\ldots,u-1$.
Each position contributes its level to at most $n$ windows.
The [window sum](../../ConjectureLab/CollatzHeightWindows.lean) gives
$$
 u(d-n+1)\le n\binom{n+u}{n+1}+nA+unN_M.                   \tag{2}
$$
Combining (1) and (2) with $M=mH$ yields
$$
 U(d-665)+\frac V{48}\left(u(d-47)-48\binom{48+u}{49}\right)
       \le m\cdot6365666469+(2+Vu)N_M .
$$
Use the first weights with $u=8$ at $m=31$ and the second with $u=9$
at $m=33,34,35$. The two binomial terms including the factor 48 are
11132035200 and 79315750800. Rounding gives the displayed bounds.
The [next refinement](folded-pairs.md) preserves (1) and changes the
code in (2) to account for order constraints on adjacent levels.
