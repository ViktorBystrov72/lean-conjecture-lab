# Reusing bounds on two odd runs to certify 24 and 95 valleys

For the shortcut Collatz map $T(2x)=x$, $T(2x+1)=3x+2$, count one valley per even-to-odd edge, including the edge to the endpoint. We allow a positive closed walk to traverse a shorter cycle more than once. A nontrivial closed walk avoids 1. Write $z$ for the minimum, $p>0$ for the length and $d$ for the number of odd inputs.

**Theorem.**

* With at most 24 valleys, $z<3145728$. There is no such nontrivial closed walk.
* With at most 95 valleys, $z<2^{71}$. Consequently, if all positive integers below $2^{71}$ reach 1, there is no nontrivial closed walk with at most 95 valleys.

The [Lean certificate](../../ConjectureLab/CollatzSparseWindowCertificates.lean) proves both minimum bounds without external hypotheses. The first exclusion uses the [formal proof of the smaller convergence range](../../ConjectureLab/CollatzRoundRange.lean). In the second exclusion the larger range is an explicit premise. It is the result reported by D. Barina, [*Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0), *The Journal of Supercomputing* **81** (2025), article 810, Section 6 and Table 10. The large computation has no formal verification here.

We use the [low-source count and gap inequalities](sparse-valley-certificates.md) and the [two-run congruence](sparse-minimum-certificates.md#2-bounding-those-two-runs-by-residues). The additional observation is that the congruence can be applied at successive starts, with only a common lower bound on all vertices. The last five rows of one short table serve both claims.

## 1. A reusable estimate at any pair boundary

Let $m,N,C,B,N'$ be nonnegative integers with
$$
 200\le2^m,\qquad N\le B,\qquad
 317N<200m+198(C+1),\qquad
 200N+117B\le200N'+396. \tag{1}
$$
Suppose that for $0\le a\le N$ and $1\le c\le C$ the least nonnegative residue
$$
 R_{a,c}=\left((2/3)^a(1-2^c)\right)\bmod 2^{B+1+c} \tag{2}
$$
lies outside $(2^m,2^N]$. Division by 3 denotes the modular inverse. For exact evaluation use the common power of two $W=2^{B+1+C}$ and the [integer inverse test](sparse-minimum-certificates.md#2-bounding-those-two-runs-by-residues).

Suppose a segment of two consecutive pairs $1^a0^c1^b0^e$ starts at $x<2^N$ and every visited value is at least $2^m$. The first zero run is nonempty. Then $a+b\le B$, and if $e>0$ the endpoint $w$ satisfies $w<2^{N'}$.

Indeed, at the intermediate source $y=T^{a+c}x$ we have $y\ge2^m$. By the [height loss](sparse-minimum-certificates.md#1-a-geometric-bound-with-the-even-steps-retained), with $h(v)=\log_2(v+1)$,
$$
 a\le h(x)\le N,\qquad 200h(y)+198c\le200h(x)+117a\le317N.
$$
This gives $1\le c\le C$. The exact pair identity and $2^b\mid y+1$ give $x+1=R_{a,c}$ whenever $a+b>B$. This is impossible since $2^m<x+1\le2^N$. If $e>0$, applying the height loss again gives
$$
 200h(w)+396\le200N+117(a+b)\le200N'+396 .
$$
Thus $w+1\le2^{N'}$. The proof used $x,y\ge2^m$. It permits $y<x$.

Call a row $(N,C,B,N')$ valid for $m$ when it passes (1) and (2). Suppose $r$ valid rows fit consecutively, starting at $N_0$ and ending at $N_r$, with successive odd bounds $B_1,\ldots,B_r$. For a path of at most $2r+j$ pairs, starting below $2^{N_0}$ and staying at least $2^m$, the odd count satisfies
$$
 d\le\sum_{i=1}^r B_i + D(N_r,j),\qquad
 D(n,s)=\left\lfloor\frac{29n(46^s-29^s)}{17\cdot29^s}\right\rfloor . \tag{3}
$$
Remove two pairs at a time and use the [elementary geometric bound](sparse-valley-search.md#1-two-choices-of-an-exponent) on the remainder. If only one pair is left at a cut, the divisibility of the source plus one bounds its odd count by the current $N\le B$. If the last zero run is empty, the second pair can contribute its odd count, and no endpoint estimate is needed. This proves (3) also for paths ending early.

## 2. The seven rows

Take $m=21$. Each row passes (1) and (2).

| $N$ | $C$ | $B$ | $N'$ |
| ---: | ---: | ---: | ---: |
| 28 | 23 | 30 | 44 |
| 44 | 49 | 51 | 77 |
| 77 | 110 | 84 | 125 |
| 125 | 200 | 130 | 200 |
| 200 | 300 | 206 | 319 |
| 319 | 500 | 325 | 508 |
| 508 | 800 | 515 | 808 |

The following two instances of (3) are used.

* Starting below $2^{28}$, all seven rows and $j=10$ cover 24 pairs and give $d\le138944\le190000$.
* Starting below $2^{77}$, the last five rows and $j=85$ cover 95 pairs and give $d\le147892553949640985490\le205465000000000000000$.

The weaker rounded bounds on the right simplify the final comparisons.

## 3. Gap tests

For clarity, here are the full rules for the remaining integer checks. Use $K$ for the valley budget, $g=p\ln2-d\ln3$, $A=\operatorname{binary}(320)$ and $H=2^{320}$ from the [binary enclosure](sparse-valley-search.md#4-exact-comparisons-with-short-integers). For a row $(q,a,r,b)$ and any proved $d\le D$, require
$$
 qb=ra+1,\quad 0<r,\quad b\le r,\quad
 a(A+2)<qH,\quad rH<bA,\quad 46D+42K<29(q+r).
$$
Then $g>G=693(qH-a(A+2))/(1000H)$ by the [gap lemma](sparse-valley-certificates.md#2-integer-rows-for-a-lower-gap).

An initial row takes $n=148+32K$ with $z<2^n$, sets $D=D(n,K)$, and uses $K\le XG$ to infer $z<X$ from $zg\le K$. Each further shrinking row uses the new $n$ in place of the initial one.

Once $z<Y=2^n$, let $\ell$ be the number of pair sources below $Y$. It is positive. For $l\le\ell\le u$, choose $D=D(n,K-l+1)+(l-1)n$. The [joint count and charge bounds](sparse-valley-certificates.md#1-the-low-sources-have-two-effects) give $d\le D$ and
$$
 g\le\frac{u}{X}+\frac{K-u}{Y}\quad\text{if }0<X\le z<Y.
$$
Thus $0<X\le Y$ and $u/X+(K-u)/Y\le G$ certify $z<X$. A final row uses the same charge inequality with the independent upper bound on $d$ from Section 2, obtained under the contrary assumption $z\ge X$. Here and throughout, the lower endpoint $l$ controls the odd bound and the upper endpoint $u$ controls the charge. The total pair budget remains $K$.

### 24 valleys

Set $K=24$, $X_0=3145728$ and $Y=2^{32}$. The entries in the second column are exclusive upper bounds on $z$.

| Use | $X$ | $q$ | $a$ | $r$ | $b$ |
| --- | --- | ---: | ---: | ---: | ---: |
| Initial | $2^{32}$ | 102225496 | 64497107 | 85137581 | 53715833 |
| $12\le\ell\le24$ | $X_0$ | 24727 | 15601 | 25781 | 16266 |
| $1\le\ell\le11$ | $2^{28}$ | 301994 | 190537 | 5310149 | 3350331 |
| Final, $1\le\ell\le11$ | $X_0$ | 125743 | 79335 | 176251 | 111202 |

In the last row assume $X_0\le z<2^{28}$. Every vertex exceeds $2^{21}$, so the seven rows apply with $D=190000$. This proves $z<X_0$, and the formal range proof excludes a nontrivial closed walk.

### 95 valleys

Set $K=95$, $X_0=2^{71}$ and $Y=2^{85}$.

| Use | $X$ | $q$ | $a$ | $r$ | $b$ |
| --- | --- | ---: | ---: | ---: | ---: |
| Initial | $2^{88}$ | 49373105075258054570781 | 31150961018190238869556 | 61634901505108962721385 | 38887293218019448937881 |
| Shrink from $n=88$ | $2^{85}$ | 325919355854421968365 | 205632218873398596256 | 2484215754218249099654 | 1567365633627252180645 |
| $9\le\ell\le23$ | $X_0$ | 43497921996957973433 | 27444133206411171953 | 36143248623210700400 | 22803850947114245497 |
| $24\le\ell\le95$ | $X_0$ | 58522654907419287 | 36923684239085495 | 9881527843552324 | 6234549927241963 |
| $1\le\ell\le8$ | $2^{77}$ | 325919355854421968365 | 205632218873398596256 | 2484215754218249099654 | 1567365633627252180645 |
| Final, $1\le\ell\le8$ | $X_0$ | 123139092617126647266 | 77692117359936589403 | 202780263237295321099 | 127940101513462006853 |

If $X_0\le z<2^{77}$, every vertex exceeds $2^{21}$. Use the last five rows with $D=205465000000000000000$ to justify the final gap test. This finishes the proof of the second minimum bound. The additional convergence hypothesis now implies exclusion.

## 4. Status and formal statements

Only integer arithmetic is needed in the displayed checks. Larger residue tables are split into consecutive intervals of $a$ and reduced by `decide +kernel`. The [general chaining lemma](../../ConjectureLab/CollatzSparseWindow.lean), [splitting lemma](../../ConjectureLab/CollatzSparseWindowSlices.lean) and [concrete tests](../../ConjectureLab/CollatzSparseWindowCertificates.lean) use the height and residue lemmas from the [earlier certificates](sparse-minimum-certificates.md).

~~~lean
import ConjectureLab.CollatzSparseWindowCertificates
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive

#check Window.common
#check Minimum.twenty_four
#check no_twenty_four
#check Minimum.ninety_five
#check Verified.no_ninety_five

#print axioms Window.checked
#print axioms Window.prepend
#print axioms Window.common
#print axioms Minimum.twenty_four
#print axioms no_twenty_four
#print axioms Minimum.ninety_five
#print axioms Verified.no_ninety_five
~~~

In Lean 4.36.0 all 26 [dependency reports](Audit.lean) for this module used only subsets of `propext`, `Classical.choice` and `Quot.sound`. All five signature checks succeeded.

For the published 91-valley result see C. Hercher, [*There are no Collatz $m$-cycles with $m\le91$*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf), *Journal of Integer Sequences* **26** (2023), Article 23.3.5, and the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf). The computational manuscripts [rStation 206](https://rstation.ai/problems/collatz/papers/206/v1) and [rStation 247](https://rstation.ai/problems/collatz/papers/247/v1) report larger counts. We make no record claim and do not use those manuscripts to infer either bound.
