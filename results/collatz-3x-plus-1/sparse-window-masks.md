# Parallel residue checks and bounds for 30 and 101 valleys

Consider the shortcut map $T(2x)=x$, $T(2x+1)=3x+2$. A valley is an even-to-odd edge. We count the edge to the final endpoint and allow a positive closed walk to traverse the same cycle several times. A nontrivial walk avoids 1. Denote the minimum by $z$, the positive length by $p$, the number of odd inputs by $d$ and the valley budget by $K$.

**Theorem.** Both bounds on the minimum are unconditional.

* If $K=30$, then $z<3145728$. There is no nontrivial closed walk with at most 30 valleys.
* If $K=101$, then $z<2^{71}$. If every positive integer below $2^{71}$ reaches 1, there is no nontrivial closed walk with at most 101 valleys.

The [certificate](../../ConjectureLab/CollatzSparseMaskCertificates.lean) proves both minimum bounds in Lean. The first exclusion uses the [formal proof of the smaller verification range](../../ConjectureLab/CollatzRoundRange.lean). The second exclusion has an explicit additional premise. D. Barina reports the required verification in [*Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0), *The Journal of Supercomputing* **81** (2025), article 810, Section 6 and Table 10. No part of the proof formalizes that large computation. Neither minimum bound needs the Subspace Theorem.

There are two changes to the [seven-row certificate](sparse-window-certificates.md). A bit mask checks all lengths of the intervening even run simultaneously. A separate estimate controls the total number of odd steps by charging a fixed amount per low source and a different amount per high source.

## 1. Simultaneous tests

Take a segment $1^a0^c1^b0^e$ with $c\ge1$ in the parity word. Let $x<2^n$ be the source and $y=T^{a+c}x$. All vertices are assumed to be at least $2^m\ge200$. The [pair identity and height estimate](sparse-minimum-certificates.md#1-a-geometric-bound-with-the-even-steps-retained), with $h(x)=\log_2(x+1)$, give
$$
\begin{aligned}
 &2^a(2^cy+1)=3^a(x+1),\qquad
   2^a\mid x+1,\qquad 2^b\mid y+1,\\
 &a\le n,\qquad b\le h(y),\qquad
 200h(y)+198c\le200n+117a .
\end{aligned} \tag{1}
$$
Choose integers $C,B,g,N$ such that
$$
 317n<200m+198(C+1),\qquad n\le B,\qquad B+1=n+g,\qquad
 200n+117B\le200N+396 . \tag{2}
$$
It follows that $c\le C$. We will certify $a+b\le B$. For $317a+200\le200g$, (1) already gives $200(a+b)\le200n+317a\le200B$.

For the other values of $a$, choose $W=2^{n+g+C}$ and let $U$ be any nonnegative representative of $(2/3)^a\bmod W$. If $a+b>B$, the [two-run congruence](sparse-two-run-exact.md) gives
$$
 U\equiv 2^cU+(x+1)\pmod {2^{n+g+c}}. \tag{3}
$$
Put $v=\lfloor U/2^n\rfloor$. A congruence modulo $2^{n+c}2^g$ implies congruence of the two floor quotients by $2^{n+c}$ modulo $2^g$. The quotient on the left of (3) is $\lfloor v/2^c\rfloor$. Since $0<x+1\le2^n$, the quotient on the right is $v$ or $v+1$. Thus
$$
 \lfloor v/2^c\rfloor\equiv v\quad\text{or}\quad v+1\pmod {2^g}. \tag{4}
$$
The possible carry is essential.

Write $K_C=2^{C+1}-1$. For $w=v,v+1$ start a mask $M$ at $K_C$. For each $i=0,\ldots,g-1$ put $S=\lfloor v/2^i\rfloor$. If bit $i$ of $w$ is zero replace $S$ by $S\operatorname{xor}K_C$. Update $M$ by bitwise AND with $S$. After $i$ updates, bit $c$ for $0\le c\le C$ is set exactly when the first $i$ bits of $\lfloor v/2^c\rfloor$ and $w$ agree. The induction follows directly by comparing bit $c+i$ of $v$ with bit $i$ of $w$. Therefore if both final masks are at most one, (4) is impossible for every $1\le c\le C$. The test is sufficient. A mask containing another set bit on its own does not produce a counterexample.

For a successful test for all $0\le a\le n$ we have $a+b\le B$. If $e>0$, both pairs lose at least $198/200$ in the height estimate. Thus
$$
 200h(T^{a+c+b+e}x)+396\le200n+117(a+b)\le200N+396.
$$
In particular the endpoint is below $2^N$. This is the same `Window m n B N` specification as for a direct residue check. A final segment can use the odd bound even if $e=0$.

### Cost

A sequential implementation can maintain $0\le U<W$ starting from $1$. To advance from $a$ to $a+1$, choose $k\in\{0,1,2\}$ so that $2U+kW$ is divisible by 3, divide by 3 and reduce modulo $W$. This costs $O(n+g+C)$ bit operations by division by a small constant. Each of the $2g$ mask updates also costs $O(n+g+C)$ bit operations. For $C=O(n)$ and $g=O(\log n)$ the cost per table is $O(n^2\log n)$ bit operations with $O(n)$ working bits. These are bounds for the stated implementation, conditional on the choice of widths. There is no assertion that such widths always pass. The Lean reduction splits the range of $a$ into slices, uses modular binary powering for the first coefficient of each slice and ordinary modular multiplication within each slice. The cost assertion is separate from the kernel proof.

## 2. One list of windows

Take $m=21$. Rows 1 through 7 are the [direct residue checks](sparse-window-certificates.md#2-the-seven-rows). The [remaining rows](../../ConjectureLab/CollatzSparseMaskTables.lean) pass the test of Section 1 with $g=36$.

| Row | $n$ | $C$ | $B$ | $N$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 28 | 23 | 30 | 44 |
| 2 | 44 | 49 | 51 | 77 |
| 3 | 77 | 110 | 84 | 125 |
| 4 | 125 | 200 | 130 | 200 |
| 5 | 200 | 300 | 206 | 319 |
| 6 | 319 | 500 | 325 | 508 |
| 7 | 508 | 800 | 515 | 808 |
| 8 | 808 | 1272 | 843 | 1300 |
| 9 | 1300 | 2060 | 1335 | 2079 |
| 10 | 2079 | 3307 | 2114 | 3314 |
| 11 | 3314 | 5284 | 3349 | 5272 |
| 12 | 5272 | 8419 | 5307 | 8375 |
| 13 | 8375 | 13387 | 8410 | 13293 |

For consecutive rows $u,\ldots,v$ followed by at most $s$ more pairs let
$$
 D(n,s)=\left\lfloor\frac{29n(46^s-29^s)}{17\cdot29^s}\right\rfloor,\qquad
 F(u,v,s)=\sum_{i=u}^v B_i+D(N_v,s). \tag{5}
$$
This bounds the odd count for a segment of **at most** $2(v-u+1)+s$ pairs starting below $2^{n_u}$ and staying above or at $2^{21}$. Remove each pair of pairs using its window. If there is only one pair left, its number of odd inputs is at most the current $n_i\le B_i$. A pair which is followed by a further pair must end in a nonempty zero run. Thus only a final window can lack the endpoint estimate, and in that case no further estimate is needed. For the tail use the [elementary geometric bound](sparse-valley-search.md#1-two-choices-of-an-exponent).

The following rounded bounds from (5) will be convenient.

| Allowed pairs | Start below | Expression | Bound |
| ---: | ---: | ---: | ---: |
| 30 | $2^{44}$ | $F(2,13,6)$ | 3000000 |
| 30 | $2^{28}$ | $F(1,13,4)$ | 190000 |
| 101 | $2^{125}$ | $F(4,13,81)$ | $10^{21}$ |
| 101 | $2^{77}$ | $F(3,13,79)$ | 205465000000000000000 |

## 3. Affine bounds between low sources

Start a walk at a minimum $z<Y=2^n$. Read the parity word as successive pairs $1^a0^c$. The minimum is odd and its predecessor is even, so the number of pairs is the number of valleys. Count a pair as low when its source is below $Y$. Let $\ell$ and $j$ be the numbers of low and high pairs. Then $\ell\ge1$ and $\ell+j\le K$. The logarithmic increment satisfies the [joint charge inequality](sparse-valley-certificates.md#1-the-low-sources-have-two-effects)
$$
 0<\Delta=p\ln2-d\ln3\le \ell/z+j/Y . \tag{6}
$$

At each low pair start a new segment consisting of that pair and all the following high pairs up to the next low source or the end. Each segment starts below $Y$. Suppose every segment with $q+1$ pairs, $0\le q\le J$, has at most $A+qB$ odd steps. If $j\le J$, summing over segments gives
$$
 d\le \ell A+j B.
$$
If also $A\le B$, $\ell\ge L$ and $K\le L+J$, this yields
$$
 d\le LA+JB . \tag{7}
$$
Indeed $j+(\ell-L)\le J$. In particular the cost of the many short segments can be small even if one long segment receives a large allowance. The [formal proof](../../ConjectureLab/CollatzSparseWindowArcs.lean) carries the same counts through (6) and (7). It saves the last unfinished segment explicitly and adds its charge when the next low pair starts or the path ends.

To prove the affine bound on a range $q_0\le q\le q_1$, it suffices to check that the bound for $q_1+1$ pairs is at most $A+q_0 B$. The following ranges use only (5) and the elementary bound. The symbols $A,B$ in this section are independent of the window parameters.

| $n$ | $A$ | $B$ | $q$ | Upper bound on odd count |
| ---: | ---: | ---: | ---: | --- |
| 44 | 100 | 1800 | 0–1 | $F(2,2,0)$ |
| 44 | 100 | 1800 | 2–7 | $F(2,5,0)$ |
| 44 | 100 | 1800 | 8–18 | $F(2,10,1)$ |
| 125 | $10^{15}$ | $3\cdot10^{17}$ | 0–55 | $D(125,56)$ |
| 125 | $10^{15}$ | $3\cdot10^{17}$ | 56–92 | $F(4,13,73)$ |

For $K=30$ and $\ell\ge12$, use $(L,J)=(12,18)$ and (7) to obtain $d\le34000$. For $K=101$ and $\ell\ge9$, use $(L,J)=(9,92)$ to obtain $d\le3\cdot10^{19}$.

## 4. Exact logarithmic comparisons

Use the [binary enclosure](sparse-valley-search.md#4-exact-comparisons-with-short-integers) with $H=2^{320}$ and $P=\operatorname{binary}(320)$, so $P/H\le\log_2 3\le(P+2)/H$. For any proved bound $d\le D_0$ the [gap criterion](sparse-valley-certificates.md#2-integer-rows-for-a-lower-gap) requires
$$
 qb=ra+1,\qquad 0<r,\qquad b\le r,\qquad
 a(P+2)<qH,\qquad rH<bP,\qquad 46D_0+42K<29(q+r).
$$
It gives $\Delta>G=693(qH-a(P+2))/(1000H)$.

* Before the first row take $n_0=148+32K$. The [initial minimum bound](sparse-valley-certificates.md) gives $z<2^{n_0}$, so $D_0=D(n_0,K)$. The first row verifies $K\le YG$ and implies $z<Y$.
* For the following rows keep that $Y$ fixed. If $0<X\le z<Y$ and $\ell\le R\le K$, then (6) gives $\Delta\le R/X+(K-R)/Y$. A row with $R/X+(K-R)/Y\le G$ proves $z<X$ whenever its bound $D_0$ is available.
* In both proofs assume $z\ge X_0$ for contradiction. Every vertex is then at least $2^{21}$, as required in Sections 1–3. The middle step in the case of few low sources gives a smaller upper bound on $z$ and allows one extra window at the beginning. The definition of low source stays fixed.

### Thirty valleys

Here $X_0=3145728$, $Y=2^{44}$. The rows give strict upper bounds $X$.

| Use | $D_0$ | $X$ | $q$ | $a$ | $r$ | $b$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial | $D(n_0,30)$ | $Y$ | 630138897 | 397573379 | 2878193827 | 1815938122 |
| $1\le\ell\le11$ | 3000000 | $2^{28}$ | 301994 | 190537 | 5310149 | 3350331 |
| Same case after shrinking | 190000 | $X_0$ | 125743 | 79335 | 176251 | 111202 |
| $12\le\ell\le30$ | 34000 | $X_0$ | 24727 | 15601 | 50508 | 31867 |

The second and third rows use Section 2. The last row uses Section 3. This proves $z<X_0$ in every case.

### One hundred and one valleys

Here $X_0=2^{71}$, $Y=2^{125}$. For the last row use
$D_*=D(125,101-24+1)+23\cdot125$ from the [elementary low-source bound](sparse-valley-certificates.md#1-the-low-sources-have-two-effects).

| Use | $D_0$ | $X$ | $q$ | $a$ | $r$ | $b$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial | $D(n_0,101)$ | $Y$ | 49373105075258054570781 | 31150961018190238869556 | 1542828053762850599844815 | 973416123763726615024561 |
| $1\le\ell\le8$ | $10^{21}$ | $2^{77}$ | 325919355854421968365 | 205632218873398596256 | 2484215754218249099654 | 1567365633627252180645 |
| Same case after shrinking | 205465000000000000000 | $X_0$ | 123139092617126647266 | 77692117359936589403 | 202780263237295321099 | 127940101513462006853 |
| $9\le\ell\le23$ | $3\cdot10^{19}$ | $X_0$ | 43497921996957973433 | 27444133206411171953 | 36143248623210700400 | 22803850947114245497 |
| $24\le\ell\le101$ | $D_*$ | $X_0$ | 630118245525664765 | 397560349370386783 | 5464318637170278738 | 3447601211185766107 |

This proves $z<2^{71}$. Applying the stated verification hypothesis yields the second exclusion.

## 5. Lean entry points and context

The six additional modules are [WindowInverse](../../ConjectureLab/CollatzSparseWindowInverse.lean), [WindowBits](../../ConjectureLab/CollatzSparseWindowBits.lean), [WindowScan](../../ConjectureLab/CollatzSparseWindowScan.lean), [MaskTables](../../ConjectureLab/CollatzSparseMaskTables.lean), [WindowArcs](../../ConjectureLab/CollatzSparseWindowArcs.lean) and [MaskCertificates](../../ConjectureLab/CollatzSparseMaskCertificates.lean). They build on [WindowCertificates](../../ConjectureLab/CollatzSparseWindowCertificates.lean). One import reaches all six.

~~~lean
import ConjectureLab.CollatzSparseMaskCertificates
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive

#check Window.scanned
#check Minimum.arcs
#check Charges.bound
#check Minimum.thirty
#check no_thirty
#check Minimum.one_hundred_one
#check Verified.no_one_hundred_one

#print axioms Window.thirteenth
#print axioms Minimum.arcs
#print axioms Minimum.thirty
#print axioms no_thirty
#print axioms Minimum.one_hundred_one
#print axioms Verified.no_one_hundred_one
~~~

The [combined audit](Audit.lean) includes the dependency checks for the mask and arc results. All dependency lists were subsets of `propext`, `Classical.choice` and `Quot.sound`. Numerical proofs use kernel reduction. The hypothesis in `Verified.no_one_hundred_one` is explicit in its type.

For the published results see [Simons and de Weger](https://doi.org/10.4064/aa117-1-3), C. Hercher, [*There are no Collatz $m$-cycles with $m\le91$*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf), *Journal of Integer Sequences* **26** (2023), Article 23.3.5, and the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf). The computational manuscripts [rStation 206](https://rstation.ai/problems/collatz/papers/206/v1) and [rStation 247](https://rstation.ai/problems/collatz/papers/247/v1) report larger counts. Those claims remain unverified here and play no role in the argument. We make no record claim.
