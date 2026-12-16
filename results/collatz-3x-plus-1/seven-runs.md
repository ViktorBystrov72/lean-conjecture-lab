# At least 102 million distinct visits to 7 modulo 16 in short high returns

[Ordinary return counts](near-returns.md) · [Lean theorem](../../ConjectureLab/CollatzSevenOrbit.lean) · [Weighted inequality](../../ConjectureLab/CollatzSevenBound.lean)

Let $C$ be the ordinary Collatz map, so that $C(y)=3y+1$ for odd $y$ and $C(y)=y/2$ for even $y$. Put
$$
H=2^{71},\qquad K=169239080334\cdot13+17026679261\cdot6.
$$
Write $t$ for the number of divisions and $d$ for the number of odd operations on the path from $x$ to $z=C^k(x)$, so $k=t+d$. The $k$ inputs exclude the final endpoint. The coefficient of the affine path is $3^d/2^t$.

**Theorem.** Suppose $0<k<K$, all $k+1$ values are at least $H$, and
$$
x\le z,\qquad t\log 2-d\log 3\ge0 .
$$
Then
$$
\#\{C^i(x):0\le i<k,\ C^i(x)\equiv7\pmod {16}\}\ \ge\ 102000000.
$$
The count is of **distinct integers**. The path may have repeats. For a return $z=x$ the logarithmic condition is automatic. In particular the theorem applies to an ordinary return of length $355504839929$ above this floor.

Under the shortcut map $F(y)=(3y+1)/2$ on odd inputs and $F(y)=y/2$ on even inputs, the residue $7\bmod16$ starts the parity word $1110$. On a cycle there is one such input per maximal run of at least three consecutive odd shortcut inputs. Indeed $y=16a+7$ gives $F(y)=24a+11$, $F^2(y)=36a+17$ and $F^3(y)=54a+26$. Conversely, if the first three inputs are odd then $y+1$ is divisible by $8$, and the fourth input is even exactly when $(y+1)/8$ is odd. On an open segment the residue at an input is counted even if the next three iterates lie beyond the segment.

A shortcut path of $j$ steps with $q$ odd inputs expands to $k=j+q$, $t=j$, $d=q$. The extra intermediate values $3y+1$ satisfy the same floor whenever $y$ does. Thus the theorem also applies to high paradoxical sequences in the sense of [Rozier and Terracol, Definition 1.1](https://arxiv.org/abs/2502.00948v5), subject to $j+q<K$. On an open segment, a large starting value by itself does not imply the required floor.

## 1. A short path with substantial reciprocal weight

For an odd input $y$ put
$$
u(y)=H/y,\qquad c(y)=\log(1+1/(3y)),\qquad g=t\log2-d\log3.
$$
Telescoping the logarithms, with multiplicity, gives
$$
\log z-\log x+g=\sum_{\text{odd inputs }y}c(y),\qquad 0<3Hc(y)\le u(y)\le1 .
$$
For a nondecreasing pair of endpoints it follows that $0\le Hg\le d/3$ under the theorem's hypotheses. A return has $g\ge0$ by the same identity.

Here is the lattice step, with constants from [the two logarithms](../../ConjectureLab/CollatzReturnLattice.lean) and [the cost bounds](../../ConjectureLab/CollatzReturnTimes.lean). Write
$$
(t,d)=i(103768467013,65470613321)+j(10439860591,6586818670).
$$
These are integer coordinates because the determinant is a unit. For the two vectors $A,B$ in this order, the bounds for the linear form are
$$
-10890332519 < Hg(A)<-10890332518,\qquad
23902553858 < Hg(B)<23902553859 .
$$
If $j\le0$, then $i>0$ because $k>0$, giving $Hg<0$. If $i\le0$, then $j>0$ and $Hg-d/3>0$ by the signs of this form on $A$ and $B$. Hence $i,j>0$.

We must have $i\le2j$. Otherwise $j\le5$ would imply
$10890332518(2j+1)>23902553859j$, contradicting $Hg\ge0$. For $j\ge6$ the inequality $i\ge2j+1$ gives $k\ge K$. Therefore
$$
3Hg\ge 3(23902553858-2\cdot10890332519)j\ge6365666400 .
$$
Both vectors have more than three divisions per two odd inputs, so $0<d<2K/5<10^{12}$. The value $K$ is the length at coordinates $(13,6)$. This proof makes no assertion that the pair is realized by a path.

If the $k$ inputs are distinct, take their odd inputs in order. Otherwise a pair of equal inputs gives a shorter return satisfying the same floor. Repeat this reduction until the inputs are distinct. We have obtained a segment of $n\le10^{12}$ distinct consecutive odd inputs $Y_0,\ldots,Y_{n-1}$ present in the original path, with
$$
S=\sum_{i<n} u(Y_i)\ge6365666400 . \tag{1}
$$
The reduction and the embedding into ordinary inputs are proved in [CollatzSevenLattice](../../ConjectureLab/CollatzSevenLattice.lean) and [CollatzSevenOrbit](../../ConjectureLab/CollatzSevenOrbit.lean).

## 2. Counting the words that avoid three consecutive odd inputs

Let $T_0=0$ and write
$$
3Y_i+1=2^{T_{i+1}-T_i}Y_{i+1}
$$
with the exponent positive and $Y_{i+1}$ odd. Write $u_i=u(Y_i)$. A **mark** is an index with $Y_i\equiv7\pmod8$. A window of $\ell$ transitions, shifted to start at index zero, is safe when indices $0,\ldots,\ell-2$ have no marks. Set $s=T_\ell$.

The sequence $T_i-i$, $0\le i\le\ell$, is nondecreasing. No slot $0,\ldots,s-\ell$ contains more than two indices in a safe window. Three equal consecutive slots require two consecutive exponents equal to one, hence a mark. Count the missing occupants relative to capacity two in every slot. Their total is
$$
\delta=2(s-\ell+1)-(\ell+1)=2s-3\ell+1.
$$
The vector of deficits recovers all the $T_i$ by the order of the slots. Dropping the individual upper bounds on the deficits gives at most
$$
D(\ell,s)=\binom{s-\ell+\delta}{\delta}
$$
codes when $\delta\ge0$. If $\delta<0$ there are no safe windows.

For two windows with the same code, subtraction at their endpoints gives
$$
3^\ell(Y_0-Y'_0)=2^s(Y_\ell-Y'_\ell).
$$
The difference on the right after division by $2^s$ is even. Thus $Y_0\equiv Y'_0\pmod{2^{s+1}}$. The extra bit comes from the odd endpoint. Among distinct starts $Y_i<B$ of safe windows with $\ell,s$ fixed, the code and the quotient $\lfloor Y_i/2^{s+1}\rfloor$ determine the start, giving a count at most $(1+B/2^{s+1})D(\ell,s)$.

Set $R_b(y)=\max(0,u(y)-2^{-b})$. For $y\ge H$, $R_0(y)=0$ and
$$
R_{a+1}(y)-R_a(y)\le2^{-(a+1)}{\bf1}_{y<2^{a+1}H}.
$$
Summing over the starts of the fixed type, then over $0\le a<b$, yields
$$
\sum_i R_b(Y_i)\le (1-2^{-b}+bH/2^{s+1})D(\ell,s). \tag{2}
$$
This estimate uses distinctness of the starts only. It holds for an arbitrary subset of the windows.

[Codes](../../ConjectureLab/CollatzSevenCode.lean) · [Dyadic thresholds](../../ConjectureLab/CollatzSevenCapacity.lean)

## 3. Comparing a weight with its shift by 47

For a block of $h\le47$ transitions starting at $i$, let $s=T_{i+h}-T_i$. When the block stays above the floor,
$$
3^hY_i\le2^sY_{i+h}\le(1+h/10^{15})3^hY_i . \tag{3}
$$
The upper bound follows by induction since $10^{15}+h\le3Y_{i+h}$ at each step. See [Run.window](../../ConjectureLab/CollatzHeightRun.lean).

Take $\ell=47$, $b=15$, $q=44/125$. For $s\ge76$, (3) gives $u_i\le q u_{i+47}$ since
$$
(10^{15}+47)3^{47}\cdot125\le44\cdot10^{15}2^{76}.
$$
At $s=75$ we have $u_i\le2q u_{i+47}$, so $u_i-q u_{i+47}\le u_i/2$. A safe window has $s\ge70$ by the deficit count. For each index $i$ define $P_i$ to be zero outside the following six safe types, $R_{15}(Y_i)$ for the first five, and $R_{15}(Y_i)/2$ for the last.

| $s$ | 70 | 71 | 72 | 73 | 74 | 75 |
|---|---:|---:|---:|---:|---:|---:|
| $D(47,s)$ | 1 | 325 | 23751 | 906192 | 23535820 | 472733756 |

For every safe window,
$$
u_i\le q u_{i+47}+2^{-15}+P_i.
$$
By (2), the sum of $P_i$ is at most
$$
\sum_{s=70}^{75} w_s(1+15H/2^{s+1})D(47,s)\le400000000,\qquad
w_{70}=\cdots=w_{74}=1,\quad w_{75}=1/2 .
$$
The weights in the last column and the common subtraction in $R_{15}$ keep the error small. The table counts all weak compositions, so its entries may exceed the numbers of admissible words. [Lean bound](../../ConjectureLab/CollatzSevenPenalty.lean)

## 4. Charging unsafe windows to the starts of runs

An index $j$ is a start if it is marked and either $j=0$ or $j-1$ is unmarked. Write $A$ for the number of starts and $E$ for the number of inputs $Y_i\equiv7\pmod {16}$.

For a marked $i$ we have $2Y_{i+1}=3Y_i+1$, and the next index is marked exactly when $Y_i\equiv15\pmod {16}$. Thus $A\le E+1$, allowing one unfinished run at the right boundary. Also $u_{i+1}\le2u_i/3$. The sum of the weights at all marked positions is at most $3A$.

An unsafe window starting at $i$ has a first mark in $[i,i+45]$. If the mark occurs at $i$, charge $u_i$ to the marked positions just counted. Otherwise that first mark is a start $j$ and $i$ is one of its preceding 45 positions. We next prove that **any block of 45 consecutive positions has total weight at most $33.134$**.

Let $a$ be the index of a smallest input in the block, written locally as $0\le a<45$, and let $p_h=\lfloor\log_2(3^h)\rfloor$. For $0\le h\le45$, direct integer comparison gives
$$
(10^{15}+h)3^h<10^{15}2^{p_h+1}.
$$
To the right of $a$, the number $s$ of divisions over $h$ transitions is at most $p_h$ by (3) and minimality. To the left, the $h>0$ transitions into $a$ require at least $p_h+1$ divisions, since $3^h>2^{p_h}$. Therefore the following rounded scores bound $1000u_{a+h}$ and $1000u_{a-h}$, respectively, whenever the indices belong to the block.
$$
R(h)=\left\lceil1000\,2^{p_h}/3^h\right\rceil,\quad
L(h)=\left\lceil\frac{1000(10^{15}+h)3^h}{10^{15}2^{p_h+1}}\right\rceil .
$$
The 45 integer comparisons
$$
\sum_{h=1}^{a} L(h)+\sum_{h=0}^{44-a}R(h)\le33134\qquad(0\le a<45)
$$
are checked by kernel reduction. A truncated set of predecessors at the left boundary is contained in a full block, since $n\ge47$ by (1). Thus the total additional cost of all unsafe windows is at most $(33.134+3)A$. Overlaps can only increase this upper bound.

[Bounds on a block](../../ConjectureLab/CollatzSevenBlock.lean) · [Geometric decay and the 45 comparisons](../../ConjectureLab/CollatzSevenWeights.lean) · [Assignment of windows](../../ConjectureLab/CollatzSevenRuns.lean)

## 5. The resulting inequality

Sum over $0\le i<n-47$. The left side contains at least $S-47$, and the shifted weights sum to at most $S$. Each unsafe window can be covered by adding its charged weight to the nonnegative right side. We obtain the general bound
$$
\boxed{\displaystyle
\frac{648}{1000}S\ \le\ 47+\frac n{32768}+400000000+
\frac{36134}{1000}(E+1) .} \tag{4}
$$
It holds for every segment of $n\ge47$ distinct consecutive odd inputs at least $H$. The proof of (4) requires no hypothesis about the endpoints or the total length of an ordinary path. Substituting $n\le10^{12}$ and (1) gives $E\ge102000000$. Distinctness and the embedding from Section 1 give the claim for the original inputs.

## 6. Scope and comparison with earlier results

* [Yolcu, Aaronson and Heule, Section 4.5, Conjecture 4.13](https://arxiv.org/abs/2105.14697v3) ask whether every nonconvergent trajectory visits $7\bmod8$ ([journal version](https://doi.org/10.1007/s10817-022-09658-8)). The theorem here gives a quantitative statement for $7\bmod16$ under a floor and a length cutoff. Unbounded trajectories and arbitrarily long cycles remain open.
* The published computation of [Bařina, Section 6](https://doi.org/10.1007/s11227-025-07337-0) gives context for the floor and the length $355504839929$. See also [Hercher, Remark 28 and Corollary 29](https://arxiv.org/abs/2201.00406) and the [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf). The Lean theorem takes the floor as an explicit hypothesis. These computations are not dependencies of its proof.
* In the research manuscript [freelan_lab, rStation 186, v2, Sections 5–6](https://rstation.ai/problems/collatz/papers/186/v2), Lemma 8 counts parity words with no $111$ by gaps and bounds dyadic populations by injectivity. Theorem 3 uses a separate computation to address cycles **without** marks. Section 6 observes that allowing marks costs up to the word length minus two per mark and per shell. Here (2) uses codes at a fixed number of odd transitions and a weight truncated at a common threshold. The shift in Section 3 and the grouping by whole runs in Section 4 give (4) for marked, possibly open paths.
* The research manuscript [freelan_lab, rStation 188, v2](https://rstation.ai/problems/collatz/papers/188/v2), Theorems 3–4, counts visits to the **union** of $7\bmod8$ and two auxiliary classes near $-5$. Its Theorem 5 has a different auxiliary class and an asymptotic threshold. The estimate here counts a single residue with an explicit finite range. Neither rStation manuscript is needed as a premise.
* The ordinary path in this result need not end just after a division, so it also covers endpoints skipped by the shortcut map. The definition of a paradoxical sequence in [Rozier and Terracol](https://doi.org/10.1016/j.disc.2026.115167) uses a complete shortcut path.

The proof gives necessary conditions. It does not exclude an ordinary period of $355504839929$.
