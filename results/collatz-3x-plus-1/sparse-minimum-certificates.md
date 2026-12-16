# Two initial odd runs and short certificates for 19 and 92 valleys

Let $T(2x)=x$ and $T(2x+1)=3x+2$ on positive integers. Count a valley on each even-to-odd edge, including the edge to the final endpoint. A closed walk has positive length, may make several laps, and is nontrivial if all its vertices exceed one. Its minimum is denoted by $z$.

**Theorem.** The following bounds hold without an interval theorem or a convergence hypothesis.

1. A closed walk with at most 19 valleys has $z<3145728$. There is no such nontrivial walk.
2. A closed walk with at most 92 valleys has $z<2^{71}$.

**Corollary using a published computation.** If all positive starts below $2^{71}$ reach 1, there is no nontrivial closed walk with at most 92 valleys. D. Barina reports the required verification in [*Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0), *The Journal of Supercomputing* **81** (2025), article 810, Section 6 and Table 10.

The [Lean certificate](../../ConjectureLab/CollatzSparseMinimum.lean) proves the theorem and the displayed implication behind the corollary. The smaller verified range is a [Lean theorem](../../ConjectureLab/CollatzRoundRange.lean). The verification of all starts below $2^{71}$ is an explicit premise in the corollary. There is no formal verification here of the large external computation.

For context, see [Simons and de Weger](https://doi.org/10.4064/aa117-1-3) and C. Hercher, [*There are no Collatz $m$-cycles with $m\le91$*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf), *Journal of Integer Sequences* **26** (2023), Article 23.3.5, together with the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf). Separate computational manuscripts [rStation 206](https://rstation.ai/problems/collatz/papers/206/v1) and [rStation 247](https://rstation.ai/problems/collatz/papers/247/v1) report higher valley counts. Those claims are unverified here and play no role in the proofs. The point of the following argument is a short certificate that can be checked by the Lean kernel.

## 1. A geometric bound with the even steps retained

Read the parity word from $z$ as pairs $1^a0^c$. Both runs are nonempty, since $z$ is odd and its predecessor is even. For each pair from $x$ to $y$,
$$
 2^a(2^cy+1)=3^a(x+1),\qquad 2^a\mid x+1.
$$
The number of pairs equals the number of valleys. Write
$$
 h(x)=\log_2(x+1),\qquad \Gamma=317/200,\quad
 r=117/200,\quad E=198/200,\quad C_0=E/r=198/117.
$$
We have $\log_2 3<\Gamma$, since $3^{200}<2^{317}$. The divisibility gives $a\le h(x)$. If $y\ge200$ and $c\ge1$ then
$$
 200h(y)+198c\le 200h(x)+117a . \tag{1}
$$
Indeed
$$
 \log_2 y\le h(x)+ra-c,\qquad
 h(y)-\log_2 y\le \frac1{y\ln 2}<\frac1{100}\le\frac{c}{100}.
$$

Consider any tail of $j$ pairs with all vertices at least 200, and let $H$ be the starting height. Each pair lowers the upper bound for the next height from $\Gamma h(x)$ to $\Gamma h(x)-E$. By induction the height after $u$ pairs is bounded by $(H-C_0)\Gamma^u+C_0$. Summing this bound on the sources for $0\le u<j$ gives an upper bound for the odd count of the tail,
$$
 (H-C_0)\frac{\Gamma^j-1}{r}+j C_0. \tag{2}
$$
The bound on the odd count still holds if the last zero run is empty, since its height loss was never used to bound a later source.

Suppose $200\le z<2^N$ and the first two odd runs have combined length at most $B$. If the total number of pairs is at most $K=k+2$ then the total odd count $d$ satisfies
$$
 d\le B+(N+rB-2E-C_0)\frac{\Gamma^k-1}{r}+k C_0 \tag{3}
$$
whenever at least three pairs occur. In fact the height after the first two pairs is at most $N+rB-2E$ by (1), and at least 2, which exceeds $C_0$. Thus (2) increases with the allowed tail length. With one or two pairs we use $d\le N$ or $d\le B$ respectively.

For an integer $D\ge\max\{N,B\}$, the test `prefixFit N B k D` checks that the right-hand side of (3) is strictly less than $D+1$. Clearing denominators gives precisely
$$
\begin{aligned}
 &(117\cdot200 N+117^2 B)317^k+
      (117\cdot198(k+2)+39600)200^k\\
 &\qquad <(117^2(D+1)+117\cdot200 N)200^k+
      (117\cdot396+39600)317^k .
\end{aligned} \tag{4}
$$
The test proves $d\le D$. The first two runs are needed only in this step.

## 2. Bounding those two runs by residues

Let the first pair be $1^a0^c$, with endpoint $y$, and let $b$ be the length of the next odd run. Assume $L\le z<2^N$, $z\ge2^m$ and $z\ge200$. Since $y\ge z$, (1) gives
$$
 a\le N,\qquad 200m+198c\le317N.
$$
Choose $C$ with $317N<200m+198(C+1)$. Then $1\le c\le C$.

If $a+b>B$ then $2^b\mid y+1$ and
$$
 3^a(z+1)+2^{a+c}=2^{a+c}(y+1)+2^a
 \quad\Longrightarrow\quad
 z+1\equiv (2/3)^a(1-2^c)\pmod{2^{B+1+c}}. \tag{5}
$$
The denominator is a unit modulo the indicated power of two. When $N\le B$, the least nonnegative residue in (5) must equal $z+1$, because $0<z+1\le2^N<2^{B+1+c}$. It suffices to rule out residues in $(L,2^N]$.

The complete test `TwoRuns.check N m C L B` uses $W=2^{B+1+C}$. Choose
$$
 I=
 \begin{cases}
 (2W+1)/3 & W\equiv1\pmod3,\\
 (W+1)/3  & W\equiv2\pmod3 .
 \end{cases}
$$
Verify $3I\equiv1\pmod W$. For each $a=0,\ldots,N$ put $U_a=(2I)^a\bmod W$. Check for $c=1,\ldots,C$ that
$$
 R_{a,c}=\big(U_a(W+1-2^c)\big)\bmod 2^{B+1+c}
 \quad\text{satisfies}\quad R_{a,c}\le L\ \text{or}\ R_{a,c}>2^N. \tag{6}
$$
The inclusion of $a=0$ is harmless. There are $(N+1)C$ residue checks. The certificate never iterates the map on a list of candidate minima.

## 3. How to read the rows

Use the [two kinds of valley](sparse-valley-certificates.md) with $K$ in place of $k$. Let $Y=2^n>z$ and $\ell$ count pair sources below $Y$. Then $1\le\ell\le K$ and
$$
 g=p\ln2-d\ln3\le\ell/z+(K-\ell)/Y,
 \qquad 29p<46d+42K .
$$
Use
$$
 D(n,s)=\left\lfloor\frac{29n(46^s-29^s)}{17\cdot29^s}\right\rfloor,
 \qquad D_l=D(n,K-l+1)+(l-1)n
$$
for $\ell\ge l$. The first estimate $z<2^{148+32K}$ is available before any rows.

Take $H=2^{320}$ and $A=\operatorname{binary}(320)$ using the [binary enclosure](sparse-valley-search.md#4-exact-comparisons-with-short-integers). Each listed tuple $F=(q,a,r,b)$ is checked by the integer inequalities
$$
 qb=ra+1,\quad 0<r,\quad b\le r,\quad a(A+2)<qH,\quad rH<bA,
 \quad 46D+42K<29(q+r).
$$
Thus for $d\le D$ one has $g>G_F$ with
$$
 G_F=\frac{693(qH-a(A+2))}{1000H}.
$$
The [proof of the row test](sparse-valley-certificates.md#2-integer-rows-for-a-lower-gap) uses only the determinant and signs.

* The initial row uses $n_0=148+32K$, $D=D(n_0,K)$ and $K\le YG_F$ to give $z<Y$.
* The row for $l\le\ell\le u$ uses $D=D_l$ and $u/X+(K-u)/Y\le G_F$ to give $z<X$. The low-source threshold stays at $Y$, even when the row gives a smaller upper bound on $z$.
* A final row uses the same inequality with an independent bound $D$ from (4). It applies to the still open interval of $\ell$ under the assumption that $z$ is at least the claimed threshold.

All three types of row use exact integer comparisons. The strict gap bound handles equality in the tests.

## 4. The certificate for 19 valleys

Here $K=19$, $Y=2^{30}$, and $X_0=3145728$. The rows are

| Use | New upper bound on $z$ (exclusive) | $q$ | $a$ | $r$ | $b$ |
| --- | --- | ---: | ---: | ---: | ---: |
| Initial | $2^{30}$ | 301994 | 190537 | 12859999 | 8113756 |
| $3\le\ell\le11$ | $X_0$ | 125743 | 79335 | 176251 | 111202 |
| $12\le\ell\le19$ | $X_0$ | 3647 | 2301 | 1054 | 665 |
| $1\le\ell\le2$ | $2^{26}$ | 301994 | 190537 | 478245 | 301739 |
| Final, $1\le\ell\le2$ | $X_0$ | 125743 | 79335 | 176251 | 111202 |

In the remaining case assume $X_0\le z<2^{26}$. The parameters $(N,m,C,L,B)=(26,21,30,X_0,33)$ pass (6). Use (4) with $k=17$ and $D=190000$ to justify the final row, contradicting $X_0\le z$. Thus $z<X_0$ in every case. The checked range `proved_floor` now rules out a nontrivial walk.

## 5. The certificate for 92 valleys

Here $K=92$, $Y=2^{85}$, and $X_0=2^{71}$. The rows are

| Use | New upper bound on $z$ (exclusive) | $q$ | $a$ | $r$ | $b$ |
| --- | --- | ---: | ---: | ---: | ---: |
| Initial | $2^{85}$ | 12587715785705330118969 | 7941964418702608664581 | 12261796429850908150604 | 7736332199829210068325 |
| $3\le\ell\le8$ | $X_0$ | 123139092617126647266 | 77692117359936589403 | 202780263237295321099 | 127940101513462006853 |
| $9\le\ell\le63$ | $X_0$ | 7354673373747273033 | 4640282259296926456 | 14079228501968881301 | 8883004169223466129 |
| $64\le\ell\le92$ | $X_0$ | 102225496 | 64497107 | 85137581 | 53715833 |
| $1\le\ell\le2$ | $2^{75}$ | 325919355854421968365 | 205632218873398596256 | 528699619091717289464 | 333572320386860603109 |
| Final, $1\le\ell\le2$ | $X_0$ | 123139092617126647266 | 77692117359936589403 | 202780263237295321099 | 127940101513462006853 |

It remains to treat $X_0\le z<2^{75}$. Use two bands so that a larger starting height is paired with a smaller upper bound on the combined odd length.

| Band | $N$ | $m$ | $C$ | $L$ | $B$ |
| --- | ---: | ---: | ---: | --- | ---: |
| $2^{71}\le z<2^{74}$ | 74 | 71 | 50 | $2^{71}$ | 84 |
| $2^{74}\le z<2^{75}$ | 75 | 74 | 50 | $2^{74}$ | 82 |

Both rows pass (6). With $k=90$ the two instances of (4) give the common bound
$$
 d\le 205465000000000000000.
$$
The final row now contradicts $2^{71}\le z$. This proves the minimum bound independently of the verification below $2^{71}$. The corollary follows by applying that verification to the minimum.

## 6. Lean entry points

The modules in order are [Drop](../../ConjectureLab/CollatzSparseMinimumDrop.lean), [Cap](../../ConjectureLab/CollatzSparseMinimumCap.lean), [Residue](../../ConjectureLab/CollatzSparseMinimumResidue.lean) and [the numerical certificate](../../ConjectureLab/CollatzSparseMinimum.lean). They use the [valley search library](sparse-valley-roots.md). The numerical inequalities and residue checks are discharged by `decide +kernel`. The proof of the prior two-logarithm bound and the smaller convergence range are imported through their Lean statements.

~~~lean
import ConjectureLab.CollatzSparseMinimum
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive

#check Minimum.nineteen
#check no_nineteen
#check Minimum.ninety_two
#check Verified.no_ninety_two

#print axioms Piece.drop
#print axioms Path.amortized
#print axioms Minimum.prefix_cap
#print axioms TwoRuns.sound
#print axioms Minimum.nineteen
#print axioms no_nineteen
#print axioms Minimum.ninety_two
#print axioms Verified.no_ninety_two
~~~

In Lean 4.36.0 all 17 [dependency reports](Audit.lean) for this module used only subsets of `propext`, `Classical.choice` and `Quot.sound`. All four signature checks succeeded. In particular `Verified.no_ninety_two` still has the explicit premise `Verified (2^71)` in its type.
