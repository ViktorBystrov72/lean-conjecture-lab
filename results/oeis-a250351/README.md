# Rows and columns of OEIS A250351

Viktor Bystrov · [Paper (PDF)](A250351.pdf) · [LaTeX source](A250351.tex) · [OEIS entry](https://oeis.org/A250351/internal)

Let $T(n,k)$ count arrays of length $n$ with $i\le x_i\le i+k$ and at most two copies of each integer. Include the empty array, so $T(0,k)=1$. For example, $T(3,4)=5^3-3=122$ because the only forbidden arrays are constant with value 3, 4 or 5. [A250346](../oeis-a250346/) is the column $k=3$.

**Rows.** A monic polynomial $R_n(k)$ of degree $n$ gives the exact count once $k\ge n-2$. For $n\ge3$ it strictly overcounts at $k=n-3$. A [two-counter algorithm](#computing-a-row-polynomial) gives all coefficients using $O(n^3)$ arithmetic operations and $O(n^2)$ integer storage locations.

**Columns.** For every $k\ge2$ there is an integer recurrence of order $d=3\cdot2^{k-2}$ valid from the first possible index. The denominator degree of the generating function exceeds the numerator degree by exactly $3(k-1)$. We prove minimality through width 24. Whether the order is minimal for every width remains open here.

**Follow-up research.** The [companion notes](../../research/oeis-a250351/) give a [lower bound](../../research/oeis-a250351/Reverse.pdf) of $\liminf L_k/(k\log k)\ge8/(5\kappa)$ for the minimal order, where $\kappa=3.393361\ldots$ solves $2\sqrt{\sqrt2-1}\sinh(\kappa/2)=\kappa$. They [count zeros](../../research/oeis-a250351/Disk.pdf) in the disk of convergence, locate the [innermost pairs](../../research/oeis-a250351/Inner.pdf) and certify that the [first pair enters at width 38](../../research/oeis-a250351/Threshold.pdf). These results are outside the paper and the Lean formalization.

The [stable image](../../research/oeis-a250351/Stable.pdf) and [boundary equations](../../research/oeis-a250351/Boundary.pdf) notes study cancellation directly at unit weights. They give equivalent tests and restrictions on a possible eigenvector with zero constant coefficient. The [research overview](../../research/oeis-a250351/#the-unweighted-order-problem) explains the remaining step.

## The 14 OEIS formulas

The FORMULA section of [A250351, revision 10](https://oeis.org/A250351/internal) lists seven empirical row polynomials and seven empirical column recurrences. **All 14 hold for every index in the stated ranges.** The [Lean kernel](#lean) checks the general arguments and the finite calculations in [ShiftedArraysFormulas.lean](../../ConjectureLab/ShiftedArraysFormulas.lean).

- **Rows 1 through 7.** Two polynomials of degree at most $n$ that agree at $n+1$ distinct widths coincide. Starting at $\max(1,n-2)$ gives a total of 35 exact comparisons with the subset transfer.
- **Columns 1 through 7.** For each proposed denominator, a single [integer vector identity](#verification) on all $2^k$ coordinates gives the recurrence at every length. The minimal orders are $1,3,6,12,24,48,96$. For widths 2 through 7 the kernel checks an additional lower bound modulo 5.

For a separate offline check using [the stored coefficients](coefficients.json), run this command from the repository root.

~~~sh
python3 results/oeis-a250351/verify.py --formulas
~~~

## Formula for any length and width

For a set partition $\pi$ of the positions, put $s(B)=\max B-\min B$ for each block. Define $c_1=1$, $c_2=0$ and $c_m=-(m-1)c_{m-1}-\binom{m-1}{2}c_{m-2}$ for $m\ge3$. Then

$$
T(n,k)=\sum_{\pi}\prod_{B\in\pi}c_{|B|}\max(0,k+1-s(B)).
$$

A block must choose a common integer from $[\max B,\min B+k]$. The weights come from $\log(1+t+t^2/2)$. Summed over refinements of an equal-value class, they give one for a class of size one or two and zero for every larger class.

Removing the maximum with zero gives $R_n(k)$. At $k=n-3$ the difference is

$$
R_n(n-3)-T(n,n-3)=R_{n-2}(n-4)-R_{n-2}(n-5)>0.
$$

For example, $R_4(k)=k^4+4k^3+2k^2+9k+1$ gives $R_4(1)=17$ while $T(4,1)=16$. Sections 2 and 3 of the paper prove the formula, the exact cutoff and the faster polynomial algorithm.

For $n\ge3$, the generating function over positive widths is $V_n(y)/(1-y)^{n+1}$ in lowest terms, with $\deg V_n=2n-2$ and $V_n(1)=n!$. This gives the generating functions and recurrences conjectured by Colin Barker in [A250354](https://oeis.org/A250354) and [A250355](https://oeis.org/A250355). R. J. Mathar gave direct arguments for rows 3 and 4 in [A250352](https://oeis.org/A250352) and [A250353](https://oeis.org/A250353).

## Computing a row polynomial

There are $t=k+2-n$ values available at every position when $n\ge1$ and $k\ge n-2$. All other values are available on prefixes or suffixes. The [algorithm](arrays.py) scans the positions from left to right. At each cut it counts open positions on the left and reservations for suffix values on the right. The final weight $A_{n,a}$ counts partial arrays with $a$ holes and no reservations.

Let $U_i(a)$ count partitions of the holes into $i$ blocks of size one or two. Assign distinct common values to these blocks. With $(t)_{\underline i}=t(t-1)\cdots(t-i+1)$ this gives

$$
R_n(k)=\sum_{i=0}^n C_{n,i}(t)_{\underline i},\qquad C_{n,i}=\sum_{a=0}^n A_{n,a}U_i(a).
$$

For example, the following calls in this directory give three descriptions of row 4.

~~~python
from arrays import boundary_counts, falling_coefficients, row

assert boundary_counts(4) == (75, 106, 54, 12, 1)
assert falling_coefficients(4) == (75, 160, 93, 18, 1)
assert row(4) == (1, 9, 2, 4, 1)
~~~

For $n\ge2$ one can leave any $i$ positions open at $k=n-2$ by setting $x_j=j$ elsewhere. Thus $C_{n,i}\ge\binom ni$. All forward differences through order $n$ are strictly positive in the polynomial range. In fact, for $0\le r\le n$ and $k\ge n-2$,

$$
\Delta^r T(n,n-2)=r!\,C_{n,r},\qquad \Delta^r T(n,k)\ge (n)_{\underline r}.
$$

## A recurrence for every column

The matrix $M_k$ acts on subsets of $k$ positions. At value $j$, add position $j$ to the window, fill at most two vacant positions, require position $j-k$ to be filled, and discard it. A subset records filled positions. Starting with the full subset $e$ accounts for positions before the array. At the end, requiring the empty subset keeps the extra $k$ positions unused. Thus $T(n,k)$ is the empty coordinate of $M_k^{n+k}e$.

For $k\ge2$ the rank of $M_k^r$ is $d=3\cdot2^{k-2}$ for every $r\ge\lfloor k/2\rfloor$ over every field. Appendix C and [Lean](../../ConjectureLab/ShiftedArraysIndex.lean) prove that this is the first stable step in characteristic zero. In characteristic $p$ the sharp uniform bound on the number of steps is 1 for $p=2$, 2 for $p=3$ and $p-2$ for $p\ge5$. The bound is attained at every width at least twice the stated number of steps.

With $Q_k(z)=\det(I-zM_k)=1+\sum_{j=1}^d q_jz^j$, Sections 4 through 6 prove

$$
T(n+d,k)=-\sum_{j=1}^d q_jT(n+d-j,k)\quad(n\ge0),\qquad
\sum_{n\ge0} T(n,k)z^n=\frac{P_k(z)}{Q_k(z)}.
$$

Here $P_k(0)=Q_k(0)=1$, $\deg Q_k=d$ and $\deg P_k=d-3(k-1)$. The leading coefficient of $Q_k$ is $-1$ for $k=3,4$ and $1$ for every other $k\ge2$. This sign refers to the determinant representation before cancellation.

Write $L_k$ for the least order of a homogeneous linear recurrence over $\mathbb Q$, even if it is only required from some index onward. Let $g_k=\gcd_{\mathbb Q[z]}(P_k,Q_k)$. Cancelling this factor preserves the degree difference, so

$$
3(k-1)\le L_k=d-\deg g_k\le d.
$$

The bounds coincide at $k=2,3$. For every $k\ge5$ we obtain the stronger result

$$
L_k\ge\max\left(\frac{24k}{5},\,5k-799\right).
$$

The coefficient $24/5$ is optimal on this range because $L_5=24$. The inequality $5L_k>24k$ follows from the second bound for $k\ge3996$ and from binary certificates for $6\le k\le3995$.

Section 7 first proves $L_k\ge4k-2$ for odd $k\ge5$ and $L_k\ge4k-11$ for even widths. For the bound $5k-799$ we compare longer expansions at zero and infinity. Appendix A reduces both expansions to finitely many matrix identities over $\mathbb F_2$, checked by [binaryproof.py](binaryproof.py).

Appendix B proves the asymptotic bound $L_k\ge 9k-O(1)$. Writing the positions in rows of length $k+1$ gives a second transfer along the columns. The [spectral calculation](spectrum.py) isolates a pole of degree 702 over $\mathbb F_2$. The [inverse transfer](backward.py) supplies two more blocks of coefficients at infinity. A rank calculation at the pole gives nine independent blocks of shifts, each containing $k-O(1)$ terms.

### When is the order minimal?

Any $2d-1$ consecutive counts determine the exact minimal order. Section 8 proves that for every $s\ge0$,

$$
L_k=\operatorname{rank}_{\mathbb Q}\big(T(s+i+j,k)\big)_{0\le i,j<d}.
$$

For $H_k=(T(i+j,k))_{0\le i,j<d}$ the following conditions are equivalent.

- $L_k=d$.
- $P_k$ and $Q_k$ are coprime over $\mathbb Q$.
- $\det H_k\ne0$.
- The vectors $e,M_ke,\ldots,M_k^{d-1}e$ span the stable image of $M_k$ over $\mathbb Q$.

In fact, for an integer $a_k$,

$$
\det H_k=(-1)^{(d-\sigma_k)/2}a_k^2,\qquad \sigma_k=2^{\lfloor(k-1)/2\rfloor}.
$$

Here $\sigma_k$ is the real signature of the form on the stable image. Leaving two positions common to both ends of a transfer path gives $\sigma_k=2\sigma_{k-2}$ for $k\ge4$, starting from $\sigma_2=1$ and $\sigma_3=2$. The sign factor is negative exactly at widths 2 and 4. For example, $\det H_4=-99856=-316^2$. Proving $a_k\ne0$ for every width would settle the remaining question.

Appendix D gives a smaller test. Write $\ell=3(k-1)$, $m=d-\ell$ and $b_j=-[z^{\ell+1+j}]\,F_k(z)^{-1}$. Then

$$
L_k=\ell+\operatorname{rank}_{\mathbb Q}(b_{i+j})_{0\le i,j<m}.
$$

The [exact sign](../../ConjectureLab/ShiftedArraysSigns.lean) of the smaller determinant is given by

$$
\det(b_{i+j})_{0\le i,j<m}=\epsilon_k(-1)^{\lfloor\ell/2\rfloor}a_k^2,
\qquad \epsilon_k=\begin{cases}-1&2\le k\le4,\\1&k\ge5.\end{cases}
$$

The same $m$-dimensional space also gives the numerator before cancellation. On the stable image, let $S$ denote the transfer, $e$ the full state and $r$ the row that reads the empty coordinate after $k+1$ steps. Subtracting $er$ from $S$ gives a matrix $B$ with

$$
\det(I-zB)=Q_k(z)\big(1+zr(I-zS)^{-1}e\big)=P_k(z).
$$

With $v=rS^{-\ell}$, the rows $v,vS,\ldots,vS^{\ell-1}$ form a nilpotent chain for $B$. On their common kernel, $B$ acts by a matrix $D$ of size $m$. Then $\det(I-zD)=P_k(z)$ and $b_j=rB^{\ell+j}e$. This [construction in Lean](../../ConjectureLab/ShiftedArraysCompression.lean) also covers the empty matrix when $k=2,3$.

If $m>0$, this test uses the counts only through $T(2d-\ell-1,k)$. For instance, at $k=4$ the five coefficients $-42,-49,9,42,49$ give a matrix of size 3 in place of 12. Its determinant proves the full order 12. The same appendix specifies a single set of monomial coordinates for the orbit determinant and proves that the first $\ell$ orbit vectors extend to an integral basis of the stable image.

### Weights for the allowed offsets

Give the choice $x_i=i+j$ weight $w_j$ and multiply the weights over all positions. Appendix E of the [paper](A250351.pdf) proves that for every $k\ge2$ the weighted determinant denominator is irreducible of degree $d$ over the rational function field in the weights. The result holds over any field when the weights are independent, and even with one linear relation involving all of them.

For instance, take $w_j=g(j)$ for a polynomial $g$ of degree at most $k-1$ with independent coefficients over $\mathbb Q$. This gives the full order $d$. Setting $g=1$ gives the original counting problem, where irreducibility does not follow from the weighted theorem. Specialization can lower the order even with positive symmetric weights. At $k=4$ the weights $(8,54,27,54,8)$ give order 11. The empty coordinate vanishes on an eigenvector for $-12$, so the factor $1+12z$ cancels. An order-11 Hankel determinant is nonzero modulo 5.

The [Galois group note](../../research/oeis-a250351/Galois.pdf) proves that independent weights give the full symmetric group $S_d$ over the complex function field, even along a generic line with any prescribed nonzero direction. For $k\ge3$ the same group occurs under one linear relation with all coefficients nonzero. For the original counts the [finite certificates](../../research/oeis-a250351/verify/groups.py) give $S_d$ over $\mathbb Q$ at widths 3 through 16. The numerator group is also symmetric at widths 5 through 16. The [discriminant check](../../research/oeis-a250351/verify/signs.py) certifies that all these groups act independently. This yields exact recurrence orders for products of columns and their Hankel minors.

The [numerator note](../../research/oeis-a250351/Numerator.pdf) proves irreducibility of the weighted numerator at every width $k\ge4$, under the same hypotheses as Appendix E. With or without the linear relation the geometric group is cyclic at $k=4$ and fully symmetric for $k\ge5$. For independent weights all numerator and denominator groups act independently across widths, even on a generic line through the all-ones point. The first $d$ shifts of all the weighted columns for $k\ge2$ are jointly algebraically independent over the rational functions of the length with algebraic functions of the weights as coefficients. The result also includes the coefficients of the reciprocal generating functions.

### Certified minimal orders

The table uses the empty-array convention. Subtract one from the generating function to start at length one. At widths zero and one the counts are $1$ and $2^n$.

| Width | Minimal order | Numerator degree | Source |
| ---: | ---: | ---: | --- |
| 1 | 1 | 0 | [A000079](https://oeis.org/A000079) |
| 2 | 3 | 0 | [A076264](https://oeis.org/A076264) |
| 3 | 6 | 0 | [A250346](https://oeis.org/A250346) |
| 4 | 12 | 3 | [A250347](https://oeis.org/A250347) |
| 5 | 24 | 12 | [A250348](https://oeis.org/A250348) |
| 6 | 48 | 33 | [A250349](https://oeis.org/A250349) |
| 7 | 96 | 78 | [A250350](https://oeis.org/A250350) · [Hardin’s coefficients](https://oeis.org/A250350/a250350.txt) |
| 8 | 192 | 171 | [Coefficients](coefficients.json) |
| 9 | 384 | 360 | Extended check |
| 10 | 768 | 741 | Extended check |
| 11 | 1536 | 1506 | Extended check |
| 12 | 3072 | 3039 | Extended check |
| 13 | 6144 | 6108 | [Convolution](#larger-widths) |
| 14 | 12288 | 12249 | [Convolution](#larger-widths) |
| 15 | 24576 | 24534 | [Convolution](#larger-widths) |
| 16 | 49152 | 49107 | [Convolution](#larger-widths) |
| 17 | 98304 | 98256 | [Convolution](#larger-widths) |
| 18 | 196608 | 196557 | [Convolution](#larger-widths) |
| 19 | 393216 | 393162 | [Convolution](#larger-widths) |
| 20 | 786432 | 786375 | [Convolution](#larger-widths) |
| 21 | 1572864 | 1572804 | [Convolution](#larger-widths) |
| 22 | 3145728 | 3145665 | [Convolution](#larger-widths) |
| 23 | 6291456 | 6291390 | [Convolution](#larger-widths) |
| 24 | 12582912 | 12582843 | [Convolution](#larger-widths) |

## Verification

Run the commands below from the repository root. [arrays.py](arrays.py) and [verify.py](verify.py) use Python 3.9 or later with no external packages.

~~~sh
python3 results/oeis-a250351/arrays.py 6 4
python3 results/oeis-a250351/arrays.py 7
python3 results/oeis-a250351/arrays.py 6 --numerator
python3 results/oeis-a250351/verify.py
python3 results/oeis-a250351/verify.py --extended
python3 results/oeis-a250351/verify.py --column 9
~~~

The first three commands give $T(6,4)=12734$ and the coefficients of $R_7$ and $V_6$. All lists start at degree zero. The default check verifies the weighted eigenvector and the order-11 determinant in Appendix E. It compares direct enumeration, the partition formula, the row algorithm and the transfer. It also checks both intermediate rows of coefficients by direct enumeration through length 7. At widths 2 through 6 it compares the three integral determinants from Section 8 and Appendix D, checks both signs and verifies the numerator via the traces of powers of $B$. It also verifies the binary identities in [binaryproof.py](binaryproof.py) and compares both expansions with the exact fractions at even widths. It checks the seven row polynomials and the first eight column certificates in [coefficients.json](coefficients.json). For an OEIS recurrence, negate the entries of $Q$ following its constant term to read the coefficients in lag order.

For a single entry, the calculator uses row polynomials at $k\ge n-3$, including the correction at $k=n-3$. Below that range it builds the $2^k$-state transfer. Memory grows exponentially with $k$ in this regime. Computing $V_n$ also requires the early entries.

The extended check certifies widths 9 through 12 and verifies the lower bound $5L_k>24k$ for $6\le k\le3995$. It can take several minutes. Run `python3 -B results/oeis-a250351/binaryproof.py` to check the explicit binary bounds, including all 3,990 intermediate widths. The extended check runs the shorter spectral calculation through height 9, which gives $L_k\ge7k-O(1)$.

To reproduce $L_k\ge9k-O(1)$, run both commands below. The first verifies $L_k\ge8k-O(1)$ by recomputing the characteristic polynomials through height 11. Reflection splits the largest calculation into matrices on 729 and 88,209 coordinates. A full run took about 30 minutes with Python 3.9.6 on one CPU core. The second verifies the local inverse, compares the new coefficients with the fractions for widths 4 through 8 and checks the rank increments from 44 to 152 and from 44 to 46 in the field of degree 702. Both programs use only the standard library.

~~~sh
python3 -B results/oeis-a250351/spectrum.py --eight
python3 -B results/oeis-a250351/backward.py
~~~

For the default and extended checks, the verifier proposes a denominator by a finite-field calculation and evaluates

$$
(M_k^d+q_1M_k^{d-1}+\cdots+q_d I) M_k^k e=0
$$

over the integers. Applying further powers proves the recurrence for every length. The verifier then checks coprimality of $P$ and $Q$ modulo $1\,000\,000\,007$, preserving the degree of $Q$. This certifies minimality over the rationals independently of how the candidate was found.

The `--column k` command accepts any nonnegative width and prints the reduced numerator and denominator. Time and memory grow exponentially with the width. The search uses Berlekamp–Massey on the first $2d$ terms modulo successive primes. It keeps the largest order seen and combines coefficients of that order by Chinese remaindering. The algorithm allows cancellation at individual primes and over the rationals.

For a proposed denominator $B$ of degree $r$, take $A$ to be the terms of $BF_k$ below degree $r$. The verifier checks the next $d$ coefficients of $BF_k$ over the integers. If they vanish, $BP_k-AQ_k$ is divisible by $z^{d+r}$ and has degree less than $d+r$, hence is zero. The verifier also checks coprimality modulo a prime preserving the degree of $B$. Together these tests certify the reduced fraction even when $r<d$. Section 9 explains why this search terminates.

### Larger widths

The [C++17 program](orders.cpp) certifies orders without reconstructing the full integer denominator. For $\ell<d$ it finds coefficients $c_j$ such that

$$
b_i=\sum_{j=0}^\ell c_jT(i+\ell-j,k)
$$

vanishes modulo $p$ for $0\le i<d-1$ and is nonzero at $i=d-1$. The matrix $(b_{d-1-i+j})_{0\le i,j<d}$ is then upper triangular modulo $p$ with nonzero diagonal. It is nonsingular over $\mathbb Q$, ruling out a shorter recurrence. Berlekamp–Massey proposes the coefficients. A separate convolution verifies the required residues.

The test is complete for every width. Write $\Delta_t=\det(T(i+j,k))_{0\le i,j<t}$ and $L=L_k$. The order drops modulo $p$ exactly when $p$ divides $\Delta_L$. At width 4 the only exceptional primes are 2 and 79, since $\Delta_{12}=-316^2$. For a set of distinct primes with product $m$, the largest modular order equals $L$ whenever

$$
m>d!\,(k+1)^{d(d-1)}.
$$

For the single test $L=d$, it suffices that $m^2$ exceed the same bound, since $|\Delta_d|$ is a square. These bounds guarantee that the search ends. A single successful witness at any prime already proves minimality.

~~~sh
build=$(mktemp -d)
c++ -std=c++17 -O3 results/oeis-a250351/orders.cpp -o "$build/orders"
"$build/orders"
"$build/orders" 13 24
~~~

The default range is 2 through 12. A single argument selects one width. The second run covers widths 13 through 24 and can take several hours. The program uses $p=65521$ through width 18 and $p=251$ at width 21. At widths 19, 20, 22, 23 and 24 it uses the local transfer below and packs 64 binary coefficients per word. Section 9 gives the final nonzero residues. In the output, `order` is $d$ and `ell` is the witness index $\ell$.

For a modulus $m\ge2$, store the first $l$ coefficients of $p\prod_i(1+t x_i)$ in the auxiliary variable $t$ at each subset, where $p$ is the current transfer vector. It suffices to take $l=m$ for odd $m$ or $l=2m$ for even $m$. Section 9 shows how to update both masks in each pair differing in the outgoing bit by using just their own coefficients. At a fixed modulus, a step takes $O(2^k)$ arithmetic operations.

In particular, four coefficients suffice modulo two. With $u=M_k^r e$ and $J$ the reflected complement, the counts at lengths $2r-k$ and $2r+1-k$ are the sums of $u_I$ over $I=JI$ and over allowed transitions $I\to JI$, respectively, whenever the lengths are nonnegative. These equalities hold modulo two because the off-diagonal terms of both symmetric forms cancel in pairs.

For **odd** $k$ the middle bit prevents $I=JI$, so every odd length has even count. Put $d=2D$. To certify order $d$ modulo two it suffices to check a window of length $D$ for $T(2,k),T(4,k),\ldots$. If the short coefficients are $v_0,\ldots,v_h$, use $\ell=2h+1$, $c_{2j}=v_j$ and $c_{2j+1}=0$ in the full test. Then $b_{2i}=0$ and $b_{2i+1}$ is entry $i$ of the short window. Including the trailing zero in the coefficients puts the final nonzero entry at $d-1$. The program checks the lift against an ordinary convolution at width 11.

The optional [C++20 verifier](large_orders.cpp) uses a tiled transfer and [binary polynomial arithmetic](binary_polynomials.hpp). It shares the [scalar reference implementation](binary.hpp) with the C++17 program. Run it without arguments for comparisons against the reference, including corrupt-witness tests. The second command after compilation checks the certificate at width 19 with two threads.

~~~sh
build=$(mktemp -d)
c++ -std=c++20 -O3 -pthread results/oeis-a250351/large_orders.cpp -o "$build/large_orders"
"$build/large_orders"
"$build/large_orders" 19 2
~~~

The verifier accepts widths 19 through 26 except 21, where the certificate above uses the prime 251. The optional thread count ranges from 1 to 32. The largest runs can take hours. A failed search modulo two leaves the rational order undecided. The certified range here ends at width 24.

### Lean

The repository pins Lean and Mathlib to 4.36.0. The proofs start with the arrays in the OEIS definition. They require no generated files from Python or C++.

- **Counting and rows.** [Rows](../../ConjectureLab/ShiftedArraysRows.lean) proves inclusion–exclusion on forbidden triples, the polynomial theorem and agreement with the earlier width-three count. [Partitions](../../ConjectureLab/ShiftedArraysPartitions.lean) proves the weighted sum for all $n,k$ by recursively choosing the block of the least position. [Cutoff](../../ConjectureLab/ShiftedArraysCutoff.lean) proves the exact boundary identity and strict overcount. [RowSeries](../../ConjectureLab/ShiftedArraysRowSeries.lean) proves the reduced generating function, the start of the finite-difference recurrence and both of Barker’s generating functions.
- **Row algorithm.** [Ramps](../../ConjectureLab/ShiftedArraysRamps.lean) proves the position and cut recurrences by working backwards from terminal weights. [RowAlgorithm](../../ConjectureLab/ShiftedArraysRowAlgorithm.lean) proves the falling factorial expansion, conversion to ordinary powers by Horner’s rule and the bound on forward differences.
- **Transfer and rank.** [Transfer](../../ConjectureLab/ShiftedArraysTransfer.lean) proves the matrix formula at exponent $n+k$. Lean records pending positions and indexes rows by input states, so it complements the subsets and transposes the matrix. [Rank](../../ConjectureLab/ShiftedArraysRank.lean) proves the stable rank over every field. [Recurrence](../../ConjectureLab/ShiftedArraysRecurrence.lean) derives the order-$d$ integer recurrence from the first possible index and proves the lower-bound test used above.
- **Local transfer.** [Channels](../../ConjectureLab/ShiftedArraysChannels.lean) proves the integer update, the truncation rule modulo any integer, the four binary channels and both reflected sums used by the C++ verifier. It also proves the odd-length parity rule at odd widths (`odd_count_even`) and the lift from the shorter binary test (`order_of_half_witness`). The packed machine arithmetic is outside Lean.
- **Column series.** [Orbit](../../ConjectureLab/ShiftedArraysOrbit.lean) constructs the pairing and backward steps. [Moments](../../ConjectureLab/ShiftedArraysMoments.lean) identifies the first nonzero term at infinity. [ColumnSeries](../../ConjectureLab/ShiftedArraysColumnSeries.lean) proves $Q_k=\det(I-zM_k)$, the generating function with both degrees and the bound $L_k\ge3(k-1)$.
- **First stable power.** [Weight](../../ConjectureLab/ShiftedArraysWeight.lean) proves nonvanishing of a coefficient on the lowest possible layer of a kernel vector. [Common](../../ConjectureLab/ShiftedArraysCommon.lean) changes the number of positions common to all steps in odd characteristic. [Index](../../ConjectureLab/ShiftedArraysIndex.lean) proves the exact time in characteristic zero (`stable_rank_iff`), the best bound uniform in the width (`uniform_exponent_iff`) and sharpness at every sufficiently large width (`uniform_stable_rank_iff`).
- **Minimality.** [Coprime](../../ConjectureLab/ShiftedArraysCoprime.lean) proves the exact order formula, the coprimality criterion and the finite test for a candidate fraction. [Hankel](../../ConjectureLab/ShiftedArraysHankel.lean) proves the rank formula at every starting index, the cyclicity criterion and the square identity up to sign. [Modular](../../ConjectureLab/ShiftedArraysModular.lean) proves the exceptional-prime criterion, both bounds on the product of primes and completeness of the witnesses. [Formulas](../../ConjectureLab/ShiftedArraysFormulas.lean) proves the seven rows, the seven recurrences and their minimal orders. It evaluates the finite certificates using `decide +kernel`.
- **Determinant signs.** [Blocks](../../ConjectureLab/ShiftedArraysBlocks.lean) splits the matrices by the last one or two positions. [Signs](../../ConjectureLab/ShiftedArraysSigns.lean) proves the leading coefficient of $Q_k$ and the signed square identity at every shift of the orbit minor. [Signature](../../ConjectureLab/ShiftedArraysSignature.lean) computes the real signature on the stable image using the positive and negative indices of a quadratic form.
- **Smaller test.** [Reciprocal](../../ConjectureLab/ShiftedArraysReciprocal.lean) proves the determinant and rank formulas of Appendix D. The fixed orbit minor works at any starting index. The first $3(k-1)$ orbit vectors have an integral right inverse when written as rows. The proof uses a triangular change of basis from $1/F_k$, giving the rank identity over every field. [Compression](../../ConjectureLab/ShiftedArraysCompression.lean) constructs integral coordinates on the complement. It proves that the compressed transfer gives both the numerator and the coefficients of the reciprocal series.
- **Odd widths.** [Binary](../../ConjectureLab/ShiftedArraysBinary.lean) proves one-step stabilization over $\mathbb F_2$. [BinaryPairs](../../ConjectureLab/ShiftedArraysBinaryPairs.lean) proves the identities for inserting and contracting pairs. [BinaryMoments](../../ConjectureLab/ShiftedArraysBinaryMoments.lean) finds the first nonzero term at infinity. [BinaryBound](../../ConjectureLab/ShiftedArraysBinaryBound.lean) proves the exact binary degree gap and $L_k\ge4k-2$ over the rationals for every odd $k\ge5$.

Section 3 gives the arithmetic and storage bounds for the row algorithm. The even-width bound $L_k\ge4k-11$, the bound $5k-799$ and the sharp proportional bound for $k\ge5$ use [finite matrix calculations](binaryproof.py). The bound $L_k\ge9k-O(1)$ also uses [spectrum.py](spectrum.py) and [backward.py](backward.py). The resource bounds, these additional column bounds, the weighted theorem in Appendix E and the individual minimality certificates beyond width 7 are outside Lean.

~~~sh
lake exe cache get
lake build
lake env lean results/oeis-a250351/Audit.lean
for part in Rows Partitions Transfer Rank Recurrence Formulas Cutoff RowSeries Orbit Moments \
    ColumnSeries Hankel Modular Coprime Reciprocal Binary BinaryPairs BinaryMoments BinaryBound \
    Weight Common Index Blocks Signs Signature Compression Ramps RowAlgorithm Channels
do
  lake env leanchecker "ConjectureLab.ShiftedArrays$part"
done
~~~

[Audit.lean](Audit.lean) checks the specialization to the order-six recurrence and lists the axioms used by 147 theorems. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Rebuilding the paper

Tectonic 0.17.0 built the [PDF](A250351.pdf) from [A250351.tex](A250351.tex). The fixed build timestamp makes repeated runs with the same TeX bundle reproducible.

~~~sh
(cd results/oeis-a250351 && SOURCE_DATE_EPOCH=1797120000 tectonic A250351.tex)
~~~

### Optional comparison with OEIS

The offline proofs and integer checks do not depend on network access. To reproduce the comparison with all 418 entries of A250351 and 2,982 entries in linked files, run

~~~sh
tables=$(mktemp -d)
for id in 076264 250346 250347 250348 250349 250350 250351 250352 250353 250354 250355 250356
do
  curl -fsSL "https://oeis.org/A$id/b$id.txt" -o "$tables/b$id.txt"
done
python3 results/oeis-a250351/verify.py --oeis "$tables"
~~~

The comparison reads the original antidiagonal order. It includes the terms below the polynomial cutoffs in [A250352](https://oeis.org/A250352), [A250353](https://oeis.org/A250353), [A250354](https://oeis.org/A250354), [A250355](https://oeis.org/A250355) and [A250356](https://oeis.org/A250356).

R. H. Hardin contributed the table and the empirical formulas to OEIS. The earlier width-three result is available as [aiXiv:2612.04087](https://aixiv.online/abs/2612.04087). The author used AI assistance to develop and check the arguments and computations.
