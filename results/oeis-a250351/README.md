# Rows and columns of OEIS A250351

Viktor Bystrov · [Paper (PDF)](A250351.pdf) · [LaTeX source](A250351.tex) · [OEIS entry](https://oeis.org/A250351/internal)

Let $T(n,k)$ count arrays of length $n$ with $i\le x_i\le i+k$ and at most two copies of each integer. Include the empty array, so $T(0,k)=1$. For example, $T(3,4)=5^3-3=122$ because the only forbidden arrays are constant with value 3, 4 or 5. [A250346](../oeis-a250346/) is the column $k=3$.

**Rows.** For each $n$, the count agrees with a monic polynomial $R_n(k)$ of degree $n$ for $k\ge n-2$. If $n\ge3$, the polynomial strictly overcounts at $k=n-3$. All coefficients can be computed in $O(n^4)$ arithmetic operations.

**Columns.** For each $k\ge2$ there is an integer recurrence of order $3\cdot2^{k-2}$ valid from the first possible index. The degree of the generating function denominator exceeds that of the numerator by exactly $3(k-1)$. The recurrences are minimal for $1\le k\le12$. Minimality for arbitrary $k$ remains open in this work.

## The 14 OEIS formulas

The FORMULA section of [A250351, revision 10](https://oeis.org/A250351/internal) lists seven empirical row polynomials and seven empirical column recurrences. **All 14 hold for every index in the stated ranges.** To verify them from the repository root, run

~~~sh
python3 results/oeis-a250351/verify.py --formulas
~~~

This short check reads [the coefficients](coefficients.json) directly. It needs neither network access nor recurrence discovery.

- **Rows 1 through 7.** For each $n$, the true row agrees with a polynomial of degree $n$ from $k=n-2$ onward. The verifier evaluates the proposed polynomial at $n+1$ consecutive widths starting at $\max(1,n-2)$ and compares it with the subset transfer. These 35 integer equalities suffice because a nonzero polynomial of degree at most $n$ has at most $n$ roots.
- **Columns 1 through 7.** For each proposed denominator the verifier checks the [integer vector identity](#verification) on all $2^k$ coordinates. Further powers of the same matrix give the recurrence at every length. The orders are $1,3,6,12,24,48,96$.

Lean proves both implications in `row_of_certificate` and `recurrence_of_certificate`. Python performs the finite calculations. The separate question of minimality for arbitrary widths does not enter either proof.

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

## A recurrence for every column

The matrix $M_k$ acts on subsets of $k$ positions. At value $j$, add position $j$ to the window, fill at most two vacant positions, require position $j-k$ to be filled, and discard it. A subset records filled positions. Starting with the full subset $e$ accounts for positions before the array. At the end, requiring the empty subset keeps the extra $k$ positions unused. Thus $T(n,k)$ is the empty coordinate of $M_k^{n+k}e$.

For $k\ge2$ the rank of $M_k^r$ is $d=3\cdot2^{k-2}$ for every $r\ge\lfloor k/2\rfloor$ over every field. With $Q_k(z)=\det(I-zM_k)=1+\sum_{j=1}^d q_jz^j$, Sections 4 through 6 prove

$$
T(n+d,k)=-\sum_{j=1}^d q_jT(n+d-j,k)\quad(n\ge0),\qquad
\sum_{n\ge0} T(n,k)z^n=\frac{P_k(z)}{Q_k(z)}.
$$

Cancelling a common factor preserves the degree difference $3(k-1)$. Since the reduced numerator has nonnegative degree, the minimal order lies between $3(k-1)$ and $3\cdot 2^{k-2}$ for every $k\ge2$. The bounds coincide at $k=2,3$.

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

The first three commands give $T(6,4)=12734$ and the coefficients of $R_7$ and $V_6$. All lists start at degree zero. The default check compares direct enumeration, the partition formula, the row algorithm and the transfer. It checks the seven row polynomials and the first eight column certificates in [coefficients.json](coefficients.json). For an OEIS recurrence, negate the entries of $Q$ following its constant term to read the coefficients in lag order.

For a single entry, the calculator uses row polynomials at $k\ge n-3$, including the correction at $k=n-3$. Below that range it builds the $2^k$-state transfer. Memory grows exponentially with $k$ in this regime. Computing $V_n$ also requires the early entries.

The extended check also certifies widths 9 through 12 and can take several minutes. The last command prints the certified $P$ and $Q$ for a single width. The finite-field calculation proposes a denominator. For each candidate the verifier evaluates

$$
(M_k^d+q_1M_k^{d-1}+\cdots+q_d I) M_k^k e=0
$$

over the integers. Applying further powers proves the recurrence for every length. The verifier then checks coprimality of $P$ and $Q$ modulo $1\,000\,000\,007$, preserving the degree of $Q$. This certifies minimality over the rationals independently of how the candidate was found.

### Lean

[ShiftedArraysRows.lean](../../ConjectureLab/ShiftedArraysRows.lean) starts from all offset words. It proves the multiplicity condition, agreement with the previous count at $k=3$, a finite inclusion-exclusion formula for every entry, and polynomial agreement with leading coefficient one and degree $n$. Its sum indexes sets of forbidden triples. The paper groups the equalities by blocks. The theorem `row_of_certificate` shows why $n+1$ consecutive values suffice to identify a proposed row polynomial.

[ShiftedArraysTransfer.lean](../../ConjectureLab/ShiftedArraysTransfer.lean) proves the same matrix entry formula at exponent $n+k$ as the paper. Lean records pending positions and indexes rows by input states, so it complements the subsets and transposes the matrix. It proves a recurrence of order $2^k$ by Cayley–Hamilton. The theorem `recurrence_of_certificate` uses $c_i=q_{d-i}$ with $q_0=1$ to turn the forward vector identity above into a recurrence for every length.

The sharper rank, exact cutoff, fast row algorithm and degree difference have written proofs. Python checks the individual certificates.

~~~sh
lake exe cache get
lake build ConjectureLab.ShiftedArraysTransfer ConjectureLab.ShiftedArraysSeries
lake env lean results/oeis-a250351/Audit.lean
lake env leanchecker ConjectureLab.ShiftedArraysRows
lake env leanchecker ConjectureLab.ShiftedArraysTransfer
~~~

[Audit.lean](Audit.lean) checks the specialization to the order-six recurrence and lists the axioms used by the general theorems. The repository pins Lean and Mathlib to 4.36.0.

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
