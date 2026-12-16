# The exact maximum length of two odd runs

Let $T(2u)=u$ and $T(2u+1)=3u+2$. Write 1 for an odd input and 0 for an even input. We read parity words under unlimited iteration, including the two-cycle through 1. Fix integers $0<L<2^n$. For each odd $x\in[L,2^n)$ write its initial runs as
$$
                 1^a0^c1^b,\qquad a,c,b\ge1,                  \tag{1}
$$
with all three runs taken to their full lengths. Define $M(L,n)$ to be the maximum of $a+b$ over these starts.

**Theorem.** A table with $(n+1)2n$ cells determines $M(L,n)$ and a maximizing tuple $(x,a,c,b)$ using only integer arithmetic on $O(n)$-bit numbers. For every threshold $B\ge n$ the same table identifies all starts with $a+b>B$. It can be scanned in $O(n^2)$ operations on a word RAM with $\Theta(\log(n+2))$-bit words, using $O(n)$ words of working storage. This time bound includes writing a maximizing tuple and allows streaming the other hits as indices and lengths. Writing each hit in full takes additional output time.

The [Lean proof of the residue test](../../ConjectureLab/CollatzSparseWindowInverse.lean) gives one implementation by bisection. The [bit comparison](../../ConjectureLab/CollatzSparseWindowMatch.lean) and [maximizer](../../ConjectureLab/CollatzSparseWindowWitness.lean) give a formula at a single precision. The string processing estimate below is a separate complexity argument. See also the [clock transfer and counting results](sparse-two-run-clocks.md) and the [shorter sufficient tests for longer paths](sparse-window-masks.md).

## 1. Recognizing actual starts

A finite word $1^a0^c$ from $x$ to $y$ gives
$$
             2^a(2^cy+1)=3^a(x+1).                              \tag{2}
$$
Conversely if (2) holds in nonnegative integers, then the word occurs and its endpoint is $y$. First $2^a\mid x+1$ by coprimality. During an odd step the value plus one is multiplied by $3/2$. Thus each of the first $a$ inputs is odd and the resulting value is $3^a(x+1)/2^a-1=2^cy$. The next $c$ inputs are even. In the forward direction the same calculation proves (2). In particular, $2^b\mid y+1$ is equivalent to the existence of the next $b$ odd inputs.

Whenever $x>0$ and $x<2^n$, we have
$$
              a\le n,\qquad c\le2n,\qquad a+b\le3n.               \tag{3}
$$
The first bound follows from $2^a\le x+1$. Since $T(u)\le 2u$ for $u>0$, the value before the even run is at most $2^a x<2^{a+n}$. Positivity gives $2^c\le2^cy<2^{a+n}$, and $2^b\le y+1\le2^{a+n}$. These inequalities also work for a partial second run. When $a=0$ they force $b\le n$. Full positive runs in (1) always exist by the valuations of $x+1$, $3^a(x+1)/2^a-1$ and $y+1$ at 2.

Fix $0\le a\le n\le B$, $1\le c\le 2n$, and let $R_{B,a,c}$ be the least nonnegative residue
$$
       R_{B,a,c}=(2/3)^a(1-2^c)\pmod {2^{B+1+c}}.               \tag{4}
$$
Division by 3 uses the modular inverse. For any $0<x<2^n$ the equality $R_{B,a,c}=x+1$ is equivalent to the existence of a word $1^a0^c$ with endpoint $y$ and $2^b\mid y+1$ for some $a+b>B$.

Indeed (2) gives
$$
       3^a(x+1)+2^{a+c}=2^{a+c}(y+1)+2^a.
$$
The forward congruence follows since $2^{B+1+c}\mid 2^{a+c}(y+1)$. The small representative $x+1$ is strictly less than the modulus. In the other direction the congruence gives an integer $u$ with
$$
       3^a(x+1)+2^{a+c}=2^a+2^{B+1+c}u .
$$
We have $u>0$ since $3^a(x+1)\ge 2^a$. Put $y=2^{B+1-a}u-1$. This gives (2) and $2^{B+1-a}\mid y+1$. The converse to (2) supplies the actual word. Because $c>0$ and $B+1-a>0$, its first odd and even runs are complete. As $a+b>n$, (3) forces $a>0$.

Consequently $M(L,n)\le B$ if and only if all the residues in (4) lie outside $(L,2^n]$. This includes the upper endpoint. To see that the restriction $B\ge n$ suffices, take $x=2^n-1$, which belongs to the interval. It has $a=n$, followed by $c=\nu_2(3^n-1)>0$ and at least one further odd input. Thus $n<M(L,n)\le3n$. Bisection of $[n,3n]$ needs at most $\lceil\log_2(2n+1)\rceil$ passes over (4). If $L\ge2^n$, the formal bisection convention returns $n$ and there is no attainment assertion.

## 2. An exact formula at one precision

Take
$$
 W=2^{5n+1},\qquad S=2^n,\qquad E=4n+1 .
$$
For each $a=0,\ldots,n$ let $U$ be the representative of $(2/3)^a\bmod W$ in $[W,2W)$. Adding $W$ provides room for a possible subtraction. For $1\le c\le2n$ put $V=2^c U$ and set
$$
\begin{aligned}
 A&= U\bmod S,& T_c&= V\bmod S,& \delta_c&=[T_c\ge A],\\
 R&=A+\delta_c S-T_c,& P&=\lfloor U/S\rfloor-\delta_c,& Q&=\lfloor V/S\rfloor.
\end{aligned}
$$
We have $1\le R\le S$ and
$$
                       U=T_c+R+SP.                               \tag{5}
$$
In particular, equality of the low parts $T_c=A$ selects $R=S$. This case covers $x=2^n-1$.

Write $\ell_E(P,Q)$ for the number of matching low bits, capped at $E$. This is $E$ if $P=Q$, and otherwise it is $\min(E,\nu_2(P\operatorname{xor}Q))$. The cell returns the candidate and the score
$$
 x_{a,c}=R-1,\qquad
 V_{a,c}=\max\{0,n+\ell_E(P,Q)-c\},\qquad
 S_{a,c}=[x_{a,c}\ge L]V_{a,c}.                                  \tag{6}
$$
For every $n\le B\le3n$ and $0<x<2^n$,
$$
 \begin{split}
 x=x_{a,c}\ \text{and}\ V_{a,c}>B
 \quad\Longleftrightarrow\quad
 x\text{ starts with }1^a0^c1^b\text{ for some }a+b>B .
 \end{split}                                                     \tag{7}
$$

To prove this, set $j=B+1+c-n$. Then $1\le j\le E$ and $2^{n+j}\mid W$. The residue test in (4) is equivalent to
$$
                  U\equiv V+(x+1)\pmod {2^{n+j}}.
$$
Reducing modulo $S$ and using $R,x+1\in[1,S]$ gives $R=x+1$. With this equality, (5) lets us cancel $S$ in the remaining congruence and obtain $P\equiv Q\bmod 2^j$. This is precisely $\ell_E(P,Q)\ge j$. Each step is reversible. The proof uses only low bits of $U$ through position $5n$.

For a true start with $a+b>n$ and the full second length $b$, apply (7) at $B=a+b-1$ and $B=a+b$. It follows that the cell reports $x$ and the exact total $a+b$. Conversely every score greater than $n$ gives a true start by (7) at $B=n$. Its actual total must equal that score by the preceding argument. Lower scores need no interpretation. By (3), this also proves the test for all $B>3n$. We conclude
$$
                    M(L,n)=\max_{a,c} S_{a,c}.                   \tag{8}
$$
Take any maximizing cell, return $x_{a,c},a,c$, and take $b=M(L,n)-a$. The preceding argument proves both divisibility by $2^b$ and failure of divisibility by $2^{b+1}$ at $y+1$. Hence the second run has the claimed full length. The formal functions `bestStart`, `bestGap`, `candidate` and `optimum` implement this rule.

## 3. Linear work per fixed first length

A direct implementation of (6) compares $O(n)$-bit arguments per cell. The following implementation reuses comparisons. Its complexity model is a word RAM whose words can hold indices in strings of length $O(n)$ and counters through $O(n^2)$. The arithmetic proof in (7) does not rely on this model.

Represent an integer by a string of bits in order from the least significant end. Extend the bits of $U$ with zeros at negative positions. Since $V=2^cU$, the $E$ low bits of $Q$ are the length-$E$ substring of this padded string beginning at position $n-c$. These substrings for all $c$ fit inside positions $-n$ through $n+E-1$. There are only two possible patterns to compare with them, the $E$ low bits of $\lfloor U/S\rfloor$ and $\lfloor U/S\rfloor-1$. For each pattern use the Z algorithm on the pattern followed by a separator and the padded text. At every position it gives the common prefix length with the pattern, capped at $E$.

In the other direction, the $n$ bits of $T_c$ in **most significant first** order are the substring starting at bit $n-1-c$ and descending to bit $-c$. These fit inside the reversed text on positions $n-1$ down to $-2n$. Compare with the fixed $n$-bit string for $A$. The first different bit, or equality, determines $\delta_c$. The remaining filter $R>L$ is
$$
                   T_c < A+\delta_c S-L.
$$
It needs two more fixed comparison strings at most. A threshold at most zero rejects all entries and a threshold at least $S$ accepts all entries. Each ordinary comparison uses a common prefix length and the first different bit. Thus a constant number of linear string scans gives all the scores for this $a$.

For completeness, the Z algorithm keeps an interval $[l,r)$ of a previous prefix match with the largest right endpoint reached. When processing $i<r$, copy the previously computed length at $i-l$ truncated to $r-i$. If the result is smaller than $r-i$, the known mismatch is inside the interval. Otherwise extend from $r$ by direct comparison. For $i\ge r$ start a fresh comparison at $i$. New successful comparisons advance the right endpoint and there is at most one new failed comparison per position. The first position is handled separately. This proves linear work and space. See D. Gusfield, [*Algorithms on Strings, Trees, and Sequences*](https://doi.org/10.1017/CBO9780511574931), Cambridge University Press (1997), Chapter 1.

The least nonnegative coefficient $u=U-W$ starts at 1 for $a=0$. Compute its successor by choosing $j\in\{0,1,2\}$ with $3\mid 2u+jW$, dividing by 3 and reducing modulo $W$. This costs linear work in the number of bits. Keep the best index and length, and reconstruct a maximizing $x$ using (6) when needed. The total is $O(n^2)$ word operations and $O(n)$ working words, including the comparison arrays. Charging $O(\log(n+2))$ bit operations for an indexed word operation gives $O(n^2\log(n+2))$ in that random-access model. The finite formulas also give an elementary implementation in $O(n^3)$ bit operations and $O(n)$ working bits by recomputing each comparison directly and streaming the coefficients.

## 4. Formal statements

The modules are [WindowInverse](../../ConjectureLab/CollatzSparseWindowInverse.lean), [WindowBits](../../ConjectureLab/CollatzSparseWindowBits.lean), [WindowScan](../../ConjectureLab/CollatzSparseWindowScan.lean), [WindowMatch](../../ConjectureLab/CollatzSparseWindowMatch.lean) and [WindowWitness](../../ConjectureLab/CollatzSparseWindowWitness.lean). They use the [two-run residue identities](sparse-minimum-certificates.md#2-bounding-those-two-runs-by-residues) and [arithmetic jump](sparse-run-search.md) from earlier modules.

~~~lean
import ConjectureLab.CollatzSparseWindowWitness
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns

#check residue_iff
#check check_iff
#check best_spec
#check attains
#check value_iff
#check exact_value
#check optimum_eq
#check witness

#print axioms check_iff
#print axioms best_spec
#print axioms exact_value
#print axioms optimum_eq
#print axioms witness
~~~

The [joint audit](sparse-two-run-clocks.md#5-lean-entry-points) covers the formula, the maximizer and the counting results. The formal result concerns finite parity words. Neither an infinite-orbit assumption nor a claim of universal termination enters the computation.
