# Minimal obstructions in the leading ternary digits

15 December 2026 · [Integer checks](verify_palindromes.py) · [Lean audit](Audit.lean) · [Leading digits](trits.md)

**Partial result.** Every counterexample would give a counterexample at the minimum of a special palindrome of length $q\ge12079$. Each possible length is a strict record in a comparison of powers of two and three. For each length there is at most one word and a list of $O(q^2\log q)$ candidate minima with their positions. There is no bound here on the record lengths that need to be considered.

The shortest words give first-visit times. For the word of length 46 the exact observation horizon can be proved using the adjacent starts 1455 and 1456.

## Why a palindrome appears

Use $v_i=T^i x$ with $T(2z)=z$ and $T(2z+1)=3z+2$. Assume $x>0$. Write $h(y)=\lfloor\log_3 y\rfloor$. The word of length $q$ consists of the first ternary digits of $v_0,\ldots,v_{q-1}$. Its exit is $v_q$. Let $a_i$ be the number of leading ones in the first $i$ positions and $S_i=i-a_i$ the number of leading twos. Put

$$
 G_i=i\log2-a_i\log3,\qquad
 r_i=h(2^i),\qquad g_i=i\log2-r_i\log3.
$$

Write $G_t(y)$ when the initial state is $y$. The drift adds across adjacent segments. By the [interval criterion](trits.md#which-words-allow-arbitrarily-late-arrivals), a realized word has no arbitrarily large realizations exactly when it contains a subword of drift at least $\log 3$. Call a word **minimal** if its drift reaches this threshold and every proper contiguous subword stays below it.

A realized word is minimal if and only if

1. $q>0$ and $g_q<g_i$ for all $0<i<q$.
2. $a_i=r_i$ for $0\le i<q$ and $a_q=r_q-1$ with $r_q\ge1$.

Indeed, splitting a minimal word at any interior position gives two pieces each with drift in $(0,\log3)$. The number of ones in either piece is therefore $r_j$ for its length $j$. In particular, equally long proper prefixes and suffixes have equal counts. Taking differences proves the palindrome property. The full drift is below $2\log3$, hence equals $\log3+g_q$. Subtracting a proper prefix leaves a suffix of drift below $\log3$, giving the strict record inequality. Length one cannot cross the threshold.

Conversely, for an internal segment ending before $q$ the drift is a difference of two numbers in $[0,\log3)$. For a proper nonempty suffix it is $\log3+g_q-g_i<\log3$. The full word crosses. Successive counts specify the digits uniquely. The first records are $1,2,5,8,27,46,65,149,233,317$. A record alone need not be realizable. For instance, the candidate at length two is `22`. A [leading two forces a one next](../../ConjectureLab/CollatzTritTwo.lean) on every positive orbit.

[Rank](../../ConjectureLab/CollatzPalindromeRank.lean) · [Symmetry](../../ConjectureLab/CollatzPalindromeMinimal.lean) · [Equivalence and extraction](../../ConjectureLab/CollatzPalindromeSignature.lean) · [Integer tests](../../ConjectureLab/CollatzPalindromeRecognize.lean)

## A reduction covering every positive orbit

Every positive $x$ has some $r\ge0$ such that the orbit from $2^r x$ contains a minimal word. The added $r$ steps are halvings down to $x$. They matter because a word found this way can start before reaching $x$.

For a repeated orbit, each full lap has strictly positive drift. Taking enough laps and extracting a shortest obstruction suffices. For an injective orbit use the identity from [the digit count](trits.md#a-cycle-certificate)

$$
 G_t(x)=E_t(x)+\phi(x)-\phi(v_t),\qquad
 \phi(y)=\log y-h(y)\log3,\qquad
 E_t(x)=\log\frac{2^t v_t}{3^{u_t}x},
$$

where $u_t$ counts odd inputs. The error is nondecreasing and is positive by the first odd step. Fix $k$ with $\delta=E_k(x)>0$ and take $A=3^a-1>0$ with $1/A+1/3^a<\delta$.

* [Select a multiple](../../ConjectureLab/CollatzTritPlacement.lean) $z=2^r x$ with $\lfloor z/3^b\rfloor=A$ for some $b$. Then $\log3-\phi(z)\le1/A$.
* An injective orbit eventually exceeds any prescribed bound. Apply [bounded head selection](../../ConjectureLab/CollatzItineraryHeads.lean) on a sufficiently late tail to get $t\ge k$ and $c$ with $\lfloor v_t/3^c\rfloor=3^a$. Then $\phi(v_t)\le1/3^a$.

Both phase bounds follow from $\log u\le u-1$. Since $T^{r+t}z=v_t$ and $E_{r+t}(z)\ge\delta$, the drift from $z$ over $r+t$ steps exceeds $\log3$. Extract a minimal word.

All points along the extended orbit have the same convergence status. Every orbit missing 1 stays above or at $3145728$ by the [verified range](rounding.md). Every word shorter than 12079 on that range admits arbitrarily large realizations by the [unconditional horizon](../../ConjectureLab/CollatzTritHorizon.lean). Thus **Collatz is equivalent** to convergence from the minimum $m$ of every realized minimal word of length at least 12079 with $m\ge3145728$. This implication uses no external verification hypothesis.

[Phase bounds](../../ConjectureLab/CollatzPalindromePhase.lean) · [Extension](../../ConjectureLab/CollatzPalindromeExtension.lean) · [Reduction](../../ConjectureLab/CollatzPalindromeReduction.lean)

## Locating the minimum

Here $x$ denotes the start of the minimal word. Take any $i<q$ where $v_i=m=\min_{0\le j<q} v_j$. The exit is excluded. The bound $3m E_q\le q$ follows by charging at most $1/(3m)$ per step. Since $g_q<E_q$, the inequality $1-u^{-1}\le\log u$ gives

$$
 3m(2^q-3^{r_q}) < q2^q. \tag{1}
$$

The [uniform logarithm estimate](../../ConjectureLab/CollatzTritFloor.lean) also gives $3m<16q^{16}$, and $(3m)^2<256q^5$ for $q<2^{2049}$.

Set $P=3^{h(m)}$ and $Z=3P\,3^{r_i}/2^i$. The prefix identity gives

$$
 \log(m/Z)=E_i+\phi(x)-\log3 < E_i.
$$

Subtracting the prefix from the full word gives $\log(Z/m)=E_{q-i}(m)-g_q-\phi(v_q)<E_{q-i}(m)$. Apply $1-u^{-1}\le\log u$ in both directions and use $Z\le3m$ to get

$$
 3m<3Z+i,\qquad Z<m+q-i. \tag{2}
$$

Thus at fixed position and ternary scale there are at most $q$ possibilities, all of the form $\lfloor Z\rfloor+i-s$ for $0\le s<q$. Lean uses natural subtraction and may include zero in the candidate list. There are at most

$$
 q^2\big(1+\lfloor\log_3(16q^{16})\rfloor\big)
$$

pairs $(i,m)$ and at most as many possible exits $T^{q-i}m$. The list can contain unrealizable entries. This is a cardinality bound. Testing whether a given pair has a valid prefix can require a large reverse tree. If an injective orbit exists, applying the extension to successively higher tails produces actual counterexamples in these lists with both $q$ and $m$ arbitrarily large.

[Cost](../../ConjectureLab/CollatzPalindromeCost.lean) · [Intermediate bounds](../../ConjectureLab/CollatzPalindromeCone.lean) · [Window](../../ConjectureLab/CollatzPalindromeWindow.lean) · [List and escape](../../ConjectureLab/CollatzPalindromeList.lean)

## The complete exit sets below length 65

For a candidate $(i,m)$ follow the remaining $q-i$ steps, checking the digits and minimum on all inputs. To rule out a disallowed result, search backwards from $m$. A state $y$ at position $j$ has possible parents $2y$ and, if $y\equiv2\bmod3$, $(2y-1)/3$. At every visited position $j<q$, the digit and the lower bound $y\ge m$ are necessary. With $U=3^{1+h(y)+r_j}$ two more necessary conditions are

$$
 2^j(y+1)<U+3^j,\qquad 3m\,2^j y<3mU+j\,2^j y.
$$

The first follows from $2^j(y+1)\le3^{u_j}x+3^j$, $x<3^{1+h(x)}$ and $h(y)+r_j=h(x)+u_j$. The second uses the prefix argument of (2) with $v_j=y$ and the same lower bound $m$. Failure prunes that branch. Reaching position zero with all checks satisfied retains the source.

The Lean checker covers every $1\le m\le B$ from (1), with $B=52$ at length 8, $B=237$ at length 27 and $B=620$ at length 46. It needs a reverse search only for rows that would violate the claimed result. The Python program also uses (2) and expands the surviving trees to count distinct starts.

| $q$ | Position $i$ | Minimum $m$ | Exit | Distinct starts in this row, computed |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 7 | 2 | 1 | 3 |
| 27 | 21 | 7 | 10 | 60 |
| 46 | 3 | 91 | 244 | 2 |
| 46 | 19 | 27 | 251 | 1 |
| 46 | 22 | 31 | 251 | 372 |
| 46 | 23 | 47 | 251 | 107 |
| 46 | 40 | 7 | 10 | 27453 |
| 46 | 41 | 11 | 10 | 2 |

Lean proves the restrictions on $(i,m,\mathrm{exit})$ and verifies realizations of every listed exit. The counts in the last column are separate computations. The only starts at length five are 2 and 8, with exit 1. At length eight they are 24, 26 and 80. The example $721$ realizes length 27. At length 46 the starts $2169,728,2183$ give exits $10,244,251$ respectively.

[Prefix tests](../../ConjectureLab/CollatzPalindromePrefix.lean) · [Reverse tree](../../ConjectureLab/CollatzPalindromeTree.lean) · [Soundness](../../ConjectureLab/CollatzPalindromeCheck.lean) · [Certificates](../../ConjectureLab/CollatzPalindromeCertificates.lean) · [Short lengths](../../ConjectureLab/CollatzPalindromeShort.lean)

## First visits and the exact horizon

Suppose the word starts at index $s$ of the orbit from $x$. The first ordinary visit time $D$ then satisfies

$$
 D+h(x)+S_s=2s+C.
$$

| $q$ | Additional information | $C$ |
| ---: | --- | ---: |
| 5 | First occurrence, $x\notin\{1,2,4\}$ | 4 |
| 8 | Any occurrence | 12 |
| 27 | Any occurrence | 51 |
| 46 | Exit 10 | 82 |
| 46 | Exit 244 | 100 |
| 46 | Exit 251 | 144 |

For lengths 27 and 46, with exit $y$, the formula is $C=q+r_q-1+h(y)+D(y)$. Indeed the leading-one count on the word is $r_q-1$. The remaining ordinary times from $10,244,251$ are $6,21,65$. A path to 4 before the final two halvings excludes any earlier visit to 1. At length eight the three starts give the same constant directly. Length five uses the [first-pair rule](trits.md#two-observations-and-a-clock).

For length 46 read the leading digit at index $s+50$. A two gives $C=82$. Otherwise read at $s+61$. A two gives $C=100$ and a one gives $C=144$. These bounds are inclusive, with the first observation at index zero.

Given $h(x)$, $s$ and an occurrence at $s$, the prefix through $s+61$ is sufficient and the bound is best possible. The neighbours 1455 and 1456 both have $h=6$ and the word at $s=1$. Their observations agree through index 61 and differ at 62. Their first ordinary visit times are 140 and 96. Knowing only a shorter prefix in this setting cannot distinguish them.

[Clock](../../ConjectureLab/CollatzPalindromeDecode.lean) · [Short clocks](../../ConjectureLab/CollatzPalindromeSmallClocks.lean) · [Witnesses](../../ConjectureLab/CollatzPalindromeWitness.lean) · [Optimality](../../ConjectureLab/CollatzPalindromeSharp.lean)

## Reproduction

Run in `results/collatz-3x-plus-1` with Python 3.9 or later. The budget is the last index observed. A pending answer leaves the outcome open.

```sh
python3 -B verify_palindromes.py --records 400 --enumerate 46
python3 -B verify_palindromes.py --budget 62 1455 1456 993
python3 -B verify_palindromes.py --budget 348 27 1723519
python3 -B -m unittest test_palindromes
```
