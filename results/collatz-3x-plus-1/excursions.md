# Heights, first crossings and two odd runs

13 December 2026 · [Lean audit](Audit.lean) · [Inverse maxima](flux.md) · [Mersenne families](meetings.md)

Use the shortcut $T(2z)=z$, $T(2z+1)=3z+2$. An excursion bound asks for a single $C$ such that $T^t x\le Cx^\alpha$ for **every** positive integer $x$ and every $t\ge0$. We show that such a bound would require

$$
 \alpha>\log_2 3.
$$

Even the endpoint fails, due to an additional logarithmic factor on an infinite family. Large finite excursions are compatible with eventual return. We do not establish any uniform power bound or settle the Collatz conjecture.

## Which exponents are impossible?

Take $x=2^{2i}-1$ with $i>0$. Its first $2i$ inputs are odd. The resulting $3^{2i}-1$ is divisible by eight. Three more steps give

$$
 z_i=(9^i-1)/8.
$$

For every $m\ge0$, the $z_i$ on **any** $2^m$ consecutive positive indices run through all residues modulo $2^m$ exactly once. To see this, induction by squaring gives

$$
 9^{2^m}=1+8\cdot2^m(1+2q_m)
$$

for some nonnegative integer $q_m$. Thus $z_{i+2^m}-z_i$ is an odd multiple of $2^m$. The two halves of the longer block provide the two lifts of each residue. In particular exactly $\binom md$ of the indices have $2i+d$ odd inputs through the first $2i+3+m$ steps, by the [binary parity count](../../ConjectureLab/CollatzParityClasses.lean).

Choose $1\le i\le2^m$ with $2^m\mid z_i+1$. This forces a second run of at least $m$ odd inputs. Write $k=2i$ and $Y=T^{k+3+m}(2^k-1)$. The two affine runs give

$$
 8\cdot2^m(Y+1)=3^m(3^k+7).
$$

For $m\ge1$, $7(3/2)^m>8$ and hence $8Y>(3/2)^m3^k$. Put $a=\log_2 3$. Since $k\le2^{m+1}$ and $2^{a-1}=3/2$, we get

$$
 T^{k+3+m}x>\frac{1}{12}(x+1)^a\,k^{a-1},
 \qquad k=\log_2(x+1).
 \tag{1}
$$

The starts become arbitrarily large since $2^m\le z_i+1\le 9^i\le2^{4i}$. This proves the claimed strict obstruction even when a bound need hold only for all sufficiently large starts.

[Lifting](../../ConjectureLab/CollatzFluxLaunch.lean) · [Exact distribution](../../ConjectureLab/CollatzFluxPermutation.lean) · [Second run](../../ConjectureLab/CollatzFluxSecondRun.lean) · [Critical exponent](../../ConjectureLab/CollatzFluxCritical.lean)

## The first crossing and the tail maximum

Recall the path mass $a_t(x)=w_t(x)^2/[T^t x(T^t x+1)]$, where $w_t(x)=3^{d_t(x)}/2^t$ and $d_t$ counts the odd inputs before time $t$. For an integer $B\ge0$ put

$$
 m_B=\min\{x>0:\exists t,\ T^t x>B\},\qquad
 E_B=\max_{x>0,\ t\ge0,\ T^t x>B}a_t(x).
$$

Time zero is allowed, so $m_B\le B+1$. Both quantities can be evaluated using the finite [first-exit trees](flux.md). For every integer $j\ge0$ with $32^j\le m_B$ we prove

$$
 \frac{\exp(-2600(243/256)^j)}{(m_B+1)^2}
 \ \le\ E_B\ \le\ \frac{1}{m_B(m_B+1)}.
 \tag{2}
$$

The upper bound follows from the initial mass of any candidate. For the lower bound, stop at the first crossing from $x=m_B$. All states up to that time $t$ are at least $x$, since starting from a smaller state would still reach the same height. Read the path backwards. There is one first arrival at the endpoint for each remaining time in $0,\ldots,t$. The [reciprocal tail estimate](inverse-mass.md) gives
$\sum_{u<t}1/(T^u x+1)\le 1300(243/256)^j$.
The product bound on $(T^t x+1)/w_t(x)$ is $(x+1)$ times the exponential of this sum. Its reciprocal squared is at most $a_t(x)$.

Consequently

$$
 \text{no orbit escapes}\quad\Longleftrightarrow\quad
 m_B^2 E_B\longrightarrow1.
 \tag{3}
$$

In the forward direction any finite set of starts has bounded orbits, so $m_B\to\infty$ and the two sides of (2) give (3). An escaping start $x$ would force $m_B^2 E_B\le x/(x+1)<1$ uniformly.

[First arrivals](../../ConjectureLab/CollatzFluxFloor.lean) · [Least start](../../ConjectureLab/CollatzFluxLeast.lean) · [Ratio](../../ConjectureLab/CollatzFluxRatio.lean)

## Transfer of a power bound

For any real $\alpha\ge0$ these two conditions are equivalent.

1. Some $C>0$ satisfies $T^t x\le Cx^\alpha$ for every positive $x$ and every $t$.
2. Some $C'>0$ satisfies $(B+1)(\sqrt{E_B})^\alpha\le C'$ for every $B\ge0$.

For the forward implication take the first crossing from $m_B$ and use $m_B\sqrt{E_B}\le1$, giving $C'=C$. Conversely set $B=T^t x-1$. We have $m_B\le x$, and (2) at $j=0$ gives $1\le 2e^{1300}m_B\sqrt{E_B}$. Thus $C=C'(2e^{1300})^\alpha$ works.

For $\alpha>0$ and $c\ge0$ the following versions preserve the coefficient as well.

* For every $C>c$ and every sufficiently large $x$, the first inequality holds at all times.
* For every $C>c$ and every sufficiently large $B$, the second inequality holds with $C'=C$.

Either version excludes escape. In the first case apply the bound after an escaping path reaches the range where it holds. In the second use the positive lower bound on $E_B$ supplied by any escaping path. We can therefore use $m_B\sqrt{E_B}\to1$. In the reverse implication, first apply the second bound at an intermediate coefficient strictly between $c$ and $C$. The ratio absorbs the difference at large heights. Bounded heights are automatically covered for large starts since $\alpha>0$.

[Power bounds](../../ConjectureLab/CollatzFluxExcursions.lean) · [Limits](../../ConjectureLab/CollatzFluxCoefficients.lean) · [Coefficients](../../ConjectureLab/CollatzFluxAsymptotics.lean)

## Certifying a whole range of cutoffs

Say a start $z$ has a return below a ceiling $A$ if for some $u>0$ we have $T^u z\le z$ and $T^j z\le A$ for all $0\le j<u$. If every positive $z<x$ has such a return, then none can ever exceed $A$. Induct on time and restart at each return.

Fix integers $A,x,t,L$ with $A\ge0$, $x>0$, $t,L\ge0$. Write $H=T^t x$. Assume

* $x\le m_A$,
* $1/[(L+1)(L+2)]<a_t(x)$,
* every $x<z\le L$ has a return below the ceiling $A$.

For **all** $A\le B<H$, the least crossing start $m_B$ equals $x$. Moreover the **unique** maximizing pair for $E_B$ is $x$ and its first crossing time, which may vary within the range.

Indeed $x$ competes with mass at least $a_t(x)$, excluding all starts beyond $L$. No maximizing path from $z$ can return to or below $z$ at a positive time before or at its final step. At such a return, starting afresh at that state gives strictly more mass, and the remaining multipliers are positive. A return below the ceiling $A$ therefore eliminates the source from every competition with cutoff at least $A$.

Lean verifies the range $80\le B<4616$ using $x=27$, $t=45$ and $L=29$. The terminal odd count is 33. Each of the other 28 starts from 1 to 29 has the required return within seven steps. The certificate gives every maximum on this interval without evaluating thousands of trees.

[Elimination](../../ConjectureLab/CollatzFluxRivals.lean) · [Interval certificate](../../ConjectureLab/CollatzFluxIntervals.lean) · [Kernel check at 27](../../ConjectureLab/CollatzFluxTwentySeven.lean)

### Larger numerical example

The [Python program](verify_flux_bands.py) scans starts in order, storing the largest height reached before a return to or below each start, including time zero. Whenever this increases the running maximum, it checks the extra rivals. For $a_t(x)=p/q$ the smallest sufficient $L$ is the largest integer with $L(L+1)\le q/p$. All comparisons use integers. An unresolved rival or an exhausted return budget stops the calculation with an error.

```sh
cd results/collatz-3x-plus-1
python3 -B verify_flux_bands.py --limit 3000000
python3 -B verify_flux_bands.py --limit 3000000 --pieces
```

This run gives 31 ranges, covering $0\le B<176\,308\,906\,472$. Splitting at each change of crossing time gives 93 pieces with an exact constant mass on each. The last three have source $2\,684\,647$.

| First cutoff | Last cutoff, inclusive | Time | Crossing height |
| ---: | ---: | ---: | ---: |
| 95229909242 | 104479351981 | 64 | 104479351982 |
| 104479351982 | 117539270980 | 67 | 117539270981 |
| 117539270981 | 176308906471 | 68 | 176308906472 |

The computation gives no proof that the least crossing start always wins. In particular the hypothesis on the other sources in the interval certificate has only been checked for a finite set of records. The large numerical runs are outside the Lean kernel.
