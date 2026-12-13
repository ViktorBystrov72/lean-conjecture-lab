# Which ternary prefix comes next?

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Use the shortcut $T(2x)=x$, $T(2x+1)=3x+2$ and the [nine prefix test](tally.md). A visit with word $c$ and depth $a$ means $\lfloor x/3^a\rfloor=c$. All words in the tables are written in decimal. Depths, indices, times and counts are nonnegative integers.

Consider two **consecutive** visits $x$ and $y=T^t x$ with $t>0$. All $t+1$ states, including both endpoints, must be at least 8192. Write $c,r$ for their words, $a,b$ for their depths and $d$ for the number of odd inputs among the first $t$ states.

**Exactly 18 transitions occur.** Both the time $t$ and the integer $h=d+a-b$ are determined by $(c,r)$.

| From | To | $t$ | $h$ |
| ---: | ---: | ---: | ---: |
| 243 | 207 | 24 | 15 |
| 243 | 351 | 28 | 18 |
| 243 | 891 | 33 | 22 |
| 183 | 891 | 31 | 21 |
| 183 | 669 | 33 | 22 |
| 183 | 335 | 34 | 22 |
| 183 | 189 | 38 | 24 |
| 207 | 189 | 35 | 22 |
| 351 | 189 | 31 | 19 |
| 351 | 95 | 32 | 19 |
| 891 | 95 | 27 | 15 |
| 669 | 95 | 25 | 14 |
| 335 | 95 | 24 | 14 |
| 189 | 243 | 25 | 16 |
| 189 | 95 | 20 | 12 |
| 95 | 243 | 24 | 16 |
| 95 | 183 | 26 | 17 |
| 95 | 207 | 29 | 19 |

Each row occurs at arbitrarily large heights, even if we prescribe the initial residue modulo any positive integer and require the trajectory to reach any prescribed positive target prime to three later.

In particular each row occurs on trajectories reaching 1. If an escaping orbit exists, then **each row also occurs on an escaping orbit in every prescribed progression**. The starting orbit can depend on the row and the progression. The table describes individual transitions. It gives no guarantee that arbitrary sequences of its rows can occur.

## Two endpoint tests

The proof begins in the larger binary graph with optional deletions. Count rises in place of odd inputs. The reference phases $p_c=P(X_i)-P(X_0)$ at even inputs $X_i=c-1$ are

| $c$ | 243 | 183 | 207 | 351 | 891 | 669 | 335 | 189 | 95 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $p_c$ | 40 | 33 | 36 | 49 | 72 | 65 | 48 | 34 | 17 |

By the [count and window bounds](tally.md) we have $t\le38$ and

$$
27(d+a-b)=17t+1+p_r-p_c.
\tag{1}
$$

The right hand side is positive for $t\ge4$. For $t=1,2,3$ the same holds whenever it is divisible by 27, by the phase table.

For a floor $M>0$ on all states, the [right endpoint bound](../../ConjectureLab/CollatzCutLoops.lean#L86) and the [growth bound](../../ConjectureLab/CollatzCutSpeed.lean#L37) give

$$
3^d(x+1)\le 2^t(y+1),\qquad
(6M)^t y\le 3^d(3M+1)^t x.
$$

Insert $3^a c\le x<3^a(c+1)$ and $3^b r\le y<3^b(r+1)$. This yields the strict tests

$$
3^h c < 2^t(r+1),\qquad (6M)^t r<3^h(3M+1)^t(c+1).
\tag{2}
$$

Check (1) and (2) on the nine choices at either end and $1\le t\le38$. For $M=72000$ only the 18 displayed rows survive. For $M=8192$ the tests leave four additional candidates $(c,r,t,h)$,

$$
(95,351,33,22),\quad(189,183,27,17),\quad
(207,95,36,22),\quad(243,669,35,23).
$$

All candidates require at least 20 steps. The next argument excludes the four extra rows for actual shortcuts.

[Phases](../../ConjectureLab/CollatzTransitionPhase.lean) · [Depth difference](../../ConjectureLab/CollatzTransitionGap.lean) · [Overlap](../../ConjectureLab/CollatzTransitionOverlap.lean) · [Tables](../../ConjectureLab/CollatzTransitionGraph.lean)

## A narrow interval for the minimum

Each extra row satisfies $3^h(c+1)\le 2^t r$. Let $m=T^k x$ be a minimum on the segment, allowing $k=0$ or $k=t$. Thus $8192\le m<72000$. Write $p$ and $q$ for the odd counts before and after time $k$, so $p+q=d$. Set

$$
e=a+p,\qquad S=3^e(c+1),\qquad K=3m+1.
$$

The [odd-step discrepancy estimate](../../ConjectureLab/CollatzMarkerCharge.lean) on a segment from $u$ to $v$ of length $j$ with $s$ odd inputs at floor $m$ reads $(K-s)2^jv\le K3^su$. Applied before time $k$ this gives

$$
(K-p)2^km<KS.
$$

On the second part use $3^qS=3^{b+h}(c+1)\le 2^t y$. Thus

$$
(K-q)S\le K2^k m.
$$

Since $p,q\le38$ and $m\ge8192$, we have $38m\le13K$ and $38m\le13(K-38)$. It follows that

$$
\left|m-\left\lfloor S/2^k\right\rfloor\right|\le13,\qquad e<35.
\tag{3}
$$

Indeed $3^e\le S\le2^k(m+13)\le2^{38}\cdot72012<3^{35}$.

For each extra row, each $0\le k\le t$ and $0\le e<35$, (3) leaves at most 27 integers. From each remaining $m$, follow $t-k$ shortcuts. Require that the suffix stays at least $m$ and that $3^{e+q}r\le 3^h y$, a consequence of the final word.

For the initial part work backwards from $m$. If the current value $z$ at time $j$ has $s$ preceding odd inputs, put $f=a+s$. Then necessarily

$$
z\ge m,\qquad (K-\min(j,f))2^jz<K3^f(c+1).
$$

These comparisons discard branches before trying predecessors. Always allow $2z$ at time $j-1$ for $j>0$. Also allow $(2z-1)/3$ when $z\equiv2\bmod3$ and $f>0$, decreasing $f$ by one. No candidate passes both tests. Lean verifies this with kernel reduction.

[Band](../../ConjectureLab/CollatzTransitionBand.lean) · [Minimum](../../ConjectureLab/CollatzTransitionMinimum.lean) · [Reverse test](../../ConjectureLab/CollatzTransitionReverse.lean) · [Forward test](../../ConjectureLab/CollatzTransitionForward.lean) · [Exclusion](../../ConjectureLab/CollatzTransitionCheck.lean)

## Forcing an individual transition

For each row the following integer $z$ appends three ternary digits to $c$,

$$
z=\max\left(27c,\left\lceil\frac{2^t27r}{3^h}\right\rceil\right).
$$

The finite test checks $\lfloor z/27\rfloor=c$ and

$$
2^t27r\le3^hz,\qquad 3^h(z+1)<2^t27(r+1).
$$

Take any $x$ with $\lfloor x/3^A\rfloor=z$ and $A\ge h+t$. Then $a=A+3$. Put $b=d+a-h$. The [affine bounds](../../ConjectureLab/CollatzMeetings.lean) give

$$
3^d x\le 2^t y,\qquad 2^t(y+1)\le 3^d x+3^t.
$$

They imply $3^b r\le y<3^b(r+1)$. For the upper inequality the strict integer comparison at $z+1$ saves at least one unit before scaling, and $3^{h+t}\le3^{d+A}$ absorbs the affine error. When all states are at least 8192 the exact prefix count now gives one visit on $[0,t)$ by (1) with the count in place of 1. The two marked endpoints are consecutive. A sufficiently large $A$ puts the whole segment above any prescribed floor since $2^jT^j x\ge x$ for $j\ge0$.

[Three more digits](../../ConjectureLab/CollatzTransitionSharp.lean) · [First returns](../../ConjectureLab/CollatzTransitionSection.lean)

## Continuing to a prescribed target

Fix $v>0$ prime to three, a modulus $M>0$ and a positive ternary head $z$. For arbitrarily large $A$, there are a shortcut time $s$ and an odd count $D$ such that **every** residue modulo $M$ contains an $x$ with this head at depth $A$ reaching $v$ in exactly $s$ steps with $D$ odd inputs.

Use the [common progression time](progressions.md) $u$ and odd count $D$ for reaching any target prime to three. Choose $L$ arbitrarily large with $L\ge u+D$ and $3^L(3z+1)\ge2^u v$. Apply the [smooth prefix lemma](../../ConjectureLab/CollatzSmoothPrefixes.lean) to a sufficiently large $2^N v$ and head $3^L(3z+1)$. If it removes $i$ binary digits and $j$ ternary digits, the lower bound on the head forces $i+u\le N$. Put $k=N-i-u$. Then

$$
3^j 3^L(3z+1)\le 2^u(2^k v)<3^j(3^L(3z+1)+1).
$$

From each residue take an $x$ reaching $2^k v$ with the common parameters. The affine bounds and $L\ge u$ give $\lfloor x/3^{L+j+1-D}\rfloor=z$. The remaining $k$ steps are halvings. This proves the claim with $s=u+k$. Applying it to the three-digit extension for any row forces that transition before reaching $v$ once the whole segment lies above $v$.

Finally, any positive orbit visits a value prime to three after at most an initial string of halvings and one odd move. Choose this as $v$. We can therefore meet any given orbit from the prescribed row, residue and floor. Proving that all such starts reach 1 would prove the ordinary conjecture. Ruling out escape on them would rule out escape everywhere. **Neither assertion is proved here.**

[Prescribing a head](../../ConjectureLab/CollatzTransitionTargets.lean) · [Realization](../../ConjectureLab/CollatzTransitionRealize.lean) · [Transfer](../../ConjectureLab/CollatzTransitionTransfer.lean)
