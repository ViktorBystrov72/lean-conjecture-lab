# A visit to one of nine ternary prefixes in every 38 high states

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Let $T(2n)=n$ and $T(2n+1)=3n+2$. Say that a number $z$ is a **visit** if $\lfloor z/3^a\rfloor$ belongs to the following list for some integer $a\ge0$. The entries give the decimal values of the leading ternary words.

$$
243,\ 183,\ 207,\ 351,\ 891,\ 669,\ 335,\ 189,\ 95.
$$

**Every 38 consecutive shortcut states at least 8192 include a visit.** The same holds if at any odd input we may choose $\lfloor z/2\rfloor$ instead of $T(z)$. There exist arbitrarily high true shortcut segments with 37 consecutive states missing the entire list.

A positive orbit missing 1 stays at least 8192 in shortcut time. On such an orbit, for any segment of length $t$ from $x$ to $y$ with $d$ odd inputs, the number $N$ of visits among the $t$ inputs satisfies

$$
N=27d-17t+P(x)-P(y).
\tag{1}
$$

Here $P$ is the explicit integer function below. In particular a cycle missing 1 must have exactly $27d-17t$ visits per period. The identities count repetitions.

## How the words arise

In the [binary graph](choices.md) we use the shortcut and the optional binary deletion, with no ternary deletion. A rise is an odd shortcut move. Consider a closed walk $X_0,\ldots,X_p=X_0$ in this graph with $p>0$ and $u$ rises. Use the [integer potential](cuts.md#an-integer-potential)

$$
H=\max_{i<p}X_i,\quad
s_x(z)=\min\{k\ge0:3^H(z+1)\le3^k(x+1)\},\quad
P(z)=\sum_{i<p}s_{X_i}(z).
$$

For each even $X_i$ mark the prefix $X_i+1$. Our particular reference walk follows $T$ from 47 for 24 steps to 377, then uses $377\to188\to94\to47$. This last part uses an optional move at 377. The walk has $(p,u)=(27,17)$, $H=890$ and even inputs at indices $4,6,9,13,18,20,21,25,26$ in order. These give the nine words above.

## Exact count

For a binary path $Y_0,\ldots,Y_t$ with $d$ rises assume $3Y_k\ge H$ for every $0\le k<t$. Let $N$ count all pairs $(i,k)$ with $i<p$, $k<t$, $X_i$ even and $X_i+1$ a ternary prefix of $Y_k$. Then

$$
P(Y_t)+tu+N=P(Y_0)+pd.
\tag{2}
$$

For the proof round $z+1$ up to the next even integer, retaining it if already even. Write $B(z)=2(\lfloor z/2\rfloor+1)$. For any binary move $z\to w$ with rise indicator $r$,

$$
2(w+1)=3^r B(z).
$$

Take a reference move $x\to y$ with indicator $s$. After cancelling the offset, the scale comparison at the new pair, corrected by $s-r$, uses $B(z)\le 3^a B(x)$ in place of $z+1\le3^a(x+1)$. Both least exponents $a$ are nonnegative because $x\le3z$ gives $x+1<3(z+1)$ and $B(x)<3B(z)$. The left side of the new comparison can be replaced by $z+1$ since the right side is even. The least exponent can decrease by at most one. It decreases exactly when

$$
3^a(x+1)<z+1\le3^a B(x)
$$

for some $a\ge0$. This requires even $x$ and is equivalent to $\lfloor z/3^a\rfloor=x+1$. Thus $s_y(w)+s$ plus the indicator of this event equals $s_x(z)+r$. Sum over all reference moves and telescope along the tested path. This proves (2) without a height condition on $Y_t$.

[One step](../../ConjectureLab/CollatzTallyRounding.lean) · [Scale correction](../../ConjectureLab/CollatzTallyStep.lean) · [Path identity](../../ConjectureLab/CollatzTallyCount.lean)

## Separation and time differences

Assume from now on that $X$ is positive and [separated](separation.md), so no vertex before closure is a ternary prefix of another. The reference walk from 47 has this property. If $X_i$ is even, $X_i+1$ occurs at depth $a$ in $z$, and $z\to w$ has indicator $r$, then $\lfloor w/3^{a+r}\rfloor=X_{i+1}$. Two such successors would be comparable as ternary prefixes. Thus at most one index is counted per input.

Write $u_i$ for the rise count before position $i$. The reference levels satisfy

$$
P(X_i)=P(X_0)+pu_i-iu.
$$

The potential on a ternary descendant of $X_{i+1}$ at depth $a+r$ is $P(X_{i+1})+p(a+r)$ by the [boundary rounding rule](cuts.md#an-integer-potential). Apply (2) to the step from $z$. This gives $P(z)=P(X_i)+pa+1$ whenever $3z\ge H$ and the code occurs there.

Suppose visits at times 0 and $t$ have indices $i$ and $j$ and all $t+1$ states satisfy the height condition. Then

$$
(i+t)u+N\equiv ju\pmod p.
$$

For consecutive visits, $N=1$ since the first is included and the last excluded. In the nine-word example $i+t+8\equiv j\bmod 27$ since $8\cdot17\equiv1\bmod 27$. The height condition for (1) and this timing rule holds already at 297.

[Disjointness](../../ConjectureLab/CollatzTallyDigits.lean) · [Levels](../../ConjectureLab/CollatzTallyPhase.lean) · [Schedule](../../ConjectureLab/CollatzTallySchedule.lean) · [The list](../../ConjectureLab/CollatzTallyNine.lean)

## A certificate with 27 comparisons

Suppose all $t$ inputs are at least $M>0$ with $3M\ge H$. The one-step identity for $B$ gives

$$
(2M)^t(Y_t+1)\le 3^d(M+1)^t(Y_0+1).
\tag{3}
$$

Fix a nonnegative integer $L$. For each $i<p$ find $j<p$ and $h\ge0$ with

$$
P(X_j)+tu+L+1=P(X_i)+ph,\qquad
3^h(M+1)^t(X_i+1)\le(2M)^t(X_j+1).
\tag{4}
$$

These $p$ tests force $N>L$. Indeed the reference levels are distinct modulo $p$ by coprimality of $u,p$. Choose $i$ and nonnegative integers $a,b$ with $P(Y_0)+pa=P(X_i)+pb$. The [order of scaled endpoints](../../ConjectureLab/CollatzCutPhases.lean) implies

$$
3^a(Y_0+1)\le3^b(X_i+1).
$$

If $N\le L$, (2) and (4) give $P(X_j)+p(b+d)<P(Y_t)+p(a+h)$, hence

$$
3^{b+d}(X_j+1)<3^{a+h}(Y_t+1).
$$

The two comparisons contradict (3) and (4). For the reference from 47 take $M=8192$, $t=38$, $L=0$ and $j=(i+19)\bmod27$. Use the first equality of (4) to determine $h$. Lean checks all 27 rows by integer arithmetic.

[Growth](../../ConjectureLab/CollatzTallyGrowth.lean) · [Residues](../../ConjectureLab/CollatzTallyGrid.lean) · [General certificate](../../ConjectureLab/CollatzTallyWindow.lean) · [38 inputs](../../ConjectureLab/CollatzTallyCover.lean)

## Sharpness and descent

For $a\ge1$ take $Y_i=2^{38-i}189\cdot3^a$ for $0\le i\le38$. These are true halvings. The endpoints have prefixes 183 and 189 at depths $24+a$ and $a$. Their reference levels relative to $P(47)$ are 33 and 34. Equation (2) gives $N=33+27\cdot24-34-38\cdot17=1$. The 37 interior positions contain no visit. This proves optimality for unrestricted high segments. It makes no claim about the largest gap on a hypothetical counterexample.

Every positive start below 8192 reaches 1. For the small auxiliary check it suffices to prove strict descent for starts greater than 1. Even inputs and those congruent to 1 modulo 4 descend within two steps. Lean checks descent within 81 shortcuts for the other 2048 inputs. Strong induction gives the assertion.

Let $\tau(n)$ be the first **positive** number of shortcuts that leads below 8192 or to a visit. Define $J(n)=T^{\tau(n)}(n)$. This takes between 1 and 38 shortcuts, by applying the window bound starting at $T(n)$. For every positive $n$, reaching 1 in the ordinary map is equivalent to $J^k(n)<8192$ for some $k\ge0$. Indeed the elapsed shortcut time after $k$ jumps lies in $[k,38k]$, and once the shortcut orbit reaches 1 it stays in $\{1,2\}$.

It follows that the ordinary conjecture is equivalent to

$$
\text{for every visit }n\ge8192,\qquad \exists k\ge1,\quad J^k(n)<n.
$$

For sufficiency use strong induction on the visit value and the result below 8192, then take one jump from any start. Strict inequality excludes $k=0$. **Eventual descent in this test is open.**

[Sharp example](../../ConjectureLab/CollatzTallyWitness.lean) · [Small inputs](../../ConjectureLab/CollatzTallyFloor.lean) · [Actual orbits](../../ConjectureLab/CollatzTallyOrbit.lean) · [First returns](../../ConjectureLab/CollatzTallySection.lean)
