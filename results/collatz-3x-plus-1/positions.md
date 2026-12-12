# Two odd positions and a prescribed ternary residue

13 December 2026 · [Partner classes](families.md) · [Lean audit](Audit.lean)

**Partial result.** Every unit modulo $3^{a+2}$ has a representative $3\cdot2^i+2^j$ with $0\le i<j$ and $j=O(3^{2a/3})$. Equivalently, every positive target prime to three is reachable from every given residue modulo $3^a$ in that time, with exactly two odd inputs. This does not guarantee a predecessor smaller than the target.

## Which clock is being measured?

Use the shortcut $T(2n)=n$, $T(2n+1)=3n+2$. A path of time $t$ and depth $d$ takes $t$ shortcuts with $d$ odd inputs, excluding the endpoint. All indices, positions and precisions are nonnegative integers. A unit is an integer prime to three. Define $C(a,d)$ for $d>0$ as the least $t$ for which the sums

$$
 B(s)=\sum_{i=1}^d 3^{d-i}2^{s_i},\qquad
 0\le s_1<\cdots<s_d<t
$$

represent every unit modulo $3^{a+d}$. Write $\operatorname{Cover}(a,d,t)$ for this property. Increasing $t$ preserves coverage.

Fix a ternary residue $b$ modulo $3^a$. A positive target $v$ has a path of time $t$ and depth $d$ from a start in class $b$ exactly when some such $B$ satisfies

$$
 3^d b+B\equiv 2^t v\pmod{3^{a+d}}.
$$

The forward implication follows by expanding the path. For the converse, remove the last occupied position $k$ and put $s=t-k-1$. The congruence forces $3z+1=2^{s+1}v$ with $z$ a positive odd integer. This gives the last $s+1$ steps. Cancel $3$ in the remaining congruence and continue inductively. At depth zero start with $2^t v$. No lower size bound on $v$ other than positivity is needed.

Since $d>0$, the residues of $2^t v-3^d b$ run through all units as $v$ does. Hence the same clock works for **every single choice** of $b$. The restriction to a fixed binary block is equivalent. If $0\le c<2^r$ has $a$ odd inputs in the first $r$ steps, then every positive unit target is reachable from a start congruent to $c\bmod 2^r$, in time $r+t$ at depth $a+d$, exactly when $t\ge C(a,d)$. Indeed the states after the first $r$ steps are precisely $T^r(c)+3^a z$ for $z\ge0$, and $T^r(c)<3^a$.

[Position sums and path realization](../../ConjectureLab/CollatzPositionSums.lean) · [Equivalent covers](../../ConjectureLab/CollatzPositionCover.lean)

## Bounds independent of the endpoint

Let $W_d=C(0,d)$ be the [worst inverse time](frontier.md). Counting the available sets of positions gives

$$
 \binom{C(a,d)}d\ge 2\cdot3^{a+d-1}.
$$

Also $W_d\le C(a,d)$ and $W_{a+d}\le a+C(a,d)$, the latter by starting with the all-odd block $2^a-1$. For $1\le j\le d$,

$$
 C(a,d)\le W_d+C(a,j)-j.
$$

Take an unrestricted path of time $W_d$ to the target and remove the part through the first $j$ odd inputs. The new source is a unit and at least $j$ steps have been removed. Add initial halvings to make the remaining time exactly $W_d-j$, preserving the unit condition. Attach a path from the prescribed ternary class at depth $j$.

With one additional odd position the [exact clock](binary-ends.md) is $C(a,1)=2\cdot3^a$. With two, for any $h\ge0$ such that $a+2\le 3(h+1)$, the bound is

$$
 C(a,2)\le 19\cdot9^{h+1}.
$$

Choosing $h+1=\lceil(a+2)/3\rceil$ gives the exponent $2/3$ in the opening statement. Counting gives only an exponent $1/2$ as a lower bound. The argument keeps the number of odd inputs fixed at two. Allowing that number to grow leads to a different optimization problem.

[Clock inequalities](../../ConjectureLab/CollatzPositionClock.lean) · [Finite test and counting](../../ConjectureLab/CollatzPositionCount.lean)

## Lifting two positions

Put $M=3^{h+1}$ and $P=2\cdot3^h$. The order of two modulo $M$ is $P$, and $2^P=1+Mc$ with $3\nmid c$ by the order at the next precision. Given a unit $w$, choose $0\le b<P$ with $5\cdot2^b\equiv w\bmod M$. Look for

$$
 i=b+Px,\qquad j=b+Py+1,\qquad 0\le x\le y<27M .
$$

These inequalities imply $i<j<19M^2$. Write $L=3x+2y$ and $Q=3x^2+2y^2$. The binomial theorem gives

$$
 2(3\cdot2^i+2^j)
 \equiv 2^b\big(10+Mc(2L+Mc(Q-L))\big)\pmod{M^3}.
$$

After removing $2^b$ and the constant, division by $Mc$ leaves a prescribed value $z$ of $2L+Mc(Q-L)$ modulo $M^2$. Here division by $M$ uses the initial choice of $b$, and all other factors are units.

Choose $u=M+1$ if $3\mid z$, otherwise $u=M$. Solve $6u+4v\equiv z\bmod M$ with $0\le v<M$. Thus $u-v$ is a unit. For $0\le I<9$ and $0\le J<M$ put

$$
 x=u+6J,\qquad y=v+M(18+I)-9J.
$$

These satisfy the ordering and size bounds. The change in $L$ is $2M(18+I)$. Modulo $M$ the change in $Q$ is $36(u-v)J+270J^2$. Hence, after the low block is fixed, the change in the high block is

$$
 4(18+I)+9\big(4c(u-v)J+30cJ^2\big)\pmod M .
$$

Use $I$ to fix the residue modulo nine and $J$ to fill the rest. The polynomial $AJ+BJ^2$ permutes residues modulo every power of three when $3\nmid A$ and $3\mid B$. Its difference at two arguments factors as their difference times a unit. This proves coverage modulo $M^3$ and hence at the requested precision.

[Lifting lemmas](../../ConjectureLab/CollatzTernaryLift.lean) · [Shifts](../../ConjectureLab/CollatzTwoShifts.lean) · [Two powers](../../ConjectureLab/CollatzTwoPowers.lean)

## Exact example at six ternary digits

Here $C(6,1)=1458$ and **$C(6,2)=199$**. For the latter, represent the units modulo $6561$ as $997\cdot2^e$ with $1\le e\le4374$. Given a gap $k=j-i$ in $[1,t)$, compute $s_k$ with $3+2^k\equiv997\cdot2^{s_k}\pmod{6561}$. The represented exponents run over the interval $[s_k,s_k+t-k)$ on this circle.

* At $t=198$, each of the 197 gaps has a certificate $s_k>0$ with $s_k+198-k\le4374$. No interval contains exponent zero modulo 4374, so the unit 997 is missing.
* At $t=199$, a chain of just 37 intervals covers $[1,4375)$. In particular $3\cdot2^{177}+2^{198}\equiv997\pmod{6561}$.

The Lean kernel checks the certificate entries and interval inequalities. It does not have to search for trajectories.

[Interval verifier](../../ConjectureLab/CollatzPositionIntervals.lean) · [Certificates](../../ConjectureLab/CollatzPositionExample.lean)
