# Prescribing the first and last binary digits

13 December 2026 · [Saving test](savings.md) · [Lean audit](Audit.lean)

Fix a positive leading block $m$ and a low block $0\le c<2^r$. Write

$$
 A(m,r,c)=\{y>0:y\bmod 2^r=c,\ \lfloor y/2^\ell\rfloor=m
                         \text{ for some }\ell\ge0\}.
$$

The blocks may overlap. The shortcut is $T(2n)=n$, $T(2n+1)=3n+2$, and $a_t(n)$ is the number of odd inputs in the first $t$ steps. A unit here means a positive integer prime to three.

**Two different uniformities hold.**

* There is a time $T_0$ depending only on the blocks such that at **every** $t\ge T_0$, **every** unit $v$ is $T^t(y)$ for some $y\in A(m,r,c)$.
* For **each fixed** unit $v$ there are integers $L,d$ such that at **every** $\ell\ge L$ some $y\in A(m,r,c)$ with $\lfloor y/2^\ell\rfloor=m$ reaches $v$ with exactly $d$ odd inputs. The time may vary with $\ell$.

The following proof uses the classical order of 2 modulo powers of 3. For related work on reaching arithmetic progressions see [Monks, Monks, Monks and Monks](https://arxiv.org/abs/1204.3904). For routes to prescribed ternary residues using many odd inputs see [Weaver, Theorem D](https://rstation.ai/problems/collatz/papers/37). We give an exact threshold for the case of just **one** additional odd input.

## One extra odd input

Set $a=a_r(c)$, $b=T^r(c)$ and $P=2\cdot3^a$. For nonnegative $s$,

$$
 \left(\forall v,\ 3\nmid v\ \Longrightarrow\
 \exists y\equiv c\pmod{2^r},\ T^{r+s}(y)=v,\ a_{r+s}(y)=a+1\right)
 \quad\Longleftrightarrow\quad s\ge P .
$$

Indeed the state $z$ after the low block must satisfy $z\equiv b\pmod{3^a}$. Conversely every nonnegative $z$ with this property occurs, since $0\le b<3^a$ and $T^r(2^r q+c)=3^a q+b$. Placing the last odd input at position $k$ in the remaining $s$ steps, numbered from zero, requires

$$
 3z+2^k=2^s v,\qquad
 2^k\equiv 2^s v-3b\pmod{3^{a+1}},\qquad 0\le k<s .
$$

The right side of the congruence is a unit. If $s\ge P$ there is a solution $k<P$ since the powers of two enumerate the units. Then $z=2^k(2^{s-k}v-1)/3$ has precisely the required path and residue. For $s<P$ choose a unit $v$ with $2^sv\equiv 3b+2^s\pmod{3^{a+1}}$. Any solution would have $P\mid s-k$, impossible for $0\le k<s<P$.

For example $c=5$, $r=3$ gives $a=1$, $b=2$ and threshold $s=6$. The shortcut path $53,80,40,20,10,5,8,4,2,1$ has length 9, two odd inputs and starts with the prescribed low block.

[Path construction](../../ConjectureLab/CollatzResidueBridge.lean) · [Sharp threshold](../../ConjectureLab/CollatzBridgeThreshold.lean)

## Preparing the high digits

The [digit identity](../../ConjectureLab/CollatzArrival.lean) says that $y/2^t$ and $T^t(y)/3^{a_t(y)}$ have the same integer part. We first construct a unit $w$ reaching $v$ in bounded time such that
$\lfloor w/(3^{a+1}2^q)\rfloor=m$ for some $q$.

By [bounded truncation](../../ConjectureLab/CollatzSmoothPrefixes.lean) there are $N,J$ depending only on $m$ such that any integer at least $N$ has quotient $m$ on division by some $2^i3^j$ with $j\le J$. Choose $b_0$ independent of $v$ such that $\lfloor 2^{b_0}v/3^{a+1}\rfloor\ge N$ and apply this fact. Use the [inverse tree](../../ConjectureLab/CollatzInverseLabels.lean) to reach $2^{b_0}v$ from a unit $w$ in $4j$ steps with $j$ odd inputs. The digit identity gives the desired equality with $q=4j+i$. Following the path with $b_0$ halvings takes $w$ to $v$ in $t_0=4j+b_0$ steps.

Now use one extra odd input to reach $w$ from the low block in $r+s$ steps. The starting value has the required high digits at shift $\ell=r+s+q$. The total time is $r+s+t_0$ and the odd count is $a+1+j$. Holding $v$ fixed and varying $s\ge P$ gives every sufficiently large shift. Since $t_0\le4J+b_0$, the same construction works at any prescribed total time at least $r+P+4J+b_0$ for all units.

[Both binary blocks](../../ConjectureLab/CollatzBinaryEnds.lean)

## Consequences for the conjecture

With $P_s$ the [saving test](savings.md), there is an $S>0$ depending only on $m,r,c$ such that for **each** $K\ge S$,

$$
 \text{Collatz holds}
 \quad\Longleftrightarrow\quad
 \forall y\in A(m,r,c),\ \exists s\ge K,\ P_s(y).
$$

If there is a least exception $n$, take a unit $v$ on its path after one odd input. Since $F(n)=2^i v\le(10/3)n$, we have $v\le4n$. Reach $v$ from $y$ in the indicated set at the common time $T_0$, so $y\le2^{T_0+2}n$. This $y$ misses 1. For $s\ge5(T_0+2)$ a success would give another exception $z$ with $2^s z^5<y^5$, forcing $z<n$. Conversely every start reaching 1 eventually passes every test.

There is no fixed upper horizon even with a prescribed leading block. At each $n>0$ and for any finite depth bound $D$, the truth values of (1) in the saving report for **all** $d\le D$ and **all** $k\ge0$ are determined by finitely many low bits. Indeed $K=\max_{d\le D}F^d(n)$ is too large to save at any such depth, as $2^K>K$. Use the period result through $k=K$ and downward closure. At depth zero this is just divisibility. The two-block theorem copies this entire profile to starts with the given head, hitting any given unit, at every sufficiently large length.

For $n=2^{D+1}-1$ the first $D+1$ shortcut inputs are all odd. A saving of one at depth $D$ would give $2^{D+1}\mid F^D(n)$ and hence at most $D$ odd inputs in that time, a contradiction. By persistence the same failure holds at every smaller depth. Copy this profile to starts hitting 1. Taking $D=420H$ gives failures of every $P_s$ for $1\le s\le H$ on starts that do reach 1. The low block here is chosen to encode the profile. It cannot be prescribed independently of those answers.

[Localized criterion](../../ConjectureLab/CollatzLocalSavingTest.lean) · [Finite profiles](../../ConjectureLab/CollatzSavingProfiles.lean)

These equivalences do not supply a successful test for every member of any one fixed pair of blocks. The Collatz conjecture remains open.
