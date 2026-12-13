# The first three moments of the largest inverse slope

13 December 2026 · [Lean audit](Audit.lean) · [Reproduction](choices.md#reproduction)

For the shortcut map $T$ write $C_d(y)$ for the least time needed to reach $y$ with exactly $d$ odd inputs, counting from any positive start. Take one full period $U_d=\{0\le y<3^d:3\nmid y\}$, with $d\ge1$. Put

$$
 A_d(y)=3^d/2^{C_d(y)},\quad
 M_p(d)=3^{-d}\sum_{y\in U_d} A_d(y)^p,\quad S_d=M_2(d).
$$

The denominator is the size of the whole period. Multiples of three contribute zero. At every fixed positive integer prime to three, $A_d(y)$ tends to zero by [summability](inverse-mass.md). Over a full period the three moments have different limits.

| Order | Result for every $d\ge1$ |
| --- | --- |
| $1$ | $M_1(d)\le2(99/100)^{2d}$ |
| $3/2$ | $M_{3/2}(d)\le(24/25)^d$ |
| $2$ | $S_1=15/16$, and $S_d$ decreases strictly to a limit $L\ge7/8000$ |
| $3$ | $M_3(d)\ge(7/16000)^3(25/24)^{2d}$ |

The exact decrease records a competition between two predecessors. In particular, at the second moment the contribution from any fixed bounded range $A_d(y)\le B$ goes to zero, since it is at most $\sqrt B\,M_{3/2}(d)$. The remaining large values have vanishing relative frequency by the first moment estimate.

These are statements about the distribution over a full period. They leave open how the [sum of slopes](inverse-mass.md) compares with $y$ as $y$ grows. They neither exclude escape nor rule out additional cycles.

## From time to a moment

Let $N_{d,t}$ count the residues in $U_d$ with $C_d(y)\le t$. These are precisely the different outputs of $T^t$ on $0\le x<2^t$ with $d$ odd inputs. Indeed a cheaper path can be padded at the start by halvings, and [removing high bits](../../ConjectureLab/CollatzArrival.lean) then reduces the output modulo $3^d$. Conversely every such output is in $U_d$. The number of inputs is $\binom td$.

Define $P_d(q)=\sum_{y\in U_d}q^{C_d(y)}$. For $0<q<1$,

$$
 \frac{P_d(q)}{1-q}=\sum_{t\ge0}q^t N_{d,t}
 \le\sum_{t\ge0}q^t\binom td
 =\frac{1}{1-q}\left(\frac q{1-q}\right)^d.
 \tag{1}
$$

At $q=1/4$, $S_d=3^dP_d(q)$. Thus with $w_{d,t}=(3/4)3^d4^{-t}$ we have

$$
 \sum_t w_{d,t}\binom td=1,\qquad \sum_t w_{d,t}N_{d,t}=S_d .
 \tag{2}
$$

[Generating series](../../ConjectureLab/CollatzSlopePascal.lean) · [Block images](../../ConjectureLab/CollatzSlopeBlocks.lean) · [Weighted counts](../../ConjectureLab/CollatzSlopePrices.lean)

## Bounding the loss from repeated outputs

For a start $x$ as above let $e_t(x)=2^t T^t(x)/3^d-x\ge0$. For a fixed output all values $x+e_t(x)$ agree. At most $m$ different starts can have $e_t(x)<m$ there, for each integer $m\ge1$.

Write $B_{d,t}$ for the sum of $\sqrt{e_t(x)}$ over the $\binom td$ starts. The two lifts $x,2^t+x$ have equal offsets through time $t$ and end in opposite parities. One more step preserves the offset on the even extension and adds $2^t/3^{d+1}$ on the odd one. Thus

$$
 B_{d+1,t+1}\le B_{d+1,t}+B_{d,t}+
 \binom td\frac{(99/70)^t}{(71/41)^{d+1}},
$$

since $(99/70)^2\ge2$ and $(71/41)^2\le3$.

Set $E_{d,n}=\sum_{t<n}w_{d,t} B_{d,t}$ and $r=12177/12851$. The weighted sum up to $t<n$ of the last term in the recurrence, using $w_{d,t}$, is at most $(8610/12851)r^d\le13(1-r)r^d$ by the binomial series at $q=99/280$. The recurrence therefore gives

$$
 E_{d+1,n}\le E_{d+1,n+1}
 \le \tfrac14 E_{d+1,n}+\tfrac34(E_{d,n}+13(1-r)r^d).
$$

As $E_{0,n}=0$, induction gives $E_{d,n}\le13(1-r^d)$. This works for every finite $n$. Among the starts for one output at most 400 have offset below 400. Each remaining start contributes at least 20 to $B_{d,t}$. Hence

$$
 20\binom td\le 8000N_{d,t}+B_{d,t}.
$$

Sum with the weights in (2) and let the time cutoff tend to infinity. We obtain $20\le8000 S_d+13$.

[Offsets](../../ConjectureLab/CollatzSlopeOffsets.lean) · [Root recurrence](../../ConjectureLab/CollatzSlopeRoots.lean) · [Weighted bound](../../ConjectureLab/CollatzSlopeCharges.lean) · [Lower bound](../../ConjectureLab/CollatzSlopeLower.lean)

## Exact differences

From the two lifts of a residue $z$ at depth $d$, the even lift leads to $z/2$ modulo $3^d$, the odd lift to $(3z+1)/2$ modulo $3^{d+1}$. Division here is modular. Each map is injective on its input period. The odd child of $z$ coincides with the even child of $3z+1$ at the next depth. Thus, for

$$
 J_d(z)=\max\{C_d(z),C_{d+1}(3z+1)\},
 \quad D_d(q)=\sum_{z\in U_d}q^{J_d(z)},
$$

the exact count is

$$
 N_{d+1,t+1}+\#\{z\in U_d:J_d(z)\le t\}=N_{d+1,t}+N_{d,t}.
$$

Summing as in (1) yields $P_{d+1}(q)=q(P_d(q)-D_d(q))/(1-q)$. In particular,

$$
 S_d-S_{d+1}=3^d D_d(1/4)>0,\qquad
 \sum_{d\ge1}3^d D_d(1/4)=\frac{15}{16}-L .
$$

For example $C_1(1)=2$, $C_1(2)=1$. The two paths $1\to2\to1$ and $3\to5\to8\to4$ give an overlap at $d=1,t=3$, since $T(1)=T(4)=2$.

[Two lifts](../../ConjectureLab/CollatzSlopeChildren.lean) · [Overlaps](../../ConjectureLab/CollatzSlopeOverlap.lean) · [Exact loss](../../ConjectureLab/CollatzSlopeLoss.lean) · [Limit](../../ConjectureLab/CollatzSlopeLimit.lean)

## Smaller and larger powers

At time $t=C_d(y)$ we have $A_d(y)^{3/2}/3^d=\sqrt{3^d/8^t}\le(7/4)^d(99/280)^t$. By (1) this gives $M_{3/2}(d)\le(693/724)^d\le(24/25)^d$.

For $a,c>0$, splitting at $a=c^2$ gives $ca\le c^3+a^{3/2}$ and $a^2\le ca^{3/2}+a^3/c^2$. In the first inequality take $c=(99/100)^d$ and use $24/25<(99/100)^3$. In the second take $c=(7/16000)(25/24)^d$, so $cM_{3/2}(d)\le7/16000$. The other half of the lower bound for $S_d$ forces the stated growth of $M_3(d)$.

[Fractional moment](../../ConjectureLab/CollatzSlopeMoments.lean) · [First moment](../../ConjectureLab/CollatzSlopeMean.lean) · [Third moment](../../ConjectureLab/CollatzSlopeCubic.lean)
