# Timed ternary visits on a record circuit

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Let $T(2z)=z$ and $T(2z+1)=3z+2$. In the [binary graph](choices.md) we can also choose $\lfloor x/2\rfloor$ at an odd input. A circuit is a closed walk in this graph. Its parameters are the number $p$ of steps and the number $u$ of odd rises. Write

$$
\delta(p,u)=p\log 2-u\log 3.
$$

We consider **records** with $p>27$. This means $\delta(p,u)>0$ is strictly smaller than every positive $\delta(q,v)$ with $0<q<p$ and $v\ge0$, for integer lengths and counts. A **sharp record** also satisfies $2\delta(p,u)<\delta(q,v)$ for all these competitors. [Arbitrarily large sharp records exist](separation.md#a-uniform-margin).

At each of the $p$ inputs write its [marked ternary prefix](tally.md) in decimal, or zero if there is none. This gives a timetable of length $p$. We specify below where to start reading a circuit.

**At each fixed sharp record, at most 2304 timetables are possible, independently of the period.** There is an explicit decoder using integer arithmetic and rational comparisons. Its inputs are $p,u$, one index in a set of nine, and eight bits. The exact rank permutation and clock below hold at all records with $p>27$.

This bounds the possible **positions and labels of visits**. It leaves the intervening parities and the heights of the vertices undetermined. It gives no bound of 2304 on the number of integer paths. Whether any such circuit exists remains open.

## The right endpoint

Every circuit as above stays at least 512. Indeed, [simplicity at a record](markers.md#records-and-simplicity) excludes the closed set $\{0,1,2\}$, and the [gap theorem](cuts.md) then applies. The exceptional ratio $17/27$ is impossible because $\delta(p,u)$ would exceed $\delta(27,17)$.

Use the [nine intervals, factors and indices](rotation.md#gluing-the-intervals) $q_c,i_c$ in the order

$$
243,\ 183,\ 207,\ 351,\ 891,\ 669,\ 335,\ 189,\ 95.
$$

Set $R=2^{27}/3^{17}$, $Q=3^{12}/2^{19}$, $L=\log R$ and $\alpha=\log Q/L$. At a visit $x$ with $x/3^a\in[c,c+1)$ define the phase

$$
\theta(x)=\log_R\left(q_c\frac{x+1}{3^a}\right)\in(0,1].
$$

Using $x+1$ puts the phase in a right-closed interval. It makes the accumulated error nonnegative even when dropping an odd binary digit. For a segment from $x$ to $y$ with $t$ steps and $d$ rises the error is

$$
G=\log_R\frac{2^t(y+1)}{3^d(x+1)}\ge0.
$$

For two marked endpoints, let $h$ count visits among the inputs, including $x$ and excluding $y$. If the two words are $c,c'$, then there is a nonnegative integer $b$ such that

$$
t+i_c=19h+27b+i_{c'},\qquad
b+\theta(y)=h\alpha+\theta(x)+G. \tag{1}
$$

For details take the [potential](tally.md#exact-count) $P$ of the 27-step reference circuit with $P_0=P(47)$. At a visit the reference phase $p_c$ satisfies $P(x)=P_0+p_c+27a+1$. Direct checks on the nine symbols give

$$
19p_c\equiv i_c\pmod{27},\qquad q_c^{27}3^{p_c+95}R^4=R^{i_c}.
$$

Use $P(y)+17t+h=P(x)+27d$ for integrality in the first equation. For the second, subtract the identities

$$
(27\theta(x)+4-i_c)L+(P(x)+94)\log3=27\log(x+1)+P_0\log3
$$

at the two endpoints and use $(19+27\alpha)L=\log3$. The phase range forces $b>-1$. These steps use the potential formula valid from 297 upwards.

[Circuits](../../ConjectureLab/CollatzWheelCircuits.lean) · [Coordinates](../../ConjectureLab/CollatzWheelCoordinates.lean) · [Arc formula](../../ConjectureLab/CollatzWheelArcs.lean)

## The rank permutation and the clock

Let $n=27u-17p$ and $w=12p-19u$. By the visit count $n$ is the number of visits per lap. We have

$$
p=19n+27w,\qquad u=12n+17w,\qquad
D=w-n\alpha=\delta(p,u)/L\in(0,1).
$$

The inequality $0<\delta(p,u)<L$ and $pL=n\log3+27\delta(p,u)$ imply $n>0$. Thus $0<w\le n$. If $0<h<n$ and $0\le b\le w$, a positive $b-h\alpha$ is strictly larger than $D$. The shorter competing pair is $(19h+27b,12h+17b)$.

Take two different visits on the circuit. On complementary arcs (1) gives counts $b,b'$ summing to $w$ and errors $G,G'$ summing to $D$. In particular $0\le G\le D$. There are two cases.

* If $b<h\alpha$, then $\theta(x)<\theta(y)$ and $nb<hw$.
* If $b>h\alpha$, then $b-h\alpha>D$, hence $\theta(y)<\theta(x)$ and $nb>hw$.

Equality is impossible by irrationality. Also $h\alpha<b+1$ by (1), while $b-1>h\alpha$ would make $b-1-h\alpha>D$, contradicting (1). Thus $b$ is the floor or ceiling of $h\alpha$. The same record comparison gives $\lfloor h\alpha\rfloor=\lfloor hw/n\rfloor$ for $0\le h<n$. Indeed the first integer above $h\alpha$ for $h>0$ is at most $w$ and must exceed $hw/n$.

Start reading at the **unique visit of least phase**. Write $x_i$ for visit $i$, $t_i$ for its step number, and $c_i$ for its symbol. Here $0\le i\le n$, $t_0=0$, $t_n=p$ and $x_n=x_0$. Every proper prefix takes the lower choice, giving

$$
t_i=19i+27\lfloor iw/n\rfloor+i_{c_i}-i_{c_0}. \tag{2}
$$

This also holds at $i=n$ by the parameter identities. Subtract (2) at two visits and use the two cases above. Their order by phase agrees with the order of

$$
r_i=iw\bmod n,\quad 0\le i<n.
$$

These ranks are distinct, exhaust $0,\ldots,n-1$, and give $\gcd(n,w)=1$. If the entire circuit stays at least 72000, the [18 rows](transitions.md#two-endpoint-tests) apply to consecutive visits. In that case the four wrap transitions have prefix counts $\lfloor iw/n\rfloor$ in this reading, including the closing transition. This last description uses the extra height hypothesis.

[Parameters](../../ConjectureLab/CollatzWheelRecords.lean) · [Comparison](../../ConjectureLab/CollatzWheelOrder.lean) · [Two arcs](../../ConjectureLab/CollatzWheelGrid.lean) · [Starting point](../../ConjectureLab/CollatzWheelStart.lean) · [Clock](../../ConjectureLab/CollatzWheelClock.lean) · [Ranks](../../ConjectureLab/CollatzWheelRanks.lean) · [Wraps](../../ConjectureLab/CollatzWheelTransitions.lean)

## A discrepancy bound for sharp records

Suppose now that the record is sharp. Using the position $i$ with $r_i=n-1$ gives $b=\lfloor iw/n\rfloor+1\le w$ and $nb=iw+1$. Hence

$$
n(b-i\alpha)=1+iD.
$$

The competing pair gives $2D<b-i\alpha$ by sharpness. This works also for $n=1$, with $i=0$ and $b=1$. We obtain $(2n-i)D<1$, so $nD<1$.

For each $i<n$ put $e_i=n\theta(x_i)-r_i$. For $i<j<n$, applying (1) and (2) to that arc gives

$$
e_j-e_i=nG-(j-i)D,\qquad |e_j-e_i|<nD<1.
$$

In particular $-1<e_i<2$, using the ranks zero and $n-1$. Let $C(z)$ count the $n$ phases in $(0,z]$ for $0\le z\le1$. For every $0\le a,b\le 1$,

$$
\left| C(b)-C(a)-n(b-a)\right|<2. \tag{3}
$$

In fact, if $C(b)>0$, the visit of rank $C(b)-1$ gives $C(b)-nb\le1-e_i$. If $C(a)<n$, the visit of rank $C(a)$ gives $C(a)-na>-e_j$. Subtract using the variation bound. A missing upper witness gives $C(b)-nb\le0$ and a missing lower witness gives $C(a)-na\ge0$. The individual bounds on $e_i$ suffice in these cases. Exchange the cuts for the other sign.

[Sharp margin](../../ConjectureLab/CollatzWheelSharp.lean) · [Counting ranks](../../ConjectureLab/CollatzWheelCounts.lean) · [Intervals](../../ConjectureLab/CollatzWheelIntervals.lean)

## Decoding with nine choices and eight bits

Let $s_j=q_c(c+1)$ for the word $c$ at index $0\le j\le8$ in the displayed list. Use $\beta_j=\log_R s_j$ and $C_j=C(\beta_j)$. Since $\beta_8=1$, $C_8=n$.

Choose $m$ minimizing $C_j-n\beta_j$. Supply $m$ and the parities of $C_0,\ldots,C_7$. By (3),

$$
0\le C_j-C_m-n(\beta_j-\beta_m)<2.
$$

The parity of $C_j-C_m$ is known, so this half-open condition admits at most one value. More explicitly, search for $d=n+C_j-C_m$ in $[0,2n]$ of the required parity using only the rational test

$$
\left(Rs_j/s_m\right)^n\le R^d < R^2\left(Rs_j/s_m\right)^n.
$$

If the solutions are $d_j$, recover $C_j=n+d_j-d_8$. For each visit $i$ take the first $j$ with $r_i<C_j$. Its word is $c_i$. Use (2) for the time, filling the remaining steps with zeros. Thus $9\cdot2^8=2304$ input codes suffice. The Lean decoder is total, with defaults for inconsistent data. The proof only needs it to recover every genuine timetable.

For instance, $(p,u)=(65,41)$ gives $(n,w)=(2,1)$. Index 1 with bits $00111111$ decodes to 207 at step 0 and 95 at step 36. There is no such transition in the 18 rows, so that code cannot describe a circuit at height at least 72000. This illustrates the gap between decoding a candidate and realizing a path.

[Thresholds](../../ConjectureLab/CollatzWheelThresholds.lean) · [Input code](../../ConjectureLab/CollatzWheelSignature.lean) · [Rational tests](../../ConjectureLab/CollatzWheelScaleTest.lean) · [Counts](../../ConjectureLab/CollatzWheelOffsets.lean) · [Symbols and times](../../ConjectureLab/CollatzWheelReader.lean) · [Complete decoder and bound](../../ConjectureLab/CollatzWheelSchedules.lean)

## Consequence for escape

For any positive start with an escaping orbit and any prescribed floor, every sufficiently large sharp record forces a [return](markers.md) above that floor on the orbit. Its closed track has one of the decoded timetables after the specified cyclic shift. The part up to the odd departure point consists of actual shortcut steps. The remaining binary deletions can leave the true orbit. The restriction does not establish that any one orbit supplies the required returns or that all fail.

[Application and checked example](../../ConjectureLab/CollatzWheelEscape.lean) · [Which returns are separated?](separation.md)
