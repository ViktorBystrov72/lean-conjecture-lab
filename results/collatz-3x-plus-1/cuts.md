# Minimum rise rates and a gap for closed walks

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Use the shortcut $T(2x)=x$, $T(2x+1)=3x+2$. In the [optional deletion graph](choices.md) $R$, one may always take $D(x)=\lfloor x/2\rfloor$ instead. In $R^+$ one may also take $E(x)=\lfloor x/3\rfloor$. Count a binary move whenever the walk uses $D$ or the odd branch of $T$. Write $t$ for their total number, $d$ for the number of odd rises and $b$ for the number of $E$ moves. The **net rise rate** is $(d-b)/t$ when $t>0$.

For any positive integer $m$, suppose some infinite $R^+$ path stays at least $m$. Then a finite $R$ circuit staying at least $m$ attains the minimum net rise rate over all closed $R^+$ walks with $t>0$ staying at least $m$. A deterministic rule on a finite set realizes this minimum. Its least period $p$ and rise count $u$ are coprime.

| Lower bound on vertices | Minimum |
| --- | --- |
| $3\le m\le47$ | $17/27$ |
| $m\ge48$, if feasible | strictly between $63/100$ and $\log_3 2$ |

There is also a **gap for all closed walks**. For $m=3$ and $t>0$ either the rate is $17/27$ or it exceeds $63/100$. The union of the vertices of all walks in the first case has exactly 81 members. Every one reaches 1 under ordinary Collatz. In the second case every vertex is at least 512.

These are necessary conditions on a possible counterexample. It remains open whether there is any circuit of the second kind. A circuit using an odd deletion need not be an ordinary Collatz cycle.

## Finding the reference circuit

Call $x$ live at floor $m$ if it belongs to a set of integers at least $m$ in which every point has an $R^+$ successor. Any infinite path above the floor, including a repeated nonempty closed walk, witnesses liveness. Write $A$ for the set of live vertices. It is closed under taking children in either digit tree. If $D(x)$ or $E(x)$ is in $A$, then $x$ can start by moving there.

Suppose $A$ is nonempty. The [smooth prefix lemma](choices.md#proof) implies that $A$ contains all sufficiently large integers. The ternary boundary

$$
L=\{x\in A:E(x)\notin A\}
$$

is finite and contains the least element of $A$. At a vertex in $L$, take $D$ whenever $D(x)\in A$. This stays in $L$ since $E$ commutes with $D$. Otherwise the only live move is a rise from an odd $x$, and $E(T(x))=D(x)\notin A$. Thus the rule preserves $L$. Iterating on this finite set yields a circuit $X_0,\ldots,X_p=X_0$ with least period $p$. Denote its first $q$ rise count by $u_q$, and set $u=u_p$.

This argument works for any nonempty set $A$ of positive integers closed under both kinds of children and with a successor in $A$ at every vertex.

[Boundary](../../ConjectureLab/CollatzCutBoundary.lean) · [Circuit](../../ConjectureLab/CollatzCutCircuit.lean) · [Live vertices](../../ConjectureLab/CollatzCutFloor.lean) · [Closed walks](../../ConjectureLab/CollatzCutLoops.lean)

## An integer potential

Set $H=\max_{i<p}X_i$. For $z=X_i$ define

$$
s_z(x)=\min\{k\ge0:3^H(x+1)\le3^k(z+1)\},\qquad
P(x)=\sum_{i<p}s_{X_i}(x).
$$

We have $z+1\le3^H$. The function $P$ is nondecreasing and $P(3x+2)=P(x)+p$.

For $x\in A$, $z\in L$ and $i,j\ge0$, rounding obeys

$$
3^i x <3^j(z+1)\quad\Longrightarrow\quad
3^i(x+1)\le3^j(z+1).
$$

For $i\le j$ this follows from integrality. For $i>j$ a failure would give $\lfloor z/3^{i-j}\rfloor=x$, so $E(z)$ would belong to $A$.

A binary move $x\to y$ with rise indicator $r$ satisfies
$2y<3^r(x+1)\le2(y+1)$. Compare with the reference move $X_i\to X_{i+1}$ with indicator $r_i$. Combining the strict lower comparison at $y$ and the weak upper one at $X_{i+1}$, then rounding at the latter, gives

$$
s_{X_{i+1}}(y)+r_i\le s_{X_i}(x)+r.
$$

A ternary deletion gives $s_{X_i}(E(x))+1\le s_{X_i}(x)$ by the same rounding rule. All destinations here must belong to $A$. Summing around the reference circuit and then along the given path from $x$ to $y$ yields

$$
P(y)+tu+pb\le P(x)+pd.
\tag{1}
$$

For $y\ge x$, this proves $tu\le p(d-b)$ provided the path lies in $A$. It suffices that all its vertices are at least $m$ and that the endpoint is live. Every earlier vertex then has a live continuation by following the path. This condition holds automatically for a nonempty closed walk. The reference circuit attains equality, hence the minimum cannot decrease as the floor increases.

[Order and rounding](../../ConjectureLab/CollatzCutOrder.lean) · [Scales](../../ConjectureLab/CollatzCutScale.lean) · [Potential](../../ConjectureLab/CollatzCutPotential.lean) · [Path inequality](../../ConjectureLab/CollatzCutPaths.lean)

The endpoint condition matters for open paths. For example

$$
9\to14\to7\to11\to17\to26\to13\to20\to10
$$

stays above 2 and ends higher than it starts, yet its rate is $5/8<17/27$. Its endpoint is not live at floor 3.

### Why the fraction is reduced

On the reference circuit the sum of the nonnegative losses in (1) vanishes, so $P(X_q)+qu=P(X_0)+pu_q$ for every prefix. The summand at a reference vertex $z$ strictly increases just after each scaled endpoint $3^j(z+1)$ in the coordinate $x+1$. Thus comparing two such endpoints is equivalent to comparing the corresponding values of $P$ translated by $pj$.

If $qu=pc$ for $0<q<p$ and an integer $c$, then $3^{u_q}(X_0+1)=3^c(X_q+1)$. Distinct boundary cells cannot share a scaled endpoint. The smaller would be a proper ternary prefix of the larger. This forces $X_q=X_0$, contradicting the least period. Hence $\gcd(p,u)=1$. All least periods and rise counts obtained by this rule in the same $A$ agree.

[Phase comparison and coprimality](../../ConjectureLab/CollatzCutPhases.lean)

## The finite certificates and their scope

A mask starts with the integers below a floor marked. To add $x$, verify that every possible successor is already marked. A live vertex can never be marked. The [exclusion certificate](../../ConjectureLab/CollatzCutExclusion.lean) at floor 48 marks every integer below 512.

At floor 3 another mask and a [table of 81 labels](../../ConjectureLab/CollatzCutLabels.lean) cover all integers below 48. From a table entry, every move to a live vertex stays in the table. Its label changes by $+10$ on a rise, $-17$ on a binary deletion and $-27$ on a ternary deletion. The table checks that each entry is at 1 or 2 after 72 true shortcut steps.

A closed walk with $t>0$ staying at least 3 and passing through a table entry therefore satisfies $27d=17t+27b$. A [single tour](../../ConjectureLab/CollatzCutTour.lean) visits every entry, so each really occurs. Any other closed walk with $t>0$ and vertices at least 3 avoids the table entirely, hence stays at least 48. Repeating the walk shows that all its vertices are live at floor 48 and therefore at least 512.

For any closed walk of positive integers at least $M>0$ with $t>0$,

$$
(6M)^t3^b\le 3^d(3M+1)^t,\qquad 3^d<2^t3^b.
\tag{2}
$$

The first inequality bounds the extra factor on a rise by $(3M+1)/(3M)$, with the same allowance on a binary deletion. The second follows by multiplying the lower bounds on the next $x+1$ along the walk. Equality is impossible by parity. At $M=512$ the comparison $3^{63}1537^{100}<3072^{100}$ gives $63t+100b<100d$.

For feasibility up through floor 47 follow the shortcut from 47 for 24 steps to 377, then take $377\to188\to94\to47$ by binary deletions. This gives 17 rises. Together with coprimality it determines the counts for the minimizing rule throughout $3\le m\le47$.

[Rate bounds](../../ConjectureLab/CollatzCutSpeed.lean) · [Gap](../../ConjectureLab/CollatzCutGap.lean) · [Exact minimum](../../ConjectureLab/CollatzCutPlateau.lean)

## Consequences for ordinary orbits

A positive orbit missing 1 stays above 2 in shortcut time. No vertex can belong to the table, so the orbit witnesses liveness at floor 48. In particular, ruling out all $R$ circuits staying at least 512 would prove the conjecture.

An escaping orbit would witness feasibility at **every** floor. For nonnegative integers $a,c$ with $3^a<2^c$, every feasible $m\ge 3^a2^c$ has $ap<cu$ by (2). Indeed $s(s+1)^c\le(s+2^c-1)s^c$ for $s\ge1$ by induction, giving $3^a(3m+1)^c<(6m)^c$. Also $m\ge4^B$ forces $p>B$, since otherwise the same bound with $(a,c)=(u,p)$ would give $up<pu$. Consequently the minimum rates would approach $\log_3 2$ from below, with unbounded periods. The construction does not identify the minimizing circuits with the escaping trajectory.

[Increasing floors](../../ConjectureLab/CollatzCutLimit.lean) · [Ordinary orbits](../../ConjectureLab/CollatzCutOrbits.lean)
