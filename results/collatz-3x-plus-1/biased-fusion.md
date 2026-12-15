# Near-linear synchronization time for a growing Collatz block

15 December 2026 · [Main theorem](../../ConjectureLab/CollatzTiltUniform.lean) · [Exact counts](../../ConjectureLab/CollatzTiltPrescribed.lean) · [Audit](Audit.lean) · [Examples](#reproduction)

**Partial result.** For each integer $q\ge1$ and all sufficiently large $n$, one can synchronize $2^n$ consecutive starts within $n^{1+1/q}$ shortcuts while prescribing any $n$ low bits of the first start. The construction chooses further bits of that start. It leaves open what happens when the entire positive integer is fixed.

## What is synchronized

Write $T(2x)=x$, $T(2x+1)=3x+2$, and let $u_t(x)$ count the odd inputs among the first $t$ shortcuts. A block $x,\ldots,x+D$ succeeds at time $t$ if
$(u_t(x+i),T^t(x+i))$ is constant for $0\le i\le D$. The ordinary time to this common state is $t+u_t(x)$. For positive starts the common state is positive. The bound gives no guarantee that it ever reaches 1.

Write $R(t,x,D)$ for this property, `Fusion.Run t x D` in Lean. A successful interval remains synchronized at every later time. Success also persists throughout the class $x\bmod 2^t$ because adding $2^t z$ to a start adds $3^{u_t(x)}z$ to its final state and preserves its count.

### Quantifiers and bounds

For $q\ge1$, set $A=2^{500}+100q+100$ and $N(q)=A^{A^2}+1$. These constants are very loose. The [uniform theorem](../../ConjectureLab/CollatzTiltUniform.lean) gives, for every $n\ge N(q)$,

$$
\begin{aligned}
 &\exists t,\quad n\le t,\quad t^q\le n^{q+1},\\
 &\quad \forall b\le n,\ \forall r<2^b,\ \exists y<2^t,\quad
 y\equiv r\pmod{2^b},\\
 &\qquad \forall x\equiv y\pmod{2^t},\quad R(t,x,2^n-1).
\end{aligned} \tag{1}
$$

All variables here are nonnegative integers. The horizon $t$ precedes the choice of residue. Each resulting class has arbitrarily large positive representatives.

There is also a [prescribed-count version](../../ConjectureLab/CollatzTiltPrescribed.lean). Given $d$ odd and $w$ even inputs with $n^{q+1}\le\min(d^q,w^q)$, take the same $b,r$ as in (1). There is a class $y\bmod 2^{d+w}$ extending $r$ on which every block of length $2^n$ starting in the class succeeds at time $d+w$ with exactly those counts. The ordinary time is $2d+w$.

Indeed, suppose the common label at $t$ is $(a,v)$. There are $s=d+w-t$ remaining positions. Choose $z$ so that

$$
3^a z+v\equiv 2^{s-(d-a)}(2^{d-a}-1)\pmod{2^s}.
$$

The coefficient $3^a$ is invertible. The next $s$ inputs have $s-(d-a)$ even entries followed by $d-a$ odd entries. Append these digits by replacing the old representative $y$ by $y+2^t z$.

### Consequences and limits

Let $p(D)$ be the [minimum common odd count](coalescence.md) over all successful intervals of length $D+1$, allowing any time. The [bounds in Lean](../../ConjectureLab/CollatzTiltMinimum.lean) give

$$
 n\le p(2^n-1),\qquad p(2^n-1)^q\le n^{q+1}\quad(n\ge N(q)).
$$

Thus $p(2^n-1)=n^{1+o(1)}$. Equivalently the largest attainable length at fixed odd count $d$ is $2^{d^{1+o(1)}}$. For the lower bound on length take $n=\lfloor d^{q/(q+1)}\rfloor$ and $w=d$. The upper bound $2^{d+1}-1$ follows from the count obstruction below.

[Deterministic Pair-Synchronization Horizons, Section 3](https://rstation.ai/problems/collatz/papers/287) derives a lower bound $\exp(c d^{1/8})$ from [Weaver's block estimate](https://rstation.ai/problems/collatz/papers/124). The [uniform sampling bound](synchronization.md) gives $\exp(c'\sqrt d)$. The gain here comes from changing the distribution of the new digits. Under uniform sampling the time scale for a fixed nontrivial success probability is still of order $n^2$. In particular (1) makes no assertion that a positive fraction bounded away from zero succeeds at its deadline.

A least positive counterexample to Collatz would have to be odd. It could never meet its even successor, which reaches a smaller positive integer immediately. Equation (1) supplies extensions of each low prefix where such a meeting occurs. It does not force the remaining bits of a particular integer to realize one of these extensions.

## Necessary budgets

Write $d=u_t(x)$ and $w=t-d$. The [two envelope inequalities](../../ConjectureLab/CollatzTailWidth.lean), applied to the last and first members of a successful block, imply $D+1\le2^w$. In particular $2^n\le D+1$ gives $t\ge w\ge n$. One member is $-1\bmod 2^n$, so the first $n$ inputs of that path are odd and $d\ge n$.

There is a stronger [restriction at each cut](../../ConjectureLab/CollatzTiltNecessary.lean). For $s\le t$ and $0\le i\le D$ put $a=u_s(x+i)$ and $v=T^s(x+i)$. Then

$$
3^a(x+D+1)\le 2^s\left(v+2^{w-(s-a)}\right).
$$

Apply the upper envelope to the suffix of this path and the lower one to the entire last path, then cancel $3^{d-a}$. If $x+i\equiv-1\bmod2^s$, we have $a=s$ and $2^s(v+1)=3^s(x+i+1)$. Hence

$$
 3^s(D-i)+2^s\le 2^s\,2^w. \tag{2}
$$

For every $2^s\le D+1$ such an $i$ occurs before $2^s$. Replacing $i$ by $2^s-1$ in (2) gives a bound independent of $x$. Taking $s=n-1$ for $n\ge1$ gives the [necessary conditions](../../ConjectureLab/CollatzTiltLower.lean)

$$
 2^n\le D+1\quad\Longrightarrow\quad d\ge n,\qquad 2^w>3^{n-1}.
$$

## Choosing the first digits

A row $P=(a,v)$ represents a count and a state. Appending $h$ more digits, with value $z<2^h$, changes it to

$$
 B_h(z,P)=\big(a+u_h(3^a z+v),T^h(3^a z+v)\big).
$$

Applying $B_s(r,\cdot)$ and then $B_h(z,\cdot)$ amounts to [appending $2^s z+r$](../../ConjectureLab/CollatzSyncNode.lean) in one operation. If two rows are equal they stay equal. The construction therefore keeps just the distinct rows.

For $n>0$, $b\le n$ and $D+1\le2^n$, [choose an extension](../../ConjectureLab/CollatzTiltInitial.lean) $x<2^{200n}$ of the prescribed $b$ bits with
$u_{200n}(x+i)\le122n$ for every $i\le D$. The [exceptional fraction](../../ConjectureLab/CollatzSyncExponential.lean) in the prescribed class is at most $2^{-2n}$. This step uses $2^b(D+1)\le 2^{2n}$.

Each path then has [more than $2n$ visits](../../ConjectureLab/CollatzSyncVisits.lean) at times $s<200n$ to states of the form

$$
 \left\lfloor 3^k x/2^s\right\rfloor+c,\qquad k=u_s(x+i),\qquad 0\le c\le128.
$$

At one such time, the pair $(k,c)$ fixes the final row at $200n$. There are at most $129\cdot200n$ possible pairs per time. Count [appearances of distinct final rows](../../ConjectureLab/CollatzTiltVisits.lean) over all these times. Each row appears at least $2n$ times. Consequently the initial set $S$ of final rows satisfies

$$
  |S|\le\frac{129(200n)^2}{2n}=2\,580\,000 n.
$$

This [linear estimate](../../ConjectureLab/CollatzTiltLinear.lean) lets us pay for exceptions one row at a time even though the block may contain $2^n$ starts.

## A common choice of digits

Suppose $S$ consists of $m$ rows with $1\le m\le W^3$ and, for some $A\ge0$ and real $\xi\ge0$,

$$
 A\le a\le A+W,\qquad 0\le v-3^a\xi\le2^W\qquad ((a,v)\in S). \tag{3}
$$

The [initial rows](../../ConjectureLab/CollatzTiltInitial.lean) fit (3) with $A=\xi=0$ and $W\ge2\,580\,000 n$. Introduce one [auxiliary row](../../ConjectureLab/CollatzTiltBand.lean)

$$
 R=\left(A+300W,\left\lceil3^{A+300W}\xi\right\rceil\right).
$$

At each step the current reference $(b,y)$ receives the input $3^b i+y$ for a new digit $i\in\{0,1\}$. Exactly one digit gives an even input. Give that digit probability $(1+\eta)/2$, the other $(1-\eta)/2$, with $0<\eta\le10^{-6}$. Update the reference and every row by $B_1(i,\cdot)$. The reference alone determines this [finite distribution](../../ConjectureLab/CollatzTiltDigits.lean). All expectations below concern the same digits for all rows.

### Why a single pair meets

Compare one row with the reference. Let $I$ indicate that their labels differ and let $H$ indicate that their counts agree but their states differ. Sort the two rows temporarily by count as $(a,x),(a+g,y)$. A step is active if the inputs have opposite parities. Put

$$
 E=(99/100)^g\sqrt{|y/3^g-x|},\qquad
 c=\min\{\nu_2(3^g-1),\nu_2(y-3^g x)\}\quad(g>0).
$$

Use $\nu_2(0)=\infty$ and set $c=0$ at $g=0$. The initial gap is between $299W$ and $300W$. The common origin cancels in $y/3^g-x$, so (3) gives $E_0\le1$.

We first bound $\sum_{i<h}\mathbb E H_i$ independently of the horizon. Write $\Sigma f=\sum_{i<h}\mathbb E f_i$. The following bounds come from summing one-step inequalities.

* For $G=(199/200)^g$ and $M=G\mathbf 1_{\rm active}$, the [conditional next mean](../../ConjectureLab/CollatzTiltActivity.lean) of $G$ is at least $G+M/100000-2H$. At a positive active gap the two outcomes are $g-1,g+1$ and each probability is at least $(1-10^{-6})/2$. Thus $\Sigma M\le200000(1+\Sigma H)$.
* At an inactive positive gap, $c$ [drops in expectation](../../ConjectureLab/CollatzTiltWaiting.lean) by at least $1/4$. Both children keep at most $c$ matching digits and at least one loses a digit. Summing the inequality for $(99/100)^g c$ gives [$\Sigma((99/100)^g I)\le4\cdot10^8(1+\Sigma H)$](../../ConjectureLab/CollatzTiltCharges.lean).
* The [energy estimate](../../ConjectureLab/CollatzTiltEnergy.lean) is $99\,\mathbb E[E_{\rm next}]\le98E+101(99/100)^g I$ conditionally. Hence $\Sigma E\le5\cdot10^{10}(1+\Sigma H)$.

When $H=1$ and $|x-y|>2^{74}$, we have $E\ge10^{11}$. All other occurrences of $H=1$ admit a choice of the next 225 digits forcing equality. Its probability is at least $4^{-225}$. Summing the drops in survival over these [overlapping windows](../../ConjectureLab/CollatzTiltRescue.lean) bounds their expected count by $225\cdot4^{225}$. Absorbing the far cases yields

$$
 \Sigma H\le 2^{460}. \tag{4}
$$

Return to the original order. Write $\rho=1+\eta$ and $F=\rho^{a_R-a_P}$ for the ratio using the reference and the other count. At an active step $F$ is divided by $\rho$ with probability $(1+\eta)/2$ and multiplied by $\rho$ otherwise. Its [next mean](../../ConjectureLab/CollatzTiltRatio.lean) is $(1-\eta^2/2)F$.

Take $J$ such that $g_0+h<2^{J-2}$, so $c\le J$ along the path. Put $\lambda=\eta^2/(16J)$. The two quantities

$$
 V=F(I+\lambda c),\qquad Z=\max(1-F^3,0)
$$

satisfy $I\le V+Z$. On inactive steps with unequal counts the decrease in $c$ supplies the contraction. When the other count is higher, the inequality $(1-\eta)\rho^3\ge1+\eta$ controls the expectation of $Z$. Together the [drift](../../ConjectureLab/CollatzTiltDrift.lean) and [crossing estimates](../../ConjectureLab/CollatzTiltCrossing.lean) give

$$
 \mathbb E[V_{\rm next}]\le(1-\lambda/8)V+\lambda H,\qquad
 \mathbb E[Z_{\rm next}]\le Z+3\eta H
$$

conditionally on the current pair. Since $Z_0=0$ and $V_0\le2F_0$, [iteration](../../ConjectureLab/CollatzTiltHorizon.lean) with (4) gives

$$
 \mathbb E I_h\le 2(1-\lambda/8)^h F_0+(\lambda+3\eta)2^{460}. \tag{5}
$$

### Keeping the whole set in a band

Choose integers $J,U,W$ satisfying

$$
 2^{500}\le J\le U,\qquad U^{10}\le W,\qquad 300W+h<2^{J-2},
$$

where $B=WJ^2$, $h=BU^4$, $\eta=U^{-4}$ and the new width is $W'=WJ^3$. Now $F_0\le\exp(300W\eta)$ and $h\lambda/8=W\eta J/128$. The [first term of (5)](../../ConjectureLab/CollatzTiltDiscount.lean) is at most $2\exp(-W\eta)$, and the [sum of the terms](../../ConjectureLab/CollatzTiltSurvival.lean) is at most $1/(16U)$.

For each row let $v$ count either odd or even inputs in the next $h$ steps. The probability of the chosen parity at each step is at most $(1+\eta)/2$. An [exponential moment](../../ConjectureLab/CollatzTiltMoment.lean) and [Markov's inequality](../../ConjectureLab/CollatzTiltChernoff.lean) give

$$
 \mathbb E\rho^{2v}\le(\rho(1+2\eta^2))^h,\qquad
 \Pr(2v\ge h+8B)\le\exp(2h\eta^2-4B\eta)\le\frac1{512W^3}.
$$

Here $\log\rho\ge\eta/2$. For the [polynomial comparison](../../ConjectureLab/CollatzTiltSmall.lean), $W\ge2^{40}$ and $(W\eta)^2\ge W$ imply $\exp(W\eta)\ge512W^3$ by taking the eighth power of $\exp(W\eta/8)\ge W\eta/8$.

For the integer $z$ encoded by the $h$ appended digits, update the origin to $(\xi+z)/2^h$. In one step the [residual](../../ConjectureLab/CollatzTiltResidual.lean) $e=v_0-3^a\xi$ of a row $(a,v_0)$ with input parity $p$ becomes $(3^p e+p)/2$. It stays nonnegative. The [conditional estimate](../../ConjectureLab/CollatzTiltRoot.lean)
$\mathbb E\sqrt{e_{\rm next}}\le(99/100)\sqrt e+1$
bounds $\mathbb E\sqrt{e_h}$ by $\sqrt{2^W}+100$. Since $W'\ge6W$, the [probability of $e_h>2^{W'}$](../../ConjectureLab/CollatzTiltOverflow.lean) is also at most $1/(512W^3)$.

Outside these three exceptional events the new count lies between $A+\max(0,\lfloor h/2\rfloor-4B)$ and that value plus $W'$. Thus the probability of missing the [new band](../../ConjectureLab/CollatzTiltBandRisk.lean) is at most $3/(512W^3)$ per row.

### Reducing the number of rows

Charge $U$ for each row still different from the reference at time $h$, and $m$ for each row outside the new band. The expected total is bounded by

$$
 m\left(\frac1{16}+\frac{3m}{512W^3}\right)<m.
$$

[Some $z<2^h$](../../ConjectureLab/CollatzTiltSelect.lean) therefore has total charge below $m$. All rows lie in the new band. Rows matching the reference account for at most one image even if the reference was absent from the original set. The new number $m'$ of distinct rows satisfies

$$
 U(m'-1)\le m-1.
$$

This [counting step](../../ConjectureLab/CollatzTiltCompression.lean) uses no independence. It explains why we estimate the number of unmatched rows. One round need only shrink that number.

## Choosing the scales

For $j\ge2^{500}$ with $j^{10j}\le n\le j^{j^2}$ take

$$
 J=j^4,\qquad U=j^j,\qquad W_0=jn,\qquad k=j+1.
$$

The initial set has at most $W_0\le U^k$ rows, so [iteration](../../ConjectureLab/CollatzTiltIteration.lean) leaves just one after $k$ rounds. The largest width, including the final one, is $n j^{12j+13}$. A round at that width would cost $n j^{16j+21}$ steps. The [total time](../../ConjectureLab/CollatzTiltSchedule.lean), including the first $200n$ digits, and each $300W+h$ are at most $t=n j^{17j}$. We have [$t<2^{J-2}$](../../ConjectureLab/CollatzTiltRange.lean), since $j\le2^j$ and $j(j^2+17j)+2<j^4$. A block that meets earlier still succeeds at $t$.

For $n\ge N(q)$ choose the [least $j$](../../ConjectureLab/CollatzTiltPowers.lean) with $n\le j^{j^2}$. Then $j>A$ and

$$
 j^{17jq}\le(j-1)^{(j-1)^2}<n.
$$

The first inequality uses $j\le(j-1)^2$ and $34jq\le(j-1)^2$. Hence $j^{10j}\le n$ and $t^q\le n^{q+1}$, proving (1).

## Reproduction

Run these commands in the result directory with Python 3.10 or later.

```sh
python3 -B verify_tilt.py --lower 1 2 4 8 16 64 1024 1048576
python3 -B verify_tilt.py --extend 98 5 8 10 15
python3 -B verify_tilt.py --extend 1680 8 16 23 33
python3 -B verify_tilt.py --law 0 4 12 2 0
python3 -B verify_tilt.py --law 0 4 12 2 0 --bias 1/1000000
python3 -B -m unittest test_tilt
```

The [script](verify_tilt.py) evaluates (2) and extends small known blocks by modular inversion. In each row of the table all $L$ starts beginning at $y+2^{d+w}z$ have the displayed label with $3^d z$ added to its second coordinate, for every $z\ge0$.

| Seed | $L$ | Seed time | $d$ | $w$ | $y$ | Label at $d+w$ for $z=0$ |
|---:|---:|---:|---:|---:|---:|---:|
| 98 | 5 | 8 | 10 | 15 | 22359906 | $(10,39365)$ |
| 1680 | 8 | 16 | 23 | 33 | 52189861594334864 | $(23,68186006063)$ |

The small distribution experiment uses the four rows $(0,i)$ for $0\le i<4$ and the reference $(2,0)$ for 12 steps. With fair digits, the expected number of unmatched rows is $2007/512$, and the probability of a single image is $57/2048$. Both decrease at $\eta=10^{-6}$. Thus fewer expected misses can coexist with a lower probability of finishing in one round. The [tests](test_tilt.py) compare exact rational masses with a separate recursion over individual digits. This experiment illustrates the law on a small set. The reference and parameters here fall outside the large-scale reduction step.

To check the formal arguments from the repository root, run

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab
```
