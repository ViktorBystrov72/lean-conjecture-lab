# Reading odd counts and the first arrival from two endpoints

15 December 2026 · [Joint bounds](joint.md) · [Integer checks](verify_rounding.py) · [Lean audit](Audit.lean)

**Partial result.** Let $T(2z)=z$ and $T(2z+1)=3z+2$. For $x>0$ write $v_i=T^i x$ and count the odd inputs $v_0,\ldots,v_{t-1}$ by $u_t$. Define

$$
 I_x(t)=\left\lfloor\log_3\left(\frac{2^t v_t}{x}\right)^2\right\rfloor .
$$

Only the two endpoints and the time enter the reading. The integer $\lfloor(2^t v_t)^2/x^2\rfloor$ is positive. Its leading ternary position, numbered from zero, gives $I_x(t)$. If the $t$ inputs are distinct and greater than 1, then

$$
 (x3^{u_t})^2\le (2^t v_t)^2 < 3(x3^{u_t})^2,\qquad I_x(t)=2u_t. \tag{1}
$$

The endpoint can be 1 or a repeated vertex. Equivalently $u_t$ is the nearest integer to $\log_3(2^t v_t/x)$, with the midpoint excluded. All bounds below have Lean proofs without external delay records. The stronger residue bound $4/3$ discussed in [paper 196](https://rstation.ai/problems/collatz/papers/196) is outside this proof.

[Logarithmic bound](../../ConjectureLab/CollatzRoundBound.lean) · [Integer interval](../../ConjectureLab/CollatzRoundSquare.lean)

## Three outcomes from the parity of the readings

Let $s$ be the first index with $I_x(s)$ odd, if there is one.

| Observation | Conclusion |
|---|---|
| Every reading is even, for **all** $t\ge0$ | The orbit tends to infinity. The converse also holds. |
| $s$ exists and $I_x(s+4)$ is even | The orbit visits 1. |
| $s$ exists and $I_x(s+4)$ is odd | The orbit enters a cycle avoiding 1. Two inputs already coincide before $s$. |

In the middle case let $t$ count the shortcuts up to the **first** visit, $d=u_t$ and $D$ count ordinary steps, including the halving after each odd step separately. Then

$$
 s\in\{t+1,t+3\},\quad v_s=2,\quad
 d=I_x(\max(0,s-3))/2,\quad
 t=\lceil\log_2(x3^d)\rceil,\quad
 D=\lceil\log_2(x6^d)\rceil . \tag{2}
$$

For $x=27$, $I_x(70)=82$ and the first odd reading is at $s=73$. The count $41$ gives $D=111$. For $x=1723519$, $s=352$ and $I_x(349)=414$ give $D=556$. The alternatives for $s$ are bounds. The proof does not assert that both are attained.

These tests still require orbit information. A run of even readings can be arbitrarily long. For instance $2^m$ first reaches 1 at $m$ and has its first odd reading at $m+3$. The readings at $m,m+1,m+2,m+3$ are $0,2,2,5$. We have no uniform bound on $s$ as a function of $x$ and have found no positive counterexample.

### Why four further steps suffice

With natural logarithms put $E_t=\log(2^t v_t/(x3^{u_t}))$. Then $I_x(t)=2u_t+\lfloor 2E_t/\log 3\rfloor$. Each even input adds zero to $E_t$. Each odd input $y$ adds $\log(1+1/(3y))$. On an injective orbit every input exceeds 1, so (1) applies forever. For positive integer orbits, injectivity is [equivalent to escape](../../ConjectureLab/CollatzEscape.lean).

At a first visit to 1 we still have $0\le E_t<\tfrac12\log3$. The next three increments are $g,0,g$ with $g=\log(4/3)$ and $0.287<g<0.288$. Two such positive increments cross $\tfrac12\log3$. At the first crossing, $\tfrac12\log3\le E_s<\tfrac12\log3+g$. Four more shortcuts add $2g$, placing $E_{s+4}$ in $[\log3,\tfrac32\log3)$. The last two inputs before the first visit are even when present, by the forced ending $4,2,1$. Hence the count at $\max(0,s-3)$ is exactly $d$. This proves (2) using the [first-visit clock](residue.md).

On a repeated orbit avoiding 1 the error grows without bound along complete laps. A positive lap includes an odd input. By the finite descent argument below, every input is at least $3145728$. Each increment is at most $1/9437184$. Since

$$
 5183903/9437184 < \tfrac12\log3,
$$

the first crossing satisfies $s>5183903$, and all $5183903$ readings starting at $s$ are odd. If there were no repeated input before $s$, (1) would contradict the odd reading there. The repeated segment yields a positive period, and the orbit never sees 1.

[Reading intervals](../../ConjectureLab/CollatzRoundPhase.lean) · [Long runs](../../ConjectureLab/CollatzRoundPulse.lean) · [Short runs](../../ConjectureLab/CollatzRoundShort.lean) · [Outcome and depth](../../ConjectureLab/CollatzRoundDecoder.lean)

## Two candidate counts from a later visit

Suppose $v_b=1$ and $r=u_b$. Let $j$ be the least nonnegative integer such that

$$
 x3^j4^r\le 2^b4^j .
$$

The [earlier argument](residue.md) gives $b+2d=t+2r$ and $j\le d$. If $j+2\le d$, the test implies $2^t\ge x3^d(4/3)^{d-j}\ge (16/9)x3^d$, contradicting (1) since $3<(16/9)^2$. Thus $d\in\{j,j+1\}$. One comparison at $a=\lceil\log_2(x3^j)\rceil$ decides which. Take $d=j$ exactly when $u_a\le j$.

[One comparison](../../ConjectureLab/CollatzRoundLater.lean)

## One reading for several paths

As in the [joint formula](joint.md), take a finite family of disjoint positive cycles avoiding 1, with $P$ shortcuts and $U$ odd inputs in total across one least period of each. Independently take a finite set $S$ of positive starts prime to three on pairwise disjoint escaping orbits. For arbitrary nonnegative lengths $t_z$,

$$
 P\log2-U\log3+\sum_{z\in S} E_{t_z}(z) \le 0.31122. \tag{3}
$$

We may also include one first visit to 1 with data $(x,t,d)$, including $(1,0,0)$. Set $A=x\prod_{z\in S}z$, $B=\prod_{z\in S}T^{t_z}z$, $L=t+P+\sum_{z\in S}t_z$ and $V=d+U+\sum_{z\in S}u_{t_z}(z)$. Then

$$
 \left\lfloor\log_3\left(\frac{2^L B}{A}\right)^2\right\rfloor=2V .
$$

The same total charge pays for all three parts. Every vertex in the first two groups is at least $3145728$ and none can belong to the path to 1. Both collections can be empty.

[Joint estimate and position](../../ConjectureLab/CollatzRoundJoint.lean)

## Proof of the improved bound

### An auxiliary return forces descent

Use the [backward offsets](residue.md#transport-from-the-endpoint) $r_k(y)$ for $k$ shortcuts from $y$. Start at 2 at the endpoint and pull back by $2r$ on an even input or $B(r)=\max(2,(2r-1)/3)$ on an odd one. Let $F_k(x)$ be zero on even inputs and $C(r_k(Tx))$ on odd ones, where $C(r)=\max(0,(7-2r)/3)$.

If $T^i y\ge m\ge2$ for $0\le i\le k$, then $m r_k(y)\le2y$. This holds at zero and passes back through an even step by doubling. At an odd step, $m r_{k-1}(Ty)\le3y+1$, so $m(2r_{k-1}(Ty)-1)/3\le2y$ using $m\ge2$. The floor at 2 also satisfies the inequality.

Suppose $x>2$ and $F_k(x)=0$. An even start halves immediately. For an odd start $r_k(Tx)\ge7/2$, so the previous bound with $y=Tx$ forces a visit satisfying

$$
 7 T^i x\le 6x+2,\qquad i\le k+1.
$$

Indeed if every vertex were larger, take $m=\lfloor(6x+2)/7\rfloor+1$. Then $7m/2>3x+1$, a contradiction.

A finite certificate extends the [auxiliary return check](residue.md#summing-on-a-single-path) to the remaining interval $[2^{21},3\cdot2^{20})$. This gives $F_{256}(x)=0$ below $3145728$. While $x\ge16384$, each reduction contracts $x-2$ by a factor at most $6/7$, and $6^{35}\cdot3145725<7^{35}\cdot16382$. Once below $16384$ the existing small table costs at most 174 shortcuts. Thus $35\cdot257+174=9169$ shortcuts suffice for every $0<x<3145728$.

[Additional interval](../../ConjectureLab/CollatzRoundShadow.lean) · [Reduction](../../ConjectureLab/CollatzRoundDrop.lean) · [Deadline](../../ConjectureLab/CollatzRoundRange.lean)

### Controlling the sum over all larger inputs

Write $A_i$ for the full-period mean of $F_i$. Define $B_0(r)=0$ and

$$
 2 B_{n+1}(r)=B_n(2r)+B_n(B(r))+C(r).
$$

The [period average](residue.md#averaging-over-a-binary-period) gives $B_n(2)=\sum_{i<n} A_i$. We certify $B_n(2)\le2.91$ for **every** $n$ by 1728 inequalities on a grid, with 216 points per octave on $[2,512)$. At a lower endpoint $r_i$ store an upper bound $p_i/10^6$ valid for every $r\ge r_i$. Use the next octave for $2r_i$ and a grid point at most $B(r_i)$ for the other branch. Above the grid the analytic bound $27/(2r+4)$ suffices. With $p'$ and $p''$ the two bounds in millionths, check $p'+p''+10^6 C(r_i)\le 2p_i$. Since $B$ is nondecreasing and $C$ is nonincreasing, induction on $n$ proves the claim. The first entry is $2909138$. No monotonicity of the stored numbers is needed.

An exact integer recursion for $L_k(a,b)=6^k b B_k(a/b)$ with $a\ge2b>0$ gives

$$
 L_{k+1}(a,b)=3L_k(2a,b)+L_k(\max(6b,2a-b),3b)+6^k\max(0,7b-2a).
$$

For $k=15,\ldots,19$ the certified lower bounds on $10^4 B_k(2)$ are $20954,21436,21864,22275,22654$. Use the [five coefficients](joint.md#bounding-the-total-over-distinct-inputs) $208,132,249,437,3666$ in that order, divided by $10^4$. The combined upper bound on the tails starting at those five indices is $31121341/10^8<0.31122$. This bounds the sum over any finite set of $c(y)=\mathbf1_{y\ge3145728} Q(y)$, where $Q$ is the charge in the joint estimate. In particular (3) follows by the same disjointness argument since every vertex of those paths meets this cutoff.

[Mean recursion](../../ConjectureLab/CollatzRoundBudget.lean) · [Checker](../../ConjectureLab/CollatzRoundGrid.lean) · [Soundness](../../ConjectureLab/CollatzRoundSound.lean) · [Grid](../../ConjectureLab/CollatzRoundGridTable.lean) · [Exact recursion](../../ConjectureLab/CollatzRoundPaid.lean) · [Lower bounds](../../ConjectureLab/CollatzRoundPaidTable.lean) · [Total](../../ConjectureLab/CollatzRoundTotal.lean)

### End of the path

For a segment of $k$ inputs at least 16384, let $W_k(y)$ sum the charges $F_{k-i-1}(T^i y)/(T^i y-2)$. Write $Q_k(y)=16384 r_k(y)/y$. The one-step offset identity gives
$$
 16382\, F_k(y)/(y-2) + Q_k(Ty) \le Q_{k+1}(y)+1/3 .
$$
Consequently $16382 W_k(y)\le \min(Q_k(y),2)+k/3$ by induction. The cap at 2 works because a positive first charge forces $r_{k+1}(y)=2$, and a zero charge can be discarded. This pays for the final 256 inputs. Earlier inputs use $c(y)$, a geometric allowance as in the [long-input estimate](joint.md) and at most one odd multiple of three. Together they give $W_k(y)\le\sum_{i<k}c(T^i y)+91/16382$ on a simple segment.

The final endpoint costs at most $2/8190$ by logarithmic transport. At the first value below 16384 the small table bounds the remaining error by $\log(251/200)$. Thus the joint left side of (3) plus the error up to the first visit is at most
$$
 0.31122+91/16382+2/8190+\log(251/200)<\tfrac12\log3 .
$$
The same strict bound holds for any earlier prefix by monotonicity. If there is no visit to 1, all inputs are high and the preceding estimate for simple segments applies directly. This proves (1).

[Relative offset](../../ConjectureLab/CollatzRoundSuffix.lean) · [Summing over the segment](../../ConjectureLab/CollatzRoundSegments.lean)

## Reproduction

```sh
cd results/collatz-3x-plus-1
python3 -B verify_rounding.py --bounds 1 2 3 27 993 1723519
python3 -B verify_rounding.py --budget 76 27
python3 -B verify_rounding.py --cells
python3 -B -m unittest test_rounding
```

The direct auxiliary check of the extra interval reaches its latest return at step 257 for $2788863$. The grid test compares all generated entries with the Lean table. The program returns `pending` at 76 for 27, since the check at 77 is still missing. The tests compare first visits with independent ordinary steps, including 1 at time zero. All numerical examples have finite budgets.
