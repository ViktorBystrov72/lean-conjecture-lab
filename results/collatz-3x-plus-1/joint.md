# Adding Collatz periods and reading an odd count at a single endpoint

14 December 2026 · [First visits](residue.md) · [Lean audit](Audit.lean) · [Arithmetic checks](verify_joint.py)

**Partial result.** Choose any finite family of pairwise disjoint positive cycles, including the trivial cycle if desired. Let $U$ count all odd inputs and $P$ all steps of the shortcut map $T(2m)=m$, $T(2m+1)=3m+2$ across one least period per cycle. Then

$$
 3^U\le2^P<2\cdot3^U,\qquad
 P=\lceil\log_2 3^U\rceil,\qquad
 P+U=\lceil\log_2 6^U\rceil .
\tag{1}
$$

The last expression gives the sum of the ordinary periods. The cycle through 1 has $P=2$ and $U=1$. Each shortcut from an odd input inserts one intermediate even vertex in ordinary time. If that intermediate vertex already occurred among the shortcut vertices, its predecessor and the odd input would give two different predecessors of its half on the same shortcut cycle. Thus expansion preserves least periods.

If the family omits 1, we have the stronger $2^{P+1}<3^{U+1}$. The bound applies to the entire family at once. For example the numerical pairs $(P,U)=(10,6)$ and $(13,8)$ each satisfy this last test, but their sum fails. These are examples of the arithmetic filter only. **The existence of a positive cycle other than the one through 1, or of a positive escaping orbit, remains open.**

[Definition of a cycle](../../ConjectureLab/CollatzLaps.lean) · [Ordinary periods](../../ConjectureLab/CollatzOrdinaryPeriods.lean) · [Families](../../ConjectureLab/CollatzJointFamilies.lean) · [Period formulas](../../ConjectureLab/CollatzJointClocks.lean)

## A ternary test for escape

Write $v_i=T^i(x)$ for $x>0$ and let $u_s$ count odd inputs $v_0,\ldots,v_{s-1}$. Use the times from the [odd-count iteration](residue.md),

$$
 s=s_x(j)=\lceil\log_2(x3^j)\rceil,\qquad y=v_s.
$$

If the $s$ inputs are distinct and at least 16384, then

$$
 3^{u_s}<3^j(2y)<3^{u_s+1},\qquad
 u_s=j+\lfloor\log_3(2y)\rfloor .
\tag{2}
$$

The last value $y$ is unrestricted. For $x=1723519$, $j=162$, the time is 278 and the endpoint is 13736. Since $3^9\le27472<3^{10}$, the odd count is 171. Conversely, failure of the equality on a prefix whose inputs all meet the cutoff certifies a repeated input. Below the cutoff it can fail even on the usual cycle. At $x=1,j=3$ the slot is 5, the endpoint is 2 and the predicted count 4 exceeds the actual count 3.

The equality in (2) holds **for every $j\ge0$ if and only if the orbit escapes to infinity**. On escape every input is at least 16384 by the [small table](../../ConjectureLab/CollatzResidueSmallTable.lean), so the forward implication from escape follows at once. In fact $u_s\ge j+9$ for all these times. On a repeating orbit the slope $3^{u_t}/2^t$ tends to zero along successive complete laps after the transient, since the slope of the lap is strictly below one. Choose such a $t$ with $x3^{u_t+1}<2^t$. Taking $j=u_t+1$ gives $s_x(j)\le t$ and $u_{s_x(j)}<j$, contradicting the equality. A finite list of successes is inconclusive.

For the proof of (2) set
$$
 E_s(x)=\log\frac{2^s v_s}{x3^{u_s}}
$$
with natural logarithms. We prove $0\le E_s(x)<\log(3/2)$ under the input hypotheses. Now $x3^j/2^s\in(1/2,1]$. Multiplying this interval by $3^{u_s}\exp E_s$ gives the bounds on $3^j y$.

[Endpoint formula](../../ConjectureLab/CollatzJointTernary.lean) · [Equivalence and repeat criterion](../../ConjectureLab/CollatzJointCount.lean)

## A joint bound for cycles and paths

Let $g(P,U)=P\log 2-U\log 3$. For a family omitting 1, and any finite set $S$ of positive starts prime to three whose forward orbits escape and are pairwise disjoint, we show

$$
 g(P,U)+\sum_{z\in S}E_{t_z}(z)\le0.38853
\tag{3}
$$

for arbitrary finite lengths $t_z$. This bound also holds when either collection is empty. It accounts for all nontrivial cycles together and allows one starting point from each chosen escaping component.

Adding the trivial cycle to the cycle sum costs $\log(4/3)$, so (3) implies (1). Instead, we may add a path from any $x>0$ through its first visit to 1. If that takes $t$ shortcuts and $d$ odd inputs, then

$$
 g(P,U)+\sum_{z\in S} E_{t_z}(z)+E_t(x)
 \le 0.38853+\frac{258}{16382}+\frac{2}{8190}+\log(251/200)<\log 2.
\tag{4}
$$

For $S=\varnothing$, the combined ordinary time of this path and the cycles is therefore $\lceil\log_2(x6^{U+d})\rceil$. This works for every terminating $x$, including $x=1$ at time zero.

In general let $A=x\prod_{z\in S}z$, $B=\prod_{z\in S} T^{t_z}(z)$, $L=t+P+\sum_{z\in S} t_z$ and $V=d+U+\sum_{z\in S} u_{t_z}(z)$. Each term on the left of (4) is nonnegative. Exponentiation gives

$$
 A3^V\le 2^L B < 2 A3^V.
$$

Define $\ell(a,b)$ as the binary length of $\lfloor(a-1)/b\rfloor$, with length zero for zero. We get $L=\ell(A3^V,B)$ and $L+V=\ell(A6^V,B)$. In particular these formulas require only integer arithmetic.

[First visit and disjointness](../../ConjectureLab/CollatzJointArrival.lean) · [Integer window](../../ConjectureLab/CollatzJointWindow.lean) · [Product formula](../../ConjectureLab/CollatzJointProduct.lean)

## Bounding the total over distinct inputs

We use the backward offsets of the [residue proof](residue.md). Starting from 2 at the endpoint, pull an offset $r$ back to $2r$ across an even input and to $\max(2,(2r-1)/3)$ across an odd one. Let $F_k(v)$ denote the charge at $v$ with $k$ more steps after this input. It vanishes on even inputs. On an odd input it equals $\max(0,(7-2r)/3)$ where $r$ is the offset computed from the $k$ steps starting at $Tv$. Each $F_k$ has period $2^{k+1}$, lies in $[0,1]$ and decreases weakly as $k$ increases.

Write $A_k$ for its mean over a period and $M_k$ for the mean of $27/(2r+4)$ on initial offsets of length $k$. The earlier bound $\sum_{i<n} A_{k+i}\le M_k$ follows from the two-branch potential inequality. The new estimate keeps track of the amount removed when moving from one period to the next.

For $p=2^{k+1}$ define

$$
 S(q,k)=\sum_{\substack{3qp\le v<6qp\\3\nmid v}}\frac{F_k(v)}{v-2}.
$$

At residue $0\le a<p$, sum $p/(v-2)$ over the same range of units $v\equiv a\bmod p$ and call the result $W(q,p,a)$. There are $q$ triples beginning at $v=mp+a$, $m=3(q+j)$, $0\le j<q$, with spacing $p$. In each triple exactly one entry is divisible by three. For $p\ge32768$ the two remaining terms together lie between

$$
 \frac1{m+2}+\frac1{m+3}
 \quad\text{and}\quad
 \frac{10001}{10000}\left(\frac1m+\frac1{m+1}\right).
$$

Summing gives lower bounds on $W$ for $q=1,2,4,8$ and an upper bound for $q=16$.

| $q$ | 1 | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| Lower | 0.3666 | 0.4103 | 0.4352 | 0.4484 | |
| Upper | | | | | 0.4692 |

Since $S(2q,k)$ and $S(q,k+1)$ have the same range, their difference uses $F_k-F_{k+1}\ge0$. Its period divides $2p$ and its mean there is $A_k-A_{k+1}$. The shorter period occurs twice. Thus with a lower bound $c$ on $W(q,2p,a)$,

$$
 S(q,k+1)\le S(2q,k)-c(A_k-A_{k+1}).
$$

Apply this four times to $S(1,18+i)$, starting at $q=1$ and doubling $q$ each time. Use the upper bound on $S(16,14+i)$. This gives

$$
 S(1,18+i)\le
 0.3666 A_{18+i}+0.0437 A_{17+i}+0.0249 A_{16+i}
 +0.0132 A_{15+i}+0.0208 A_{14+i}.
$$

The integer upper sums for $M_{18},M_{17},M_{16},M_{15},M_{14}$ give respective bounds $0.8042,0.853,0.904,0.961,1.0208$. Define $Q(v)=F_k(v)/(v-2)$ on $[6\cdot2^k,12\cdot2^k)$ for $k\ge18$ and $3\nmid v$, and zero elsewhere. Summing over these intervals proves, for every finite set $D$,

$$
 \sum_{v\in D}Q(v)\le0.38852326<0.38853.
$$

Lean uses the rounded upper bound $0.38853$ in the remaining arguments.

[Triples](../../ConjectureLab/CollatzJointTriples.lean) · [Rows](../../ConjectureLab/CollatzJointRows.lean) · [Intervals](../../ConjectureLab/CollatzJointPartition.lean) · [Differences](../../ConjectureLab/CollatzJointDifference.lean) · [Means](../../ConjectureLab/CollatzJointMeans.lean) · [Total](../../ConjectureLab/CollatzJointTotal.lean)

## Applying the estimate

**Simple paths.** The [transport inequality](../../ConjectureLab/CollatzResidueTransport.lean) charges $F_k(v)/(v-2)$ and a final term. For distinct inputs at least 16384 the same [terminal estimates](residue.md) apply using $Q$. For $k\ge255$ and $v<6\cdot2^{18}$ the charge vanishes. For larger $v$ of grade $j=\lfloor\log_2(v/6)\rfloor$, when $k\ge j$ use $F_k(v)\le F_j(v)$. When $255\le k<j$ we have $v\ge16384\cdot2^{k-255}$. The last 255 inputs and this geometric remainder cost at most $257/16382$. The one possible odd multiple of three costs at most $1/16382$. The endpoint is at least 8192 for a nonempty path. This proves

$$
 E_s(x)\le\sum_{i<s}Q(v_i)+258/16382+2/8190\le0.404524<\log(3/2).
$$

**Cycles.** Every vertex of a positive cycle avoiding 1 is a unit modulo three and at least 16384. Fix $K\ge255$ at least the maximum grade on the cycle, and write $Z_K(v)=v-r_K(v)$ using the backward offset computed over $K$ steps. These shifted values are positive by transport and $Z_{K+1}\le Z_K$. For slope $a_v$ of the first step the one-step inequality gives

$$
 \log Z_K(Tv)-\log a_v-\log Z_K(v)
 \le \log Z_K(Tv)-\log a_v-\log Z_{K+1}(v)\le Q(v).
$$

The logarithms of $Z_K$ cancel over one period.

**Escaping orbits.** Fix a prefix of length $s$ on an escaping orbit from a unit modulo three. For any $\varepsilon>0$, choose $n$ so the tail of $\sum_i 1/(v_i+1)$ from $n$ onwards is at most $\varepsilon/3$. This follows from the [bounded finite sums](../../ConjectureLab/CollatzCompression.lean). Extend to a length $t\ge s$ with at least 255 steps and at least the grade of each of the first $n$ inputs remaining after that input. Then $E_s\le E_t$, the first $n$ charges are bounded by $Q$, and each later charge and the endpoint term are bounded by $3/(v_i+1)$ at the corresponding vertex. Hence $E_s\le\sum_{i<n}Q(v_i)+\varepsilon$.

Sum over the disjoint orbits and cycles, then let the total error allowance tend to zero to get (3). For (4) split the first visit at the first vertex below 16384. Apply the simple path bound to the initial segment and the small table to the rest. These vertices are disjoint from the other paths since they all reach 1.

[Finite paths](../../ConjectureLab/CollatzJointHigh.lean) · [Laps](../../ConjectureLab/CollatzJointLap.lean) · [Extensions](../../ConjectureLab/CollatzJointExtension.lean) · [Disjoint union](../../ConjectureLab/CollatzJointUnion.lean)

## Reproduction

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab
python3 -B results/collatz-3x-plus-1/verify_joint.py --constants --read 1723519 162 --read 1 3
python3 -B -m unittest discover -s results/collatz-3x-plus-1
~~~
