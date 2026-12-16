# How often two odd runs exceed the input width

Consider the shortcut map $T(2x)=x$, $T(2x+1)=3x+2$. For an odd start $0<x<2^n$ write $1^a0^c1^b$ for its first three complete runs of input parities, so $a,c,b\ge1$. We continue the word through any visit to 1. The [exact two-run table](sparse-two-run-exact.md) gives the maximum $M(L,n)$ of $a+b$ over odd starts $x$ with $L\le x<2^n$, for $0<L<2^n$.

Here we sample the **width** $n$, and count all starts for each such width. Define

* $H(n,k,A)$ to be the number of starts with $a\le A$ and $a+b>n+k$.
* $V(n,k,A)$ to be the number with $a\le A$, $2^{n-1}<x+1$, $3\nmid x+1$, $c=1$ and $a+b=n+k+1$.
* $M_A(n)$ to be the maximum of $a+b$ under $a\le A$, with value zero for the empty set.

All parameters in finite statements are integers. We take $n\ge1$ and $k,A\ge0$. In particular $V\le H$. A start is called primitive when $3\nmid x+1$.

## 1. Finite bounds

Write $P_s=2\cdot3^s$. Consider an interval $I=[m,m+N)$ of widths with $N\le D P_A$ for a nonnegative integer $D$.

**Theorem 1.** If $m\ge3A$, then
$$
  2^{k+2}\sum_{n\in I} H(n,k,A)\le 3A D P_A.                 \tag{1}
$$
If $m\ge A+2$ and $870\cdot2^k(r+s)\le A$ for integers $r,s\ge0$, then
$$
  2^s\#\{n\in I: V(n,k,A)\le r\}\le D P_A.                 \tag{2}
$$
The lower-tail estimate counts distinct primitive starts of the specified **exact** total in the upper half of the input range. Neither independence of parity runs nor a conjecture on infinite orbits is used.

**Theorem 2.** Set $J=\lfloor\log_2 3^A\rfloor$. For $A\ge2$ and $n\ge A+2$,
$$
 M_A(n)\le n+J-1,\qquad
 M_A(n)=n+J-1\ \Longleftrightarrow\
 2\cdot3^{A-1}\mid n+J-A.                                  \tag{3}
$$
At equality the unique maximizing start has $a=A$ and $c=1$. The least such width in this range is $n_*=2\cdot3^{A-1}+A-J$. It has a primitive maximizer with $x+1>2^{n_*-1}$. In particular,
$$
 M(1,n)\ge n+\lfloor\log_2 n\rfloor-1
 \quad\text{for arbitrarily large }n.                       \tag{4}
$$

Thus a fixed additive allowance above $n$ cannot give a uniform two-run bound. Section 6 gives the typical scale when the first length is restricted to about $\log_3 n$. The restriction matters in the upper estimate.

## 2. One unit per width class

Put $X=x+1$ and $y=T^{a+c}x$. The [finite parity identity](sparse-two-run-exact.md#1-recognizing-actual-starts) is
$$
             3^a X=2^a(2^c y+1).                           \tag{5}
$$
Conversely the equality gives the word $1^a0^c$ and endpoint $y$ by coprimality and the update $x+1\mapsto 3(x+1)/2$ on odd steps. Divisibility of $y+1$ by $2^b$ gives at least $b$ odd steps, with equality for $b=\nu_2(y+1)$. If $a+b>n+k$, then for some positive integer $u$
$$
  2^{n+k+c+1}u=3^a X+2^a(2^c-1),\qquad
  y+1=2^{n+k+1-a}u.                                        \tag{6}
$$
The first run has $a\le n$ since $2^a\mid X\le2^n$. Also $2^{k+c}<3^a$. Indeed (6) gives $2^{n+k+c+1}<2^n(3^a+2^c)$, implying this inequality since $k\ge0$. In particular $c<2a$.

Suppose $a,c\ge1$ and $n\ge a+c$. The last term on the right of (6) is strictly below $2^n$. Thus a start with these $(a,c)$ and $a+b>n+k$ exists precisely when
$$
  0<u\le 3^a/2^{k+c+1},\qquad
  2^{n+k+c+1}u\equiv2^a(2^c-1)\pmod{3^a}.                   \tag{7}
$$
In the converse direction (6) gives an integer $0<X\le2^n$, divisible by $2^a$, and a positive odd $y$. Hence $x=X-1\ge1$ is odd, both initial runs are complete, and $a+b=n+k+1+\nu_2(u)$. The congruence uniquely determines $u$ since the interval has length less than $3^a$. In (7) the upper endpoint is never integral.

Write
$$
 j=\nu_3(2^c-1),\qquad w=(2^c-1)/3^j.
$$
If $j\ge a$, no such start occurs by $2^{k+c}<3^a$. For $j<a$ set $\ell=a-j$. Equation (7) forces $u=3^j v$, $3\nmid v$, and reduces to
$$
  1\le v\le B=\left\lfloor\frac{3^\ell}{2^{k+c+1}}\right\rfloor,
 \qquad 2^{n+k+c+1}v\equiv2^a w\pmod{3^\ell}.               \tag{8}
$$
The powers of 2 traverse the units modulo $3^\ell$ once per $P_{\ell-1}$ consecutive exponents. For instance $4^{3^h}=1+3^{h+1}u_h$ with $3\nmid u_h$ follows by cubing, starting at $u_0=1$. The order of 2 is even and divides $2\cdot3^{\ell-1}$, and these valuations exclude every smaller even divisor. See the formal [unit period](../../ConjectureLab/CollatzUnitPeriods.lean) and [phase criterion](../../ConjectureLab/CollatzCoalescenceProgressions.lean).

Each eligible $v$ therefore contributes one width class, and different $v$ give different classes. We obtain the exact frequency
$$
 p_{a,c}=\frac{B-\lfloor B/3\rfloor}{2\cdot3^{\ell-1}}
        \le \frac{3}{2^{k+c+2}}.                           \tag{9}
$$
Take $p_{a,c}=0$ when $j\ge a$. All frequencies are valid on every complete period starting at any $n\ge a+c$.

For $n\ge3A$ every possible index has $a+c\le3A$. At a given width a successful pair $(a,c)$ gives exactly one start and different pairs give distinct starts by completeness of the runs. All periods divide $P_A$. Thus the mean of $H$ on any full period is exactly $\sum_{a=1}^A\sum_{c=1}^{2A}p_{a,c}$. Sum the bound (9) over $c\ge1$ and then over $a$. Extending $I$ to $D$ complete periods proves (1). For example,
$$
  2^{k+2}r\#\{n\in I:H(n,k,A)\ge r\}\le3A D P_A.
$$

## 3. Lifting an exact pair in every parent class

For $k,a$ fixed let $G_a$ be the following event on $n$. Some odd integer $u$ satisfies
$$
 \frac{3^a}{2^{k+3}}<u<\frac{3^a}{2^{k+2}},\qquad
 \nu_3(2^{n+k+2}u-2^a)=a.                                  \tag{10}
$$
When the argument of $\nu_3$ is zero, the event is false. Its period divides $P_a$. For $n\ge a+2$ each such event gives one start counted in $V$ by (6) with $c=1$. The oddness of $u$ makes the total exact. The valuation makes $X$ prime to 3. To check the strict lower bound on $X$, multiply the integer inequality $2^{k+3}u\ge3^a+1$ by $2^{n-1}$ and use $2^{n-1}>2^a$. Conversely a start counted in $V$ gives (10). The event is empty for $a=0$.

Two properties control this sequence of events.

**Separation.** Events $G_a$ and $G_{a+h}$ cannot both hold if $h>0$ and $3^h\le2^{k+2}$. If their units are $u,v$, reduction modulo $3^a$ gives $v\equiv2^hu$. Both positive numbers are below $3^a$ by the size bounds. Equality contradicts oddness.

**Lifting.** Choose any $d$ with $3^d>2^{k+4}$. In each fixed class $n\bmod P_z$, at least one of the $3^{d+1}$ child classes modulo $P_a$, $a=z+d+1$, satisfies $G_a$. Indeed choose $u$ with
$$
 2^{n+k+2}u\equiv 2^a\pmod{3^{z+1}}.
$$
The interval for $u$ in (10) has length $3^a/2^{k+3}>2\cdot3^{z+1}$. It contains an odd representative of the required class, which is a unit. Vary the exponent by $0\le i<P_a$ to attain the unit $2^a+3^a$ modulo $3^{a+1}$. Reduction modulo $3^{z+1}$ gives $P_z\mid i$. Hence $n+i$ is in the required parent class, and the target excludes congruence to $2^a$ modulo $3^{a+1}$.

## 4. Exponential bound by integer weights

Take $t\ge1$ with $3^{t-1}\le2^{k+2}$. Write $W=d+t$, $F=3^W$ and $v=t3^{t-1}$. At level $z$ test the $t$ lengths
$$
                 z+d+1,\ldots,z+d+t .
$$
Record one success when any test holds. By separation at most one test holds. Over the $F$ extensions from a fixed class modulo $P_z$ to classes modulo $P_{z+W}$, at least $v$ extensions succeed. To see this, for test $i$, $0\le i<t$, first extend to all $3^i$ classes at level $z+i$. Lift once as in Section 3, then allow all $3^{t-i-1}$ further extensions. This accounts for at least $3^{t-1}$ successes for that test.

Test $q$ consecutive blocks, starting at $z=0,W,\ldots,(q-1)W$. Let $S(n)$ count their successful blocks. A successful block contributes weight one, a failed block weight two. The total weight of the $F$ children of each parent is at most $2F-v$. Previous outcomes persist under every extension. Induction starting with the two classes modulo $P_0$ gives
$$
   \sum_{n\in I_0}2^{q-S(n)}\le2(2F-v)^q                    \tag{11}
$$
on any full interval $I_0$ of $P_{Wq}=2F^q$ consecutive widths. This argument uses only conditional counts at the parent class.

If $A\ge Wq$ and $n\ge A+2$, the successes produce distinct starts since they have distinct first lengths. Thus $S(n)\le V(n,k,A)$. For $r\le q$, on a full period of length $P_A$ the fraction with $V\le r$ is at most
$$
                  2^r\left(1-\frac{v}{2F}\right)^q.          \tag{12}
$$
This flexibly parameterized version often gives better constants than (2).

For (2) take
$$
 \begin{aligned}
 d&=\lfloor\log_3 2^{k+4}\rfloor+1,&
 t&=\lfloor\log_3 2^{k+2}\rfloor+1,\\
 u&=\lfloor288\cdot2^k/t\rfloor+1,& q&=u(r+s).
 \end{aligned}
$$
Here $t\ge2$, $t\le k+2\le2\cdot2^k$ and $d\le t+2$. Thus $W\le3t$ and $Wu\le870\cdot2^k$. Also $2\cdot3^{d+1}\le288\cdot2^k<ut$, so $uv\ge2F$. By the binomial inequality $2(2F-v)^u\le(2F)^u$. Indeed for $x=2F-v>0$ we have $(x+v)^u\ge x^u+uvx^{u-1}\ge2x^u$, and $x=0$ is immediate. Now (12) gives $2^{-s}$. We have $Wq\le A$, and covering $I$ by $D$ full periods proves (2).

## 5. Deterministic extremes

Let $1\le e\le c$ and $a+e\le n$. From (5),
$$
  2^{a+b+e}\le 2^{a+e}(y+1)
   \le 3^a X+2^a(2^e-1)<(3^a+1)2^n.
$$
When $a+b>n+k$ this implies $2^{k+1+e}\le3^a$. In particular, taking $e=1$, $k=J-1$ rules out $a+b>n+J-1$. At total $n+J-1$ take $k=J-2$ to get $2^J\le3^a$. If $a<A$ we would have $3^A\ge3\cdot2^J$, impossible. If $c\ge2$, using $e=2$ gives $2^{J+1}\le3^A$, also impossible.

We are left with $a=A$, $c=1$ and $u=1$ by (7). Thus (7) becomes $2^{n+J}\equiv2^A\bmod 3^A$. The unit period gives exactly (3). For a positive multiple $p=n+J-A$ of $P_{A-1}$ the start and its next odd input are
$$
       x+1=\frac{2^A(2^p-1)}{3^A},\qquad y=2^{p-1}-1.
$$
For $A\ge2$, $A\le J<2A$ and $P_{A-1}\ge2A+1$ by induction. Hence $n_*=P_{A-1}+A-J\ge A+2$ and $n_*\le P_{A-1}<3^A$. The period at the next level is $3P_{A-1}$, giving $\nu_3(2^{P_{A-1}}-1)=A$. As $2^J<3^A<2^{J+1}$, condition (10) holds at $n_*$ with $u=1$. The upper-half property and (4) follow.

The same example obstructs a fixed additive allowance even for paths required to stay above a fixed floor through both odd runs and one more halving. The first odd run increases, the sole intervening halving ends at $y$, and the second odd run ends at $3^{p-1}-1$. Both $x$ and $y$ and the next value $(3^{p-1}-1)/2$ tend to infinity. This observation about the finite prefix requires no closed walk.

## 6. Consequences for typical widths

Take $n$ uniformly in $[N,2N)$ and let $A=\lfloor\log_3(N/2)\rfloor$. For large $N$ the hypotheses on the left endpoint hold, $P_A\le N$ and $\lceil N/P_A\rceil P_A<2N$. From (1) and (2),
$$
 \begin{aligned}
 \Pr(M_A(n)>n+k)&\le 3A/2^{k+1},\\
 \Pr(V(n,k,A)\le r)&\le 2^{1-s}\qquad
       (870\cdot2^k(r+s)\le A).
 \end{aligned}                                                \tag{13}
$$
With $r=0$ and $s=\lfloor A/(870\cdot2^k)\rfloor$ the second estimate is exponentially small in $A/2^k$. For fixed $k$ the number of exceptions is $O_k(N^{1-\delta/2^k})$, where $\delta=(\log 2)/(870\log 3)$. Choosing $k$ above and below $\log_2 A$ in (13) gives
$$
            M_A(n)=n+\log_2 A+O_{\Pr}(1).
$$
Here $O_{\Pr}(1)$ means tightness, so for any fixed error probability one can take a sufficiently large constant independent of $N$.

More explicitly, let $K=K(N)$ be any nonnegative integer with $2^K=o(\log N)$. Take $r=s=\lfloor A/(1740\cdot2^k)\rfloor$ for each $0\le k\le K$. Except on a fraction $o(1)$ of widths, **simultaneously** for every such $k$ there are more than $r$ different primitive upper-half starts with $c=1$, $a\le A$ and $a+b=n+k+1$. Indeed the sum of the failure probabilities is bounded by
$$
 4\sum_{j\ge0}2^{-A\,2^j/(1740\cdot2^K)}=o(1)
$$
using $2^j\ge j+1$. In particular $M(1,n)\ge n+(1-o(1))\log_2\log n$ on a set of widths of density one. For this last assertion one can take $K=\lfloor\log_2 A-\sqrt{\log_2 A}\rfloor$ for large $N$ and sum over dyadic intervals. Restricting the first length was essential to the upper tail, so (13) provides no matching upper bound for the unrestricted maximum. The rare starts themselves can be counted and their first-visit times transferred by the [two-run clock formulas](sparse-two-run-clocks.md).

## 7. Formal statements and sources

The ten Lean modules in dependency order are [Events](../../ConjectureLab/CollatzSparseLiftEvents.lean), [Classes](../../ConjectureLab/CollatzSparseLiftClasses.lean), [Blocks](../../ConjectureLab/CollatzSparseLiftBlocks.lean), [Weights](../../ConjectureLab/CollatzSparseLiftWeights.lean), [Count](../../ConjectureLab/CollatzSparseLiftCount.lean), [Digits](../../ConjectureLab/CollatzSparseLiftDigits.lean), [Phase](../../ConjectureLab/CollatzSparseLiftPhase.lean), [Mean](../../ConjectureLab/CollatzSparseLiftMean.lean), [Concentration](../../ConjectureLab/CollatzSparseLiftConcentration.lean) and [Peak](../../ConjectureLab/CollatzSparseLiftPeak.lean).

~~~lean
import ConjectureLab.CollatzSparseLiftPeak
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

#check Good.realize
#check covered_widths
#check period_total
#check mean_pairs
#check upper_tail
#check lower_tail
#check pairs_empty
#check peak_iff
#check infinitely_often

#print axioms covered_widths
#print axioms period_total
#print axioms mean_pairs
#print axioms lower_tail
#print axioms peak_iff
#print axioms firstPeak_good
#print axioms infinitely_often
~~~

The finite counts $H$ and $V$ are the cardinalities of `pairs` and `visible`. Theorems `mean_pairs` and `lower_tail` give (1) and (2), and `covered_widths` is an integer inequality implying (12). For (3) the formal statements give emptiness above the bound, the necessary indices, and the exact criterion for nonemptiness at the bound. Section 6 and the final floor observation in Section 5 are paper deductions. See the [combined dependency checks](Audit.lean). In Lean 4.36.0 the reported axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`.

For background on the parity encoding see D. J. Bernstein and J. C. Lagarias, [*The $3x+1$ conjugacy map*](https://doi.org/10.4153/CJM-1996-060-X), *Canadian Journal of Mathematics* **48** (1996), 1154–1169. The finite estimates above use only the displayed identities, the elementary order of 2 modulo powers of 3 and counting.
