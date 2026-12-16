# Exact first-visit times from a leading prefix under an odd-count bound

16 December 2026 · Research note

Let $T(2v)=v,\ T(2v+1)=3v+2$, $y_s=T^s x$, and let $u_s$ count
odd inputs among $y_0,\ldots,y_{s-1}$. The input consists of the
binary length $n$ of a positive integer $x$, an integer $M\ge0$ and
access to the digits of $x$ from the left. Write $H=n-1$.

**Finite theorem.** Under the sole promise $u_H\le M$, the first
$\min(n,P(M))$ bits determine $(y_H,u_H)$ constructively, where

$$
 B(M)=4^M\prod_{i=0}^{M-1}(1+3^i),\qquad
 P(M)=1+\lceil\log_2 B(M)\rceil .                              \tag{1}
$$

A program can stop earlier on agreement. It needs no reference input
with a known trajectory. The answer reduces the entire future question
to a positive integer $y_H<3^{M+1}$, preserving even nonarrival.
If the promise is a first visit with at most $M$ odd inputs, the same
bits suffice for the **exact first visit**. The cost in the prefix
access model is polynomial in $M+1$ and $\log(n+1)$. No restriction on
the placement of the odd inputs is needed.

**Scale of the required prefix.** Write $\gamma=\log_2 3$. Formula
(1) gives $P(M)=\gamma M^2/2+(2-\gamma/2)M+O(1)$ by summing
$\log_2(1+3^{-i})$. The adaptive rule actually reads $o(M^2)$ bits
uniformly in $n$, using the rational Subspace Theorem for this
asymptotic estimate only. In the opposite direction some inputs
require $(1-o(1))M\log_2 M$ bits for the intermediate pair.
For the first visit itself we obtain a separate $\Omega(M\log M)$
lower bound in §6. The latter uses the analytic estimates specified
there. It holds even when all inputs under comparison reach 1
within the odd budget.

[Implementation](verify_odd_budget.py) · [Tests](test_odd_budget.py) ·
[Lean entry point](../../ConjectureLab/CollatzOddBudgetFamily.lean)

## 1. Reduction to a short computation

A first visit is recorded as $(t,d)$, with $t$ shortcuts, $d=u_t$
odd inputs and $D=t+d$ ordinary steps. Write this as
$\operatorname{Clock}(x,t,d)$. For any path of $s$ shortcuts with
$b$ odd inputs at $0\le i_1<\cdots<i_b<s$ we have

$$
 2^s y_s=3^b x+w,\qquad
 w=\sum_{j=1}^b 2^{i_j}3^{b-j},\qquad
 0\le 4w\le (3^b-1)2^s .                                      \tag{2}
$$

The last inequality follows by bounding each $2^{i_j}$ by $2^{s-1}$
for $s>0$. Also $3\nmid y_s$ if $b>0$, by considering the last odd
update and all subsequent halvings. At $s=H$, (2) and $x<2^{H+1}$
give the asserted size bound. Since $2^s y_s\ge x$, the first visit
cannot precede $H$. Consequently

$$
 \operatorname{Clock}(x,t,d)\quad\Longleftrightarrow\quad
 \exists k,b\quad \operatorname{Clock}(y_H,k,b),\quad
                 t=H+k,\quad d=u_H+b .                        \tag{3}
$$

The [integer window](residue.md) gives $x3^d\le 2^t<2x3^d$.
Thus if $d\le M$ it is enough to test the small state for
$3M+1-u_H$ ordinary steps, since $t-H\le2M+1$ and $b\le M-u_H$.
Together with a check on $d$, this decides the existence of a
first visit within the odd budget even under the weaker promise.
With no bound on subsequent odd inputs we can still ask for a
first visit within any specified ordinary tail budget.

Let the first $p=R+1$ bits give the integer $W$, so $q=n-p$ and

$$
 2^qW\le x<2^q(W+1),\qquad H=q+R .
$$

If $p=n$, evaluate the [block](marked-jump.md) of length $H$ directly.
Otherwise, at precision $R\ge3M$ do the following for each row
$a=0,\ldots,M$.

1. Compute $Y_a=\lceil 3^a W/8^a\rceil$. If $a>0$ and $3\mid Y_a$,
   discard the row.
2. Run a block of length $R-3a$ from $Y_a$, giving endpoint $z$
   and odd count $b$. Discard the row if $a+b>M$.
3. The row proposes $(z,a+b)$ at time $H$.

Start at $p=\min(n,3M+1)$. Accept any nonempty unanimous set of
survivors. At $p=P(M)$ accept the **first** survivor in increasing
order of $a$. Otherwise double $p$ with a cap at $\min(n,P(M))$,
retaining digits already read. In particular $P(0)=1$. The inequality
$B(M)\ge8^M$ ensures the test fits at the cap.

At each precision there are at most $M+1$ short blocks. All arithmetic
on their inputs and outputs uses $O(p+M)$ bits, since the largest
shortcut increase on positive integers is by a factor of two.
The product in (1) can be deferred until disagreement. Dyadic growth
and a final clipped trial keep the total of the trial precisions
within a constant factor of the last one. Only the integer $n$ and
the returned times need extra $O(\log(n+1))$ bits. In particular
the input access is sublinear for $M=o(\sqrt n)$ and the full cost
is polylogarithmic for $M$ polynomial in $\log n$. The cost of
obtaining a promise is outside this model.

## 2. Why the first surviving row works at product precision

Let $b_a=u_{q+3a}$. There is a first row $a_*$ with $b_{a_*}=a_*$.
Indeed $b_0\ge0,\ b_M\le M$ and $b_a-a$ drops by at most one
per row. Through that first equality,

$$
 b_a\ge a,\qquad
 0\le E_a=y_{q+3a}-3^{b_a}W/8^a<4^{b_a-a}.                    \tag{4}
$$

At zero the upper bound follows from
$E_0<3^{b_0}+(3^{b_0}-1)/4\le4^{b_0}$. If $b_a>a$ and there are
$k$ more odd inputs in the next three shortcuts, (2) gives
$8E_{a+1}=3^k E_a+w$ with $w\le2(3^k-1)$. For $r=b_a-a\ge1$,

$$
 3^k4^r+2(3^k-1)\le 2\cdot4^{k+r}=8\cdot4^{k+r-1}.
$$

This proves (4). At equality $E_{a_*}<1$ forces the exact ceiling
$Y_{a_*}=y_{q+3a_*}$. Its unit test and budget test both pass.
This proves the unanimity rule at **every** trial precision.

For any surviving row $a\le a_*$ compare its state $X=Y_a$, with
count $a$, to the real state $Y=y_{q+3a}$, with count $b=b_a$.
Both paths have permission to continue for $R-3a$ steps under the
common cap $M$. For any such two states define

$$
 i=\min(a,b),\quad j=\max(a,b),\quad
 G=|3^{j-a}X-3^{j-b}Y|,\qquad
 C=4^{M-j}G\prod_{\ell=0}^{M-i-1}(1+3^\ell).
$$

Here $G=0$ precisely at agreement of both labels, by the unit test.
The [meeting inequality](coalescence.md#a-deadline-for-meeting)
applies with counts already spent. At each step before agreement
$2C_{\rm next}\le C$. Indeed an odd update of a leading count costs
at most a factor four, and an update of a lagging count at most
$1+3^{M-i-1}$. For two odd updates take the leader first. The
common halving supplies the factor two. Once both labels agree,
they stay equal.

At the chosen row $b\ge a$. Both $Y$ and $3^{b-a}X$ lie in the
half-open interval starting at $3^b W/8^a$ of length $4^{b-a}$, by
(4) and the ceiling. Thus $G<4^{b-a}$ and

$$
 C<B(M-a)\le B(M)/8^a\le 2^{R-3a}                              \tag{5}
$$

at product precision. A positive integer cost cannot persist through
the remaining block. The first survivor has $a\le a_*$, proving (1).

Lean checks (2) and (4) in [Rows](../../ConjectureLab/CollatzOddBudgetRows.lean),
(5) in [Cost](../../ConjectureLab/CollatzOddBudgetCost.lean), and the
two stopping rules in [Decode](../../ConjectureLab/CollatzOddBudgetDecode.lean)
as `actual`, `unanimous`, `decode` and `decode_first`.
[Clock](../../ConjectureLab/CollatzOddBudgetClock.lean) includes
`cut_iff`, the equivalence (3).

## 3. How the algorithm stops below the quadratic scale

Fix a positive integer $J$. For all sufficiently large $M$, all
surviving rows agree as soon as

$$
 R\ge3M+1,\qquad M^2\le J(R-3M-1).                             \tag{6}
$$

Here the analytic input is [Gap bound (1)](gap-bound.md), the uniform
two-path estimate deduced from the rational Subspace Theorem.

To cover rows even **after** $a_*$, put $s=M+q+3a$. For $a>0$
a surviving $Y_a$ is prime to three, so the
[inverse tree](../../ConjectureLab/CollatzInverseLabels.lean)
gives a start $v$ with $T^s v=Y_a,\ u_s(v)=a$ since $s\ge4a$.
For $a=0$ take $v=2^s Y_a$. From (2) and the ceiling,

$$
 |v-2^{M+q}W|\le 2^s,\qquad |v-2^M x|\le 2^{M+q+3M+1}.
$$

In fact $3^a(v-2^{M+q}W)$ is the difference between a rounding
term in $[0,2^s)$ and $w$ in (2). The two starts $v$ and $2^M x$
have odd counts at most $M$ through $M+q+R$, since the latter
starts with $M$ halvings. Apply the uniform estimate with binary
distance exponent $M+q+3M+1$. Condition (6) forces a meeting.
At the common horizon the two pairs are exactly the proposed and
actual pairs.

The first trial satisfying (6) overshoots its precision threshold
by a factor at most two. A prior cap at $n$ or $P(M)$ only reduces
the digits read. Taking $J$ arbitrarily large proves the uniform
$o(M^2)$ bound. Neither $J$ nor its threshold is a program input.
[Adaptive](../../ConjectureLab/CollatzOddBudgetAdaptive.lean)
proves `all_rows` and `subquadratic` with `Sparse.RationalCase`
explicit in the latter. The finite decoder in §§1–2 is independent
of this input.

## 4. A second decoder by disjoint windows

For a proof independent of the meeting inequality, take
$2^L\ge2\cdot3^M$ and $R\ge(2M+1)L$. At each
$s=q+jL$ for $1\le j\le 2M+1$ compute

$$
 B_j=\lceil 3^M W/2^{jL}\rceil,\quad
 h=\min(M,\nu_3 B_j),\quad a=M-h,\quad Y=B_j/3^h.
$$

Continue from $(Y,a)$ for $R-jL$ shortcuts and vote for the final
pair. If the preceding window $[s-L,s)$ consists of halvings,
$y_{s-L}=2^L y_s$ and $u_{s-L}=u_s$. By (2),

$$
 0\le 3^{M-u_s}y_s-3^MW/2^{jL}
 < 3^M(2^{-jL}+2^{-L})\le1 .
$$

Hence $B_j=3^{M-u_s}y_s$. If $u_s>0$, the state is a unit at three,
and if $u_s=0$ the truncated valuation gives $h=M$. Either way
the vote is exact. At most $M$ windows contain odd inputs, leaving
at least $M+1$ correct votes. This also shows directly that two
different input lengths with the same sufficient prefix give the
same pair at their respective horizons, provided both satisfy the
promise. Only the added time in (3) changes.

See [Read](../../ConjectureLab/CollatzOddBudget.lean),
[Votes](../../ConjectureLab/CollatzOddBudgetVotes.lean) and
[Clock](../../ConjectureLab/CollatzOddBudgetClock.lean) for the
proofs `read`, `majority`, `common`, `answer_iff` and `first`.
The reference function is `majority`.

## 5. How much a common prefix can hide

**Intermediate labels.** Fix $l\ge1$ and take $M$ large. By
[Late meetings](late-meetings.md) some neighbours with both counts
at most $M$ are still apart at

$$
 t=\left\lfloor\frac{l M\lfloor\log_2 M\rfloor}{l+1}\right\rfloor .
$$

Reduce the smaller number modulo $2^t$ and add $2^t$, keeping
the difference one. This preserves the counts and disagreement.
Indeed adding the same multiple of $2^t$ translates the endpoints
by the same amount when the counts agree. Since $t>M$, the smaller
input cannot end in $M+1$ ones, which would force $M+1$ initial odd
steps. Thus both new starts have $t+1$ bits and the same first
$t-M$ bits. Appending arbitrarily many common zeroes shifts the
horizon by the length added and preserves the disagreement. Taking
$l$ arbitrarily large gives the stated lower bound. This is
[Lower](../../ConjectureLab/CollatzOddBudgetLower.lean),
`ambiguous`, `Ambiguous.pad` and `lower_rows`. The two first-visit
times might still agree.

**A family with many possible continuations.** The following use of
the repeating word in [Late meetings](late-meetings.md) will allow
the final clocks to differ as well. Fix $L\ge3$, $j\ge1$ and put

$$
 Q=2^L-3,\qquad h=\operatorname{ord}_Q(3).
$$

Choose $v\ge Q$ in the unique class $1+2^{Lj}v\equiv0\bmod Q$,
and write $W=\lfloor 2^{Lj}v/Q\rfloor$. Then
$Q(W+1)=1+2^{Lj}v$. For **any positive** multiple $a$ of $h$ put

$$
 g=\frac{3^a-1}{Q},\quad
 z_a=\frac{1+2^{Lj}3^av}{Q}=3^a(W+1)-g,\quad
 y_a^*=\frac{1+3^{a+j}v}{Q}.                                  \tag{7}
$$

For every $k\ge6a$ there are at least $2^a$ distinct starts $x$
prime to three with

$$
 2^k W<x<2^k(W+1),\qquad
 T^k x=z_a,\quad T^{k+Lj}x=y_a^*,\quad u_{k+Lj}(x)=a+j .       \tag{8}
$$

In fact $3\nmid z_a$, and one block of the word $10^{L-1}$ follows
from

$$
 Q(3z_a+1)=2^L(1+2^{L(j-1)}3^{a+1}v).
$$

The odd denominator allows cancellation of $2^L$ on the right.
Repeating $j$ times proves the second path assertion. Prepend
$k$ shortcuts with $a$ odd inputs. The inverse tree gives two
choices per odd input by reversing $3w+1=2^e y$ with $1\le e\le6$
and retaining $3\nmid w$. Indeed the six powers of two cover the
units modulo nine, and the target residues $4,7$ both work.
Pad the beginning with halvings to reach length $k$. The odd
positions recover all chosen lengths from right to left, proving
distinctness. With one branch per level, $k\ge4a$ suffices, since
two candidates of the required parity occur among $1,\ldots,4$
and at most one produces a multiple of three.

By (2),

$$
 \frac{x}{2^k}=W+1-\frac{g}{3^a}-\frac{w}{2^k3^a},\qquad
 0<g/3^a<1/Q,\quad 0\le w/(2^k3^a)<1/4 .
$$

This proves the strict prefix inequalities. Since $W\ge2^{Lj}$,
there can be no earlier hit before $k+Lj$. Every first visit from
$y_a^*$ therefore gives a first visit from each of these $x$ by
adding $k+Lj$ shortcuts and $a+j$ odd inputs. The restriction
$a>0$ is important both for strictness and for the inverse tree.
See [Family](../../ConjectureLab/CollatzOddBudgetFamily.lean),
`repeat_word`, `cell`, `family` and `family_clock`.

For an elementary application take $Q\le v<2Q$. Then
$n=1+k+Lj$ and $u_H=a+j$. Fix $0<\delta<1$, choose
$L=\lfloor\delta\log_2 M\rfloor$, $j=M-\lceil M/\log_2 M\rceil$,
and $k=6(M-j)$. The positive multiples of $h\le2^L$ up to $M-j$
give at least $M^{1-\delta-o(1)}$ distinct intermediate counts
under one prefix of length $(\delta+o(1))M\log_2 M$.

## 6. Different actual first visits on the same prefix

**Theorem.** There are absolute constants $c,C>0$ such that for every
sufficiently large $M$ and every $n\ge C M\log_2 M$ there is a common
prefix of length at least $cM\log_2 M$ supporting at least $c\sqrt M$
different first-visit pairs. The counts $d$ are at most $M$ and
pairwise separated by at least $c\sqrt M$. The same separation
holds for $t$ and $D$, decreasing $c$ if necessary. Each pair occurs
on at least $2^{cM}$ distinct $n$-bit inputs in that prefix.

This step is a paper argument. It uses the positive lower bound
[Prefix error (2a)](prefix-error.md) and the odd-modulus comparison
[Integer clocks (34a)](integer-clocks.md) from §10.2 there. The
latter relies on [mixed-modulus estimates](mixed-moduli.md).
The analytic results in these notes are research manuscripts.
The argument does not assume that every integer reaches 1.

Take a large integer $j$, put $L=\lfloor(\log_2 j)/2\rfloor$,
and use (7) with $h\le2^L\le\sqrt j$ and
$v\in[V,2V)$, $V=2^{C_0j}$, in the prescribed class modulo $Q$.
Here $C_0$ is a sufficiently large constant. For each multiple
$a$ of $h$ in $[j/2,j]$, the map $v\mapsto y_a^*$ is a bijection
onto the integers satisfying

$$
 Y\!+\!1/Q\le y<2Y\!+\!1/Q,\qquad
 y\equiv Q^{-1}\pmod{3^{a+j}},\qquad Y=3^{a+j}V/Q .              \tag{9}
$$

Indeed the inverse is $v=(Qy-1)/3^{a+j}$ and
$3^{a+j}\equiv2^{Lj}\bmod Q$.

Put $\lambda=2-\gamma$. In $[Y,2Y)$ a positive fraction of the
integers have a first visit with odd count
$d'=\log_2 Y/\lambda+O(\sqrt{\log_2 Y})$ by (2a). Apply (34a)
with cut depth $\lfloor(\log_2 Y)/8\rfloor$. No earlier hit is
possible there, so the event is a function of the cut labels.
For some fixed $\kappa>0$ the comparison has $o(1)$ error in
conditional probability uniformly for odd moduli at most $Y^\kappa$.
Fix $C_0$ large enough that $3^{2j}\le Y^\kappa$ throughout the
range. Shifting the endpoints by $1/Q$ affects at most two integers,
negligible since each class in (9) has $V/Q+O(1)$ elements.
Consequently for each such $a$ a fraction bounded below of the
**same** set of parameters $v$ gives a successful $y_a^*$ with

$$
 d=a+j+d'=\frac{2(a+j)+\log_2(V/Q)}{\lambda}
                 +O_{C_0}(\sqrt j).                            \tag{10}
$$

Select the multiples of $h\lceil A\sqrt j/h\rceil$ in this interval,
where $A$ is fixed sufficiently large after $C_0$. There are
$\gg\sqrt j$ choices and the bands in (10) are separated by
$\gg\sqrt j$. Averaging the number of successes over $v$ selects
one $v$ that works for $\gg\sqrt j$ choices. No independence of
these events is required.

Take $k=6j$. By (8) each success yields at least $2^{j/2}$ inputs
of length $k+\operatorname{bitlength}(W)$ with one common leading
word $W$. The word has length $Lj+C_0j-\log_2 Q+O(1)$. At this
common length the [integer window](residue.md) gives
$n-1\le t-\gamma d<n+1$, hence also separation of $t$ and $D$.
All counts are bounded by $C_1 j$ for a fixed $C_1$. For any
sufficiently large $M$ take $j=\lfloor M/C_1\rfloor$ and increase
the length as needed by appending common zeroes. This proves the
theorem.

It follows that an exact algorithm restricted to successive leading
bits cannot have worst-case prefix length $o(M\log M)$ even with
the stronger arrival promise. The restriction to a consecutive
prefix matters. For probes at individually chosen positions a
separate argument is needed.

## 7. Reproducible examples and limits

In the directory containing [the program](verify_odd_budget.py), run

~~~sh
python3.13 -B verify_odd_budget.py 1461501637330902918203684832716283019655932542981 0x36a --budget 3 --state
python3.13 -B verify_odd_budget.py 1461501637330902918203684832716283019655932542981 0x36a --budget 3 --tail 104
python3.13 -B verify_odd_budget.py 11 0x3a0 --budget 3 --state
~~~

For the first two calls let $K=2^{160}+1$ and
$x=(41\cdot2^K-1)/3$. Its length is $n=K+4$ and its first ten
bits are `0x36a`. The promise through $H$ follows directly from
$T^K x=41$ with one odd input, followed by $62,31,47$. Thus the
state at $H$ is $(47,3)$. The remaining first visit takes 66 shortcuts
and 38 odd inputs, exactly 104 ordinary steps. The resulting clocks are

$$
 t=K+69,\qquad d=41,\qquad D=2^{160}+111 .
$$

Ten bits suffice even when fourteen are supplied as `0x36aa`.
With `--tail 103` the program returns no prediction. A budget of
three through the horizon does not bound the total count by three.

The third call has two actual completions. The inputs 1856 and
1857 both have the prescribed ten-bit prefix and satisfy the promise,
but their labels at time 10 are $(17,2)$ and $(49,3)$. The two
surviving rows disagree and the program requests more information
by returning no prediction. This is why accepting the first survivor
below product precision without an additional test would be unsafe.

A family with arbitrarily many runs is obtained from

$$
 f=3^j,\quad v=2^{100}\cdot 2\cdot3^{j-1},\quad
 x=1+4^j(2^v-1)/f,\qquad j\ge1 .
$$

Euler's theorem makes $x$ integral. Each pair of parities $10$ sends
$1+4w$ to $1+3w$, giving $j$ such pairs, then $v$ halvings from
$2^v$. Thus $(t,d)=(2j+v,j)$. With $b=\lfloor\log_2 f\rfloor$,
$n=v+2j-b$ and $p=P(j)$, the prefix is
$\lfloor2^{p+b}/f\rfloor$. Indeed the difference below the rational
leading value in units of that prefix is positive and less than
$1/f$, as $v>p+b$. The rational has nonzero remainder modulo $f$.
The tests construct this prefix directly, without storing $x$.

The default command assumes a first visit with $d\le M$.
`--state` and `--tail` only assume $u_H\le M$. Supplying the
complete start with `--check` also verifies the selected promise,
at the cost of accessing the full input. A prefix alone generally
cannot certify the promise. These algorithms leave the unrestricted
first-visit problem open.
