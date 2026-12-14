# Comparing paths to a common target

14 December 2026 · [First visits](delay.md) · [Largest slopes](peaks.md) · [Normalized minima](minimum-returns.md) · [Lean audit](Audit.lean)

**Partial results.** On certain arithmetic progressions we relate the first-visit time to that of a smaller start. Either time can be larger. A possible least counterexample must pass a finite comparison even for prefixes much longer than its binary expansion. Whether these comparisons suffice to exclude every possible least counterexample remains open.

Let $T(2n)=n$ and $T(2n+1)=3n+2$. A path $(x,t,j)$ to $y$ has $T^t x=y$ and $j=u_t(x)$ odd inputs among the first $t$ steps. Its slope is $w=3^j/2^t$. In ordinary Collatz time the path takes $t+j$ steps. Write $D(x)$ for the first ordinary time at 1 when it exists.

For example, under $T$ the two paths

$$
15\to23\to35\to53\to80\to40\to20,\qquad 13\to20
$$

lift to paths from $64n+15$ and $54n+13$ to $81n+20$ for every $n\ge0$. The target exceeds 2, so neither path has visited 1 yet. Both starts reach 1 or both miss it, and in the first case

$$
D(64n+15)=D(54n+13)+8.
$$

Thus the first progression cannot contain the least counterexample. This argument needs no upper bound on the time from the meeting to 1.

[First visits through a meeting](../../ConjectureLab/CollatzContactTransport.lean) · [Example](../../ConjectureLab/CollatzContactFilter.lean)

## Which start is smallest?

Fix an integer $I\ge0$ and a target $y\ge3^I$. Allow every path to $y$ using at most $I$ odd inputs, including the empty path. Among these paths,

> A path has the smallest source if and only if it has the largest slope, with ties broken by the smaller source.

For the proof assign the integer $A(t,j)=2^t3^{I-j}$ to each path. Thus $Aw=3^I$. We first show that for $i\le s$, $j\le t$ and $i,j\le I$,

$$
A(t,j)<A(s,i)\quad\Longrightarrow\quad i<3\big(A(s,i)-A(t,j)\big).
\tag{1}
$$

If $t\ge s$ the difference is a positive multiple of $2^s>i$. If $t<s$ and $j\ge i$, the smaller index is at most half the larger one, and $A(s,i)\ge2^s$. Otherwise write $b=s-t$, $e=i-j$. We have $3^e<2^b$ and the difference is $2^t3^{I-i}(2^b-3^e)$. The [marker bound](../../ConjectureLab/CollatzDescentCap.lean) gives

$$
\left\lfloor\frac{e2^b}{3(2^b-3^e)}\right\rfloor<2^b,
\qquad e<3(2^b-3^e).
$$

Now $i=j+e\le(t+1)e\le2^te$, proving (1).

Take a smallest source $z$ and any allowed path $(z,s,i)$. Every prefix endpoint is at least $z$ because the suffix alone competes. Put $w_a=3^{u_a(z)}/2^a$. The [exact correction formula](../../ConjectureLab/CollatzDescentCorrection.lean) is

$$
3y=w_s(3z+C),\qquad C=\sum_{0\le a<s,\ T^az\ {\rm odd}}\frac1{w_a},
\qquad C+1\le2^s.
$$

Since $y\ge3^i$, this gives $3z\ge2\cdot2^s+1$, hence $z\ge2^{\max(0,s-1)}$. The [first descent comparison](descent.md) up to time $s-1$ gives $w_a\ge1$ for every proper prefix. Consequently $C\le i$.

If another path $(x,t,j)$ had strictly larger slope, (1) and $y/3^I\ge1$ would give

$$
x\le\frac{yA(t,j)}{3^I}<\frac{yA(s,i)}{3^I}-\frac i3\le z.
$$

This is impossible. A smallest source exists by well-ordering. The tie rule now gives the converse.

[Integer spacing](../../ConjectureLab/CollatzContactLattice.lean) · [Smallest source](../../ConjectureLab/CollatzContactCheapest.lean) · [Order theorem](../../ConjectureLab/CollatzContactOrder.lean)

## A finite test and a recurrence

At a start $x$ choose a time $t$ and an extra allowance $h\ge0$. Set

$$
j=u_t(x),\quad y=T^t x,\quad I=j+h,\quad P=2^t3^h.
$$

Write $\mathrm{Pass}(t,h,x)$ when this path wins the slope comparison with the tie rule. The comparison makes sense at any height. A competitor $(z,s,i)$ that matches or beats the slope must have $s\le t+2h$, since $2^s\le2^t3^h$. At each of these times one can use the two possible parents $2v$ and $(2v-1)/3$, taking the second only at $v\equiv2\bmod3$. Passing implies passing at every earlier time with the same extra allowance, by appending the common suffix. In particular all prefix slopes are at least 1.

The test is periodic in $x$ with period $P$, even below $P$. Adding $Pn$ preserves $j$ and adds $3^In$ to $y$. Each competitor moves from $z$ to $z+A(s,i)n$. Conversely the [transfer of a parity pattern](../../ConjectureLab/CollatzDefectCut.lean) to any target congruent modulo $3^i$ recovers the path at the lower target. Equal slopes force equal times and odd counts, so their strides coincide. This proves periodicity including the tie rule.

For $x\ge P$ the affine lower bound $y\ge wx$ gives $y\ge3^I$. The order theorem now yields

$$
\mathrm{Pass}(t,h,x\bmod P)\quad\Longleftrightarrow\quad
\text{no smaller positive start reaches }y\text{ with at most }I\text{ odd inputs}.
\tag{2}
$$

Suppose the test fails. Take $x\ge P$ in this class with $y>2$. Choosing the smallest competing source gives fixed $z<x$, $s\le t+2h$, $i\le I$ and $A=A(s,i)\le P$. For every $n\ge0$ the source $An+z$ is smaller than $Pn+x$. The first-visit relation is

$$
D(Pn+x)=d\quad\Longleftrightarrow\quad
\exists N\ \big(D(An+z)=N\ \text{and}\ d+s+i=N+t+j\big).
\tag{3}
$$

Here $D(v)=a$ denotes the assertion of a first visit, so (3) is also valid when no visit occurs. Every rejected residue $r<P$ admits such a recurrence from $x=3P+r$ onwards. Using a lower representative is possible whenever the two height conditions hold.

No fixed $t,h$ can reject all residues. Choose $x\ge P$ with $2^t\mid x+1$ and $3^h\mid x$. The [odd run calculation](meetings.md) forces every path from a smaller start to use more than $t+h$ odd inputs.

[Time bound and prefixes](../../ConjectureLab/CollatzContactBudget.lean) · [Periodic comparison](../../ConjectureLab/CollatzContactPeriod.lean) · [Reduction](../../ConjectureLab/CollatzContactReduction.lean) · [Surviving class](../../ConjectureLab/CollatzContactFilter.lean)

## A necessary test far beyond the period bound

Suppose $x$ is the least positive start missing 1. Every source reaching any target on this trajectory is at least $x$, by [transfer of convergence](../../ConjectureLab/Collatz.lean). In particular the trajectory stays at or above $x$. For every $2h\le t$ each of the following conditions suffices for $\mathrm{Pass}(t,h,x)$:

$$
16t^{16}<3x,\qquad\text{or}\qquad
t<2^{2049}\ \text{and}\ 256t^5<9x^2.
\tag{4}
$$

There is no requirement $P\le x$ in (4). Failure under either condition rules out $x$ as the least counterexample. It need not supply a smaller source at this particular target.

Indeed, each odd input $v$ contributes a relative correction $1+1/(3v)$. Any competing slope $w'$ satisfies $w'x\le y\le wx\exp(j/(3x))$. Under either bound $j\le t\le x$. Thus a strict improvement would give

$$
0<\log w'-\log w\le j/(3x)\le 1/3<\log2.
$$

The two differences of times and odd counts must have the same strict sign, or the increase would be at least $\log2$. Put $p=|s-t|$, $u=|i-j|$, $g=|p\log2-u\log3|$. Then $1\le p\le\max(t,2h)$ and $g=\log w'-\log w$. The [logarithm bounds](../../ConjectureLab/LogTwoThreeCertificate.lean) give $1\le16p^{15}g$ in general and $1\le256p^3g^2$ for $p<2^{2049}$. Either applicable bound in (4) contradicts these inequalities. Ties are settled by minimality of $x$.

[Logarithmic comparison](../../ConjectureLab/CollatzContactLog.lean) · [Both bounds](../../ConjectureLab/CollatzContactGuard.lean)

## Counting by target residues

Let $C(t,j,h)$ count the residues $0\le r<2^t3^h$ with $u_t(r)=j$ that pass. Include zero for this identity. For every $I\ge0$,

$$
\sum_{j=0}^I\sum_{t=0}^{2I} C(t,j,I-j)=3^I.
\tag{5}
$$

At any target $0\le y<3^I$ choose the winner at $y+3^I$ and transfer it back. It remains a winner. The time and odd count are unique by equality of slopes, and the tie rule makes the source unique. Competition with the empty path gives $t\le2I$. The binary block identity gives $x<2^t3^{I-j}$ exactly when $T^t x<3^I$ at odd count $j$. Thus the triples on the left map bijectively to the target residues on the right.

[Representative at every height](../../ConjectureLab/CollatzContactTiling.lean) · [Conservation of the count](../../ConjectureLab/CollatzContactCensus.lean)

The following finite counts use [verify_contacts.py](verify_contacts.py). Each row first keeps the $H_t$ binary classes for which every nonempty prefix slope exceeds 1. The columns give $\sum_j C(t,j,h)$ out of $3^h H_t$ candidates.

| $t$ | $H_t$ | $h=0$ | $h=1$ | $h=2$ | $h=3$ | $h=4$ |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 19 | 16 | 32 | 80 | 240 | 690 |
| 12 | 226 | 144 | 288 | 720 | 2160 | 6194 |
| 16 | 2114 | 1363 | 2726 | 6815 | 20445 | 58609 |
| 20 | 27328 | 15870 | 31740 | 79350 | 238050 | 682366 |

No row in the table had a rejection due solely to the tie rule. **The tie rule is necessary in general.** At $y=13\,581\,056\,558$ and $I=22$, exactly two paths attain the largest slope $3^{22}/2^{34}$. Their sources are $7\,435\,082\,747$ and $7\,435\,082\,751$. Only the first passes. The [Lean certificate](../../ConjectureLab/CollatzContactTie.lean) checks the binary inverse tree with the time and odd counts still available. At a node with $r$ remaining steps and $i$ remaining odd inputs, $r<i$ precludes a tie or improvement even if all further inputs are odd. For $r\ge i$ the search checks the node itself. It visits each legal parent only if $r>0$. Any path omitted beyond time 34 has strictly smaller slope by the time bound. By direct transfer at this meeting, adding $2^{34}n$ to both sources gives equal first-visit times for every $n\ge0$ whenever either reaches 1. At $n=0$ both times are 214.

The counts at $h=4$ already show interaction between the two parts of the test. For example, $2571$ passes $(t,h)=(4,0)$ and $(0,4)$ separately. At $(4,4)$ it reaches 4340 with $(t,j)=(4,3)$ while 2031 reaches the same target with $(s,i)=(10,7)$ and a larger slope. The time from 4340 to 1 is 46 ordinary steps. Thus $D(2571)=53$ and $D(2031)=63$, an example where reducing the source increases the first-visit time.

The code lifts actual endpoint parities. At time $k$, adding $2^k$ to the source adds $3^{u_k}$ to the endpoint, so the two lifts have opposite next parities. The parity is not in general the corresponding bit of the source. Reverse search groups each odd input with its following halvings. An initial halving in a competing path can be dropped to increase its slope. At a reverse node with time $s$ and count $i$ the largest slope still possible is $3^I/2^{s+I-i}$. Strict improvements persist under lifts, so only classes without a strict improvement need to branch again.

Run both checks from the directory containing this report.

~~~sh
python3 -B verify_contacts.py 8 12 16 20 --extra 4
python3 -B -m unittest test_contacts
~~~

The [tests](test_contacts.py) check actual forward paths, first visits, the full inverse tree for small budgets and (5). The Lean theorems are independent of this code.

## What the first failing minimum would look like

A different source arises from the [normalized minima](minimum-returns.md). For positive $v$ put

$$
F(v)=3v+2^{\nu_2(v)},\qquad L_d(v)=F^d(v)/3^d,
\qquad Q_d=\min_{v>0}L_d(v).
$$

The inequality $d\le Q_d+64$ for all $d$ would imply Collatz by the [linear scan](linear-scan.md). If this inequality ever fails, let $B+64$ be the **first** failing depth and $x$ the smallest minimizing source at that depth. This $x$ might eventually reach 1. The following restrictions refer to this source, independently of the least counterexample considered in (4).

For a path $(x,t,j)$ to $y$ with $j+r=B+64$ and any other path $(z,s,i)$ there, append the same $r$ odd inputs. Writing $w'=3^i/2^s$ gives

$$
w' Q_{i+r}\le L_r(y)=wQ_{j+r}.
\tag{6}
$$

Thus $w'>w$ requires $i<j$ by monotonicity of $Q$. For $w'=w$ the two paths have equal labels and the minimal choice of $x$ implies $x\le z$. If $i<j$, then $Q_{i+r}>Q_{j+r}-(j-i)$ by the first failure. Since $x\le Q_{j+r}$, this gives

$$
(x-(j-i))w'<xw.
$$

For $i<j$ and $w'\le w$ this last inequality follows directly. In particular, for $j\le x+64$, the path from $x$ wins against **every** odd count if the following inequality holds for every pair $(k,b)$ in the indicated range.

$$
k2^b\le x(2^b-3^k)
\quad(1\le k\le j,\ b\le2k,\ 3^k<2^b).
$$

Indeed an improvement must save $b=t-s$ steps and $k=j-i$ odd inputs, violating this inequality. Larger $b$ are covered by $b=2k$ because $1-3^k/2^b$ increases with $b$.

[Splicing at a minimum](../../ConjectureLab/CollatzContactSplice.lean) · [First failure](../../ConjectureLab/CollatzContactBarrier.lean) · [Restricted source](../../ConjectureLab/CollatzContactWitness.lean) · [Slope comparison](../../ConjectureLab/CollatzContactCost.lean) · [Finite separation test](../../ConjectureLab/CollatzContactDistance.lean)

The source satisfies

$$
8192\le x<B,\qquad x\equiv3\pmod4,\qquad
x<T^t x+u_t(x)\quad(t>0).
$$

For the last inequality use the empty competing path for $1\le j\le x+64$. For larger $j$ it is automatic. The first two steps give the residue condition. At depth $B+63$ the odd part $v$ of the restored image satisfies $B<3v+1$, since $L_{B+63}(x)\ge B-1$ and multiplication by $1+1/(3v)$ gives a value below $B$. An earlier power of two would force $v=1$. Thus any first visit to 1 must use at least $B+64$ odd inputs. The [small first-visit table](../../ConjectureLab/CollatzDelayShort.lean) and $x>64$ then give the lower cutoff 8192.

For $j<B$, (6) with the empty competitor gives $B-j\le wB$ when $j>0$. The case $j=0$ is the empty path. Just before the next odd input, $3w(L_{j+1}(x)-L_j(x))=1$. Summing over these inputs yields

$$
3(L_j(x)-x)\le B\log\frac{B}{B-j}.
$$

Taking $j=\lfloor2B/3\rfloor$ and using $j-64\le L_j(x)$ gives $3B\le10(x+65)$ and hence $B\le4x$. Combining the slope bound with $wx\le y$ gives $B\le j+4y$ throughout the range $j<B$.

[Height and delay](../../ConjectureLab/CollatzContactEnvelope.lean) · [Penultimate depth](../../ConjectureLab/CollatzContactLast.lean) · [Increment](../../ConjectureLab/CollatzContactIncrement.lean) · [Location](../../ConjectureLab/CollatzContactLocation.lean)

## One bound for all sufficiently high simple segments

Here $B$ is an arbitrary size bound. For each integer $m\ge1$ and every sufficiently large $B$, there is a **single** positive integer $H$ with $4H\le B$ and $(mH)^{21}\le B^{20}$ such that

$$
3^jx\le 2^ty\le 3^j(x+3H)
\tag{7}
$$

for every path $(x,t,j)$ to $y$ with $0<x\le B$ whose $t$ input states are distinct and all at least $H$. There is no time bound and no restriction on the last state $y$.

To see this, use the [occupancy estimate](occupancy.md) with its [scale](../../ConjectureLab/CollatzOccupancyReciprocals.lean) $S_k$ and [summable envelope](../../ConjectureLab/CollatzOccupancyEnvelope.lean) $E_k$. For a floor $2^k$ it gives

$$
S_k(L_j(x)-x-1)\le E_k L_j(x)
$$

by $1-1/v\le\log v$ for $v>0$, applied to $v=L_j(x)/(x+1)$, and the upper bound for the logarithm of the adjusted height ratio. Choose $H=2^{20n}$ with $4H\le B$ and $B E_{20n}\le2^{21n}\le H S_{20n}$. Such $n$ exist with the stated power bound. In detail, take $a$ with $2^{20a}\ge m$ and choose $n$ so $2^{21(n+a)}\le B<2^{21(n+a+1)}$. For sufficiently large $B$, $E_{20n}\le2^{-21(a+1)}$. The lower bound $S_{20n}\ge2^n$ follows from $\rho^{20}\le2^{19}$ for the [critical rate](descent.md). It follows that $L_j(x)\le2B$ and then $L_j(x)\le x+1+2H\le x+3H$, proving (7).

For the particular first failure above, assume its source has an injective orbit or reaches 1. Otherwise that component contains a nontrivial cycle. Before odd depth $B+64$ the input states are distinct in either of the two stated cases. Applying the occupancy estimate at $j=B-4\cdot2^k$ when this is nonnegative gives

$$
S_k(B-x-65-4\cdot2^k)\le E_k B.
$$

Indeed the preceding height bound keeps the whole prefix above the floor, while $j-64\le L_j(x)<B$. For $4\cdot2^k>B$ the left side is negative. Thus $B E_{20n}\le2^{21n}$ implies $B\le x+65+5\cdot2^{20n}$. This is a constraint on a hypothetical first failure. Its existence has not been established.

[Distinct inputs](../../ConjectureLab/CollatzContactSimple.lean) · [Choice of scale](../../ConjectureLab/CollatzContactScales.lean) · [Common bound](../../ConjectureLab/CollatzContactModulus.lean)
