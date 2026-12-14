# Two boundary cycles and eleven more ternary prefixes

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Use shortcut time, with $T(2n)=n$ and $T(2n+1)=3n+2$. Call $x$ a **signal** when $\lfloor x/3^a\rfloor$ for some integer $a\ge0$ belongs to this list. The numbers give ternary prefixes in decimal.

$$
242,\ 3266,\ 4898,\ 7346,\ 3672,\ 4130,\ 2064,\ 386,\ 578,\ 866,\ 432.
$$

Take a path of $t$ steps. When each of the $t$ **outputs** is at least 1225, the following bounds hold for signals among the $t$ **inputs**. They also allow the optional step $x\mapsto\lfloor x/2\rfloor$ at an odd input.

| Steps | Minimum guaranteed count |
| ---: | ---: |
| 84 | 1 |
| 167 | 2 |
| 249 | 3 |
| 330 | 4 |

The first bound is sharp. Consecutive signals 84 steps apart use the same prefix, one of $242,386,432$. Each possibility occurs on true shortcut segments above any prescribed height. The second row rules out two successive gaps of 84 under the height hypothesis.

For the [nine earlier prefixes](tally.md) keep the term **visit**. A visit is never a signal. On a true shortcut segment between consecutive visits with **all** states at least 8192, the [rotation bit](rotation.md) equals the number of signals strictly between the two visits. Thus the bit can be read without comparing the endpoint labels.

A positive orbit missing 1 would automatically meet all the height conditions. If it returned to its initial value in $t$ steps with $d$ odd inputs, $N$ visits and $S$ signals among the inputs, then

$$
t=19N+27S,\qquad d=12N+17S.
\tag{1}
$$

These are necessary conditions. There is no proof here that a positive cycle missing 1 or an escaping orbit is impossible.

## Two rules on one finite boundary

A [region](cuts.md) is a nonempty set $A$ of positive integers, closed under binary and ternary children. Each member admits a successor in $A$ by a shortcut, a binary deletion or a ternary deletion. Its leaves are the $z\in A$ with $\lfloor z/3\rfloor\notin A$. They form a finite set. Every sufficiently large integer belongs to $A$.

The right endpoint rule at a leaf $x$ takes the binary deletion if possible in $A$, and the odd shortcut otherwise. It has an orbit of least period $p$ with $u$ rises and $3^u<2^p$.

For the **left endpoint rule** take the least $b\ge0$ such that

$$
w=\lfloor 3^b z/2\rfloor\in A.
$$

The output is a leaf. For $b>0$ this follows by minimality, and for $b=0$ by closure under binary children. A leaf output determines $b$ uniquely. Positive $b$ requires odd $z$. In all cases $3^b z=2w+(z\bmod2)$. This is an auxiliary rule, and a step with several ternary digits need not be a shortcut.

On a least cycle write $Z_i$ for the inputs, $B_i$ for the labels $b$, $q$ for its length, $v_j=\sum_{i<j}B_i$ and $v=v_q$. If all cells are at least $m>0$, multiplication along the cycle gives

$$
2^q<3^v,\qquad 3^v m^q\le (2m+1)^q.
$$

The strict sign uses parity. The second estimate follows from $3^b m z\le(2m+1)w$. On the same region all left cycles have the same least period and label sum, with $\gcd(q,v)=1$.

[Left rule](../../ConjectureLab/CollatzLeftEdge.lean) · [Existence](../../ConjectureLab/CollatzLeftCycle.lean) · [Rate bounds](../../ConjectureLab/CollatzLeftSpeed.lean)

## An exact contact count

For a binary move $x\to y$ write $r=0$ for a deletion and $r=1$ for an odd rise. For a left step $z\to w$ with label $b$ use the scale

$$
s(x,z)=\min\{k\ge0:3^H(x+1)\le3^k z\}
$$

where $3^H\ge\max(z,w)$. Count a **contact** if $z$ is odd and $x$ begins in base three with $2w$. The condition on $y$ is $y\in A$ or $w\le3y$. Then

$$
s(y,w)+b=s(x,z)+r+\mathbf1_{\rm contact}.
\tag{2}
$$

Here are the rounding details. Put $j=s(x,z)+r$. Since $2y<3^r(x+1)\le2(y+1)$ and $2w\le3^b z\le2w+1$, the left side of (2) is between $j$ and $j+1$. The larger value requires

$$
3^j w < 3^{H+b}(y+1),\qquad
3^{H+b}3^r(x+1)\le3^j(2w+(z\bmod2)).
$$

If $H+b=j+e$ with $e>0$, these inequalities give $3^e y<w<3^e(y+1)$. This would make $y$ a proper ternary prefix of the leaf $w$ and would give $w>3y$, ruling out both alternatives. Hence $j=H+b+e$ with $e\ge0$. Cancellation gives

$$
3^e(2w)\le2y<3^r(x+1)\le3^e(2w+(z\bmod2)).
$$

So $z$ is odd. Also $e\ge r$, since $e=0,r=1$ would give $2y+2\le2w+1$ while $w\le y$. The prefix occurs at depth $e-r$. Conversely, if $x$ has this prefix at depth $a$ and $z$ is odd, then $s(x,z)\le H+b+a$ and $3^{a+r}w<y+1$, giving the strict increase.

For the whole reference cycle take $H=\max_{i<q}Z_i$ and $Q(x)=\sum_{i<q}s(x,Z_i)$. At a contact, $\lfloor x/2\rfloor$ has the leaf $w$ as a ternary prefix. Two contacts at one input would therefore have the same destination. A least cycle enters that vertex from a single position. For a path $Y_0,\ldots,Y_t$ with $d$ rises let $S$ count input times with a contact. Summing (2) gives

$$
Q(Y_t)+tv=Q(Y_0)+qd+S.
\tag{3}
$$

The height condition is required at each output against every reference destination.

[Scale bounds](../../ConjectureLab/CollatzLeftCompare.lean) · [Prefix test](../../ConjectureLab/CollatzLeftContact.lean) · [Sum](../../ConjectureLab/CollatzLeftCount.lean) · [Uniqueness](../../ConjectureLab/CollatzLeftUnique.lean)

## Every pair of boundary cycles meets

If $x$ is itself a leaf, the prefix $2w$ belongs to $A$ since $w\in A$. It must equal $x$. Thus a contact at a boundary move is exactly an even $x$ and an odd $z$ with equal destinations. In particular $x+1=3^b z$. Applying (3) to the right cycle, the number of such pairs of positions is

$$
pv-qu>0.
$$

The strict sign follows from $3^u<2^p$ and $2^q<3^v$. This counts one kind of meeting. Other common vertices need not contribute.

For escape, use $A$ consisting of the vertices admitting an infinite path at or above a positive floor $m$ with both optional deletions. Escape would give such regions at arbitrarily high floors. The two cycles must still meet. Their periods tend to infinity and their rates approach $\log_3 2$ from opposite sides. More precisely, given $3^a<2^b$ and $2^s<3^r$, the rate bracket

$$
a/b < u/p < \log_3 2 < v/q < r/s
$$

holds for positive $b,s$ once $m\ge\max(3^a2^b,4^s)$. For the new upper inequality use $(2m+1)^s < 3^r m^s$ from the binomial bound in [cuts](cuts.md). The condition $m\ge4^K$ rules out $q\le K$ by taking $(s,r)=(q,v)$, and also rules out $p\le K$ by the earlier right cycle result.

[Meetings](../../ConjectureLab/CollatzLeftMeet.lean) · [High floors](../../ConjectureLab/CollatzLeftLimits.lean)

## Order, residues and windows

Write $O_i=Q(Z_i-1)$. At any nonnegative scales $a,b$ and $j<q$,

$$
3^a(x+1)\le3^b Z_j\quad\Longleftrightarrow\quad Q(x)+qa\le O_j+qb.
$$

Scaling the endpoint by three adds $q$ to its potential. Each scaled reference endpoint is immediately followed by a strict increase, giving the reverse implication. Two leaves cannot have the same left endpoint at different scales. It follows that the $O_i$ for $i<q$ are distinct modulo $q$.

On two left steps, the order of scaled left endpoints is preserved after the respective label adjustments. Indeed, if $x\to y$ and $z\to w$ have labels $a,b$ and $3^i x\le3^j z$, then $3^{i+b} y<3^{j+a}(w+1)$. The leaf intervals have disjoint interiors unless they coincide. Hence $3^{i+b}y\le3^{j+a}w$. Summation over the second cycle gives $Q(y-1)+v\le Q(x-1)+qa$. Summing over two complete cycles in both orders proves equality of the rates. Against the same cycle equality holds on every step, since all the inequalities sum to equality. Thus

$$
O_i+iv=O_0+qv_i\qquad (0\le i\le q).
\tag{4}
$$

The distinct residues now give coprimality and hence agreement of least periods.

By $3^d(Y_0+1)\le2^t(Y_t+1)$, **any** integer $k\ge0$ with $2^t\le3^k$ gives $S\ge tv-qk$ in (3). Indeed $Q(Y_0)+qd\le Q(Y_t)+qk$.

A sharper test for $S>L$ needs just $q$ rows. For each $i<q$ find $j<q$ and $e\ge0$ with

$$
O_j+tv=O_i+qe+L+1,\qquad 2^t Z_j\le3^e Z_i.
$$

Choose $i,a,b$ with $Q(Y_0)+qa=O_i+qb+1$, using all residues. Then $3^b Z_i<3^a(Y_0+1)$. If $S\le L$, (3) gives $3^{a+e}(Y_t+1)\le3^{b+d}Z_j$. These bounds contradict the growth inequality and the row test.

[Left order](../../ConjectureLab/CollatzLeftOrder.lean) · [Phases](../../ConjectureLab/CollatzLeftPhases.lean) · [Window test](../../ConjectureLab/CollatzLeftWindow.lean)

## The nineteen-cell certificate

At floor three the successive pairs $(Z_i,B_i)$ are

$$
\begin{aligned}
&(27,2),(121,3),(1633,1),(2449,1),(3673,0),\\
&(1836,0),(918,0),(459,2),(2065,0),(1032,0),\\
&(516,0),(258,0),(129,1),(193,1),(289,1),\\
&(433,0),(216,0),(108,0),(54,0).
\end{aligned}
$$

The last halving leads back to 27. Paths to known live vertices certify membership. A separate list of 81 eliminations removes all nineteen ternary parents. We have $q=19$, $v=12$, and $3673\le3\cdot1225$. The odd inputs yield the eleven prefixes $2Z_{i+1}$.

The first row of the opening table follows directly from $2^{84}<3^{53}$ and $12\cdot84=19\cdot53+1$. For the other rows, take $j\equiv i+t-8(L+1)\pmod{19}$. Equation (4) supplies the exponent $e$, and Lean checks all 19 inequalities per row.

[Membership and exclusion](../../ConjectureLab/CollatzLeftNineteen.lean) · [Eleven words](../../ConjectureLab/CollatzLeftWords.lean) · [Exact tests](../../ConjectureLab/CollatzLeftBound.lean)

## Why only three words can return after 84 steps

At a contact with label $i$ and depth $a$, the endpoint potential is $O_i+q(B_i+a)$. Indeed $2Z_{i+1}\in A$ and no scaled leaf endpoint cuts its cell internally. The cell ends at $3^{B_i}Z_i$. If a segment starts and ends with labels $i,j$, respectively, (3) and (4) imply

$$
(i+t)v\equiv jv+S\pmod q.
$$

For the nineteen-cell cycle at $t=84,S=1$, the labels therefore coincide. For depths $a,b$ at the endpoints the same identities give $53+b=a+d$. Growth then requires

$$
3^{53}c<2^{84}(c+1)
$$

for the common code $c$. Only $242,386,432$ satisfy this test. For each, take $y=(27(c+1)-1)3^{a+1}$ with $a\ge0$ and start at $2^{84}y$. True halvings give the two occurrences at depths $a+57$ and $a+4$. The potential identity gives $S=1$, so the interior contains none.

[Label clock](../../ConjectureLab/CollatzLeftSchedule.lean) · [Classification](../../ConjectureLab/CollatzLeftEightyFour.lean) · [Sharp examples](../../ConjectureLab/CollatzLeftSharp.lean)

## Reading the rotation bit

Let $P$ be the [potential for the 27-step lap](tally.md). For any binary path with all states at least 1225, put $F=19P-27Q$. Combining the two counts gives

$$
t+F(Y_0)=19N+27S+F(Y_t).
$$

The corresponding identity for $d$ uses $12P-17Q$ in place of $F$ and $12N+17S$ in place of the weighted count. Closed paths give (1).

On the nine visit cells $F(x)-i_c$ is constant, where $i_c$ is the [reference index](rotation.md#gluing-the-intervals) of the visit word $c$. To check this for $Q$, use offset eight and for each cell and each $Z_j$ verify consecutive exponents with $3^k Z_j\le3^8 c$ and $3^8(c+1)\le3^{k+1}Z_j$. Increasing the depth by one adds 19 to $Q$ and 27 to $P$. Restoring the original offset changes only the constant.

A segment between consecutive visits starts with a visit and excludes the last endpoint from the count. With endpoint indices $i_c,i_{c'}$ we get $t+i_c=19+27S+i_{c'}$. For true shortcut segments staying at least 8192, the [18 transitions](transitions.md) identify $S$ with the wrap bit. Disjointness puts any signal in the strict interior. Along a positive orbit missing 1 this identity sums over any finite number of returns.

[Calibration](../../ConjectureLab/CollatzLeftCalibration.lean) · [Bit test](../../ConjectureLab/CollatzLeftWrap.lean) · [Ordinary orbits](../../ConjectureLab/CollatzLeftOrbits.lean)
