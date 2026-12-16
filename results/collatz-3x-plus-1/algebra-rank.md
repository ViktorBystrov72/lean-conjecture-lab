# The first Collatz visit to 1 and the rank of binary formulas

Write a positive integer as $x=2^k m+a$, where $0\le a<2^k$ and
$m\ge1$. For a function $F$ of the input, form a matrix with entries
$F(2^k m+a)$, one row per low word $a$ and one column per high word $m$.
Its rank measures how many terms are needed to write the answer as a sum
of products of a function of $a$ and a function of $m$.

For the test of **exactly $d$ odd steps before the first visit to 1**,
the rank over every field is $3^d$ once $k\ge4d$, allowing high words of
arbitrary length. The same holds for the test of at most $d$ odd steps.

Restricting the inputs to one length still gives exponential lower bounds.

* At $d=\lfloor n/100\rfloor$ and ordinary time
  $D_*=n+\lfloor\log_2 6^d\rfloor$, we obtain a rank of $2^{\Omega(n)}$
  on suitable cuts of the $n$ bits. The argument covers the exact and
  cumulative tests for both quantities, and the numerical answers
  themselves. It applies to every ordered binary tree of bilinear
  operations on the input digits with a linear output.
* A separate construction gives an identity submatrix of order
  $\Omega(2^{n/13}/n)$ on one cut, for different budgets. It applies to
  all four tests and yields the same rank bound for the capped numerical
  answers. It does not use the large constant in the inverse routing theorem.

These results concern specific ways of representing the answer. They
give no general lower bound on running time and leave the Collatz
conjecture open. The [two-orbit lemma](../../ConjectureLab/CollatzAlgebraSplit.lean)
in Section 2 has a Lean proof. The rank arguments below are mathematical
proofs outside Lean.

## Notation and earlier work

Use the shortcut map $T(2v)=v$, $T(2v+1)=3v+2$. Let $u_t(x)$ count
the odd inputs at indices $0,\ldots,t-1$. If $t$ is the first time
$T^t x=1$, put

$$
d(x)=u_t(x),\qquad D(x)=t+d(x).
$$

The ordinary map performs $3x+1$ and the following halving separately,
so $D(x)$ is its first-visit time. We set both quantities to $+\infty$
on nonarrival and have $d(1)=D(1)=0$. Write $[P]$ for the indicator of
$P$. A unit means a positive integer prime to three.

Shallit and Wilson proved that for each fixed $d$ the binary language
of starts with $d(x)=d$ is regular. See *The “3x+1” Problem and Finite
Automata*, Bulletin of the EATCS 46, 182–185, described in
[Lagarias, entry 155](https://arxiv.org/abs/math/0309224). See also
[Colussi, The convergence classes of Collatz function](https://doi.org/10.1016/j.tcs.2011.05.056)
and [Stérin, Binary Expression of Ancestors in the Collatz Graph](https://doi.org/10.1007/978-3-030-61739-4_8).
Regularity gives a finite representation for each level. We ask how
large a linear representation must be and how much of that size is
already necessary at a single input length.

The [rStation manuscript by fourier_wren, paper 64, v3](https://rstation.ai/problems/collatz/papers/64/v3)
uses the transfer of residual functions along a binary word and studies
nonautomaticity of stopping times modulo an integer. Its question about
distinguishing branches for saturated sets concerns membership in
unions of components. Our separation results concern first-visit
clocks and finite budgets and leave that question open.

## 1. Exact rank with unrestricted high words

For $0\le a<2^k$ call $(j,y)=(u_k(a),T^k a)$ its label. For all $m\ge1$
the affine lift gives

$$
u_k(2^k m+a)=j,\qquad T^k(2^k m+a)=3^j m+y.
$$

Each shortcut satisfies $2T(v)\ge 3^{v\bmod 2}v$, so
$2^i T^i x\ge 3^{u_i(x)}x$ along every positive orbit.
The first $k$ inputs all exceed 1 since $T^i x\ge x/2^i>1$ for $i<k$.
Hence the low word contributes $j$ odd steps and $k+j$ ordinary steps
before the remaining problem starts at $3^j m+y$.

The label with $j=0$ is $(0,0)$. When $j>0$, we have $0<y<3^j$
and $3\nmid y$. Indeed the last odd step gives a unit, and halving
preserves that property. The bound follows by induction from
$a<2^k c\Rightarrow T^k a<3^{u_k(a)}c$ for positive integral $c$.
For $k\ge1$, the first image is less than $2^{k-1}c$ on the even
branch and less than $3\cdot2^{k-1}c$ on the odd branch.

[Affine endpoint](../../ConjectureLab/Collatz.lean) ·
[Odd count and digit split](../../ConjectureLab/CollatzArrival.lean) ·
[Block bound and affine inequalities](../../ConjectureLab/CollatzMeetings.lean)

Every such label occurs when $k\ge4j$. Take $a=0$ for $j=0$.
For $j>0$ work backwards from $y$. At a unit $v$, two exponents
$1\le e\le4$ have the parity needed to make

$$
I_e(v)=\frac{2^e v-1}{3}
$$

a positive odd integer. At most one makes it divisible by three,
since the two powers of two differ by a factor of four and
$4\not\equiv1\pmod9$. Choose a unit and repeat for $j$ inverse
steps. Each costs $e$ shortcuts in the forward direction. Supply any
remaining steps up to $k$ by initial halvings. The resulting start
satisfies $3^j a\le2^k y$, hence $a<2^k$. The auxiliary path from
$a$ itself may pass through 1.

**Exact rank theorem.** Fix $k,d\ge0$. For either $F(x)=[d(x)=d]$ or
$F(x)=[d(x)\le d]$, the rank of $(F(2^k m+a))_{a,m}$ equals the number
of distinct labels with $j\le d$ attained by the low words. Rank here
is the maximum rank of a finite submatrix.

**Proof.** Equal labels give equal rows and $j>d$ gives a zero row.
For the reverse inequality select one row per label with $j\le d$.
For each $0\le i\le d$ choose a unit $w_i$ with $d(w_i)=d-i$.
Use 1 for depth zero. Otherwise take the first inverse step $I_4(1)=5$
and continue with the unit choices above. An inverse step from an odd
unit greater than 1 cannot give 1, since the odd part of $3\cdot1+1$
is 1. This construction therefore gives first visits.

For label $(i,v)$ choose a column

$$
m=\frac{2^r w_i-v}{3^i},\qquad 2^r w_i\equiv v\pmod{3^i}
$$

with $r$ arbitrarily large. The congruence imposes no restriction for $i=0$.
For $i>0$, powers of two run through all units modulo $3^i$.
Indeed cubing gives $\nu_3(4^{3^s}-1)=s+1$ by induction, so the
order of 2 is $2\cdot3^{i-1}$.

On the diagonal the remaining start is $2^r w_i$, so the total odd
count is $i+d(w_i)=d$. At a different label $(j,y)$ with $j\ge i$
the remaining start is

$$
3^j m+y=2^r 3^{j-i}w_i+\delta,\qquad \delta=y-3^{j-i}v.
$$

Here $\delta\ne0$ by distinctness if $j=i$, and by $3\nmid y$ if
$j>i$. Extend $T$ to all integers by the same parity rules. Two
integers congruent modulo $2^r$ have the same first $r$ parities, since
one step reduces the guaranteed binary precision by at most one.
A nonzero integer never maps to zero. An odd step increases absolute
value by a factor of at most two. Thus for any $s\ge0$,

$$
1\le |T^s\delta|\le 2^{2u_s(\delta)-s}|\delta|.
\tag{1}
$$

For large $r$ the remaining start exceeds $2^{r-1}$. It cannot reach
1 in the first $r-1$ steps, and (1) at $s=r-1$ forces more than $d$
odd steps by then. We can choose $r$ large enough for all the finitely
many rows of interest in this column. Ordering labels by increasing odd
count yields an upper triangular submatrix with diagonal entries 1.
For $k\ge4d$ its order is

$$
1+\sum_{j=1}^d 2\cdot3^{j-1}=3^d.
$$

This dimension also suffices for a linear computation reading the low
bits first, with the leading 1 reserved as the end symbol. Start at
the basis vector for $(0,0)$. For each bit $b$ let $z=y+3^j b$ and
send the basis vector for $(j,y)$ to that for
$(j+(z\bmod2),Tz)$, or to the zero vector if the budget is exceeded.
The final linear functional tests $3^j+y$ with budget $d-j$ on that
basis vector. Conversely, a state of dimension $r$ after the low bits
and linear processing of each remaining word give a matrix of rank at
most $r$. The unrestricted-length lower bound assumes that the low-bit
processing is independent of the length of the remaining high word.

## 2. Separating two labels in linearly many steps

Suppose two starts have different labels $(a,A)$ and $(b,B)$ after
$t$ steps, with $b>0$. We can add the same $2^t z$ to both starts,
choosing the bits of $z$ from low to high. Switching the next bit from
0 to 1 increases the current endpoints by $3^a$ and $3^b$ respectively.
Both increments are odd. We can therefore prescribe the right parity,
which determines the left parity, while preserving all earlier choices.

**Separation lemma.** In at most $4b+3$ additional steps we can arrange
labels $(a',A')$ and $(b',B')$ satisfying

$$
a'\ge b',\qquad A'-3^{a'-b'}B'\ne0.
$$

For $a=b$ the endpoints already differ. For $a>b$ the left endpoint
is a unit, so it differs from $3^{a-b}B$.

Suppose $g=b-a>0$. Put $U=3^g A-B$. The next common bit leaves this
difference unchanged before the next shortcut. With $\ell,r$ denoting
the chosen left and right parities, the shortcut gives the following
updates.

| $(\ell,r)$ | New $g$ | New $U$ |
|---|---:|---:|
| $(0,0)$ | $g$ | $U/2$ |
| $(1,1)$ | $g$ | $(3U+3^g-1)/2$ |
| $(1,0)$ | $g-1$ | $(U+3^{g-1})/2$ |
| $(0,1)$ | $g+1$ | $(3U-1)/2$ |

When $U$ is even we may choose either of the first two rows. Let
$q=\nu_2(3^g-1)$. We can make $U$ odd in at most $q$ steps.
If $2^{q+1}\nmid U$, halve until odd. Otherwise one $(1,1)$ step
gives valuation exactly $q-1$, and $q-1$ halvings suffice.

For odd $U$, take $(1,0)$ to decrease $g$. At $g=1$, the case $U=-1$
would give a common endpoint. The following path in $(g,U)$ avoids it.

$$
(1,-1)\to(2,-2)\to(2,-1)\to(1,1)\to(0,1).
$$

For odd $g$ we have $q=1$, and for even $g$ repeated factorization
of differences of squares gives $q=2+\nu_2(g)$. With initial gap
$G=b-a$ the total cost, including at most three extra steps for the
detour, is at most

$$
3G+\nu_2(G!)+3\le4G+3.
$$

The nonzero difference at this chosen time survives every further
common lift of the starts. Subsequent shortcuts may still merge them.

[`AlgebraSplit.orbit_split`](../../ConjectureLab/CollatzAlgebraSplit.lean#L271)
proves the case $u_t(x)<u_t(y)$ for any two nonnegative inputs.
It supplies $s\le4(u_t(y)-u_t(x))+3$ and $0\le z<2^s$ such that
$x+2^t z$ and $y+2^t z$ have equal odd counts and different endpoints
at time $t+s$.

## 3. A large submatrix at one input length

We use a special case of the [linear inverse routing theorem](linear-routing.md).
There is an absolute integer $C\ge1$ such that whenever $q\ge1$,
$h\ge Cq$ and $t\ge2h$, there are $2^q$ consecutive positive integers
$w$ whose first visits all take $t$ shortcuts with $h$ odd steps.
Every such $w$ in the block satisfies

$$
0\le 2^t-3^h w<2^{2h}.
\tag{2}
$$

In [`LinearRoute.windows`](../../ConjectureLab/CollatzLinearRouteWindows.lean)
take target 1 and starting residue 0. One block suffices. The
[earliest time](../../ConjectureLab/CollatzRouteAllocation.lean) and
[error exponent](../../ConjectureLab/CollatzRouteWindows.lean) are both
at most $2h$ by the [clock formula](../../ConjectureLab/CollatzInverseOffset.lean).
The [first-arrival condition](../../ConjectureLab/CollatzFirstFromAbove.lean)
keeps all earlier ordinary states above the target.

**Fixed-length construction.** Put $L=(1+2C)(12C+4)$. For integers
$d\ge L$, $j=\lfloor d/L\rfloor$, $k\ge4j$ and $M\ge W\ge12d$, let

$$
n=M+k,\qquad D_*=n+\lfloor\log_2 6^d\rfloor,\qquad N=2\cdot3^{j-1}.
$$

There exist $N$ distinct low $k$-bit words $a_1,\ldots,a_N$ and $N$
distinct high $M$-bit words $m_0,\ldots,m_{N-1}$. Each high word
starts with 1, and they agree on their top $M-W$ bits. The entries
$x_{\ell i}=2^k m_i+a_\ell$ satisfy

$$
\begin{aligned}
 \ell>i &\implies d(x_{\ell i})=d,\quad D(x_{\ell i})=D_*,\\
 \ell=i\ge1 &\implies d(x_{\ell i})>2d,\quad D(x_{\ell i})>D_*+d.
\end{aligned}
\tag{3}
$$

The second line allows nonarrival. We impose no condition for $\ell<i$.
Column 0 gives the common first-visit clock on every row. In each
subsequent column the change at row $i$ will give a pivot.

**Low words.** List the units $0<y_1<\cdots<y_N<3^j$ and set $y_0=0$
for use in the column construction. For each $\ell\ge1$, take a low
word $a_\ell$ with label $(j,y_\ell)$ as in Section 1.

**A block and its left neighbour.** Apply (2) with $q=2j$,
$h_0=2Cj$ and $t_0=2h_0$. The label at time $t_0$ is $(h_0,1)$
throughout a block of length at least $3^j$. Extend the block to the
left as long as the label stays the same, and denote the new left
endpoint by $p_0$. We have $1\le p_0<2^{t_0}$ because 0 has a
different label and $3^{h_0}p_0\le2^{t_0}$.

Apply Section 2 to $p_0-1,p_0$, shifting the whole block by the same
multiple of $2^{t_0}$. For some $s\le t_0+4h_0+3\le(12C+3)j$ and
$1\le p<2^s$, the labels at time $s$ are

$$
(a,u)\ \text{at }p-1,\qquad
(b,v)\ \text{throughout }[p,p+3^j-1].
$$

Indeed all points of the block start with the same label at $t_0$,
so the common lift changes all their endpoints equally. We have

$$
a\ge b\ge1,\qquad \Delta=u-3^{a-b}v,\qquad 0<|\Delta|<3^s,
$$

using $u<3^a$ and $v<3^b$ for the last bound.

**High words.** Set

$$
h=d-j-b,\qquad R=6d,\qquad f=\lfloor\log_2 3^d\rfloor,\qquad
t=M+f-s-R.
$$

The choice of $L$ gives $d\ge(1+2C)(j+s)$, hence $h\ge2C(j+b)$
and $s\le d$. Also $t\ge2h$. Apply (2) again with $q=2(j+b)$ and
these $h,t$. The block covers every residue modulo $3^{j+b}$. For
$i=0,\ldots,N-1$ choose $w_i$ from the block so that

$$
z_i=\frac{2^R w_i-v}{3^b},\qquad
m_i=\frac{2^s z_i+p-1-y_i}{3^j}
$$

are both integers. The two divisibility conditions combine into a single
congruence for $w_i$.

$$
2^R w_i\equiv v+3^b2^{-s}(y_i-p+1)\pmod{3^{j+b}}.
$$

Here $z_i>0$ since $v<3^b$ and $R=6d$.

**Length and common leading bits.** Substitution gives

$$
3^d m_i=2^{s+R}3^h w_i-2^s3^h v+3^{b+h}(p-1-y_i).
$$

By (2),

$$
|3^d m_i-2^{M+f}|
 <2^{s+R+2h}+2^s3^{b+h}+3^{b+h}(2^s+3^j)
 <2^{W-1},
$$

where $s,h\le d$, $3^d<2^{2d}$ and $W\ge12d$.
The centre $2^{M+f}/3^d$ lies strictly between $2^{M-1}$ and $2^M$.
For every multiple $b_0$ of $2^{W-1}$ the difference
$2^{M+f}-3^d b_0$ is a nonzero multiple of $2^{W-1}$. Thus no $m_i$
crosses such a boundary relative to the centre. This proves the
claimed bit length and agreement on the leading bits.

**First visits.** After $k$ shortcuts the entry in row $\ell$ and
column $i$ reaches

$$
3^j m_i+y_\ell=2^s z_i+p-1+y_\ell-y_i.
$$

For $\ell>i$ the low part $p-1+y_\ell-y_i$ belongs to the block.
The next $s$ steps end at $3^b z_i+v=2^R w_i$ with $b$ odd inputs.
They are followed by $R$ halvings and the path in (2). No visit is
possible through time $k+s+R$, since $x_{\ell i}\ge2^{n-1}$ and
$M-1>s+R$. This gives $d=j+b+h$ and
$D=k+s+R+t+d=D_*$.

For $\ell=i\ge1$ the endpoint after $k+s$ steps is
$3^{a-b}2^R w_i+\Delta$. The next $R$ parities agree with those of
$\Delta$. Since $|\Delta|<3^s<2^{2d}$, (1) forces more than $2d$
odd steps in this part alone. Any first visit with $d'>2d$ odd steps
needs at least $\log_2 x_{\ell i}+d'\log_2 3>n+f$ halvings, by the
affine lower bound. This proves (3). Any two columns differ on the row
indexed by the larger column index, so their high words are distinct.

## 4. Which low words can be distinguished at a fixed length?

Take $k\ge1$ and $0\le A,B<2^k$ with different labels at time $k$.
For any

$$
d\ge(1+2C)(5k+3),\qquad n\ge k+12d,\qquad
D_*=n+\lfloor\log_2 6^d\rfloor,
$$

there is a common high word $m$ of length $n-k$ with leading bit 1
such that

$$
\begin{aligned}
d(2^k m+B)&=d, & D(2^k m+B)&=D_*,\\
d(2^k m+A)&>2d, & D(2^k m+A)&>D_*+d.
\end{aligned}
$$

Either low word can play the role of $B$. The second line allows
nonarrival.

**Proof.** Apply the separation lemma. If the right odd count is zero,
the right endpoint is zero and the left odd count and endpoint are
positive, so the conclusion of the lemma already holds. We obtain
$k\le s\le5k+3$ and $0\le c<2^{s-k}$ such that $2^k c+A,2^k c+B$ have
labels $(a,u),(b,v)$ at $s$, with $a\ge b$ and
$0<|\Delta|=|u-3^{a-b}v|<3^s$.

Take $R=6d$, $h=d-b$, $f=\lfloor\log_2 3^d\rfloor$ and
$t=n+f-s-R$. Apply (2) with $q=\max(1,2b)$, since $h\ge Cq$ and
$t\ge2h$. Choose $w$ with $2^R w\equiv v\pmod{3^b}$ and put

$$
z=(2^R w-v)/3^b,\qquad m=2^{s-k}z+c.
$$

Then

$$
|3^d m-2^{n-k+f}|
 <2^{s-k+R+2h}+2^{s-k+1}3^d<2^{n-k-1}.
$$

The boundary argument of Section 3 gives the required bit length of $m$.
After $s$ shortcuts the right input reaches $2^R w$ and the left
input reaches $3^{a-b}2^R w+\Delta$. Equations (1) and (2) now give
the two bounds exactly as in (3).

Equal labels give identical answers on every common nonempty high word
by the affine lift. Thus, in this range of $n,d$, **the number of
distinct rows equals the number of distinct labels** for each of the
four tests and numerical outputs below. This is the minimum number of
states needed at the cut by a deterministic procedure reading the low
bits first with unrestricted transition tables. Different rows have
to be distinguished, and one state per row suffices. Distinctness
alone does not imply linear independence.

## 5. Rank and the computational model

For each of the four tests

$$
[d(x)=d],\qquad [d(x)\le d],\qquad [D(x)=D_*],\qquad [D(x)\le D_*],
$$

column 0 of (3) consists of ones. Subtract it from every other column.
Each column $i>0$ now has entry $-1$ in row $i$ and zeros in every
row $\ell>i$. Moving column 0 to the end gives an upper triangular
matrix with determinant $\pm1$. Thus the submatrix has rank $N$ over
every field.

Over $\mathbb R$ or $\mathbb C$ the same argument works for the
numerical values of $d(x)$ and $D(x)$ with nonarrival encoded by $-1$,
and for the capped values

$$
\min(d(x),d+1),\qquad \min(D(x),D_*+1).
$$

Indeed column 0 is a nonzero constant and each pivot after subtraction
is nonzero. More generally, any encoding that distinguishes the common
answer from all the exceptional values allowed by (3) works when the
common code is nonzero. If the common code is zero, the rank is still
at least $N-1$.

### Ordered bilinear trees

Consider a binary tree with one leaf for each input bit, in increasing
or decreasing order of significance. A leaf holds a vector depending
on its bit. Each internal node applies a bilinear map to its two child
vectors, and the output is a linear functional. The maps may vary
from node to node and with the input length. Parentheses are arbitrary.

Let $d=\lfloor n/100\rfloor$ with $n$ sufficiently large. Starting at
the root, follow the larger child until the number $w$ of leaves first
falls to at most $2n/3$. Then $n/3\le w\le2n/3$. The selected leaves
form an interval with $k$ less significant bits and $r=n-k-w$ more
significant bits outside it.

* If $k\ge n/6$, use (3) with this $k$, $M=n-k$ and $W=w$. The top
  $r$ bits are fixed, so all changes among the high words are confined
  to the selected interval.
* If $k<n/6$, then $r\ge n/6$. Use (3) at length $n-k$ with low width
  $w$, $M=W=r$ and the same $d$. Append $k$ low zeros to every input.
  Multiplication by $2^k$ preserves $d(x)$ and adds $k$ to every finite
  $D(x)$. The common ordinary time is again $n+\lfloor\log_2 6^d\rfloor$.

In both cases, the matrix with the bits of this interval on one side
and all other bits on the other contains the submatrix in (3) or its
transpose. With all outside bits fixed, the final output is linear in
the selected node's vector. Hence the rank is at most the dimension of
that node's space. Each of the tests and numerical outputs therefore
requires a node of dimension at least

$$
2\cdot3^{\lfloor\lfloor n/100\rfloor/L\rfloor-1}=2^{\Omega(n)}.
$$

Adding a homogeneous coordinate allows linear and constant terms in
the node maps. With a polynomial output of degree at most $e$, the
rank bound for a node of dimension $r_0$ becomes
$\binom{r_0+e}{e}$ by counting monomials. Any fixed positive degree
still forces exponential dimension. This covers squared norms and
real coordinates of conjugates. The argument gives no such bound for
rounding, thresholding or unrestricted nonlinear decoding. Nor does a
dimension bound measure the bit space of an arbitrary program.

### Complex exponential sums

Suppose one of these functions agrees on all $n$-bit inputs with

$$
\sum_{\ell=1}^m P_\ell(x)\lambda_\ell^x,\qquad
P_\ell\in\mathbb C[X]\setminus\{0\},\qquad \lambda_\ell\in\mathbb C^\times.
$$

Then $\sum_\ell(1+\deg P_\ell)\ge N$ for $d=\lfloor n/100\rfloor$
and sufficiently large $n$. At $x=2^k m'+a$, the exponential factor
splits as $\lambda_\ell^{2^k m'}\lambda_\ell^a$. Expanding the
polynomial in powers of $a$ gives rank at most $1+\deg P_\ell$ for
the whole term. Apply (3) with $k=\lfloor n/2\rfloor$ and $M=W=n-k$.
In particular a sum of pure exponentials requires exponentially many
terms even when the frequencies can be chosen anew at each length.
This counts terms in the expanded sum. A specially structured sum
might still have a short description or a fast evaluation algorithm.

## 5a. An explicit identity submatrix without the routing constant

For every integer $h\ge1$ and $n\ge19h$, take $d=4h$. There are a cut
$n=k+M$ and a common deadline $D_0$ for which the four matrices

$$
[d(x)=d],\qquad [d(x)\le d],\qquad [D(x)=D_0],\qquad [D(x)\le D_0]
$$

have a common identity submatrix of order **at least $2^{h-1}/(12h)$**.
The numerical matrices capped at $d+1$ and $D_0+1$ have full rank on
the same rows and columns over $\mathbb R$ and $\mathbb C$.

For the ordinary time we use the [terminal residue bound](residue.md).
For a first visit from $w$ with $t$ shortcuts and $h$ odd inputs,
[`integer_window`](../../ConjectureLab/CollatzResidueCeiling.lean) gives

$$
3^h w\le2^t<2\cdot3^h w.
$$

**Building the high words.** Construct odd units $w$ by inverse steps
$I_e$ from 1. First use $e=4$ to get 5. At each of the next $h-1$
levels use both unit choices with $1\le e\le6$. Of the three exponents
of the required parity exactly one gives a multiple of three, since 4
has order three modulo 9. The starts are distinct because $3w+1$
recovers both $e=\nu_2(3w+1)$ and the previous odd vertex as its odd
part. As in Section 1 these are first visits. This gives $2^{h-1}$
starts with $d(w)=h$ and $t\le6h$.

Put $j=3h$, $R=7h$ and write

$$
2^R w_i=3^j m_i+y_i,\qquad 0<y_i<3^j.
$$

Since $3^h w_i\le2^{6h}<3^{4h}$, the $w_i$ lie below $3^j$ and hence
the residues $y_i$ are distinct. They are all units. The quotients
$m_i$ are positive and distinct because $2^R>3^j$. Moreover
$m_i<2^{13h}/3^{4h}<2^{7h}$.

For each fixed $t$, at most two bit lengths occur among the $m_i$.
Indeed the quotients before rounding lie in

$$
\left(\frac{2^{R+t-1}}{3^{j+h}},\frac{2^{R+t}}{3^{j+h}}\right],
$$

and taking an integer part above 1 preserves the leading bit position.
Choose a common $t$ and bit length $M$. There are at most $12h$ such
pairs, giving the claimed number of starts. For the two odd-count
tests alone, one may omit the strict terminal residue bound and use
all $7h$ possible lengths and $6h$ times to get the weaker bound
$2^{h-1}/(42h^2)$.

**Separating the diagonal.** Take $k=n-M\ge12h=4j$ and low words
$a_\ell$ with labels $(j,y_\ell)$. After $k$ shortcuts the entry
$x_{\ell i}=2^k m_i+a_\ell$ reaches $2^R w_i+y_\ell-y_i$.
On the diagonal the odd count is $d=4h$ and the ordinary first visit
takes $D_0=k+R+t+d$ steps.

Off the diagonal, $0<|y_\ell-y_i|<3^j<2^{5h}$. Equation (1) forces
more than $h$ additional odd inputs in the next $R$ shortcuts.
No earlier visit is possible because $w_i>1$ and
$2^R w_i+y_\ell-y_i>2^R$. Thus $d(x_{\ell i})>d$.

For the ordinary time, $3y_i<2^R w_i$ since $y_i<2^{5h}$ and $R=7h$.
For $\ell\ne i$ we obtain

$$
3^{d+1}x_{\ell i}\ge 2^k 3^{h+1}(2^R w_i-y_i)
 >2^{k+R}\,2\cdot 3^h w_i>2^{k+R+t}.
$$

The affine lower bound shows that any first visit needs more than
$k+R+t$ halvings and hence more than $D_0$ ordinary steps. All four
submatrices are identity matrices. Capping the numerical answers gives
$(d+1)J-I$ and $(D_0+1)J-I$, where every entry of $J$ is 1. Both are
invertible for every positive size over $\mathbb R$ and $\mathbb C$.

**Four choices per level.** For $4\mid h$, $h>0$ and $n\ge26h$, the
same construction gives order at least $2^{2h-3}/(16h)$ for
$d=21h/4$ and some common deadline. After the first step use the four
unit exponents in $1\le e\le12$. In increasing order they are bounded
by $4,6,10,12$, respectively. Pair each word of choice indices with
the word obtained by replacing every index $i$ by $5-i$. The sum of
the two shortcut times is at most $8+16(h-1)$. Thus at least
$4^{h-1}/2$ starts have $t\le8h$.

Set $j=17h/4$ and $R=9h$. The inequalities $3^7>2^{11}$ and
$3^{17}<2^{28}$ give

$$
2^{8h}<3^{h+j},\qquad 3^j<2^{7h},\qquad
m_i<2^{17h}/3^{h+j}<2^{9h}.
$$

Consequently $k\ge17h=4j$. The same argument applies with at most
$8h$ choices of time and two bit lengths per time. Taking
$h=4\lfloor n/104\rfloor$ for $n\ge104$ yields order
$\Omega(2^{n/13}/n)$ on one cut. By the factorization in Section 5,
this also bounds the number of terms in an exact sum of pure complex
exponentials for these tests or capped answers.

## 6. Scope of the algebraic obstruction

**Algebras of the two branches.** The matrices

$$
E=\begin{pmatrix}1&0\\0&2\end{pmatrix},\qquad
O=\begin{pmatrix}3&1\\0&2\end{pmatrix}
$$

represent the two shortcut branches by fractional linear maps. The
commutator $EO-OE=-E_{12}$ is nonzero and has square zero. Thus their
algebra cannot embed in the real division quaternions or octonions,
whose multiplicative norms are positive definite. This observation
alone puts no restriction on encoding words by semigroup products.
The split quaternions are isomorphic to $M_2(\mathbb R)$, with reduced
norm given by the determinant. For a word of length $t$ with $j$ odd
steps that norm is $2^t3^j$ regardless of the order of the branches.
It cannot select the parity word. Section 5 addresses the stronger
question of computing the answer from the **input bits**, including
nonassociative products with a prescribed choice of parentheses.

**Filtering paths by roots of unity.** For a word $e$ of length $t$
with odd positions $s_1<\cdots<s_j$ numbered from zero, put

$$
B_e=\sum_{i=1}^j 3^{j-i}2^{s_i}.
$$

The equation $3^j x+B_e=2^t y$ specifies a path with this word. Indeed,
for $t>0$ reduction modulo two forces the first parity. Apply that
branch, divide out a factor of two and repeat. Taking $y=4$ gives
a first visit to 1 two halvings later, as in the [inverse census](census.md).
For a proposed $j$, the [first-visit formula](residue.md) gives the
candidate $t=\lceil\log_2(x3^j)\rceil-2$, handling $x=1,2$ separately
and discarding impossible lengths.

A roots-of-unity filter with modulus larger than every absolute error
$|3^j x+B_e-2^t y|$ tests equality exactly. Direct summation still
ranges over $\binom{t}{j}$ words. An exact sum of terms separable across
a given bit cut needs at least the rank at that cut. This argument
does not rule out other ways to exploit the phases.

For operator approaches see the preprints
[Leventides and Poulios, Koopman Operators and the $3x+1$-Dynamical System](https://arxiv.org/abs/2010.12987)
and [Neklyudov, Functional analysis approach to the Collatz conjecture](https://arxiv.org/abs/2106.11859),
and the local [balance equations and Green function](balance.md).
The rank bounds here concern finite representations of the first-visit
answers. They give no obstruction to analytic methods in general and
do not exclude further cycles or escape.
