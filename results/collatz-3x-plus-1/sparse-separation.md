# Dyadic near returns of short parity descriptions

Let $T(2z)=z$ and $T(2z+1)=3z+2$. Take integers $x>0$, $t,r\ge0$, and write
$$
p=t+r>0,\qquad y=T^t x,\qquad X=2^r x,\qquad
u=\#\{0\le i<t:T^i x\text{ is odd}\}.
$$
The comparison is between $y$ and $X$. The extra $r$ enters only in the target and in $p$. All parities refer to the $t$ true shortcut steps. We make no record assumption on $(p,u)$.

For a fixed $L\ge1$, a block is a positive integral power of a word of length at most $L$ and at least one. Let $k$ be the number of blocks in any cover by concatenation. A short return means $T^{i+q}x=T^i x$ with $1\le q\le L$ and $0\le i\le t-q$.

## Separation and the exceptional case

**Theorem 1.** For all integers $L,D\ge1$ there is $C_0=C_0(L,D)$ with the following property. If
$$
C_0\,2^k<p^D \tag{1}
$$
and either there is no short return or $x>2\cdot3^L$, then
$$
\operatorname{sgn}(y-X)=\operatorname{sgn}(3^u-2^p),
\qquad |y-X|>\frac{X}{32p^{15}}. \tag{2}
$$

For arbitrary $x>0$, put $C=\max(C_0,(2\cdot3^L)^D)$. If
$$
C\,2^k<p^D,\qquad |y-X|\le\frac{X}{32p^{15}}, \tag{3}
$$
then $y=X$ and $T^q x=x$ for some $1\le q\le L$. In particular a transient entering a short cycle cannot give (3).

For each fixed positive integer $A$, take $D=A+1$. Then $k\le A\log_2 p$ and $p>C$ imply the size condition in (3). A least cycle of period $p>L$ would fail the conclusion when $r=0$. Thus the bound on sparse cycles also holds for the indicated interval of near returns.

If there is no short return or $x>2\cdot3^L$, taking $C_0 2^k<t^D$ gives (2) simultaneously for every $r\ge0$. In particular the number of nonnegative integers $r$ for which $T^t x>2^r x$ is exactly
$$
\max(0,1+\lfloor u\log_2 3\rfloor-t).
$$
For $u>0$ this follows from irrationality of $\log_2 3$ by unique factorization. For $u=0$ both sides are zero since $t>0$.

**Status and constants.** Theorem 1 has an **unconditional, effective**
choice of $C_0$ for arbitrary $L,D$. See the
[height-increment proof, §3.1](sparse-height-increments.md) based on
the published interval theorem of Evertse and Ferretti. It also gives
a sharper criterion, (5) there, in terms of the number of blocks.
The [time-scale argument](sparse-time-scales.md) explains how bounds
on the *number* of exceptional scales can be used without locating
their last member. Theorem 2 below has a weaker elementary size
criterion independent of the subspace theorem.

Here is a separate proof of (1)–(3) with a different constant.
The [classical subspace theorem argument](sparse-blocks.md) supplies
an integer $W\ge0$ such that a word of at most $4D$ blocks starting
at any $0<z\le2^m$ without a short return has length at most $W+2m$.
An algorithm to obtain **this particular $W$** is conditional on the
[effective estimate](effective-sparse-blocks.md) with $\delta=1$ and
no excluded odd primes, using the rational-point case of Theorem A of
the [OpenAI preprint of 11 December 2026](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).
Its external proof has not been independently verified here. Given
any such $W$, one may take
$$
C_0=8\left(4\big(18(21+W)\big)^2\right)^D. \tag{4}
$$

## A small input forced by a near return

We use the [uniform two-logarithm estimate](approximations.md), whose [Lean proof](../../ConjectureLab/LogTwoThreeCertificate.lean) supplies
$$
1\le 16p^{15}|p\log 2-u\log 3|
$$
with natural logarithms. Put $a=p^{15}$, $A=2^t y$, $B=3^u x$, $Z=2^p x=2^t X$. Affine composition gives $B\le A$.

If $3^u>2^p$, apply $\log z\le z-1$ to $z=3^u/2^p$. This gives $2^p+16a\,2^p\le16a\,3^u$, and hence $y-X\ge X/(16a)$. Equality of the two powers is impossible since $p>0$.

Suppose $3^u<2^p$. Applying the same inequality to the reciprocal gives $3^u\le16a(2^p-3^u)$, hence
$$
Z\le17a(Z-B). \tag{5}
$$
We claim that
$$
32aX\le32ay+X
\quad\Longrightarrow\quad
T^i x<16p^{16}\text{ for some }0\le i<t. \tag{6}
$$
Indeed, if all true inputs are at least $m=16p^{16}$, then
$$
\frac BA=\prod_{z\ \mathrm{odd\ input}}\frac{3z}{3z+1}
\ge 1-\frac{u}{3m+1}.
$$
The product counts occurrences. The inequality follows by induction on the number of factors from $(1-b)(1-c)\ge1-b-c$ for $0\le b,c\le1$. Equivalently one can use the [integer discrepancy inequality](../../ConjectureLab/CollatzMarkerCharge.lean). Since $u\le p$, this yields
$$
48a(A-B)\le A.
$$
Together with (5) it forces $A<Z$. In fact, $A\ge Z$ would imply $48a(A-B)\ge48a(A-Z)+(48/17)Z>A$. Now the left hand side of (6) gives $32a(Z-A)\le Z$, so
$$
\frac{Z}{17}\le a(Z-B)=a(Z-A)+a(A-B)
\le\frac{Z}{32}+\frac{A}{48}<\frac{Z}{17},
$$
a contradiction.

## Two parts of the word with slack at the join

Write $D'=2D$. For any part of the word with $j$ blocks, length $n$, initial input at most $2^m$ and no short return, the grouping argument gives
$$
(n+m+W)^{D'}\le 2^j(3(m+W))^{D'}. \tag{7}
$$
Indeed, after $v$ steps the state is at most $2^{m+v}$. The next group of at most $2D'=4D$ blocks increases $v+m+W$ by a factor at most three. Use at most $\lfloor j/(2D')\rfloor+1$ groups and $3\le2^2$.

Suppose there is no short return. Take a cut $s\le t$ with $z=T^s x\le 2^b$ and allow $X\le2^q y$ for any $q\ge0$. The two parts of lengths $s$ and $n=t-s$ admit covers by $i,j$ blocks with $i+j\le k+3$. A cut affects at most one original block, and each of its two parts consists of whole copies and at most one fragment after a cyclic rotation. We have
$$
2^r x\le 2^q y\le 2^{n+b+q},\qquad
r\le n+b+q,\quad x\le2^{n+b+q}.
$$
Apply (7) first to the suffix with $m=b+q$, then to the prefix with $m=n+b+q$. Since $p\le2(s+n+b+q+W)$, this yields
$$
p^{2D}\le 2^{k+3}\big(18(b+q+W)\big)^{2D}. \tag{8}
$$
This is the [two-part argument](../../ConjectureLab/CollatzSparseJoin.lean) with $q$ extra bits available at the join.

Failure of (2) on the decreasing side gives (6) and $X\le2y$. Use $q=1$ and $b=4+16(\lfloor\log_2 p\rfloor+1)$. Then $16p^{16}\le2^b$. The elementary estimate $(\lfloor\log_2 p\rfloor+1)^2\le4p$ follows by checking $(n+1)^2\le4\cdot 2^n$ for $n=0,1,2$ and then by induction. Therefore
$$
(18(b+1+W))^2\le 4\big(18(21+W)\big)^2 p.
$$
Cancel $p^D$ from (8) to obtain $p^D\le C_0 2^k$, contradicting (1).

## Short returns

If a short return occurs, the endpoint $y$ itself has a period $q\le L$. Composing that period gives $(2^q-3^v)y=c$ with $v$ odd inputs and $0\le c\le3^q$. The coefficient is nonzero and must be positive. Thus $y\le3^L$. If $x>2\cdot3^L$ we have $2y<X$, and $B\le A<Z$ gives (2).

Under (3) a short return must occur by the case already proved. Closeness gives $X\le2y\le2\cdot 3^L<p\le32p^{15}$. Since $x,y$ are integral, (3) gives $y=X$. Now $T^r y=x$, so the period of $y$ is also a period of $x$. This completes the proof of Theorem 1.

## An explicit criterion without the subspace theorem

A **periodic piece** can end in a partial copy of its pattern. Let $J$ be the number of pieces containing at least one odd input in any cover by periodic pieces of periods at most $L$. Put $\alpha=\log_2 3$.

**Theorem 2.** Without a short return, if (2) fails, then
$$
(\alpha-1)p\le
2\left(\alpha^{J+1}-1\right)
\left(16\log_2 p+\alpha L+5\right). \tag{9}
$$
For $L=1$ one can replace $J+1$ by the number of maximal runs of ones. The latter can be at most $\lceil k/2\rceil$ after merging adjacent constant blocks. For $x>2\cdot3^L$, the implication holds even if the no-short-return hypothesis is omitted, by the preceding section. If $2\cdot3^L<32p^{15}$ and the strict reverse of (9) holds, any endpoint with $|y-X|\le X/(32p^{15})$ forces $y=X$ and a period at most $L$ at the start.

For context, see Simons and de Weger, [*Theoretical and computational bounds for m-cycles of the 3n+1-problem*](https://doi.org/10.4064/aa117-1-3), for the study of exact cycles with a prescribed number of local minima. Here the endpoints need only satisfy the one-sided inequality in (6) on the decreasing side. The proof also allows pieces of mixed parity and an extra dyadic factor.

**Proof.** Write $h(z)=\log_2(3^L(z+1))$ and $\beta=\alpha-1$. A periodic piece starting at $z$ with length $n$ satisfies $n\le h(z)$ in the absence of a short return. To see this, for a pattern of length $b\le L$ with $v$ ones and affine offset $c$, the [periodic prefix formula](periodic-jumps.md) gives $2^n\mid (3^v-2^b)z+c$. A nonzero integer here has absolute value at most $3^L(z+1)$. If the integer is zero, $n\ge b$ would give a short return, while $n<b$ gives $n\le h(z)$ directly.

For a single even input, $Tz+1\le z+1$. For a single odd input, $Tz+1=(3/2)(z+1)$. Thus an entire piece with $w$ odd inputs increases $h$ by at most $\beta w$. If $w>0$, then $w\le n\le h(z)$, so the final $h$ is at most $\alpha h(z)$. If $w=0$ the final $h$ is at most $h(z)$. Summing the resulting geometric progression, any part starting at $z$ and ending at $z'$ with $j$ pieces containing ones and $v$ odd inputs satisfies
$$
h(z')\le\alpha^j h(z),\qquad
\beta v\le(\alpha^j-1)h(z). \tag{10}
$$

Failure of (2) implies (6) and $X<2y$. Take a minimum $m$ of the true states, including both endpoints. Then $m<16p^{16}$. The cut at $m$ gives two covers with counts $J_1,J_2$ of pieces containing ones. Since substrings are periodic pieces, $J_1+J_2\le J+1$. For constant runs, a minimum cannot be strictly inside a run of ones, which is strictly increasing. Thus after merging adjacent equal runs the sum of the counts is exactly the number of maximal runs of ones.

Now $h(x)\le h(y)+1\le\alpha^{J_2}h(m)+1$, since $x\le X<2y$. Apply the second estimate of (10) to both parts and add. This gives
$$
\beta u\le(\alpha^{J_1+J_2}-1)(h(m)+1).
$$
Each step has $2Tz\le4^e z$, where $e$ is its parity bit. Thus $2^p x<2^{t+1}y\le 2\cdot4^u x$, giving $p\le2u$. Finally $m+1\le16p^{16}$ by integrality, so $h(m)+1\le16\log_2 p+\alpha L+5$. This proves (9) and its version for constant runs.

**An integer criterion.** Write $N=J+1$ for $L>1$. At $L=1$ take $N$ to be the number of runs of ones. With
$$
B(L,p)=16(\lfloor\log_2 p\rfloor+1)+2L+5,
$$
the strict inequality
$$
4\cdot8^N B(L,p)<5^N p \tag{11}
$$
is enough to guarantee (2) if there is no short return or if $x>2\cdot3^L$. In fact $3/2\le\alpha\le8/5$ by $2^3\le3^2$ and $3^5\le2^8$. If (2) fails, (9) then implies $5^N p\le4\cdot8^N B(L,p)$. Any upper bound on $N$ may be used in (11). For instance, if $L>1$ then $N\le k+1$ when each block is taken as one piece. This test only uses powers of integers and the bit length of $p$.

## Formal scope

[CollatzSparseSeparation.lean](../../ConjectureLab/CollatzSparseSeparation.lean) formalizes Theorem 1 in the `ConjectureLab.Collatz.Sparse` namespace. The input `GroupBound l (2*(2*d)) W` makes the dependence of (4) on a group bound explicit.

* `small_of_close` and `increasing_separated` contain the arithmetic of the two sides.
* `GroupBound.slack_closed` and `GroupBound.slack_polynomial` allow an arbitrary nonnegative integer $q$ at the join. `GroupBound.almost_closed` specializes to $q=1$.
* `GroupBound.separation` and `GroupBound.large_separation` give (2). `GroupBound.near_period` takes the extra hypothesis $2\cdot3^L<32p^{15}$.
* `RationalCase.separation` and `RationalCase.near_period` give existence of the constants using the explicit rational subspace theorem premise of the project.

[CollatzSparsePieceScale.lean](../../ConjectureLab/CollatzSparsePieceScale.lean) handles Theorem 2 in the `ConjectureLab.Collatz.PieceScale` namespace. Its `Marked` predicate counts one for each periodic piece containing an odd input and zero for the other pieces. `Marked.cut_min` proves the split with one extra piece allowed for $L>1$ and no loss for $L=1$. `Marked.critical` proves (9), including the sharper exponent for constant pieces, in natural logarithms after multiplication by $\log 2$. `integer_bound` and `Marked.integer_separation` give (11). Choosing the cover of maximal constant runs and bounding the number of runs of ones by $\lceil k/2\rceil$ are elementary word arguments in the text.

`cover_separation` and `blocks_separation` accept the full piece or block count as a convenient upper bound. `Marked.near_period` and `blocks_near_period` give the exact equality and short period from (11), the relative closeness assumption and $2\cdot3^L<32p^{15}$. These implications have no subspace theorem premise.

The assertions concern sparse descriptions only. They do not exclude all cycles or divergence.
