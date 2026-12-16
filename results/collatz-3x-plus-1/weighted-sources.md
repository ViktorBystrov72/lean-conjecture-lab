# Weighted counts of integer Collatz sources with unrestricted height

[One-octave bounds](octave-pressure.md) ·
[Physical bands and fourth moments](two-sided-bands.md) ·
[Sparse period counts](sparse-period-census.md)

Let $Y_0,\ldots,Y_{n-1}$ be distinct consecutive positive odd inputs,
so $2^{v_i}Y_{i+1}=3Y_i+1$ with $v_i\ge1$. Write

$$
 m=\min_{i<n}Y_i,\qquad
 \gamma=\log_2 3,\quad\theta=\gamma-1,\qquad
 Y_i=m\,2^{d_i+\phi_i},\quad d_i\in\mathbb Z_{\ge0},\quad 0\le\phi_i<1 .
$$

We give lower bounds on the fraction of inputs above $2m$ and on
the mean loss of reciprocal mass

$$
 f_n=\frac1n\sum_{i<n}[d_i>0],\qquad
 D_n=\frac1n\sum_{i<n}\ell_i,\qquad
 \ell_i=(1-2^{-d_i})2^{-\phi_i}.
$$

For a family with $n\to\infty$ we use the sole growth condition

$$
                 \limsup\frac{\ln m}{\ln n}\le a.                \tag{1}
$$

No upper bound is imposed on the largest input, the levels or the
length of any excursion. The constants obtained here are ineffective.

## 1. The result and its inputs

The strongest estimates here use the eight- and three-bit blocks of
§8. The last two columns follow from the loss estimate under the
additional path or cycle hypotheses stated just below.

| $a$ | $\liminf f_n$ exceeds | $\liminf D_n$ exceeds | $\limsup mg/n$ below | $\limsup m/m_{\rm bal}$ below |
|---:|---:|---:|---:|---:|
| 5.116201 | 0.088325 | 0.034776 | 0.228857 | 0.951789 |
| 3 | 0.189112 | 0.073571 | 0.215926 | 0.898009 |
| 2 | 0.333701 | 0.124433 | 0.198972 | 0.827500 |

Here $g=T\ln2-n\ln3$ when the enclosing path makes $T$ divisions
and $n$ odd departures. The third bound applies if $g>0$ and the
last state is at least the first. The last column applies to simple
positive cycles, with $m_{\rm bal}$ the minimum of the rational
cycle with the same counts and the lower mechanical division
schedule. On cycles $e^g-1$ may also replace $g$.

For these paths or cycles, the first row follows from the journal
result of [Bondareva, Luchin and Salikhov, Theorem 1, p. 18](https://doi.org/10.22405/2226-8383-2018-19-1-15-25).
The second uses [Chudnovsky's preprint, Theorem 11.1 and Corollary 11.5](https://arxiv.org/abs/2610.28079v1)
as a separate input. In particular the second row only needs
$m=O_\eta(n^{3+\eta})$ for every fixed $\eta>0$. We have not
checked the external Lean development. The third row has (1) at
$a=2$ as an additional hypothesis. See [the growth deduction](octave-pressure.md#7-diophantine-inputs-and-constants).
The compression and rotation arguments needed for the last two
columns are recalled in §7.

The four-interval method comes from Lyapunov Weaver,
[Source counts and additive expansion for narrow Collatz cycles, rStation 145 v1](https://rstation.ai/problems/collatz/papers/145/v1),
especially §§4–5 and 10, here denoted by [W]. It uses the integral
Subspace Theorem in the form stated by [Bilu, Theorem 2.3](https://arxiv.org/abs/0907.2098).
The use of actual odd levels and the comparison with the balanced
cycle follow [Weaver, rStation 210, §§2–7](https://rstation.ai/problems/collatz/papers/210).
These two rStation papers are research manuscripts. For finite paths
see also [Rozier and Terracol, Theorem 4.2 and Corollaries 4.3–4.4](https://arxiv.org/abs/2502.00948v5).

We apply the placement and separation of [W] with **no fixed strip**.
Cutting a word with arbitrary levels at predetermined odd indices
would not ensure the required size bound for a segment numerator.
Instead we choose the first and last low inputs inside each of four
intervals. The skipped high runs and the lifts of the final partial
word are paid for explicitly. Inside each retained interval a local
fourth moment, with a telescoping weight for the number of early
ones, controls the whole language. This also permits phase-dependent
weights for $\ell_i$.

## 2. Initial phase and binary positions

It suffices to prove the bounds along subsequences with $m\to\infty$.
For bounded $m$ we have $f_n\to1$ by distinctness and $D_n\to1/(2\ln2)$
by the phase argument of §7.

Choose a fixed sufficiently small $\epsilon>0$. Set
$$
 b=\left\lceil\frac{4+\epsilon}{3+\epsilon}\log_3 m\right\rceil,
$$
and consider windows of $b+1$ inputs beginning at a low input
($d_0=0$). Reindex each such window from zero. Define
$$
 P_0=0,\quad P_i=\sum_{j<i}v_j,\quad
 A_i=\sum_{j<i}\log_2(1+1/(3Y_j)),\qquad
 M_i=\lfloor\phi_0+i\gamma+A_i\rfloor .
$$
We have $P_i=M_i-d_i$, $M_0=0$, $0\le A_i\le b/m$ and
$M_i-M_{i-1}=1+r_i$ with $r_i\in\{0,1\}$. In particular
$$
 \phi_i=\phi_{i-1}+\theta+(A_i-A_{i-1})-r_i,\qquad
 M_j-M_i=(j-i)\gamma+O(1).                                    \tag{2}
$$
The shortcut parity word has ones at the strictly increasing
positions $P_i\le M_i$. We call $M_i$ the deadline of this one.
Equivalently the number of ones up to any position is at least
the number of deadlines up to that position. Equality of a one
with its own deadline is exactly the low-input condition.

For any fixed finite partition of the phase interval, the number
of possible schedules $(M_i)$ together with the cells of all phases
is $\exp(o(b))$. Indeed, divide the possible $\phi_0$ into $b$ equal
intervals and use a representative of each. Except when its rotation
by $i\theta$ lies within $1/b+b/m$ of a boundary (including zero),
both the integer part and the cell are fixed. The number of exceptional
indices is $o(b)$ uniformly in the representative. The same elementary
rotation argument gives, uniformly on every interval of $L\le b$
indices, a count $L|J|+o(b)$ for each fixed phase interval $J$.
To see uniformity, the nonconstant Fourier modes have bounded
geometric sums independent of starting angle. Approximate upper and
lower bounds for fixed intervals by trigonometric polynomials and
then use arbitrarily small fixed neighbourhoods for moving endpoints.
This argument permits all rounding ambiguities. In particular it
requires no lower bound on $\|j\gamma\|$ at the chosen depth.

The source congruence is
$$
        Y_0\equiv-\sum_{i=0}^{b}3^{-i-1}2^{P_i}\pmod{2^{P_b+1}}. \tag{3}
$$
It follows from the affine expansion through the first $b$
transitions and the fact that $Y_b$ is odd. Inverses of three
are taken in the indicated binary residue ring. Write
$K=M_b+1$, $q=\lfloor K/(4+\epsilon)\rfloor$. Thus
$K-q\ge\log_2m$. Our sources in $[m,2m)$ have distinct residues
modulo $2^K$, and divided by $2^K$ they lie on a circular interval
of length at most $2^{-q}$.

## 3. Four intervals and all skipped positions

Put
$$
       I=\lfloor3\epsilon q/\gamma\rfloor,\qquad
       L=\lfloor(1-\epsilon)q/\gamma\rfloor .
$$
Take four consecutive disjoint intervals of $L$ odd indices each,
starting at $I$. They fit inside $1,\ldots,b$, with margins of
order $\epsilon q$ at both ends. In each interval that contains
a low position, fix its first and last such positions $i,j$.
Retain positions $i+1,\ldots,j$ as a free segment, starting after
the one at $P_i=M_i$ and ending at $P_j=M_j$. For zero or one low
there is no nonempty free segment in that interval. Also fix the
last low position in the full window. There are polynomially many
choices of these indices.

After fixing all the other binary positions, the four free segments
can be enlarged to independent sets of words. The binary times in
one of them are $M_i+1,\ldots,M_j$. Enforce the indicated endpoint,
the number $j-i$ of ones and the deadline inequalities throughout.
All phase-dependent weights will be replaced by upper bounds fixed
by the schedule and the chosen phase cells. Products of these upper
bounds still apply when the enlarged family contains unrealizable
words.

### 3.1. The price of gaps and the terminal lifts

Let $s$ be the total number of odd indices in $1,\ldots,b$
outside the retained segments. These form a bounded number of gaps.
Each starts after a low input and ends at a low input, except for
a possible final suffix consisting entirely of highs. Among the
$s$ indices all but $O(\epsilon b+1)$ are high, because inside
the four intervals only their first low positions can be omitted.
The implicit constants here and in bounds of the form $O(\epsilon b)$
below are bounded as $\epsilon\downarrow0$.

Put
$$
             G=\gamma\ln\gamma-\theta\ln\theta .
$$
For an internal gap of $h$ inputs, their positions can be chosen
in at most $\binom Nh$ ways with $N=\gamma h+O(1)$ binary slots.
Writing $x=1/\theta$ gives $\binom Nh\le x^{-h}(1+x)^N=O(e^{Gh})$.
For a final suffix of $h$ highs let $N=M_b-M_{b-h}$. If $d_b=d$,
there are at most $\binom{N-d}{h}$ choices and (3) requires **all**
$2^d$ lifts modulo $2^K$. Their total number is bounded by
$$
 \sum_{0\le d\le N-h}2^d\binom{N-d}{h}
 \le x^{-h}(1+x)^N\sum_{d\ge0}(2/(1+x))^d=O(e^{Gh}).             \tag{4}
$$
Here $x>1$. Empty gaps cost one. Multiplying over gaps costs
$O(e^{Gs})$ including the lifts.

We use one of two weights. For occupation, give each high a factor
$z$ with $0<z<1$ and each low a factor one. The omitted indices
supply at most $\exp(s\ln z+O(\epsilon b+1))$. For the reciprocal
loss use $\exp(-t\ell_i)$ at every index, $t>0$. Since every high
has $\ell_i\ge2^{-\phi_i}/2$, (2) and the uniform phase estimate
on each gap give at most
$$
              \exp\big(-ts/(4\ln2)+O(\epsilon b+1)+o(b)\big).
                                                                    \tag{5}
$$
The possible omitted low inputs have been paid for in the error.
We write $J=\ln z$ or $J=-t/(4\ln2)$ respectively.

### 3.2. Grid collisions in a retained segment

For a segment $i+1,\ldots,j$ put $v=M_i+1$, $m'=K-v$ and $n'=j+1$.
Its contribution in (3), divided by $2^K$ and taken modulo one, is
$R/2^{m'}$, where
$$
 B=\sum_{a=i+1}^j3^{j-a}2^{P_a-v},\qquad
 R=[-3^{-n'}B]_{2^{m'}},\qquad S=(3^{n'}R+B)/2^{m'}.
$$
The brackets give the least nonnegative residue. The upper deadline
bound implies $B\ll b\,3^{j-i}$. Indeed
$P_a-v\le\gamma(a-i)+O(1)$. This is where cutting after an actual
low input is important. By placement, for some fixed $\delta>0$
depending on $\epsilon$ and for large $K$,
$$
 \gamma(j-i)+\delta K\le \min\{q,m',\gamma n'\}.                 \tag{6}
$$
For $q$ use $j-i\le L$, for $m'$ the unused right margin beyond $j$,
and for $\gamma n'$ the left margin before $i$. These inequalities
are still valid for shortened segments.

Replace each contribution by its grid index
$\lfloor2^qR/2^{m'}\rfloor\bmod 2^q$. A pair-sum collision of four
indices forces an **ordinary** equality $B_1+B_2=B_3+B_4$ for all
sufficiently large $K$. Here are details of the separation step,
adapted from [W, §4]. Write $\Delta U=U_1+U_2-U_3-U_4$. For the
same bounded integer $l$ in both coordinates, set
$$
 b_0=\Delta R-l2^{m'},\qquad a_0=\Delta S-l3^{n'},\qquad
                  2^{m'}a_0-3^{n'}b_0=\Delta B .
$$
The grid condition gives $|b_0|\le4\cdot2^{m'-q}$. If $\Delta B$
is nonzero, (6) rules out a zero coordinate, since
$|\Delta B|\ll b\,3^{j-i}$. Apply the integral Subspace Theorem
to $(x_1,x_2)=(2^{m'}a_0,3^{n'}b_0)$, with the forms
$x_1-x_2,x_2$ at infinity and the two coordinate forms at $2,3$.
The product is at most
$$
       |\Delta B|\,|b_0|\,2^{-m'}\ll b\,2^{-\delta K}.
$$
The vector norm is $\exp(O(K))$. The theorem places all sufficiently
large solutions on finitely many rational lines. But
$|x_2|\ge3^{n'}$ and (6) imply $x_1/x_2\to1$ uniformly. The only
persistent line is the diagonal, contradicting $\Delta B\ne0$.
This proof needs no primitivity hypothesis. It is the ineffective
step of the argument.

For a nonnegative weighted distribution on the grid, the normalized
fourth moment of its Fourier transform is the weighted count of
pair-sum collisions. The four grid remainders together cost fewer
than four cells, so a source interval as above requires at most six
grid sums after translation by all fixed terms. Fourier inversion
and Hölder bound the total retained weight by six times the product
of the four fourth roots of the weighted collision counts. Missing
segments have point mass one. In view of (6), we may bound each
collision count using $B_1+B_2\equiv B_3+B_4\bmod 2^{M_j-M_i}$.
The equality-to-congruence step is just an upper bound. The next
section evaluates such upper bounds with restricted sets of bits.

## 4. A local fourth moment with a varying number of early choices

Take a fixed block of $l$ consecutive binary times inside a retained
segment. Write $a_t=1$ at a deadline and $a_t=0$ otherwise, with
$0\le t<l$ in relative time. At the block entrance let $c$ be the
number of ones already read minus the number of deadlines passed.
For a word $x=(x_0,\ldots,x_{l-1})\in\{0,1\}^l$ put
$$
 c_0=c,\qquad c_{t+1}=c_t+x_t-a_t .
$$
Use only words for which all $c_t\ge0$. A one at $t$ is early
exactly when $a_t=0$ or $c_t>0$. For a legal word this is equivalent
to $x_t=1,\ c_{t+1}>0$. At a deadline with $c_t=0$, a one is
mandatory and coincides with its deadline. The state $c$ may be
arbitrarily large.

For given $r>0$ and positive upper weights $h_t$ for early ones set
$$
 \begin{aligned}
  w_c(x)&=r^{c_l-c}\prod_{\substack{t:x_t=1\\c_{t+1}>0}}h_t,\\
  B_l(x)&=\sum_{t:x_t=1}2^t\,3^{-\sum_{u<t}x_u}\pmod{2^l},\\
  E_c&=\sum_{s\bmod2^l}
        \left(\sum_{x,y:\ B_l(x)+B_l(y)=s} w_c(x)w_c(y)\right)^2,\\
  L(a,h,r)&=\tfrac14\ln\max_{0\le c\le l} E_c .
 \end{aligned}                                                    \tag{7}
$$
The inner sums use ordered pairs of admissible words. For every
$c\ge l$ the same words and weights occur as for $c=l$. Indeed the
state stays positive before the last bit, even if every preceding
bit was zero, and $c_l-c$ is independent of $c$. The factor involving
$r$ telescopes over the whole segment, whose two boundary states
are both zero.

**Block bound.** If the segment is partitioned into such blocks,
the fourth root of its weighted collision count in §3.2 is at most
$\exp(\sum L(a,h,r))$, with one common $r$ throughout the segment.

Fix the prefixes of all four words up to the current block. If the
congruence already fails at a lower bit there are no extensions.
Otherwise its next $l$ bits prescribe one value of
$$
         u_1 B_l(x_1)+u_2 B_l(x_2)-u_3 B_l(x_3)-u_4 B_l(x_4)
                                  \pmod{2^l}.
$$
Each $u_j$ is an odd unit determined by earlier ones and by the
fixed total count of ones in the segment. In fact the coefficient
of the first possible one is a fixed power of three and each further
one divides it by three. The carry from the preceding bits is fixed
after these prefixes have been specified. In particular the four
states $c$ at the entrance may all differ, and the carry need not
be a function of them.

The weighted mass at the prescribed residue is bounded by the
product of the four $\ell^4$ Fourier norms, with normalized counting
measure on the dual group. Indeed expand the residue condition by
finite Fourier inversion and apply Hölder. Multiplication by any
odd unit merely permutes the frequencies. Each fourth power is the
corresponding $E_c$ in (7), so the block costs at most $e^{4L}$.
Iterating this bound, retaining the full prefixes for subsequent
conditions and dropping any further restrictions at the end, proves
the assertion. This local use of Fourier inversion differs from the
four independent intervals in §3.2. Here the estimate is uniform
under conditioning and the blocks need not be independent.

## 5. Short blocks and phase-dependent weights

Whenever $r_i=1$, the position $M_i-1$ is free of deadlines.
Starting at that position and ending just before the next such
position gives one of two blocks
$$
                  A=(0,1),\qquad B=(0,1,1)
$$
in deadline notation. Two zero increments $r_i$ cannot be
consecutive, by (2) and $2\theta>1$. At the ends of any segment
at most a bounded number of bits lie in incomplete blocks. These
can be handled by (7) with unit upper weights and a bounded cost.
The lengths of all complete blocks are two or three. Their numbers
in $k$ odd-input positions are respectively
$(2\theta-1)k+O(1)$ and $(1-\theta)k+O(1)$ by counting slots and
deadlines. Each such block has a word of weight one when $c=0$
(the deadline word), so its $L$ is nonnegative.

For occupation put $h_i=z$ throughout and write
$$
         \mathcal B=(2\theta-1)L(A,h,r)+(1-\theta)L(B,h,r).    \tag{8}
$$
For reciprocal loss use weights $h_j=\exp(-t C_j)$ on a block with
cost vector $C$. We may use the following vectors up to $o(1)$ in
each coordinate. Split the $B$ blocks according to the phase $u=\phi_i$
of their first deadline.

| Block | Condition | $C$ |
|---|---|---|
| $A$ | all | $(1/3,7/16)$ |
| $B$ | $u>1/5$ | $(3/8,1/4,7/16)$ |
| $B$ | $u\le1/5$ | $(43/100,43/150,7/16)$ |

Here are the bounds for arbitrary early ones, including those with
large $c$. The phase of the first deadline of either block is
$u<\theta+O(1/m)$. In $B$ it also satisfies $u<1-\theta$, and the
second phase is $u+\theta+O(1/m)$. If the unit at the free slot
has level one, it incurs cost $2^{-u}/2$. In $B$, a level-two
unit there has its deadline at the second slot after the free one.
Its cost is $(3/4)2^{-u-\theta}+O(1/m)=2^{-u}/2+O(1/m)$.
The next possible level in $B$ is at least four. In $A$ the
next possible level after one is at least three. In general a
level at least $j$ costs at least $(1-2^{-j})/2$.

At the middle position of $B$, a level-one early unit costs
$2^{-u}/3+O(1/m)$ and higher levels cost at least $3/8$.
At the last position of either block, an early unit has level
at least two. At level two its deadline is the first of the next
block, giving at least $1/2-O(1/m)$. Larger levels cost at least
$7/16$. This proves the table, using $2^{-1/5}/2>43/100$.
All such upper weights may be enlarged by a common $e^{O(1/m)}$
per bit, costing $e^{o(b)}$ in total.

The condition $u\le1/5$ selects $k/5+o(b)$ of the $B$ blocks
on an interval of $k$ odd indices. Indeed away from $o(b)$
positions the condition $r_i=1$ is exactly $\phi_i<\theta$,
and $r_{i+1}=0$ corresponds to $\phi_i<1-\theta$.
Write $L_2,L_3,L'_3$ for (7) with the displayed vectors in their
order. The corresponding exponent is
$$
            \mathcal B=(2\theta-1)L_2+(1-\theta-1/5)L_3+L'_3/5. \tag{9}
$$
For either choice, the fourth root on each retained segment of $k$
odd indices is at most $\exp(k\mathcal B+o(b))$.

## 6. From weighted sources to occupation

For each scale $m$ take any set of distinct starting odd integers
in $[m,2m)$ with all their next $b$ odd inputs at least $m$.
No disjointness of the windows is needed. Write $W$ for the total
weight of this set, using $z^{\#\{i:d_i>0\}}$ or
$\exp(-t\sum\ell_i)$ on each window. Combining §§2–5, for fixed
choices of $r$ and of $z$ or $t$, gives
$$
   W\le \exp\left(b\max\{\mathcal B,G+J\}
                              +O(\epsilon b+1)+o(b)\right).       \tag{10}
$$
Indeed after fixing the schedule, the cells, the cuts and the
outside bits including any final lift, the four independent
segments have at most six possible grid sums to test. Their total
cost in the exponent is at most $(b-s)\mathcal B+o(b)$. The
outside cost is $s(G+J)+O(\epsilon b+1)+o(b)$ by (4)–(5).
There are only $\exp(o(b))$ choices of schedules, cells and cuts.
A source is counted at most once for given binary positions and
a lift, by injectivity into the interval of residues modulo $2^K$.

Put $h_a=3\ln3/(4a)$. In (8) use
$B_*=\max\{\mathcal B,G+\ln z\}$. In (9) use
$B_*=\max\{\mathcal B,G-t/(4\ln2)\}$. The conclusions are
$$
 \liminf f_n\ge \min\left(1,\frac{h_a-B_*}{\ln(1/z)}\right),
 \qquad
 \liminf D_n\ge\min\left(\tfrac14,\frac{h_a-B_*}{t}\right),        \tag{11}
$$
using the respective parameters separately.

To prove either inequality choose a positive $p$ strictly below
its right side. A low start with total cost at most $p(b+1)$,
where cost means the number of highs or the sum of losses,
has weight at least $\exp(-p(b+1)\lambda)$ with
$\lambda=\ln(1/z)$ or $t$. Its total number is $o(n)$, since
$B_*+p\lambda<h_a$, and $\epsilon$ can be taken sufficiently
small in (10) before $n\to\infty$. Here we used
$b\le((4+\epsilon)/(3+\epsilon))(a+o(1))\ln n/\ln3$.
To pass to the full list, read from left to right. Take a high
input alone, paying at least $p$ in cost. At a low input with a
complete window of cost above $p(b+1)$ take that entire window.
Skip the exceptional low starts one by one. At most $b$ positions
remain at the end. This gives at least $p(n-o(n))$ total cost.
The proof also covers a cycle by making one cut.

## 7. Reciprocal sums and the balanced cycle

The rotation estimate for the full list holds even at bounded
$m$. Indeed the nonnegative increments $A_{i+1}-A_i$ in (2) sum
to $O(\ln(2n))$ by distinctness. For each nonzero integer $k$,
a telescoping sum gives
$$
 |1-e^{2\pi\mathrm i k\theta}|
       \left|\sum_{j<n}e^{2\pi\mathrm i k\phi_j}\right|
       \le 2+2\pi|k| A_{n-1}.
$$
Consequently the mean of $2^{-\phi_i}$ tends to $1/(2\ln2)$.
For bounded $m$, distinctness gives $\sum_i m/Y_i=O_m(\ln(2n))$,
which proves the assertion at the beginning of §2.

For the paths of §1 the product identity implies
$3mg<\sum_i m/Y_i=\sum_i2^{-\phi_i}-n D_n$. Hence a lower bound $D$
on $\liminf D_n$ gives
$$
 \limsup\frac{mg}{n}\le\frac{1/(2\ln2)-D}{3},\qquad
 \limsup\frac{m}{m_{\rm bal}}\le1-2(\ln2)D                       \tag{12}
$$
with the second conclusion on cycles. For the latter use
$3m_{\rm bal}g/n\to1/(2\ln2)$ from the
[balanced cycle calculation](octave-pressure.md#6-paths-cycles-and-the-balanced-rational-minimum).
That argument also gives $g\to0$ for integer cycles of increasing
least period and hence the replacement by $e^g-1$.

## 8. Keeping the carry through eight bits

A further improvement uses the same bound (7) on a longer block.
The partition into $BAB$ and singleton $B$ blocks was used for
a height-two strip in [W, §10.1]. Here we apply it to the deadline
sequence and arbitrary entrance states. Every $A$ is separated from
the next $A$ by at least two $B$ blocks, apart from possible cuts
at the two ends. Indeed, two consecutive $A$ would require three
successive rises, contradicting $3\theta<2$ and (2) for large $m$.
The string $ABA$ would require four rises in five increments,
contradicting $5\theta<3$. Thus the triples are disjoint. We use

$$
       a^{(8)}=(0,1,1,0,1,0,1,1),\qquad
       a^{(3)}=(0,1,1).
$$

Their counts per odd input are respectively
$\rho_8=2\theta-1$ and $\rho_3=3-5\theta$, up to boundary errors.
In (8) we may therefore replace $\mathcal B$ by

$$
     \mathcal B=\rho_8 L(a^{(8)},z\mathbf1,r)
                    +\rho_3 L(a^{(3)},z\mathbf1,r).             \tag{13}
$$

### Phase refinement for the loss

Let $u$ be the phase at the first deadline of the block. Except for
$o(b)$ indices affected by moving endpoints and bounded end pieces,
the phases for $BAB$ and singleton $B$ are respectively in
$$
  [2-3\theta,1-\theta),\qquad [2\theta-1,2-3\theta).
$$
Indeed a $B$ has $u\in[0,1-\theta)$. Its next block starts at
phase $u+2\theta-1$ up to $O(1/m)$, and it precedes an $A$ exactly
when that phase is at least $1-\theta$. The $B$ blocks immediately
after an $A$ start in $[0,2\theta-1)$, since an $A$ starts in
$[1-\theta,\theta)$ and adds $\theta-1$ to its phase. These
three intervals exhaust the $B$ blocks in the limiting rotation.
One can discard $o(b)$ exceptional blocks at bounded cost per
block by using (7) with all early weights equal to one.

Put $C=2^{-u}/2$. For a $BAB$ block the values of half the
reciprocal phase factor at the three first deadlines are
$C,8C/9,32C/27$ up to $O(1/m)$, by (2). For a $B$ component
with initial factor $C'$ we can use the vector
$(\min(C',15/32),2C'/3,7/16)$, by the same slot argument as in
§5. The first entry is capped because levels beyond two at that
slot have level at least four. For $A$ the first entry $8C/9$
does not exceed $3/8$. It follows that the vectors
$$
\begin{aligned}
 C^{(8)}(C)&=\left(C,\frac{2C}3,\frac7{16},\frac{8C}9,\frac7{16},
             \min\left(\frac{32C}{27},\frac{15}{32}\right),
             \frac{64C}{81},\frac7{16}\right),\\
 C^{(3)}(C)&=\left(C,\frac{2C}3,\frac7{16}\right)
\end{aligned}                                                    \tag{14}
$$
give valid lower bounds on the costs of early ones up to $o(1)$.
The respective ranges $[u_l,v_l]$ of $C$ are
$$
                  [3/8,27/64],\qquad [27/64,4/9].
$$

For $l=8,3$ define
$F_l(C)=L(a^{(l)},\exp(-t C^{(l)}(C)),r)$ with entrywise
exponentials. This is convex in $C$. In fact each cost in (14)
is concave, hence each term of the expanded weighted energy
is log-convex. Sums preserve log-convexity by Hölder, and taking
the maximum of the logarithms preserves convexity.

The integral of $C$ over the phase interval for type $l$ is
$(v_l-u_l)/\ln2$. Bounding $F_l$ by the line through its endpoints
therefore gives the following replacement for (9):
$$
 \mathcal B=\sum_{l=3,8}
     \big((\rho_l-\eta_l)F_l(u_l)+\eta_l F_l(v_l)\big),\qquad
          \eta_l=\frac1{\ln2}-\frac{\rho_l u_l}{v_l-u_l}.        \tag{15}
$$
All the displayed coefficients are nonnegative by the integral
formula. To use continuous weights in the separation argument,
take cells of a fixed fine mesh in phase and take the largest
upper weights over each cell. Uniform continuity of the costs and
of (7) changes the exponent per input by a quantity tending to
zero with the mesh size. First choose a mesh for any desired
strict margin in (11), then take $b$ large. Equivalently the
schedule count in §2 works with mesh $1/b$ by using representative
phases for intervals of initial angles of length $1/b$. At a
nonexceptional index the actual phase differs by $O(1/b+b/m)$
from that representative in the ordinary interval metric.
Only finitely many endpoints separating the block types and
the wrap at zero need to be treated as exceptions.

Formula (10) and both conclusions (11) thus hold with (13) and
(15). In particular summing per-component suprema and keeping
the joint carry for all eight bits give two separate valid bounds.

## 9. Parameters and checks

Here are the parameters of (13) and (15) used in §1. Each $B_*$
column is an upper bound for the indicated weight. In every case
the block expression $\mathcal B$ exceeds $G+J$.

| $a$ | Occupation $(z,r)$ | $B_*$ for (13) | Loss $(t,r)$ | $B_*$ for (15) |
|---:|---:|---:|---:|---:|
| $5.116201$ | $(13/50,23/20)$ | $0.042068374$ | $(7/2,6/5)$ | $0.039329898$ |
| $3$ | $(19/50,27/20)$ | $0.091670507$ | $(27/10,27/20)$ | $0.076010104$ |
| $2$ | $(387/1000,27/20)$ | $0.095186523$ | $(27/10,27/20)$ | $0.076010104$ |

[The rational interval calculation](verify_weighted_sources.py) evaluates
(7) at these arguments, tests both sides of the maximum in (10),
and prints outward enclosures for all four conclusions of §1. For
clarity its cyclic autocorrelation formula for the energy is
$$
 \sum_s\Big(\sum_b A_b A_{s-b}\Big)^2
   =\sum_d\Big(\sum_b A_b A_{b+d}\Big)^2,
 \qquad A_b=\sum_{B_l(x)=b}w_c(x).
$$
This follows by expanding both sides and grouping the equal pair
sums by the difference of their first coordinates. Thus the calculation
uses exact nonnegative energies at the endpoints of the weight intervals.
For exponentials the upper bound uses the reciprocal of the Taylor
polynomial for $e^x$ of degree 25 at $x\ge0$. The lower bound uses
the degree-40 polynomial for $e^{-x}$ with error at most $x^{41}/41!$.
Logarithms use range reduction to $y\in[1,2]$ and
$$
 \left|\ln y-2\sum_{j=0}^{29}\frac{v^{2j+1}}{2j+1}\right|
 \le\frac{2v^{61}}{61(1-v^2)},\qquad v=(y-1)/(y+1).
$$
No optimization assertion is needed.

For comparison the following smaller examples use only (8) and (9).
Their energies use at most eight words each. Substitution in (7)
and the same interval bounds suffice to reproduce them separately.

| $a$ | $(z,r)$ | $\liminf f_n$ exceeds | $(t,r)$ | $\liminf D_n$ exceeds |
|---:|---:|---:|---:|---:|
| $5.116201$ | $(1/4,23/20)$ | $0.085404$ | $(19/5,6/5)$ | $0.031460$ |
| $3$ | $(7/20,13/10)$ | $0.180785$ | $(17/5,5/4)$ | $0.064199$ |
| $2$ | $(9/25,27/20)$ | $0.314965$ | $(17/5,5/4)$ | $0.104589$ |

## 10. A simultaneous estimate across cycles

Choose one of the two costs. Write $p$ for a fixed nonnegative
threshold, with $p<1$ for occupation or $p<1/4$ for loss. Choose
parameters in (10), and write $\lambda=\ln(1/z)$ or $\lambda=t$ as
appropriate. If $\mathcal C$ is the set of simple positive cycles,
up to rotation, on which the mean cost is at most $p$, then
$$
 \boxed{\displaystyle
    \sum_{\substack{C\in\mathcal C\\m(C)\le R}} n(C)
       \ll_\alpha R^\alpha
       \quad\text{for every }\,
   \alpha>\frac4{3\ln3}(B_*+\lambda p).}                       \tag{16}
$$
Here $R\ge1$ and the implied constant may also depend on the chosen
parameters. It is ineffective. This statement uses no growth assumption
(1). The sum includes different cycles even when their periods coincide.

For the proof restrict to $R/2<m\le R$ and take $b$ as in §2 with
$R$ in place of $m$. Use (10) on the union of the low starts of all
these cycles, following the corresponding cycle periodically for
$b$ further inputs. Each start has its own floor $m$. To check uniformity,
the phase errors are now at most $2b/R$ and all the cycle-dependent
information needed for the upper weights lies in the same
$\exp(o(b))$ set of schedules and cells. In the grid argument all sources
are in $[0,2R)$ instead of $[m,2m)$, costing at most one more grid
cell and still giving injectivity modulo $2^K$ for large $R$.
The positions and the final lift specify at most one source globally,
by determinism and disjointness of cycles. Thus the same exponent
works for the union. The windows themselves may overlap or traverse a
cycle more than once.

Fix $p'>p$ sufficiently close to $p$ to preserve the two strict
inequalities for $p$ and $\alpha$. By (10), the total number of low
starts with cost at most $(b+1)p'$ is $O(R^{\alpha'})$ for some
$0<\alpha'<\alpha$, after choosing $\epsilon>0$ sufficiently small.
Each cycle contributes at least $(1-p/p')n$ such starts. Indeed,
apply the greedy covering in §6 to $j$ successive laps, skipping
precisely these exceptional low starts when encountered. If the number
of such starts on one lap is $N$, the covered length is at least
$j(n-N)-b$, with cost at least $p'$ per covered input on average.
Then $jnp\ge p'(j(n-N)-b)$ and $j\to\infty$ gives the assertion.
Only the count on one lap enters the source bound. Summing the
result over dyadic ranges of minima proves (16), since bounded
minima permit only finitely many cycles.

Write $\omega=T/n-\gamma$. Since $m<1/(3\omega\ln2)$, (16)
implies the same bound for the sum over $\omega\ge 1/R$.
Consequently all deductions from that sum in
[the translated-window argument, §§2–5](sparse-period-census.md)
apply. For example, with **no quantitative irrationality input**,
the union of the three classes
$$
  f_n\le \tfrac13,\qquad m/m_{\rm bal}\ge\tfrac56,\qquad
                        mg/n\ge\tfrac15                        \tag{17}
$$
has only $O(1+\log\log(3H))$ distinct slopes in every translated
clock interval of width $H\ge1$. This holds for clocks $aT+bn$ with
$a,b$ nonnegative integers, $a+b>0$, uniformly in those coefficients.
There is no coprimality assumption. Indeed the strict margins in
the last row of §1 give $\alpha<1/2$ in (16) for each class.
To see this directly for the latter two, put $I=1/(2\ln2)$. As the
least odd period tends to infinity on cycles, $m\to\infty$ and
$$
     D_n=I-3mg/n+o(1)=I(1-m/m_{\rm bal})+o(1) .
$$
The first equality uses the uniform expansion
$\ln(1+u)=u+O(u^2)$ and §7. The second uses the balanced cycle
limit and boundedness of $mg/n$. Thus each of the last two classes
has $D_n$ eventually below some fixed $p$ strictly smaller than
the loss threshold of (11) at $a=2$. The same argument with
$\lambda=\ln(1/z)$ applies to the first class. Here the row labelled
$a=2$ is used solely to evaluate the strict inequality in (16).
No hypothesis (1) at $a=2$ has been imposed on the cycles.

With the preprint input in §1 the number of distinct actual readings
for (17) is $O(H^{1/5-\xi})$ for some fixed $\xi>0$. This follows
by taking $A>3$ sufficiently close to three in
[the exponent formula](sparse-period-census.md#3-distinct-readings-including-nonprimitive-count-pairs).
Likewise only finitely many simple cycles can satisfy any of
$f_n\le0.189112$, $m/m_{\rm bal}\ge0.9$, or $mg/n\ge0.216$ under
that input. Finiteness is ineffective and does not identify those
cycles.


For $f_n\le1/4$ and $f_n\le1/5$ one can take $\alpha=41/100$ and
$7/20$ in (16), respectively. Indeed use $z=19/50$, $r=27/20$
and $B_*<0.091671$ in §9. The lower endpoints for admissible
$\alpha$ in (16) are then below $0.405$ and $0.347$, respectively.
With the same preprint input the corresponding powers for distinct
readings are $23/223$ and $1/41$, by the strict slack in (16).
These results do not exclude any specified finite period.

The arguments in this note are on paper. The accompanying code checks
only the finite inequalities in the eight- and three-bit calculation.
The near-equality separation uses Schlickewei's theorem for two
linear forms at each place. The logarithm estimates, when invoked,
have the separate roles stated in §§1 and 10. In particular none of
these inputs is an assertion about typical integer trajectories.
