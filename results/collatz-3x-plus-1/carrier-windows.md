# Every sparse visit, dyadic level and peak from a single parity word

16 December 2026 · [Sparse clock table](sparse-clock-table.md) ·
[Tilted carrier](tilted-carrier.md) · [Affine splitting](marked-jump.md) ·
[Timed windows](quarter-grid.md)

## 1. Finite statements

Let $x>0$ have $n$ bits. Write $T(2z)=z$, $T(2z+1)=3z+2$,
$y_i=T^i x$, $u_i=\#\{0\le j<i:y_j\text{ odd}\}$. The ordinary time
at the $i$-th shortcut state is $i+u_i$. For a horizontal budget $B\ge0$
we ask for information on **all** dates $0,\ldots,B$. Listing all the
integers $y_i$ can take quadratic output size in $L=n+B+1$.

**Theorem.** Each of the following outputs, or all of them together,
can be found deterministically with $O(L\log^2(2L))$ bit work, plus
$O(d)$ for a specified $d$-bit positive integer $C$ in item 2.

1. All pairs $(i,u_i)$ with $0\le i\le B$ and
   $y_i\in\mathcal V$, the sparse set of [Tilted carrier](tilted-carrier.md).
   This gives every first-return edge length and its odd count between
   consecutive visits, without listing the vertices as large integers.
2. The exact levels
   $$
       a_i=\lfloor\log_2(y_i/C)\rfloor,\qquad
       e_i=\mathbf1_{\{y_i=C2^{a_i}\}}.                           \tag{1}
   $$
   For example $C=x$ gives all the comparisons with the starting value,
   including the first strict descent in the budget. We allow negative
   levels. The same output tests for visits to $C$ and to every member
   of its dyadic family.
3. The first dates and exact values of the minimum and maximum among
   an arbitrary selected subset of the shortcut dates, or an empty-set
   flag. In particular we get the maximum carrier vertex, the exact
   graph exit test at bound $C$, and the peak of the **ordinary** orbit
   through date $B+u_B$, including the even states skipped by $T$.

The computational bounds use fast multiplication. The only input about
Collatz dynamics needed for the finite bounds is the affine identity
along a parity word. We use the [two-logarithm bounds](approximations.md)
to certify comparisons with short mantissas. No assertion about
the density or cardinality of $\mathcal V$ enters. The first-visit
algorithm of [Sparse clock table §7](sparse-clock-table.md) has the
same bit bound for **one** reduction at an $n$-bit start with $B=O(n)$.
Repeatedly invoking that reduction need not give the bit bound here.

The construction first forms a parity word of length
$$
       W=B+\lceil4(n+B)/3\rceil+20                                \tag{2}
$$
and subsequently uses that word, the input and the grid base.
There is no need to know the odd count in advance. Forming the word
uses an affine recursion with dependent calls. The work bound does
not give a polylogarithmic parallel depth or an a priori budget for
reaching 1. In the example of §7 the word extends beyond the first
visit.

## 2. Reconstructing only the necessary integers

For the synthetic map along $s$ specified bits write
$$
                z\longmapsto (A z+D)/2^s .
$$
An even bit gives $(A,D)=(1,0)$, an odd bit gives $(3,1)$.
Consecutive pieces of lengths $s_1,s_2$ combine as
$(A_2A_1,A_2D_1+2^{s_1}D_2)$. All coefficients have $O(s+1)$
bits. Given the parity word starting at a date $i$, we recover
$$
                     y_i\equiv-D/A\pmod{2^s}.                     \tag{3}
$$
In particular this is the full state whenever $y_i<2^s$. Compute
the pair by balanced composition and lift an inverse $v$ of $A$
by $v\mapsto v(2-Av)$ with doubled binary precision, starting with
$v=1$ at one bit. The error $1-Av$ squares. Thus (3) costs
$O(s\log^2(2s))$ bit operations, using
[Harvey and van der Hoeven](https://doi.org/10.4007/annals.2021.193.2.4)
as in [Marked jumps §3](marked-jump.md). The same order with $s=W$
suffices for generating the word from $x$ by splitting on low
residues. Only $s$ parities are needed for (3).

We also use an integer approximation $z_i=m_i2^{r_i}$ with $r_i\ge0$
and at most $p$ significant bits. Start by truncating $x$ down to that
precision. With given parity $w_i\in\{0,1\}$ and $a=1+2w_i$, do the
following before truncating again.

* If $r_i>0$, use $a m_i2^{r_i-1}$.
* If $r_i=0$, use $\lceil(a m_i+w_i)/2\rceil$.

When truncating, only shift away excess bits of the mantissa, adding
their number to the exponent. Thus $m_i\ge2^{p-1}$ if $r_i>0$.
The ceiling is valid since $y_{i+1}$ is integral. In particular we
never use the parity of an approximation in place of the true bit.

The estimates needed below, for $U=B+1$ and $p\ge7+\operatorname{bitlength}(U)$,
are
$$
  0<z_i\le y_i,\qquad
  z_i\ge(1-4\cdot2^{-p})^{i+1}y_i,\qquad
  y_i/z_i<1+8U2^{-p}.                                             \tag{4}
$$
Indeed applying the exact positive affine map preserves any lower
relative bound. Dropping the additive half at $r_i>0$ loses a
relative fraction at most $2^{-p}$ since $z_i\ge2^p$. The final
truncation loses at most $2^{1-p}$. This proves the first two
inequalities. Apply Bernoulli's inequality and
$(1-v)^{-1}<1+2v$ for $0<v<1/2$. The retained mantissas take
$O(p)$ bits, and the shifts take $O(\log(2L))$ bits.

## 3. A simultaneous test for the sparse set

Write $\gamma=\log_2 3$, $\delta=10^{-5}$, $M_0=2^{20}$,
$R_i=(1-\delta)i-\gamma u_i$. At an odd date $i$ let $l_i$ be the
distance to the next **strictly larger** $R$, or infinity if absent.
Set $r(i)=80+3(l_i-1)$ for finite gaps. The carrier rule is
$$
      y_i\in\mathcal V\quad\Longleftrightarrow\quad
        y_i\text{ odd and }\big(l_i=\infty\ \text{or}\ y_i^4\le2^{r(i)}\big).
                                                                    \tag{5}
$$
This is [the integer test](sparse-clock-table.md) at $y_i$.
Because $y_i<2^{n+i}$, gaps exceeding $\lceil4(n+B)/3\rceil$
already give membership on odd dates. Thus (2) is long enough even
for the final date.

Compute all finite next-larger positions with a decreasing stack of
pending heights. Insert a date, move by the increment of its parity,
then resolve every smaller pending top. A date is inserted and
removed at most once. Increments may be computed with $O(\log(2L))$
bits without changing **any** comparison. In fact a difference after
multiplication by $100000\ln 2$ has the form
$P\ln 2-Q\ln 3$ with $0<P\le100000W$, $0\le Q\le100000W$. Its absolute
value is at least $1/(16P^{15})$. For example, use
$w=\operatorname{bitlength}(W)$, $F=320+20w$ and
$J=\lfloor F/2\rfloor+2$. Lower integer approximations to $2^F\ln 2$
and $2^F\ln 3$ are
$$
       \sum_{j=0}^{J-1}\left\lfloor
              \frac{2^{F+1}}{(2j+1)b^{2j+1}}\right\rfloor
            \qquad (b=3,2\text{ respectively}).
$$
The geometric tail is less than one and the rounding loss is less
than $J$. The inequality $32(100000\cdot2^w)^{16}(J+1)<2^F$ suffices
and holds at $w=1$ and then by induction. This initial calculation
takes polynomial work in $\log(2L)$.

Use (4) at $p=7+\operatorname{bitlength}(U)$, so
$z_i^4\le y_i^4<2z_i^4$. Unless
$$
                        z_i^4\le2^{r(i)}<2z_i^4                   \tag{6}
$$
the answer follows by comparing mantissa and exponent. In (6) one
has $|4\log_2 y_i-r(i)|\le1$. The next observation controls the
total cost of settling all such borderline tests.

**Disjointness.** Suppose $i<j<i+l_i$. Then $R_j<R_i$, so
$y_j\ge y_i3^{u_j-u_i}2^{i-j}>y_i2^{-\delta(j-i)}$.
Also $l_j\le i+l_i-j$. Consequently
$$
   4\log_2 y_j-r(j)>
   4\log_2 y_i-r(i)+(3-4\delta)(j-i).
                                                                    \tag{7}
$$
The increase is greater than two. Therefore the half-open
intervals $[i,i+l_i)$ for (6) are pairwise disjoint. In fact
every strictly interior date passes the membership exclusion
test with room to spare.

For each remaining test $y_i^4\le2^{r(i)+1}$ implies
$y_i<2^{l_i+20}$. Use (3) with exactly $l_i+20$ bits. These
extended reads may overlap, but their total length is at most
$W+20U$. This proves the work bound for item 1.

[Lean](../../ConjectureLab/CollatzCarrierWindows.lean) proves
`Crossing.member_iff`, the margin increase in `Crossing.interior`,
and `Border.separate`, `Border.short_input` and `Border.recover`.
The last result gives uniqueness from the stated parity length.
The stack implementation and bit costs are paper arguments.

## 4. A grid lemma for high segments

Here $\ln$ is the natural logarithm. For a segment of $t$ shortcuts
from $y$ with $u$ odd inputs let $y'=T^t y$. If every input on
the segment is at least $M>0$, then
$$
  0\le E=\ln y'-\ln y+t\ln2-u\ln3
      =\sum_{z\text{ odd input}}\ln(1+1/(3z))\le t/(3M).          \tag{8}
$$
Repeated inputs are counted with multiplicity.

**Lemma.** Fix a positive integer $m$ and a real $c$. Suppose
$$
 |m\ln y-c-a\ln2|\le\epsilon,\qquad
 |m\ln y'-c-b\ln2|\le\epsilon
$$
at any two integer levels $a,b$. Set $K\ge2mt$. If
$$
  mt/(3M)+2\epsilon\le\eta<\ln2,\qquad
  |P\ln2-Q\ln3|>\eta\quad(1\le P\le K,\ Q\in\mathbb N),            \tag{9}
$$
then the intervening inputs cannot all be at least $M$ unless
$u=0$. It is sufficient that $16K^{15}\eta<1$ or, when $K<2^{2049}$,
$256K^3\eta^2<1$.

In fact with all inputs high, (8) gives
$|(mt+b-a)\ln2-mu\ln3|\le\eta$. When $u>0$, the integer $mt+b-a$
is positive and at most $2mu$ since $2<3<4$. This contradicts (9).
The sufficient tests follow from the [logarithm certificate](approximations.md).
For an odd starting input and $t>0$, some $y_j<M$ with $j<t$ is
necessary. In particular $y<2^t M$. When $u=0$ the ratio of the
endpoints is exactly $2^{-t}$.

[Lean](../../ConjectureLab/CollatzCarrierLevels.lean) proves this as
`Levels.Near.halvings`, `Near.dip` and `Near.length` with the two tests
`Levels.uniform` and `Levels.finite`. The formal statement uses
nonnegative levels. Subtract the smaller of the two levels from
both and add that multiple of $\ln 2$ to $c$ to cover arbitrary
integer levels.

For (1), use $m=1$, $c=\ln C$, $K=2B$ and
$$
 \begin{gathered}
   w=\operatorname{bitlength}(2U),\qquad
   h=8+\begin{cases}3w & w\le2049,\\16w & w>2049,\end{cases}
   \qquad M=2^h,\qquad \epsilon=1/M,\qquad \eta=3U/M.              \tag{10}
 \end{gathered}
$$
For the first choice $M>256(2U)^3$ and $2B<2^{2049}$, giving
$256(2B)^3\eta^2<1$. For the second $M>256(2U)^{16}$, giving
$16(2B)^{15}\eta<1$. The cost bound in (9) holds for every $t\le B$.

## 5. All levels at one base

Apply (4) with $p=h+8+\operatorname{bitlength}(U)$. We have
$$
        z_i\le y_i<z_i(1+1/M),\qquad z_i<M\ \Longrightarrow\ y_i=z_i.
                                                                    \tag{11}
$$
At $i=B$ and on odd dates compute (1) first with $z_i$ in place of
$y_i$. Denote its level by $a$. For $z_i\ge M$ the only potentially
undecided cases are
$$
                z_i=C2^a\qquad\text{or}\qquad
                z_i(1+1/M)\ge C2^{a+1}.                           \tag{12}
$$
In either case $y_i$ is within $\epsilon$ in logarithm of a grid point.
For two such dates $i<j$ the first input is odd. By §4,
$y_i<2^{j-i}M$. Read (3) with
$s_i=\operatorname{bitlength}(z_i)+1$, always enough by (11).
For every nonfinal request $s_i\le j-i+h+1$ by the dip, and
the last one costs at most $n+B+1$ bits. Therefore
$\sum_i s_i=O(L+U\log(2L))$. More sharply, long requests with
$s_i>2(h+1)$ have total size $O(L)$, and each shorter request
uses at most $O(\log(2L))$ bits. The latter can use schoolbook
composition, or the fast bound in §2, costing
$O(U\log^2(2L))$ in total. This analysis counts the lengths with
multiplicity. Resolve the remaining even dates backwards using
$(a_i,e_i)=(a_{i+1}+1,e_{i+1})$.

To compare $D2^r$ with $C2^a$ first compare their binary lengths
with shifts. On equal length, the first $\operatorname{bitlength}(D)$
bits of $C$, padded with zeros if necessary, and one flag for any
discarded ones suffice. Precompute $\operatorname{bitlength}(C)$
and the number of trailing zeros of $C$. On short comparisons
retain a common prefix of $O(p)$ digits. If $d$ is much larger than
$L$, (1) can be output with the **common** offset $-d$, since
$a_i+d$ is between $0$ and $n+B$. Alternatively, charging the
literal output costs $O(U\log(2+d))=O(d+L\log(2L))$. This accounts
for the $O(d)$ in the theorem.

## 6. Peaks on a selected set

Cut at every date with $z_i<M$. The integer at each cut is exact
by (11). Inside each remaining maximal interval the order of **all**
the states is the order of the $z_i$. Indeed, if two of their
approximation intervals in (11) intersect, both states are within
$\epsilon$ in logarithm of the same number. Apply §4 with that
logarithm as $c$ and $a=b=0$. There could only have been halvings,
whose ratio is at most $1/2$ between distinct dates. This too
contradicts the intersection. In particular there is a unique
winner on each nonempty selection within an interval.

Use (3) just for that winner. The time to the next cut, plus $h+1$,
bounds its sufficient read length as in §5, now by the cut value
itself. The last interval costs at most $n+B+1$. Compare all local
winners and the selected small values, retaining the earliest on
ties. Repeated comparisons with a large incumbent need only compare
binary lengths unless the new number has the same length. Thus the
work is charged to the new numbers. The argument is unchanged for a
minimum.

For the ordinary peak, take the larger of the shortcut peak and
$3y_i+1$ for the largest odd input among $0\le i<B$, if any.
The latter occurs at ordinary time $i+u_i+1$. The terminal shortcut
date is excluded from the odd inputs. For the carrier graph, a path
through its first visit to 1 has minimal positive vertex budget
$$
             P_*=\max\{y_i:0\le i\le t,\ y_i\in\mathcal V\},      \tag{13}
$$
where $t$ is the exact first shortcut time. Indeed its consecutive
visits are exactly the transitions $v\mapsto r(Tv)$ of
[Sparse clock table §5](sparse-clock-table.md). When testing a
larger horizon, later states are 1 and 2 and do not increase (13).

All selections can be supplied as masks, including ones computed by
the earlier parts. The estimates above use scans, a stack, balanced
products and prefix reads. To implement possibly overlapping reads
on a sequential tape, return the head to the beginning of each read
and proceed to the next request in date order. Each symbol copied
for a request is thus traversed at most a constant number of times
for that request. In §5 the order may be reversed. The total copying
cost is within the stated bound.

## 7. A large crest outside the sparse graph

For $x=11964567888947214024703$ and $B=920$, (2) gives $2266$ bits.
The [all-date program](verify_carrier_windows.py) finds 94 carrier
visits, including time zero. Exactly 70 have value greater than $x$.
There is no visit between shortcut times 144 and 848, exclusive.
With $C=x$ the [level program](verify_carrier_levels.py) makes one
75-bit read for the dyadic grid, five peak reads of lengths
$122,121,113,43,43$, and no borderline read in §3. These are reads
of the already generated parity word, in addition to the short
mantissa scans. The first strict drop below the input is at
shortcut 684. The following values distinguish three maxima.

| Selection | Shortcut date | Odd count | Ordinary date | Value |
|---|---:|---:|---:|---:|
| Carrier vertices | 144 | 115 | 259 | 3967545677983671714720527338365095 |
| Shortcut states | 256 | 191 | 447 | 1394369195601505535870573451468111218 |
| All ordinary states | — | — | 446 | 2788738391203011071741146902936222436 |
| First visit to 1 | 920 | 534 | 1454 | 1 |

A direct scalar check agrees on every pair $(i,u_i)$ of the carrier
schedule. A separate walk with bound $P_*$ from the first row reaches
1 on visit 94. At $P_*-1$ it exits on visit 71, at time 259. With
bound $x$ it exits on visit 2, at ordinary time 2. Thus even a very
early graph exit can coexist with a later certified return. For
$x=27$, $B=70$, the corresponding peaks are $3077,4616,9232$,
and the first arrival has $(t,d,D)=(70,41,111)$.

~~~sh
python3.13 -B verify_carrier_levels.py 11964567888947214024703 --through 920
python3.13 -B verify_carrier_windows.py 11964567888947214024703 --bound 3967545677983671714720527338365095
python3.13 -B verify_carrier_windows.py 11964567888947214024703 --bound 3967545677983671714720527338365094
python3.13 -B -m unittest -v test_carrier_levels test_carrier_windows test_marked_jump
~~~

The two implementations use Python integers. The bit-work theorem
uses asymptotically fast arithmetic and is not a running-time claim
for CPython. The programs implement levels, maxima and carrier
schedules. The minimum on a general mask follows by reversing the
local comparisons; the demonstration program does not expose it.
All complexity statements and the interpretation of the examples
are outside the formalization.

## 8. Varying the deadline

For a **fixed rational** $c=u/v$ with $3\le v\le u\le2v$ one can use
the same construction for $\mathcal V_c$ of
[Binary fourth moments, §6](tilted-energy.md#6-a-smaller-set-carrying-the-remaining-clocks).
Rescale the numerator and denominator together if necessary. In (2)
take $W=B+\lceil u(n+B)/v\rceil+20$. In (5) replace the fourth power
by the $u$-th power and use
$$
                         r(i)=20u+v(l_i-1).                        \tag{14}
$$
Indeed $l_i>\lceil c\log_2(y_i/2^{20})\rceil$ is exactly the weak
integer inequality $y_i^u\le2^{r(i)}$ for finite gaps. A gap beyond
the lookahead always qualifies on an odd date. Sections 4–6 use the
same grid and work on any mask of visits.

For the schedule alone take
$p=4+\operatorname{bitlength}(u)+\operatorname{bitlength}(U)$.
The proof of (4) only needs $4U2^{-p}<1/2$, which holds here.
Thus $8uU2^{-p}<1/2$ and
$$
               z_i^u\le y_i^u<\exp(1/2)z_i^u<2z_i^u.
$$
In (6) use $z_i^u$ in place of $z_i^4$. In (7) the increase in
the margin is greater than $(v-u\delta)(j-i)$, with
$v-u\delta\ge3(1-2\delta)>5/2$. The border intervals are still
disjoint. On the border
$u\log_2 y_i\le20u+v(l_i-1)+1<u(l_i+20)$, so the read lengths
stay the same. The constants in the work bound may depend on $u,v$.

If $c\le c'$ then every date for $c'$ is a date for $c$. In the
notation of the linked note the first hitting dates and values satisfy
$$
 \begin{aligned}
       a_{c'}(x)&=a_c(x)+a_{c'}(r_c(x)),\\
       b_{c'}(x)&=b_c(x)+b_{c'}(r_c(x)),\\
       r_{c'}(x)&=r_{c'}(r_c(x))\le r_c(x).
 \end{aligned}                                                     \tag{15}
$$
Equality in the last inequality holds exactly when the two dates
agree. This follows by excluding all dates before the first $c$-hit,
then applying the first-hit property from that value. The second
equation uses additivity of the odd count. In particular the maximum
in (13) cannot increase with $c$. A longer lookahead can reduce the
number of graph visits while increasing the number of bits examined.

[Lean](../../ConjectureLab/CollatzCarrierRates.lean) proves
`Fits.mono`, `Pass.mono`, `Member.anti`, `Hit.mono`,
`Hit.chain`, `Hit.factor`, `Hit.value` and the two comparisons
`three_members` and `three_hits`. The integer budget and the margin
bound are `fits_budget` and `Rate.stride` in
[CarrierDrift](../../ConjectureLab/CollatzCarrierDrift.lean).
The chain rule uses the remaining shortcut time, including zero.

On the same $x,B$ as §7 the programs give the following results.
In each row the two runs with bounds $P_*$ and $P_*-1$ respectively
reach 1 and exit at the displayed peak. The common first visit
to 1 has ordinary time 1454. The work of making and reading the
word is additional to the visits.

| `--rate` | Word length | Visits | Above $x$ | Peak $(i,u_i)$ | $P_*$ | Visit at exit |
|---|---:|---:|---:|---|---:|---:|
| `4/3` | 2266 | 94 | 70 | $(144,115)$ | 3967545677983671714720527338365095 | 71 |
| `43/32` | 2276 | 94 | 70 | $(144,115)$ | 3967545677983671714720527338365095 | 71 |
| `2` | 2928 | 80 | 58 | $(128,101)$ | 54363110769134800893738696539135 | 59 |

~~~sh
python3.13 -B verify_carrier_levels.py 11964567888947214024703 --through 920 --rate 43/32
python3.13 -B verify_carrier_levels.py 11964567888947214024703 --through 920 --rate 2
python3.13 -B verify_carrier_windows.py 11964567888947214024703 --rate 2 --bound 54363110769134800893738696539135
python3.13 -B verify_carrier_windows.py 11964567888947214024703 --rate 2 --bound 54363110769134800893738696539134
~~~
