# Exact Collatz times from the high bits of every start with few odd runs

[Decoder](verify_prefix_clocks.py) · [Tests](test_prefix_clocks.py) ·
[First visits](residue.md) · [Run counts](mantissa-runs.md) ·
[What typical leading bits tell us](leading-bits.md)

The input to the decoder is the **bit length** $n$, a **prefix** of the
$n$ binary digits, and an integer $k$. Its promise is that the first
visit to 1 exists and has at most $k$ maximal blocks of odd inputs on
the shortcut clock. The decoder has no access to omitted digits.
It recovers both clocks, without being told the number of odd steps.

**Theorem 1.** Fix $k\ge1$. Put $N=1+\log n$, using natural logarithms.
For every promised start, $O_k(N^{2k})$ leading bits suffice, including
the leading one. With the additional promise of an odd start,
$O_k(N^{2k-1})$ suffice. The bit cost in either case is polynomial in
$N$, with $n$ supplied in binary and random access to the prefix.
If a bound exceeds $n$, use the complete input. All constants are
effective. The algorithm detects when it has enough precision, without
using the numerical constant in a theorem on logarithms.

For $k\ge2$ a second pass in §6 improves the exponents to $2k-1$
and $2k-2$, respectively. Section 7 extends the approach to boundedly
many periodic pieces, including words with many odd runs.
The implementation uses Theorem 1. Its output on an unpromised prefix
can be wrong. An optional complete-input check decides the promise.

The [distribution theorem for runs](mantissa-runs.md) uses fewer bits
on large fractions of certain sampling sets. Here the quantifier covers
**every member** of the specified family. No claim about the fraction
of all integers in the family is needed. The results use published
linear-form bounds and do not assume universal convergence, a form of
$abc$ or the effective Vojta statement.

## 1. Input conventions and a finite list of tails

Let $T(2v)=v$, $T(2v+1)=3v+2$. Write $(t,d)$ for the number of
shortcuts and the number of odd inputs before the first visit to 1.
The ordinary time is $D=t+d$. For $x=1$ use $(0,0)$. When $k=0$
the promise says that $x$ is a power of two and $t=n-1$, $d=0$.

After the initial halvings the remaining word is
$$
             1^{a_1}0^{b_1}\cdots 1^{a_l}0^{b_l},\qquad l\le k ,
$$
where $a_i,b_i\ge1$. Let $z_i$ be the starting odd integer of run $i$,
and set $z_{l+1}=1$. For $l>0$ we have $b_l\ge3$ since the last odd
input is greater than 1 and $3v+1=2^{b_l+1}$. For a block starting
at $z$ and ending at $y$,
$$
        z+1=2^a q,\qquad 2^b y+1=3^a q,\qquad q\ \text{odd}.   \tag{1}
$$
On the odd branch adding 1 to the state turns the update into
multiplication by $3/2$. The even tail gives (1). The converse
follows by reversing this argument with $y$ odd and $z>1$. No
internal visit to 1 is possible, since the odd part increases and
the even tail decreases to $y$.

If $z$ has at most $r$ bits, $a\le r$ and
$3^a q\le 3^r<2^{2r}$. Thus $y$ has at most $2r$ bits and
$b+\operatorname{bitlength}(y)\le2r$. Summing the bounds on $a_i$
and applying the [integer clock identity](residue.md) gives
$$
 d\le(2^k-1)n,\qquad t=\lceil\log_2(x3^d)\rceil\le n+2d,\qquad
                       B=2^k n.                              \tag{2}
$$
In particular $d\le B$ and $t\le2B$.

For an $r$-bit bound and at most $j$ runs, list all odd tails as
follows. Include 1 with clocks $(0,0)$. If $j>0$, generate the
possible $y$ recursively with bit bound $2r$ and $j-1$ runs.
Choose $1\le b\le 2r-\operatorname{bitlength}(y)$, requiring $b\ge3$
if $y=1$. For $1\le a\le\nu_3(2^b y+1)$ use (1) to recover $z$ and
keep $1<z<2^r$. Add $(a+b,a)$ to the clocks of $y$.
This list is exact, with no duplicates since (1) determines $a,b$
from $z$. Its construction costs $(2^j(r+1))^{O(j+1)}$ bit operations.
The candidates depend only on the small bound and the run budget.

## 2. One test at a given precision

Take integers $1\le r<p<n$ and the first $p$ bits
$w=\lfloor x/2^{n-p}\rfloor$. Call the band $[r,p)$ empty if it
contains none of $\log_2 z_i$ for $1\le i\le l$.
Stop the word just before the **first** run with $z_i<2^r$,
or at 1 if no such run exists. Call that odd endpoint $y$, and let
$s,a$ be the prefix clocks. Define the rational number
$$
                         Q=2^s y/3^a .
$$
If $a>0$, $3\nmid y$ by the last odd operation, and $y$ occurs
on the list in §1 with at most $k-1$ runs. If $a=0$, $x=2^s y$,
so $y$ is obtained just by removing all final zeros of $w$.
In this case $3\mid y$ is allowed. Under the odd-start promise
with $n>p$ the case $a=0$ cannot occur.

For an empty band, the odd inputs of each preceding run start at
height at least $2^p$ and increase at least geometrically with ratio
$3/2$. Multiplication of the affine updates gives
$$
 0\le\log(Q/x)=
    \sum_{\text{odd prefix inputs }v}\log(1+1/(3v))
 \le k\,2^{-p}.
$$
Also $0\le\log(x/(2^{n-p}w))\le 1/w\le 2^{1-p}$. Using
$1/\log 2<3/2$ gives the one-sided test
$$
 0\le \log_2 Q-\log_2(2^{n-p}w)\le (2k+3)2^{-p}.              \tag{3}
$$
A candidate with $a=0$ is included only if the stripped word has at
most $r$ bits and passes the small complete-input check with $k$ runs.
Its center is exactly $2^{n-p}w$. For $a>0$ one searches the listed
tails with $3\nmid y$ and $1\le a\le B$ as in §4.
A match votes for the two clocks obtained by adding $(s,a)$ to
the known clocks of $y$. Multiple matches call for higher precision.
No match resolves the band with no vote.

## 3. Distinguishing the centers

The centers are distinct for different triples $(s,a,y)$.
Equality first gives $s=s'$ by the 2-adic order. If $a<a'$ then
$y'=3^{a'-a}y$ contradicts $3\nmid y'$ since $a'>0$.
The other direction is identical. The restriction on $y$ matters.

For two different centers in a common log window of width at most 2,
$|s-s'|\le 2B+r+2$ since $y,y'<2^r$ and $0\le a,a'\le B$.
Apply E. M. Matveev, [Izvestiya Mathematics **64** (2000), 1217–1269](https://doi.org/10.1070/IM2000v064n06ABEH000314),
Corollary 2.3, (2.4) and (2.6), to the nonzero real linear form
$$
  \Lambda=(s-s')\log2+(a'-a)\log3+\log(y/y').
$$
For the rationals one can take the height bounds $\log 2,\log3,r\log2$.
If $y=y'$, use another copy of $\log2$ with coefficient zero.
In this specialization the factor in the bound for
$-\log|\Lambda|$ can be taken at most $2^{38}$ times the product of
the three bounds and $\log(eB^*)$, where $B^*$ is the largest absolute
coefficient, at least 1. In particular, for an effective absolute $C$,
$$
 |\Lambda|>2^{-C r(1+\log(B+r+2))}.                            \tag{4}
$$
The same conclusion follows from the real estimate in
[Bugeaud–Kaneko, Theorem 2.1](https://arxiv.org/abs/1704.00432).
No qualitative finiteness statement is being used for the precision.

Thus each band is resolved by $p\le C' r(1+\log n+k)$, or by the
complete input if this is shorter. This also holds for the slightly
wider arithmetic test below, including when provisional exponents
$s$ outside the valid clock range are tested. Start at
$p=\max(r+1,\operatorname{bitlength}(2k+6))$. If more than one
candidate survives, double $p$ while keeping $r$ fixed. Apply the
empty-band argument to the **final** band only. The guarantee need
not hold at any discarded precision.

## 4. Finding a match without scanning the clocks

This step is necessary for a bound polynomial in $\log n$. In
particular a loop of length $n$ would not give that bound.

Let $U=2^{p+\operatorname{bitlength}(B)+4}$ and $E=U2^{-p}$.
For each $v$ needed below, compute an integer $L_v$ within two
units of $U\log_2 v$. Take $p$ large enough that $(2k+5)E+1\le U$.
For a fixed tail define
$$
        J=L_w-L_y+(2k+4)E .
$$
Test $1\le a\le B$ by
$$
 (J+aL_3)\bmod U<(2k+5)E+1,\qquad
 s=n-p+\left\lfloor\frac{J+aL_3}{U}\right\rfloor .           \tag{5}
$$
Indeed the total error in the scaled linear expression is at most
$2(B+2)<E$. Thus (3) implies (5), and (5) puts the log difference in
$[-2,2k+5]2^{-p}$. This proves the separation assertion used in §3.
For an accepted vote require $a\le s\le2B$.
There is no exact comparison of real logarithms.

For $0<c\le m$ the indicator of $z\bmod m<c$ is
$\lfloor z/m\rfloor-\lfloor(z-c)/m\rfloor$. Summing on the progression
in (5) therefore uses two sums
$$
          F(N,m,A,B')=\sum_{i=0}^{N-1}\left\lfloor
                                      (Ai+B')/m\right\rfloor .
$$
Extract the quotients of $A,B'$ modulo $m$, contributing an arithmetic
progression. Once $0\le A,B'<m$, put $AN+B'=mu+v$ with $0\le v<m$.
If $u=0$ return zero. Otherwise transposing the count of lattice points
gives $F(N,m,A,B')=F(u,A,m,v)$. In fact the contribution at height
$j=1,\ldots,u$ is $\lfloor(A N+B'-jm)/A\rfloor$.
The successive moduli follow Euclidean division. A unique hit is
located by binary search on the upper index of the sum. All operands
have bit length polynomial in $p+\log B$.

Here are the rounding details for the [integer implementation](verify_prefix_clocks.py).
Normalize $v$ by a binary shift to $1\le z\le2$. For a desired scale
$U=2^b$, use $h=b+\operatorname{bitlength}(b)+12$ working places.
Use the first $h$ terms of
$$
 \log z=2\sum_{j\ge0}\frac{u^{2j+1}}{2j+1},\qquad
 u=(z-1)/(z+1)\in[0,1/3].
$$
Store $2^h u$ rounded down, and after each term multiply by $u^2$
and round down. The error in a stored power stays below $9/8$ units.
Rounding down each summand too, the total error for $2^h\log z$
is below $4h+1$, including the geometric remainder. Stopping when
the stored power is zero gives exactly the same lower sum.
The denominator for $2^h\log2$ is at least $2^{h-1}$.
The ratio error after scaling by $U$ is at most
$4(4h+1)2^{b-h}<1$. One final floor and the exact integer part
give the claimed error below two units.

## 5. Why voting works

Start at $r=1$, resolve a band, and for the next band set $r$ to the
previous final $p$. The bands are disjoint, even with adaptive choices
of endpoints.

* For odd $x$ use $2k-1$ bands. The first odd run starts at $x$ and
  lies above all bands with $p<n$. At most $k-1$ bands are occupied.
  Thus the true answer gets at least $k$ votes and every other answer
  gets at most $k-1$.
* For unrestricted $x$ use $2k$ bands. At most $k$ are occupied.
  More than $k$ votes settle the answer. If this never happens then
  all $k$ run starts must occur in these bands, otherwise the true
  answer would have at least $k+1$ votes. In particular the first
  odd input is less than $2^p$ at the last precision. Stripping the
  trailing zeros of the prefix gives that input exactly. Check it
  by (1) and add the initial halvings.

One can stop as soon as the indicated number of votes is reached.
If $p$ reaches $n$ earlier, evaluate (1) directly on the full input.
The proof concerns inputs obeying the promise. Declaring a failure
when the available prefix is exhausted permits an external user to
supply fewer bits than the worst case.

Including the factor two for precision doubling in §3, the final
number of bits examined is at most
$$
 \min\big\{n,\ [C_1(1+k+\log n)]^{2k-\epsilon}\big\},
 \qquad \epsilon=\mathbf 1_{\{\text{odd start promised}\}}.    \tag{6}
$$
The implementation also permits externally truncating the last
precision increase at the available prefix length. All successful
bands still obey the same proof. The tail construction, Euclidean
sums and integer logarithms take
$(2^k(P+1+\log n))^{O(k+1)}$ bit operations with $P$ the bound in (6).
If the whole start is needed it has at most $P$ bits. This proves
Theorem 1. For growing $k=o(\log n/\log\log n)$ the bit count in (6)
is $n^{o(1)}$. The displayed running time is $n^{o(1)}$ when
$k=o(\sqrt{\log n/\log\log n})$.

## 6. A smaller exponent by starting over

**Theorem 2.** For $k\ge2$, the exponents in Theorem 1 can be reduced
to $2k-1$ for arbitrary starts and $2k-2$ for odd starts, with the
same polynomial bit complexity. For $k=1$ one can use $O(M^2)$ bits
for arbitrary starts and $O(M)$ bits for odd starts, where
$M=1+\log(1+\log n)$.

Let $b=k$ for general starts and $b=k-1$ when oddness is promised.
Start with $m=b+k-1$ bands for $k\ge2$. A total of $b+1$ votes for
any pair still settles the answer. Otherwise at least $k-1$ bands
are occupied, since each unoccupied band voted for the true answer.
If $P$ denotes the highest precision used, **at most one** run
starts at an integer $\ge 2^P$. Here $P=O_k(N^m)$, and as before
we are done if all the digits were read.

If the first odd input is below $2^P$, (2) gives $d\le 2^k P$.
Otherwise the next start $y=z_2$ is below $2^P$, allowing $y=1$.
Equation (1) gives
$$
                  3^{a_1}\mid 2^{b_1}y+1,\qquad 3\nmid y .
$$
Apply the [rational form of Yu's estimate in Bugeaud and Kaneko,
Theorem 2.1, (2.2)](https://arxiv.org/pdf/1704.00432#page=4)
with prime 3, bases $2,-y$ and exponents $b_1,1$. Both bases are
units at 3 and the product is negative, hence different from 1.
As $b_1\le 2B$, this bounds $a_1$ by $C P\log(3B)$ with an
effective absolute $C$. Apply (2) to $y$ as well. In either case
$$
 d\le G:=\left\lceil (2^k+C\log(3B))P\right\rceil.            \tag{7}
$$
Take any effective integer upper bound of the same order if the
rounding in (7) is inconvenient.

Restart with $2b+1$ bands, using $G$ in place of $B$ as the upper
bound on $a$ and in the arithmetic scale in (5). Retain the original
upper bound on $s$, or use $n+2G$. In (4) only **differences** of
exponents matter. All survivors have $|s-s'|\le 2G+r+2$, even when
each $s$ is of order $n$. Consequently for a fixed number of bands
each new precision is at most $O_k(M)$ times the preceding one,
by induction from $r=1$ and $\log(3G)=O_k(M)$. These bands yield
a majority and use $O_k(M^{2b+1})=O_k(N^m)$ bits. Both passes use
the same leading digits of the same input. They require no labels
for the occupied bands.

For $k=1$, either $d=0$ or $b_1$ is odd and
$d=a_1\le\nu_3(2^{b_1}+1)=1+\nu_3(b_1)$ by lifting the exponent.
Thus take $G=1+\lceil\log_3(2B)\rceil$ at the outset. Use the
one-band or two-band rule of §5, including its tie rule. Only
the real estimate is needed in this case.

### A sharp obstruction for odd starts with one run

Let $\gamma=\log_2 3$. There are arbitrarily large integers $h$ and
integers $j$ with $|\eta|=|(\gamma-1)h-2j|<2/h$ by Dirichlet
approximation to $(\gamma-1)/2$. Set $u=3^h$ and $b=u-2j$.
Consider the odd starts obtained from (1) with $y=1$ and respective
run lengths
$$
                      (a_1,b_1)=(1,b),\quad (h+1,u).
$$
Both lengths of the zero block are odd and at least three for large
$h$. The second divisibility follows from $\nu_3(1+2^u)=h+1$.
After division by $2^{b-1}$ the two starts equal
$$
        4/3+O(2^{-b}),\qquad (4/3)2^{-\eta}+O(2^{-b}) .
$$
In particular both have $n=b$ bits. The distance of $4/3$ to
$2^{-p}\mathbb Z$ is exactly $2^{-p}/3$. Taking
$p=\lfloor\log_2 h\rfloor-C_2$ with a sufficiently large absolute
integer $C_2$ puts both numbers in the same cell. Their clocks differ.
Since $\log n\sim h\log 3$, a decoder using a contiguous initial
segment needs $\Omega(M)$ bits on a subsequence, even with the
promise of exactly one run and an odd start.

## 7. The number of repeated words in place of the number of runs

A block here is $w^m$ where $w$ is a nonempty binary word of length
at most $L$ and $m\ge1$. There is no bound on $m$. Assume a first
visit with a concatenation of at most $K$ such blocks. Neither the
words nor the exponents are given to the decoder.

**Theorem 3.** Fix $K,L\ge1$ and let $g=\lfloor K/2\rfloor$.
Put $b=\lfloor(K-1)/2\rfloor$ for general starts and
$b=\max(0,g-1)$ if oddness is promised. Under the block promise both
clocks can be recovered in $\operatorname{poly}_{K,L}(1+\log n)$
bit operations. The following prefix lengths suffice, always capped
at $n$.

| Range | Leading bits |
| --- | --- |
| $g=0$ | $O_L(1)$ |
| $g=1$ | $O_{K,L}(M^{1+b})$ |
| $g\ge2$ | $O_{K,L}(N^{b+g-1})$ |

One may use $O_{K,L}(N^{2b+1})$ throughout without the 3-adic
linear-form estimate. For a promise of at most $J$ pieces that may
end in a partial copy, take $K=2J$ by splitting off the fragments.
The [periodic jump algorithm](periodic-jumps.md) checks a block
promise on a *complete* input.

### Heights and cuts

Set $h(X)=\log_2(X+1)$. For a word $w$ of length $l$ with $j>0$
ones let $2^l T^l X=3^j X+c$ on its parity class. Set
$A=3^j-2^l$ and $F(X)=AX+c$. For a block $w^m$ with start $X$
and end $Y$,
$$
                       2^{ml}F(Y)=3^{mj}F(X).                \tag{8}
$$
Here $A$ is prime to both 2 and 3, and $3\nmid c$ by considering
the last one. Neither value of $F$ vanishes, as the first copy
would return to its own start before or at a first visit.
Consequently $ml\le h(X)+O(L)$ and
$mj\log_2 3\le h(Y)+O(L)$, by divisibility and $|F(v)|\le 3^L(v+1)$.
A single step changes $h$ by at most one. In particular
$h(Y)\le 2h(X)+O(L)$ and
$$
 h(X)\le h(Y)+ml\le (1+L/\log_2 3)h(Y)+L^2 .
$$
The quadratic term comes from multiplying a bound on the number
of ones by the length of a copy.
The same comparison holds for every intermediate height. Indeed
apply it at each whole-copy boundary and allow $L$ more steps.
A pure zero block has length at most $h(X)$ and cannot increase
the height. Thus every suffix starting at a block boundary has length
$O_{K,L}(h(X))$ if its first value is $X$, including the whole input
with $h(x)\le n$.

Group consecutive blocks with a one, with pure zero blocks separating
the groups. For each group let $z$ be its **first odd input**.
At most $L-1$ initial halvings are needed to reach $z$ inside that
group. By the comparisons above there is an effective $C=C(K,L)$
such that the group has length at most $C h(z)$ and every state in
it has height at least $h(z)/C$. A group at the very end of the
word has $h(z)\le C$ since its endpoint is 1. Call all other groups
counted groups. Each consumes a block with a one and is followed by
a pure zero block. There are at most $g$ counted groups.

Choose a fixed integer $r_0>C+1$. For a test using $p$ leading
bits and tails $y<2^r$, $r\ge r_0$, use the band
$$
                       [r,R),\qquad R=C' p
$$
for $\log_2 z$, with a sufficiently large fixed integer $C'$.
Start the next band at $R$. A group above the band contributes
at most $O_{K,L}(h(z)2^{-h(z)/C})\le 2^{-p}$ to the natural log
error. The inequality follows by taking $C'$ large, uniformly in
$p\ge1$. Cut at the first $z<2^r$ or at the terminal 1. If the
band is empty, each group traversed before this cut is above the
band. The initial halvings in the group cut into contribute nothing.
Test (3) now holds with $k$ replaced by $K$.

A cut inside the first copy of a word leaves at most one extra
fragment, so the odd tail is a concatenation of at most $K+1$ blocks.
For the small list, enumerate those patterns and exponents, using
the length bound $O_{K,L}(r)$ already proved. Invert the affine
formula from 1 and check integrality, size and first visit. For a
positive integral inverse the parities follow by reduction modulo 2
and cancellation, as in the [prefix formula](periodic-jumps.md).
At length at least two require the last two bits to be zero. They
give $4\to2\to1$, ruling out any earlier visit since 1 stays in
$\{1,2\}$. Conversely every first visit of length at least two ends
that way since the odd predecessor of 2 is 1. Lengths zero and one
are checked directly. This costs a polynomial in $r$ for fixed
$K,L$. Remove duplicates
by the value of $y$. If $a=0$ the stripped prefix gives the only
candidate, for which the same list suffices. If $a>0$ require
$3\nmid y$ as before. These are all the changes needed in (3)–(5),
with a known $O_{K,L}(n)$ bound on both clocks. The case of a complete
input can also be decided by the small-list method at $r=n$.

If $R+L\ge n$, use the complete input. Otherwise a first group
starting the word has its first odd input above the band. This always
applies for odd starts. For arbitrary starts with even $K$ it also
applies when all $g$ counted groups are used, since these consume
all $K$ blocks. Terminal groups are below the first band. Therefore
at most $b$ bands are occupied. This proves the real-estimate
version with $2b+1$ votes, counting a band with no match as an
abstention. At each stage $R=O_{K,L}(r N)$. When $g=0$, either the
word consists entirely of halvings or $h(x)$ is bounded in terms
of $L$, proving the first row.

### Bounding the odd count when only one group is large

We give the extra detail needed when several different patterns with
ones are adjacent. Let $P$ be at least $r_0$, and suppose at most one
counted group has first odd input $\ge2^P$. Groups below this threshold
contribute $O_{K,L}(P)$ odd steps in total. The end of the remaining
group, if it exists, is $2^v y$ for $v=O_{K,L}(n)$ and $y<2^P$.
Here $y$ is the next first odd input or 1, and $v$ includes any
initial halvings of the next group.

Work backwards through the blocks of this group. At a current block
let $H$ be the total length of the blocks of the group already
inverted. Its endpoint is $U'2^v+V'$ for rationals $U'\ne0,V'$
of logarithmic height $O_{K,L}(P+H)$ by inversion of the affine
formula for $H$ steps. Here the logarithmic height of a rational
means the log of the largest absolute numerator or denominator in
lowest terms. Hence (8) gives
$$
      mj\le \nu_3(U2^v+V),\qquad U=AU',\quad V=AV'+c.
$$
The sum is nonzero. If $V=0$ or the two valuations differ, its
valuation is $O_{K,L}(P+H)$. Otherwise factor out $-V$ and apply
Yu to $2^v(-U/V)-1$, with $-U/V$ a 3-adic unit of logarithmic
height $O_{K,L}(P+H)$. This gives
$$
                 ml\le Lmj=O_{K,L}((P+H)N).
$$
Induction over at most $K$ blocks now gives
$d=O_{K,L}(P N^K)$. The length of the subsequent pure zero block
was used only inside a logarithm.

For $g\ge2$ take $b+g-1$ bands first. If no answer has $b+1$
votes, at least $g-1$ bands were occupied. Thus at most one counted
group is above their last endpoint $P=O_{K,L}(N^{b+g-1})$.
The improved odd-count bound gives a second pass of $2b+1$ bands
with endpoints $O_{K,L}(M^{2b+1})$ in total, just as in §6.
For $g=1$ use this improved bound immediately with $P=r_0$.
When $b=0$ one band suffices. When $b=1$ use two bands. If there
are fewer than two votes for the same answer, the only possible
counted group lies in a band and the initial odd input is therefore
less than $2^R$ at the final endpoint. Read $R$ bits, strip the
zeros and test the resulting small start exactly. This proves the
table. In these applications, if there is a large counted group
then there are $g$ counted groups in total. They consume at least
$2g$ blocks. This leaves at most one extra block, so the exponent
$K$ in the bound on $d$ can even be reduced to $1+(K\bmod 2)$.

### A family with arbitrarily many odd runs

Take $m\ge1$, $v=2\cdot 3^{m-1}$ and
$$
                 x=1+4^m(2^v-1)/3^m .
$$
By lifting the exponent, $\nu_3(2^v-1)=m$. At time $2i$,
$0\le i\le m$, the state is $1+4^{m-i}(2^v-1)/3^{m-i}$.
For $i<m$ this is odd and the next state is twice the next displayed
value. The last value is $2^v$. Thus the first word is $(10)^m0^v$,
with $t=2m+v$, $d=m$ and $D=3m+v$. Here $K=L=2$ works for every
$m$. A decoder with this promise need not know $m$ or the particular
form of this family.

## 8. Reproducing the high-bit examples

The following is an example of Theorem 1 with a proof of the promise.
Let $e=6\cdot 2^{50}+2$, $z=(2^e-1)/3$ and
$x=(2^e z-1)/3$. As $2^e\equiv4\bmod9$, $z\equiv1\bmod3$
and $x,z$ are odd integers. The two equations $3x+1=2^e z$ and
$3z+1=2^e$ give the word $10^{e-1}10^{e-1}$, so the answer must
have $t=2e$, $d=2$. Also
$$
            x=(2^{2e}-2^e-3)/9,\qquad n=2e-3 .
$$
For $p=65$ the prefix is $\lfloor 2^{p+3}/9\rfloor$. Indeed the
discarded correction after scaling is below $1/9$, and the leading
term has fractional part at least $1/9$. No string with $n$ digits
is needed. The decoder gets only $n$, the prefix, the run budget
and the oddness flag.

~~~console
$ python3.13 -B verify_prefix_clocks.py 13510798882111489 0x1c71c71c71c71c71c --runs 2 --odd
under the run promise: shortcuts=13510798882111492, odd=2, ordinary=13510798882111494, prefix bits=65, bands=2
~~~

Multiplying by $2^{2^{38}}$ leaves the leading digits unchanged.
An extra digit suffices here without an oddness promise.

~~~console
$ python3.13 -B verify_prefix_clocks.py 13511073760018433 0x38e38e38e38e38e38 --runs 2
under the run promise: shortcuts=13511073760018436, odd=2, ordinary=13511073760018438, prefix bits=66, bands=3
~~~

For a comparison on a complete input take $z=(2^{4094}-1)/3$ and
$x=(2^{4096}z-1)/3$. Since $4094\equiv2\bmod6$, $z\equiv1\bmod3$
and $2^{4096}z\equiv1\bmod3$.
The start has 8187 bits. The decoder reads 33 and gives
$(t,d,D)=(8190,2,8192)$, also obtained by the full run check.
The [tests](test_prefix_clocks.py) compare the answer on small starts
against direct iteration, including all available prefix lengths.
They also exercise a one-run input of length $2^{160}-1$ with only
its high bits constructed.

## 9. Relation to earlier methods

The empty-band argument has an antecedent in
[Stewart's work on digit representations](https://doi.org/10.1515/crll.1980.319.63).
A particularly close version appears in
[D. Sharma, §3, (4)–(11)](https://arxiv.org/pdf/2311.17348#page=5)
([published paper](https://doi.org/10.5486/pmd.2025.10149)).
There, a gap among the digit positions in two bases allows one to
compare two truncated representations by linear forms in logarithms.
Here the band refers to **intermediate integers on a trajectory**.
The one-sided estimate (3), the restriction at 3, voting without knowing
which bands are empty, and the modular interval search turn that
comparison into a recovery procedure for first-visit times.

For another use of the finite and infinite places in the same run
equations see [prime factors of shifted starts](smooth-shift-runs.md).
For comparison with prediction on unrestricted successful inputs see
[leading bits](leading-bits.md). That sampling problem makes no
assumption about a bounded number of runs or blocks. The difference
in input classes is essential. A prefix with an admissible completion
can also have completions that violate the run or block promise.
