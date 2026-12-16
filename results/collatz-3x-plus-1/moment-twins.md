# Two merging Collatz paths with equal position sums

Let $T(2x)=x$, $T(2x+1)=3x+2$. Write $t(x)$ for first arrival at 1
in shortcuts, $d(x)$ for the odd input count to that time and
$D(x)=t(x)+d(x)$ for ordinary time. For $j\ge1$ put
$$
 P_j(x)=\sum_{i<t(x)}\binom ij\big(T^i x\bmod2\big).
$$

**Theorem.** There is an absolute $C>1$ with the following property.
For all integers $p,r\ge1$ there is an integer
$h\le (p+1)C^r$ and there are arbitrarily large positive $x$ such that
for $y=3x+2$,

* both starts have their first $p$ input parities odd, so
  $x\equiv y\equiv-1\bmod 2^p$,
* $T^h x=T^h y$, both first visits exist and $t(x)=t(y)>h$,
* $d(x)=d(y)+1$, hence $D(x)=D(y)+1$,
* $P_j(x)=P_j(y)$ for $1\le j\le r$.

The paths can be chosen to have different parities at $h-1$.
The whole construction through the meeting and the existence of
arbitrarily large successful representatives are elementary.

With the progression count specified in §6, one can choose
$$
 h\ \ll\ \log x\ \ll\ t(x)\ \ll\ h                         \tag{1}
$$
with absolute constants, allowing a fixed increase of $C$. In particular,
given $0<\eta<1$, for every sufficiently large $H$ there is such a
pair with both first arrivals in at most $H$ shortcuts,
$p\ge H^{1-\eta}$ and $r\ge c_\eta\log H$. The same conclusion
holds for a bound of $H$ on the ordinary times by adjusting constants.
For each sufficiently large bit length $n$ there are $2^{n-o(n)}$
such $n$-bit starts $x$ with $p\ge n^{1-\eta}$, $r\ge c_\eta\log n$
and $t(x)=(2/(2-\log_2 3)+o(1))n$. Their partners $3x+2$ need
not have the same bit length.

The question is which summaries determine an odd count. The two
inputs share the short binary residue, the indicated moments and
even the exact shortcut arrival time. Their full binary expansions
are different and $y$ is larger than $x$. No lower bound on the time
to compute a visit from the full input follows. The simpler
[gap construction](moment-recovery.md) allows $p$ to be a fixed
fraction of a bound on the last odd position, with no comparable
bound on the arrival time.

## 1. Two paths and one polynomial

At each step keep a relation between the current inputs $u,v$ of the
form $v=3^k u+b$. For a reversed relation $u=3^k v+b$ give the
exponent sign $-k$. In particular both orientations at $k=0$
have signed exponent zero. If the parities are $a,b'$ respectively,
the signed exponent updates as
$$
                  k_{i+1}=k_i+b'-a
$$
because the affine slopes update in this ratio. Start at $v=3u+2$,
with $k_0=1$, and end at equality with $k_h=0$. Thus, writing $a_i,b_i$
for the two input parities at time $i$, we have
$$
 \sum_{i=0}^{h-1}(a_i-b_i)z^i
       =1+(z-1)K(z),\qquad K(z)=\sum_{i=1}^{h}k_i z^{i-1}.
 \tag{2}
$$
We will arrange
$$
                   K(z)\equiv0\pmod{(z-1)^r}.              \tag{3}
$$
The coefficient of $(z-1)^j$ on the left of (2) is then zero
for $1\le j\le r$ and one for $j=0$. A common continuation
after the meeting contributes equally to both words at each position.

### The transitions

Use the following names for relations $v=3^k u+b$.
A minus sign on a name exchanges the two inputs, including the two
parity columns in all its transitions. Write $M$ for equality.

| Name | $(k,b)$ | Parities $(a_i,b_i)$ and next state |
|---|---|---|
| $U$ | $(1,2)$ | $11\to U$, $00\to B$ |
| $B$ | $(1,1)$ | $01\to C$, $10\to M$ |
| $C$ | $(2,2)$ | $11\to D$ |
| $D$ | $(2,-1)$ | $10\to E$ |
| $E$ | $(1,-2)$ | $00\to S$, $11\to F$ |
| $F$ | $(1,-4)$ | $00\to E$ |
| $S$ | $(1,-1)$ | $01\to D$, $10\to V$ |
| $V$ | $(0,-1)$ | $01\to S$, $10\to -U$ |

Every entry follows by applying the two affine updates. For instance
at $V$, $v=u-1$ and the pair $10$ gives
$(3u+1)/2=3(v/2)+2$. Each prescribed first parity forces the
second on the stated relation, also when the relation is reversed,
since the coefficient $3^k$ in the given orientation is odd.
Consequently any finite path in this table from $U$ is realized
on an entire binary class of initial $x$. Prescribing the first word
of length $h$ determines exactly one class modulo $2^h$ by the
[affine word identity](positions.md). Induction then gives the
second word for $y=3x+2$.

The following paths will be used repeatedly. A path contributes the
successive signed exponents **after** its steps, in the order used
in $K$.

* $S,D,E,S,V,S$ and $S,D,E,F,E,S$ are two loops of length five.
  They have lists $(2,1,1,0,1)$ and $(2,1,1,1,1)$.
  Replacing the former by the latter changes just the fourth
  coefficient by $+1$.
* Appending $S,V,S$ to either gives the same option for loops of
  length seven.
* $S,V,-U,-B,-C,-D,-E,-S$ changes orientation in seven steps.
  A loop of length seven keeps it. The exchanged paths have all
  exponents negated.
* From $U$ take $p$ steps $11$, then the five steps through
  $B,C,D,E,S$. From $S$ the terminal path $S,V,-U,-B,M$ takes
  four steps, with unequal final input parities.

The middle part to be constructed starts and ends at $S$.


## 2. A long path with a small error at its boundaries

Work in Laurent polynomials modulo $(z-1)^r$. Negative powers are
allowed since $z$ is a unit at 1. An elementary fact used below is that
$z^a\bmod (z-1)^r$ depends polynomially on the integer exponent $a$,
of degree less than $r$, by the binomial expansion.

Choose a large integer $L$ with $L-7$ divisible by 70.
Later we will take $L$ of order $(p+1)C_0^r$. Make blocks of $L$
steps. In each positive block use the first half of the first $L-7$
steps for the five-step loops, and the second half for the seven-step
loops. Alternate the two options in each group. Thus, at positions
spaced by 5 in one half and by 7 in the other, one can independently
make a single change of $+1$ or leave the coefficient unchanged, then
a single change of $-1$ or leave it unchanged, and so on in alternation.
A negative block uses the exchanged paths and reverses the allowed
signs. Use the last seven steps to keep or change orientation.
The only baseline difference between those two choices in a positive
block occurs within its last seven positions.

Write $U_0(z),U_1(z)$ for the baseline lists of signed exponents
in a positive block keeping or changing orientation. Let
$A=(U_0+U_1)/2$, $B=(U_0-U_1)/2$. A block whose initial and final
orientations are $\sigma,\sigma'\in\{1,-1\}$ gives
$\sigma A+\sigma' B$. The polynomial $2B$ is integral, supported
on $L-7,\ldots,L-1$, with bounded sum of absolute coefficients.
This statement concerns the baseline before any single-site changes.

Put $m=2^r$ and prescribe orientations at the beginnings of the $m$
blocks by
$$
 \sum_{i=0}^{m-1}\sigma_i w^i
             =\prod_{l=0}^{r-1}(1-w^{2^l}).
$$
Each $\sigma_i$ is a sign by binary expansion. Put $\sigma_m=\sigma_0=1$.
Substituting $w=z^L$ and using divisibility by $(z-1)^r$ gives
$$
 \sum_{i=0}^{m-1}z^{Li}(\sigma_i A+\sigma_{i+1}B)
               \equiv z^{-L}B(z)(z^{mL}-1).
 \tag{4}
$$
In the right side $B$ can have half-integer coefficients. Nevertheless
$(z^{mL}-1)/2$ is congruent to an **integer** polynomial in $z^L$
of degree at most $m$ and sum of absolute coefficients at most $2^{r+1}$.
Indeed with $u=z^L$ use
$$
 \frac{u^{2a}-1}{2}=(u^a-1)+(u^a-1)\frac{u^a-1}{2}
$$
successively at $a=m/2,m/4,\ldots,1$. The residual product has
at least $r$ factors vanishing at one. All retained products have
total degree at most $m$, and the coefficient sums are bounded by
$2,4,\ldots,2^r$ respectively. Multiplication by $z^{-L}(2B)$
therefore proves the following precise description of the error.

Let $b=p+5$ be the length before the blocks and $h=b+mL+4$ the
total length. Add the initial and terminal lists to (4) with the
proper shifts. The negative of the resulting baseline $K$ is
congruent to a sum of at most
$$
                 (p+1)C_1^r                                   \tag{5}
$$
signed monomials, each of exponent $b+iL+v$ with
$0\le i\le m$ and $|v|\le p+12$. Multiplicities are counted in
(5). The constants in this construction are absolute. It remains
to realize these monomials using only the allowed single-site
changes inside the blocks.

## 3. Moving a monomial to a group of available sites

We give the details of the integer interpolation. They avoid
assuming that a set of congruent exponents spans every integral
Taylor polynomial at one.

Assign a boundary $b+iL$ with $i<m$ to the block beginning there.
Assign the last boundary to the last block, which ends there.
In its assigned block a target exponent $e=b+iL+v$ is within
$p+12$ of one end. The available sites in each group form a
consecutive part of an arithmetic progression with step $a=5$ or $7$.

### Changing the residue of the exponent

For each step $a$, take the $r$ consecutive exponents
$f_j=f_0+aj$, $0\le j<r$, in the **infinite** progression of that
group, with $e\le f_0<e+a$. Interpolate in the exponent from these
nodes to $e$. For $u=(e-f_0)/a\in(-1,0]$ the weights are
$$
 c_j=\prod_{\substack{0\le l<r\\l\ne j}}\frac{u-l}{j-l}
     =\binom uj\binom{r-1-u}{r-1-j}.
$$
The second equality follows by splitting the product at $j$.
Their absolute values are at most $2^r$, since
$|\binom uj|\le1$ and $\binom{r-1-u}{r-1-j}\le\binom r{r-1-j}$.
Their denominators divide $a^{2r}$. Indeed in the product formula
the numerator before division by $a^{r-1}$ consists of the integers
$e-f_0-al$ with $l$ running through $0,\ldots,j-1$ and
$j+1,\ldots,r-1$. For any prime $q\ne a$ and $k\ge1$, among any
$q^k$ consecutive $l$ exactly one such integer is divisible by
$q^k$. Thus these two strings contain enough factors to cancel
the $q$-part of $j!(r-1-j)!$. The remaining denominator has
$a$-valuation at most $r-1+v_a((r-1)!)<2r$.
Zero weights cause no problem.

It follows that $a^{2r}z^e$ is congruent to an integer combination
of $z^{f_j}$ with sum of absolute coefficients $\le C_2^r$.
The powers $5^{2r}$ and $7^{2r}$ are coprime. Use a Bézout identity
for them with multipliers bounded respectively by $7^{2r}$ and
$5^{2r}$, obtained by taking the first multiplier in
$[0,7^{2r})$. Combining the two interpolations expresses $z^e$
using both progressions with integral coefficient sum in absolute
value at most $C_3^r$. Each new exponent is within $p+12+7r$
of the assigned boundary.

### Moving into the interior

In coordinates relative to the block beginning, choose the intervals
$[L/8,3L/8]$ in the group of step 5 and $[5L/8,7L/8]$ in the group
of step 7. For large $L$ both are inside their respective groups
and have room on the right for an extra displacement of $L/32$.
For a new exponent $f$ from its progression, choose a positive
multiple $\Delta$ of its step in
$[L/(32r),L/(16r)]$, possible for sufficiently large $L/r$.
Move from $f$ in the direction into the block.
If $L\ge 32(p+12+7r)$, we can take $r$ consecutive nodes
$$
           f\ \pm\ (n+j)\Delta,\qquad 0\le j<r ,
$$
inside the chosen interval with $1\le n\le 64r$. Indeed take $n$
at first entry. The overshoot and the remaining displacements
together cost at most $r\Delta\le L/16$.
Interpolation to $f$ now uses the integer weights
$$
       (-1)^j\binom{n+j-1}j\binom{n+r-1}{r-1-j}
$$
as in [the gap argument](moment-recovery.md#3-a-gap-before-the-first-adjustable-coefficient).
Their sum in absolute value is at most $C_4^r$.
Thus all targets in (5) together are congruent to at most
$$
                       (p+1)C_5^r                              \tag{6}
$$
signed monomials at sites of the indicated interior intervals.
Here the same site may still occur many times, with either sign.


## 4. Resolving signs and collisions

At site $f$ in a group with step $a$, let $\sigma_f$ be its allowed
sign. The allowed sign at $f+aj$ is $\sigma_f(-1)^j$ as long as
both positions are in the group. We need to realize a unit target
$s z^f$ for $s\in\{1,-1\}$.

For odd $q\ge1$ put
$$
 E_q(u)=1-\prod_{i=0}^{r-1}(1-u^{q3^i}),\qquad
 F_q(u)=1-\prod_{i=r}^{2r-1}(1-u^{q3^i}).
$$
Both are congruent to 1 modulo $(u-1)^r$. If $s=-\sigma_f$, use
$s z^f E_q(z^a)$. If $s=\sigma_f$, use
$s z^f E_q(z^a)F_q(z^a)$. Each is congruent to the target.
Every term has coefficient $\pm1$, since the selected powers of
3 in a subset sum are unique and the two ranges are disjoint.
Every new site has the form
$$
       f+a q j,\qquad 1\le j<3^{2r}.
$$
In the first polynomial the sign is $-s(-1)^j$ since each power of
3 is odd. In the second it is $s(-1)^j$ since two factors contribute
one extra minus sign each. These are both precisely the allowed
signs at the new sites, as $q$ is odd.

Choose $q$ greedily for all targets of (6). At most
$(p+1)C_5^r 3^{2r}$ sites have already been used at any stage.
For each used site and each possible $j$, at most one $q$ causes
a collision. Hence one can choose an odd positive
$q\le(p+1)C_6^r$. All displacements are at most
$(p+1)C_7^r$, so by choosing $L$ initially sufficiently large
they are at most $L/32$. The sites stay in their groups. No two
changes use the same loop. Every change is an actual choice in
the transition table with the prescribed orientations unchanged.

All constants in (5)–(6) and the last two bounds are independent
of $L$. We may therefore choose $L$ to be the least integer
congruent to 7 modulo 70 above $(p+1)C_8^r$ with a sufficiently
large absolute $C_8$. This meets all the size conditions. It
gives $h=p+9+2^r L\le(p+1)C^r$ after a fixed change in the
constant. The sum of the changes is the negative of the baseline
modulo $(z-1)^r$. This proves (3), hence the moment identities
and the difference of one odd input by (2).

## 5. Realization with successful inputs

The constructed path through the meeting fixes one parity word $w$
of length $h$ for the first input. The second input has the stated
word by the transition table. By [the realization argument](moment-recovery.md#4-realization-at-a-first-arrival),
we can take arbitrarily large $x$ with this word and $T^h x$ a
power of two. Then $x,y>2^h$ exclude all visits up to the meeting.
Both paths continue identically to 1. This completes the elementary
part of the theorem.

## 6. Realization with a short common continuation

Here the extra input is the uniform positive count on a central
shortcut date in [Minimum local time](minimum-local-time.md), (3)
with global minimum 1. This is a project research manuscript.
In particular, for some $\kappa>0$, every class of an odd modulus
$Q\le X^\kappa$ has at least $c X/(Q\sqrt{\log X})$ positive
representatives through $X$ whose first shortcut visit to 1 is at
the nearest integer to $2\log_2 X/(2-\log_2 3)$, for all sufficiently
large $X$. This uses the positive minimum of its continuous periodic
profile. The elementary construction above does not establish this
analytic estimate.

For $e=\sum w_i$ and $C_w$ from the affine word identity, the condition
$$
                2^h v\equiv C_w\pmod{3^e}
$$
is one class for the common landing $v$. Put $X=2^{Ah}$ with fixed
$A$ so large that $3^h\le X^\kappa$ and $X^{1/2}>4\cdot 3^h$.
The count just stated gives $v$ in the class with $X^{1/2}<v\le X$.
Indeed the smaller range removes at most $X^{1/2}/3^e+1$ candidates.
Then
$$
               x=(2^h v-C_w)/3^e
$$
is integral, exceeds $2^h$ since $0\le C_w<2^h 3^e$, and has
the desired word. The transition table forces $T^h y=v$ as well.
Thus both shortcut dates are $h+O(\log X)$ and
$h\ll\log x\ll h$, which proves (1). The construction allows a
larger fixed $A$ to cover all the required sizes of $X$.

For the last assertion take $p=\lceil H^{1-\eta}\rceil$,
$r=\lfloor c'_\eta\log H\rfloor$ with $c'_\eta\log C<\eta/2$.
Then $h=O(H^{1-\eta/2})$ and both ordinary times are at most $H$
for large $H$. If desired we can also make $h$ of order $H$ by enlarging
$L$ to be the largest integer congruent to 7 modulo 70 below
$c H/2^r$ for a sufficiently small constant $c>0$. The lower
requirements on $L$ still hold and the bound for the total time
is unchanged.

For the bit-length statement make the first choice with $H=n$,
so that $h=o(n)$. Set $X=3^e 2^{n-h}$. Take common landings $v$
in $(X/2,X]$ in the indicated odd class, with first arrival at
time $2\log_2 X/(2-\log_2 3)+O(\sqrt n)$. Their number is
$\gg X/3^e$. Indeed the conditional Gaussian date limit on this
octave and positive limiting mass for minimum 1 follow from
[Minimum local time](minimum-local-time.md), (6) and (28), by
subtracting the counts at $X/2$ from those at $X$. Here
$3^e\le X^\kappa$ for large $n$, even after decreasing $\kappa$,
since $e\le h=o(n)$. Removing $v\le X/2+C_w/2^h$ from the
octave loses at most two members of the class. For all remaining
landings the formula for $x$ gives $2^{n-1}<x<2^n$ since $C_w>0$.
The distinct starts number $\gg 2^{n-h}$ and their shortcut clocks
have the stated asymptotic. This proves the claim.

## 7. Relation to other results

* Pairwise coincidence questions go back at least to
  [Garner](https://doi.org/10.1016/S0012-365X(85)80020-0).
  [Elia and Tucker](https://arxiv.org/abs/1511.09141) study
  neighboring starts and exhibit a counterfamily to a proposed
  necessary pattern. [LaDue](https://www.fq.math.ca/Papers1/56-2/ladue121517.pdf)
  treats a neighboring family using the initial run. Here the
  relation between inputs is $y=3x+2$ and the prescribed equalities
  concern many polynomial moments of the **entire** first-visit words.
* Formula (4) uses the classical Prouhet–Thue–Morse cancellation.
  The sign and gap issues are different from those for an unrestricted
  moment comparison. See [Moment recovery](moment-recovery.md)
  for context on restricted coefficients.
* [Polynomial positions](polynomial-positions.md) gives a local
  probability result for each fixed number of moments under analytic
  inputs. The path construction here is deterministic and permits
  the number of matching moments to grow. No claim of absolute
  priority or of a general first-arrival algorithm is made.
