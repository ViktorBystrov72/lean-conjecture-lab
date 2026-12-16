# Eight mismatches for a shift of order four

Suppose a positive integer Collatz cycle stays at or above $H=2^{71}$ and has
$q=137528045312$ odd operations and $p=217976794617$ halvings. These
counts follow at ordinary length $355504839929$ from
[High.long_counts](../../ConjectureLab/CollatzHeightPeriods.lean).
For the odd inputs $X_i$ and $2^{e_i}X_{i+1}=3X_i+1$, set $n=q/4=34382011328$.

**Theorem.** Both shifts of order four satisfy
$$
\#\{i\bmod q:e_i\ne e_{i+h}\}\ \ge 8,\qquad h=n,\ 3n.
$$
The two counts of mismatches are equal by reversing the comparison.
We work with $h=n$ throughout. The argument uses the floor only on
the putative cycle and leaves existence at this period open.

## 1. Three projected blocks

All logarithms of inputs in this proof are normalized, $L(x)=(\log_2 x)/n$.
Put $\alpha=\log_2 3=1+\beta$ and $\tau=p-q\alpha$. We use
$0.5849<\beta<0.585$ and $0<\tau<1$. On any consecutive segment of
length at most $q$ the total positive correction to the homogeneous
log increment is at most $\tau/n$. Indeed the unnormalized corrections
$\log_2(1+1/(3X_i))$ sum to $\tau$.

Assume at most seven mismatches. In the projection modulo $n$ each
nonconstant column has at least two changes around its four entries.
Thus there are at most three nonconstant columns. Sections 2–4 of
[the shift bounds](shift-orders.md) rule out fewer than three. Cut
immediately after these three columns, giving three projected blocks.
For block $i$ use the following notation, normalized from the outset.

* The length is $na_i$ and the minimum exponent sum over the four
  copies is $n(a_i+E_i)$. Thus $\sum a_i=1$ and $E_i\ge0$.
* All copies agree except possibly in the terminal exponent. The
  **minimal** copy means the one with least starting input. It need
  not minimize the terminal exponent.
* Use $w_i$ from [the shift bounds, §2](shift-orders.md), divided by $n$.
  For length greater than $1002$ take the last offset $k_i$ of an
  input at most $2^{1000}$ in the minimal copy, when it exists.
  Set $w_i=\max(0,\beta k_i-1002)/n$ in that case and zero otherwise.
  Call $i$ active when $w_i>0$.

The estimate there in (4) uses only $D\le12$ nonconstant columns and
$r\le8$, so it applies here with $D=3$, even though the contradiction
in §4 of that note for order four assumes $D\le2$. We obtain
$$
 W=\sum w_i>\frac{\beta\cdot9830000000}{n}>0.167,\qquad
 C=\beta-W<0.418,\qquad F=\beta-\sum E_i\le C.                       \tag{1}
$$
In particular, from any position the increase in $L$ over $j$ full
projected laps is at most $jF+\tau/n$ for $1\le j\le4$.
Each lap uses every column once, including the minimum terminal
exponents or larger ones.

Here are the separation facts used below. For two copies of a string
of $l$ steps with the first $l-1$ exponents identical, exponent sums
$u,v$, inputs $x,y$ and outputs $x',y'$, affine expansion gives
$$
                  3^l(y-x)=2^v y'-2^u x'.                         \tag{2}
$$
Hence $2^{\min(u,v)}$ divides $y-x$. Distinct positions have distinct
inputs since $\gcd(p,q)=1$. A nonminimal copy of $i$ therefore starts
with $L\ge a_i+E_i$. If two copies agree in the terminals of several
successive blocks we can apply (2) through those blocks **and the
following block**, since its prefix is common. The larger start has
$L$ at least the sum of $a_i+E_i$ across all blocks included, plus
any shared excess over the minimum in the agreeing blocks. The order
of two inputs persists through every common step.

At an active block write $X$ for $L$ at its minimal start. The excess
of the common prefix through the first $k_i$ steps is at most $nE_i$,
and the input at that offset has logarithm at most $1000$. Thus
$$
 E_i\ge X+w_i+2/n,\qquad
 L(\text{next start after the minimal copy})< f_i=\beta a_i-w_i .
                                                                    \tag{3}
$$
The second bound uses $\tau<1$ and holds even if the terminal is
larger than its minimum. Following the minimal copy for one projected
lap leads to a nonminimal start of $i$, so $a_i+E_i\le X+F+\tau/n\le C$,
where we used $F\le C-X-2/n$. In particular
$$
 a_i+w_i\le C,\qquad w_i\le vC,\qquad v=\beta/\alpha,               \tag{4}
$$
by $w_i\le\beta a_i$.

## 2. Which copies can have equal terminals?

There are at least two active blocks, since $W>vC$. If all three
were active, each $a_i+w_i$ would be at least $1+W-2C>0.331$.
But $f_i\le\beta C<0.245$, so each minimal copy would lead to the
next minimal copy. This would return to the same start after just
one projected lap, which is impossible.

Name the blocks in chronological order $A,B,T$ with $A,B$ active.
Write their lengths as $a,b,t$ in units of $n$. Then
$$
 t\ge1+W-2C>0.331,\qquad
 f_A\le\beta C-\alpha W+\alpha w_B<w_B/v\le b+w_B.
$$
Indeed $\beta C<\alpha W$ and $\alpha<1/v$. Also $f_B\le\beta C<t$.
Hence the minimal copies of $A,B,T$ occur consecutively. Number them
$0$ and the following copies $1,2,3$ in chronological order. Write
$x_j,b_j,t_j$ for their respective starting **inputs** and
$A_j,B_j,T_j$ for the corresponding terminal **exponents**. Thus
$t_j$ leads to $x_{j+1}$, with subscripts modulo four.

Let $X=L(x_0),\ V=L(b_0),\ U=L(t_0)$. By (3),
$$
 V<f_A,\qquad U<f_B,\qquad F\le C-X-V-4/n.
$$
The projected lap bound implies, for $j=1,2$,
$$
 L(x_j),L(b_j)\le jC,\qquad L(t_j)<jC+f_B-X .                      \tag{5}
$$
In particular $t\le L(t_1)<\alpha C$. We claim that
$$
 A_0\ne A_1,\qquad B_0\ne B_1,\qquad T_0\ne T_1.
$$
Otherwise (2) through two blocks would require respectively
$$
\begin{aligned}
 L(x_1)&\ge1+W-t> C,\\
 L(b_1)&\ge b+w_B+t\ge1-C>C,\\
 L(t_1)&\ge t+a+w_A\ge1+W-C>\alpha C.
\end{aligned}
$$
Here $1+W>(1+\alpha)C$. All three conclusions contradict (5).

Since $t_3>t_0$ but $x_0<x_1$, (2) gives $T_3>T_0$. In fact
$T_3\ne T_1$. Define $\delta=(T_3-\min_j T_j)/n$. Using $L(t_3)\ge t+E_T$
in the transition to $x_0$ gives $\delta\ge\alpha t-X$. If $T_1=T_3$,
then $t_1>t_3$ by $x_2>x_0$, and the full common block gives
$$
 L(t_1)\ge t+E_T+\delta\ge(1+\alpha)t-X>C+f_B-X.
$$
This contradicts (5), since $(1+\alpha)t>\alpha C$.

The column of $T$ thus costs at least three mismatches and those of
$A,B$ cost at least two each. Under our assumption the costs must be
exactly $3,2,2$ in that order, so $T_2=T_3$ or $T_2=T_1$.

## 3. The remaining pattern

Whenever two starts agree in their first two terminals, (2) requires
the larger log to be at least $1+W$ through the three blocks.
By (5), all starts in copies $1,2$ have logs below $1+W$ since
$2C+\beta C<1+W$.

* If $T_2=T_3$, then $t_2>t_3$ by $x_3>x_0$. We need $A_3\ne A_0$
  by comparing $t_2,t_3$. We also need $B_2\ne B_3$, since otherwise
  $b_2>b_3$ and those two starts would agree through the terminals
  of $B,T$. The two-change conditions now force $A_1=A_2=A_3$ and
  $B_1=B_2$, $B_0=B_3$. But $x_1,x_2$ would agree through $A,B$,
  again impossible.
* If $T_1=T_2$, then $B_1\ne B_2$ by comparing $b_1,b_2$, and
  $A_2\ne A_3$ by comparing $t_1,t_2$. Thus
  $B_2=B_3=B_0$, $A_3=A_0$ and $A_1=A_2$.
  Comparing $b_0,b_2$ through $B,T$ yields
  $b+w_B+t\le L(b_2)\le2C$, whence
  $a+w_A\ge1+W-2C>0.331$.

In this last pattern the projected laps starting at $x_3,x_0$ agree
up to their last exponent, with $T_3>T_0$.

## 4. A rational number too close to 1

Use actual integer inputs $x=x_0,\ y=x_1,\ z=x_3$ and normalized
logs $X,Y,Z$. Let $p_j$ be the integer exponent sum from $x_j$ to
$x_{j+1}$, $\Delta=p_3-p_0=T_3-T_0>0$, and $J=n(a+E_A)$.
Applying (2) to the two nearly identical laps and then to block $A$
gives positive integers
$$
 h=\frac{z-x}{2^{p_0}},\qquad h'=\frac{y-x}{2^J},\qquad
 3^n h=2^\Delta x-y.                                              \tag{6}
$$
We have
$$
 1+W+X\le p_0/n\le Z\le X+3F+\tau/n,\qquad
 X<0.030,\qquad L(h)<3C-1-W<0.087 .
$$
These follow from (3) and $F\le C-X-V-4/n$. Also
$$
 Y\le C,\quad Y-X\ge Z-2F-X-\tau/n>0.330,\quad
 L(h')\le C-a-w_A<0.087.                                         \tag{7}
$$

For precision in the two laps from $y$ to $z$ we bound every
intermediate input. Let $m_j$ be the sum of the column minima at
offsets $0,\ldots,j-1$ counted from $A$, and $G_j=(\alpha j-m_j)/n$.
On lap zero the log at offset $j$ is at most $X+G_j+\tau/n$,
so $G_j\ge (71-\tau)/n-X$. From offset $j$ of lap $i=1,2$
to $z$ the log increase is at most $(3-i)F-G_j+\tau/n$.
Since $F>0$ by the lower bound on $Z$, each such log is at least
$$
 Z-2F+G_j-\tau/n\ge1+W-2C+(71-2\tau)/n>0.330.
$$
Consequently
$$
 z=3^{2n}2^{-p_1-p_2} y\exp(E),\qquad
 0<E\le(2n/3)2^{-0.330n},
$$
using $\ln(1+u)\le u$ for the natural log correction.

Substituting (6) gives the exact identity
$$
 R=\frac{2^{2\Delta+J}x^2h'}{2^{p_1+p_2+p_0}h^3}
 =\frac{(1-x/y)\exp(-E)}{(1-x/z)(1-y/(2^\Delta x))^2}.               \tag{8}
$$
Here $x/y\ge2^{-0.418n}$, whereas $x/z\le2^{-1.167n}$ and
$y/(2^\Delta x)=y/(3^nh+y)<2^{(0.418-\alpha)n}$.
Thus the denominator on the right exceeds $1-x/y$, so $R<1$.
Conversely (7) implies
$$
 0<1-R\le x/y+E<2^{-0.320n},\qquad R>1/2.
$$
Cancel common powers of two on the left of (8). Either the remaining
denominator is at most $h^3<2^{0.261n}$, or the numerator is at most
$x^2h'<2^{0.147n}$ and the denominator is less than twice that.
In both cases the reduced denominator is below $2^{0.270n}$.
A positive rational strictly below 1 with this denominator cannot
be within $2^{-0.320n}$ of 1. This excludes the last pattern.

## Context

The weight estimate used in (1) is from [the reciprocal bounds](score.md).
The arithmetic on long common prefixes is related to the
[Armstrong notebook on half-period approximations](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md),
an AI-assisted research notebook. Here the quarter-period pattern
leads to a square and a cube in (8). For the published background on
cycle lengths see [C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
Journal of Integer Sequences 26 (2023), Corollary 29, and the
[corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
