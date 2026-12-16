# Rational traces of the ternary Syracuse measure

[Everywhere trace](ternary-envelope.md) ·
[Local dimensions](ternary-spectrum.md) ·
[The largest cylinder](ternary-maximum.md)

## 1. A dichotomy on rational points

Use the notation of [Everywhere trace](ternary-envelope.md), abbreviated
ET. Thus $\lambda$ is additive Haar probability on $\mathbb Z_3$,
$\mu$ is the law of $\sum_{i\ge1}3^{i-1}2^{-S_i}$ with independent gaps
of probabilities $2^{-g}$, $S_i$ is the sum of the first $i$ gaps,
$\rho_n(x)=3^n\mu(x+3^n\mathbb Z_3)$ and $E(x)=\lim_n\rho_n(x)$.
Write $F_g(x)=(3x+1)/2^g$ and $F_w=F_{g_1}\circ\cdots\circ F_{g_d}$
for a word $w$ in positive integers. Use $\gamma=\log_2 3$ and
$$
      W_i=3^i2^{-S_i},\qquad B_i=\tfrac13\sum_{j=1}^i W_j.
$$
A word is legal at $x$ if $B_d\equiv x\bmod3^d$, in which case
$z_i=(x-B_i)/W_i$ belongs to $\mathbb Z_3$ at all prefixes.

**Theorem 1.** For any integer $a$ and positive integer $c$ coprime
to 6, define the deterministic map on signed integers
$$
       T_c(y)=
       \begin{cases}
          y/2& y\text{ even},\\
          (3y+c)/2& y\text{ odd}.
       \end{cases}
$$
Then
$$
       E(a/c)=\infty\quad\Longleftrightarrow\quad
       a<0\ \text{and}\ T_c^\ell(a)=a\ \text{for some }\ell\ge1. \tag{1}
$$
At nonperiodic targets $E(a/c)\ll_c |a|$.
At positive periodic targets $E(a/c)\ll_c |a|^2$.
The zero target has density zero.

For any rational $x\in\mathbb Z_3$, $E(x)=\infty$ precisely when
$x$ is coded by an eventually periodic gap sequence whose periodic
part has multiplier greater than one. Equivalently, $x$ is
$F_w(u)$ for a finite word $w$ and a negative rational fixed
point $u$ of a nonempty gap word, with $u\in\mathbb Z_3$.
At such points $\rho_n(x)$ grows exponentially. The proof below
also gives a finite reduction to (1) for even denominators.

**Theorem 2.** For the original law let $Q_n(x)=2^n\mu(x+3^n\mathbb Z_3)$.
There are constants $L,I>0$ such that
$$
 \begin{aligned}
   Q_n(-1)&= L-2I(2/3)^n+o((2/3)^n),\\
   Q_n(a)&\ll (1+|a|)2^{-n/2} \quad(a\in\mathbb Z,\ a\ne-1).
 \end{aligned}                                                    \tag{2}
$$
The base $1/\sqrt2$ is optimal, attained in order of magnitude
on $-5,-7,-10$. At positive integers and at negative nonperiodic
integers $a$, $Q_n(a)\sim E(a)(2/3)^n$ if $3\nmid a$, and the
value is identically zero at positive depths if $3\mid a$.

At every $x\in\mathbb Z_3$ the sequence $Q_n(x)$ has a finite
limit. For $x=-1$ this is $L$. Elsewhere it is
$$
       L\sum_{\substack{F_w(-1)=x\\ |w|\ge1,\ g_{|w|}\ge2}}
                         2^{|w|-S_{|w|}},                        \tag{3}
$$
where $|w|$ is the number of letters. The sum is finite. In
particular the complete set of nonzero limits is countable, dense
in the units and contained in the dyadic rationals.

**Prior results.** [rStation 354, Theorems 1–4](https://rstation.ai/problems/collatz/papers/354)
gives numerical ceilings for $L$, exponential convergence at $-1$,
an integer dichotomy with a uniform exponential rate $0.9459$
away from $-1$, and a dense family $F_w(-1)$ with positive lower
limit. The exact second term, the optimal common exponential base,
the characterization among all ternary points and (1) are treated
here. The proof of (1) and the first assertion in (2) uses ET,
hence ultimately [Tao's published mixing estimate](https://doi.org/10.1017/fmp.2022.8).
The proof does not use the numerical certificates of rStation 354.
See [The largest cylinder](ternary-maximum.md) for finite bounds.
No numerical result about positive cycles is inferred from
the negative cycles.

## 2. A bound on simple paths

For fixed $c$ as above, any finite segment of a $T_c$ orbit consisting
of distinct nonzero signed integers satisfies
$$
                   \sum_{\rm segment}\frac1{|y|}\ll_c 1 .        \tag{4}
$$
Here is a short proof of the needed sparsity estimate. On an octave
$Y\le |y|<2Y$ take $k=\lfloor(\log_2 Y)/2\rfloor$. The first $k$
parities code residue classes bijectively modulo $2^k$, since a
prescribed first parity reduces the input to a free integer and
the next value is affine in it with odd slope. Thus at most
$O(Y e^{-c_0k})$ inputs have more than $11k/20$ odd departures,
by the binomial tail bound. Otherwise
$$
          |T_c^k y|
            \le 2Y(3^{11/20}/2)^k + c(3/2)^k.
$$
Indeed each additive term has size at most $c/2$ and each step
multiplier at most $3/2$. The right side is $O_c(Y^{1-\eta})$
for some absolute $\eta>0$, since $3^{11}<2^{20}$.
Excluding the final $k$ positions of the segment the endpoints
$T_c^k y$ are distinct. This gives a power saving for the number
of points in each octave and proves (4) on summation. This is the
elementary parity and image-count argument also used for orbit
sparsity in the ordinary positive problem.

For $x=a/c$ and a legal word let $y_i=c z_i$. Then $y_0=a$ and
$$
                     3y_i+c=2^{g_i}y_{i-1}.                     \tag{5}
$$
All these values are integers by induction, since $c$ is a unit
modulo 3 and the inverse states are ternary integers. For $i>0$
they are odd. The forward segment from $y_d$ reaches $a$ in
$S_d$ steps with $d$ odd departures. If the full segment is
simple and $a\ne0$, then
$$
          \left|\frac{W_d y_d}{a}\right|
             =\prod_{i=1}^d\left|\frac{3y_i}{3y_i+c}\right|
             \asymp_c 1 .                                      \tag{6}
$$
There is no zero denominator since $3\nmid c$. The finitely many
small possible values occur at most once, and the remaining log
factors are bounded in absolute value by $O_c(1/|y_i|)$. This
proves (6) by (4). Any segment ending at a nonperiodic target
is simple. A segment ending at its first visit to any nonzero
target is simple as well.

## 3. Using the exact-total law in a strip

Fix $a\ne0$. For large real $D$ take the integers $n$ with
$|n-D/(2-\gamma)|\le\sqrt D$ and the unique integer $s$ with
$$
                   D\le s-\gamma n<D+1.                        \tag{7}
$$
We have $s=2n+O(\sqrt n)$ and $\pi_n(s)\asymp D^{-1/2}$ by
Stirling's formula. For a nonperiodic target, the sum of
$P_{n,s}(a/c,\mathbb R)$ over the strip is $O_c(|a|)$. Indeed
every word has a start $|y_n|\ll_c |a|2^D$ by (6) and weight
at most $2^{-D}$. Each start occurs once at most, since hitting
a nonperiodic target determines the clock. At a fixed clock
the parity word determines the inverse gaps. By ET (3) with
$q=0$, an infinite $E(a/c)$ would make the strip sum tend to
infinity. In the finite case ET gives $E(a/c)\ll_c |a|$.

For a periodic positive target take its least positive return
of length $\ell$ with $d$ odd departures and put $A=3^d2^{-\ell}$.
It satisfies
$$
       A^{-1}=\prod_{y\ {\rm odd\ on\ cycle}}(1+c/(3y))>1 .
$$
The cycle has an odd member at most $a$ by initial halvings, so
$\log_2(1/A)\gg_c 1/a$. Full laps after a first visit can only
decrease the absolute product in (6), so the upper bound for
the start still holds. A given start occurs in the strip at
most $1+1/\log_2(1/A)\ll_c a$ times. The identical argument
gives $E(a/c)\ll_c a^2$. A periodic negative target stays
negative since positive inputs stay positive. Its cycle gain
is $A>1$ by the same product formula. Starting the inverse word
with a whole cycle at an odd target gives arbitrarily large gain
by repetition, so ET or (2) of [Local dimensions](ternary-spectrum.md)
gives infinite density. At an even target one can begin by the
inverse segment to its preceding odd member and continue by full
laps. This proves (1).

For a denominator divisible by two write $x=a/(2^k c)$ with
$k\ge1$ and $a$ odd. In the exact recursion for $\rho_n$ the
terms with first letter $g>k$ sum to $2^{-k}\rho_n(a/c)$ by
subtracting $k$ from $g$. For $1\le g\le k$ retain only legal
letters and use
$$
 \rho_n(x)=2^{-k}\rho_n(a/c)+
 \sum_{\substack{1\le g\le k\\2^g x\equiv1\bmod3}}
       3\,2^{-g}\rho_{n-1}((2^g x-1)/3),\qquad n\ge1 .           \tag{8}
$$
The exponent in the denominator drops to at most $k-g$.
This reduces the question to finitely many points of (1). If
$a/c$ has a code, division of the point by $2^k$ is implemented
by adding $k$ to the first gap. In particular the first term of
(8) preserves the existence of an eventually periodic expanding
code. At a negative periodic target the preceding odd member
has a periodic gap code of cycle multiplier $A>1$, giving such
a code also at the target. Conversely a periodic gap tail with
word $w$ codes $B_{|w|}/(1-W_{|w|})$ and this number is negative
exactly for $W_{|w|}>1$. The gains along repetitions prove
exponential growth by the lower bound in (2) of Local dimensions,
also with a fixed prefix. This proves the rational classification.


## 4. The constant term at a negative periodic target

For $a<0$ on a $T_c$ cycle let $x=a/c$. Write $\ell$ for the
least period, $d$ for its odd count and $A=3^d2^{-\ell}>1$.
The following argument handles an even target on this cycle as
well. We will use a return segment from the target to itself
in ordinary shortcut *time*. The inverse words, however, end
at odd starts. Thus when $a$ is even one cannot simply begin
an inverse gap word by the even target after a whole turn.

We first handle an odd target. For each legal first gap $g$ let
$u_g=(2^g a-c)/3$. Exactly one such inverse odd state is on
the cycle. This is its preceding odd member with the prescribed
number of divisions. Any periodic predecessor must be on the
same cycle, and no intervening odd departure is allowed. Every
remaining $u_g$ is nonperiodic. Write $g_0$ for the cyclic
choice, and define
$$
   J_n(a)=\sum_{g\ne g_0}3\,2^{-g}\rho_{n-1}(u_g/c),\qquad
   J(a)=\sum_{g\ne g_0}3\,2^{-g}E(u_g/c),                        \tag{9}
$$
with only legal letters in these sums. We claim
$0<J(a)\ll_c |a|$ and $J_n(a)\to J(a)$.

To see this, count the words in (7) with a prescribed finite
set of noncyclic first letters. Each path reaches $a$ for the
first time at its terminal state. Indeed the part through $u_g$
is disjoint from the cycle and the remaining single gap cannot
contain a prior visit to the odd target. Thus these starts also
obey (6) and have multiplicity one in the strip. For a fixed $g$
the contribution is
$3\,2^{-g}P_{n-1,s-g}(u_g/c,\mathbb R)$ and
$\pi_{n-1}(s-g)/\pi_n(s)\to1$ uniformly in the strip. Use ET (3)
at the fixed targets, then exhaust the finite sets. This proves
the bound. There are infinitely many legal $g$ giving a unit
by the order of 2 modulo 9, and every such child has positive
density. Convergence follows by dominated convergence since
$\rho_j\ll E$ pointwise for $j\ge1$ by ET (10)–(11).

Following the cyclic choices through $d$ gaps gives for $n\ge d$
$$
       \rho_n(x)= A\rho_{n-d}(x)+I_n(a),\qquad
       I_n(a)\longrightarrow I(a)>0.                             \tag{10}
$$
Here $I_n$ sums, over the $d$ possible first deviations, the
appropriate shifted $J$-terms of (9) with the multipliers of
the preceding cyclic prefixes. For $0\le r<d$ put
$$
      C_r(a)=\rho_r(x)+\sum_{j\ge1} A^{-j} I_{r+jd}(a).
$$
Solving (10) and summing the remaining geometric tail gives
$$
    \rho_{kd+r}(x)=A^k C_r(a)-\frac{I(a)}{A-1}+o(1)
                          \qquad(k\to\infty).                   \tag{11}
$$
In particular $L=C_0(-1)$ and $I=J(-1)$ at $c=1$, where
$d=1$ and $A=3/2$. This proves the first line of (2).

For an even periodic target $a$, the unique preceding odd
member $a'$ gives a first gap $g_0$. The same definition (9)
and strip proof apply. Indeed a noncyclic odd $u_g$ cannot
visit $a$ before its gap finishes, since the subsequent states
up to $a$ are distinct successive halvings of a nonzero integer.
Thus
$$
  \rho_n(a/c)=3\,2^{-g_0}\rho_{n-1}(a'/c)+J_n(a).
$$
Substitution of (11) at $a'$ gives the leading term and constant
term for this target. This is the version used for $-10$.

## 5. The optimal exponential base on the integers

Take $c=1$. On any negative cycle other than $-1$ and the cycle
$-5,-7,-10$, all odd members have absolute value at least 11.
Indeed multiples of three cannot lie on a nonzero cycle, since
an odd departure produces a unit and halvings preserve units.
The small remaining odd possibilities have the two stated
cycles. Each step factor in the product in (6) is therefore
at most $33/32$ on every other negative cycle. Before a first
visit to that cycle the simple part satisfies (6). Reading an
arbitrary inverse word until it first leaves the cycle, then
using (6) at the last cyclic state, gives
$$
                 W_i\ll |a|(33/32)^i .                          \tag{12}
$$
More explicitly the cyclic part of the product in (6) is bounded
by $(33/32)^i$, while the odd inverse states off the cycle
are distinct and their product is bounded by (4). This also
works with an even target. Apply the first upper bound in
[Local dimensions, (2)](ternary-spectrum.md) to obtain
$$
       Q_n(a)\ll (n+1)^2 |a|(11/16)^n\ll |a|2^{-n/2}.
$$
The last inequality uses $(11/16)^2<1/2$. On $-5,-7,-10$
the two odd departures per cycle give $A=9/8$. Formula (11)
and its even version yield $Q_n(a)\asymp 2^{-n/2}$.
At any nonperiodic target the uniform bound follows directly
from ET and §3. At positive periodic targets all inverse states
are positive and $W_i\le a$ by $a=B_i+W_i z_i$. Hence the
same use of Local dimensions gives
$Q_n(a)\ll (n+1)^2 a (2/3)^n\ll a2^{-n/2}$. This completes (2).

## 6. Which ternary points have a nonzero rescaled limit?

By [Local dimensions, (2)](ternary-spectrum.md), for any fixed
$0<\epsilon<\log_2(3/2)$ we have
$$
    Q_n(x)\ll_\epsilon
        \max_{\substack{0\le i\le n\\ \text{legal}}}
        \left(\frac{2^\epsilon}{3/2}\right)^{n-i}
                                    2^{-(S_i-i)}.               \tag{13}
$$
In particular $Q_n$ is uniformly bounded. If its limsup at $x$
is positive, there are legal words at unbounded depths with
$S_i-i$ bounded by a fixed integer. Their prefix tree has finite
branching and hence has an infinite ray. On that ray the sum
of the nonnegative integers $g_j-1$ is finite, so the gaps are
eventually all one. The all-one sequence codes $-1$, and thus
$x=F_w(-1)$ for a finite word. The same proof of necessity
applies to any geometric gap law with ratio $0<q\le1/2$ and
rescaling $(1-q)^{-n}$ by comparison of the individual word
weights $q^{S_i-i}$ with $2^{-(S_i-i)}$ at full depth.

Delete trailing ones. For a nonempty reduced word,
$v_2(F_w(-1))=1-S_{|w|}$. Indeed $F_g(-1)=-2^{1-g}$ and
$v_2(F_g(y))=v_2(y)-g$ once $v_2(y)<0$. Thus $x=-1$ has
only the empty reduced representation. All representations
of a given other $x$ have the same total $D+1$ with
$D=-v_2(x)>0$ and at most $D$ letters. For each length there is
at most one, by numerator injectivity at fixed total. At depth
$D$ every legal word has an integer inverse state $z_D$ since
$2^{S_D}x$ is integral. The exact recursion
$$
        Q_n(x)=\sum_{\substack{|w|=D\\\text{legal}}}
                       2^{D-S_D} Q_{n-D}(z_D)
$$
has summable weights, of total at most $2^D$. Use the uniform
bound (13), convergence on integers and dominated convergence.
The terms with $z_D=-1$ correspond exactly to the reduced words
padded out by ones. This proves (3). The argument extends to
the preceding geometric laws with $L$ replaced by the corresponding
limit at $-1$ and $2^{|w|-S_{|w|}}$ by $q^{S_{|w|}-|w|}$, since
the rescaled mass at $-1$ is increasing by prepending a one and
is bounded by the original one. For density of these points in
the units, any prescribed unit residue admits a legal prefix
at that depth by successive unit choices as in ET §2. Append
the all-one sequence.

The exceptional set in (3) is smaller than the set of infinite
densities, even among rational points. An expanding gap cycle
can have multiplier per gap strictly between one and $3/2$.
