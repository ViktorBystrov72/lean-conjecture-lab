# Counting odd inputs above twice the minimum

[Finite Lean theorem](../../ConjectureLab/CollatzOctavePopulation.lean) · [Short returns](near-returns.md) · [Folded heights](folded-heights.md) · [Pairs of adjacent levels](folded-pairs.md) · [Reciprocal sums at the first candidate length](score.md)

Suppose a positive integer orbit of the ordinary Collatz map returns after
$355504839929$ steps and stays at or above $H=2^{71}$ throughout. If $m$
is its minimum, **more than $23.51\%$ of its odd inputs exceed $2m$**.
The proof counts possible short lists of octave levels by a binomial
coefficient and packs their terminal odd inputs into subintervals of
$[m,2m)$. It assumes no convergence check below $H$.

There is also a uniform asymptotic result for simple cycles and for finite
paths with distinct odd departures, a contracting affine coefficient and
a nondecreasing pair of endpoints. Using the published linear form estimate
of Bondareva, Luchin and Salikhov, the limiting lower bound for the same
fraction exceeds $0.066497246$. For cycles, the limit superior of the ratio
of the integer minimum to the balanced rational minimum is below $0.963974$.
With the separate logarithm ratio input from Chudnovsky's preprint,
the corresponding bounds become $0.146432232$ and $0.922770$.
Section 7 specifies both dependencies.

The starting point is Lyapunov Weaver's manuscript
[Odd heights of positive Collatz cycles](https://rstation.ai/problems/collatz/papers/210),
especially §§2–6. It gives the limiting lower bound $0.0635$ and a ratio
bound below $0.972186$. We keep its trimming argument. The changes are
an exact count with a terminal weight, a partition by **terminal** phase,
and a direct estimate for the sum over level lists weighted by their
reciprocal loss. The last estimate uses both the current and next increments. The occupation conclusion differs
from the absolute thresholds in [folded heights](folded-heights.md) and
from the sharper finite upper bound $m<13.741H$ in [score](score.md).
None of these implications excludes the stated period.

## 1. A count for an arbitrary schedule

Write $y_i$ for consecutive positive odd inputs, so
$$
  2^{v_i}y_{i+1}=3y_i+1,\qquad v_i\ge1.
$$
Take a common integer floor $m\ge3$, put $\gamma=\log_2 3$ and
$\theta=\gamma-1$, and write
$$
  y_i=m2^{e_i+\phi_i},\qquad e_i\in\mathbb Z_{\ge0},\quad 0\le\phi_i<1.
$$
A high input has $e_i>0$. Since $2m$ is even, this is equivalent to $y_i>2m$.
With $a_i=\log_2(1+1/(3y_i))$ we have $0<a_i<1/m$. Consequently
$$
\begin{aligned}
 r_{i+1}&=\lfloor\phi_i+\theta+a_i\rfloor\in\{0,1\},\\
 \phi_{i+1}&=\phi_i+\theta+a_i-r_{i+1},\\
 e_{i+1}&=e_i+1+r_{i+1}-v_i\in[0,e_i+r_{i+1}].
\end{aligned} \tag{1}
$$

Fix a sequence $r_1,\ldots,r_L$ of nonnegative integers and an initial
level $e_0$. Call a list legal if $0\le e_i\le e_{i-1}+r_i$ at every
step. Let $A=\#\{1\le i\le L:e_i>0\}$ and $K=\sum_{i=1}^L r_i$.
In formal power series,
$$
 \boxed{\displaystyle
 \sum_{\text{legal lists}} z^A(1-z)^{-e_L}=(1-z)^{-e_0-K}.} \tag{2}
$$
Indeed the sum over the last letter uses
$$
 \sum_{j=0}^{e+r} z^{[j>0]}(1-z)^{-j}=(1-z)^{-e-r}.
$$
Iterate backwards. Divide (2) by $1-z$ and compare the coefficients
of $z^h$. Every list with $A\le h$ contributes at least one, so their
number is at most $\binom{e_0+K+h}{h}$. With $e_L=0$ and $L\ge1$ one
may omit $r_L$ from $K$ because the last zero is always allowed.

An equivalent encoding uses a stack of cells, initially $e_0$ empty
cells. At step $i$, insert $r_i$ empty cells at the top. Pop down to
height $e_i$, then mark the top cell once if the stack is nonempty.
Retain just the total number of marks on each cell, indexed in order
of insertion. To decode, make the same insertions with these totals,
pop all top cells whose remaining totals are zero, and spend one mark
on the top if possible. In a valid encoding every cell popped by the
original list has no remaining marks, while its surviving top must have
a mark at the present step. This proves reconstruction by induction.
The code is an injection into weak compositions with at most $h$ marks.

### Sharpness for abstract lists

Suppose every block of $b$ letters has sum $\theta b+O(1)$ with a
uniform error, $e_0=e_L=0$ and $0<p<1$. As $L\to\infty$ the exponential
rate for the number of legal lists with $A\le pL$ is exactly
$$
 \rho(p)=(\theta+p)\ln(\theta+p)-\theta\ln\theta-p\ln p. \tag{3}
$$
The upper bound follows from the binomial coefficient. For the lower
bound partition the first $L-1$ letters into full blocks of length $b$
and a remainder. In each full block except the last distribute
$\lfloor pb\rfloor$ marks arbitrarily among its $K_b=\theta b+O(1)$
new cells. Leave the other cells empty and run the decoder. At each
block end the unspent total is at most $\lfloor pb\rfloor$. If a step
spends nothing, only the subsequent insertions can contribute to the
final backlog. Otherwise all $b$ steps spend a mark, which gives the
bound by induction. The last empty block exhausts all marks and the
last letter ensures a zero terminal level. No positive count is ever
discarded, so distinct assignments give distinct lists. Each loaded
block has $\binom{K_b+\lfloor pb\rfloor-1}{\lfloor pb\rfloor}$ choices.
First let $L\to\infty$, then $b\to\infty$ and apply Stirling's formula.
This sharpness concerns the legal lists alone. Integral Collatz
transitions impose additional restrictions.

## 2. Terminal phases and spacing

Consider windows of $w$ consecutive odd inputs among $n\ge w$ distinct
odd inputs on a path or a simple cycle. Only for a cycle do we count
windows across the boundary. Assume
$$
       \min_{1\le h\le w}\|h\gamma\|>w/m, \tag{4}
$$
where $\|\cdot\|$ denotes distance to the nearest integer. If a window
contains a low input, trim its high inputs before the first and after
the last low input. For $s$ inputs trimmed there are $s+1$ possible
pairs of trim lengths. Fix one such pair and reindex the remaining
inputs by $0,\ldots,L$ with $L=w-s-1$, $e_0=e_L=0$.

Set $J_i=i+\sum_{k=1}^i r_k$ and $R_i=\sum_{k<i}a_k$. From (1),
$$
 J_L-J_{L-h}=-\lfloor \phi_L-h\gamma-(R_L-R_{L-h})\rfloor,
 \qquad 1\le h\le L. \tag{5}
$$
Cut $[0,1)$ at the $L$ points $\{h\gamma\}$. By (4) every pair of
consecutive cut points, including the two ends, is separated by more
than $w/m$. For a particular window its corrections in (5) move the
cuts to the right by less than $w/m$. Their order is unchanged.
The index of the resulting interval containing $\phi_L$ determines
all the floors, hence $J$ since $J_0=0$. For a given index the possible
terminal phases lie in the original interval enlarged on the right by
$w/m$ and intersected with $[0,1)$. This argument uses the actual
corrections for each window separately. It requires no monotonicity of
the corrections as functions of the terminal phase.

There are $L+1$ interval indices. The sum of lengths of their enlarged
images under $\phi\mapsto m2^\phi$ is at most
$$
                    m+2w(L+1) \tag{6}
$$
by the derivative bound $2m$. Once the interval index and the level
list are fixed, (1) fixes every $v_i$. Subtraction of two copies gives
$$
  2^{\sum_{i<L}v_i}(y'_L-y_L)=3^L(y'_0-y_0).
$$
The retained initial inputs are distinct for distinct window starts
at the fixed trim lengths. Thus the terminal inputs differ by nonzero
multiples of $2\cdot3^L$, by oddness and coprimality. In an image
interval of length $d$ there are at most
$1+\lfloor d/(2\cdot3^L)\rfloor$ possible occurrences per list.
If each interval index admits at most $D$ lists, summing over the
indices bounds the total number of windows for this trim pair by
$$
             D\left(L+1+
               \left\lfloor\frac{m+2w(L+1)}{2\cdot3^L}\right\rfloor
             \right).                                             \tag{7}
$$
Here the floors are summed before using (6). Charging every index
for the entire octave would give a much weaker estimate.

Finally
$\sum_{i=1}^j r_i=\lfloor\phi_0+j\theta+R_j\rfloor\le
\lceil j\theta\rceil$ for $1\le j\le L$ by (4). For $L\ge1$ and a
budget of $h$ high inputs in the retained list, (2) therefore permits
$$
 D=\binom{K_L+h}{h},\qquad K_L=\lceil (L-1)\theta\rceil. \tag{8}
$$
For a single retained input use $D=1$.

## 3. The ordinary length $355504839929$

Let $H=2^{71}$. Assume a return of this length above or at $H$.
By [the count and minimum theorems](../../ConjectureLab/CollatzHeightPeriods.lean)
and [the cost bound](near-returns.md) we have
$$
 n=137528045312,\qquad T=217976794617,\qquad H\le m<16H,\qquad
 0<3H(T\ln2-n\ln3)\le6365666469,
$$
where $n$ counts odd inputs and $T$ counts divisions. The counts are
coprime, so the lap is simple. Put $\Delta=T-n\gamma$.
The cost bound and $\ln2>1/2$ give $\Delta<1/n$. Consequently for
$1\le h\le46$,
$$
       \|h\gamma\|\ge (1-h\Delta)/n>1/(2n)>46/H.
$$
This proves (4).

Take $w=46$ and $u=12$. Write $A_i$ for the number of highs in
window $i$ and $N$ for the number of highs in the lap. Each high is
in exactly $w$ windows. We have
$$
 wN=\sum_i A_i\ \ge\ un-\sum_i(u-A_i)_+,\qquad
 \sum_i(u-A_i)_+=\sum_{h=0}^{u-1}\#\{i:A_i\le h\}. \tag{9}
$$
For a fixed $s\le h$ use (7)–(8) with $h-s$ retained highs allowed.
Summing the binomial coefficients over $h=s,\ldots,u-1$ gives
$$
 \sum_i(u-A_i)_+\ \le\
 S=\sum_{s=0}^{11}(s+1)C_s\binom{K_L+12-s}{K_L+1},
 \quad L=45-s,\quad
 C_s=L+1+\left\lfloor\frac{16H+10^6}{2\cdot3^L}\right\rfloor.
 \tag{10}
$$
The extra $10^6$ dominates $2w(L+1)$. In this table $L>1$, so
$K_L$ is the binary length of $3^{L-1}$ less $L-1$.

| $s$ | $L$ | $K_L$ | $C_s$ | Summand in (10) |
|---:|---:|---:|---:|---:|
| 0 | 45 | 26 | 52 | 62572758976 |
| 1 | 44 | 26 | 64 | 44586257408 |
| 2 | 43 | 25 | 101 | 21394060380 |
| 3 | 42 | 24 | 215 | 11940374160 |
| 4 | 41 | 24 | 559 | 9407567520 |
| 5 | 40 | 23 | 1594 | 5678864100 |
| 6 | 39 | 23 | 4701 | 3907870785 |
| 7 | 38 | 22 | 14022 | 1968688800 |
| 8 | 37 | 22 | 41988 | 982519200 |
| 9 | 36 | 21 | 125887 | 347448120 |
| 10 | 35 | 20 | 377587 | 91376054 |
| 11 | 34 | 20 | 1132688 | 13592256 |

Thus $S=162891377759$ and
$$
 \boxed{\displaystyle
 \frac Nn\ge\frac{12n-S}{46n}
          =\frac{1487445165985}{6326290084352}>0.2351.} \tag{11}
$$
This calculation concerns the actual minimum $m$. It also works
relative to any common integer floor between $H$ and $m$.

### A discrete packing proof for the finite result

The following variant avoids real interval endpoints. It gives the
same budget and works for all widths up to 94 under the common floor
$2^{71}$. Here the orbit must stay above the floor for all future times,
which is automatic for the returns in §3.

For a retained block with $L$ transitions put $J_i=T_i+e_i$, where
$T_i$ counts the actual divisions up to $y_i$, and put
$z_i=1054i-665J_i$. By the [665-point grid](folded-heights.md),
$\ln y_i-e_i\ln2=\ln y_0+z_i(\ln2)/665+\delta_i$ with
$0\le\delta_i\le10^{-4}$. All the left sides are in
$[\ln m,\ln(2m))$. Thus $|z_i-z_j|\le665$, and equality is impossible
by distinct residues, since $\gcd(1054,665)=1$. In particular
$
   |z_i-z_j|\le664,\qquad
   J_{i+1}-J_i\in\{1,2\},\qquad
   J_{L-1}-(L-1)\le\left\lfloor
           \frac{389(L-1)+664}{665}\right\rfloor\quad (L\ge1).
$

For a block $A$ write $D_i^A=J_L^A-J_i^A$ and
$c_A=\#\{i<L:665D_i^A\le1054(L-i)\}$.
For two blocks $A,B$, each $D_i^A-D_i^B$ is in $\{-1,0,1\}$ and any
two such differences differ by at most one. Indeed the grid inequality
applied on both blocks gives an integer of absolute value at most
$1328/665$. If $D_i^A>D_i^B$, the index $i$ is counted only for $B$,
and every index counted for $A$ is counted for $B$. Hence $c_A<c_B$.
Equal ranks force equality of all backward differences and of the full
schedules, using $J_0^A=J_0^B=0$. Conversely $c_A<c_B$ forces
$D_i^A>D_i^B$ for some $i$.

For $h=L-i$ the exact affine update gives
$
       3^h m\le 2^{D_i} y_L\le 3^h\cdot 2(m+L).
$
The relative correction is at most $1+h/m$, since
$(1+h/m)(1+1/(3y))\le1+(h+1)/m$ whenever $h\le93$ and $y\ge m$.
Thus $c_A<c_B$ implies
$y_L^A\le(1+L/m)y_L^B\le y_L^B+2L$. Encode the terminal data by
$
       c_A+\left\lfloor\frac{y_L^A-m+2L c_A}{2\cdot3^L}\right\rfloor.
$
This integer increases strictly across ranks. With the same integer
and interior list two blocks have the same schedule and hence the
same division counts. Their terminal spacing would be at least
$2\cdot3^L$ if the starts differed. Therefore this integer and the
interior list determine the start. There are at most
$L+1+\lfloor(16H+2L^2)/(2\cdot3^L)\rfloor$ integer codes. Apply (2)
within each code and sum (9). This proves the discrete version of (10)
with the stated grid bound on the number of increases.

[Coefficient identity](../../ConjectureLab/CollatzOctaveProfiles.lean) ·
[Grid](../../ConjectureLab/CollatzOctaveGrid.lean) ·
[Order](../../ConjectureLab/CollatzOctaveOrder.lean) ·
[Packing](../../ConjectureLab/CollatzOctavePacking.lean) ·
[Windows](../../ConjectureLab/CollatzOctaveWindows.lean) ·
[Return bound](../../ConjectureLab/CollatzOctaveReturn.lean) ·
[Finite table](../../ConjectureLab/CollatzOctaveTable.lean) ·
[Population theorem](../../ConjectureLab/CollatzOctavePopulation.lean)

In Lean, `High.octave_population` gives the integer inequality
$1487445165985\le46N$ at every allowed floor. The theorem
`High.octave_minimum` gives the same inequality at an actual odd
minimum and the strict percentage in (11). The coefficient identity
`Octave.weighted_sum` is (2) after division by $1-z$ and extraction
of a coefficient. The sharpness statement and §§4–7 are on paper.

## 4. The limiting occupation bound

Consider any family of lists of $n$ consecutive distinct positive odd
inputs, with $n\to\infty$ and
$$
 m=\min_{i<n} y_i,\qquad
 \limsup\frac{\ln m}{\ln n}\le a,\qquad a\ge2. \tag{12}
$$
Cyclic lists may be read as linear lists. Let $h_a=\ln 3/a$ and
$p_a$ be the unique positive solution of $\rho(p_a)=h_a$. Existence
and $p_a<\theta$ follow from $\rho(0)=0$ by continuity,
$\rho'(p)=\ln(1+\theta/p)>0$, and
$\rho(\theta)=2\ln(3/2)>(\ln3)/2$.

**Occupation theorem.** Under (12),
$$
       \liminf_{n\to\infty}\frac1n\#\{i:y_i>2m\}\ \ge\ p_a. \tag{13}
$$

For bounded $m$ the proportion tends to one by distinctness. It
therefore suffices to work along subsequences with $m\to\infty$. Take
$$
           w=\lfloor\log_3 m-2\log_3\ln m\rfloor.
$$
Then $w\to\infty$, $w=O(\ln n)$ and $m3^{-w}=O(w^2)$. For $k$ nearest
to $h\gamma$, the distinct integers $3^h,2^k$ are at most
$\sqrt{2}\,3^h$. Integrating $1/x$ between them gives
$\|h\gamma\|>1/(2\cdot3^h)$, hence (4) for large $m$.
The parenthesis in (7) is $O(w^2 3^s)$.

Fix $0<p<p_a$ and $z=p/(\theta+p)<1/2$. For a window with at most
$pw$ highs, after trimming $s$ the retained list has at most $pw-s$
highs. At a fixed interval index (2) bounds its possible lists by
$$
       z^{s-pw}(1-z)^{-\theta(w-s)-1}.
$$
Now $3z(1-z)^\theta<1$ since the left side is strictly increasing
up to $z=1/2$ and equals one there. Thus (7), including the $s+1$
possible trim pairs, bounds the number of such windows by
$$
        O\left(w^2\exp\big(w[-p\ln z-\theta\ln(1-z)]\big)\right)
           =O(w^2 e^{w\rho(p)})=o(n). \tag{14}
$$
The last step uses $w\le(a+o(1))\log_3 n$ and $\rho(p)<h_a$.
At least $n-o(n)$ windows therefore have more than $pw$ highs, and
each high belongs to at most $w$ windows. Let $p$ increase to $p_a$.

## 5. Weighting the actual loss of reciprocal mass

Define
$$
 \ell_i=(1-2^{-e_i})2^{-\phi_i},\qquad
 I=\int_0^1 2^{-u}\,du=\frac1{2\ln2}.
$$
Thus $m/y_i=2^{-\phi_i}-\ell_i$. The cost of a high is at least
$1/4$, but highs are constrained by the phases at which the level
can increase. We bound the sum of $\exp(-t\sum\ell_i)$ directly.

Take constants $t>0$, $b>1$ and $0<c\le b-1$ satisfying
$$
 (1+c)e^{-t/4}<b-1,\qquad
 \frac{b^2e^{-t/2}}{1+b e^{-t/3}}<c. \tag{15}
$$
For a retained block of $L$ transitions, fix a realized schedule
and phase sequence, and extend the following weights to all legal
level lists for this schedule. Put
$$
 Q_i(j)=\exp\big(-t(1-2^{-j})2^{-\phi_i}\big),\qquad
 q_i=Q_i(1),\qquad
 s_i=\begin{cases}
 b-1&i<L,\ r_{i+1}=0,\\
 c&\text{otherwise},
 \end{cases}
 \qquad
 V_i(e)=1+s_i\frac{b^e-1}{b-1}.
$$
In particular $s_L=c$. For $1\le i\le L$ and $m$ sufficiently large
in terms of the fixed constants, we claim
$$
 \sum_{j=0}^{e+r_i}Q_i(j)V_i(j)\le
      \lambda_i V_{i-1}(e),\qquad
 \lambda_i=1+r_i q_i(1+s_i).                                    \tag{16}
$$

For $e=0$ this is equality. For $e\ge1$ compare the increments from
$e-1$ to $e$. The left increment is $Q_i(e+r_i)V_i(e+r_i)$ and the
right increment is $\lambda_i s_{i-1} b^{e-1}$. Since $Q_i(j)$ and
$V_i(j)/b^j$ are nonincreasing, it suffices to compare at $e=1$.

* If $r_i=0$, the next increment must be one whenever it exists, by
  $\theta>1/2$ and (1). Hence $s_i=c$ and
  $q_i(1+c)\le e^{-t/4}(1+c)<s_{i-1}$.
* If $r_i=1$, then $\phi_i<\theta+1/m$ so
  $q_i\le e^{-t/3}+o(1)$ since $2^{-\theta}=2/3$.
  The desired comparison is
  $$
   \frac{q_i^{3/2}(1+(1+b)s_i)}{1+q_i(1+s_i)}\le c .
  $$
  The fraction increases in each of $s_i,q_i$. Its upper limit
  is at most the second left side of (15), by $s_i\le b-1$.

Iterating (16) backwards and using $V_L(e)\ge1$ and $V_0(0)=1$ gives
$$
       \sum_{\text{legal lists from }0}
               \prod_{i=1}^L Q_i(e_i)\le\prod_{i=1}^L\lambda_i. \tag{17}
$$
The chosen phases need not be realizable for every list counted on
the left. We next justify the use of this estimate for actual windows.

### The phase integral

Write
$$
 F_d(u)=\ln(1+d\exp(-(t/2)2^{-u})),\qquad
 B_0=\int_0^{1-\theta}F_b(u)\,du+
               \int_{1-\theta}^{\theta}F_{1+c}(u)\,du .
$$
Under (1), $r_i=1$ implies $\phi_i<\theta+1/m$.
If also $\phi_i\ge1-\theta$, then $s_i=c$ since the next increment
is one or we are at the terminal input. Otherwise $1+s_i\le b$.
Only $r_i=1$ contributes a nonzero logarithm to (17).

On a block of length at most $w$ each phase is within circular
distance $w/m$ of $\phi_0+i\theta$. For every fixed nonzero integer
$k$, the sum of $\exp(2\pi\mathrm i k(\phi_0+i\theta))$ over an interval
of indices is bounded independently of $\phi_0$ and the length by a
geometric sum. Thus the phases are uniformly distributed as the
block length tends to infinity, uniformly in the starting phase.
For interval counts one can approximate the endpoints on a fixed
fine mesh before letting $w/m$ tend to zero. This also permits the
moving endpoint $\theta+1/m$. We obtain
$$
             \ln\prod_{i=1}^L\lambda_i\le L B_0+o(w) \tag{18}
$$
uniformly over all retained blocks. Lengths $L=o(w)$ follow directly
from boundedness of the summands.

For an explicit upper bound set $f_d(x)=\ln(1+d e^{-x})$ and take
$$
 B=\frac{1-\theta}{2}\big(f_b(t/2)+f_b(3t/8)\big)
 +\frac{2\theta-1}{2}\big(f_{1+c}(3t/8)+f_{1+c}(t/3)\big). \tag{19}
$$
This gives $B_0\le B$ whenever
$3t/8-1\ge b e^{-3t/8}$ and $t/3-1\ge(1+c)e^{-t/3}$.
Indeed the sign of $F_d''(u)$ is the sign of $x-1-d e^{-x}$
at $x=(t/2)2^{-u}$, so each trapezoid bounds its integral from above.


### Varying the phases within a cell

Subdivide each interval index of §2 further by $\lfloor w\phi_L\rfloor$.
In each nonempty part take any one realized vector of phases as
representative. For two realizations in the same part the terminal
phases differ by at most $1/w$, and all $J_i$ agree. Subtraction
in (5), or the exact phase recurrence before taking floors, gives
$$
      |\phi_i-\phi'_i|\le1/w+w/m
$$
in the ordinary interval metric. This avoids a jump at the wrap of
the binary phase. Changing to the representative phases therefore
changes the total loss of any one list by $O(1)$, as $w^2/m=o(1)$.

Suppose $B\ge B_0$ and $\ln3-t/4\le B$. For $0<d<1/4$, any window
with $\sum\ell_i\le dw$ contains a low input. The $s$ discarded highs
cost at least $s/4$. By (17)–(18), the number of possible retained
lists in one part with this loss budget is bounded by
$$
      \exp\big(tdw-ts/4+LB+o(w)\big).
$$
There are at most $w(L+1)$ parts. For each list the terminal spacing
alone permits at most $1+m/(2\cdot3^L)=O(w^2 3^s)$ occurrences.
After summation over trims, the term $s(\ln3-t/4-B)$ in the exponent
is nonpositive. Thus the number of windows with loss at most $dw$ is
$$
                  w^{O(1)}\exp\big(w(B+td)+o(w)\big). \tag{20}
$$
Here and below such an estimate for a count is an upper bound.
For $B+td<h_a$ this is $o(n)$ by (12). Summing incidences as in
§4 gives
$$
       \liminf \frac1n\sum_{i<n}\ell_i\ge W_a,\qquad
       W_a=\min\{1/4,(h_a-B)/t\}.                              \tag{21}
$$
If $W_a\le0$ this holds trivially. For bounded $m$ the loss tends
to $I$ in the mean by the phase argument below and
$\sum_{i<n}m/y_i=O_m(\ln(2n))$.

## 6. Paths, cycles and the balanced rational minimum

Use either the ordinary Collatz map or its shortcut, in which an
odd operation and the immediately following division form one step.
Let $T$ count divisions and $n$ count odd departures, excluding the
last endpoint. The odd departures must be distinct. Write $x,z$ for
the endpoints and assume $z\ge x$ and $g=T\ln2-n\ln3>0$. Then
$$
    g+\ln(z/x)=\sum_{i<n}\ln(1+1/(3y_i))< n/(3m),\qquad
    3mg<\sum_{i<n} m/y_i.                                      \tag{22}
$$
These conditions include simple positive cycles. For open paths see
also [Rozier and Terracol](https://arxiv.org/abs/2502.00948v5),
Theorem 4.2 and Corollaries 4.3–4.4.

The phases on the entire list are uniformly distributed as $n\to\infty$.
Indeed for $k\ne0$ the telescoping phase identity gives
$$
 |1-e^{2\pi\mathrm i k\theta}|
 \left|\sum_{i<n} e^{2\pi\mathrm i k\phi_i}\right|
       \le 2+2\pi |k|\sum_{i<n-1}a_i.
$$
Distinctness gives $\sum a_i=O(\ln(2n))$. This argument still works
at $m=1$ using the phase recurrence modulo one. Consequently
$n^{-1}\sum 2^{-\phi_i}\to I$. Combining (21) and (22) proves
$$
             \limsup \frac{mg}{n}\le\frac{I-W_a}{3}.            \tag{23}
$$

For a cycle take the rational orbit with division schedule
$\lfloor(j+1)T/n\rfloor-\lfloor jT/n\rfloor$ and call its minimum
$m_{\rm bal}$. Iteration of its affine recurrence gives
$$
       m_{\rm bal}=
       \frac{\sum_{j=0}^{n-1}3^{n-1-j}2^{\lfloor jT/n\rfloor}}
            {2^T-3^n}.
$$
In fact every rotation replaces each exponent by itself or itself
plus one, since
$\lfloor(i+j)T/n\rfloor-\lfloor iT/n\rfloor$ has this property.
The zeroth exponent is unchanged. This proves minimality and puts
every rational input strictly below $2m_{\rm bal}$, even when the
schedule repeats a shorter lap.

For the integer cycle $g=O(\ln(2n))$ by distinctness, hence $g/n\to0$.
For the rational cycle
$g/n\ge\ln(1+1/(6m_{\rm bal}))$, so $m_{\rm bal}\to\infty$.
The same Fourier argument applies to these rational phases because
the sum of their corrections is exactly $g/\ln2=o(n)$. All their
levels are zero. The uniform estimate $\ln(1+u)=u+O(u^2)$ therefore
gives $3m_{\rm bal}g/n\to I$. Dividing (23) by this limit yields
$$
       \limsup \frac m{m_{\rm bal}}\le1-2(\ln2) W_a.             \tag{24}
$$
No assumption that $g\to0$ or that the counts are coprime is needed
for (24). A cyclic list of integer inputs must, as above, be simple.

For cycles (23) holds also with $e^g-1$ in place of $g$, as in
[Weaver, §7](https://rstation.ai/problems/collatz/papers/210).
Indeed for $f(X)$ the number of shortcut states of the cycle up to
$X$, take $L=\lfloor\log_2 X\rfloor$. A word with at most $3L/5$
odd letters sends an input at most $X$ below $X/2$ for large $X$,
by the upper bound $X(3^{3/5}/2)^L+(3/2)^L-1$. The iteration is
injective on a cycle. The remaining words number at most
$2^{\kappa L}$ with $\kappa=-(3/5)\log_2(3/5)-(2/5)\log_2(2/5)<1$
by weighting each bit with probabilities $3/5,2/5$.
One shortcut word fixes the start modulo $2^L$, by induction since
the two lifts modulo $2^{j+1}$ differ after $j$ steps by $3^k$,
an odd integer, with $k$ the number of odd letters so far. Thus $f(X)\le f(X/2)+2X^\kappa$ for large $X$,
so $f(X)=O(X^\kappa)$ uniformly. Dyadic summation implies
$g=O(m^{\kappa-1})$. Distinct cycles cannot share a minimum, whence
$m\to\infty$ as the least period tends to infinity.

## 7. Diophantine inputs and constants

For $m\ge3$ in (22), $T\ln2\le n\ln(3+1/m)<n\ln4$.
Here are two separate ways to deduce (12).

* **Journal result.** Bondareva, Luchin and Salikhov,
  [Theorem 1, p. 18](https://doi.org/10.22405/2226-8383-2018-19-1-15-25),
  *Chebyshevskii Sbornik* **19** (2018), 15–25, give
  $|h_1\ln2+h_2\ln3+h|>M^{-4.116201}$ for integers with
  $M=\max(|h_1|,|h_2|)$ sufficiently large. Take $(h_1,h_2,h)=(T,-n,0)$.
  By (22) this gives $m=O(n^{5.116201})$, hence $a=5.116201$.
* **Preprint input.** G. V. Chudnovsky,
  [arXiv:2610.28079v1, Theorem 11.1 and Corollary 11.5](https://arxiv.org/abs/2610.28079v1),
  gives $g\gg_\varepsilon n^{-2-\varepsilon}$ for every
  $\varepsilon>0$, since $2,3$ are multiplicatively independent positive
  rationals. This gives $m=O_\varepsilon(n^{3+\varepsilon})$ for every
  $\varepsilon>0$, sufficient for (12) at **$a=3$**. It does not
  give an effective cubic bound with exponent exactly three.
  The preprint reports a Lean proof of its rational ratio theorem.
  The external formalization is not part of the present verification.

The following bounds use the indicated parameters of (15) and (19).
The last row assumes (12) at $a=2$. It uses no external logarithm theorem. This stronger growth restriction
has not been proved here for arbitrary cycles.

| $a$ | $(t,b,c)$ | Lower bound for $p_a$ | Lower bound for $W_a$ | Upper bound in (23) | Upper bound in (24) |
|---:|---|---:|---:|---:|---:|
| $5.116201$ | $(6,5/4,1/14)$ | $0.066497246$ | $0.02598748$ | $0.231787$ | $0.963974$ |
| $3$ | $(4,3/2,1/4)$ | $0.146432232$ | $0.05571000$ | $0.221880$ | $0.922770$ |
| $2$ | $(4,3/2,1/4)$ | $0.284180145$ | $0.10148551$ | $0.206621$ | $0.859312$ |

For $t=6,4$ respectively, the two left sides of (15) are below
$(0.239069,0.066537)$ and $(0.459850,0.218221)$, and $B$ lies in
$(0.05880711,0.05880712)$ and $(0.14336406,0.14336407)$. Both satisfy
$\ln3-t/4<B$. The two convexity tests after (19) hold in both cases.
For example the tighter right-end test when $t=4$ is
$(5/4)e^{-4/3}<1/3$, by the first six terms of $e^{4/3}$.

All of the decimal comparisons can be obtained with rational intervals.
For $e^{-x}$, $0\le x\le3$, take the sum through degree 59 and an
error at most $x^{60}/60!$. For a positive rational $q=2^k y$ with
$1\le y<2$, evaluate $\ln q=k\ln2+\ln y$, interchanging the bounds
on $k\ln2$ for $k<0$. With $u=(y-1)/(y+1)$ use
$$
  2\sum_{j=0}^{39}\frac{u^{2j+1}}{2j+1}
   \le \ln y\le
  2\sum_{j=0}^{39}\frac{u^{2j+1}}{2j+1}+
            \frac{2u^{81}}{81(1-u^2)}.
$$
Use the same formula with $u=1/3$ for $\ln2$. For each listed lower
bound $p$ on $p_a$, substitution gives
$\rho(p)<h_a<\rho(p+10^{-9})$.

## 8. Scope and related work

The asymptotic analysis uses only the indicated growth condition,
elementary irrational rotation estimates and the interval bounds.
It needs no limit laws on typical Collatz orbits. The comparison to
the balanced rational cycle and the extension from $g$ to $e^g-1$
follow the arguments in [Weaver, §§5–7](https://rstation.ai/problems/collatz/papers/210).
The related [episode](https://rstation.ai/problems/collatz/papers/112)
and [narrow cycle](https://rstation.ai/problems/collatz/papers/145)
manuscripts treat respectively a deficit under an additional growth
condition and counts of sources subject to canonical defect restrictions.
The latter already invokes Chudnovsky's estimate. These rStation texts
are research manuscripts. No claim of priority over every unpublished
source is intended. The bounds above impose necessary conditions on
a putative cycle or a specified class of finite paths. They do not
rule out all cycles or escaping trajectories.
