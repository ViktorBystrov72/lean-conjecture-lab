# Joint bounds on shift mismatches from nested factor minima

Suppose a positive Collatz cycle of ordinary length $355504839929$
stays at or above $H=2^{71}$. By the
[count reduction](../../ConjectureLab/CollatzHeightPeriods.lean),
$$
  2^{e_i}X_{i+1}=3X_i+1,\qquad
  q=137528045312,\qquad \sum_{i\bmod q} e_i=p=217976794617,
$$
where $X_i$ are the odd inputs in cyclic order. Write
$$
 s(h)=\#\{i:e_i\ne e_{i+h}\},\qquad
 r(h)=q/\gcd(h,q).
$$
Let $D_l(h)$ count positions where the cyclic length-$l$ factors
ending just before $i$ and $i+h$ differ. In particular $D_1(h)=s(h)$.
We assume no verified convergence range outside this cycle.

For a list of shifts $h_1,\ldots,h_m$, let
$R_0=1$ and $R_j=\operatorname{lcm}(R_{j-1},r(h_j))$.
A single inequality controls the entire list, in any chosen order.
Define
$$
 z=\frac{H}{2\cdot3^{48}},\quad d=2121888820,\quad
 N=10^{10},\quad K=43,\quad \eta=\frac{1}{5K(693/1000)},\quad
 C=\frac{J_{200}}{1000K},\quad c=C-\eta ,
$$
where $J_{200}=27773$ is certified in §1. Put
$$
 F(A)=\frac{3d-\eta N-cA}{48c+3z/2}.
$$

**Theorem.** For any nonempty list of shifts,
$$
 \boxed{\displaystyle
   \sum_{j=1}^m\left(\frac{1}{R_{j-1}}-\frac{1}{R_j}\right)
                \frac{D_{48}(h_j)}{48}
      > F(q/R_m) .}                                            \tag{1}
$$
The same inequality holds with $s(h_j)$ in place of $D_{48}(h_j)/48$.
The displayed version counts overlapping neighborhoods of mismatches
only once.
The theorem also has a formulation in terms of distinct factors,
which allows applications to words assembled from simple pieces.
The proof uses a single representative for each factor, chosen by
its output. As the factors get longer the sets of representatives
are nested. This accounts for all other inputs by the growth of
the factor count. It also lets the reciprocal estimate work with
factors of length 48 even though its windows have length 43.

## 1. The reciprocal estimate and the ends of an interval

Write $w_i=H/X_i$. The product around the cycle gives
$\sum_i w_i>3d$ by [the reciprocal bounds, §1](score.md).
All $X_i$ are distinct since $\gcd(p,q)=1$.

We use [the exponential moment of the reciprocal sum, §§1–4](score.md)
at $K=43$ with $R=H$ and $M=1$. For any set of $J$ window starts, write
$W_i=\sum_{j=0}^{K-1}w_{i+j}$. In the notation of that argument,
$$
 \sum_{\rm starts}2^{5W_i}\le J\,2^{3K}+Q,\qquad
                  (2^{3K}+Q/N)^{200}<2^{J_{200}} .           \tag{2}
$$
Only the finite comparison for $M=1$ is new here. The verifier uses
the same recursion and rounding as the cited proof. It also checks
$c>0.636$ and $CN>3d$.

If $0<J\le N$, the arithmetic-geometric mean inequality gives
$$
 \sum_{\rm starts} W_i/K
 < CJ+\frac{J}{5K}\log_2(N/J)
 \le cJ+\eta N,                                               \tag{3}
$$
using $\ln x\le x-1$ and $\ln 2>0.693$. This bound holds also for
$J=0$.

Let $U$ be any set of positions with $|U|\le N$ and
$w_i\le z$ for $i\notin U$. We claim
$$
                       \sum_{i\in U}w_i\le c|U|+\eta N.       \tag{4}
$$
Take in (3) precisely the windows contained in $U$. On an interval
of $h$ consecutive positions of $U$ followed by a position outside
$U$, its $j$-th weight counted backwards from the end, starting at
$j=1$, is at most $z b^j$, where $b=1501/1000$. This follows from
$X_{i+1}/X_i\le (3+1/H)/2<b$.

To bound the rest of the interval use
$\epsilon=10^{-15}$, $C_v=2^{\lfloor v\log_2 3\rfloor}/3^v$ and
$$
 B(l)=(1+\epsilon)\max_{0\le u<l}\sum_{j=0}^{l-1}C_{j-u},
 \qquad B(0)=0 .
$$
For any block of at most 42 inputs with minimum at offset $u$, the
weight at offset $j$ is bounded by $(1+\epsilon)C_{j-u}$ by
[the rotation bound](score.md). For $1\le h<42$ the entire interval
therefore has weight at most
$$
 B(\max(0,h-9))+z\sum_{j=1}^{\min(h,9)} b^j <0.622h.          \tag{5}
$$

For $h\ge42$, subtract the weights already counted by the
$\max(0,h-42)$ contained windows, each with coefficient $1/K$.
The missing contributions are the first 42 weights with coefficients
$42/K,\ldots,1/K$ and the last 42 with the same coefficients read
backwards. These contributions add even if the two parts overlap.
Set
$$
 D_+=\max_{0\le u<42}\sum_{j=0}^{41}(42-j)C_{j-u},\qquad
 D_-=\max_{0\le u<33}\sum_{j=0}^{32}(33-j)C_{u-j}.
$$
The first part uses the minimum of the first 42 positions. In the
last part, bound the final nine positions by $z b^j$ and use the
minimum of the other 33 in reverse order. The missing weight is at most
$$
 \frac{(1+\epsilon)(D_++D_-)+z\sum_{j=1}^{9}(43-j)b^j}{43}
                       < 0.636\cdot42 .                      \tag{6}
$$
The comparisons (5) and (6) use only small rational sums.
Combining the two cases, an interval with $h$ positions contributes
less than $0.636\min(h,42)$ beyond its contained windows. Sum over
the maximal intervals of $U$. Since $|U|-J=\sum\min(h,42)$ and
$c>0.636$, (3) proves (4).

## 2. A bound on linear growth of the factor count

Let $P_l$ denote the number of distinct cyclic length-$l$ factors
of the exponent word. Suppose $A,B\ge0$ satisfy
$$
                     P_l\le A+B l\qquad(48\le l\le q).        \tag{7}
$$
Then
$$
                              B>F(A).                        \tag{8}
$$

Label position $i$ by the $l$ exponents immediately **before** $X_i$.
In each label class retain the position with least $X_i$ and call
the set of these positions $U_l$. Then $|U_l|=P_l$ and
$U_l\subseteq U_{l+1}$. Also $U_q$ is the full circle, since a
repetition of the word would give a common divisor of $p,q$.
At any omitted position $i\notin U_l$ the difference from its
representative input is positive and divisible by $2\cdot 3^l$,
by subtracting the identical affine recurrences through the $l$
steps and using oddness. Hence $w_i<z_l=H/(2\cdot3^l)$.

If $P_{48}>N$, (7) implies $c(A+48B)+\eta N>CN>3d$, proving (8).
Otherwise apply (4) with $U=U_{48}$. Account for all other weights
when their positions first enter $U_{l+1}$. Extend $P_l=q$ for
$l>q$, so (7) remains true. Summation by parts gives
$$
\begin{aligned}
 3d&<\sum_i w_i
 \le cP_{48}+\eta N+\sum_{l\ge48}z_l(P_{l+1}-P_l)\\
 &=\eta N+(c-z)P_{48}+\sum_{l\ge49}(z_{l-1}-z_l)P_l\\
 &\le\eta N+c(A+48B)+\tfrac32 z B .
\end{aligned}                                                  \tag{9}
$$
All coefficients on the second line are positive. For the last line
insert the linear bound and use $\sum_{l\ge48}z_l=3z/2$.
This proves (8).

## 3. Sampling representatives in successive subgroups

For any one shift $h$ let $g_i$ be the cyclic gaps between its
successive letter mismatches. Each gap contributes $\min(l,g_i)$
positions to $D_l(h)$, by assigning a position to the most recent
mismatch strictly before it. Hence $D_l(h)/l$ is nonincreasing in
$l$, also when there are no mismatches. In particular
$$
          D_l(h)/l\le D_{48}(h)/48\le s(h)\qquad(l\ge48).
$$
For fixed $l$ write $d_j=D_l(h_j)$ in the following argument.

Let $G_j$ be the subgroup of $\mathbb Z/q\mathbb Z$ generated by
$h_1,\ldots,h_j$, of size $R_j$, starting with $G_0=\{0\}$.
Write $P^{(j)}$ for the sum over cosets of $G_j$ of the number
of distinct labels in that coset. Thus $P^{(0)}=q$ and
$P_l\le P^{(m)}$. To compare consecutive levels put $v=R_j/R_{j-1}$.
Within a coset $Y$ of $G_j$, choose $i$ uniformly from $Y$.
The positions
$$
                         i,i+h_j,\ldots,i+(v-1)h_j
$$
visit every coset of $G_{j-1}$ within $Y$ exactly once. Their number
of distinct labels is at most one plus the number of label changes
along this path. The expected number of changes is
$(v-1)d_j(Y)/R_j$, where $d_j(Y)$ counts changes in $Y$.
Each smaller coset can add at most its own number of labels minus
one, because the path has included one of its labels. Consequently
$$
 P^{(j)}-\frac q{R_j}
 \le P^{(j-1)}-\frac q{R_{j-1}}+
               \left(\frac1{R_{j-1}}-\frac1{R_j}\right)d_j .
$$
Summation proves (7) with $A=q/R_m$ and $B$ equal to the left side
of (1). Now (8) proves the theorem. The same argument covers a shift
already in the subgroup, for which $v=1$.

## 4. Consequences

For one shift of order $r>1$ the bound is
$$
             s(h)\ge D_{48}(h)/48>F(q/r)/(1-1/r).
$$
The right side increases with $r$, since $c q>3d-\eta N$.
In the last two rows below use $D_{48}(h)/48>F(\gcd(h,q))$.

| Condition | Lower bound for $s(h)$ |
|---|---:|
| $r\ge14$ | 690,534 |
| $r\ge16$ | 27,951,536 |
| $r\ge28$ | 106,705,544 |
| $r\ge56$ | 156,821,731 |
| $\gcd(h,q)\le1792$ | 205,148,016 |
| $\gcd(h,q)=1$ | 205,148,054 |

The last row also gives a restriction on approximating the word by
mechanical stretches. For any fixed slope the length-$l$ mechanical
words obtained by varying the initial phase have at most $l+1$
distinct factors, since the $l$ nonconstant floor functions each have
at most one change on a unit interval. Allow $J$ joins between
independently phased stretches of the same slope and $E$ arbitrary
letter changes. Counting factors crossing a join or containing an
edit gives
$$
 P_l\le l+1+(l-1)J+lE\le1+(1+J+E)l .
$$
Thus $J+E\ge205148053$ by (8).

For any two shifts of orders $u\in\{2,4,8\}$ and $7$, write $s_u,s_7$
for their mismatch counts. Apply (1) in each of the two possible
orders. Then
$$
 s_7>\frac{7u}{6}\big(F(q/(7u))-(1-1/u)s_u\big),\qquad
 s_u>\frac{u}{u-1}\big(7F(q/(7u))-6s_7\big).
$$
Examples of these tradeoffs are as follows. The last column uses
a separate hypothesis from the middle two columns.

| $u$ | If $s_u$ is at most | Then $s_7$ is at least | If $s_7\le11$, then $s_u$ is at least |
|---|---:|---:|---:|
| 2 | 6 | 1,496,149 | 8,976,802 |
| 4 | 10 | 480,174,912 | 960,349,805 |
| 8 | 18 | 1,437,532,382 | 1,232,170,663 |

In particular six half-turn mismatches force at least $1496149$
mismatches for every shift of order seven. These implications do
not assume that any of the indicated small counts are attained.
The existence of the cycle remains open.

## Reproduction and background

Run [the reciprocal verifier](verify_reciprocal_score.py) for the
logarithmic bounds and the comparisons of $C_v$. Then run
[the joint-shift verifier](verify_joint_shifts.py) next to it.
The latter imports the same moment recursion, checks the extra
row $K=43,M=1,N=10^{10}$ with $8249$ triples, verifies (5)–(6),
and checks the integer floors in §4. The computations use integers
and rational numbers.

The factor and weight arguments build on [the single-shift
estimates](aperiodicity.md), [the projection bounds](shift-orders.md)
and [the reciprocal estimate](score.md). The related
[Armstrong notebook on rotation distance](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/largest-letter-rho-reduction.md)
and [rStation manuscript 210](https://rstation.ai/problems/collatz/papers/210)
are AI-assisted research sources. Published context on the floor
and possible periods includes
[C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
Journal of Integer Sequences 26 (2023), Corollary 29, the
[corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
and [D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0),
Journal of Supercomputing 81 (2025).
