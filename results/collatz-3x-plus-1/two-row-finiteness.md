# Few mismatches force large starting values on two Collatz trajectories

Let $x_0,\ldots,x_n$ and $y_0,\ldots,y_n$ be positive odd integers with
$$
     2^{e_i}x_{i+1}=3x_i+1,\qquad
     2^{f_i}y_{i+1}=3y_i+1,\qquad e_i,f_i\ge1\quad(0\le i<n).
$$
Assume the $n$ inputs in each row are distinct within that row and
$x_i\ne y_i$ for $0\le i<n$. The two rows may overlap at different
indices. Neither endpoint is subject to the distinctness condition.
Put
$$
              \alpha=\log_2 3,\qquad \beta=\alpha-1.
$$

**Theorem 1.** Given an integer $S\ge0$ and $\epsilon>0$, for all
sufficiently large $n$, at most $S$ mismatches $e_i\ne f_i$ imply
$$
       \log_2(x_0 y_0)\ge(C_S-\epsilon)n,\qquad
       C_S=\frac{2-\alpha}{1-\beta^{S+1}}.                   \tag{1}
$$
In particular $C_0=1$ and $C_S>2-\alpha$ for every fixed $S$.

**Theorem 2.** In primitive positive integer Collatz cycles of least
odd period $q$, the minimum Hamming distance between the cyclic
exponent word and a nonidentity rotation tends to infinity as
$q\to\infty$. Thus for every fixed $S$ there are only finitely
many such cycles up to rotation with some nonidentity shift at
distance at most $S$.

For the cycle application we use two full laps. The proof of (1)
uses one power of three for each chosen pair of positions and a
finite set of powers of two. The Subspace Theorem makes the final
threshold ineffective. The results do not exclude a specified
period or settle the existence of nontrivial positive cycles.

## 1. The cycle application

Let $m$ be the minimum odd input and $p$ the total exponent over
one lap. All $q$ odd inputs are distinct by primitivity. Multiplying
the recurrences gives $p\le2q$, and the
[uniform bound for two logarithms](approximations.md) gives
$$
     \frac1{16p^{15}}\le p\ln2-q\ln3\le\frac q{3m},
     \qquad m\le2^{18}q^{16}.
$$
The sum of the base-two log corrections over one lap is at most
$(1+\ln q)/(3\ln2)$ by distinctness.

For $0<h<q$ let $d=\min(h,q-h)$. Shifting by $d$ has the same
mismatch count as shifting by $h$. Start the first row at $m$ and
the second at the input $d$ odd steps later. Take $n=q$ in both.
Each step increases the log by at most $\beta$ plus its correction.
Consequently
$$
              \log_2(x_0 y_0)
             \le 2\log_2 m+\beta d+O(\log q)
             \le \tfrac{\beta}{2}q+O(\log q).
$$
Here $\beta/2<2-\alpha$ since $3^3<2^5$. Theorem 1 now rules out
bounded mismatch count as $q\to\infty$, without a condition on the
lag or the order of the shift. For bounded $q$, there are only
finitely many exponent words by $p\le2q$. Each gives an affine map
with multiplier $3^q/2^p<1$ and hence at most one fixed point.
This proves Theorem 2.

## 2. Two uses of the Subspace Theorem

We use the rational case of [Schlickewei's Subspace Theorem as
stated by Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4).
For each $v\in\{\infty,2,3\}$ let $L_{1v},\ldots,L_{Nv}$ be a fixed
independent system of rational linear forms in $N$ variables.
For any $\eta>0$ the nonzero integer vectors $z$ satisfying
$$
          \prod_{v}\prod_{i=1}^N|L_{iv}(z)|_v
                  \le\|z\|_\infty^{-\eta}                    \tag{2}
$$
lie in a finite union of proper rational linear subspaces.
Here the sup norm is the maximum absolute coordinate and
$|p|_p=1/p$.

We will also use the following elementary deduction. Let nonnegative
integer exponents $u_1,\ldots,u_l$ vary along a sequence $n\to\infty$
with $u_i=O(n)$ and $|u_i-u_j|\to\infty$ for $i\ne j$. For any
fixed integer coefficients $a_i$, not all zero,
$$
     F=\sum_i a_i2^{u_i}\ne0\quad\text{eventually},\qquad
                            v_3(F)=o(n).                      \tag{3}
$$
Among the nonzero summands the smallest 2-adic order is unique
for large $n$. This proves nonvanishing. For one term the valuation
claim is immediate. Otherwise use (2) on the powers of two with
coordinate forms at infinity and 2. At 3 replace a coordinate by
the form defining $F$, using a nonzero coefficient as pivot.
The product in (2) is $3^{-v_3(F)}$. If $v_3(F)\ge c n$ for
some $c>0$ along an infinite subsequence, the norm bound $2^{O(n)}$
gives (2) for some fixed $\eta>0$. A fixed nonzero rational linear
relation would follow along a further subsequence, contrary to
the same unique smallest 2-adic order after clearing denominators.

## 3. Selecting positions with separate 3-adic orders

Suppose (1) fails on an infinite sequence with $n\to\infty$ and
at most $S$ mismatches. Pass to a sequence with
$$
              \log_2(x_0 y_0)\le\kappa n,\qquad
                         0\le\kappa<C_S\le1.                  \tag{4}
$$
Write $z$ for either row, $H_z(t)=\log_2 z_t$ and $P_z(t)$ for
the sum of its first $t$ exponents. For $0\le i<j\le n$,
$$
 \begin{aligned}
 H_z(j)-H_z(i)
    &=\alpha(j-i)-P_z(j)+P_z(i)
             +\sum_{a=i}^{j-1}\log_2(1+1/(3z_a))\\
    &\le\beta(j-i)+O(\log n).
 \end{aligned}                                                 \tag{5}
$$
This uses distinctness within each row. In particular
$H_z(i)\le(\kappa+\beta)n+O(\log n)$ and $P_z(n)=O(n)$.

The matching letters form at most $S+1$ maximal nonempty runs
$[b_i,f_i^*)$ of indices. Pass to a subsequence on which the
number of runs is fixed and $b_i/n\to B_i,\ f_i^*/n\to F_i$.
Discard runs with $B_i=F_i$. The remaining closed intervals
$[B_i,F_i]$ cover $[0,1]$, since all missing lengths together
are $o(n)$ before scaling. Number them from left to right.
There is an index $j$ with
$$
               (2-\alpha)B_j+(F_j-B_j)>\kappa.                \tag{5a}
$$
Otherwise $F_i\le\kappa+\beta B_i$ for every $i$. Since $B_1=0$,
$B_{i+1}=F_i$ and there are at most $S+1$ intervals, this would
give $1\le\kappa(1-\beta^{S+1})/(1-\beta)<1$.
Keep just the runs up to and including $j$. Write $B=B_j$ and
$F=F_j$ for the endpoints of the last one.

For each remaining run put
$$
                    s_i=b_i-v_3(y_{b_i}-x_{b_i}).
$$
This is well defined by the distinctness at equal times.
Throughout the run,
$$
                    v_3(y_t-x_t)=t-s_i .                      \tag{6}
$$
Indeed a matching step multiplies the difference by 3 divided
by a power of two. The numbers $s_i/n$ are bounded by (5).
Pass to limits $s_i/n\to\sigma_i\le B_i$.
The intervals $[\sigma_i,F_i]$ cover $[0,F]$. For each common
value of $\sigma_i$ keep only a run with the largest $F_i$.
The discarded intervals are contained in retained ones, so
$$
                         \sum_i (F_i-\sigma_i)\ge F .         \tag{7}
$$
The last run survives. Renumber the retained runs $1,\ldots,m$
in time order, so that $B_m=B$ and $F_m=F$.

Choose $\tau_i\in(B_i,F_i)$ close to $F_i$ for $i<m$ and close
to $B$ from the right for $i=m$, so that
$$
       G=\alpha\sum_i(\tau_i-\sigma_i)+(F-\tau_m)
                              >\kappa+2\beta\tau_m.
                                                               \tag{8}
$$
Indeed as the chosen times approach these endpoints the left side
has limit at least $\alpha B+F-B$ by (7). This exceeds
$\kappa+2\beta B$ by (5a), since $\alpha-2\beta=2-\alpha$.
Avoid the finitely many $\sigma_j$ when choosing the $\tau_i$.
Now all $\tau_i,\sigma_i$ are pairwise distinct. Put
$t_i=\lfloor n\tau_i\rfloor$. For large $n$ these are interior
times in their runs. In particular $t_i\ge1$, so both $x_{t_i}$
and $y_{t_i}$ are prime to 3 by the incoming step.

## 4. Choosing powers of two

For $i=2,\ldots,m$ and both rows let
$A_{z,i}=P_z(t_i)-P_z(t_{i-1})$. We need a finite set of exponents
which, for each such $A_{z,i}$, usually permits a shift by
$A_{z,i}$ up to a fixed additive constant.

Pass to a subsequence on which every integral linear combination
of the $A_{z,i}$ is either eventually constant or tends to infinity
in absolute value. For any one integer sequence, either some value
occurs infinitely often or every bounded interval is visited only
finitely often. Diagonal extraction gives the assertion for the
countably many combinations. The group generated by the $A_{z,i}$
modulo eventually constant sequences is finitely generated and
torsion-free, hence free abelian. Lift a basis to integer combinations
$g_1,\ldots,g_l$ of the $A_{z,i}$. On a common tail write
$$
              A_{z,i}=c_{z,i}+\mathbf a_{z,i}\cdot\mathbf g,
        \qquad c_{z,i}\in\mathbb Z,\quad \mathbf a_{z,i}\in\mathbb Z^l.
                                                               \tag{9}
$$
These coefficients are fixed. Each $g_j=O(n)$ and every nonzero
integral combination of them tends to infinity in absolute value.

For a large fixed integer $M$ put
$$
           \mathcal B=\{-M,\ldots,M\}^l,\qquad
           u_{\mathbf v}=M\sum_{j=1}^l|g_j|+\mathbf v\cdot\mathbf g
                                \quad(\mathbf v\in\mathcal B).
$$
If $l=0$ take one index and exponent 0. These exponents are
nonnegative, $O_M(n)$, with pairwise differences tending to infinity
in absolute value. For each $z,i$, the proportion of indices
$\mathbf v$ such that $\mathbf v-\mathbf a_{z,i}\notin\mathcal B$
tends to zero as $M\to\infty$.

## 5. A product over three places

Use both rows of coordinates of the integer vector $W$,
$$
          W_{z,i,\mathbf v}=3^{n-t_i}2^{u_{\mathbf v}}z_{t_i},
        \qquad z=x,y,\quad 1\le i\le m,\quad\mathbf v\in\mathcal B.
                                                               \tag{10}
$$
At 2 use coordinate forms except at $i=m$, where for every
$\mathbf v$ we take the first row and the difference of the rows.
This gains a factor at most $2^{-(f_m^*-t_m)}$ relative to using
the coordinates. Indeed the $f_m^*-t_m$ remaining matching letters
imply $2^{f_m^*-t_m}\mid y_{t_m}-x_{t_m}$ by subtraction, and
$y_{t_m}$ is odd. At 3 take the first row and the
difference of the rows for every $i,\mathbf v$. By (6), relative
to the coordinate forms this gains the factor $3^{-(t_i-s_i)}$
per pair.

At infinity keep each first coordinate $i=1$ in each row. For
$i\ge2$ with $\mathbf v'=\mathbf v-\mathbf a_{z,i}\in\mathcal B$
use the form
$$
              W_{z,i,\mathbf v}-2^{-c_{z,i}}W_{z,i-1,\mathbf v'}.
                                                               \tag{11}
$$
When the predecessor is unavailable retain the coordinate form.
All systems are fixed and rational. They are independent at each
place, by triangularity in time at infinity.

Dividing (11) by its current coordinate gives, using (9),
$$
 1-\frac{3^{t_i-t_{i-1}}z_{t_{i-1}}}{2^{A_{z,i}}z_{t_i}}
       =1-\prod_{a=t_{i-1}}^{t_i-1}(1+1/(3z_a))^{-1}
       \le n\,2^{-m_{z,i}},
 \qquad m_{z,i}=\min_{t_{i-1}\le a<t_i}H_z(a).                 \tag{12}
$$
The ratio is strictly between 0 and 1. By (5) started at the
position realizing the minimum,
$$
                H_z(t_i)-m_{z,i}
                      \le\beta(t_i-t_{i-1})+O(\log n).        \tag{13}
$$

Start by using coordinate forms at all three places. Each coordinate
then contributes $z_{t_i}$ to the product in (2), since the input
is prime to 6. Perform the real replacements. For each index
$\mathbf v$ with every predecessor available in both rows, the
base-two log of its contribution before the gain at 3 is at most
$$
 \begin{aligned}
 \sum_{z=x,y}\left(H_z(t_1)+
    \sum_{i=2}^m(H_z(t_i)-m_{z,i}+\log_2 n)\right)
 &\le H_x(0)+H_y(0)+2\beta t_m+O_m(\log n)\\
 &\le (\kappa+2\beta\tau_m)n+o(n).
 \end{aligned}                                                 \tag{14}
$$
The exceptional fraction $b$ of indices with some unavailable
predecessor tends to zero with $M$ by §4. Even there, (12) shows
that each applied replacement decreases the product, and the
crude upper bound $4mn$ for the log follows from (5).
Fix $M$ so large that $4mb<(G-\kappa-2\beta\tau_m)/2$.

All indices, including the boundary indices, receive both
nonarchimedean gains. For the final product $\Pi$ we have
$$
 \begin{aligned}
 \frac{\log_2\Pi}{n|\mathcal B|}
 &\le\kappa+2\beta\tau_m+4mb-\alpha\sum_i(t_i-s_i)/n
                           -(f_m^*-t_m)/n+o(1)\\
 &=\kappa+2\beta\tau_m+4mb-G+o(1).
 \end{aligned}
$$
This is bounded above by a fixed negative constant for all large
$n$. Since $\|W\|_\infty\le2^{O_M(n)}$, inequality (2) follows
with a fixed positive exponent.

## 6. Excluding the subspaces

Along a further infinite subsequence there must be a fixed nonzero
integer linear relation on the entries of $W$. Group by $i$, writing
$y_{t_i}=x_{t_i}+(y_{t_i}-x_{t_i})$, to obtain
$$
     \sum_i3^{n-t_i}
          \big(U_i x_{t_i}+V_i(y_{t_i}-x_{t_i})\big)=0 ,      \tag{15}
$$
where the $U_i,V_i$ are fixed integer linear combinations of the
powers $2^{u_{\mathbf v}}$. At least one coefficient list is nonzero
because this change of variables is invertible. Discard the zero
lists. By (3) all other combinations are eventually nonzero with
3-adic valuation $o(n)$. After splitting the parentheses in (15),
the individual nonzero terms have 3-adic orders
$$
                  n-t_i+o(n)\quad\text{or}\quad n-s_i+o(n)
$$
by (6). Divided by $n$ these converge to the pairwise distinct
numbers $1-\tau_i$ or $1-\sigma_i$. There is therefore a unique
summand of least 3-adic valuation, contradicting (15). This proves
Theorem 1.

## Sources and scope

* H. P. Schlickewei, *Die p-adische Verallgemeinerung des Satzes
  von Thue-Siegel-Roth-Schmidt*, J. Reine Angew. Math. **288**
  (1976), 86–105. We use [Bilu's formulation, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4).
* [Two logarithms with a uniform constant](approximations.md)
  and its [Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean)
  give the bound on the cycle minimum. Any bound $\log m=o(q)$
  would suffice.
* The [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-finite-exceptions.md)
  poses the fixed-distance finiteness question. Its
  [half-turn argument](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-six-mismatch-finiteness.md)
  concerns six mismatches. These are AI-assisted research notes.
* [Short lags of exponent words](odd-lag-growth.md) gives an
  effective rate when the lag is small compared with $q$. The
  present proof gives no effective rate. It is a research
  manuscript pending independent review and formal verification.
