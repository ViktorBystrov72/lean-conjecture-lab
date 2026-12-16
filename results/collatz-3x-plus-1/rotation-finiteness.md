# Rotation distance of Collatz exponent words tends to infinity

Let a primitive positive integer Collatz cycle be written on the odd inputs as
$$
         2^{e_i}x_{i+1}=3x_i+1,\qquad e_i\ge1,\quad i\bmod q .
$$
Here $q$ is the least period on odd inputs. For $q>1$ define
$$
   s(h)=\#\{i\bmod q:e_i\ne e_{i+h}\},\qquad
   \rho(q,x)=\min_{0<h<q}s(h).
$$

**Theorem.** For each fixed integer $S\ge0$, only finitely many primitive
positive integer cycles, up to cyclic permutation, have $\rho(q,x)\le S$.
Equivalently, $\rho(q,x)\to\infty$ along any family of such cycles with
$q\to\infty$. This includes every order of rotation.

In fact, it suffices to compare two consecutive segments of equal length
starting at a cycle minimum. The local statement below also applies
outside cycles.

The proof uses the $p$-adic Subspace Theorem. It supplies no numerical
upper bound on the exceptional periods. It neither excludes a specified
period nor decides whether any nontrivial positive cycle exists.

## 1. A local statement and its application to cycles

**Two-segment lemma.** Consider positive odd integer trajectories
$$
          2^{e_i}x_{i+1}=3x_i+1,\qquad 0\le i<2d .
$$
Assume that all inputs $x_i$, $0\le i<2d$, are distinct. Along any
sequence with $d\to\infty$ and at most $S$ disagreements between the
first $d$ letters and the next $d$, one has
$$
                  \liminf\frac{\log_2 x_0}{d}\ \ge\ 2-\log_2 3 .
$$
In particular, whenever $\log_2 x_0=o(d)$,
$$
                  \#\{0\le i<d:e_i\ne e_{d+i}\}\to\infty.     \tag{1}
$$
There is no assumption on the endpoint $x_{2d}$ beyond the recurrence.
In particular, it may equal $x_0$.

We first deduce the theorem. Put $\alpha=\log_2 3$ and $\beta=\alpha-1$,
so $0<\beta<1$ and
$$
                              2\beta<\alpha.                  \tag{2}
$$
For a cycle put $m=\min x_i,\ p=\sum e_i$. Multiplication of the
step equations gives $p\le2q$. The [uniform two-logarithm bound](approximations.md)
with its [Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean)
gives
$$
  \frac{1}{16p^{15}}\le p\ln2-q\ln3
    =\sum_i\ln(1+1/(3x_i))\le\frac{q}{3m}.
$$
Thus $m\le 2^{18}q^{16}$. For bounded $q$ there are finitely many
possible exponent words since $p\le2q$, and each has at most one
fixed point because the full affine multiplier is less than 1.

Suppose there are cycles with $q\to\infty$ and a shift satisfying
$s(h)\le S$. Start the cycle at $x_0=m$ and put $d=\min(h,q-h)$.
Since $s(d)=s(h)$, the comparisons between the two adjacent segments
of length $d$ have at most $S$ mismatches. We check that $d$ is
at least a fixed positive fraction of $q$.

For a segment of at most $q$ steps the total base-two logarithmic
correction from the added ones is at most
$$
          \sum_i\log_2(1+1/(3x_i))\le(1+\ln q)/(3\ln2)
$$
by distinctness. In particular the log of the input at distance $u$
from the minimum is at most $\beta u+O(\log q)$, even when reducing
$u$ modulo $q$. Compare the rows starting at $0,d$ over a full lap,
cutting after each mismatch and at the starting position. There
are at most $S+1$ pieces. In a piece of length $a$ the letters
agree except possibly at the last step. Subtracting the two affine
expansions shows that the starting difference is divisible by $2^a$.
Indeed, the additive terms are the same and the final exponent sums
are both at least $a$. The inputs are distinct, so after $u$ letters
the next piece has length at most $\beta(u+d)+O(\log q)$. Iterating
$u'\le 2u+d+O(\log q)$ from $u=0$ gives
$$
                   q\le(2^{S+1}-1)(d+O(\log q)).
$$
Thus $d\gg_S q$, $\log_2 m=o(d)$, and $2d\le q$ ensures distinctness
on the two segments. This contradicts (1).

## 2. A consequence of the Subspace Theorem

We use the rational form of [Schlickewei's Subspace Theorem](https://arxiv.org/pdf/0907.2098#page=4)
as stated in Bilu, Theorem 2.3. For $v\in\{\infty,2,3\}$ take a
linearly independent system of $N$ fixed rational linear forms in
$N$ variables. For any $\epsilon>0$, the nonzero integer vectors
$z$ satisfying
$$
              \prod_v\prod_{i=1}^N |L_{i,v}(z)|_v
                            \le\|z\|_\infty^{-\epsilon}        \tag{3}
$$
lie in a finite union of proper rational linear subspaces.
Here $\|z\|_\infty=\max_i|z_i|$ and $|p|_p=1/p$.

We record one consequence to use in excluding those subspaces.
Along a sequence $d\to\infty$, let $b_1,\ldots,b_l$ be nonnegative
integer exponents depending on the sequence, each $O(d)$, with
$|b_i-b_j|\to\infty$ for $i\ne j$. For any fixed integers $a_i$,
not all zero,
$$
             F=\sum_{i=1}^l a_i2^{b_i}\ne0\quad\text{eventually},
             \qquad v_3(F)=o(d).                             \tag{4}
$$
The nonvanishing follows from the unique smallest 2-adic valuation
among the nonzero summands for large $d$. Drop zero coefficients.
One term is immediate. With at least two, use the vector
$(2^{b_1},\ldots,2^{b_l})$ and coordinate forms at infinity and 2.
At 3 replace one coordinate with the linear form with coefficients
$a_i$, choosing a nonzero pivot. The product in (3) is $3^{-v_3(F)}$.
A lower bound $v_3(F)\ge c d$ with $c>0$ along an infinite subsequence
would give (3) for some fixed $\epsilon>0$, since the sup norm is
$2^{O(d)}$. An infinite subsequence would then satisfy a fixed
nonzero rational linear relation. Clearing denominators gives the
same contradiction by the unique smallest 2-adic valuation.

## 3. Matching intervals and their 3-adic orders

Suppose the two-segment lemma fails. Pass to a sequence with at
most $S$ mismatches, $d\to\infty$, and
$\log_2 x_0\le\kappa d$ for a fixed $0\le\kappa<2-\alpha$.
Write
$$
        H_i=\log_2 x_i,\qquad P_i=\sum_{0\le j<i}e_j,\qquad
        y_t=x_{d+t}\quad(0\le t<d).
$$
For $0\le i<j\le2d$,
$$
 \begin{aligned}
  H_j-H_i
    &=\alpha(j-i)-(P_j-P_i)
                      +\sum_{l=i}^{j-1}\log_2(1+1/(3x_l))\\
    &\le\beta(j-i)+O(\log d).
 \end{aligned}                                                 \tag{5}
$$
The total correction is $O(\log d)$ by distinctness. In particular
$H_i\le(\kappa+2\beta)d+o(d)$ and $P_{2d}\le(\kappa+2\alpha)d+o(d)$.

Split $[0,d)$ into maximal nonempty runs of matching letters and
the individual mismatches. There are at most $S+1$ matching runs.
Pass to a subsequence on which their count is fixed and each run
$[b_i,f_i)$ has limits
$$
             b_i/d\to B_i,\qquad f_i/d\to F_i .
$$
Discard runs with $B_i=F_i$. The remaining closed intervals
$[B_i,F_i]$ cover $[0,1]$ because the total missing length after
scaling tends to zero and there are only boundedly many intervals.

On a retained run put
$$
                s_i=b_i-v_3(y_{b_i}-x_{b_i}).
$$
All differences are nonzero by distinctness. For $b_i\le t<f_i$
the common letters imply
$$
                     v_3(y_t-x_t)=t-s_i .                     \tag{6}
$$
In fact one matching step multiplies the difference by 3 divided
by a power of 2. The numbers $s_i/d$ are bounded by (5). Pass to
limits $s_i/d\to \sigma_i\le B_i$.

The intervals $[\sigma_i,F_i]$ and all their integer translates cover
the line. Among indices with the same $\sigma_i$ modulo 1 keep only
one maximizing $F_i-\sigma_i$. Coverage is preserved since after an
integer translation each discarded interval is contained in a retained
one. Consequently
$$
                           \sum_i(F_i-\sigma_i)\ge1 .          \tag{7}
$$
For example, integrate the covering multiplicity over $[0,1)$.
The sum now runs only over the retained indices.

Choose $\tau_i\in(B_i,F_i)$ sufficiently close to $F_i$ that
$$
                 G=\alpha\sum_i(\tau_i-\sigma_i)>\kappa+2\beta.  \tag{8}
$$
This is possible by (7) since $\kappa+2\beta<\alpha$.
Avoid the finitely many residues
$\sigma_j\bmod1$ in choosing the $\tau_i$. The $\tau_i$ are
distinct in $(0,1)$, so **all** the $\tau_i,\sigma_i$ are now
pairwise distinct modulo 1. Set $t_i=\lfloor d\tau_i\rfloor$.
These are interior to their matching runs for all sufficiently
large $d$. Number the surviving indices $1,\ldots,m$ in increasing
order of $t_i$. To avoid any assumption about divisibility of the
initial input by 3, note that $t_i\ge1$ and every positive-time
input is prime to 3 by the recurrence.

## 4. A finite set of powers of two

Use the ordered list of times
$$
         (T_1,\ldots,T_{2m})=(t_1,\ldots,t_m,\ d+t_1,\ldots,d+t_m).
$$
For $j\ge2$ let
$A_j=P_{T_j}-P_{T_{j-1}}$. The $A_j$ are integer sequences of size
$O(d)$. We will need many exponents $u$ for which a predecessor
with exponent near $u-A_j$ is available.

Pass to a subsequence on which **every** integral linear combination
of the $A_j$ is either eventually constant or tends to infinity in
absolute value. This is a diagonal selection over countably many
combinations. For a single integer sequence either one value occurs
infinitely often, or every bounded range is visited only finitely
often. The subgroup generated by the $A_j$ modulo eventually constant
sequences is finitely generated and torsion-free, hence free abelian.
Lift a basis to integer combinations $b_1,\ldots,b_l$ of the $A_j$
and write, on a common tail,
$$
          A_j=c_j+\mathbf a_j\cdot\mathbf b,
          \qquad c_j\in\mathbb Z,\quad \mathbf a_j\in\mathbb Z^l.  \tag{9}
$$
The $c_j$ and $\mathbf a_j$ are fixed. Each basis sequence is $O(d)$
and every nonzero integral combination of them tends to infinity in
absolute value.

For a large fixed integer $M$ put
$$
    \mathcal B=\{-M,\ldots,M\}^l,\qquad
    u_{\mathbf v}= M\sum_{\nu=1}^l|b_\nu|+\mathbf v\cdot\mathbf b
          \qquad(\mathbf v\in\mathcal B).
$$
For $l=0$ take one index and exponent 0. These nonnegative exponents
are $O_M(d)$ and pairwise differences tend to infinity in absolute
value. For each $j\ge2$, the proportion of $\mathbf v$ for which
$\mathbf v-\mathbf a_j\notin\mathcal B$ tends to zero as $M$ grows.
The fixed constants in (9) will enter the real linear forms.

## 5. One vector for the two segments

For a large fixed integer $K$ and each $1\le k\le K$,
$\mathbf v\in\mathcal B$, $1\le i\le m$, take both coordinates
$$
 \begin{aligned}
      X_{k,\mathbf v,i}&=3^{kd-t_i}2^{u_{\mathbf v}}x_{t_i},\\
      Y_{k,\mathbf v,i}&=3^{kd-t_i}2^{u_{\mathbf v}}y_{t_i}.
 \end{aligned}                                                 \tag{10}
$$
Their vector $W$ has positive integer entries and
$\|W\|_\infty\le2^{C d}$ for a fixed $C$ once $K,M$ are fixed.
In the time order of §4 write $W_{k,\mathbf v,j}$ for the coordinate
in (10) corresponding to time $T_j$. Put $r_j=0$ on the first
segment and $r_j=1$ on the second. In this notation
$$
             W_{k,\mathbf v,j}
               =3^{(k+r_j)d-T_j}2^{u_{\mathbf v}}x_{T_j}.
$$

**At 2** use the coordinate forms.

**At 3** use $X,Y-X$ for each of the pairs (10). By (6) the
extra factor relative to the coordinate forms is $3^{-(t_i-s_i)}$,
since $3\nmid y_{t_i}$.

**At infinity** use the coordinate form for $j=1$. For each $j\ge2$
put $k'=k+r_j-r_{j-1}$ and $\mathbf v'=\mathbf v-\mathbf a_j$.
Whenever $k',\mathbf v'$ lie in the specified ranges, use
$$
              W_{k,\mathbf v,j}-2^{-c_j}W_{k',\mathbf v',j-1}.
                                                               \tag{11}
$$
If either index is outside the ranges, retain the coordinate form.
The shift in $k$ is needed only in passing from $t_m$ to $d+t_1$.
All the forms are fixed and rational. At infinity the system is
triangular in time order with diagonal 1. At 2 and 3 independence
is immediate.

By (9), (11) divided by $W_{k,\mathbf v,j}$ equals
$$
 1-\frac{3^{T_j-T_{j-1}} x_{T_{j-1}}}{2^{A_j}x_{T_j}}
     =1-\prod_{a=T_{j-1}}^{T_j-1}
                   \left(1+\frac1{3x_a}\right)^{-1}
     \le 2d\cdot 2^{-m_j},
 \qquad m_j=\min_{T_{j-1}\le a<T_j}H_a .                     \tag{12}
$$
It is strictly positive. The inequality follows by summing
$1/(3x_a)$. By (5), starting at a position realizing $m_j$,
$$
               H_{T_j}-m_j\le\beta(T_j-T_{j-1})+O(\log d).  \tag{13}
$$

To evaluate the product $\Pi$ in (3), start with coordinate forms
at all three places. The factors of 2 and 3 cancel exactly, leaving
$x_{T_j}$ per coordinate, since $x_{T_j}$ is prime to 6.
For a fixed $k,\mathbf v$ with every predecessor available, (12)
and (13) bound the base-two log of this product after the real
replacements, before the extra gains at 3, by
$$
 \begin{aligned}
 H_{T_1}+\sum_{j=2}^{2m}(H_{T_j}-m_j+\log_2(2d))
           &\le H_0+\beta T_{2m}+O_m(\log d)\\
           &\le(\kappa+2\beta)d+o(d).
 \end{aligned}                                                 \tag{14}
$$
When some predecessor is unavailable, every applied replacement
still decreases the product by (12), so the crude bound
$\sum_j H_{T_j}\le 4m d$ holds for large $d$.

The fraction $b$ of the indices $(k,\mathbf v)$ with at least one
unavailable predecessor is at most
$$
        \frac1K+\sum_{j=2}^{2m}
            \frac{\#\{\mathbf v\in\mathcal B:
                    \mathbf v-\mathbf a_j\notin\mathcal B\}}
                 {|\mathcal B|}.
$$
Choose $K,M$ once and for all so that $4m b<(G-\kappa-2\beta)/2$.
Every index, including each boundary index, receives the full
gain at 3. Hence
$$
 \frac{\log_2\Pi}{dK|\mathcal B|}
       \le \kappa+2\beta+4m b-\alpha\sum_i(t_i-s_i)/d+o(1)
       =\kappa+2\beta+4m b-G+o(1)<-\frac{G-\kappa-2\beta}{3}  \tag{15}
$$
for all sufficiently large $d$. This proves (3) for some fixed
$\epsilon>0$ by the bound on $\|W\|_\infty$.

## 6. No fixed hyperplane contains infinitely many of the vectors

The Subspace Theorem now gives a fixed nonzero integer linear
relation along an infinite subsequence. Group it by $k,i$ and write
$y_{t_i}=x_{t_i}+(y_{t_i}-x_{t_i})$. The resulting relation is
$$
 \sum_{k,i}3^{kd-t_i}
     \big(U_{k,i}x_{t_i}+V_{k,i}(y_{t_i}-x_{t_i})\big)=0,    \tag{16}
$$
where $U_{k,i},V_{k,i}$ are fixed integer linear combinations of the
powers $2^{u_{\mathbf v}}$. At least one of their coefficient lists
is nonzero, since the change of variables is invertible. Discard the
identically zero lists. Every remaining combination is eventually
nonzero with 3-adic valuation $o(d)$ by (4).

The individual nonzero summands in (16), after splitting the two
terms inside the parentheses, have 3-adic valuations
$$
          kd-t_i+o(d)\quad\text{or}\quad kd-s_i+o(d),
$$
respectively, by (6). After dividing by $d$ their limits are
$k-\tau_i$ and $k-\sigma_i$. These are all distinct by §3, including
across different levels $k$. Thus there is a unique summand of least
3-adic valuation for large $d$. Its sum with the others cannot be
zero. This contradiction proves (1) and hence the theorem.

## Consequences and sources

For a fixed positive starting value on a trajectory with distinct odd
inputs, the number of differences between its first $d$ exponents and
the next $d$ tends to infinity. More generally, the same conclusion
holds at moving starting values of subexponential size in $d$.
No assumption of eventual convergence is used.

* H. P. Schlickewei, *Die p-adische Verallgemeinerung des Satzes
  von Thue-Siegel-Roth-Schmidt*, J. Reine Angew. Math. **288**
  (1976), 86–105. We use the rational formulation in Y. Bilu,
  [*The many faces of the Subspace Theorem*, Theorem 2.3, p. 4](https://arxiv.org/pdf/0907.2098#page=4).
  This published theorem is applied twice, in (4) and (15).
* [Two logarithms with a uniform constant](approximations.md)
  supplies the polynomial upper bound for the cycle minimum. Only
  $\log m=o(q)$ is needed in the application to cycles.
* The [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-finite-exceptions.md)
  asks the fixed-distance finiteness question. See also its
  [local relations for a half-turn](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-six-mismatch-local-law/README.md).
  These are AI-assisted research notes. The construction here uses
  adjacent segments, covering by 3-adic orders, and a finite family
  of shifted powers in one application of the Subspace Theorem.
* The [short-lag bounds](odd-lag-growth.md) give an effective rate
  when the lag is small compared with the period. The proof here
  treats arbitrary lags and is ineffective. This manuscript awaits
  independent review and formal verification.
