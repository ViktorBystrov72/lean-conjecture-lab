# An effective lower bound for rotation distance in terms of the order

Write a primitive positive integer Collatz cycle on the odd inputs
as
$$
           2^{e_i}X_{i+1}=3X_i+1,\qquad e_i\ge1,\qquad i\bmod q ,
$$
where $q>1$ is its least odd period. For a shift $0<h<q$ put
$$
        S=\#\{i\bmod q:e_{i+h}\ne e_i\},\qquad
        R=\frac{q}{\gcd(q,h)} .
$$
Thus $R$ is the order of this particular rotation. Throughout this
note $\log$ means $\log_2$, and $\ln$ is the natural logarithm.

**Theorem.** For every such cycle and shift, set
$$
      r=S+1,\qquad N=2^{20}r,\qquad
      D=2^{256N}(2r+1)^{\lfloor S/2\rfloor}.
$$
Then
$$
                    \log R\le 4(S+16)(D+1).                   \tag{1}
$$
Consequently, uniformly for $R\to\infty$,
$$
                  S\ge (2-o(1))\,
                   \frac{\log\log R}{\log\log\log R}.          \tag{2}
$$
In particular for any fixed $\eta>0$, all rotations of order at
least $q^\eta$ satisfy (2) with $q$ in place of $R$ as $q\to\infty$.
The estimate is effective even when both $h$ and $q-h$ are large.
The constants in (1) are large. The result gives no growing
effective estimate at a fixed order such as two.

This proof uses the interval theorem of Evertse and Ferretti.
The scale count is made separately for each cycle and shift,
using the same numeric upper bound in every case. This distinction
allows the forms to use the actual letters of that cycle.

## 1. The Euclidean algorithm keeps the original differences

Start at the minimum odd input $X_0$ and set $M=\log X_0$.
If $p$ is the total exponent in a lap, the step equations and the
[uniform estimate on two logarithms](approximations.md) give
$$
 p\le2q,\qquad \frac1{16p^{15}}\le p\ln2-q\ln3\le q/(3X_0),
                           \qquad M\le18+16\log q .
$$
For $a+b\le q$ with positive integer $a,b$, compare letters at
distance $a$ along the first $b$ positions. Write
$$
                  M(a,b)=\#\{0\le i<b:e_{i+a}\ne e_i\}.
$$
The sum $M(a,b)+M(b,a)$ is initially $S$ for $(a,b)=(h,q-h)$.
For $b>a$ we have
$$
             M(a,b-a)+M(b-a,a)\le M(a,b)+M(b,a).               \tag{3}
$$
In the second term on the left compare $e_i$ to $e_{i+b-a}$
through $e_{i+b}$, $0\le i<a$. This uses $M(b,a)$ and the
last $a$ comparisons of $M(a,b)$. Its first $b-a$ comparisons
account for the other term on the left. Swapping $a,b$ leaves
the sum unchanged.

Two observations will control the coefficients of the forms.

1. Every comparison in either direction connects two indices in
   the same original orbit of addition by $h$ modulo $q$.
   This holds first for $h,q-h$ and is preserved by the
   concatenations in (3). On a nonconstant orbit the number of
   different letter values is at most the number of changes along
   that cyclic orbit. Hence the set $\mathcal A$ of all letters
   on all nonconstant orbits has at most $S$ elements. The two
   letters of **every unequal comparison** at every stage belong
   to this one set.
2. Label the $S$ original mismatches by their signed differences
   $\Delta_j=e_{i+h}-e_i$, keeping separate labels for repeated
   values. All the differences in the two current lists can be
   written as signed sums of disjoint subsets of these labels.
   Indeed this holds initially by reversing one list, and (3)
   uses each old comparison exactly once, either alone or in a
   concatenation of two comparisons. Retaining the formal labels
   even at zero sums causes no difficulty.

Keep the initial shorter length and the successive positive
remainders in the division algorithm, down to $g=\gcd(q,h)$.
These are exactly the distinct shorter lengths in the sorted
subtractive algorithm. For each such length $n$ use the **last**
sorted pair $(n,b)$ with that shorter length. If $n>g$ it has
$b=n+c$, where $c$ is the next length in the list, $0<c<n$.
For $n=g$ the last pair is $(g,g)$.

Call $n$ balanced when $b\le5n/3$. If $n$ is unbalanced then
$c>2n/3$ and the next length $c$ is balanced. Indeed the next
pair is $(c,n)$ with $n<3c/2$. Thus every unbalanced length
is followed by a balanced length in the same or the preceding
dyadic interval.

For a balanced $n$, one of the lists counted by $M(n,b)$ and
$M(b,n)$ uses at most $\lfloor S/2\rfloor$ original labels,
by disjointness. Use that list, restricted to its first $n$
comparisons. Its lag $d$ is $n$ or $b$, so
$$
            n\le d\le5n/3,\qquad d+n\le q .
$$
Given $1\le t_1<\cdots<t_m<n$, let $P_t=\sum_{i=0}^{t-1}e_i$ and
$$
       d_i=P_{d+t_i}-P_d-P_{t_i}
           =\sum_{j<t_i}(e_{d+j}-e_j) \qquad(1\le i\le m).
                                                               \tag{4}
$$
For fixed $m$, over the balanced lengths and all choices of
times, the number of possible vectors $(d_1,\ldots,d_m)$ is at
most $2^S(2m+1)^{\lfloor S/2\rfloor}$. First specify the subset
of labels in the chosen list. For each of those labels one need
only specify that it is absent from the prefixes or give its sign
and the first prefix in which it occurs. This controls the orders
of the induced mismatches without choosing their positions.

## 2. Removing lengths close to the exceptional letters

Put
$$
                 \omega=1/(2^{24}r^2)\ge1/N^2.
$$
We will bound by $D$ the number of distinct dyadic indices
$\lfloor\log n\rfloor$ of the balanced lengths satisfying $n\ge256M$.
Discard for now lengths with
$$
          n<2^{8N}
           \quad\text{or}\quad
          n\,2^{-8N}\le e\le5n\quad\text{for some }e\in\mathcal A .
                                                               \tag{5}
$$
This costs at most $8N+S(8N+4)$ dyadic indices, since for a fixed
$e$ the second range is $[e/5,2^{8N}e]$. Call the remaining lengths
regular.

Write $H_i=\log X_i$, $\alpha=\log 3<1.585$, $\beta=\alpha-1$.
For $0\le i<j\le n+d$,
$$
 H_j-H_i=\alpha(j-i)-P_j+P_i+
             \sum_{k=i}^{j-1}\log(1+1/(3X_k))
                \le\beta(j-i)+4\log(n+1).                    \tag{6}
$$
The correction bound follows by comparing the distinct positive
inputs to $1,\ldots,n+d$. Thus $H_i\le2n$ and $P_i\le5n$ for a
regular length. In particular all letters in the first $n+d$
positions are at most $5n$. From (5), each letter at an unequal
comparison in (4) is below $n2^{-8N}$. Consequently
$$
                       |d_i|\le S n2^{-8N}\le n2^{-7N}.        \tag{7}
$$
No restriction on the size of a common letter beyond $P_{n+d}\le5n$
is needed.

## 3. Matching intervals and the linear forms

We recall the selection argument from
[adjacent comparisons](adjacent-scales.md), §1. The matching letters
form at most $r$ maximal nonempty runs $[a_i,f_i)$ in $[0,n)$.
Remove the runs shorter than $32r\omega n$. The total length
omitted, including mismatches, is at most $33r^2\omega n$.
For each remaining run define
$$
 \sigma_i=a_i-v_3(X_{d+a_i}-X_{a_i}),\qquad
         v_3(X_{d+t}-X_t)=t-\sigma_i\quad(a_i\le t<f_i).       \tag{8}
$$
Equal exponents multiply the difference by 3 divided by a power
of two. All differences are nonzero by primitivity.

On the circle of circumference $d$, join starts $\sigma_i$ at
circular distance at most $\omega n$. In each connected component
keep one run maximizing $f_i-\sigma_i$. Since $n\le d$, before
this choice the projections of $[\sigma_i,f_i)$ cover at least
$(1-33r^2\omega)n$.
Each component lies in the chosen projected interval enlarged by
$r\omega n$ at each end, since its starts lie within $r\omega n$
of the chosen start and its lengths are no greater. Thus the loss
of coverage is at most $2r^2\omega n$. Pick an integer $t_i$ in the
last $\lfloor16r\omega n\rfloor$ positions of each retained run,
avoiding circular distances below $\omega n$ from zero, all the
retained $\sigma_j$ and all earlier choices. At most $2r$ forbidden
arcs exclude at most $2r(2\omega n+2)$ integers, so this is possible.
Renumber so $t_1<\cdots<t_m$, where $1\le m\le r$.
Then all $2m$ numbers $t_i,\sigma_i$ are mutually separated modulo
$d$ by at least $\omega n$ and
$$
                   \sum_i(t_i-\sigma_i)\ge(1-51r^2\omega)n .
$$
This follows by subtracting the unused tails from the coverage.
For the product estimate choose real numbers
$$
         0\le w_i\le t_i-\sigma_i,\qquad
         \sum_i w_i=(1-51r^2\omega)n .                         \tag{9}
$$
Truncating the gains this way will bound the variation of the
weights at 3.

Put $K=256$. For $2\le k\le K+1$, $0\le j<K$, and the ordered
times $T=t_1,\ldots,t_m,d+t_1,\ldots,d+t_m$ use the integer entries
$$
                    W_{k,j,T}=3^{kd-T}2^{jP_d+P_T}X_T .
                                                               \tag{10}
$$
The dimension is $l=2K^2m\le N$. Take the following forms.

* At infinity, for fixed $k,j$ keep the first coordinate in time
  order and take each subsequent one minus the preceding one.
* At 2 keep all coordinates.
* At 3, for $2\le k\le K$, $0\le j\le K-2$ and each $i$, take
  $$
           W_{k+1,j,d+t_i}-2^{d_i} W_{k,j+1,t_i}              \tag{11}
  $$
  in place of its first term. Keep all other coordinates.

The powers of 3 align by $(k+1)d-(d+t_i)=kd-t_i$. The powers
of two align by (4), even for negative $d_i$. The form values are
nonzero by (8) and the strict increase of the scaled real entries.
Each determinant is $\pm1$ by triangularity. The systems are
completely determined by $m$ and (4), so on this fixed cycle and
shift there are at most $r2^S(2r+1)^{\lfloor S/2\rfloor}$ possibilities.

## 4. A bounded-variation list of weights

Use $|p|_p=1/p$. We give upper bounds $u_{iv}$ for the normalized
logs $n^{-1}\log|L_{iv}(W)|_v$ of the forms in §3. Here $i$ in
$u_{iv}$ is a coordinate index, running through the triples
$(k,j,T)$ in that order. At 2 take $-(jP_d+P_T)/n$. At 3 take
$-\alpha(kd-T)/n$, subtracting the additional $\alpha w_i/n$
at a coordinate replaced in (11), with $i$ now the corresponding
run. This is valid by (8), (9). All selected inputs are prime to
3 since $t_i\ge1$.

At infinity let $m_T=0$ for the first time, and for a subsequent
time $T$ with preceding time $T'$ let
$m_T=\min_{T'\le t<T}H_t$. Use
$$
              \frac{\alpha(kd-T)+jP_d+P_T+H_T
                             -m_T+\log(3n)}{n}.               \tag{12}
$$
Indeed the infinite-place difference divided by its current
coordinate is
$$
          1-\prod_{T'\le t<T}(1+1/(3X_t))^{-1}
                              \le 3n\,2^{-m_T}.
$$
At the first time (12) is simply an upper bound for the coordinate.
Summing (12) with the coordinate bounds at 2 and 3 leaves
$(H_T-m_T+\log(3n))/n$ before the extra gains. Use (6) starting
at the position of the minimum, or at time zero for the first
entry. Telescoping the lengths and then applying (9) gives
$$
 \begin{aligned}
 \frac{1}{K^2}\sum_{i,v}u_{iv}
 &\le 1/256+8\beta/3+12r\log(n+1)/n
       -\left(\frac{255}{256}\right)^2\alpha(1-51r^2\omega)\\
 &<-1/512 .
 \end{aligned}                                                 \tag{13}
$$
Here $(255/256)^2\alpha-8\beta/3>1/128$ using $\alpha<1.585$, and
$12r\log(n+1)/n+51\alpha r^2\omega<1/1024$.
In particular the sum in (13) before division is below $-1$.

All the $u_{iv}$ have absolute value at most $2^{12}$. More
importantly, in each of the three lists ordered as above their
total variation is at most $2^{30}$. In a fixed $k,j$ group,
$P_T/n$ increases by at most 5, and $T/n$ by at most 3.
The variation of $H_t/n$ along the entire segment is at most
$8\alpha/3+5+4\log(n+1)/n<10$ by (6) and the bound on $P_{n+d}$.
Consequently the sampled $H_T/n$ have variation at most 10, and
$m_T/n$ has variation at most 12 since its positive-time minima
can be sampled in order. The added list $w_i/n$ in a replaced
group has variation at most 2 including the change from the
first row, by nonnegativity and (9). Thus each group costs less
than 48 in variation, and there are $K^2=2^{16}$ groups with jumps
of at most $2^{13}$ between them.

Round the bounds up to multiples $l_{iv}$ of $1/(8N)$. Their sum
is at most $-1/2$. The number of rounded lists for all three
places together is at most $2^{128N}$ for each system. In detail,
in units of the grid, encode each list by its first entry and
successive signed differences. The total absolute value for the
three lists is at most
$$
                 3(8N(2^{12}+2^{30})+N)\le 2^{35}N .
$$
There are at most $3N$ entries. Encoding signs and nonnegative
magnitudes, with zero padding, gives at most
$$
    2^{3N}\binom{2^{35}N+3N}{3N}\le2^{128N}
$$
choices by $\binom{t}{k}\le(3t/k)^k$.

## 5. The first application of the interval theorem

We use [Evertse and Ferretti, Theorem 2.3, pp. 519–522](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=7)
over $\mathbb Q$. At all other places take coordinate forms
and weights zero. Set
$$
 \bar l_v=l^{-1}\sum_i l_{iv},\qquad
 c_{iv}=(l_{iv}-\bar l_v)/65536,\quad Q=2^{65536n},\qquad
 \delta=1/(2^{17}N),\quad R_{\mathcal L}=4N .
$$
The weights sum to zero at each place and the sum of their local
maxima is at most $3(2^{13}+1)/65536<1$. By integrality elsewhere the
twisted height satisfies
$$
 \prod_v\max_i\big(|L_{iv}(W)|_v Q^{-c_{iv}}\big)
                  \le 2^{n\sum_v\bar l_v}
                  \le 2^{-n/(2N)}=Q^{-\delta}.
$$
There are at most $4N$ distinct forms, with
$\Delta_{\mathcal L}=1$. If $A=\max_i|d_i|$, determinant expansion
at infinity and the ultrametric bound at 2 give
$\mathcal H_{\mathcal L}\le N!2^{2NA}$. By (7) and $n\ge2^{8N}$,
$$
       Q\ge\max(\mathcal H_{\mathcal L}^{1/R_{\mathcal L}},l^{1/\delta}).
$$
This is a pointwise verification even though the systems are
counted across all the regular lengths.

For a fixed system and rounded list, the cited theorem gives a
proper rational subspace $T$. For points outside $T$ all the
parameters $Q$ lie in at most
$$
       \left\lceil10^5\,4^l l^{10}\delta^{-2}
              \ln(3\delta^{-1}R_{\mathcal L})\right\rceil
                                                               \tag{14}
$$
intervals $[Q_j,Q_j^{\,\Omega})$ with
$\Omega=\delta^{-1}\ln(3R_{\mathcal L})$. For $N\ge2^{20}$ the
count is at most $2^{4N}$ and $\Omega<2^N$. Each interval accounts
for at most $2+\log\Omega\le2^N$ dyadic indices of $n$, since
$\log Q=65536n$. Including the counts of systems and weights shows
that at most
$$
                         2^{136N}(2r+1)^{\lfloor S/2\rfloor}                     \tag{15}
$$
indices arise outside the respective $T$.

## 6. Points in the distinguished subspace

By [Proposition 17.5, p. 579](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=67)
of the same article and its description of $T$ on p. 522,
$$
                  H_2(T)\le B=(\sqrt N\,2^{2A})^{4^N}.
$$
Indeed each form has Euclidean height at most $\sqrt N\,2^{2A}$
after clearing powers of two. Thus $T$ satisfies a nonzero
integer equation with coefficients of absolute value at most
$B$. One obtains such an equation by expanding a maximal minor
of a basis augmented by the candidate vector. The primitive
Plücker coordinates of the basis have Euclidean norm $H_2(T)$
by §6 of the article. For $T=0$ a coordinate equation suffices.
From (7) and $n\ge2^{8N}$,
$$
                    \log B\le n\,2^{-4N}.                    \tag{16}
$$

If $W\in T$, group the equation by $i$ and by the level $k$ of
the first row, including the second row at $k+1$. Write
$X_{d+t_i}=X_{t_i}+(X_{d+t_i}-X_{t_i})$. This gives
$$
   \sum_{k=1}^{K+1}\sum_i
     3^{kd-t_i}2^{P_{t_i}+\min(0,d_i)}
        \left(U_{k,i}X_{t_i}+V_{k,i}(X_{d+t_i}-X_{t_i})\right)=0 .
                                                               \tag{17}
$$
The first row is absent for $k=1$ and the second for $k=K+1$.
The extracted exponent of 2 is nonnegative by (4). The
coefficients $U_{k,i},V_{k,i}$ are sums of at most $K+1$ terms
$$
     b_j 2^{jP_d},\qquad 0\le j\le K,\qquad
     0<|b_j|\le 2B\,2^A,\qquad \log|b_j|\le n\,2^{-3N},         \tag{18}
$$
after combining like powers and omitting zero coefficients.
Indeed the first row gives powers indexed by $j=0,\ldots,K-1$
with the extra coefficient $2^{-\min(0,d_i)}$, the second gives
$j=1,\ldots,K$ with extra coefficient $2^{\max(0,d_i)}$.
At least one list survives. A nonzero second-row coefficient
survives in a $V_{k,i}$, and if none exists a first-row coefficient
survives in a $U_{k,i}$. Every nonempty subsum of a list is
nonzero by its unique least 2-adic order, since $P_d\ge n$.

After splitting the parentheses in (17) the base 3-adic orders
are $kd-t_i$ and $kd-\sigma_i$ by (8). They are separated by at
least $\omega n$ across all levels. For the same residue, distinct
levels differ by at least $d\ge n$, and otherwise we have the circular
separation of §3. The actual orders add the 3-adic valuations of
the nonzero lists. Thus cancellation requires some list (18)
satisfying
$$
                 v_3\left(\sum_j b_j2^{jP_d}\right)\ge\omega n/2 .
                                                               \tag{19}
$$
Otherwise the least order would be unique. One term cannot give
(19) by (18).

### A second interval count in dimension at most 257

Take the integer vector of the nonzero terms in (18) for a list
satisfying (19), in increasing $j$ order. Use coordinate forms at
infinity and 2, and at 3 replace the first coordinate by the sum
of all coordinates. There are no zero form values. Since
$P_d\le5n$, all normalized logarithms of the absolute values are
bounded in magnitude by 2048, by the ordinary size bound and
integrality. The product of form values is at most
$$
            2^{258n\,2^{-3N}}3^{-\omega n/2}
                                \le2^{-n/(2N^2)} .             \tag{20}
$$
For this, the coordinate product is at most $\prod_j|b_j|$,
and the replacement at 3 costs at most the absolute value of the
first coefficient times $3^{-\omega n/2}$. Use $\omega\ge1/N^2$
for the last inequality.

Round the normalized logarithms up to multiples of $1/(4096N^2)$.
The sum is then at most $-1/(4N^2)$ by (20), since there are
at most 771 entries. Use the construction of §5 with the same
$Q,R_{\mathcal L}$ and with $\delta=1/(2^{27}N^2)$. The weights
still satisfy the required conditions, and the twisted height
is at most $2^{-n/(1028N^2)}\le Q^{-\delta}$. The forms are
integral and $l\le257$, so the size threshold is satisfied.
By [Lemma 15.3, p. 567](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55)
the distinguished space requires a nonempty zero subsum,
impossible by (18). The coefficients $b_j$ occur in the point,
so there is only one system per dimension.

Including the at most $257(2^{25}N^2)^{771}$ rounded lists over
all dimensions, formula (14) with the new $\delta$ and the
factor $2+\log\Omega$ gives fewer than $2^{8N}$ indices. For
example each of the list count, the interval count and the
factor $2+\log\Omega$ is less than $2^{2N}$ for $N\ge2^{20}$.

Adding (5), (15) and this last count proves that the number of
distinct dyadic indices of balanced Euclidean lengths $n\ge256M$ is at most
$$
        8N+S(8N+4)+2^{136N}(2r+1)^{\lfloor S/2\rfloor}+2^{8N}
                                      \le D .                 \tag{21}
$$

## 7. From indices to order

For a sorted pair $a\le b$ in (3), compare the first $b$ inputs
at lag $a$. Cutting after each mismatch gives at most $S+1$
pieces. On a piece of length $l$ starting at offset $v$, affine
expansion shows that $2^l$ divides $X_{a+v}-X_v$. In fact the
letters before the last agree, so the additive terms coincide
and both final powers of two are divisible by $2^l$. The
difference is nonzero by distinctness. Since an odd step
multiplies a positive input by at most 2, $l\le M+a+v$.
Iteration from $v=0$ yields $b\le2^{S+1}(a+M)$.

Each two consecutive different lengths in the Euclidean list
of §1 occur together in a sorted pair. Thus the ratio of the
larger plus $M$ to the smaller plus $M$ is at most $2^{S+2}$.
This bound also applies from $q+M$ to the initial shorter length
plus $M$. Within one dyadic index the ratio is at most 2.
There are at most $2D+1$ indices at or above the cutoff $256M$.
Indeed the balanced lengths use at most $D$ by (21). Each
unbalanced length is followed by a balanced one in the same or
the preceding dyadic interval. At most one such step crosses
the cutoff. After the last such group the list either ends at $g$
or its next entry is below $256M$. Including the possibility
of no such groups gives
$$
               q\le 2^{(S+3)(2D+2)}(g+257M).
$$
Now $M/g\le34+16\log R$ since $q=gR$ and $\log g\le g$.
For $z=\log R\ge1$ this gives
$$
             z\le (S+3)(2D+2)+14+\log z .
$$
Using $\log z\le z/2+1$ proves (1). In particular
$\log\log R\le (S/2)\log S+O(S+1)$. If $S\ge\log\log R$ there is
nothing more to show. Otherwise $\log S\le\log\log\log R$ for
positive $S$, giving (2). The case $S=0$ is already bounded
by (1).

## Sources and scope

* J.-H. Evertse and R. G. Ferretti,
  [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4),
  Annals of Mathematics **177** (2013), 513–590. The proof uses
  Theorem 2.3, Lemma 15.3 and Proposition 17.5 with the published
  normalization.
* [Two logarithms with a uniform constant](approximations.md) and
  its [Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean)
  supply the minimum bound. No range of verified starting values
  is assumed.
* [Adjacent comparisons](adjacent-scales.md) gives a scale count
  uniform in all cycles. Here the letter values are fixed during
  the count, the original labels survive induction, and the
  second interval estimate uses dimension at most 257.
* The [rotation-distance problem](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md)
  in the AI-assisted Armstrong notebook asks for effective growth
  in the period even at bounded order. The bound here is effective
  in the order. The [two-row finiteness theorem](two-row-finiteness.md)
  treats bounded orders qualitatively. This is a paper proof
  awaiting independent review and formal verification.
