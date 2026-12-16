# Shift orders and counts of period scales for Collatz exponent words

Let $2^{e_i}X_{i+1}=3X_i+1$, $e_i\ge1$, describe a primitive positive integer cycle on $q>1$ distinct odd inputs. For a shift $0<h<q$ put
$$
  s_e(h)=\#\{i\bmod q:e_i\ne e_{i+h}\},\qquad
     g=\gcd(q,h),\qquad R=q/g .
$$
Use binary logarithms unless marked $\ln$, and write
$$
   \gamma=\log 3,\qquad \rho=\gamma-1,\qquad
   \theta_*=9-24\rho/\gamma,\qquad
                     \kappa=1-(2-\gamma)\theta_*/2 .
$$
In particular $0<\theta_*<1$ and $\kappa<39/40$ by $3/2<\gamma<317/200$.

**Theorem.** The following bounds hold with effective absolute constants for integers $S\ge2$.

1. For every individual cycle and shift with $s_e(h)\le S$,
   $$
                          \log R\ll S^9\log(2S).                 \tag{1}
   $$
   In particular $s_e(h)\gg(\log R/\log\log R)^{1/9}$ as $R\to\infty$.
2. Across all such cycles and all such shifts the number of distinct indices $\lfloor\log q\rfloor$ is at most
   $$
                              2^{6\kappa S+O(\log(2S))}.         \tag{2}
   $$
   Thus outside a set of period indices of density zero,
   $$
                       \min_{0<h<q}s_e(h)\ge
                         (1/(6\kappa)-o(1))\log\log q.           \tag{3}
   $$
   For any fixed $0<c<1/(6\kappa)$ the failures of the bound with $c$ in (3) cost at most $J^{6\kappa c+o(1)}$ indices through $J$.

The order in (1) can be small, for instance at a half-turn. The count in (2) includes these shifts but does not bound the greatest exceptional index. The argument uses [the polynomial interval theorem](polynomial-intervals.md), [the telescoping comparison](moving-rotation-order.md) and [the separated powers of two](rotation-scales.md#3-many-separated-shifts-with-weighted-overlap). These are research manuscripts pending independent review. The external arithmetic inputs are published results and the [uniform two-logarithm bound](approximations.md).

Write $P(n,\lambda)$ for (2) of the polynomial interval theorem, so $P(n,\lambda)\ll n^6\lambda^{-2}\log(2n/\lambda)$. Its count holds simultaneously for all dimensions between two and $n$, all systems of rational forms, and all choices of real weights centered at each place with sum of the three ranges at most one. Its threshold is $\ln Q\ge 2^{P(n,\lambda)}H$ with $H$ the logarithmic coefficient parameter including one. We check exclusion from the individual distinguished space $T$ of [Evertse and Ferretti, (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10) in each application.

## 1. Approximating every window size by a Euclidean comparison

Begin at the minimum and write $H_j=\log X_j$, $M=H_0$. The lap has total exponent $p\le2q$, since $3X_j+1\le4X_j$. By the two-logarithm bound and the cycle product,
$$
      1/(16p^{15})\le p\ln2-q\ln3\le q/(3X_0),
                    \qquad M\le18+16\log q.                    \tag{4}
$$
All comparisons will start from this same minimum. Let $\mathcal A$ be the set of all letter values on nonconstant orbits of addition by $h$ on $\mathbb Z/q\mathbb Z$. Each nonconstant cyclic orbit has at least as many changes as distinct letters, so $|\mathcal A|\le S$.

Begin the Euclidean algorithm at the sorted pair $n\le b_0$ of $h,q-h$. At a pair $n\le b$ the two comparisons are
$$
     e_j,\ e_{n+j}\quad(0\le j<b),\qquad
     e_j,\ e_{b+j}\quad(0\le j<n).
$$
Together they have at most $S$ mismatches. This holds initially by rotation invariance. To see that it persists, write $b=an+c$, $0<c<n$. At the next pair $(c,n)$ the short list is the first $c$ entries of the old long list. To compare $e_j,e_{j+c}$ for $j<n$, go through $e_{j+b}$ by the old short list and descend by $a$ steps of length $n$. The remaining old long-list comparisons are thereby used exactly once. A disagreement at the end of any such chain requires one on the chain. All offsets are multiples of $g$, so both letters in any mismatch are in $\mathcal A$.

For every integer $2g\le L\le b_0$ there exists a pair whose **long comparison can be truncated** to length $b'$ with
$$
        2L/3\le b'\le2L,\qquad n\le2b'/3,\qquad n+b'\le q.       \tag{5}
$$
Take the last pair with larger entry $b\ge L$. Its smaller entry $n$ is less than $L$, including at the last division where $n=g$. If $n\le2L/3$ take $b'=L$. Otherwise, if $b\ge3n/2$ use $b'=\lceil3n/2\rceil$. In the remaining case $n<b<3n/2$, so the next pair $(b-n,n)$ itself works, using its full long comparison. Here $n=b$ could hold only at the final scale $g$, already excluded. This proves (5). It covers large jumps of the Euclidean algorithm without an additional factor for their sizes.

## 2. Regular comparisons

Suppress the prime in $b'$. Use
$$
    D_*=S+1,\qquad \lambda=1/(4096D_*),\qquad
                         P_*=P(D_*,\lambda).
$$
Call a comparison satisfying (5) regular if
$$
  b\ge2^{20}(M+1),\qquad b\ge2^{3P_*},\qquad
                 \mathcal A\cap[b\,2^{-3P_*},5b]=\varnothing .  \tag{6}
$$
We show that across **all** regular comparisons, cycles and shifts there are at most $2P_*$ indices $\lfloor\log b\rfloor$.

Let $Y_j=X_{n+j}$, $q_j=\sum_{i<j}e_i$, $p_j=q_{n+j}-q_n$, and $\delta_j=p_j-q_j$ for $0\le j\le b$. By distinctness of the inputs up to $n+b-1$,
$$
    H_j+q_j-j=M+\rho j+\sum_{i<j}\log(1+1/(3X_i)),
       \qquad 0\le\sum_{i<j}\log(1+1/(3X_i))\le2\sqrt b         \tag{7}
$$
for $j\le n+b$. Indeed the harmonic sum gives $(1+\ln(2b))/(3\ln2)$. Thus $q_{n+b}\le5b$, and both letters in any mismatch are smaller than $b\,2^{-3P_*}$ by (6). It follows that
$$
                     A=\max_{j\le b}|\delta_j|\le S b\,2^{-3P_*}.
$$

For $0\le u\le b$ the affine recurrences give
$$
  3^{b-u}2^{p_u}(Y_u-X_u)
    =3^b(Y_0-X_0)+\sum_{j=1}^u
             (2^{\delta_{j-1}}-2^{\delta_j})\,2^{q_j}3^{b-j}X_j . \tag{8}
$$
Indeed subtract the step for $X$ multiplied by $2^{\delta_{j-1}}$ from the corresponding scaled step for $Y$, then adjust to $2^{\delta_j}$. Every prefix in (8) is nonzero since $0<n<q$.

Take an integer vector $Z$ with first coordinate $3^b(Y_0-X_0)$ at time zero and one ordinary coordinate $2^{q_j}3^{b-j}X_j$ at each $j$ with $e_{j-1}\ne e_{n+j-1}$. Write $\mathcal S$ for the right side of (8) at $u=b$ as a form in the coordinates. Each coefficient has denominator dividing $2^A$ and absolute value at most $2^{A+1}$. Its system at 2 below has coefficient parameter $H\le1+(2A+1)\ln2$, as all other matrices have entries $0,\pm1$.

For an index at time $j$ write $R_j=\gamma(b-j)$. Use the following systems and raw upper bounds on binary logarithms of absolute values.

* At 3 use the coordinates with bounds $-R_j$.
* At 2 use the coordinates with bounds $-q_j$, replacing the first by $\mathcal S$ with bound $-p_b$.
* At infinity take each ordinary coordinate minus its next ordinary successor if present, keeping the last ordinary coordinate and the first coordinate. Use bounds $R_j+q_j+a_j$.

Here $a_0=H_n+2\sqrt b$. On an ordinary edge $j<j'$ take $a_j=(q_{j'}-j')-(q_j-j)$, and at the last ordinary coordinate take $a_j=H_j$. Indeed
$$
  0<2^{q_{j'}-q_j}3^{j-j'}X_{j'}-X_j
     =\sum_{i=j}^{j'-1}2^{q_i-q_j}3^{j-i-1}
                                    <2^{(q_{j'}-j')-(q_j-j)}
$$
by monotonicity of $q_i-i$ and the geometric series. All costs are nonnegative. Summing over the ordinary coordinates and applying (7) gives at most $M+\rho b+2\sqrt b$. The bound also holds with no ordinary coordinates. The total raw bound therefore satisfies
$$
  P_{\rm raw}=\sum_j a_j-p_b
          \le2M+\rho(n+b)-b+6\sqrt b\le -b/64 .                  \tag{9}
$$
For the last inequality use $n\le 2b/3$, $\rho<117/200$ and (6). In particular the number $d$ of coordinates is at least two, since otherwise (8) gives $p_b\le H_n$. Also $d\le D_*$. The sum of the ranges is less than $64b$ by (6)–(7). Center each list at its mean and divide by $64b$. With $Q=2^{64b}$ the twisted height satisfies
$$
       H_Q(Z)\le2^{P_{\rm raw}/d}\le Q^{-\lambda},\qquad
                         \ln Q\ge2^{P_*}H .                     \tag{10}
$$
The threshold follows from (6), the estimate of $A$, and $S+1\le2^{P_*}$.

### 2.1. Checking the exceptional subspace

For completeness let $V$ be any proper rational subspace containing $Z$. Choose coordinate projections on $V$ greedily in order of decreasing time, with index set $I$. At infinity the forms of these indices are still a basis, since an ordinary successor was considered earlier. The sum of the $R_j$ on this basis is the minimum possible for the coordinate projections.

Represent $\mathcal S|_V$ in the chosen coordinate basis, and let $j_*$ be the earliest time with nonzero coefficient. If the first coordinate is selected, it is independent of all the others and its coefficient is one, so $j_*=0$. Thus replacing index $j_*$ by $\mathcal S$ gives an admissible basis at 2. The cost relative to the coordinates at 2 changes by $q_{j_*}-p_b$.

At 3 take a coordinate basis with maximum sum of the $R_j$. This sum exceeds the minimum by at least $\gamma j_*$. Indeed at a real cut $z\in[0,b]$ let $A_z,B_z$ be the spans of the projections of times $\le z$ and $>z$ on $V$. The two greedy orders give a difference of $\dim(A_z\cap B_z)$ in the number of selected times at most $z$. Integrating this difference with multiplier $\gamma$ gives the difference of basis sums. For $z<j_*$ the restriction of $\mathcal S$ belongs to $B_z$, so its prefix through $z$ belongs to both spans, and that prefix is nonzero on $Z$ by (8).

The raw sum on the three chosen bases is at most
$$
                \sum_{j\in I}a_j-p_b+q_{j_*}-\gamma j_* .
$$
When $j_*>0$ the omitted cost $a_0$ covers $q_{j_*}-\gamma j_*$ by (7) and $H_n\ge M$. At time zero the extra term vanishes. Hence this sum is at most $P_{\rm raw}$. After centering,
$$
             w(V)\le(1-\dim V/d)P_{\rm raw}/(64b)<0 .
$$
Since $w(T)\ge0$ by comparison with the zero space, $Z\notin T$. The polynomial interval theorem applied to (10) now gives the promised $2P_*$ indices of $b$, since $\ln Q=64b\ln 2$.


### 2.2. The order

For a single cycle and shift count all comparisons satisfying (5) and $b\ge2^{20}(M+1)$. Those with $b<2^{3P_*}$ cost at most $3P_*+1$ indices. For each $e\in\mathcal A$ the range $e/5\le b\le 2^{3P_*} e$ costs at most $3P_*+5$. Including the regular comparisons, the number is at most
$$
                    D=2P_*+(S+1)(3P_*+5).
$$
For every power of two $L$ from $2^{21}(g+M+1)$ to $q/2$, (5) gives such a comparison. Each index of $b$ covers at most three choices of $L$. Hence
$$
                    q\le2^{23+3D}(g+M+1).
$$
For $z=\log R\ge1$, (4) gives $(g+M+1)/g\le36+16z\le52z$. Using $\log z\le z/2+1$ we get
$$
                          z\le Z_*=60+6D .                      \tag{11}
$$
Since $P_*\ll (1+S)^8\log(2S)$, this proves (1).

## 3. The first two rows from the minimum

The bound on $R$ puts $\log R$, rather than $R$, within polynomial size in $S$. To exploit this in counting scales we use **only the first two rows** of $g$ odd departures from the minimum. This keeps all cumulative binary exponents $O(g)$ once the small initial indices have been counted. It makes the normalized exponent in the interval theorem independent of $R$.

Write $s=S+2$ and assume
$$
              g\ge g_0=\left[2^{30}s^2(1+Z_*)\right]^2 .
$$
Smaller $g$ will be counted directly. By (4), (11) and $\log g\le2\sqrt g$,
$$
             4M+12\sqrt g+2S+4\le 2^{-20}g/s.                  \tag{12}
$$
For $0\le t\le2g$ write $P_t=\sum_{j<t}e_j$. As in (7),
$$
             H_t+P_t-t\le M+\rho t+2\sqrt g,\qquad P_t\le5g.   \tag{13}
$$
The two rows have distinct corresponding inputs, including at their endpoints, because their indices differ by $g<q$.

Regard the lap as $R$ rows of length $g$. Each column is one orbit under the shift. Call it stationary if its letters all agree. At most $S/2$ columns are nonstationary since each contributes at least two changes. Let $[u_i,t_i)$ be the maximal nonempty intervals of stationary columns, in increasing order, and write $l_i=t_i-u_i$. Their number $d_0$ and total length satisfy
$$
                 1\le d_0\le S/2+1,\qquad \sum_i l_i\ge g-S/2.
$$
By subtraction on each such interval,
$$
                  3^{l_i}\mid X_{g+t_i}-X_{t_i}\ne0 .           \tag{14}
$$

### 3.1. Separated powers

Take $\theta=(1-1/s)\theta_*$ and give the $\lfloor\theta d_0\rfloor$ shortest intervals width $L_i=3$, the others width $L_i=4$. The sum of the lengths of the shorter group is at most $\theta$ times the total. Thus
$$
 \begin{gathered}
     \sum_i (1-1/L_i)l_i\ge w\sum_i l_i,\qquad
     w=3/4-\theta/12,\qquad
           \gamma w-2\rho=(3\gamma/4-2\rho)/s>1/(64s),\\
                 \prod_i L_i\le M_*=\lceil 2^{\kappa S+6}\rceil .
 \end{gathered}                                                    \tag{15}
$$
For the product bound use $2d_0-(2-\gamma)\lfloor\theta d_0\rfloor\le\kappa S+6$. All estimates allow a bounded upward rounding of $M_*$.

Put
$$
 \begin{gathered}
   K=2^{14}s,\qquad N_*=(2K+1)sM_*,\qquad A_0=2^{8N_*},\\
      C_0=s\,s!\,5^s,\qquad G_*=C_0(A_0 C_0)^s,\qquad
                                    D_i=P_{g+t_i}-P_{t_i}.
 \end{gathered}
$$
Use [the separated shift lemma](rotation-scales.md#3-many-separated-shifts-with-weighted-overlap) for these $D_i$ with (15). It gives $1\le G\le G_*$ and a set $\mathcal U$ of $1\le M'\le M_*$ nonnegative integers. Each is a sum of the $D_i$ with coefficients between zero and $L_i-1$, hence at most $15s g$. Distinct elements are separated by more than $A_0 G$. For each $i$ there is a partial matching with $M_i$ edges $(z,z')$ between two copies of $\mathcal U$, such that
$$
       |D_i+z'-z|\le2G,\qquad \sum_i l_iM_i\ge w M'\sum_i l_i.  \tag{16}
$$

### 3.2. The coordinates and costs

Use the coordinates
$$
       U_{kiz}=3^{kg-t_i}2^{P_{t_i}+z}X_{t_i},
       \qquad
       V_{kiz}=3^{kg-t_i}2^{P_{g+t_i}+z}X_{g+t_i}
$$
for $z\in\mathcal U$, all intervals $i$, $2\le k\le K+1$ in row $U$, and $1\le k\le K+1$ in row $V$. Thus $V$ has one extra layer. Write $Z$ for the full integer vector and $N=(2K+1)d_0 M'\le N_*$ for its dimension. Write $T=t_i$ or $T=g+t_i$ for the local time, and put $R_{ki}=\gamma(kg-t_i)$ and $Q_{Tz}=P_T+z$.

Use coordinates at 2 with raw bounds $-Q_{Tz}$. At 3 keep coordinates with bounds $-R_{ki}$ except that in common layers $2\le k\le K+1$ replace $V_{kiz'}$ on every edge $(z,z')$ of (16) by
$$
                    V_{kiz'}-2^{D_i+z'-z}U_{kiz}                \tag{17}
$$
with bound $-R_{ki}-\gamma l_i$ by (14). For fixed $(k,i)$ these differences have the common nonzero factor $3^{kg-t_i}2^{P_{g+t_i}}(X_{g+t_i}-X_{t_i})$ times the distinct powers $2^{z'}$.

At infinity take, for each fixed $z$ and $2\le k\le K+1$, a chain consisting of row $U$ at $k$ followed by row $V$ at $k-1$, in increasing $T$. Use the remaining row $V$ at $k=K+1$ as a chain by itself. On each chain take a coordinate minus its next successor, keeping the last coordinate. All systems are triangular in suitable orders, with diagonal one. The real bounds are $R_{ki}+Q_{Tz}+a_T$, where
$$
  a_T=\begin{cases}
    P_{T'}-P_T-(T'-T),&\text{for a successor at }T',\\
    H_T,&\text{at the end of a chain}.
  \end{cases}
$$
Indeed the ratio of the powers of three on an edge is $3^{T'-T}$, including at a change of rows because the layer decreases by one. Apply the geometric series estimate used before (9).

The costs $a_T$ are nonnegative. On **each** chain they sum to at most $M+2\rho g+2\sqrt g$ by (13), subtracting the nonnegative $P_T-T$ of the first time. The powers of two and three cancel in the total raw bound. By (12), (15)–(16) this gives
$$
 \frac{P_{\rm raw}}{K M'}
      \le(1+1/K)(M+2\rho g+2\sqrt g)-\gamma w(g-S/2)
                                \le-g/(128s).                  \tag{18}
$$
For the last step, the margin is at least $g/(64s)$ before the error terms. The extra chain costs at most $2g/K$ in this normalization and (12) bounds the remaining errors.

Set
$$
             B_*=1024(K+s),\qquad \lambda_*=1/(4096s^2 B_*),
                         \qquad Q=2^{B_*g}.
$$
The sum of the three local ranges is at most $B_*g$ by (12)–(13) and the shift bound $z\le15sg$. Center the raw bounds at their means and divide by $B_*g$. Since $N\le(2K+1)s M'$, integrality elsewhere and (18) give
$$
                            H_Q(Z)\le2^{P_{\rm raw}/N}
                                                    \le Q^{-\lambda_*}. \tag{19}
$$


### 3.3. The distinguished space

We check the [integrated rank argument](moving-period-scales.md#5-exceptional-subspaces-and-the-final-count) for these systems. Suppose a proper rational subspace $V$ contains $Z$, and the $M_i$ forms (17) in each fixed group $(k,i)$ are independent upon restriction to $V$. Greedily choose coordinate projections in order of increasing $R_{ki}$. Their labels also give a basis at infinity since each successor has strictly smaller $R_{ki}$. Hence the $Q_{Tz}$ terms cancel between infinity and 2.

At 3 choose a basis maximizing the sum of $R_{ki}+\gamma l_i$ for the differences and $R_{ki}$ for the other forms. For a real threshold $u\ge0$ let $A_u$ be the span on $V$ of all coordinate projections with $R_{ki}\le u$, and $B_u$ the span of the forms at 3 with assigned number $>u$. Together they span $V^*$ since each complete group with $R_{ki}>u$ is included at 3. The excess of the maximum at 3 over the minimum sum of $R_{ki}$ for coordinate bases is
$$
                      \int_0^\infty \dim(A_u\cap B_u)\,du .
$$
This follows by comparing the numbers selected above $u$ in the two greedy orders. On $[R_{ki},R_{ki}+\gamma l_i)$ the intersection contains the $M_i$ differences of that group. These intervals have disjoint interiors by the disjoint stationary stretches and the placement in successive layers of length $\gamma g$. The integral thus pays the full gain $\gamma K\sum_i l_i M_i$ in (18). All residual costs are nonnegative, so after centering
$$
                      w(V)\le (1-\dim V/N)P_{\rm raw}/(B_*g)<0 .
$$

In particular $Z\in T$ would force dependence within one group, since $w(T)\ge0$. By [EF, Proposition 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=67) the Euclidean height is at most $H_2(T)\le2^{(2G+1)4^N}$. Use the graph basis over a nonzero primitive Plücker entry, with integral entries bounded by $H_2(T)$. After evaluating on that basis and multiplying (17) by $2^{2G}$, each entry is integral and at most $2^{4G+1}H_2(T)$ in absolute value. A maximal independent minor, or a zero row, gives a nontrivial integral dependence with coefficients of absolute value at most
$$
                     N!\,(2^{4G+1}H_2(T))^N<2^{A_0 G}.
$$
Indeed $N\le N_*$, $G\ge1$ and $A_0=2^{8N_*}$. Evaluate at $Z$ and cancel the common nonzero factor after (17). The remaining powers $2^{z'}$ are separated in exponent by more than $A_0G$, so the terms with nonzero coefficients have distinct 2-adic orders and cannot cancel. Thus $Z\notin T$.

### 3.4. The number of period indices

Set $P_{**}=P(N_*,\lambda_*)$. With one common denominator $2^{2G}$ for (17), the coefficient height parameter is at most $8G_*$. For $g\ge8G_*2^{P_{**}}$ the threshold of the polynomial interval theorem holds at (19). Thus all such $g$ contribute at most $2P_{**}$ indices, since $\ln Q=B_*g\ln2$. Smaller $g$ and $g<g_0$ contribute in total at most $6+\log g_0+\log G_*+P_{**}$. By (11), each index of $g$ gives at most $2+Z_*$ indices of $q=Rg$. A finite bound for (2) is consequently
$$
               (2+Z_*)(6+\log g_0+\log G_*+3P_{**}).           \tag{20}
$$
Here $Z_*$ is polynomially bounded in $S$, $N_*=2^{\kappa S+O(\log(2S))}$, $\lambda_*^{-1}=O(s^3)$ and $\log G_*=O(s N_*+s^2\log(2s))$. Thus $P_{**}\le2^{6\kappa S+O(\log(2S))}$, proving (2). All real rounding choices in upper bounds may be made by taking integer upper estimates within a bounded factor. For instance $M_*$ only needs an upper bound on the width product. Alternatively, the number of short widths can be rounded down within two of $\theta d_0$, increasing the exponent allowance in (15) by two.

To deduce (3), for large $j=\lfloor\log q\rfloor$ choose
$$
         S(j)=\left\lfloor\frac{\log j-\sqrt{\log j}}{6\kappa}
                                                       \right\rfloor .
$$
All exceptions with $j\le J$ and $s_e(h)\le S(j)$ are counted by (2) with $S=S(J)$ except for a fixed initial range. Their number is $O(1)+J\,2^{-\sqrt{\log J}+O(\log\log J)}=o(J)$. The assertion for fixed $c$ follows by using $S=\lceil c\log(J+1)\rceil$ instead.

## Scope and sources

The external interval inputs are statements of J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590, as specified in [the polynomial interval theorem](polynomial-intervals.md). The only lower bound on a logarithmic form is [the two-logarithm estimate](approximations.md). The rotation problem and prior comparisons are discussed in [the Euclidean comparison note](effective-rotation-order.md), [the telescoping argument](moving-rotation-order.md) and [the period-scale argument](moving-period-scales.md).

Equation (1) is effective for all orders. Equation (2) proves finiteness for fixed $S$ since each fixed odd period has finitely many possible exponent words and each word determines at most one positive cycle. The locations of exceptional scales are unknown. The argument does not give an effective period cutoff at bounded order or exclude all nontrivial cycles.
