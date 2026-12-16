
# Rotation order from a telescoping comparison and varying linear forms

Let a primitive positive integer Collatz cycle have distinct odd inputs $X_0,\ldots,X_{q-1}$, with $q>1$, in cyclic order. Its exponent word is given by
$$
              2^{e_i} X_{i+1}=3X_i+1,\qquad e_i\ge1 .
$$
For a shift $0<h<q$ put
$$
       S=\#\{i\bmod q:e_{i+h}\ne e_i\},\qquad
       g=\gcd(q,h),\qquad R=q/g .
$$
Here $R$ is the order of this particular shift. Write
$$
   \gamma=\log_2 3,\qquad \rho=\gamma-1,\qquad
         C_*=\frac{\rho}{\gamma}\left(1+\frac{\sqrt5}{2}\right)<0.79 .
$$

**Theorem.** For each fixed $\epsilon>0$, uniformly over all such cycles and shifts,
$$
          \log_2\log_2 R\le (C_*+\epsilon) S
                                    + O_\epsilon(\log_2(S+2)).    \tag{1}
$$
The constants are effective. In particular
$$
          S\ge (1/C_*-o(1))\log_2\log_2 R\qquad(R\longrightarrow\infty).
$$
The bound applies with $q$ in place of $R$ when $R\ge q^\alpha$ for any fixed $\alpha>0$, with a change in the error term. It gives no growing lower bound at bounded order.

The argument uses the [interval bound for varying rational systems](moving-intervals.md) and the [uniform estimate for two logarithms](approximations.md). Both the present argument and the varying-systems lemma are research manuscripts pending independent review. No effective Vojta inequality is assumed.

The [Euclidean reduction for rotation order](effective-rotation-order.md) compares two portions of an exponent word along a chain of shorter rotations. We use a single coordinate per mismatch and one initial difference. The nonzero prefixes of the comparison exclude the distinguished subspace even for a system that changes at each stage. Compressing whole intervals of mismatches then allows a deterministic count of the labels that have to be kept.

All logarithms with subscript 2 are binary. We write $\ln$ for the natural logarithm. A scale of $b$ is $\lfloor\log_2 b\rfloor$.

## 1. The Euclidean comparisons

Start the cycle at its least input $X_0$ and put $H_j=\log_2 X_j$, $H_0=M$. The standard product around a lap and the bound for two logarithms give, with $P=\sum_{i\bmod q}e_i\le2q$,
$$
     \frac1{16P^{15}}\le P\ln2-q\ln3
         = \sum_{i\bmod q}\ln(1+1/(3X_i))\le q/(3X_0),
       \qquad M\le18+16\log_2 q .                                 \tag{2}
$$

Sort the pair $(h,q-h)$ as $n\le b$. At a pair use two lists of comparisons,
$$
  U:\ e_j\ \text{versus}\ e_{n+j}\quad(0\le j<b),\qquad
  V:\ e_j\ \text{versus}\ e_{b+j}\quad(0\le j<n).
$$
Initially there are $S$ mismatches in total. Place a separate label at each. Write $b=a n+c$, $0\le c<n$. If $c>0$, go to the pair $(c,n)$, with new lists $U',V'$. Transport the labels by
$$
  \begin{array}{lll}
    U,\ j<c       &\longmapsto& V',\ j,\\
    U,\ j\ge c    &\longmapsto& U',\ (j-c)\bmod n,\\
    V,\ j         &\longmapsto& U',\ j .
  \end{array}                                                     \tag{3}
$$
Indeed the first comparison is unchanged. To compare $e_j$ and $e_{j+c}$ for $0\le j<n$, compare through $e_{j+b}$ and then along the $a$ steps of length $n$ from $j+b$ down to $j+c$. These are exactly the preimages listed in (3). Thus every mismatch has at least one label at its position. Keep all labels even when several coalesce or the new comparison is an equality. At the final pair $c=0$, the shorter length is $g$.

All comparisons join indices in a single original orbit of addition by $h$ modulo $q$, since their displacements are multiples of $g$. Let $\mathcal A$ be the set of letters on nonconstant such orbits. On each nonconstant cyclic orbit, the number of values is at most the number of changes. Consequently
$$
        |\mathcal A|\le S,
$$
and each letter in any unequal comparison in either list at any stage belongs to $\mathcal A$.

We will also use a bound on the size of one jump,
$$
                  b\le 2^{S+1}(n+M).                             \tag{4}
$$
Cut the long list $U$ just after each mismatch. On a piece of length $l$ starting at offset $j$, the first $l-1$ exponents agree. The two affine expansions over the piece have the same additive term, since it does not depend on the last exponent. Both total exponents are at least $l$. Subtraction gives $2^l\mid X_{n+j}-X_j\ne0$. Each odd step increases $H$ by at most one, so $l\le M+n+j$. Iterate from $j=0$ through at most $S+1$ pieces to prove (4).

## 2. A selection lemma for positions of the labels

Fix a rational $0<\xi\le 2^{-12}$. For a pair let
$$
            s=n/b,\qquad f(s)=\rho(2+s)/\gamma .
$$
For $0<s\le2/3$ we have $f(s)<0.985$ by $\gamma<1.585$. We prove that in every sufficiently long block of consecutive divisions with positive remainders, some pair with $s\le2/3$ admits a union of a bounded number of intervals of positions in $U$ such that

* the total number of removed positions is at most $(1-f(s)-\xi)b$,
* at most $(C_*+6\xi)S$ labels in $U$ remain outside them.

We assume $b\ge 1/\xi$ for the pairs of this block. Bounds on the number of intervals and on the length of the block depend only on $\xi$. All intervals of positions below are sets of consecutive integers.

Use the following explicit choices:
$$
  J=\lceil5/\xi\rceil+2,\qquad \tau=\xi/(8J),\qquad
  L=\lceil16/(\xi\tau^2)\rceil,\qquad
  B_0=\lceil8JL/\xi\rceil,\qquad h_0=9^L+2 .                     \tag{5}
$$
Take a block of $B_0$ divisions. If any quotient $a$ is at least 9, then $s\le1/9$, so $f(s)<C_*$. Choose this pair, initially keeping all labels. The final removal by averaging in §2.3 gives both claims. Assume henceforth that all quotients in the block are at most 8. Index it from $i=0$ to $B_0-1$. Use subscripts $i$ for its data, and also the ratio $s_{B_0}$ at the next pair.

### 2.1. Expected frequencies and a dense set of indices

Define
$$
      r_0=0,\qquad r_{i+1}=\frac1{a_i+r_i},\qquad
      p_i=\frac1{1+r_i s_i},\qquad
                  s_i=\frac1{a_i+s_{i+1}} .
$$
These imply $p_{i+1}=1-s_i s_{i+1}p_i$. Call an index good if
$$
                       s_i\le2/3,\qquad r_i\ge s_i-\xi .
$$
At such an index,
$$
 f(s_i)p_i
     \le \frac{\rho}{\gamma}\frac{2+s_i}{1+s_i^2}+\xi
     \le C_*+\xi .                                                \tag{6}
$$
For the first inequality, changing $r_i$ by at most $\xi$ costs at most $\xi$ since $f(s_i)\le1$ and $s_i\le1$. The last maximum occurs at $s_i=\sqrt5-2$, by differentiation.

Every $J$ consecutive indices contain a good index. In fact, for any consecutive string from $u$ to $v$ of indices in the block,
$$
           \frac12\le\prod_{i=u}^v r_{i+1}/s_i\le2 .              \tag{7}
$$
To see this use the symmetric matrices $A_i=\left(\begin{smallmatrix}a_i&1\\1&0\end{smallmatrix}\right)$. The first entry of $A_u\cdots A_v(1,s_{v+1})^t$ is $\prod_{i=u}^v s_i^{-1}$, and that of $A_v\cdots A_u(1,r_u)^t$ is $\prod_{i=u}^v r_{i+1}^{-1}$. The two products of matrices are transposes. In either product the top left entry is positive and at least as large as the other entry in the first row, by multiplication of these matrices with $a_i\ge1$. Each indicated first entry lies between that common top left entry and twice it. This proves (7).

Apply (7) to the first $J-1$ indices of a string of length $J$. If $r_i<s_i-\xi$ for all these indices, its product in (7) is at most $9(1-\xi)^{J-2}<1/2$ by $s_u\ge1/9$, a contradiction. An index among them with $r_i\ge s_i-\xi$ is good unless $s_i>2/3$. In that case $a_i=1$, $s_{i+1}<1/2$ and $r_{i+1}\ge1/2$, so the next index is good.

### 2.2. A short set of positions with high future counts

Write $w_i=1$ at good indices and $w_i=0$ elsewhere. At any index $i\le B_0-L$ choose a position uniformly in $U_i$, and follow (3) for $L$ stages including the initial one. Let $Z_j$ be the indicator of being in $U_j$. Conditional on the list history up to any stage, the position in that list is uniform. Indeed each piece in (3) is a translation onto its whole target list, splitting the second line into $a_i$ pieces. Thus the probability of going from $U_j$ to $V_{j+1}$ is $c_j/b_j=s_j s_{j+1}<1/2$, and $V_j$ always goes to $U_{j+1}$. In particular a difference in probabilities of being in the long list contracts by a factor at most $1/2$ at each step.

It follows that
$$
 \left|\mathbb E\sum_{j=i}^{i+L-1} w_j(Z_j-p_j)\right|\le2,\qquad
 \operatorname{Var}\left(\sum_{j=i}^{i+L-1} w_j Z_j\right)\le3L .
$$
For the mean compare the initial probability one with $p_i$ and use the recurrence for $p_j$. For the variance the absolute covariance at distance $k$ is at most $2^{-k}$, by conditioning on the earlier list and applying the contraction to the two possible initial lists.

Delete from $U_i$ those positions whose future satisfies
$$
                 \sum_{j=i}^{i+L-1}w_j(Z_j-p_j)>\tau L .         \tag{8}
$$
Their fraction is at most $12/(\tau^2 L)\le\xi$ by Chebyshev's inequality, since $\tau L\ge4$. They form a union of at most $9^L$ intervals. At each step there are at most nine translation pieces per current list, and the score is constant on each interval of the refined partition.

This use of a uniform position requires no assumption on the actual labels. For any one actual label, count its visits to $U_i$ outside the deleted intervals at good indices $i\le B_0-L$. Scan the indices from the left. At the first such visit use (8) with the inequality reversed to bound all its counted visits during the next $L$ stages, including this one, by the sum of the $w_j p_j$ there plus $\tau L$. Skip those stages and repeat. Skipped intervals are disjoint. Positions passed over before beginning any such interval contribute zero. Thus the count is at most
$$
              \sum_{i=0}^{B_0-L}w_i p_i+\tau B_0+L .
$$
The $L$ covers indices of a last window beyond $B_0-L$. There are at least $B_0/(2J)$ good indices up to $B_0-L$ by (5) and §2.1. Summing over the actual $S$ labels gives some good $i$ at which at most $(p_i+\xi)S$ labels in $U_i$ survive that stage's deletion. Indeed $2J(\tau+L/B_0)\le\xi$.

### 2.3. Removing one additional arc

Use the selected pair and also delete a cyclic interval of
$\lfloor(1-f(s)-2\xi)b\rfloor$ positions in $U$. Averaging over the starting point shows that one such interval leaves at most a fraction $f(s)+2\xi+1/b$ of the currently retained labels. In the bounded quotient case the result is at most $(C_*+6\xi)S$ by (6). For the case $a\ge9$ use $f(s)<C_*$ directly. A cyclic interval gives at most two ordinary intervals. Taking the union and merging adjacent pieces now proves the claims with at most $h_0$ intervals. In what follows we count mismatches outside these intervals using their surviving labels.


## 3. The comparison sum

At the pair selected by §2 put $Y_j=X_{n+j}$, and use cumulative exponents
$$
     q_j=\sum_{0\le i<j}e_i,\qquad p_j=q_{n+j}-q_n,\qquad
                   \delta_j=p_j-q_j,\qquad
                A=\max_{0\le j\le b}|\delta_j| .
$$
In particular $q_j$ here is a prefix sum and $q$ without a subscript is the odd period. For $0\le u\le b$ the two affine recurrences give
$$
 \begin{split}
  3^{b-u}2^{p_u}(Y_u-X_u)
       &=3^b(Y_0-X_0)
          +\sum_{j=1}^u d_j\,2^{q_j}3^{b-j}X_j,\\
                d_j&=2^{\delta_{j-1}}-2^{\delta_j}.             \tag{9}
 \end{split}
$$
Indeed subtract the two step formulas after multiplying the step for $X$ by $2^{\delta_{j-1}}$, and then account for the change to $2^{\delta_j}$. This proves (9) by induction. Every left side is nonzero by primitivity, since $0<n<q$. The nonzero $d_j$ correspond exactly to mismatches at position $j-1$ of $U$.

### 3.1. Compression of the deleted intervals

For one deleted interval of positions $[u,v)$, collect the terms of (9) with $u<j\le v$. Their sum equals
$$
 (2^{\delta_u}-2^{\delta_v})\,2^{q_u}3^{b-u}X_u
                 + 2^{q_u}3^{b-v} C_{uv},
 \qquad C_{uv}=\sum_{i=u}^{v-1}
       (2^{\delta_i}-2^{\delta_v})2^{q_i-q_u}3^{v-1-i}.          \tag{10}
$$
Expand $2^{q_j}X_j$ from time $u$ and telescope the $d_j$ from $j=i+1$ through $v$ to get this identity. Write
$$
       C'_{uv}=2^A C_{uv}\in\mathbb Z,\qquad E_j=q_j-j .
$$
The $E_j$ are nondecreasing. Since $q_i-q_u\le i-u+E_v-E_u$ and $\sum_{k=0}^{h-1}2^k3^{h-1-k}<3^h$, one has
$$
             |C'_{uv}|\le 2^{2A+1+E_v-E_u+\gamma(v-u)}.          \tag{11}
$$

Form an integer vector $Z$ and a rational linear form $\mathcal S$ as follows. The rows in the table describe coordinates of $Z$, their times $t$, their assigned binary exponents $Q_i$, and their coefficients in $\mathcal S$.

| Coordinate | $t$ | $Q_i$ | Coefficient |
|---|---:|---:|---:|
| $3^b(Y_0-X_0)$ | $0$ | $0$ | $1$ |
| $2^{q_j}3^{b-j} X_j$ for a retained mismatch | $j$ | $q_j$ | $d_j$ |
| $2^{q_u}3^{b-u} X_u$ from (10) | $u$ | $q_u$ | $2^{\delta_u}-2^{\delta_v}$ |
| $2^{q_u}3^{b-v} C'_{uv}$ from (10) | $v$ | $q_u$ | $2^{-A}$ |

Combine identical $X_j$ coordinates at the same time, adding their coefficients. Omit terms with zero coefficient or zero coordinate. Keep the first coordinate separate even at time zero. Call the middle two kinds ordinary coordinates and the last kind correction coordinates. In this notation
$$
         \mathcal S(Z)=2^{p_b}(Y_b-X_b)\ne0,\qquad
         \dim Z=:d\le D_*=\lceil(C_*+6\xi)S\rceil+1+2h_0 .       \tag{12}
$$
Here $\dim Z$ denotes the number of coordinates. Each coefficient of $\mathcal S$ has denominator dividing $2^A$ and absolute value at most $2^{A+2}$.

Every partial sum of $\mathcal S(Z)$ through a time $w\in[0,b]$, including all terms at that time, is nonzero. Outside the half-open intervals $[u,v)$ this follows from (9) with $\lfloor w\rfloor$. Inside one such interval the partial sum equals
$$
              3^{b-u}2^{q_u}
                    (2^{\delta_u}Y_u-2^{\delta_v}X_u).           \tag{13}
$$
If the exponents differ, oddness gives distinct 2-adic orders. If they agree, use $Y_u\ne X_u$. This proves the assertion even when a main term at $u$ cancels one at the same time. The partial sums at the endpoints are covered by these formulas.

## 4. Local bounds at a regular pair

For the parameters of the [varying-systems theorem](moving-intervals.md), put
$$
       \lambda=\xi/(64D_*),\qquad
       P_*=2^{D_*}(1024D_*/\lambda)^{100}.
$$
Call the selected pair regular if
$$
   b\ge 64M/\xi,\qquad b\ge 2^{3P_*},\qquad
               \mathcal A\cap[b\,2^{-3P_*},5b]=\varnothing .    \tag{14}
$$

The inputs from time zero up to $n+b-1$ are distinct. Thus the corrections in
$$
 H_j+q_j-j=M+\rho j+\sum_{i<j}\log_2(1+1/(3X_i)),
                              \qquad 0\le j\le n+b,              \tag{15}
$$
have sum at most $(1+\ln(2b))/(3\ln2)\le 2\sqrt b$. In particular $q_{n+b}\le5b$, so by §1 and (14) both letters in each mismatch in $U$ are smaller than $b\,2^{-3P_*}$. There are at most $S$ such mismatches, whence
$$
                          A\le S b\,2^{-3P_*}.                   \tag{16}
$$
The coefficient height parameter $H$ of the varying-systems theorem for the matrices below is at most $1+(2A+2)\ln 2$ by the common denominator $2^A$. In particular for $Q=2^{64b}$ we have $\ln Q\ge 2^{P_*} H$. This follows from $D_*\ge C_* S$ and (14)–(16).

For a coordinate $i$ of time $t_i$ use $R_i=\gamma(b-t_i)$. We give raw upper bounds $\ell_{iv}$ for the binary logarithms of the local absolute values of the forms. These bounds are in bits, before division by $b$.

* At $3$ keep all coordinates with bounds $-R_i$.
* At $2$ keep coordinates with bounds $-Q_i$, except for the first coordinate, which is replaced by $\mathcal S$ with bound $-p_b$ by (12).
* At infinity use the difference of each ordinary coordinate and the next ordinary one in increasing time, keeping the last ordinary coordinate unchanged. Also keep the first and all correction coordinates unchanged. The bounds are $R_i+Q_i+a_i$, with costs $a_i$ specified below.

These are bases at every place. All entries of the matrices at infinity and 3 are $0,\pm1$, and the coefficient estimate at 2 was given after (12). At other places use the coordinate forms with weights zero.

The costs at infinity are nonnegative. For the first coordinate take $H_n+2\sqrt b$, which works since $X_0$ is the minimum and $Y_0=X_n$. For each correction take $2A+1+E_v-E_u+\gamma(v-u)$ from (11). For an ordinary coordinate at $t$ with successor at $t'$ take $E_{t'}-E_t$. Indeed
$$
      0<2^{q_{t'}-q_t}3^{t-t'}X_{t'}-X_t
          =\sum_{i=t}^{t'-1}2^{q_i-q_t}3^{t-i-1}
                                      <2^{E_{t'}-E_t}.          \tag{17}
$$
For the last ordinary coordinate take $H_t$. Thus the total cost of the ordinary coordinates is at most $M+\rho b+2\sqrt b$ by telescoping and (15), also if there are none.

Write $a_{\rm del}$ for the number of deleted positions. The deleted intervals have disjoint interiors, so the sum of their increments $E_v-E_u$ is at most $E_b$. As $p_b=b+E_b+\delta_b$, the total raw bound $P_{\rm raw}$ is
$$
 \begin{split}
 P_{\rm raw}
   &=\sum_{i,v}\ell_{iv}=\sum_i a_i-p_b\\
   &\le 2M+\rho(n+b)-b+\gamma a_{\rm del}
                      +6\sqrt b+(2A+1)h_0 +A\\
   &\le 2M-\gamma\xi b+6\sqrt b+(2A+1)h_0+A
       \le -\xi b .                                               \tag{18}
 \end{split}
$$
For the middle inequality use $a_{\rm del}\le(1-f(s)-\xi)b$ and $\gamma f(s)b=\rho(2b+n)$. For the last one, $2M\le\xi b/32$ and $6/\sqrt b+(2h_0+1)(S+1)2^{-3P_*}\le\xi/4$ by (14), (16) and the definitions of $D_*,P_*$. In particular $d\ge2$, since if only the first coordinate remained, (12) would give $p_b\le H_n$, contradicting (18).

The sum of the three local ranges of $\ell_{iv}$ is less than $64b$. Indeed $0\le Q_i,p_b\le5b$, $R_i\in[0,2b]$ and $a_i\le 10b$ by (11), (14)–(16). Centering each list at its mean $\bar\ell_v$ and putting $c_{iv}=(\ell_{iv}-\bar\ell_v)/(64b)$ now gives the required normalization. Integrality at the remaining places and (18) imply
$$
           H_Q(Z)\le 2^{P_{\rm raw}/d}\le Q^{-\lambda}.          \tag{19}
$$


## 5. Why the point is outside its individual exceptional space

Let $V$ be a proper rational subspace of dimension $r$ containing $Z$. The weight $w(V)$ is the sum of the minimum basis weights at each place, where bases of $V^*$ are selected by restricting the indicated forms to $V$. We will show $w(V)<0$. The distinguished proper subspace in [EF (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10) has weight at least zero by comparison with the zero subspace. Thus the argument excludes the individual exceptional space at each regular pair.

On $V$ choose a basis $I$ of coordinate projections greedily in order of decreasing time, equivalently increasing $R_i$. Place the first coordinate **last** in this order, after any ordinary coordinate at time zero. At infinity the forms with the labels in $I$ still form a basis. Each modification involves only a strictly later time, whose projection is a combination of earlier selected projections in this ordering. The sum of the selected $R_i$ is the minimum for coordinate bases.

At 2 write $\mathcal S|_V$ in the coordinate basis $I$. It is nonzero by (12). Select an index $i_*$ of earliest time $t_*$ with nonzero coefficient in this representation. If the first coordinate belongs to $I$, choose it for $i_*$. Indeed it was considered last, so if selected it is independent of all other coordinate projections on $V$. Its coefficient in the representation is then exactly one. Replace $i_*$ by $\mathcal S$ in $I$ at 2. This is an admissible basis even though the first coordinate form is absent at 2. The raw cost relative to the coordinate bounds $-Q_i$ on $I$ changes by $Q_{i_*}-p_b$.

At 3 select a coordinate basis with maximum sum of the $R_i$. This sum exceeds the minimum by at least $\gamma t_*$. To prove this, at each $z\in[0,b]$ let $U_z$ and $W_z$ be the spans on $V$ of the projections of times $\le z$ and $>z$, respectively. The difference of the maximum and minimum basis sums is
$$
      \gamma\int_0^b \dim(U_z\cap W_z)\,dz .                      \tag{20}
$$
Indeed $R_i=\gamma\int_0^b {\bf 1}_{t_i\le z}\,dz$. Greedy selection in the two orders gives $\dim U_z$ and $r-\dim W_z$ projections at times $\le z$ respectively. Also $U_z+W_z=V^*$. For $0\le z<t_*$ the entire restriction $\mathcal S|_V$ belongs to $W_z$ by the representation in $I$. Its prefix through $z$ thus belongs to $U_z\cap W_z$, by subtracting the later terms. That prefix is nonzero on $Z$ by (9) and (13). This proves the claimed gain in (20).

Consequently the raw sum on the three selected bases is at most
$$
               \sum_{i\in I}a_i-p_b+Q_{i_*}-\gamma t_* .
$$
If $t_*=0$, then $Q_{i_*}=0$. If $t_*>0$, the first coordinate is absent from $I$. Its omitted cost $H_n+2\sqrt b$ pays for $Q_{i_*}-\gamma t_*$, since $Q_{i_*}\le q_{t_*}\le\gamma t_*+M+2\sqrt b$ by (15), and $H_n\ge M$. All costs are nonnegative. In either case the raw sum on the selected bases is at most $P_{\rm raw}$. Centering yields
$$
               w(V)\le (1-r/d)P_{\rm raw}/(64b)<0 .              \tag{21}
$$
This uses neither independence between different groups of times nor a height bound on equations satisfied by $Z$.

## 6. Counting the scales and bounding the order

For fixed $S,\xi$ all regular selected pairs satisfy (19) and (21). For a given dimension $2\le d\le D_*$ the varying-systems theorem applies with its threshold bounded above by $P_*$ and with the common $\lambda$ from §4. It gives at most $P_*$ different indices $\lfloor\log_2\ln Q\rfloor$ for all such points. Each index costs at most two scales of $b$ since $\ln Q=64b\ln2$. In all dimensions together there are at most $2D_* P_*$ such scales.

For a fixed cycle and shift consider the selected pairs with $b\ge64M/\xi$ that fail either remaining condition of (14). The small range costs at most $3P_*+1$ scales. For a given $e\in\mathcal A$, the forbidden values satisfy $e/5\le b\le 2^{3P_*} e$, costing at most $3P_*+5$ scales. Thus the total number of possible scales of selected pairs on this chain with $b\ge64M/\xi$ is bounded by
$$
                \mathcal D=2D_*P_*+(S+1)(3P_*+5).                \tag{22}
$$
The second count is for a single chain, so the numerical letter values may occur in its forbidden intervals.

Only divisions with positive remainder are needed. Keep the initial portion of these for which $b\ge64M/\xi$ and $b\ge1/\xi$. For a nontrivial cycle $M>1$ since an input 1 would give the one-element odd cycle. Hence the first cutoff suffices. In each consecutive full block of $B_0$ divisions choose one witness from §2. Any two steps of the division algorithm decrease the larger length by a factor greater than two, since $c<n$ and $b\ge n+c$. There are at most two witnesses in each dyadic scale. Including the incomplete block, the number of kept divisions is at most
$$
                     K=B_0(2\mathcal D+1).
$$
By (4), each division decreases the quantity $b+M$ by a factor at most $2^{S+2}$. At the next pair either $b<64M/\xi$ or a final division with zero remainder leads to the shorter length $g$. Allow this extra step. Since the initial $q$ is at most twice the initial $b$, we have
$$
         q\le 2^{1+(S+2)(K+1)}\bigl(g+(1+64/\xi)M\bigr).
$$
For $z=\log_2 R\ge1$, (2) gives $M/g\le34+16z\le50z$. Using $\log_2 z\le z/2+1$ yields the explicit bound
$$
    z\le 2\left(2+(S+2)(K+1)+\log_2(1+50(1+64/\xi))\right).     \tag{23}
$$
Since $\log_2 P_*=D_*+O_\xi(\log_2(S+2))$, (5), (12), (22) and (23) prove (1) on choosing $6\xi\le\epsilon$. All the bounds quantify a number of scales or an order. No last exceptional height for the underlying interval theorem is assumed.

## Scope and sources

* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. We use (2.21) as well as the results cited in [the varying-systems argument](moving-intervals.md). The latter proves the additional uniformity in the linear forms and weights used in §6.
* [The Euclidean rotation argument](effective-rotation-order.md) and [the scale bound for adjacent comparisons](rotation-scales.md) give the preceding reductions and a related use of integrated dimensions of spans. The comparison sum, compression and deterministic count above have been given in full.
* The minimum bound uses [two logarithms with a uniform constant](approximations.md) and its [Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean). No lower bound from a finite search of Collatz starting values is needed.
* The [rotation-distance problem in the Armstrong notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md) asks for growth in the period. That notebook is an AI-assisted research source. Here the pointwise bound grows with the order of the shift, which can remain bounded for unbounded periods.
