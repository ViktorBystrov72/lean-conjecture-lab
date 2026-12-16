
# Scales of odd periods from the first and last two rows of a cycle

Let $2^{e_i}X_{i+1}=3X_i+1$ be a primitive positive integer Collatz cycle on distinct odd inputs, of least odd period $q>1$. Write
$$
   s_{\min}=\min_{0<h<q}\#\{i\bmod q:e_i\ne e_{i+h}\},
   \qquad \gamma=\log_2 3,\qquad \rho=\gamma-1,\qquad
   C_*=\frac{\rho}{\gamma}\left(1+\frac{\sqrt5}{2}\right).
$$
We use the [effective bound for the order of a shift](moving-rotation-order.md), the [interval estimate for varying systems](moving-intervals.md), and the [matching lemma for separated powers of two](rotation-scales.md#3-many-separated-shifts-with-weighted-overlap). These are research manuscripts pending independent review. No conjectural arithmetic estimate is used.

**Theorem.** For every fixed $\epsilon>0$, across all such cycles with $s_{\min}\le S$ the number of distinct values of $\lfloor\log_2 q\rfloor$ is effectively bounded by
$$
                     2^{\,2^{(C_*+\epsilon)S+O_\epsilon(\log_2(S+2))}} .
                                                                    \tag{1}
$$
In particular for every $c<1/C_*$, outside a set of period scales of density zero, all such cycles satisfy
$$
                  s_{\min}> c\,\log_2\log_2\log_2 q .              \tag{2}
$$
There are $J^{o(1)}$ exceptional indices up to $J$ for fixed $0<c<1/C_*$. The count does not locate the last exceptional period at fixed $S$.

The key choice is to use two different cuts. On the last two rows leading to the minimum we insert times before and after every nonconstant column. The cost of the real forms then involves just the excess binary exponents of the stationary columns, even when the initial heights are very large. When this excess is large, the first two rows both start at low heights. We can use a prefix of the first two rows or a suffix of the last two and choose the part with fewer nonconstant columns.

## 1. The rows and the excess on stationary columns

Start at the minimum $X_0$, put $H_i=\log_2 X_i$, $M=H_0$, and take a shift $h$ with at most $S$ mismatches. Put
$$
                      g=\gcd(q,h),\qquad R=q/g.
$$
By the [order bound, (23)](moving-rotation-order.md#6-counting-the-scales-and-bounding-the-order) there is a computable upper bound $R_*=R_*(S,\epsilon)\ge2$ for $R$ such that
$$
             \log_2 R_*\le 2^{(C_*+\epsilon)S+O_\epsilon(\log_2(S+2))}.
                                                                    \tag{3}
$$
One may round the upper bound for $\log_2 R$ upward and take the maximum for integer counts from zero to $S$. The same note, (2), gives $M\le18+16\log_2 q$ by the [two-logarithm bound](approximations.md).

Write the lap in $R$ rows of length $g$ from its minimum. The columns $j=0,\ldots,g-1$ are the orbits under the shift. Call a column stationary if all its letters coincide. Let $m$ be the number of nonstationary columns and put
$$
                   B=\sum_{j\ {\rm stationary}}(e_j-1).
$$
Each nonstationary column contributes at least two changes on its shift orbit, so $m\le S/2$.

For any segment of at most $2g$ odd departures in the lap, the inputs are distinct. For any corresponding local origin and $t\le 2g$, write $P_t$ for the cumulative sum of exponents and $H_t$ for the local height, with $P_0=0$. Then
$$
 H_t+P_t-t=H_0+\rho t+\sum_{j<t}\log_2(1+1/(3X_j)),
 \qquad 0\le\sum_{j<t}\log_2(1+1/(3X_j))\le 2\sqrt g .           \tag{4}
$$
This uses the harmonic sum over distinct inputs. In particular from the minimum the height at the start of the second row is at most $M+\rho g-B+2\sqrt g$. Since every height is at least $M$,
$$
                          0\le B\le \rho g+2\sqrt g .             \tag{5}
$$
The total binary exponent in the entire lap is at most $2q$.

We may restrict attention to
$$
       g\ge g_0=\left[2^{28}\left(S+1+\log_2 R_*\right)\right]^2.
$$
Then
$$
             4M+12\sqrt g+2S+4\le 2^{-19}g .                    \tag{6}
$$
Indeed $M\le18+16\log_2 R_*+32\sqrt g$ using $\log_2 g\le2\sqrt g$. Smaller values of $g$ will be counted directly.

## 2. Choosing matching intervals and their widths

An interval of stationary columns $[u,v)$ supplies the comparison time $t_i=v$ and the gain length $l_i=v-u$. The two rows under comparison are adjacent, so the inputs at the common offset $t_i$ satisfy
$$
                        3^{l_i}\mid X_{g+t_i}-X_{t_i}\ne0.      \tag{7}
$$
Here and below $X_t$ denotes the input starting at the chosen local origin. The relation follows by subtracting the recurrences with equal letters. It holds also for $t_i=g$, since the two indices differ by $g<q$. We use maximal nonempty intervals of stationary columns in a specified range, and give each interval an integer width $L_i$. The selected times may be supplemented by other times carrying no gain.

We distinguish two constructions.

* In an **end comparison**, use the final two rows before the minimum. Include as times all positive offsets at most $g$ immediately before and after every nonstationary column, together with $g$ and the chosen comparison times.
* In a **prefix comparison**, use the first two rows from the minimum. Only the chosen comparison times are needed.

All times lie in $[1,g]$ and duplicate times are counted once. Their number $d_0$ is at most $2S+4$. Write $\mathcal I$ for the indices carrying gains. We now select the comparison, range and widths so that for a specified overlap $w$ one has
$$
       \sum_{i\in\mathcal I} l_i(1-1/L_i)\ge
                      w\sum_{i\in\mathcal I}l_i,\qquad
       \prod_{i\in\mathcal I}L_i\le M_*=
                             \left\lceil2^{(25/32)S+5}\right\rceil.
                                                                    \tag{8}
$$
In all cases $2\le L_i\le 11$.

### 2.1. Smaller stationary excess

If $B/g\le(33/100)\gamma-2^{-17}$, take the end comparison on $[0,g)$. For $m'$ matching intervals, give the $\lfloor m'/25\rfloor$ shortest width 2, the others width 3. The sum of lengths of the shorter group is at most $1/25$ of the whole. This gives $w=33/50$. Since $m'\le m+1$, the logarithm of the product is at most
$$
            (\gamma-\rho/25)(S/2+1)+\rho\le(25/32)S+5
$$
by $\gamma<1.585$. We have the margin
$$
                          \gamma w g-2B\ge2^{-16}g .             \tag{9}
$$

### 2.2. Larger stationary excess

Otherwise write $y=B/g$ and put
$$
       a=1-\frac{2y}{6\gamma/7}-2^{-13},\qquad u=\lfloor ag\rfloor .
$$
By (5), (6) and the present lower bound on $y$ one has $0.1<a<0.3$. If $[0,u)$ contains at most $13m/29$ nonstationary columns, take the prefix comparison on that range, with width 11 and $w=10/11$. Otherwise take the end comparison using matching intervals in $[u,g)$, with width 7 and $w=6/7$. The latter range has at most $16m/29$ nonstationary columns. Since $11^{13}<2^{45}$ and $7^{16}<2^{45}$, the logarithm of either product in (8) is at most $(45/58)S+4$.

The two margins needed are
$$
 \begin{split}
       (10\gamma/11)a-[(\rho-y)+2\rho a]&>2^{-16},\\
       (6\gamma/7)(1-a)-2y&>2^{-16}.                            \tag{10}
 \end{split}
$$
For the second this is immediate from $a$. For the first, the difference is increasing in $y$, since $0<10\gamma/11-2\rho<3\gamma/7$. At $y=(33/100)\gamma-2^{-17}$ we have $a\ge0.23-2^{-13}$, $10\gamma/11-2\rho>0.27$ and $\rho-y\le0.67(1.585)-1+2^{-17}$. These imply the first inequality. The elementary bounds $84/53<\gamma<317/200$ suffice throughout, from $2^{84}<3^{53}$ and $3^{200}<2^{317}$.

In every case the total length of the stationary intervals is at least the chosen range length minus $m$. By (6) each range supplies at least one nonempty interval.


## 3. Shifts and the three systems

Order the selected times $1\le t_1<\cdots<t_{d_0}\le g$. Use local notation for the selected two rows as in (4). Put
$$
 K=2^{24},\qquad N_*=(2K+1)(2S+4)M_*,
 \quad A_0=2^{8N_*},\quad s=S+2,\quad C_0=s\,s!\,12^s,\quad
                    G_*=C_0(A_0 C_0)^s .
$$
For $i\in\mathcal I$ let $D_i=P_{g+t_i}-P_{t_i}$. By the [separated shift lemma](rotation-scales.md#3-many-separated-shifts-with-weighted-overlap), with the widths from §2, there are $1\le G\le G_*$ and a set $\mathcal U$ of $1\le M'\le M_*$ nonnegative integer shifts. Its elements are sums of the $D_i$ with coefficients between zero and $L_i-1$. They are separated from one another by more than $A_0 G$. For each $i\in\mathcal I$ there is a partial matching of two copies of $\mathcal U$ with $M_i$ edges $(z,z')$ such that
$$
         |D_i+z'-z|\le 2G,\qquad
             \sum_i l_i M_i\ge w M'\sum_i l_i .                  \tag{11}
$$
This use of the lemma requires only its box construction. Its proof uses integral scalar products and (8), independently of the size of $D_i$. Here $D_i\le2q$, and all $z\in\mathcal U$ are at most $22s q$. For a time with no gain use $l_i=M_i=0$.

The coordinates in row one and row two are respectively
$$
 \begin{split}
       U_{kiz}&=3^{kg-t_i}2^{P_{t_i}+z}X_{t_i},\\
       V_{kiz}&=3^{kg-t_i}2^{P_{g+t_i}+z}X_{g+t_i}.
 \end{split}                                                       \tag{12}
$$
For a prefix comparison use just $k=1$ in each row. For an end comparison use $k=2,\ldots,K+1$ in row one and $k=1,\ldots,K+1$ in row two. In particular there is **one extra copy of row two**. Call the full vector $Z$ and the number of its coordinates $N\le N_*$. Write $K'=1$ or $K$ respectively, the number of common layers.

At 2 use the coordinates. At 3, in each common layer and for every edge in (11), replace $V_{kiz'}$ by
$$
                    V_{kiz'}-2^{D_i+z'-z}U_{kiz}.                \tag{13}
$$
All other coordinates stay. These differences on the point have the common factor $3^{kg-t_i}2^{P_{g+t_i}}(X_{g+t_i}-X_{t_i})$ in each group $(k,i)$, times the distinct powers $2^{z'}$.

For the real forms use chains at each fixed $z$.

* In a prefix comparison take the two rows as separate chains in increasing $t_i$.
* In an end comparison, for $k=2,\ldots,K+1$ take row one in layer $k$ followed by row two in layer $k-1$ as one chain in increasing local time. Row two in layer $K+1$ forms one additional chain by itself.

At every coordinate of a chain except its last, take that coordinate minus the next one, and keep the last coordinate. Thus in the end comparison **all chains terminate at the minimum**, with no loss proportional to an intermediate height. Each system is triangular in a suitable order, with diagonal one.

## 4. The costs in bits

For any coordinate of time $T=t_i$ or $g+t_i$ put
$$
      R_{ki}=\gamma(kg-t_i),\qquad Q_{Tz}=P_T+z .
$$
The raw bounds for the binary logarithms at 2 are $-Q_{Tz}$. At 3 they are $-R_{ki}$, except that (13) has bound $-R_{ki}-\gamma l_i$ by (7). At infinity they are
$$
                         R_{ki}+Q_{Tz}+a_T .
$$
Use $a_T=H_T$ at a last coordinate. On an edge to a successor at time $T'>T$, take $a_T=P_{T'}-P_T-(T'-T)$, except that if $T'=T+1$ take $a_T=0$. Indeed the ratio of the two powers of three is $3^{T'-T}$, also at a change of row by the choice of layers. Thus after division by the powers in the first coordinate the difference has absolute value
$$
  2^{P_{T'}-P_T}3^{T-T'}X_{T'}-X_T
    =\sum_{j=T}^{T'-1}2^{P_j-P_T}3^{T-1-j}
                    <2^{P_{T'}-P_T-(T'-T)} .
$$
For $T'=T+1$ the exact value is $1/3$. In particular the final exponent of a single step carries **no real cost**. All assigned costs are nonnegative.

In a prefix comparison the two real chains at a fixed $z$ cost together at most
$$
                  2M+\rho g-B+2\rho u+6\sqrt g                  \tag{14}
$$
by (4) and the bound for the first two starting heights. Dropping any initial steps of a chain cannot increase its cost formula, since the omitted $P_T-T$ is nonnegative.

In an end comparison the common chains each cost at most $M+2B$. Every nonstationary step between the first and last times of a chain is flanked by selected times, so its $e_j-1$ has been removed by the single-step rule. At the row change $T=g$ is included, and $g+1$ is included if column zero is nonstationary. Any nonstationary initial step before the first selected time already makes no contribution. This leaves at most the two copies of the stationary excess $B$, plus the final height $M$. The chain using only row two costs at most $M+B$ for the same reason. Thus the average per common layer and per shift is at most
$$
                       M+2B+(M+B)/K .                           \tag{15}
$$

Let $P_{\rm raw}$ be the sum of the raw bounds over the three places and all coordinates. The coordinate powers cancel, leaving the costs minus the gains in (11). By (9), (10), (14), (15),
$$
                    P_{\rm raw}/(K'M')\le-2^{-17}g .            \tag{16}
$$
In detail the gain per layer and shift is at least $\gamma w$ times the range length minus $\gamma w m$. The rounding of $ag$ costs at most two bits. The height and correction errors are bounded by (6), and $(M+B)/K\le2g/K$ by (5)–(6). Their total is less than $2^{-17}g$, within the margins of (9)–(10).

Write
$$
        B_*=128(K+1+sR_*),\qquad \lambda=2^{-21}/(s B_*),
                      \qquad Q=2^{B_*g}.
$$
The sum of the local ranges of the raw bounds is at most $B_*g$. Indeed $R_{ki}\le2(K+1)g$, $Q_{Tz}\le(2+22s)R_*g$, and the real costs are at most $3q$ by the total exponent bound, the terminal minimum in the end comparison, and (4), (6) for prefix endpoints. Center the bounds at each place and divide by $B_*g$. This gives normalized weights. With $N\le(2K'+1)(2S+4)M'$ the twisted height satisfies
$$
                         H_Q(Z)\le 2^{P_{\rm raw}/N}\le Q^{-\lambda},
                                                                    \tag{17}
$$
using integrality at other places.


## 5. Exceptional subspaces and the final count

We recall the [rank argument for the distinguished subspace](rotation-scales.md#6-excluding-the-exceptional-subspace) to check it for the two kinds of chains above. Suppose a proper rational subspace $V$ contains $Z$. If the $M_i$ forms (13) of each fixed group $(k,i)$ remain independent on $V$, then $w(V)<0$ for the centered weights. Indeed choose coordinate projections on $V$ greedily in increasing order of $R_{ki}$. The same labels give bases at 2 and infinity, since each real successor has strictly smaller $R_{ki}$. Thus the $Q_{Tz}$ contributions cancel. At 3 use a basis maximizing the sum of the numbers $R_{ki}+\gamma l_i$ for the differences and $R_{ki}$ for other rows.

At a threshold $u$ let $A_u$ be the span of coordinate projections of weight $R_{ki}\le u$ on $V$, and $B_u$ the span of the forms at 3 with assigned number $>u$. Together they span $V^*$ because each complete group has one base weight $R_{ki}$ and its changed forms at 3 have no smaller number. By greedy selection the difference between the maximum basis sum at 3 and the minimum coordinate sum is $\int_0^\infty\dim(A_u\cap B_u)\,du$. On $[R_{ki},R_{ki}+\gamma l_i)$ the intersection contains all $M_i$ differences. The intervals are disjoint up to endpoints by disjointness of the stationary stretches and their placement in intervals of length $g$ on successive layers. This gives at least the full gain in (16). All remaining costs are nonnegative. Centering therefore gives
$$
            w(V)\le(1-\dim V/N)P_{\rm raw}/(B_*g)<0 .
$$

The distinguished subspace $T$ of [EF (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10) has $w(T)\ge0$. Thus if $Z\in T$, one group of differences is dependent there. By [EF, Proposition 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=67) its Euclidean Plücker height is bounded by
$$
                    H_2(T)\le 2^{(2G+1)4^N}.
$$
An integer basis over $\mathbb Q$ can be chosen with entries of absolute value at most $H_2(T)$ by the graph representation over any nonzero primitive Plücker entry. After evaluation on this basis and multiplication by $2^{2G}$ the entries in the group are integers bounded by $2^{4G+1}H_2(T)$. A maximal independent minor gives a nonzero integral dependence with coefficients of absolute value at most
$$
               N!\,(2^{4G+1}H_2(T))^N<2^{A_0G}
$$
by $N\le N_*$ and $A_0=2^{8N_*}$. A zero row gives the same conclusion. On evaluating at $Z$ the common nonzero factor following (13) cancels. The remaining powers $2^{z'}$ are separated in exponent by more than $A_0G$, so all terms with nonzero coefficients have distinct 2-adic orders. This is impossible. Hence $Z\notin T$.

To count scales put
$$
           P_*=2^{N_*}(1024 N_*/\lambda)^{100}.
$$
The height parameter of [the varying-systems theorem](moving-intervals.md) is at most $8G_*$, using (11) and a single common denominator $2^{2G}$ for (13). For $g\ge8G_*2^{P_*}$ its size threshold holds, since $\ln Q=B_*g\ln 2$. For each dimension the theorem gives at most $P_*$ indices $\lfloor\log_2\ln Q\rfloor$, each covering at most two scales of $g$. The initial cutoffs and $q=Rg$ therefore give the following effective bound for the number of period scales:
$$
 (2+\log_2 R_*)\bigl(5+\log_2 g_0+\log_2 G_*+P_*+2N_*P_*\bigr).
                                                                    \tag{18}
$$
Here $\log_2 G_*=O(sN_*+s^2\log_2(s+1))$ and $N_*=(S+2)^{O(1)}2^{(25/32)S}$. Taking the base-two logarithm of (18) gives at most $O(N_*+\log_2 R_*)$ by the definition of $P_*$. Since $25/32<C_*$, this proves (1) by (3). For the strict comparison, $\rho/\gamma>31/84$ from $\gamma>84/53$ and $\sqrt5>2.236$ suffice.

Finally take $0<c<1/C_*$ and choose $\epsilon>0$ such that $c(C_*+\epsilon)<1$. For a violation of (2) with $\lfloor\log_2 q\rfloor\le J$ it suffices to use $S=\lceil c\log_2\log_2(J+1)\rceil$ in (1), ignoring the bounded range where the iterated logarithms are undefined. The logarithm to base two of the resulting number of indices is at most $(\log_2(J+1))^{c(C_*+\epsilon)+o(1)}=o(\log_2 J)$. This proves the stated density assertion.

## Sources and scope

The external arithmetic results used above and in the referenced interval argument are from J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590, and the [bound for two logarithms](approximations.md). The matching and integrated-rank arguments follow [the earlier separated-shift proof](rotation-scales.md). The additional choices here are a cut at the terminal minimum, isolated steps at every nonstationary column, and the complementary prefix comparison.

This is a count of possible scales. It proves ordinary finiteness for fixed $S$, since a fixed odd period gives only finitely many words of total exponent at most $2q$ and each gives at most one positive cycle. It does not give a computable upper bound on every exceptional period.
