# Sharing affine increments in the count of Collatz period scales

Let
$$
       2^{e_j}X_{j+1}=3X_j+1,\qquad e_j\ge1,\qquad j\bmod q
$$
describe a primitive positive integer Collatz cycle on its distinct
odd inputs, with $q>1$. Put
$$
 s(h)=\#\{j\bmod q:e_{j+h}\ne e_j\},\qquad
 s_{\min}=\min_{0<h<q}s(h),\qquad
 \alpha=\log 3,\qquad \beta=\alpha-1 .
$$
All logarithms are binary except $\ln$. The scale of an integer
$u>0$ is $\lfloor\log u\rfloor$.

**Theorem.** For integers $S\ge2$, the number of scales of $q$
admitting any such cycle with $s_{\min}\le S$ is at most
$$
                        2^{3S+O(S/\log(2S))}.                 \tag{1}
$$
The implied constant is effective. In particular, outside a set
of scales of natural density zero, every cycle satisfies
$$
                     s_{\min}\ge(1/3-o(1))\log\log q.          \tag{2}
$$
For fixed $0<c<1/3$ the failures of $s_{\min}>c\log\log q$ cost
at most $J^{3c+o(1)}$ scales through $J$.

The starting point is the [polynomial scale count](polynomial-rotations.md).
Two changes are useful here. On a matching interval both rows
have the same affine increment after scaling. Removing one copy
saves the excess binary exponent of that interval at the real
place. Also, a few more Euclidean divisions distribute the
excess of the letters on paths free of mismatches. We isolate the
other positions by individual steps. This controls the cost of
a comparison ending at the minimum even when the order of the
original shift is large.

The arithmetic count uses [the polynomial interval theorem](polynomial-intervals.md).
The project arguments are research manuscripts pending independent
review. No last exceptional scale or unconditional exclusion of a
specified odd period is claimed.

## 1. Height estimates and the choice of scales

Take $h$ with $s(h)\le S$. Write $g=\gcd(h,q)$, $R=q/g$. Start
at the least input $X_0$, put $H_j=\log X_j$, $M=H_0$, and for
a part of the word write
$$
           E[u,v)=\sum_{j=u}^{v-1}(e_j-1).
$$
The [uniform bound for two logarithms](approximations.md) and
the cycle product give $M\le18+16\log q$, as in
[the order estimate, §1](effective-rotation-order.md). On any arc
of at most a lap, with integer endpoints $u,v$,
$$
 H_v-H_u=\beta(v-u)-E[u,v)+O(\log(2q)),\qquad
                   E[0,q)=\beta q+O(\log(2q)).                \tag{3}
$$
The error in the first formula is nonnegative and bounded by
$(1+\ln q)/(3\ln 2)$, since the inputs before the endpoint are
distinct. Every exponent total on such an arc is at most $2q$.

Use the Euclidean divisions starting with the sorted pair
$n\le b$ of $h,q-h$, and pass from $b=kn+c$, $0<c<n$, to
$(c,n)$. The last division has $n=g$ and $c=0$. At each pair the
two lists of comparisons in the forward word are
$$
       A:\ e_i,\ e_{n+i}\quad(0\le i<b),\qquad
       B:\ e_i,\ e_{b+i}\quad(0\le i<n).
$$
We also use these lists in the reversed word $e_{-1-i}$. Put a
label at each initial unequal comparison, at most $S$ labels in
either orientation considered separately. At a division with
positive remainder the map to the new lists is
$$
 \begin{array}{ll}
  (A,i)\mapsto(B,i)                         & i<c,\\
  (A,i)\mapsto(A,(i-c)\bmod n)              & c\le i<b,\\
  (B,i)\mapsto(A,i)                         & i<n .
 \end{array}                                                     \tag{4}
$$
For example, to compare $e_i,e_{i+c}$ for $i<n$, go from $e_i$
to $e_{i+b}$ and back by steps of length $n$ to $e_{i+c}$.
The other new list keeps the first $c$ comparisons in $A$.
This proves (4) in either orientation. Labels are retained even
on equalities, and labels arriving at one position stay together.
Every unequal comparison has a label. More strongly, if a
position is unlabelled, **all letters at both ends of all its
preimage comparisons agree**. This follows by concatenating
the paths just described.

We use only a fixed number $J_0$ of divisions, possibly a large
absolute constant. We may assume $q>2^{S^2}$ and exclude an
additional fixed finite initial range as needed. For every
shorter length $n$ among these divisions,
$$
          q/n\le B_S,\qquad B_S=2^{O_{J_0}(S/\log(2S))}.       \tag{5}
$$
This includes $g$ if the algorithm stops within the allowed
number. To prove it, use the **forward** list $A$ and take the
first $b+n-1$ whole letters. Their shortcut path is simple,
since it is strictly shorter than the least lap. Apply
[the short-lag bound, Theorems 1 and 2](odd-lag-growth.md)
with lag $n$, at most $S$ copying failures and initial height
$\log(X_0+1)\le M+1$. The shortcut length is at least $b+n-1$.
This gives
$$
               \log\frac{b+M+1}{n+M+1}\ll S/\log(2S)
$$
with the trivial case $b=1$ included. Iteration and $M=O(\log q)$
give (5), by enlarging the fixed cutoff if necessary. We take
one computable upper bound $B_S$ for all the comparisons. For
example one may use the right side of (2) of the short-lag
bound with $K=S+2$ and $m=\max(1,\lfloor\log(S+2)/60\rfloor)$,
add four bits per division and four for the endpoints, and
absorb $M+1$ once $q$ is large enough. In particular any error
$O_{J_0}(S\log(2q))$ is smaller than any prescribed fixed
positive multiple of $n$ outside an effective initial range
costing $O_{J_0}(1+S^2)$ scales. The same holds for
$O_{J_0}(s\log(2q))$ whenever $\log s=O_{J_0}(S/\log(2S))$,
since $sB_S\log(2q)/q$ then tends to zero effectively and
uniformly for $q>2^{S^2}$ as $S$ tends to infinity. For the
remaining finitely many $S$, increase the fixed cutoff.

## 2. A common affine increment

### 2.1. Comparisons and costs

We specify the linear algebra once. Take two consecutive rows
of length $n$ on an arc of length $2n\le q$ and use local input
notation $Z_T$ for $0\le T\le2n$. Write $P_T$ for the exponent
total from the local start to $T$, and $E(T,T')=P_{T'}-P_T-(T'-T)$.
The cost of an edge $T<T'$ will be $E(T,T')$, with the option
of using zero on a single step. In fact
$$
 0< 2^{P_{T'}-P_T}3^{T-T'} Z_{T'}-Z_T
     =\sum_{j=T}^{T'-1}2^{P_j-P_T}3^{T-j-1}
                               < 2^{E(T,T')} .                 \tag{6}
$$
For a single step the exact value is $1/3$. A last point of
a chain costs $\log Z_T$.

Choose disjoint matching runs $[a_i,f_i)$ in the common offsets,
of lengths $l_i=f_i-a_i>0$. The letters at $j$ and $n+j$ agree
on each run. Put
$$
              D_i=P_{n+f_i}-P_{f_i}=P_{n+a_i}-P_{a_i}.
$$
The divisibility $3^{l_i}\mid Z_{n+f_i}-Z_{f_i}\ne0$ follows by
subtraction, using $n<q$ and distinctness modulo $q$.

We may keep only parts of a run, using any finite disjoint
collection of nonempty pieces $[a,f)$ inside it. All pieces
of the same run use the **same** shift $D_i$. Require $a\ge1$,
and separate successive pieces by at least one omitted step.
This can always be done in the applications below by using
maximal pieces and omitting offset zero. Take both endpoints
of each piece as times in both rows. We may add other positive
times through $n$ in either row, outside the open pieces.
Let $L_i$ be the total length of the kept pieces in the run
and $B_i$ the sum of their common excesses $E(a,f)$.
The number of different shifts needed for the runs will be
$O(S+1)$. There may be many more pieces and supplementary
times, with a bound specified below.

Use integer widths $2\le d_i\le7$. Let $K\ge2$ be a fixed
large integer. We use one of the following two choices of
chains and layers, as in
[the two cuts of a lap, §§2–4](moving-period-scales.md).

* For a prefix, take a single common layer $k=1$. The two
  rows are separate real chains in increasing time.
* For a joined comparison take row one in layers $2\le k\le K+1$
  and row two in layers $1\le k\le K+1$. Row one at $k$ continues
  into row two at $k-1$. The remaining row two at $K+1$ forms a
  chain by itself.

There are $K'=1$ or $K'=K$ common layers, respectively.
In each case the bound $C$ below is the sum of the real costs
(6) and the last heights on **all** chains for one shift,
divided by $K'$, before a coordinate is removed. On the kept
pieces we always charge the full cost $E(a,f)$, including when
the piece has length one.

We will arrange a fixed $\delta>0$ such that
$$
             \sum_i(1-1/d_i)(\alpha L_i+B_i)
                                      \ge C+\delta n,\qquad
                     \prod_i d_i\le 2^{S/2+O(1)}.             \tag{7}
$$
Empty runs after thinning can be discarded. The first inequality
implies that at least one piece is present.

### 2.2. Coordinates and removal

Take a common integer bound $s$ for the number of times, runs
and pieces together plus two. We allow $\log s=O(S/\log(2S))$.
In §5 we can for instance use
$s=\lceil 10^4(C_1+10)(S+2)(1+B_S)^2\rceil$, where $C_1$ is the
absolute constant of §4.2. Let
$$
 \begin{gathered}
  M_*=\lceil 2^{S/2+C_1+20}\rceil,\quad
  N_*=(2K+2)sM_*,\quad A_0=2^{8N_*},\\
  C_0=s\,s!\,8^s,\qquad G_*=C_0(A_0 C_0)^s .
 \end{gathered}
$$
Apply the
[separated shift lemma](rotation-scales.md#3-many-separated-shifts-with-weighted-overlap)
to the $D_i$ with widths $d_i$ and weights $\alpha L_i+B_i$.
There are $1\le G\le G_*$ and $1\le M'\le M_*$ nonnegative
integer shifts in a set $\mathcal U$, separated by more than
$A_0 G$. Each shift is a sum of at most $6s$ of the $D_i$
with repetitions allowed, so is at most $12s q$. For each
$i$ there is a partial matching of two copies of $\mathcal U$
with $M_i$ edges $(z,z')$ satisfying
$$
 \begin{gathered}
             |D_i+z'-z|\le2G,\\
         \sum_i M_i(\alpha L_i+B_i)
                    \ge M'\sum_i(1-1/d_i)(\alpha L_i+B_i).
 \end{gathered}                                                \tag{8}
$$
Indeed the proof of that lemma integrates the weighted number
of edges over level sets of a finite measure. For each direction
$i$ the integral is at least $1-1/d_i$. This works for any
nonnegative real weights. The separation argument there applies
to arbitrary integer $D_i$ with the indicated box of coefficients.

For times $t$ in rows one and two use respectively the coordinates
$$
      U_{ktz}=3^{kn-t}2^{P_t+z} Z_t,\qquad
      V_{ktz}=3^{kn-t}2^{P_{n+t}+z} Z_{n+t}.
$$
The real chains above are taken for each fixed $z$, with each
entry minus its successor and the last entry unchanged. The
change of layer at a join keeps the ratio of powers of three
in (6).

In a common layer and for a kept piece $[a,f)$ of run $i$, let
$(z,z')$ be an edge in (8) and $\xi=D_i+z'-z$. There is an exact
identity
$$
               V_{kfz'}-V_{kaz'}=2^\xi(U_{kfz}-U_{kaz}).       \tag{9}
$$
In both increments the additive sum obtained from the common
letters is the same, multiplied respectively by
$3^{kn-f}2^{P_{n+a}+z'}$ and $3^{kn-f}2^{P_a+z}$.
Remove $V_{kaz'}$ from the vector and omit its real form. In
the real form of its predecessor, if there is one, substitute
$$
             V_{kaz'}= V_{kfz'}-2^\xi U_{kfz}+2^\xi U_{kaz}.
$$
The right side contains no removed variables. The piece ends
are disjoint from the piece starts, and the edges form a
matching. In particular **the removed real form was the one
on the edge from $a$ to $f$**, contributing the full cost
$E(a,f)$. No leg of another chain acquires that cost.

At 2 keep all remaining coordinates. At 3 keep the coordinates
except for replacing $V_{kfz'}$ by
$$
                       V_{kfz'}-2^\xi U_{kfz}.                 \tag{10}
$$
On our point this has the nonzero value
$$
          3^{kn-f}2^{P_{n+f}+z'}(Z_{n+f}-Z_f).
$$
All systems have determinant one in suitable orders. In
particular every real form is its own coordinate plus terms
at strictly smaller $R_{kt}=\alpha(kn-t)$, even after (9).
All matrix entries have a common denominator dividing $2^{2G}$
and absolute value at most $2^{2G+1}$.

### 2.3. Weights and the distinguished space

For a coordinate with local time $T=t$ or $n+t$ and shift $z$,
put $Q_{Tz}=P_T+z$. Upper bounds in bits for the logarithms
of the form values at $\infty,2,3$ are, respectively,
$$
             R_{kt}+Q_{Tz}+c_T,\qquad -Q_{Tz},\qquad -R_{kt},
$$
with the additional subtraction of $\alpha(f-a)$ on (10).
Here $c_T$ is the original real cost on the relevant chain,
including its last height when applicable. Equation (9) preserves
the value of every retained real form. Hence the sum of the
bounds satisfies
$$
      P_{\rm raw}=K'\left[M'C-\sum_i M_i(\alpha L_i+B_i)\right]
                                             \le -\delta K'M'n, \tag{11}
$$
where an upper estimate for $C$ gives an inequality in place
of the equality. In particular the dimension $N$ of the
remaining vector is between two and $N_*$.

For completeness we check the distinguished space, using the
rank argument of [the polynomial scale count, §3.3](polynomial-rotations.md).
Take
$$
        B_*=1024(K+1+s B_S),\quad Q=2^{B_* n},\quad
                    \lambda=\delta/(4sB_*),
$$
with $\delta<1$. The three ranges of the raw bounds sum to at
most $B_*n$ by (3), (5), the bounds on the shifts and the
estimate $H_j\le M+q$. Subtract the mean at each place and
divide by $B_*n$. Use coordinates with zero weights elsewhere.
The twisted height of our integer point is at most
$2^{P_{\rm raw}/N}\le Q^{-\lambda}$ by (11) and
$N\le (2K'+1)sM'$.

Let $V$ be a proper rational subspace containing the point.
Assume all the differences (10) in each single group $(k,f)$
remain independent upon restriction to $V$. Greedily select
coordinate projections in order of increasing $R_{kt}$. The
same labels give a basis at infinity by the strict decrease
checked after (10), and a basis at 2. The selected sum of
$R_{kt}$ is minimal. At 3 maximize the sum of the assigned
numbers $R_{kt}$ or $R_{kf}+\alpha(f-a)$ for (10). For a
threshold $u\ge0$ let $A_u$ be the span on $V$ of coordinates
with $R_{kt}\le u$, and $B_u$ that of the forms at 3 with
assigned number $>u$. Together they span $V^*$ since each
group with $R_{kt}>u$ is included in full at 3. This remains
true for a group with some coordinates removed at its start
by (9).

The excess of the maximum at 3 over the minimum coordinate sum
is $\int_0^\infty\dim(A_u\cap B_u)\,du$ by the two greedy
orders. On $[R_{kf},R_{kf}+\alpha(f-a))$ this intersection
contains all $M_i$ differences of that group. The intervals
have disjoint interiors, both between pieces and between
layers. Thus the full gain at 3 in (11) is paid. The $Q_{Tz}$
terms cancel and the omitted real costs are nonnegative.
Consequently the weight of $V$ after centering satisfies
$$
                w(V)\le(1-\dim V/N)P_{\rm raw}/(B_*n)<0 .
$$

The distinguished space $T$ of
[Evertse and Ferretti (EF), (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10)
has $w(T)\ge0$. Its Euclidean Plücker height is at most
$2^{(2G+2)4^N}$ by EF, Proposition 17.5, since each row of the
systems has at most four nonzero entries, equal up to sign to one
or the same dyadic power within a row. If $T$ contained the
point, a group of (10) would be dependent on $T$. Evaluate
these forms on an integral basis over $\mathbb Q$ obtained by
using a nonzero primitive Plücker entry as a pivot. Entries of
that basis are bounded by the Plücker height. Clearing $2^{2G}$
in the forms and taking a maximal independent minor gives a
nonzero integral dependence with coefficients bounded by
$$
          N!\left(2^{4G+1+(2G+2)4^N}\right)^N < 2^{A_0G}.
$$
A zero row gives the same conclusion. Evaluating at the point
and cancelling the common nonzero factor following (10) now
gives a relation among the $2^{z'}$ with distinct exponents
separated by more than $A_0G$. Its nonzero terms have distinct
2-adic orders. This contradiction excludes $T$.

### 2.4. Cost of one construction in scales

Use the [polynomial interval theorem, (1)–(3)](polynomial-intervals.md)
with dimension bound $N_*$ and the above $\lambda$. Its parameter
satisfies
$$
      P_*\ll N_*^6\lambda^{-2}\log(2N_*/\lambda)
                       \le 2^{3S+O(S/\log(2S))}.              \tag{12}
$$
Indeed $\log N_*\le S/2+O(S/\log(2S))$ and (5) controls
$\log(1/\lambda)$. The logarithmic coefficient parameter is
at most $16G_*$ by (9)–(10). For $n\ge16G_*2^{P_*}$ the size
threshold holds. Across all systems together, there are at most
$2P_*$ such scales of $n$, since $\ln Q=B_*n\ln2$. Smaller $n$
cost at most $6+\log G_*+P_*$ scales, with
$\log G_*=O(sN_*+s^2\log(2s))$. Each scale of $n$ covers at most
$2+\lceil\log B_S\rceil$ scales of $q$. This proves (1) as
soon as (7) is available with the stated bounds. In the rest
of the proof we keep $K=10^9$. All appearances of $o(n)$
below are bounded by effective absolute multiples of
$s\log(2q)$ and can be made smaller than any required
fixed margin as in §1.

## 3. A short division chain

Suppose the algorithm reaches its last division within $J_0$
stages. Use $n=g$ and view the lap as $R$ rows of length $n$
starting at the minimum. Each column is an orbit of addition
by $h$. Let $m$ be the number of nonconstant columns and let
$B=yn$ be the sum of $e_i-1$ over the constant columns in one
row. Then
$$
           m\le S/2,\qquad 0\le y\le\beta+o(1),\qquad
                     H_n\le(\beta-y)n+o(n).                    \tag{13}
$$
Each nonconstant column costs at least two changes, and (3)
on the first row gives the other claims. A stationary run is
a maximal nonempty interval of constant columns in a chosen
range. We will use at most one width per run.

Here are two cost bounds with a cut $u=\lfloor an\rfloor$,
$0<a<1$. Write $B_{\rm pre}$ for the common excess on the
constant columns of $[0,u)$.

* In the first two rows use a prefix comparison on $[0,u)$.
  Take all the stationary runs there, omitting offset zero
  from the pieces. The real cost before removal satisfies
  $C\le(\beta-y)n+2\beta u+o(n)$. Indeed the excess on a chain
  plus its final height is bounded by its row's initial height
  plus $\beta u+O(\log(2q))$ by (3). The available sum of the
  $\alpha L_i+B_i$ is at least $\alpha u-o(n)$.
* In the last two rows before the minimum use a joined
  comparison on the suffix $[u,n)$. Start row one at offset
  $u$ and include $n$. Use row two on its entire range of
  positive offsets, including $1,n$. In each row include
  times on both sides of every nonconstant step in its
  range, whenever positive, as well as the piece endpoints.
  Thus every nonconstant step on the chains costs zero by
  (6), including a step at the join. Every chain ends at
  the minimum. Before removal this gives
  $$
       C\le 2B-B_{\rm pre}+(B+M)/K+M .
  $$
  The available sum is at least
  $\alpha(n-u)+B-B_{\rm pre}-o(n)$. These bounds hold also
  for $u=0$ by using $1$ as the first time of row one.
  If column zero is constant its excess is zero, since at
  the minimum $e_0=1$. Indeed the minimum exceeds one and
  $3X_0+1<4X_0$.

If $y\le\alpha/3-10^{-5}$, the full joined comparison with
width two works, since $(\alpha+y)/2-2y\ge 1.5\cdot10^{-5}$.
The product is at most $2^{m+1}$.

Otherwise take
$$
             a=1-2y/\alpha-10^{-4},\qquad
             w_1=148/175,\qquad w_2=2/3 .
$$
Here $1/4<a<1/2$ for sufficiently large $q$. The two margins
satisfy
$$
 \begin{aligned}
   (\alpha w_1-2\beta)a-(\beta-y)&>10^{-4},\\
   w_2\big(\alpha(1-a)+y\big)-2y&>10^{-4}.                     \tag{14}
 \end{aligned}
$$
In the first line the left side increases with $y$, since
$0<\alpha w_1-2\beta<\alpha/2$. At the lower endpoint use
$a\ge1/3-10^{-4}$,
$\alpha w_1-2\beta=2-202\alpha/175>0.17045$ and
$\beta-y\le 2(1.585)/3-1+10^{-5}$. The second line equals
$2\alpha\,10^{-4}/3$. Here and below
$1.5849<\alpha<1.585$ suffices, as follows from the integer
power comparisons in [the half-turn estimates](half-turn.md).

Give the prefix runs with the largest $\alpha L_i+B_i$ width
seven, rounding their number up from $13/25$ of the total.
The rest get width six. Their weighted mean of $1-1/d_i$ is
at least $5/6+(13/25)(1/42)=w_1$. Give every suffix run width
three. Both choices work for the first inequality of (7) by
(14), since the suffix also gains $(1-w_2)B_{\rm pre}$ in
the margin. The allowance of $1/K$ and the errors in §1
are much smaller than these margins.

If $m_1,m_2$ count the nonconstant columns before and after
the cut, respectively, the two logarithms of the products
are at most
$$
         c_1(m_1+1)+1,\qquad \alpha(m_2+1),\qquad
            c_1=(12\log 6+13\log 7)/25 .
$$
Since $1/c_1+1/\alpha>1$, one of $c_1m_1,\alpha m_2$ is at
most $m$. For the strict inequality use $\log 7<45/16$,
$\log 6<2.585$ to get $c_1<2.704<\alpha/\beta$. This proves
(7) with at most four extra bits.

## 4. The division paths as interval partitions

We next prepare the case of many divisions. Index stages from
zero, and use subscripts $j$ for their pairs $(n_j,b_j)$,
quotients $k_j$ and lists $A_j,B_j$. Define
$$
 \begin{gathered}
      u_0=v_0=1,\qquad
      u_{j+1}=k_j u_j+v_j,\qquad v_{j+1}=u_j,\\
      t_j=b_j/n_j,\qquad x_j=v_j/u_j,\qquad
                    b_ju_j+n_jv_j=q.                          \tag{15}
 \end{gathered}
$$
Under (4) every position of $A_j$ has $u_j$ preimages at
stage zero and every position of $B_j$ has $v_j$. We have
$0<x_j\le1$. All densities refer to a uniform choice among
the $q$ original positions of the two lists. The actual labels
need not have this distribution.

A useful fixed property of (15) is that in every three
successive stages having positive remainders at least one
stage satisfies
$$
                           t_j+x_j\ge\sqrt5 .                  \tag{16}
$$
For the middle stage put $k=k_j$, $x=x_j$, $y=t_j-k$.
Then the sums at the preceding and following stages are
$1/x+1/(k+y)$ and $1/y+1/(k+x)$. If $k\ge2$ and $t_j+x_j$
is below $\sqrt5$, then $x<\sqrt5-2$, which suffices.
For $k=1$ and $t_j+x_j<\sqrt5$, let $z=(x+y)/2$.
The mean at the neighbours is at least
$1/z+1/(1+z)>\sqrt5$ by convexity and
$z<(\sqrt5-1)/2$. We call a stage satisfying (16) good.

### 4.1. A uniform estimate on the preimages of a point

Give each list its usual integer order. From stage $j$ to
stage $l>j$ each list is tiled by intervals mapping by
translations to a whole copy of $A_l$ or $B_l$. This follows
by refining the pieces in (4), splitting the long branch
into $k_j$ intervals of length $n_j$. All intervals below
are half-open with integer endpoints. Let $I$ be an interval
in $A_j$ and $z$ one position at stage $l$, with $h_l(z)$
original preimages, equal to $u_l$ or $v_l$. The fraction
of those preimages which visit $I$ at stage $j$ is
$$
              \frac{u_j |I|}{q}+O\big(2^{-(l-j)/4}\big).       \tag{17}
$$
The implied constant is absolute, with no restriction on
the intervening quotients. The same holds for $I$ in $B_j$
on replacing $u_j$ by $v_j$.

Here is a proof. At the intermediate stage
$d=\lfloor(j+l)/2\rfloor$, keep first the complete copies of
$A_d,B_d$ in $I$. At most two boundary copies are cut.
A complete copy of type $i$ carries density $u_j$ in that
type at stage $d$ and zero in the other. From $d$ to $l$
densities are multiplied by the matrix
$$
                 \prod_{a=l-1,\ldots,d}
                     \begin{pmatrix} k_a&1\\1&0\end{pmatrix}
$$
with later stages on the left. For $l-d\ge2$ its two
columns are positive. The ratios of their second to first
entries differ by the reciprocal of the product of the two
first entries, by the determinant. These first entries are
at least the Fibonacci numbers $F_{l-d+1},F_{l-d}$ with
$F_1=F_2=1$. The ratios of first to second entries also
differ by at most $1/(F_{l-d}F_{l-d-1})$ using the second
entries. Thus for **either** type at $l$, the density there
from one whole copy, divided by the full density there, is
its total mass fraction times $1+O(2^{-(l-d)})$. To see
this explicitly, normalize each output density by its
mass, the scalar product with $(b_l,n_l)$. If the two
ratios of second to first entries are $r,r'$, the ratios
of the normalized first entries are $(b_l+n_l r')/(b_l+n_l r)$.
For the second entries use the reciprocals, or directly
$r/r'=1+O(1/(F_{l-d}F_{l-d-1}))$ by the determinant.
The full density is a positive mixture of the same columns.
These estimates use $F_{i+2}\ge2F_i$.

The two boundary copies even when taken in full have combined
mass fraction at most $2b_d u_j/q\le2b_d/b_j$.
This is $O(2^{-(d-j)/2})$, since two divisions reduce the
longer length by at least a factor two. Summing the estimates
for the complete copies and enlarging the boundary parts gives
(17). More precisely, with $d$ any intermediate stage at
least two steps before $l$, the error before simplifying is
$$
      O\left(\frac{u_j}{q}
                  \left(2^{-(l-d)}|I|+b_d\right)\right).       \tag{17a}
$$
Replace $u_j$ by $v_j$ for the other type. Bounded distances
in (17) are absorbed by increasing the constant. All choices
in these estimates are effective.


### 4.2. Thinning a prefix while counting arbitrary labels

Fix a large absolute quotient cutoff $D=10^4$. In a sufficiently
long block with every $k_j<D$, for either fixed orientation
and any fixed $0<\lambda_0\le1$, we can select a
good stage $j$ and keep a union of at most $C_1$ intervals
in
$$
                  I_j=[0,\lfloor\lambda_0 n_j\rfloor)
                                  \quad\text{in }A_j           \tag{18}
$$
so that the omitted length is at most $10^{-3}n_j$ and the
number of labels retained is at most
$$
                       (\lambda_0/\sqrt5+0.002)S .            \tag{19}
$$
The constants $C_1$ and the required block length are absolute.
This selection uses only the given block, so a fixed additional
number of stages at the end may be reserved in advance.

To prove it, write $p=\lambda_0/\sqrt5$, $\epsilon=10^{-3}$.
For the uniform initial position let $Y_j$ be the indicator
of (18) at a good stage. Its expectation is
$u_j |I_j|/q\le p$ by (15)–(16). For $j<l$, (17) bounds
$|\operatorname{Cov}(Y_j,Y_l)|$ by $O(2^{-(l-j)/4})$, by
conditioning on the position at $l$. The variance of the sum
over any $L$ good stages is therefore at most $C_2 L$ for an
absolute computable $C_2$.

At each good stage having $L$ good stages available including
itself, delete the positions in $I_j$ making more than
$(p+\epsilon)L$ visits to the next $L$ good prefixes, counting
the present stage. This is a condition on the present position
alone by (4). Its total initial probability is at most
$C_2/(\epsilon^2 L)$ by Chebyshev's inequality. In $A_j$ the
number deleted is at most
$$
              (t_j+x_j)n_j C_2/(\epsilon^2 L)\le\epsilon n_j
$$
on fixing $L$ sufficiently large, since $t_j+x_j\le D+1$.
The $L$ good stages take at most $3L+3$ consecutive stages
by (16). Refining (4) and cutting at the prefix boundary
at each step gives at most $(2D+4)^{3L+4}$ intervals. Use
this for $C_1$.

Take $J\ge 2L/\epsilon$ consecutive good stages with enough
stages left for the deletion rule. Follow one actual label.
Starting with its first retained visit, skip $L$ good stages
including that visit and repeat. Each skipped group has at
most $(p+\epsilon)L$ visits even before deletion, and the
groups are disjoint. Thus there are at most
$(p+\epsilon)(J+L)\le(p+2\epsilon)J$ retained visits per
label. Sum over all labels and average over $J$ to obtain
(19). This is a deterministic argument about a finite list
of labelled positions.


## 5. A long division chain

Use an initial block of stages of fixed length $J_1$. Take
$J_1$ large enough to guarantee either a bounded-quotient
block as in §4.2 with $\lambda_0=1$, or at least two quotients
$\ge D$. For example, twice the length required in §4.2
plus two suffices. After this initial block reserve a fixed
number of additional stages. In this section all these
divisions have positive remainder. Otherwise take $J_0$
in §1 large enough to apply §3, including a possible final
division with zero remainder.

### 5.1. Excess on the original lap

Use the **forward** lists and two further stages $d<l$ beyond
the initial block, with $d-J_1$ and $l-d$ large absolute
constants. Call a position at $l$ clean if it carries no
label. Assign to each position of the original lists a
different position on the lap, using offset $i$ for $A_0$
and $b_0+i$ for $B_0$. Call the assigned position of the lap
clean if its image at stage $l$ is clean. For a clean target
$z$ all its original preimages have the same letter by (4).
Write $c(z)$ for that letter minus one, and put
$$
                y=\frac1q\sum_{z\ {\rm clean}} h_l(z)c(z).
                                                               \tag{20}
$$
We have $0\le y\le\beta+O(\log(2q)/q)$ by (3). There are
at most $S$ unclean targets, and at most $S B_S$ unclean
positions on the original lap, since $h_l(z)\le q/n_l$.
This last allowance explains our use of a subexponential
number of supplementary times in §2.

Fix $\eta=10^{-6}/(C_1+10)$, increasing $C_1$ in §4.2 to
bound $4(D+1)^{J_1}$ as well, if necessary. For every $n$
in the initial block and every arc $I$ of length at most $2n$
on the original lap,
$$
        \left|\sum_{\substack{i\in I\\ i\ {\rm clean}}}
                          (e_i-1)-y|I|\right|\le\eta n .       \tag{21}
$$
Indeed split $I$ at the two list boundaries. For each
resulting interval apply (17a) from stage zero with the
chosen $d,l$. Multiply by $h_l(z)c(z)$ and sum over clean
targets. The error is
$O(y(2^{-(l-d)}|I|+b_d))$, since at most three parts are
used. Take the reserved gaps sufficiently large using
$b_d/n\ll2^{-(d-J_1)/2}$. This proves (21) without an
upper bound on any quotient. In particular
$$
             H_T\le(\beta-y)T+\eta n+o(n)
                             \qquad(0\le T\le 2n)              \tag{22}
$$
by (3). We use the same $y$ in early and late arcs.

### 5.2. Small excess and the choice of a terminal comparison

Suppose $y\le0.525$. Select a stage and a union of at most
$C_1$ intervals in $[0,n)$ of the **reversed** $A$ list. We
require at most $S/2$ labels and length at least
$(1-10^{-3})n$.

For a bounded-quotient block this follows from §4.2 with
$\lambda_0=1$ since $1/\sqrt5+0.002<1/2$. Otherwise choose
two successive large quotients at stages $j<k$ in the initial
block. At each take $[0,n_i)$ in $A_i$, $i=j,k$, and from
the earlier set delete the preimage of the later set. The
remaining two sets see disjoint original labels. In the
tiling of §4.1 at most $n_j/b_k+2$ pieces of type $A_k$
meet the earlier set. Each loses at most $n_k$ positions,
and type $B_k$ loses none. Since $b_k\le n_j$ and
$n_k/b_k\le1/D$, the total loss is at most $3n_j/D$.
The first step from $[0,n_j)$ uses at most two translation
pieces of (4) regardless of $k_j$, and the intervening
quotients are below $D$. Thus at most $C_1$ intervals suffice.
Choose the set with fewer labels. This argument uses just
two large quotients, so no intervening unbounded branching
has to be counted.

Use the last $2n$ steps of the lap, ending at the minimum.
Reversed slot $i<n$ compares the two rows at forward offset
$n-1-i$. In the selected set take maximal runs of matching
letters. Before any further cuts there are at most
$S/2+C_1$ runs. Give them width two.

Call a step of the comparison usable if it is a match and
its letter in the **last** row is clean in the forward
partition of §5.1. In the selected runs keep just the usable
steps of positive offset, splitting them into maximal pieces.
Every split leaves the original width and $D_i$ unchanged.
The total length retained is at least $(1-10^{-3})n-o(n)$,
since there are at most $S+S B_S$ unusable steps.

Use the joined chains, including times $1,n$ in both rows
and flanking every unusable step whenever its offsets are
positive. Those steps cost zero by (6), including at the
join. The first offset in row one is skipped. Let $B$ be
the sum of the excesses on all usable positive offsets in
one row. Let $B'$ be the part outside the selected set.
Both rows agree on all these excesses. By (21) and
nonnegativity,
$$
       B\le (y+\eta)n,\qquad
       B'\le(10^{-3}y+(C_1+1)\eta)n .
$$
The real cost before removal is at most $(2+1/K)(B+M)$.
The left side of (7) is at least
$$
         \tfrac12\big[\alpha(1-10^{-3})n+B-B'\big]-o(n).
$$
Before the error terms the margin per step is at least
$(\alpha-3y)/2>0.0049$. The loss from $10^{-3}$ is below
$0.0011$, and all remaining errors fit the margin. The
product of widths is at most $2^{S/2+C_1}$.

### 5.3. Large excess and four forward intervals

Suppose $y>0.525$. Take any stage in the initial block and
work in the forward list. Divide $[0,n)$ at the integer parts
of
$$
                         0,\quad 0.15n,\quad 0.35n,\quad
                         0.62n,\quad n .
$$
Use a part $[u,v)$ with at most $S/4$ labels. Write
$a=u/n$, $r=(v-u)/n$. Use the first two rows from the minimum,
with separate real chains beginning at $u$ (at one if $u=0$)
and ending at $v$. Give each maximal matching run in the
part width four. This costs at most $2^{S/2+2}$ in product.

Use times at the two sides of each mismatch when positive.
Keep all matching pieces except for offset zero. Write $A$
for the excess in row one at the mismatches in this part
plus the excess of a skipped initial offset zero if it is
a match. These steps make no contribution to the real cost.
By (3), (22) and the telescoping of (6),
$$
           C\le\big[(\beta-y)(1+2a)+2\beta r+2\eta\big]n
                                                -A+o(n).
$$
This follows by using the starting heights $H_u,H_{n+u}$,
then subtracting $A$ from the first row's bound. By (21),
$\sum_i B_i\ge yrn-\eta n-A$, while
$\sum_i L_i\ge rn-o(n)$. Thus the loss $3A/4$ in the
weighted gain is fully covered. It remains to compare
$$
         \big[3(\alpha+y)/4-2\beta\big]r
                            \quad\text{with}\quad
                           (\beta-y)(1+2a).
$$
The bracket exceeds $0.412$, and $\beta-y<0.060$. At
$(a,r)=(0,0.15),(0.15,0.20),(0.35,0.27),(0.62,0.38)$
one has $0.412 r-0.060(1+2a)>0.001$. The errors from rounding
and from (21)–(22) are smaller than this margin. This proves
(7) in the last case.

## 6. Conclusion and scope

All constructions use $O(S B_S+C_1+1)$ times, runs and pieces.
An unclean step can require two extra times per row and at
most one split. The integer $s$ of §2.2 suffices. We may use
$\delta=10^{-6}$ in (7) throughout by increasing the finite
initial cutoffs. The constants are chosen in order. First
fix $D$ and the parameters of §4.2, then $J_1,C_1,\eta$,
the reserved gaps of §5.1 and $J_0$. Now (5) fixes $B_S$,
and finally §2 fixes the dimension and the normalization.
None of the block lengths depends on the actual word or its
period. The cases exhaust the Euclidean chains. Equation
(12) and the count following it prove (1).

For the density assertion, at a large scale $j$ take
$$
             S(j)=\left\lfloor\frac{\log j}{3}
                         -\frac{\log j}{\sqrt{\log\log j}}
                     \right\rfloor .
$$
This function is eventually increasing. By (1) the scales
through $J$ at which $s_{\min}\le S(j)$ cost $o(J)$, since
the subtracted term dominates $O(S(J)/\log(2S(J)))$ in the
exponent. This gives (2). Taking $S=\lceil c\log(J+1)\rceil$
instead gives the stated fixed-$c$ bound.

The external interval input behind the project estimates is
J.-H. Evertse and R. G. Ferretti,
[*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4),
Annals of Mathematics **177** (2013), 513–590. The proof
uses the separated shifts from [the rotation scale argument](rotation-scales.md),
the real chains from [the first and last rows](moving-period-scales.md),
and the simultaneous count from [the polynomial interval theorem](polynomial-intervals.md).
The bound counts dyadic indices, without a computable cutoff
for the largest one. It does not exclude all nontrivial cycles.
