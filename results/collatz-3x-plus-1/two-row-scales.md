# How many lengths can have two nearly equal Collatz exponent words?

Let $n\ge1$. Consider two rows of positive odd integers with
$$
       2^{e_i}x_{i+1}=3x_i+1,\qquad
       2^{f_i}y_{i+1}=3y_i+1\qquad(0\le i<n),
$$
where $e_i,f_i$ are positive integers. Require the $n$ inputs in
each row to be distinct within that row, and $x_i\ne y_i$ for
$0\le i<n$. The rows may meet at different times. The endpoints
$x_n,y_n$ need not be new. Put
$$
 s_n=\#\{0\le i<n:e_i\ne f_i\},\qquad H=\log_2(x_0 y_0),
 \qquad \alpha=\log_2 3,\quad \beta=\alpha-1,\quad \gamma=1-\beta .
$$

## Results

For integers $S\ge0$ and $b\ge4$ set
$$
\begin{gathered}
 r=S+1,\qquad \theta_b=\frac{b+1}{b-1}\beta,\qquad
 K_{b,r}=\frac{\gamma-\alpha/b}{1-\theta_b^r}
        =\frac{1-1/b}{1+\theta_b+\cdots+\theta_b^{r-1}},\\
 N=2^{12}r^2 b^r,\qquad
 D_b(S)=2^{128 N(r^2+\lceil\log_2 N\rceil)} .
\end{gathered}                                                   \tag{1}
$$
Here $0<\theta_b<1$ by $\alpha<1.585$, which follows from
$3^{1000}<2^{1585}$.

**Theorem 1.** Among all lengths $n$ and all pairs of rows as above
with
$$
             s_n\le S,\qquad H\le (K_{b,r}-1/(256b))n,          \tag{2}
$$
at most $D_b(S)$ different integers $\lfloor\log_2 n\rfloor$
occur. The starting values may vary.

As $b\to\infty$, the allowed slope approaches
$C_S=\gamma/(1-\beta^{S+1})$. Thus along any sequence of pairs
with $s_n\le S$ and $n\to\infty$,
$$
                         \liminf H/n\ge C_S .                 \tag{3}
$$
The bound in (1) counts scales. It does not locate the last one.

**Corollary 2.** For primitive positive integer Collatz cycles of
least odd period $q$ with a nonidentity rotation of the cyclic
exponent word at Hamming distance at most $S$, the number of
distinct indices $\lfloor\log_2 q\rfloor$ is at most $D_{13}(S)$.
In particular, for each $S$ there are only finitely many such
cycles up to rotation, with no restriction on the order of the
shift.

**Corollary 3.** Put $L=2^{14}\lceil 1+H\rceil$ and
$J=\max(0,\lfloor\log_7(n/L)\rfloor)$. For every $S\ge0$,
$$
                 s_n\ge(S+1)\max(0,J-D_8(S)).                 \tag{4}
$$
In particular, uniformly as $R=n/(1+H)\to\infty$,
$$
      s_n\ge\left(\frac{1}{3\log_2 7}-o(1)\right)
                 \log_2 R\,\log_2\log_2\log_2 R .             \tag{5}
$$
The local estimate (4) is effective. For a cycle and a long lag,
the starting height sum may itself be proportional to the period.
These results give no effective growing bound valid at every
period for every shift.

### Idea of the proof

A matching run gives a high power of 3 dividing the difference of
two inputs near its end, and a high power of 2 near its beginning.
We choose one time per retained run. We use the beginning only on
the last run, after selecting a suitable prefix of the trajectories.
At infinity we compare each input to the preceding selected one in
its own row, using the accumulated powers of two in the coordinates.

To compare the rows at 2 and 3 we make several copies scaled by
powers of two. A box of side $b$ loses at most $1/b$ of the
comparisons for each run. We merge nearby exponents, preserving
this bound. The rank of the short integer relations between the
box generators controls both the merging distance and the number
of systems of linear forms.

We apply the interval theorem of Evertse and Ferretti twice. Its
distinguished exceptional space in the first application has
bounded height. A point in that space forces an unusually high
3-adic order in a short sum of powers of two. The second application
counts those scales, with a distinguished space ruled out by the
separation of the remaining powers of two.

## 1. A uniform interval count

Set
$$
 A_*=2^{12Nr},\qquad n_0=A_*^2,\qquad
 \omega=\frac{1}{2^{22}br^2}\ge\frac1{N^2}.
$$
First consider $n\ge n_0$. We use J.-H. Evertse and R. G. Ferretti,
[*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4),
Annals of Mathematics **177** (2013), 513–590,
[Theorem 2.3, pp. 519–522](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=7).
Here are the specialization and its count.

In dimension $2\le l\le N$ take rational linear forms $L_{iv}$
for $1\le i\le l$ at the places $v\in\{\infty,2,3\}$,
with determinant $\pm1$ at each place. Elsewhere take coordinates.
The forms used will be coordinates, the sum of all coordinates,
or
$$
                            X_i-2^c X_j .
$$
For the count assume all the integer exponents $c$ in a system
are of the form $\mathbf h\cdot\mathbf d$ with the **same**
$\mathbf d\in\mathbb Z^r$, and have
$\|\mathbf h\|_\infty\le b$, $\mathbf h\in\mathbb Z^r$,
$|c|\le A_*$. The choice of $\mathbf d$ is unrestricted.

Let $W$ be an integral vector with all form values at the three
places nonzero. Use $|p|_p=p^{-1}$. Assume
$$
 \left|n^{-1}\log_2|L_{iv}(W)|_v\right|\le3N,\qquad
 \Pi=\prod_{v=\infty,2,3}\prod_i|L_{iv}(W)|_v
                            \le2^{-n/(8N^2)} .                \tag{6}
$$
Round the normalized logarithms up to multiples $l_{iv}$ of
$1/(64N^3)$. The sum is at most $-1/(16N^2)$, since there are
at most $3N$ rounding errors. For these three places put
$$
 \bar l_v=l^{-1}\sum_i l_{iv},\qquad
 c_{iv}=(l_{iv}-\bar l_v)/(32N),\qquad
 Q=2^{32Nn},\qquad\delta=1/(512N^4).
$$
All other weights are zero. The weights sum to zero at each place
and $\sum_v\max_i c_{iv}\le3(6N+1)/(32N)<1$. By integrality
outside the three places the twisted height satisfies
$$
 \mathcal H_{\mathcal L,\mathbf c,Q}(W)
    =\prod_v\max_i\big(|L_{iv}(W)|_v Q^{-c_{iv}}\big)
    \le2^{n\sum_v\bar l_v}\le Q^{-\delta}.
$$
In the notation of the cited paper take $R_{\mathcal L}=4N$ as
an upper bound for the number of distinct forms. The local
determinants give $\Delta_{\mathcal L}=1$. Expanding all minors
at infinity and using the ultrametric bound at 2 gives
$\mathcal H_{\mathcal L}\le N!\,2^{2NA_*}$, since coefficients
are integral at other finite places. In particular
$$
 Q\ge\max(\mathcal H_{\mathcal L}^{1/R_{\mathcal L}},l^{1/\delta}).
$$

For each system and rounded list, Theorem 2.3 gives a proper
rational subspace $T$. All $Q$ as above with $W\notin T$ lie in
at most
$$
   \left\lceil10^5\,4^l l^{10}\delta^{-2}
         \ln(3\delta^{-1}R_{\mathcal L})\right\rceil
$$
intervals $[Q_j,Q_j^{\,\Omega})$, where
$\Omega=\delta^{-1}\ln(3R_{\mathcal L})$ and $\ln$ is natural.
The count is below $2^{4N}$ and $\Omega<2^N$ for $N\ge2^{14}$.
Each interval meets at most $2+\log_2\Omega$ dyadic indices
of $n$, since $\log_2 Q=32Nn$.

To count systems, there are at most $N$ dimensions and
$(4N^2)^{3N}$ choices of the types of forms and their variable
indices. The vectors $\mathbf h$ have at most
$(2b+1)^r\le N^2$ possible values, so specifying them costs at
most $(N^2)^{3N}$ choices. Fix a basis of the span over $\mathbb Q$
of the specified vectors chosen from those vectors. Knowing the
values $\mathbf h\cdot\mathbf d$ on the basis determines all the
exponents. This takes at most $(2A_*+1)^r$ choices even when
$\mathbf d$ is unbounded. There are at most $(400N^4)^{3N}$
rounded lists for each system. Multiplying gives
$$
 N (4N^2)^{3N}(N^2)^{3N}(2A_*+1)^r(400N^4)^{3N}
                      \le 2^{64N(r^2+\lceil\log_2 N\rceil)} .
$$
Consequently, over all the systems just described, (6) outside
the respective $T$ accounts for at most
$$
                         2^{80N(r^2+\lceil\log_2 N\rceil)}   \tag{7}
$$
dyadic indices.

We also use two facts about $T$ from the same paper.

* If $|c|\le a$ in all the difference forms, then
  $H_2(T)\le(\sqrt N\,2^{2a})^{4^l}$ by
  [Proposition 17.5, p. 579](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=67)
  and p. 522. Indeed the Euclidean height of each form is at most
  $\sqrt N\,2^{2a}$ after clearing powers of two. A proper rational
  subspace lies in a hyperplane given by a nonzero integer equation
  whose coefficients have absolute value at most its Euclidean
  height. To see this, expand a maximal minor of a basis augmented
  by the candidate vector, using the primitive Plücker coordinates
  of the basis for the coefficients. Their Euclidean norm is
  $H_2(T)$ by §6 of the paper. Take a coordinate equation if $T=0$.
* If the forms are coordinates and the sum of all coordinates,
  [Lemma 15.3, p. 567](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55)
  puts $T$ in a hyperplane defined by the vanishing of a nonempty
  subsum of coordinates.

## 2. Choosing the last run and separating the times

For either row $z=x,y$ write $H_z(t)=\log_2 z_t$ and let $P_z(t)$
be its exponent sum before $t$. For $0\le i<j\le n$,
$$
 \begin{aligned}
 H_z(j)-H_z(i)
    &=\alpha(j-i)-P_z(j)+P_z(i)
               +\sum_{k=i}^{j-1}\log_2(1+1/(3z_k))\\
    &\le\beta(j-i)+2\log_2(n+1).
 \end{aligned}                                                 \tag{8}
$$
Distinctness bounds the sum by $(1+\ln n)/(3\ln2)$.
By (2) and (8), $H_z(t)\le2n$ and $P_z(t)\le3n$.

There are at most $r$ maximal nonempty matching runs $[a_i,f_i^*)$.
Remove those shorter than $32r\omega n$. Together with the
mismatches, the omitted length is at most $\xi n$, where
$$
                    \xi=S/n+32r^2\omega\le33r^2\omega .
$$
For a remaining run put
$$
        G_i=(1-1/b) f_i^*-(1+1/b)\beta a_i .
$$
There is a run $j$ with
$$
                         G_j\ge K_{b,r}(1-\xi)n.              \tag{9}
$$
In fact, close all the gaps and translate the runs to start at
zero and follow each other. This decreases each $G_i$ by
$(\gamma-\alpha/b)$ times the removed length before that run.
Writing $G=\max_i G_i$ for the original runs, successive new
endpoints obey $F_i\le G/(1-1/b)+\theta_b F_{i-1}$ with $F_0=0$.
The final endpoint is at least $(1-\xi)n$. Iteration gives (9).

Keep just the runs up to and including $j$. Put
$$
 s_i=a_i-v_3(y_{a_i}-x_{a_i}),\qquad
            v_3(y_t-x_t)=t-s_i\qquad(a_i\le t<f_i^*).         \tag{10}
$$
Each difference is nonzero, and a matching step multiplies it by
3 divided by a power of two. Sort the $s_i$ and join successive
ones at distance at most $\omega n$ into clusters of width at most
$r\omega n$. In each cluster retain just the run of largest right
endpoint. In particular $j$ survives. This operation loses at most
$r\omega n$ per cluster from the union of the intervals
$[s_i,f_i^*)$, since the chosen interval reaches farthest right.
Renumber the retained runs in time order from $1$ to $m\le r$.
Then $G_m=G_j$ in the old numbering and
$$
           \sum_{i=1}^m(f_i^*-s_i)\ge f_m^*-\xi n-r^2\omega n.
$$

In each retained run except the last, choose a time $t_i$ in its
last $\lfloor16r\omega n\rfloor$ positions. Choose $t_m$ in the
first $\lfloor16r\omega n\rfloor$ positions of the last run.
Require $t_i\ge1$ and distance at least $\omega n$ from all the
retained $s_j$ and the previously chosen times. At most
$1+2r(2\omega n+1)$ integers are forbidden at any choice, so
this is possible. All $2m$ numbers $s_i,t_i$ are separated by at
least $\omega n$. Also $3\nmid x_{t_i}y_{t_i}$ by the incoming
step. Subtracting the unused tails from the preceding sum yields
$$
           \sum_i(t_i-s_i)\ge t_m-\xi n-17r^2\omega n
                             \ge t_m-50r^2\omega n .           \tag{11}
$$

## 3. The powers of two

Put $d_i=|P_y(t_i)-P_x(t_i)|$ for $i\le m$ and pad with zeros to
a vector $\mathbf d\in\mathbb Z^r$. With integer coefficients form
$$
    V=\left\{\sum_{i=1}^m k_i d_i:0\le k_i<b\right\},\qquad
    V^+=\left\{\sum_{i=1}^m k_i d_i:0\le k_i\le b\right\}.
$$
We first find a gap among the pairwise distances of $V^+$.
Set $R_j=2^{6Nj}$ for $0\le j\le r+1$. Let $\mathcal V_j$ be
the rational span of all $\mathbf h\in\mathbb Z^r$ with
$\|\mathbf h\|_\infty\le b$ and $|\mathbf h\cdot\mathbf d|\le R_j$.
These spaces are nested, so for some $0\le j\le r$ we have
$\mathcal V_j=\mathcal V_{j+1}$. Put
$$
             a=2^N R_j,\qquad A=R_{j+1}=2^{5N}a\le A_* .
$$
Every distance in $V^+$ at most $A$ is at most $a$. Indeed the
corresponding difference of coefficient vectors belongs to
$\mathcal V_j$. Choose a basis of dimension $k\le r$ from the
generators at level $j$. Solving on a nonsingular $k$-column
minor expresses the difference vector in this basis with each
coefficient at most $k!b^k$ in absolute value by Cramer's rule.
The denominator has absolute value at least 1. Thus its scalar
product with $\mathbf d$ has absolute value at most
$r\,r! b^r R_j\le 2^N R_j$, as required. The zero-dimensional case
is immediate.

Distance at most $a$ on $V^+$ is now an equivalence relation,
since $2a<A$. Classes have diameter at most $a$ and distinct
classes are separated by more than $A$. Choose a representative
from $V$ of every class meeting $V$ and let $U$ be the set of
these representatives.

**Boundary estimate.** For each $i$, all but at most $|U|/b$ of
the $u\in U$ have a representative $u'\in U$ with
$$
                             |u+d_i-u'|\le a .                \tag{12}
$$
To prove it, call a class meeting $V$ bad if its representative
fails (12). There are no bad classes if $d_i\le a$. In any bad
class, every representation of each of its members in $V$ must
have $k_i=b-1$. Otherwise increasing $k_i$ by 1 would give a point
of $V$ in the class of $u+d_i$, since both translated points lie
in $V^+$. From a bad representative $u$ take the $b$ points
$u-td_i$, $0\le t<b$. They belong to $V$ and lie in distinct
classes since $d_i>a$. Lists from different bad classes cannot
meet the same class. If $u-td_i$ and $v-wd_i$ are in the same
class with $t<w$, then $v-(w-t)d_i$ is in the class of $u$ but
has a representation with $k_i<b-1$. The case $w<t$ is symmetric,
and $t=w$ identifies the starting classes. Thus there are at most
$|U|/b$ bad representatives, proving the estimate.

## 4. One vector at three places

For $u\in U$, $1\le i\le m$, $z=x,y$, take the integer coordinates
$$
                 W_{z,i,u}=3^{n-t_i}2^{u+P_z(t_i)}z_{t_i}.
                                                               \tag{13}
$$
The dimension is $l=2m|U|\le2rb^r\le N$. At infinity, for each
row and each $u$, keep the first coordinate and replace each
later one by $W_{z,i,u}-W_{z,i-1,u}$. For the finite places use
the following comparison at position $i$.

Call the row with larger $P_z(t_i)$ the high row $h$, breaking
ties arbitrarily, and the other one $l'$. Keep the coordinates
in row $l'$. For each $u$ satisfying (12), use in row $h$
$$
                  W_{h,i,u}-2^{u+d_i-u'}W_{l',i,u'} .          \tag{14}
$$
Keep all unpaired coordinates. At 3 make this comparison at
every $i$. At 2 make it only at $i=m$ and keep coordinates
elsewhere. Each exponent $u+d_i-u'$ has absolute value at most
$a$ and equals $\mathbf h\cdot\mathbf d$ with
$\|\mathbf h\|_\infty\le b$ by the definitions of $V,V^+$.
All three systems have determinant $\pm1$ by triangularity.

With coordinates at all places the contribution per entry would
be $z_{t_i}$, since this input is prime to 6. The ratio of each
infinite-place difference to its current coordinate is positive
and satisfies
$$
 1-\prod_{k=t_{i-1}}^{t_i-1}(1+1/(3z_k))^{-1}
       \le n\,2^{-m_{z,i}},\qquad
 m_{z,i}=\min_{t_{i-1}\le k<t_i}H_z(k).
$$
By (8), $H_z(t_i)-m_{z,i}\le\beta(t_i-t_{i-1})+2\log_2(n+1)$.
Summing from the first selected input in each row bounds the
base-two log of the product per $u$ before the nonarchimedean
comparisons by
$$
                      H+2\beta t_m+6r\log_2(n+1).
$$

In (14) both terms have the same powers of 2 and 3 outside the
actual row inputs. Relative to the replaced coordinate at 3, the
gain is a factor $3^{-(t_i-s_i)}$ by (10). At 2 the remaining
$f_m^*-t_m$ matching steps make $y_{t_m}-x_{t_m}$ divisible by
$2^{f_m^*-t_m}$ by subtraction. Both inputs are odd, so the factor
at 2 is at most $2^{-(f_m^*-t_m)}$. This comparison is valid also
for negative $u+d_i-u'$.

By the boundary estimate, each comparison contributes for at least
a fraction $1-1/b$ of the indices. From (11) the final product
$\Pi$ therefore satisfies
$$
 \begin{aligned}
 \frac{\log_2\Pi}{|U|}
 &\le H+2\beta t_m+6r\log_2(n+1)
         -(1-1/b)\left(\alpha\sum_i(t_i-s_i)+f_m^*-t_m\right)\\
 &\le H-G_m+6r\log_2(n+1)+100r^2\omega n\\
 &\le H-K_{b,r}n+6r\log_2(n+1)+133r^2\omega n
       \le -n/(512b).                                         \tag{15}
 \end{aligned}
$$
For the second line use $t_m-a_m\le16r\omega n$,
$50\alpha<80$ and $(1+1/b)\beta<1$.
For the last line use (9), $K_{b,r}\le1$, (2), and
$6r\log_2(n+1)\le n/(1024b)$ for $n\ge n_0$.

We have $u\le3brn$, $P_z(t_i)\le3n$, $H_z(t_i)\le2n$. Thus
coordinates are below $2^{2Nn}$. All form values in this
application are nonzero integers of absolute value below
$2^{3Nn}$. For (14) this follows by factoring out the common
powers from (13). This proves the individual bounds in (6), and
(15) proves the product bound there. By (7) it remains to treat
points in the distinguished subspaces $T$.

## 5. What happens inside the distinguished subspace

If $W\in T$, §1 gives a nonzero integer linear equation on its
coordinates with coefficients of absolute value at most
$$
                           B=(\sqrt N\,2^{2a})^{4^N}.
$$
Group this equation by $i$ and write
$y_{t_i}=x_{t_i}+(y_{t_i}-x_{t_i})$. It becomes
$$
            \sum_i 3^{n-t_i}
               \big(U_i x_{t_i}+V_i(y_{t_i}-x_{t_i})\big)=0. \tag{16}
$$
Each $U_i$ contains the original contributions from both rows,
and $V_i$ those from the second row alone. They are sums of at
most $N$ terms $b'2^e$ with integer $|b'|\le B$ and
$e=P_z(t_i)+u$. For fixed $i$, the exponents lie in
$\min(P_x(t_i),P_y(t_i))+V^+$.

Group each sum by the translated classes of §3. Within each
class extract its least power of two present and combine the
other factors into an integer coefficient. Discard zero
coefficients. The remaining terms in any list satisfy
$$
     b_j 2^{e_j},\quad 0<|b_j|\le NB2^a<2^{A-1},\qquad
                              |e_j-e_k|>A\quad(j\ne k).       \tag{17}
$$
Indeed $\log_2 N+a+4^N(2a+\tfrac12\log_2 N)<2^{5N}a-1$.
Every nonempty subsum has a unique term of least 2-adic order,
so cannot vanish. At least one list is nonempty. If any
second-row coefficient of the original equation is nonzero,
use the corresponding $V_i$ since distinct representatives
remain separated after translation by $P_y(t_i)$. Otherwise
use some $U_i$ from the first row.

The individual nonzero terms in (16), after splitting the
parentheses, have 3-adic orders
$$
                 n-t_i+v_3(U_i),\qquad n-s_i+v_3(V_i)
$$
by (10). The base orders are separated by at least $\omega n$.
If every nonempty list had valuation below $\omega n/2$, there
would be a unique least order. Hence some nonempty list satisfies
$$
                 v_3\left(\sum_j b_j2^{e_j}\right)\ge\omega n/2 .
                                                               \tag{18}
$$
This is impossible for one term by (17), $A\le A_*$ and
$n\ge A_*^2$.

Use §1 a second time with the integer point $(b_j2^{e_j})_j$.
Use coordinate forms at infinity and 2, and at 3 replace the
first coordinate by the sum of all coordinates. All values are
nonzero. The individual bounds in (6) follow from
$e_j\le(3br+3)n$, $\log_2|b_j|\le A_*$ and the triangle inequality
for the ordinary absolute value of the sum. The product satisfies
$$
           \Pi\le2^{(N+1)A_*}\,3^{-\omega n/2}
                                    \le2^{-n/(8N^2)} .
$$
Indeed the coordinate product is at most $\prod_j|b_j|$, and
the replacement at 3 costs at most $|b_1|$ times the factor in
(18). The last inequality follows from $\omega\ge1/N^2$ and
$n\ge A_*^2$. By §1 the distinguished space here requires a
nonempty zero subsum, impossible by (17). The coefficients $b_j$
are entries of the point, so the uniform count (7) applies
without enumerating them.

For $n<n_0$ there are at most $24Nr$ indices. Adding the two
bounds (7) gives
$$
             24Nr+2\cdot2^{80N(r^2+\lceil\log_2 N\rceil)}
                                                    < D_b(S).
$$
This proves Theorem 1 and hence (3).

## 6. Cycles and the local growth estimate

Let $m$ be the minimum odd input of a primitive positive cycle,
$p$ the total exponent and $q$ the least odd period. The step
equations give $p\le2q$ and
$$
       \frac1{16p^{15}}\le p\ln2-q\ln3\le\frac q{3m},
                \qquad m\le 2^{18}q^{16},
$$
using the [bound for two logarithms](approximations.md).
For a nonidentity shift $h$ put $d=\min(h,q-h)$. The cyclic
mismatch counts at $h$ and $d$ agree. Take $n=q$ and use full
laps starting at $m$ and at the input $d$ steps later. The
distinctness conditions hold by primitivity. With $b=13$, for
$q\ge n_0$, (8) gives
$$
 \frac Hq\le \frac\beta2+
       \frac{36+32\log_2 q+2\log_2(q+1)}q
       <0.2926<\gamma-\alpha/13-1/(256\cdot13)
       \le K_{13,r}-1/(256\cdot13).
$$
Thus these indices are included in the large-length part of
Theorem 1. All smaller indices were already counted. For bounded
$q$ there are finitely many exponent words since $p\le2q$. Each
has a unique possible fixed point because the affine multiplier
$3^q/2^p$ differs from 1. This proves Corollary 2.

For (4) use the disjoint intervals $[a,7a)$ with $a=7^jL$ and
$0\le j<J$. At their starts (8) with length $a$ gives
$$
    H_x(a)+H_y(a)\le H+2\beta a+4\log_2(a+1)<1.18a
                 <6a\big(K_{8,r}-1/(256\cdot8)\big).
$$
Here $a\ge2^{14}(1+H)$ and $K_{8,r}\ge\gamma-\alpha/8$.
The lengths $6a$ have distinct dyadic indices. At most $D_8(S)$
of the intervals can have at most $S$ mismatches, proving (4).

For fixed $b$ and $r\to\infty$, (1) gives
$$
               \log_2\log_2 D_b(r-1)=r\log_2 b+O_b(\log r).
$$
For example, put $u=\log_2\log_2 J$ and take
$r=\lfloor(u-6\log_2 u)/3\rfloor$ for sufficiently large $J$.
Since $\log_2 D_8(r-1)=O(r^4 8^r)$, this gives
$D_8(r-1)\le\sqrt J$ for all large $J$. Now $J=\log_7 R+O(1)$,
so (4) gives (5).

The same count in Corollary 2 gives a statement about the rarity
of small cyclic distances. For any $r\ge1$ with
$D_{13}(r-1)\le\sqrt J$, among indices $1\le j\le J$ at most
$\sqrt J$ contain even one cycle with $2^j\le q<2^{j+1}$ and a
nonidentity rotation with fewer than $r$ mismatches. One may take
$r=\lfloor(u-6\log_2 u)/\log_2 13\rfloor$ for large $J$.

## Sources and scope

* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the
  Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4),
  Annals of Mathematics **177** (2013), 513–590. The proof uses
  Theorem 2.3, Lemma 15.3 and Proposition 17.5 with the
  normalization in §2 of the published article.
* [Two logarithms with a uniform constant](approximations.md) and
  the [Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean)
  give the bound on the minimum used only for the cycle application.
* The [fixed-distance question](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-finite-exceptions.md)
  and the [effective growth question](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md)
  appear in the Armstrong research notebook. These are versioned
  AI-assisted research notes. Corollary 2 addresses the former.
  The bound on the number of scales does not answer the latter.
* [Short lags in the odd-step word](odd-lag-growth.md) uses a
  different interval argument for short lags. The two-row proof
  here permits arbitrary starting positions. This is a paper
  proof pending independent review and formal verification.
