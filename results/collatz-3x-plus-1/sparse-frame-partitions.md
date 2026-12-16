# Coordinate partitions and the distinguished subspace in three places

We give a finite optimization formula for the rational maximum in Evertse and Ferretti [EF, (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10) when each local basis consists of coordinates and possibly their sum. The same partitions give a direct reduction to semistability for small positive integer points. The finite optimization and the reduction require no Diophantine approximation theorem.

Two applications have different inputs. For fixed weights we use the published interval theorem of Evertse and Ferretti. For varying weights we isolate a much more restricted version of the assertion about separated parameters in [the manuscript on polynomially many scales](polynomial-intervals.md). The latter assertion remains a research input. The [Lean guide](sparse-frame-roots.md) specifies the boundary in each argument.

## 1. Arrangements and a finite formula

Fix $n\ge 1$, $S=\{\infty,3,2\}$ and rational coordinates $x_1,\ldots,x_n$. At each $v\in S$ take $n$ independent rows from
$$
  x_1,\ldots,x_n,\quad x_1+\cdots+x_n .
$$
Give the rows arbitrary real weights summing to zero at each place. At other places take the coordinates and zero weights. For a rational subspace $W$, the local weight $w_v(W)$ is the minimum total weight of a basis of $W^*$ selected by restriction of the local rows. Use the empty basis for zero. Write $w(W)=\sum_{v\in S} w_v(W)$.

Adjoin $z_0=-\sum_{i=1}^n x_i$ and put $z_i=x_i$ for $i>0$. This identifies the original space with
$$
  H=\{z\in\mathbb Q^E:\ \sum_{i\in E} z_i=0\},
  \qquad E=\{0,\ldots,n\}.
$$
Each local frame now consists of all the coordinates except one index $o_v$. The minus sign in $z_0$ affects neither independence nor absolute values. For $n=1$ either label of the single row may be used. Write $c_{iv}$ for the resulting weights, and give the omitted index the largest weight of any retained index. Thus
$$
  \sum_{i\in E}c_{iv}=c_{o_v,v}=\max_{i\in E} c_{iv}.
$$

For a partition $\mathcal P$ of $E$ into $d+1$ nonempty blocks define
$$
 \begin{aligned}
  W_{\mathcal P}&=\{z:\ \sum_{i\in B}z_i=0 \text{ for every } B\in\mathcal P\},\\
  M_{Bv}&=\max_{i\in B} c_{iv},\\
  G_v(\mathcal P)&=\sum_{B\in\mathcal P}M_{Bv}-c_{o_v,v},\qquad
  G(\mathcal P)=\sum_{v\in S}G_v(\mathcal P).
 \end{aligned}
$$
For $d>0$ set $D(\mathcal P)=G(\mathcal P)/d$. The single-block partition has $G=0$.

**Theorem 1.** For each $0\le d\le n$,
$$
  \max_{\substack{W\subseteq H\\\dim W=n-d}} w(W)
   = \max_{\lvert\mathcal P\rvert=d+1} w(W_{\mathcal P})
   = -\min_{\lvert\mathcal P\rvert=d+1}G(\mathcal P).                 \tag{1}
$$
In particular, the following statements hold.

* The inequalities $w(W)\le 0$ for every rational subspace of $H$ are equivalent to $G(\mathcal P)\ge0$ for every partition.
* The maximum of $w(W)/(n-\dim W)$ over proper rational subspaces equals $-\min_{d>0}D(\mathcal P)$. Among the minimizing partitions take one with as many blocks as possible. Its kernel $W_{\mathcal P}$ is the unique minimum-dimensional maximizer.
* In the original $n$ coordinates the maximizing space $T$ is given by $d=n-\dim T$ nonempty pairwise disjoint equations $\sum_{i\in B_j}x_i=0$. Their incidence matrix $A$ has an identity minor, and
$$
     \det(AA^{\mathsf T})=\prod_{j=1}^d |B_j|
       \le \min\{2^{\dim T},3^{n/3}\}.                            \tag{2}
$$

The disjoint equations themselves are the conclusion of [EF, Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55) in this setting. Formula (1) treats every dimension and provides a different proof. The optimization is finite over exact real weights. It does not assert computable comparisons for arbitrary real inputs.

### 1.1. A simultaneous choice of complementary bases

We use the following elementary linear algebra fact. For a subspace $U\subseteq\mathbb Q^E$ let an index be active if its coordinate functional on $U$ is nonzero. If $r=\dim U>0$, one can partition the active indices into $r$ nonempty classes so that **every** choice of one representative in each class determines vectors of $U$ uniquely.

To prove this, choose an active coordinate $i$ and let $K$ be its kernel in $U$. Put all active coordinates on $U$ that vanish identically on $K$ into the first class. This class contains $i$. The kernel in $U$ of every representative of this class is exactly $K$, since it contains $K$ and has codimension one. The remaining indices are precisely the active coordinates on $K$. Continue by induction. A vector vanishing on chosen representatives belongs to $K$ and vanishes on the representatives of its remaining classes, hence is zero.

For $W\subseteq H$ of dimension $n-d$ take the full space of relations
$$
  U=\{u:\ \sum_i u_i z_i=0\text{ for all }z\in W\}.
$$
It has dimension $d+1$ and contains the all-ones vector. All indices are active. Apply the fact above to obtain a partition $\mathcal P$ with $d+1$ classes. If one deletes a representative in each class, the remaining $n-d$ forms are a basis on $W$. Indeed, a relation supported on the remaining indices belongs to $U$ and vanishes on a transversal.

At each $v$ delete a highest-weight representative of every block, choosing $o_v$ itself in its own block. This choice may depend on $v$. The remaining basis belongs to the given frame, and its weight is
$$
     \sum_{i\in E}c_{iv}-\sum_{B\in\mathcal P} M_{Bv}
       =-G_v(\mathcal P).
$$
Consequently $w(W)\le-G(\mathcal P)$, with the same $\mathcal P$ at the three places.

For $W_{\mathcal P}$ the map from $\mathbb Q^E$ to $\mathbb Q^{\mathcal P}$ sending $z$ to the list of block sums is onto, by using one coordinate per block, and has kernel of dimension $n-d$. Any coordinate basis must omit at least one index in each block, due to the relation given by that block. It therefore omits exactly one. Conversely, deleting one per block leaves a basis since the deleted values are determined by the retained ones. The minimum is exactly $-G_v(\mathcal P)$ at each place. This proves (1).

### 1.2. The tie rule

For clarity, we prove the weight inequality underlying uniqueness. Fix one frame and a real $a$. Let $K_a$ be the kernel of all retained rows of weight at most $a$. Each coordinate basis on $W$ has at least $\dim(W\cap K_a)$ rows heavier than $a$, since these must distinguish all vectors in $W\cap K_a$.

A single basis attains equality at every threshold. On the current subspace choose a least-weight retained active coordinate, take its kernel and repeat there. A nonzero subspace always has an active retained coordinate since the omitted one is the negative sum of the rest. The dimension drops by one at each step. For $a$ below the chosen weight all retained rows of weight at most $a$ vanish on the current subspace. For $a$ at or above it, intersecting with $K_a$ is unchanged by passing to that kernel. Induction proves the assertion, including ties.

For $U,V\subseteq H$ we have
$$
 \dim(U\cap K_a)+\dim(V\cap K_a)
 \le \dim((U+V)\cap K_a)+\dim((U\cap V)\cap K_a).
$$
This follows from the dimension identity on $U\cap K_a,V\cap K_a$. Thus the two greedy bases on the left together have no more rows above any threshold than arbitrary bases for the two spaces on the right. Their combined cardinalities agree. For a finite list with distinct levels $a_1<\cdots<a_l$ and $N$ entries counting multiplicities, the sum is
$$
   Na_1+\sum_{j<l}(a_{j+1}-a_j)\#\{\text{entries greater than }a_j\}.
$$
This proves the weight comparison also for negative weights. Taking minima on the right and summing over the places yields
$$
        w(U)+w(V)\le w(U+V)+w(U\cap V).                         \tag{3}
$$

Let $\rho$ denote the maximum slope given by (1). Then $w(W)\le\rho(n-\dim W)$ also for $W=H$, since $w(H)=0$. If $U,V$ both maximize the slope, equality must hold at the intersection by (3) and additivity of the two codimensions. The intersection is proper. A minimum-dimensional maximizer is therefore contained in every maximizer and is unique. By (1), selecting a minimizing partition of largest cardinality realizes this tie rule. The partition into singletons shows $\rho\ge0$.

### 1.3. Equations and Euclidean height

The equation for the block containing $0$ follows from the others since the overall sum vanishes. Deleting that equation gives the stated $d$ disjoint nonempty supports in $\{1,\ldots,n\}$. Selecting one column from each support gives an identity minor of $A$, and $AA^{\mathsf T}$ is diagonal with entries $|B_j|$. For each positive integer $b$,
$$
            b\le 2^{b-1},\qquad b^3\le 3^b .
$$
The first follows by induction. For the second check $b\le3$ and use $(1+1/b)^3\le(4/3)^3<3$ thereafter. Multiplication and $\sum_j |B_j|\le n$ prove (2).

In the Euclidean projective convention of [EF, Section 6](https://doi.org/10.4007/annals.2013.177.2.4), this gives
$$
 H_2(T)^2=H_2(T^\perp)^2=\prod_j |B_j|.
$$
Indeed the row wedge is primitive by the unit minor, its squared norm is the Gram determinant, and complementary Plücker coordinates of the orthogonal complement have the same Euclidean norm. The formal statement records the primitive minor and Gram identity. This last identification with the projective height uses the usual exterior-algebra convention.

In particular, an integral vector with no nonempty vanishing subsum is outside $T$. This conclusion needs only one of the equations since $d\ge1$.

## 2. A semistable quotient at no coefficient cost

Throughout this section assume the sum of the three local weight ranges is at most one. The extended weights have the same ranges. Choose a partition $\mathcal P$ minimizing $D$ among all partitions with $d+1\ge2$ blocks. A tie need not be resolved for this part. The singleton partition gives $D(\mathcal P)\le0$.

Use coordinates and weights
$$
    y_B=\sum_{i\in B}z_i,\qquad
    \mu_v=G_v(\mathcal P)/d,\qquad
    c'_{Bv}=M_{Bv}-\mu_v .
$$
At $v$ omit the block containing $o_v$. Its peak is $c_{o_v,v}$, so the sum of the new retained weights is zero and the omitted weight is still a maximum. No range increases. For any partition $\mathcal R$ of the blocks into $k+1$ nonempty classes let $\mathcal R\circ\mathcal P$ denote the corresponding coarser partition of $E$. Taking maxima commutes with subtracting a common constant, which gives
$$
      G_{c'}(\mathcal R)
       = G_c(\mathcal R\circ\mathcal P)-kD_c(\mathcal P).          \tag{4}
$$
If $k>0$ the right side is nonnegative by minimality. If $k=0$ it is zero. By (1) the resulting system is semistable, meaning $w'(U)\le0$ for every rational subspace. All changes of variables have integer coefficients of absolute value at most one.

### 2.1. Height and signs

For $s>0$ define the logarithmic bound on a point with all coordinates nonzero by
$$
 \sum_{v\in S}\log|z_{i_v}|_v
  \le s\left(\sum_{v\in S} c_{i_v,v}-\lambda\right)
    \quad\text{for every choice }i_v\ne o_v.                    \tag{5}
$$
We use $|p|_p=p^{-1}$ and $Q=e^s$. This is equivalent to the bound $e^{-\lambda s}$ on the product of the three local maxima with the weight factor inside each maximum. On integer points the product of the other local factors is at most one.

Suppose $z_1,\ldots,z_n$ are integers with no nonempty vanishing subsum. Adjoining $z_0$ ensures that no proper nonempty subset of $E$ has sum zero. For a subset containing $0$ use its complement. Every nonempty proper set of blocks has a nonempty proper union, so the same property holds for $y$. In particular all its coordinates are nonzero.

For each place choose a retained block $B_v$. It contains only retained original coordinates at that place. Choose $i_v$ in that block maximizing $|z_i|_v$. The ordinary triangle inequality contributes at most $\log(n+1)$ at infinity, and the ultrametric inequality gives no loss at either finite place. From (5) and $\sum_v\mu_v=D(\mathcal P)\le0$,
$$
 \begin{aligned}
   \sum_v \log |y_{B_v}|_v
    &\le \log(n+1)+ s\left(\sum_v M_{B_v,v}-\lambda\right)\\
    &= \log(n+1)+ s\left(\sum_v c'_{B_v,v}-\lambda+D(\mathcal P)\right)\\
    &\le s\left(\sum_v c'_{B_v,v}-\eta\right)
 \end{aligned}                                                   \tag{6}
$$
whenever $\log(n+1)\le s(\lambda-\eta)$.

For a nonzero integer $u$, the product $|u|\,|u|_2\,|u|_3$ is the positive integer remaining after removing all powers of $2$ and $3$ from $|u|$. In particular it is at least one. If $\eta>0$, (6) therefore excludes $d=1$. The two coordinates would be opposites, with the single retained weight zero at each place. It also excludes a common omitted block at all places. Applying (6) to the same retained index at the three places would give $\sum_v c'_{Bv}\ge\eta$ for every retained block, contradicting the zero sums of weights.

For the positive expansion in [the sparse run argument](sparse-scale-bounds.md), $z_1,\ldots,z_n$ are positive. The omissions at infinity and $3$ both equal $0$. At $2$ the sum replaces one coordinate, so the omitted index differs from $0$. The quotient has a unique negative coordinate, omitted at infinity and $3$, and a different omitted coordinate at $2$. Taking the positive coordinates as the independent coordinates gives the identity frame at infinity and $3$, and the replacement of one coordinate by their sum at $2$, up to row sign. These matrices have determinant of absolute value one and logarithmic coefficient height zero. The parameter called $H'$ in the varying-systems argument equals one.

### 2.2. The cutoff in the application

Let $2\le n\le m$, let $t$ be a positive integer, and put
$$
 Q=2^{8t},\qquad s=\log Q,\qquad
 \lambda_n=\frac{1}{8192n},\qquad \eta_m=\frac{1}{16384m}.
$$
If $t\ge 2^{14}m^2$ then $4t\le s\le8t$ and
$$
    \log(n+1)\le n\le m\le \frac{s}{16384m}
                            \le s(\lambda_n-\eta_m).
$$
Consequently (5) with $\lambda=\lambda_n$ yields a semistable point of dimension $2\le d\le n$ satisfying (6) with $\eta=\eta_m$. The order of the choices matters. The quotient can depend on the weights of this one instance.

## 3. Two independent Diophantine inputs

### 3.1. Fixed systems

For the fixed-system application the weaker normalization $\sum_v \max_i c_{iv}\le1$ suffices, with zero sums on the retained rows at each place. Apply the published [EF, Theorem 2.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10) over $\mathbb Q$. We may take $R=2n$ since at most $n+1$ forms occur. All nonzero maximal determinants of the available rows have absolute value one, so $\Delta_{\mathcal L}=H_{\mathcal L}=1$. The exceptional subspace in (2.21) is defined over $\mathbb Q$ by EF, Lemma 15.2. Restricting its extremal property to rational subspaces preserves the maximum and the minimum-dimension rule. Theorem 1 identifies it uniquely from those rational properties.

For $0<\delta\le1$ this recovers the threshold $n^{1/\delta}$, the interval count
$$
  \left\lfloor 10^5\,4^n n^{10}\delta^{-2}
                \log(6n/\delta)\right\rfloor
$$
and the endpoint exponent $\delta^{-1}\log(6n)$ of EF, Theorem 1.2. The Lean premise `CanonicalIntervals` asks for this interval conclusion at a rational maximizer defined by the original row bases. The proof of the equations in Theorem 1 permits the specialization to `RationalIntervalTheorem`. No exceptional-space equations are assumed in `CanonicalIntervals`.

For example, the consequences in [the scale bounds](sparse-scale-bounds.md) give at least
$$
    \frac{2}{13}\log_2 p\,\log_2\log_2 p
$$
cyclic runs of odd inputs on a positive closed walk of the shortcut map for $p$ at or above the explicit threshold in `CanonicalIntervals.cycle`. Here the shortcut odd step is $(3x+1)/2$ and an even step is $x/2$. This bound concerns the number of runs, and allows repeated circuits. It does not by itself preclude a nontrivial cycle.

### 3.2. A restricted assertion for varying systems

The next input belongs to the [research manuscript on varying rational forms](polynomial-intervals.md), Sections 2.2 through 6. It has no assertion about exceptional subspaces. At a cap $m\ge2$ put
$$
 \begin{aligned}
  E_m&=2^{30} m^4,& M_m&=2^{72}m^8,&
      U_m&=103+\lceil\log_2(m^{13})\rceil,\\
  P_m&=4096 M_m U_m,&
      \omega_m&=4 M_m^2 E_m .
 \end{aligned}
$$
These are the manuscript parameters for $\lambda=1/(8192m)$ and $\delta=\lambda/4$. Its condition $H_{e^s}(y)\le e^{-2\delta s}$ uses $2\delta=\eta_m$ as in (6).

Call $s$ admissible at cap $m$ if $s\ge 2^{P_m}$ and there is an instance with the following properties.

* The dimension $d$ is between two and $m$. The ambient representation has $d+1$ integer coordinates of total sum zero and no nonempty proper zero subsum.
* The weights are normalized by the sum of ranges and the system is semistable. The coordinate omitted at infinity and $3$ is the same, all the other coordinates are positive, and the omission at $2$ differs.
* Inequality (5) holds for this instance with saving $\eta_m$.

**Separated-parameter input (`NoBatch`).** There are no $M_m$ admissible real numbers $s_1,\ldots,s_{M_m}$ with $\omega_m s_i\le s_j$ for all $i<j$. Each instance may use different integer points, weights and dimensions.

In this special case the reduction in Section 2 gives the precise starting conditions of the varying-systems manuscript at its formula (6). Its general quotient argument, including the height bound of EF, Proposition 17.5, is unnecessary here. The remaining no-batch assertion is external to the formal proof. It does not follow from the fixed-system interval conclusion by permitting the weights to change.

### 3.3. Counting indices from separation

For a predicate $A(s)$, say an index $b\ge0$ is occupied if some $s$ satisfying $A$ lies in $[2^b,2^{b+1})$. If $r\ge0$ and $2r\le2^w$, a forbidden $k$-tuple with separation $r$ gives at most $kw$ occupied indices. This holds even when the location of the last index is unknown. For the proof induct on $k$. If any index is occupied, take the least one $b$ and a witness $a$ there. Every witness at an index at least $b+w$ satisfies $s\ge2^{b+w}\ge ra$. Restrict the predicate to these values $s\ge ra$. A separated $(k-1)$-tuple for the restricted predicate could be prefixed by $a$, so induction applies. The discarded strip costs at most $w$ indices. The case $k=0$ has a vacuous hypothesis since an empty tuple always exists.

Here $2M_m m E_m\le 2^{U_m}$ and $2\omega_m\le (2M_m m E_m)^2$. Taking $w=2U_m$ gives at most $2M_mU_m\le P_m$ indices. Write $F$ for the set of these indices.

For $s=\log(2^{8t})$ and $j=\lfloor\log_2 t\rfloor$ we have $2^{j+2}\le s<2^{j+4}$. When $s\ge2^{P_m}$, the upper bound $s\le8t$ forces $t\ge2^{14}m^2$ since $17+\lceil\log_2 m^2\rceil\le P_m$. Thus the quotient has already absorbed the archimedean loss. Otherwise $j<P_m$. Consequently one can use the **same** set
$$
  \{0,\ldots,P_m-1\}\ \cup\
  \{\max(0,b-2):b\in F\}\ \cup\ \{\max(0,b-3):b\in F\}
$$
of cardinality at most $3P_m$ for the original positive instances of every dimension up to $m$. This is the common exceptional set required by `Positive.Scale.Cover polynomialScales`.

Under the separated-parameter input, the cycle estimate becomes
$$
   (\log_2 p)^9\le 2^{127}\log_2\log_2 p\, k^8
    \qquad(\log_2 p\ge68),
$$
where $k$ is the number of cyclic odd runs. The corresponding bound for a prefix of length $t$ requires $\log_2 t\ge68$ and $\log_2 t\ge 2\log_2\log_2(x+1)$ for its initial value $x$. The first-visit version uses ordinary time. The [Lean guide](sparse-frame-roots.md) lists the search and near-return consequences. None of the scale counts bounds the largest individual exceptional parameter.

## Sources and scope

* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), 513–590. The relevant published statements are Theorems 1.2 and 2.3, equations (2.19)–(2.21), and Lemmas 15.1–15.3.
* [*Polynomially many scales for varying rational systems of linear forms*](polynomial-intervals.md), research manuscript, Sections 2.2–6. The separated-parameter argument uses the published EF, Proposition 12.1. The extension to a simultaneous count for varying data requires its own verification.
* [*Counting odd runs by charging distinct height levels*](sparse-scale-bounds.md) gives the orbit-to-height inequalities and the growth deductions used here.
