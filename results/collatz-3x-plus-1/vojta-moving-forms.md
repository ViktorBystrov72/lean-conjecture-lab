# Moving rational frames and a truncated higher abc inequality

All height inequalities in this note are conditional on **V**, the effective truncated Vojta inequality for rational points specified below. Its source is a December 2026 research manuscript. We have not verified that manuscript or its formal developments. The unconditional arithmetic inputs here include two published results of Evertse and Ferretti (EF). The argument below is a research draft.

For a primitive zero sum of $r\ge3$ nonzero rational integers $z_i$ with no nonempty proper zero subsum, write $h=\log\max_i|z_i|$ and $M_p=\sum_i\nu_p(z_i)$. We obtain, under V, for every rational $\epsilon>0$,
$$
 h\le(1+\epsilon)\sum_p
       \min\left(M_p,\binom{r-1}{2}\right)\log p+C_{r,\epsilon}. \tag{1}
$$
The constant is computable. There is no further exceptional set. In particular the cap on the **total** order at each prime is independent of the tolerance. The proof permits selection of an arbitrary finite set of primes for each point. It first bounds the loss at the selected primes and then chooses them by their orders.

The main inequality allows the forms themselves to vary. The number of available rational frames is bounded, and the price of their logarithmic height is linear. Its proof uses a variable subspace and a second parameter for all the frames. When the frame varies on a subvariety, the derivative at a place where the frame is $A$ has to differentiate the whole map $U\mapsto AU$ including its dependence on $A$. A large norm is required only on the kernel of the projection to the frame parameters.

## 1. Input and notation

Use natural logarithms and $|p|_p=p^{-1}$. For a rational projective point $x$ let $h(x)$ be the logarithmic height using maximum norms. Use primitive Plücker coordinates for $h(U)$ on a Grassmannian. Write $h^*(A)$ for the projective height of the list of entries of a rational matrix together with $1$.

**Input V.** For a smooth projective integral variety $Y$ over $\mathbb Q$, a reduced divisor $D$ with geometric simple normal crossings, a big line bundle $\mathcal A$, fixed suitable models outside a finite set $S_0$ containing infinity, height presentations and a rational $\alpha>0$, one can compute a proper closed subset containing $D$ and a constant $C$ such that off that subset at rational points $P$,
$$
 h_{K_Y+D}(P)\le N_{S_0}^{(1)}(D,P)+\alpha h_{\mathcal A}(P)+C. \tag{2}
$$
The count includes $\log p$ once if the reduction meets $D$ at a prime $p\notin S_0$, even at crossings. A presentation of a line bundle is a difference of generated bundles with lists of generators, with height the difference of the projective heights. This is the rational-point projective case of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A, pp. 2–3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). We do not need to prescribe a constant.

Fix integers $n\ge2$, $a\ge0$. Take arbitrary $A_1,\ldots,A_a\in\mathrm{GL}_n(\mathbb Q)$, write $A_0=I_n$ and put
$$
    H=1+\sum_{j=1}^a h^*(A_j).
$$
For any finite set $\mathcal P$ of primes put $S=\mathcal P\cup\{\infty\}$ and $L=\sum_{p\in\mathcal P}\log p$. At $v\in S$ choose any one frame $A_{j(v)}$, writing its rows as $L_{iv}$. Choose real weights $b_{iv}$. Elsewhere take coordinates and weights zero. Assume only
$$
 \sum_{i,v} b_{iv}=0,\qquad
 B=\sum_v (\max_i b_{iv}-\min_i b_{iv}).
$$
For $x\in\mathbb Q^n\setminus\{0\}$ and a rational subspace $U$ use
$$
 \mathcal H_b(x)=\prod_v\max_i\left(|L_{iv}(x)|_v e^{-b_{iv}}\right),
 \qquad w(U)=\sum_v\min_I\sum_{i\in I} b_{iv}.
$$
The minimum is over bases of $U^*$ obtained from those rows by restriction, with $w(0)=0$. Write $T$ for the proper subspace maximizing $w(T)/(n-\dim T)$ with minimum dimension in case of ties. It is unique and rational by [EF, (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10). In applying EF we may subtract the local means and divide the weights by $\max(1,B)$. This leaves the maximizing subspace unchanged.

**Theorem 1, conditional on V.** For every rational $\eta>0$ one can compute $C(n,a,\eta)$ such that for every choice above and every $x\notin T$,
$$
         -\log\mathcal H_b(x)\le
              \frac{n-1}{2}L+\eta B+C(n,a,\eta)H.               \tag{3}
$$
The same constant works for all finite sets of primes and all assignments of frames at their places. In particular if $b_{iv}=c_{iv}\log Q$, $\sum_v\operatorname{range}_i(c_{iv})\le1$ and $\mathcal H_b(x)\le Q^{-\lambda}$ for rational $\lambda>0$, then $x\in T$ as soon as $\log Q>C'(n,a,\lambda)(H+L)$. This gives a computable last bound relative to the input height and prime cost. The [unconditional polynomial bound on the number of scales](polynomial-intervals.md) has a fixed set of three places.

## 2. Reduction and a rounding that preserves the chosen line

Center the weights at each place. Their means sum to zero, so this does not affect $\mathcal H_b$ or any $w(U)$. Now $\sum_v\max_i|b_{iv}|\le B$. Constants in $O_{n,a}(\cdot)$ are effective throughout.

### 2.1. Quotient by the individual space $T$

Let $d=n-\dim T$. By [EF, Proposition 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=67), $h(T)=O_n(H)$. Indeed the logarithmic Euclidean height of every row is at most $H+\frac12\log n$, and EF multiplies that bound by at most $4^n$. Choose a coordinate complement of $T$ by a nonzero pivot minor and use the resulting projection $\pi:\mathbb Q^n\to\mathbb Q^d$. Its entries have height $O_n(H)$ by the ratios of Plücker coordinates. Take the identity when $T=0$.

At $v\in S$ choose a weight-minimizing basis $I$ on $T$. For $j\notin I$ use
$$
  L'_{jv}=L_{jv}-\sum_{i\in I} a_{ji} L_{iv},\qquad
                 L_{jv}|_T=\sum_{i\in I}a_{ji}L_{iv}|_T .
$$
View these forms on the complement and keep the original $b_{jv}$ on the remaining rows, **without** any further centering. Off $S$ use quotient coordinates and zero weights. These forms are a basis. When $a_{ji}\ne0$, basis exchange gives $b_{iv}\le b_{jv}$. Consequently this row change, with pivots retained, preserves the spans of the rows below each weight threshold. It preserves the minimum basis weight on every $W\supseteq T$ by greedy selection. The new rows vanish on $T$, so a basis on $W$ must contain all pivot rows and then a basis on $W/T$. Thus
$$
       w'(W/T)=w(W)-w(T)\le0,                                    \tag{4}
$$
using maximality and $w(T)\ge0$, including $W=\mathbb Q^n$. Also $\sum_v\max_j|b'_{jv}|\le B$.

There are at most $(a+1)2^n$ possible quotient frames on $S$, indexed by the original frame and its pivot subset. Cramer's rule bounds the sum of their $h^*$ heights and those of the coefficient lists $(a_{ji})$ by $O_{n,a}(H)$. The row exchange inequality and the ultrametric inequality give
$$
       \log\mathcal H'_{b'}(\pi x)\le
                       \log\mathcal H_b(x)+O_{n,a}(H).           \tag{5}
$$
In fact the norm increases at a finite place in $S$ by at most $\max(1,\max_{ji}|a_{ji}|_v)$, and at infinity by at most $n$ times this. Group the places by their coefficient list and bound each sum of positive logarithms by the height of that list. Off $S$ use the height of $\pi$. This grouping avoids a term proportional to $|\mathcal P|H$.

Below drop primes and write $E=\mathbb Q^d$, $y=\pi x\ne0$, with $A_0=I_d$ and $A_1,\ldots,A_e$ the available quotient frames. We keep $H$ from §1, so $e=O_{n,a}(1)$ and $1+\sum_j h^*(A_j)=O_{n,a}(H)$. We use only (4) and the bound $B$ on the sum of the maximum absolute weights.

### 2.2. Adapted integral structures

At each $p\in\mathcal P$ put
$$
 \sigma_p=\log\max_i\left(|L_{ip}(y)|_p e^{-b_{ip}}\right),
 \quad
 \widetilde b_{ip}=
       \left\lfloor\frac{b_{ip}+\sigma_p}{\log p}\right\rfloor\log p.
$$
Set $\sigma_\infty=-\sum_{p\in\mathcal P}\sigma_p$ and $\widetilde b_{i\infty}=b_{i\infty}+\sigma_\infty$. Elsewhere use zero. With $s_{iv}=\exp(-\widetilde b_{iv})$ use the norm of the list $(s_{iv}|L_{iv}(z)|_v)_i$, Euclidean at infinity and maximum at finite places. The finite unit balls are lattices. For $y$ each modified norm on $\mathcal P$ is exactly one. Indeed $\log|L_{ip}(y)|_p$, when finite, is an integral multiple of $\log p$ at most $b_{ip}+\sigma_p$, with equality for a maximizing row. Thus at this line the rounding incurs no loss. On any exterior vector of rank $r$ the modified norm is at least $e^{-r\sigma_v}$ times the unrounded norm using $b_{iv}$, since all the roundings are down. In products this scalar disappears. In particular no bound on the sizes of $\sigma_v$ is needed.

Use the lattice $\Lambda\subset E$ defined by the finite unit balls, its intersections with rational subspaces, and induced quotient lattices with real quotient Euclidean norms. The completions of $\Lambda$ are the prescribed local lattices by the Chinese remainder theorem, applied between $m\mathbb Z^d$ and $m^{-1}\mathbb Z^d$ for a common integer $m$. Write
$$
 D_b(U)=-\log\operatorname{covol}(\Lambda_U)
       =-\sum_v\log\|\omega_U\|_v,\qquad D_b(0)=0
$$
for any nonzero rational top exterior vector $\omega_U$ in $U$. This follows by using a global lattice basis, then the product formula. Degrees are additive for a subspace and the induced quotient. We have
$$
 \begin{aligned}
 D_b(\mathbb Q y)&\ge-\log\mathcal H_b(y)-\tfrac12\log d,\\
 D_b(U)&\le d B-h(U)+O_{n,a}(H),\\
 D_b(U)&\le w(U)+O_{n,a}(h(U)+H).
 \end{aligned}                                                     \tag{6}
$$
The first line uses the exact rounding just proved. For the upper bounds use unrounded norms. The second line follows by applying the inverse exterior matrices locally and summing logarithmic operator bounds, grouped by frame as in §2.1. For the last line take primitive Plücker coordinates for $U$. At each place in $S$ retain just a nonzero minor of minimum weight on $U$. There are at most $(e+1)2^d$ distinct such rational evaluations, each of height at most $h(U)+O_n(1+h^*(A_j))$ by expanding the determinant. Over all places assigned to the same evaluation the sum of its negative logarithmic parts is at most its height. Off $S$ the primitive integral vector has maximum norm one. This proves (6), including the asserted independence of the number of primes. In particular $D_b(E)\le O_{n,a}(H)$ by (4).

## 3. Tangent volumes with a varying first factor

We use $\operatorname{Hom}(U,E/U)$ with the Hilbert–Schmidt norm at infinity and the lattice of maps between the two unit lattices at finite places. These are the tangent structures for $\operatorname{Gr}(r,E)$, with $0<r<d$, for the norms from §2.2.

Let
$$
 X=\operatorname{Gr}(r,E)\times(\mathbb P^1)^m,\qquad m=e d^2.
$$
On the open of finite entries and invertible matrices, write a point as $(U,A)$ with $A=(A_1,\ldots,A_e)$. Take an integral closed subvariety $Z$ meeting this open, and let $b=\dim Z>0$. All constants for this step may depend on $Z$. We work on a smooth dense open. At a rational point $P=(U,A)$ on it, put
$$
       K_P=\ker\left(T_PZ\longrightarrow\mathbb Q^m\right)
           \subseteq\operatorname{Hom}(U,E/U).
$$
The map is projection to the differentials of the affine matrix entries. A subspace of a normed space always uses its induced norms and lattices.

**Lemma 2, conditional on V.** For every rational $\alpha>0$, off a computable proper closed subset of $Z$ one has
$$
 \log\operatorname{covol}(\Lambda_{K_P})
       \le L+\alpha h(U)+C(Z,\alpha)
                    \left(1+\sum_{j=1}^e h^*(A_j)\right).        \tag{7}
$$
The choices of $\mathcal P$, the frame used at each place and the weights are arbitrary. The only conditions on the weights of the metrics here are integrality in units of $\log p$ at finite places and use of the ordinary structure outside $S$.

### 3.1. Local structures on the whole tangent space

At $v$ use the differential of the map
$$
       \phi_{j(v)}:(U,A)\longmapsto(A_{j(v)}U,A),
$$
with $j(v)=0$ outside $S$. This is an isomorphism on the open under consideration. In its target use the weighted **coordinate** structures on the first factor with scales $s_{iv}$, and the standard structures on the affine differentials of the second factor. Take the orthogonal direct sum at infinity and the direct sum lattice at finite places. Pull this structure back by $d\phi_{j(v)}$ and restrict to $T_PZ$.

On $K_P$ this agrees with the given tangent structure. Indeed $dA_j$ is zero in every such direction, and $A_j$ identifies the original normed space at this place with the weighted coordinate space. The projection to $\mathbb Q^m$ has norm at most one and takes the finite unit lattices into the standard ones. The image under this projection of the global lattice in $T_PZ$ is therefore an integer lattice in its real span. Its Euclidean covolume is at least one by the nonzero integral exterior vector of a basis, and its quotient covolume is at least as large. Hence
$$
      \log\operatorname{covol}(\Lambda_{K_P})
            \le\log\operatorname{covol}(\Lambda_{T_PZ}).         \tag{8}
$$
The kernel is saturated, and the global lattices are defined by finitely many conditions different from the usual ones in a rational basis. In (8) the derivative in the full space includes the derivative of the matrix itself.

### 3.2. Logarithmic top forms and the ordinary differentials at good primes

Take the finite list consisting of all affine coordinates of $A$ and all graph coordinates of $A_jU$ in every Plücker chart for $0\le j\le e$. Omit identically zero pivots and identically zero functions on $Z$. On a smooth projective resolution $Y$ of $Z$ choose a reduced simple normal crossings divisor $D$ containing the zeros and poles of these functions and the inverse image of the complement of a common smooth open where the map is an isomorphism. We may shrink this open in advance. We identify a point in it with its lift.

Every $b$-fold wedge $\omega$ of the logarithmic differentials of the listed functions is a global section of $\mathcal L=K_Y+D$. Locally each function is a unit times a monomial in the boundary parameters. Choose a nonzero rational top differential $\tau$ and remove its zeros and poles from our open. Present $\mathcal L$ as $(\mathcal L+\mathcal B)-\mathcal B$ for a sufficiently positive $\mathcal B$, taking generating lists $u_\mu,v_\nu$ of the respective bundles, with all $\omega v_\nu$ included among the $u_\mu$. Set
$$
       \ell_v(P)=\log
       \frac{\max_\mu |u_\mu(P)|_v}
            {|\tau(P)|_v\max_\nu |v_\nu(P)|_v}.
$$
In compatible frames the ratio is independent of the trivializations. We have $\sum_v\ell_v=h_{\mathcal L}(P)$ and $\log|\omega(P)/\tau(P)|_v\le\ell_v(P)$. Choose a fixed $S_0$ containing infinity so that away from it the smooth models, morphism to $X$, bundles, generating lists, divisor and their identifications extend with the stated properties. This choice is independent of $\mathcal P$.

Choose a rational basis $\xi_1,\ldots,\xi_b$ of the tangent space on $Y$ with $\tau(\xi_1,\ldots,\xi_b)=1$. At $v$, in the target of $\phi_{j(v)}$ choose a pivot set $I$ maximizing
$$
             |\Delta_I(A_{j(v)}U)|_v\prod_{i\in I}s_{iv}.
$$
Each graph entry $u_{li}$, $i\in I,\ l\notin I$, is a signed ratio of a one-row replacement minor to that pivot. Thus $|u_{li}|_v s_{lv}/s_{iv}\le1$. The tangent map of the graph chart factors as projection to the pivot rows, the derivative matrix, and inclusion of the complementary rows followed by quotient. The first and last maps are contractions in the weighted coordinate structures. This also holds for the induced operator on the space of matrices and its exterior powers, by the Hilbert–Schmidt metric at infinity and lattice preservation elsewhere.

Consequently the exterior norm of this tangent basis is bounded by the maximum of the absolute values of the wedges of $b$ ordinary chart differentials on the basis, with each $du_{li}$ weighted by $s_{lv}/s_{iv}$ and each affine parameter differential $dz$ left unweighted. At infinity allow a factor $\binom{r(d-r)+m}{b}^{1/2}$ by comparison of Euclidean and maximum exterior norms. At any place replace $du_{li}$ by $u_{li}d\log u_{li}$ and $dz$ by $z\,d\log z$. The resulting logarithmic bound is
$$
       \ell_v(P)+2\sum_z\log^+|z|_v+O_{d,m}(1)\mathbf1_{v=\infty},
                                                                    \tag{9}
$$
where $z$ runs over the affine parameter entries and the factor two is reserved for the next comparison. Identically zero functions contribute zero differentials.

At $p\notin S_0\cup\mathcal P$ subtract $\mathbf1_{\{\bar P\in D\}}\log p$ from (9). Indeed here the frame is the identity and the pivot is a unit in primitive Plücker coordinates. Its graph coordinates pull back to regular functions at the reduction. A parameter with $|z|_p>1$ instead uses $d(1/z)$ and the factor $|z|_p^2$, while the others use $dz$. All the resulting ordinary wedges are integral regular top differentials near the reduction. As sections of $K_Y+D$ they vanish along $D$, giving the subtraction in integral frames. Both generating lists have unit maximum in these frames. This explains the use of ordinary differentials at good primes and the square in the parameter cost.

Summing (9) with this improvement gives
$$
 \log\operatorname{covol}(\Lambda_{T_PZ})
 \le h_{\mathcal L}(P)-N_{S_0}^{(1)}(D,P)
              +L+2\sum_z h([1:z])+O_{d,m}(1).
$$
Here the missing subtractions at primes of $\mathcal P$ cost at most $L$, since the count is truncated. Apply (2) with the pullback of the product embedding by Plücker and the $m$ projective lines, of height $h(U)+\sum_z h([1:z])$. This bundle is big on $Y$ by birationality. As $\sum_z h([1:z])\le d^2\sum_{j=1}^e h^*(A_j)$, (8) proves (7). Project the closed exceptional set and the excluded complements of the opens to $Z$. They are contained in a proper closed subset. $\square$

The constructions just used are effective by log resolution in characteristic zero and elimination. Equivalently one can search for a smooth projective modification, a birational inverse on an open and smooth boundary components with smooth intersections of expected dimension and the indicated containments. Generation is tested on finitely many charts after increasing an ample twist. Denominators in the models and the certificates for the required properties give an admissible $S_0$. More detail on the fixed-frame version is given in the [rational parametric argument, §3](vojta-parametric-subspace.md). A component irreducible over $\mathbb Q$ with several geometric components may be replaced for rational points by the intersection of the conjugate components, of smaller dimension.

## 4. Maximization and descent

Let $\beta=\eta/n$ and set
$$
          c=\tfrac12 L+\beta B,\qquad
          F(U)=D_b(U)-c\,r(d-r),\quad r=\dim U .
$$
A rational maximizer exists. Indeed $F(0)=0$, and the middle line of (6) bounds the height of every candidate with nonnegative value. There are only finitely many primitive Plücker vectors up to that height. For a maximizer we thus have
$$
                 h(U)\le dB+O_{n,a}(H).                           \tag{10}
$$
We will prove
$$
                       \max F\le C(n,a,\eta)H .                   \tag{11}
$$
Dimension $0$ or $d$ is covered by (6), so assume $0<r<d$.

### 4.1. Lower bound for a vertical tangent lattice

For any nonzero integral map $f:U\to E/U$, i.e. a rational map taking $\Lambda_U$ into $\Lambda_{E/U}$, let $j=\operatorname{rank} f$, $U_-=\ker f$ and $U_+$ be the inverse image in $E$ of $\operatorname{im} f$. Maximality at dimensions $r-j$ and $r+j$ yields
$$
 \begin{aligned}
 D_b(U/\ker f)-D_b(\operatorname{im}f)
      &=2D_b(U)-D_b(U_-)-D_b(U_+)\\
      &\ge2cj^2 .
 \end{aligned}
$$
The image uses its induced lattice and metric. The integral image of the source has index at least one there. The real absolute determinant of the induced isomorphism, in orthonormal bases, is at least the quotient of the target covolume by the source covolume, hence at least $\exp(2cj^2)$. It is at most the $j$th power of the Hilbert–Schmidt norm of $f$. Thus every nonzero such map has norm at least $\exp(2c)$.

At any smooth point of a variety as in §3, if $U$ maximizes $F$ and $l=\dim K_P>0$, disjoint translates of the open ball of radius $\exp(2c)/2$ in $K_P$ give
$$
     \log\operatorname{covol}(\Lambda_{K_P})
                      \ge 2cl-\tfrac l2\log l.                  \tag{12}
$$
Use the cube inscribed in that ball. Only directions in the kernel are used in this lower bound.

### 4.2. Descent with the matrix parameters

Start with each ambient product $X$ of §3 and recurse on the irreducible components of the proper exceptional subsets obtained below. Ignore components disjoint from the open of finite invertible frames. For an integral component $Z$ consider the projection to the matrix entries.

* If the projection is generically finite onto its image, off a computable proper closed subset one has $h(U)\le C_Z(1+\sum_j h^*(A_j))$. Indeed every ratio of Plücker coordinates to a fixed generically nonzero pivot is algebraic over the field generated by the entries. Find a polynomial relation by elimination, with leading coefficient nonzero on the image, and clear its denominators. Remove the vanishing loci of the pivot and those leading coefficients. The height of each specialized coefficient list is bounded by a fixed multiple of $1+\sum_j h^*(A_j)$ by evaluation. The height of a rational root is bounded by the height of the coefficient list plus a degree-dependent constant, for instance by the rational root theorem after clearing denominators and treating zero separately. Sum over the coordinate ratios. This case includes dimension zero. Now (4) and the last bound in (6) give $F(U)\le O_{Z,n,a}(H)$ there.
* Otherwise, on a computable smooth dense open the vertical dimension $l$ is positive, by the rank of the differential in characteristic zero. Apply (7) with $\alpha=\beta/n$ and use (10)–(12). Outside its proper exceptional set,
  $$
   l L+2l\beta B\le L+\beta B+O_{Z,n,a,\eta}(H).
  $$
  Since $l\ge1$, we have $B=O_{Z,n,a,\eta}(H)$. The middle bound in (6) now gives the same type of estimate for $F(U)$.

In either case recurse on the discarded subsets including any excluded chart complements within $Z$. Dimension drops at every step. The sizes $d,r,e$ range through finite sets bounded in terms of $n,a$. The initial varieties, the maps and the chosen tolerances depend only on these sizes and $\eta$. In particular no instance-specific coordinates are built into the calls to V. This proves (11).

Finally (6) for $\mathbb Q y$ gives
$$
        -\log\mathcal H_b(y)
          \le (d-1)c+C(n,a,\eta)H
          \le \tfrac{n-1}{2}L+\eta B+C(n,a,\eta)H .
$$
Restore the original system by (5), enlarging the constant. This proves Theorem 1. $\square$

## 5. A cap on prime orders

We prove (1). Put $n=r-1$, $x=(z_1,\ldots,z_n)$ and let $z_{n+1}=-\sum_{i=1}^n z_i$. At $v\in S$ omit a summand of maximal absolute value among the $r$ summands. Use the remaining $n$ as forms, with the last summand represented by the positive sum of the coordinates when present. These are unimodular bases from a fixed finite list. By [EF, Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55), $T$ is given by the vanishing of some nonempty disjoint subsums of the coordinates. Since $T$ is proper and the original relation is nondegenerate, $x\notin T$ for every choice of weights here.

Use the logarithms $u_{iv}=\log|L_{iv}(x)|_v$ and $b_{iv}=u_{iv}-n^{-1}\sum_j u_{jv}$. Primitivity makes the omitted modulus one at every finite place in $S$. The first $n$ coordinates also have gcd one, by the relation. The product formula therefore gives
$$
       \log\mathcal H_b(x)=
       \frac{N_{\mathcal P}-h}{n},\qquad
         N_{\mathcal P}=\sum_{p\notin\mathcal P}M_p\log p .
$$
The sum of the local ranges is at most $(r+1)h$. At infinity it is at most $h$, and the sum at finite places is at most $\sum_i\log|z_i|$. The frame cost $H$ is one. Hence, for any rational $0<\tau<1$, choose $\eta=\tau/(n(r+1))$ in (3) to get
$$
           (1-\tau)h\le N_{\mathcal P}
                   +\binom n2 L+C_{r,\tau}.                      \tag{13}
$$
Choose $\mathcal P=\{p:M_p>\binom n2\}$ and $\tau=\epsilon/(1+\epsilon)$. This proves (1). $\square$

The coefficient in (1) is one on the truncated sum up to an arbitrarily small loss. Replacing the truncated sum by the radical alone would cost a factor $\binom{r-1}{2}$. For $r=3$ the cap equals one. For more terms a sharp coefficient one on the radical alone cannot hold on all nondegenerate tuples. For example $1+2u+u^2-(1+u)^2=0$ for $u=2^m$ has no vanishing proper subsum and height $2\log(1+u)$, while the logarithmic radical is at most $\log 2+\log(1+u)$.

## 6. Application to odd runs with an arbitrary terminal value

Take the shortcut map $T(2u)=u,\ T(2u+1)=3u+2$. Suppose an odd positive integer $x$ follows an input word
$$
        1^{a_1}0^{b_1}\cdots 1^{a_k}0^{b_k},\qquad
                k\ge1,\quad a_i,b_i\ge1,
$$
ending at any odd positive integer $y$. Thus all runs are complete. Write $A_i=\sum_{j\le i}a_j$, $S_i=\sum_{j\le i}(a_j+b_j)$, $A_0=S_0=0$, $d=A_k$, $t=S_k$. The odd sources satisfy $3^{a_i}(x_i+1)=2^{a_i}(1+2^{b_i}x_{i+1})$ with $x_1=x,\ x_{k+1}=y$. In particular $q=(x+1)/2^{a_1}$ is odd and $3\nmid y$. Iteration gives
$$
 3^d q=2^{t-a_1}y
 +\sum_{i=1}^k 2^{S_{i-1}+a_i-a_1}3^{d-A_i}
 -\sum_{i=1}^{k-1}2^{S_i-a_1}3^{d-A_i}.                          \tag{14}
$$
The $2k$ terms on the right have distinct orders at two, starting at zero. No nonempty subsum on the right vanishes. Complementation gives nondegeneracy of the full zero sum. It is primitive since the first term of the positive sum is a power of three and its last term a power of two. For $k=1$ this common term is one.

For $m\ge1$ and a positive integer $N$ put
$$
            E_m(N)=\sum_{p>3}(\nu_p N-m)_+\log p.
$$
Let $m=k(2k-1)$. For every rational $\epsilon>0$ we obtain
$$
 \boxed{\,
  \max\{t\log2-\log(x+1),\ d\log3-\log y\}
        +\nu_3(q)\log3+E_m(qy)
        \le\epsilon\log(x+1)+C_{k,\epsilon}.
       \ }                                                        \tag{15}
$$
Indeed the height of the relation in (14) is at least $\max\{(t-a_1)\log2+\log y,\ d\log3+\log q\}$. In (1) the primes two and three cost at most $m\log6$, and the remaining truncated sum is $\log(qy)-\nu_3(q)\log3-E_m(qy)$. Taking a tolerance $\epsilon_0$ in (1) and subtracting $\log(qy)$ gives (15) with $\epsilon_0\log(qy)$ on the right. To choose $\epsilon_0$ effectively, first take $\epsilon_0=1/2$ there. Since $Tz\le2z$, $\log(qy)\le 2\log(x+1)+t\log2$. Consequently $t\log2\le4\log(x+1)+O_k(1)$ and $\log(qy)\le6\log(x+1)+O_k(1)$. Now use $\epsilon_0=\epsilon/6$.

For a first visit to one we can directly use $\epsilon_0=\epsilon$ and the term $d\log3+\log q$ in (14) to get
$$
              d\log3+\nu_3(q)\log3+E_m(q)
                    \le\epsilon\log q+C_{k,\epsilon}.             \tag{16}
$$
In particular $t\le(1+\epsilon)\log_2(x+1)+O_{k,\epsilon}(1)$ for arbitrary odd ends, and the same estimate with a changed tolerance holds for the ordinary first-visit time $t+d$ when $y=1$. At arbitrary ends the subtraction $\log y$ in (15) is necessary. For odd $a\ge3$, $x=2^a-1$ gives one run with $d=a$, $q=1$, $b_1=1$ and $y=(3^a-1)/2$ odd. The stronger conclusion of (16) would fail.

For first visits the cap can be reduced further by using a sparse torus polynomial. A [separate argument](moving-unit-powers.md) gives $m=k$ in (16) and a variant for moving $y$. The [simple-prime estimate](run-prime-support.md) also bounds the mass of primes of exact order one from below, a different assertion.

## Sources and scope

* [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026. This is the **unverified conditional input**.
* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. We use (2.21), Lemma 15.3 and Proposition 17.5.
* H. Hironaka, [*Resolution of singularities of an algebraic variety over a field of characteristic zero, I*](https://doi.org/10.2307/1970486) and [*II*](https://doi.org/10.2307/1970547), Annals of Mathematics **79** (1964).
* For related function field questions see W. D. Brownawell and D. W. Masser, [*Vanishing sums in function fields*](https://doi.org/10.1017/S0305004100066184). We do not use a transfer from function fields.

The estimates here are for rational points. No priority claim, independent verification of V, or practical bound on the complexity of the effective constants is intended. In particular (15) has dependence on the number of runs and supplies no bound for an arbitrary orbit.
