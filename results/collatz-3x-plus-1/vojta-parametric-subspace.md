# An effective rational parametric Subspace Theorem from truncated Vojta

We give a conditional reduction of the rational parametric Subspace Theorem, with a computable last exceptional parameter, to an effective truncated height inequality. It applies to arbitrary systems of **rational** linear forms at finitely many places of $\mathbb Q$. It uses only the degree-one case of the height inequality, on resolutions of subvarieties of Grassmannians.

The arithmetic idea is to maximize a penalized degree over rational subspaces. At a proper maximizer every nonzero integral map from the subspace to its quotient has large norm. This forces a large covolume for the integral tangent lattice of **every** positive-dimensional variety through the maximizer at a smooth point. Truncated Vojta bounds this covolume off a computable proper closed subset, uniformly in the parameter. Descent leaves only fixed rational subspaces.

**Status.** The sole conjectural input V is stated in §1. The December 2026 manuscript giving this statement is an external research manuscript. Its proof and external formal developments have not been verified here. All assertions using V are conditional. In particular this paper does not claim an unconditional effective Subspace Theorem or a numerical threshold for Collatz cycles.

## 1. Input and statement

Throughout, $\log$ denotes the natural logarithm and $|p|_p=p^{-1}$. All heights denoted by $h$ are logarithmic.

**Input V.** Given a smooth projective integral variety $Y$ over $\mathbb Q$, a reduced divisor $D$ with geometric simple normal crossings, a big line bundle $\mathcal A$, a finite set of places $S_0$ containing infinity, projective models and height presentations as below, and a positive rational $\epsilon$, one can compute a proper closed set $Z\supset D$ and a constant $C$ such that for $P\in Y(\mathbb Q)\setminus Z$,
$$
 h_{K_Y+D}(P)\le N_{S_0}^{(1)}(D,P)+\epsilon h_{\mathcal A}(P)+C .    \tag{1}
$$
The count sums $\log p$ once per $p\notin S_0$ where the reduction meets $D$. A line bundle is presented as a difference of globally generated bundles, with lists of generating sections, and its height as the difference of the associated projective heights.

This is a specialization of the statement of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A, pp. 2–3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026. Take degree bound one over $\mathbb Q$, so the discriminant term is zero. We do not require a prescribed constant or an explicit complexity estimate.

Let $E=\mathbb Q^n$. Fix a finite set $S$ of places containing infinity. For each $v\in S$ let $L_{1v},\ldots,L_{nv}$ be a rational basis of $E^*$ and $c_{1v},\ldots,c_{nv}$ rational weights. At all other places take the coordinates and weights zero. For $Q\ge1$ and $x\ne0$ define
$$
 H_Q(x)=\prod_v \max_i \big(|L_{iv}(x)|_v Q^{-c_{iv}}\big).
$$
For a rational subspace $U\subseteq E$ put
$$
 w(U)=\sum_v \min_{I_v}\sum_{i\in I_v}c_{iv},                       \tag{2}
$$
where $I_v$ ranges over bases of $U^*$ chosen by restricting the given forms. Set $w(0)=0$.

**Theorem 1, conditional on V.** Suppose $\sum_i c_{iv}=0$ at each place, $n\ge2$, and let $T$ be the proper rational subspace of [Evertse and Ferretti, (2.21)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10). For every rational $\lambda>0$ one can compute $Q_0$ such that
$$
              Q\ge Q_0,\quad H_Q(x)\le Q^{-\lambda}
                    \quad\Longrightarrow\quad x\in T.              \tag{3}
$$
The assertion is for rational vectors. The constant $Q_0$ is uniform in $x$ and applies to real $Q$. A fixed computable multiplicative factor on the right of the height inequality is harmless, by replacing $\lambda$ by $\lambda/2$ for sufficiently large $Q$.

We first prove a version with no exceptional subspace.

**Proposition 2, conditional on V.** Drop the conditions on the sums of the weights. Suppose instead that $w(U)\le0$ for every rational subspace $U$ including $E$. Then for each rational $\lambda>0$ one can compute $Q_0$ such that no nonzero rational $x$ satisfies $H_Q(x)\le Q^{-\lambda}$ for $Q\ge Q_0$.

## 2. Norms, integral structures and degrees

Write $t=\log Q$. At infinity use the Euclidean norm after applying the matrix with rows $s_{iv}L_{iv}$, where $s_{i\infty}=\exp(-c_{i\infty}t)$. At a finite place $p$ use the maximum norm
$$
   \|x\|_{p,t}=\max_i s_{ip}|L_{ip}(x)|_p,
   \qquad s_{ip}=p^{-\lfloor c_{ip}t/\log p\rfloor}.
$$
The replacement of $Q^{-c_{ip}}$ changes each factor by at most $p$ at the finitely many $p\in S$. The finite norms now come from lattices over $\mathbb Z_p$. At infinity the change from a maximum to a Euclidean norm costs at most $\sqrt n$.

Let $\Lambda_t$ consist of rational vectors of finite-place norms at most one everywhere. This is a full lattice in $E$ whose completions are the indicated local lattices. For example bracket the finite local conditions between $a\mathbb Z^n$ and $a^{-1}\mathbb Z^n$ with $a$ a common integer, and apply the Chinese remainder theorem to their quotient. Use the induced structures on subspaces and quotients. In particular
$$
  \Lambda_U=\Lambda_t\cap U,\qquad
  \Lambda_{E/U}=\Lambda_t/\Lambda_U.
$$
The real quotient norm is the Euclidean quotient norm. Take Hilbert–Schmidt norms on spaces of real linear maps, and at finite places use the lattice of maps taking the source lattice into the target lattice. For subspaces of these map spaces again use the induced structures.

For any such rational space $F$ let
$$
       d_t(F)=-\log\operatorname{covol}(\Lambda_F),
       \qquad d_t(0)=0 ,
$$
where volumes are computed in its real metric. The degree is additive for a subspace and the induced quotient, by extending an integral basis of the saturated sublattice and projecting. Equivalently, for any rational basis $v_1,\ldots,v_r$ of $F$,
$$
       -d_t(F)=\sum_v \log \|v_1\wedge\cdots\wedge v_r\|_{v,t}.       \tag{4}
$$
Here exterior norms are Euclidean at infinity and maximum norms in local lattice bases at finite places. For a global lattice basis the finite terms vanish, and a rational change of basis preserves the sum by the product formula.

For $U\subseteq E$ of dimension $r$ with Plücker height $h(U)$ in the coordinate basis, we will use
$$
 \begin{aligned}
 |\,d_t(U)+h(U)\,| &\le C_1 t+C_2                         &&\text{uniformly in }U,\\
 d_t(U)&=t\,w(U)+O_U(1)                                    &&\text{for fixed }U,\\
 d_t(\mathbb Q x)&=-\log H_Q(x)+O(1)                       &&\text{uniformly in }x .
 \end{aligned}                                                       \tag{5}
$$
We take $C_1\ge1$. The constants are effective. Indeed in exterior coordinates at $v$ the terms are the minors in the $L_{iv}$ basis times the products of $s_{iv}$. Bounding the exterior matrices of the given basis changes and their inverses gives the first line, with the exponential contribution bounded by $n\sum_{v\in S}\max_i|c_{iv}|$. For a fixed $U$ the nonzero minors are fixed rationals, and the leading term at each $v$ uses a subset of minimum weight, proving the second line. The last line follows from the norm comparisons above.

## 3. A tangent estimate from V

Let $1\le r<n$ and let $Z\subseteq\operatorname{Gr}(r,E)$ be an integral projective subvariety of dimension $b>0$. At a smooth rational point $U$ write
$$
              W_U=T_U Z\subseteq\operatorname{Hom}(U,E/U)
$$
using the canonical tangent identification for the Grassmannian. All metrics on the right and the tangent lattice are those of §2.

**Lemma 3, conditional on V.** For any rational $\epsilon>0$ one can compute a proper closed subset $Z'\subset Z$ including the singular locus, and $C$, such that for every rational $U\in Z\setminus Z'$ and every $t\ge0$,
$$
           \log\operatorname{covol}(\Lambda_{W_U})
                        \le \epsilon h(U)+C .                     \tag{6}
$$
In particular the exceptional set does not depend on the twisting parameter.

### 3.1. The logarithmic forms

Use the coordinate basis and the finitely many bases $(L_{iv})_i$. In each, for every nonempty Plücker chart on $Z$ with pivot set $I$, write a subspace as a graph with coordinates $a_{ji}$, $i\in I$, $j\notin I$. Each $a_{ji}$ is, up to sign, the ratio of a one-column replacement minor to the pivot minor. Disregard coordinates identically zero. Take a smooth projective resolution $\pi:Y\to Z$ on which a reduced simple normal crossings divisor $D$ contains all zeros and poles of these nonzero rational functions and the inverse image of the complement of a common smooth chart open. Shrink the open, if needed, so $\pi$ is an isomorphism above it. There are only finitely many functions. Choices of charts with identically zero pivot do not occur.

Put $\mathcal L=K_Y+D$. All wedges of $b$ forms $d\log a_{ji}$ are global sections of $\mathcal L$. Indeed locally along a simple normal crossings divisor a function with zeros and poles there is a unit times a monomial in the boundary parameters. Its logarithmic differential has at most logarithmic poles. Fix a nonzero rational top form $\tau$ on $Y$, avoiding its zeros and poles on the final open. Take a sufficiently ample $\mathcal B$ so $\mathcal B$ and $\mathcal L+\mathcal B$ are globally generated. Choose generators $b_\nu$ of $\mathcal B$ and $a_\mu$ of $\mathcal L+\mathcal B$ including all $\omega b_\nu$ for the logarithmic top forms $\omega$ just constructed. For $P\in Y(\mathbb Q)$ in the open define
$$
       \ell_v(P)=\log\frac{\max_\mu |a_\mu(P)|_v}
           {|\tau(P)|_v\max_\nu |b_\nu(P)|_v} .                     \tag{7}
$$
Use compatible local frames, viewing $\tau$ as a rational section of $\mathcal L$. The quotient is frame independent and $\sum_v\ell_v(P)=h_{\mathcal L}(P)$ for the stated presentation. In particular $\log|\omega(P)/\tau(P)|_v\le\ell_v(P)$.

Enlarge $S$ to a finite set $S_0$ for the application of V so that outside $S_0$ the smooth model of $Y$, its boundary, $\pi$, the Grassmannian charts, the line bundles, their identifications and generating sections all extend with the indicated properties. No extra nonzero weights are introduced. The pullback of the Plücker bundle is big and has height $h(U)$ in the pullback presentation.


### 3.2. Controlling the covolume at every place

At $P$ above $U$ take a rational tangent basis $\xi_1,\ldots,\xi_b$ with $\tau(\xi_1,\ldots,\xi_b)=1$. Its image by $d\pi$ is a basis of $W_U$. In the basis of forms used at $v$, choose a pivot $I$ maximizing
$$
            |\Delta_I(U)|_v\prod_{i\in I}s_{iv},
$$
where $\Delta_I$ denotes a Plücker coordinate. Comparison with the one-column replacements gives
$$
                  |a_{ji}(P)|_v\,s_{jv}/s_{iv}\le1 .              \tag{8}
$$
At the point the tangent map in graph coordinates is the composition
$$
 U\longrightarrow E_I
    \xrightarrow{(d a_{ji})}E_{I^c}\longrightarrow E/U .
$$
The first arrow is coordinate projection, the last the inclusion of the complementary coordinate space followed by quotient. Both are contractions for the corresponding weighted coordinate metrics. Thus the induced operation on the matrix of derivatives is a contraction also on the Hilbert–Schmidt space and its exterior powers. At finite places this follows by preservation of the unit lattices, and at infinity by the singular value bound for the two maps.

Consequently the exterior norm of the image of the tangent basis is bounded by the maximum of
$$
   \left|\left(\bigwedge_{(j,i)\in J} d a_{ji}\right)
                       (\xi_1,\ldots,\xi_b)\right|_v
             \prod_{(j,i)\in J}(s_{jv}/s_{iv}) ,                   \tag{9}
$$
over sets $J$ of $b$ entries, with an extra factor at most $\binom{r(n-r)}b^{1/2}$ at infinity. In particular products in (9) use the weights of the entries of the derivative matrix, including multiplicities. An identically zero derivative contributes zero to every wedge involving it. By (8), replacing the differentials by logarithmic differentials bounds (9) from above. Its logarithm is then at most $\ell_v(P)$ by (7).

At $p\notin S_0$ we have the stronger bound
$$
           \ell_p(P)-\mathbf1_{\{\bar P\in D\}}\log p              \tag{10}
$$
for the logarithm of (9). Indeed the pivot is a unit in primitive Plücker coordinates, so the reduction lies in that Grassmannian chart. The functions $a_{ji}$ there pull back to regular functions on the model near the reduction. All scales are one at this prime. The wedge of the **ordinary** differentials in (9) is a regular top differential near the reduction. As a section of $K_Y+D$ it vanishes along $D$. In integral local frames of the two generated bundles the two maxima in (7) are one. Thus the regular wedge contributes at most one in the frame of $\mathcal L$, and at most $1/p$ upon contact with $D$. Dividing by $\tau$ gives (10).

Summing by (4) we conclude
$$
 \log\operatorname{covol}(\Lambda_{W_U})\le
       h_{\mathcal L}(P)- N_{S_0}^{(1)}(D,P)
           +\tfrac12\log\binom{r(n-r)}b .
$$
Apply (1) on $Y$ with the indicated presentations. Projection of its exceptional set, and removal of the complements of the opens used above, give a proper closed subset of $Z$. This proves (6). The use of ordinary differentials at the good primes is needed to absorb the entire truncated count.

### 3.3. Effective choices

The geometric constructions in the lemma use resolution and principalization in characteristic zero and projective linear algebra. One can also search through finite rational presentations for a smooth projective $Y$, the morphism $\pi$, a rational inverse on a dense open, and a simple normal crossings divisor with the stipulated containments. The properties can be tested by elimination, the Jacobian criterion and the smoothness and expected dimensions of all boundary intersections. Existence follows from a log resolution, allowing the boundary pieces to be smooth over $\mathbb Q$ with disjoint geometric components. A nonzero rational top form can be obtained from a separating transcendence basis. The generating sections and bundle identifications can be found by increasing an ample twist and verifying generation on finite charts. Enlarge $S_0$ by clearing denominators in the charts, transition functions and the certificates for the identities, generation and smoothness assertions. The contact test for $D$ is then the test on this model. Components that are irreducible over $\mathbb Q$ but geometrically reducible may instead be replaced by the lower-dimensional locus where their conjugate components intersect, containing all rational points.

## 4. A maximizer has a large tangent lattice

We prove Proposition 2. The case $n=1$ follows from (5) for $E$ directly. For $n\ge2$ set
$$
      c=\lambda/(4n),\qquad
      F_t(U)=d_t(U)-c\,r(n-r)t,\qquad r=\dim U .
$$
For fixed $t$ a maximum of $F_t$ over all rational subspaces exists. Indeed $F_t(0)=0$, and every candidate of nonnegative value has $h(U)\le C_1t+C_2$ by (5). There are only finitely many primitive Plücker vectors of bounded height. A point of height $H_Q(x)\le Q^{-\lambda}$ gives
$$
            F_t(\mathbb Q x)\ge 3\lambda t/4-O(1).
$$
Since $w(E)\le0$, for all sufficiently large $t$ with an effective threshold, such a point would force a maximizer $U$ with $0<r<n$ and $F_t(U)\ge\lambda t/2$.

Let $f:U\to E/U$ be a nonzero rational map taking $\Lambda_U$ into $\Lambda_{E/U}$. Put $a=\operatorname{rank} f$, $U_-=\ker f$ and $U_+$ equal to the inverse image of its image in $E$. The dimensions are $r-a$ and $r+a$. By maximality,
$$
 \begin{aligned}
 d_t(U/\ker f)-d_t(\operatorname{im} f)
     &= 2d_t(U)-d_t(U_-)-d_t(U_+)\\
     &\ge 2c a^2t .                                              \tag{11}
 \end{aligned}
$$
The image has the induced lattice $(\Lambda_t\cap U_+)/\Lambda_U$. The integral image of the source lattice has index at least one in this lattice. The absolute determinant of the induced isomorphism $U/\ker f\to\operatorname{im} f$ in orthonormal real coordinates is therefore at least
$$
       \frac{\operatorname{covol}(\Lambda_{\operatorname{im} f})}
          {\operatorname{covol}(\Lambda_{U/\ker f})}
       =\exp\big(d_t(U/\ker f)-d_t(\operatorname{im} f)\big).
$$
Since it is at most the $a$th power of the Hilbert–Schmidt norm of $f$, (11) yields
$$
                       \|f\|_\infty\ge\exp(2ct).                   \tag{12}
$$
All quotient and induced subspace structures in this calculation agree by orthogonal projection and by saturation of the lattices.

In particular let $U$ be a smooth point of a positive-dimensional subvariety $Z$ of the Grassmannian, of dimension $b$. Every nonzero member of the tangent lattice has the lower bound (12). A ball of radius $\exp(2ct)/2$ has disjoint interiors from its nontrivial lattice translates. Its volume, or that of its inscribed cube, gives
$$
        \log\operatorname{covol}(\Lambda_{W_U})
                       \ge 2bct-\tfrac b2\log b .                 \tag{13}
$$
Apply Lemma 3 to $Z$ with a positive rational $\epsilon$ satisfying $\epsilon C_1\le c$. Outside its effective exceptional subset (6) gives an upper bound $ct+\epsilon C_2+C$. This contradicts (13) for all sufficiently large $t$ with an effective threshold.

Start this argument on each $\operatorname{Gr}(r,E)$, $1\le r<n$. Decompose each exceptional set and repeat on its positive-dimensional components. The dimension strictly decreases at each step, so only finitely many applications are needed. For the remaining finite set of rational subspaces, (5) and $w(U)\le0$ bound their scores above by computable constants. Increasing $t$ effectively excludes $F_t(U)\ge\lambda t/2$ there as well. This proves Proposition 2. $\square$


## 5. Quotient by the constant exceptional space

Return to the hypotheses of Theorem 1. A common rescaling of the weights and $\log Q$ in opposite directions permits the normalization $\sum_v\max_i c_{iv}\le1$ used by Evertse and Ferretti, leaving the maximizing subspace unchanged. Their [equation (2.21) and Proposition 17.5](https://doi.org/10.4007/annals.2013.177.2.4) give a computable proper rational $T$ maximizing
$$
                      w(T)/(n-\dim T)
$$
over proper subspaces. In particular $w(T)\ge0$ by comparison with zero. The cited height bound permits a finite search using rational weights. For every $T\subseteq U\subseteq E$,
$$
                       w(U)-w(T)\le0 .                           \tag{14}
$$
For $U=E$ this uses $w(E)=0$.

The quotient $E/T$ can be presented by another fixed rational system of forms and weights. At each $v\in S$ choose a subset $I$ giving the minimum in (2) for $T$. On $T$ write $L_{jv}=\sum_{i\in I}a_{ji}L_{iv}$ for $j\notin I$. Use the forms
$$
          L'_{jv}=L_{jv}-\sum_{i\in I}a_{ji}L_{iv}\quad(j\notin I)
$$
on the quotient, with weights $c_{jv}$. If $a_{ji}\ne0$, replacing $i$ by $j$ gives another basis on $T$, so $c_{iv}\le c_{jv}$. Thus the norm in these new coordinates is bounded above by a computable constant times the quotient norm, uniformly in $t$. Conversely each class has a representative on which the pivot forms all vanish. Its norm is the norm in the new coordinates. Outside $S$ use any fixed rational coordinate basis of $E/T$. The comparison there has factor one except at finitely many computable primes, by taking a rational basis of $E$ adapted to $T$.

The quotient degrees and those in this new system therefore differ by $O(1)$ uniformly in $t$. Additivity of the quotient degree and (5) for fixed subspaces give
$$
                    w'(U/T)=w(U)-w(T)\le0 .
$$
For a rational $x\notin T$ the height of its image for this new system is at most a computable constant times $H_Q(x)$. Proposition 2 with exponent $\lambda/2$ now proves (3). $\square$

### 5.1. The usual product inequality

As a consequence, under V, for independent systems of rational forms and rational $\xi>0$ one can compute finitely many proper rational subspaces covering the nonzero rational solutions of
$$
    \prod_{v\in S}\prod_{i=1}^n
            \frac{|L_{iv}(x)|_v}{\|x\|_v}\le H(x)^{-n-\xi},
     \qquad \|x\|_v=\max_j|x_j|_v,\quad H(x)=\prod_v\|x\|_v,       \tag{15}
$$
for $n\ge2$. First include the kernels of the given forms and take primitive integer coordinates elsewhere. For $H(x)\ge2$ the logarithms of all factors divided by $\log H(x)$ are bounded above and below effectively. To see the lower bound, clear the fixed denominators of the forms. A nonzero integer value is at least one in absolute value and at most a fixed multiple of $H(x)$, which also bounds each of its prime-power divisors.

Round those normalized logs up to a rational grid of step at most $\xi/(2n|S|)$. Denote the rounded values by $b_{iv}$, their means at each place by $\bar b_v$. Use $Q=H(x)$ and weights $c_{iv}=b_{iv}-\bar b_v$. There are only finitely many possible systems. Their bounds give $H_Q(x)\le Q^{-\xi/(2n)}$. Apply Theorem 1 and cover the remaining points of effectively bounded height by their rational lines.

## 6. Application to rotation distance

The [unconditional interval argument](rotation-scales.md) constructs finitely many systems for each fixed mismatch bound $S$ and each fixed positive margin in the adjacent-segment problem. With **rational** grid size and margin $\eta$ the weights in its (13) are rational. Equations (15) and (17)–(18) there exhibit a rational vector of twisted height at most $Q^{-\lambda}$ outside the very same exceptional space (2.21), with $Q=2^{Bd}$. Enumerate the finitely many choices of forms and weights bounded there, retaining the systems satisfying the stated normalization. Theorem 1 gives a computable upper bound for $d$.

More explicitly, for any rational $0<\delta<2-\gamma$ take an integer $L\ge 2\gamma/\delta$ and rational $\eta=\delta/2$ in the adjacent-segment construction. For cycles take width 4 everywhere and any positive rational $\eta$ smaller than $(3\gamma/4-2\rho)/2$. This latter number is positive by $\gamma<8/5$. The passage from $d$ to $q$ in §8 of that argument is effective. Hence **under V** one can compute, for each integer $S$, an upper bound for the odd period $q$ of every primitive positive integer cycle with a nonidentity rotation having at most $S$ mismatches. This also gives a computable function tending to infinity below the least mismatch count, by taking successive maxima of the computed period bounds and including $S$ itself in each bound. No practical size estimate for those bounds is asserted.

## Sources and limitations

* [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026. This is the **unverified external hypothesis** of the reduction.
* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590, in particular pp. 521–522 and 579. We use the constant exceptional subspace and its effective height bound. Their unconditional interval theorem does not supply the last parameter in (3).
* H. Hironaka, [*Resolution of singularities of an algebraic variety over a field of characteristic zero, I*](https://doi.org/10.2307/1970486) and [*II*](https://doi.org/10.2307/1970547), Annals of Mathematics **79** (1964). Only characteristic-zero resolution with simple normal crossings is needed. The search in §3.3 avoids a complexity assumption on a resolution implementation.

This argument concerns rational points and rational systems. The use of a single Euclidean lattice in (12)–(13) is specific to this setting. No bounded-degree or absolute version is claimed.
