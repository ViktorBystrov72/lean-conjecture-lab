# An effective bound for repeated words from truncated Vojta

Let $T(2n)=n$ and $T(2n+1)=3n+2$. Record the parities of the inputs $x,Tx,\ldots,T^{t-1}x$. A block is a power $w^a$ of a nonempty word with $a\ge1$. Both the word and the exponent may change between blocks.

**Conditional theorem.** Assume the effective height statement V in Section 1. There is an algorithm which, on input positive integers $K,L$ and rational $\delta>0$, returns an integer $C=C(K,L,\delta)$ with the following property. If the parity word from $x>0$ is the concatenation of at most $K$ blocks with $|w|\le L$, then

$$
 t\le (1+\delta)\log_2 x+C
 \quad\text{or}\quad
 T^{i+p}x=T^i x,\qquad 1\le p\le L,\quad 0\le i\le t-p. \tag{1}
$$

The end of the segment is arbitrary. Existence of a constant already follows from the classical subspace theorem, as in [repeated parity words](sparse-blocks.md). The additional conclusion here is **computability** for all fixed inputs $K,L,\delta$. There is no estimate on running time. The explicit three-term radical estimate in [odd runs and repeated words](abc-blocks.md) has a different scope.

There are no positive fixed points for $L=1$. On a first visit to 1 there is no repeated state up to and including the endpoint for any $L$. If the first visit has $d$ odd inputs, then $3^d x\le 2^t$. Hence

$$
 d\le\frac{\delta\log_2 x+C}{\log_2 3},\qquad
 t+d\le\log_2x+(1+1/\log_2 3)(\delta\log_2 x+C). \tag{2}
$$

The second quantity is the ordinary time with separate $3n+1$ and halving steps. For a first visit with $k$ runs $1^{a_i}0^{b_i}$ starting at an odd $x>1$, one may take $K=2k,L=1$.

Section 3 gives a shorter proof for the odd count at a fixed end. Sections 4–6 handle one free integral coordinate, the main issue for arbitrary ends. Section 7 also gives a computable list of rational hyperplanes for exactly the special input [`Sparse.Input`](../../ConjectureLab/CollatzSparseForms.lean).

## 1. External assumption and height conventions

The nonclassical input, denoted by V, is the statement of Theorem A, pp. 2–3 of OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026, including the assertion about prescribing an arbitrary integer constant. This is a manuscript. The [family 383 description](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md) lists a formalization. The external proof and its Lean build have not been verified here. All conclusions depending on V are conditional.

The separate geometric input used in Section 5 is Y. Kawamata, [*Characterization of abelian varieties*](https://www.numdam.org/item/CM_1981__43_2_253_0/), Compositio Mathematica 43 (1981), 253–276, [Theorems 26 and 27, p. 272](https://www.numdam.org/item/CM_1981__43_2_253_0.pdf#page=21). We use the logarithmic version for finite morphisms to a torus.

### 1.1. Statement V

Take a smooth projective integral variety $Y$ over a number field $K$, a reduced divisor $D$ with geometric normal crossings, a big line bundle $\mathcal A$, a finite set of places $S$ including the archimedean places, a model, presentations of the heights, a degree bound $r\ge1$ and rational $\epsilon>0$. Put $\mathcal L=K_Y+D$. Statement V gives an algorithm to compute a proper closed exceptional set $Z\supset D$ and a constant $C$ such that, with $F=K(P)$ and $[F:K]\le r$, outside $Z$,

$$
 h_{\mathcal L}(P)\le d(F)+N_S^{(1)}(D,P)+\epsilon h_{\mathcal A}(P)+C,
 \qquad d(F)=\frac{\log|\operatorname{Disc}(F)|}{[F:\mathbb Q]}. \tag{3}
$$

In positive dimension one may prescribe any integer $C$, allowing $Z$ to change. Each place of contact outside the excluded set contributes once with weight $\log\#\kappa/[F:\mathbb Q]$. We enlarge $S$ by finitely many computable bad places as needed. Over $\mathbb Q$ the discriminant term is zero.

We use the absolute logarithmic projective height, $h(z)=h([1:z_1:\ldots:z_n])$, with $|p|_p=p^{-1}$ and natural logarithms unless a base is indicated.

### 1.2. Keeping height comparisons effective

Given a nonzero section $\omega$ of $\mathcal L$, choose a sufficiently positive line bundle $\mathcal B$ with generating sections $b_j$ and an embedding by sections $a_i$ of $\mathcal L+\mathcal B$. Include every $\omega b_j$ among the $a_i$. Take the presentation allowed in V with $h_{\mathcal L}=h([a_i])-h([b_j])$. It is nonnegative off the zero divisor of $\omega$ by projecting to those coordinates. For rational points it is the sum of nonnegative local terms

$$
 \lambda_v=\log\frac{\max_i |a_i(P)|_v}{\max_j |(\omega b_j)(P)|_v}. \tag{4}
$$

Both lists use the same local trivialization. The product formula gives the claimed sum. Including also $\eta b_j$ for a second section $\eta$ gives $\lambda_v\ge\log^+|\eta/\omega|_v$.

If a rational function $g$ satisfies $g\omega^M\in H^0(Y,M\mathcal L)$, then

$$
 \log|g(P)|_v\le M\lambda_v+c_v . \tag{5}
$$

Indeed for sufficiently large $\ell$ each section $(g\omega^M b_j^M)^\ell$ is a homogeneous polynomial of degree $M\ell$ in the $a_i$, by Serre vanishing for the ideal sheaf of the embedding. Search over $\ell$ and solve linear systems. Taking the maximum over $j$ proves (5), with $c_v$ given by the positive part of the logarithm of the largest coefficient norm divided by $\ell$, using the sum of absolute values at infinity. These constants vanish outside a computable finite set. We can take their maximum for finitely many $g$. Outside the bad primes, $\lambda_p$ is a multiple of $\log p$ and is at least $\log p$ if the reduction belongs to the zero divisor of $\omega$. Indeed all the coordinates $\omega b_j$ vanish there in locally primitive coordinates for the embedding.

We use projective log resolutions in characteristic zero. In toric constructions we take a common smooth projective refinement with the fan of $\mathbb P^n$. The pullback of $\mathcal O(1)$ under the resulting birational morphism is big, with height exactly $h(z)$ on the torus. We can simultaneously resolve graphs of the required rational functions. Any proper closed set discarded to obtain unique lifts is included in the exceptional set to be handled by descent.

## 2. Two estimates on a torus

Let $T_0=\mathbb G_m^n$, $\Gamma=\langle 2,3\rangle=\{2^a3^b:a,b\in\mathbb Z\}$, and $z\in\Gamma^n$. Write a nonzero Laurent polynomial over $\mathbb Q$ as $G=\sum_{\alpha\in I} g_\alpha z^\alpha$, collecting equal characters and removing zero coefficients. Put

$$
 w_p(G)=\min_{\alpha\in I}\nu_p(z^\alpha),\quad
 W_p(G)=\max_{\alpha\in I}\nu_p(z^\alpha),\quad
 H_I(z)=h([z^\alpha]_{\alpha\in I}).
$$

Both weights depend on the point $z$ and ignore the coefficients. Both add under multiplication, since the product of nonzero initial forms over $\mathbb Q$ is nonzero. Also $(W_p-w_p)\log p\le H_I(z)$, by projecting onto the coordinates of extreme weight.

**Lemma 1.** Given rational $\theta>0$, outside a computable proper closed subset of $T_0$, for $G(z)\ne0$ we have

$$
 (\nu_p G(z)-w_p(G))\log p\le\theta h(z)+C,\qquad p=2,3 . \tag{6}
$$

The reverse bound $\nu_p G(z)\ge w_p(G)+\min_\alpha\nu_p(g_\alpha)$ is immediate.

**Lemma 2.** If $P,Q$ are coprime nonzero Laurent polynomials over $\mathbb Q$, then given rational $\theta>0$, outside a computable proper closed subset of $T_0$,

$$
 Q(z)\ne0,\quad P(z)/Q(z)\in\mathbb Z
 \quad\Longrightarrow\quad H_{\operatorname{supp} Q}(z)\le\theta h(z)+C . \tag{7}
$$

In each lemma $C$ is computable. Dimension zero and monomial $G$ or $Q$ are immediate.

### 2.1. Contact at the boundary

Choose a smooth projective toric compactification $X$ with boundary $B$ on which $\phi\colon z\mapsto[z^\alpha]_{\alpha\in I}$ is a morphism. Refine along the regions of linearity of the minimum of the corresponding weights on the cocharacter space. Dividing by a minimal monomial on a cone gives regular coordinates without a common zero. Let $\Delta$ be the pullback of the hyperplane $\sum g_\alpha Z_\alpha=0$. It contains no toric stratum. On any torus orbit the surviving monomials are the characters on a face after dividing by one of them. They remain distinct on the orbit.

Take a log resolution $\pi\colon Y\to X$ of $B$ and $\Delta$. For (7) take $G=Q$ and also resolve the map $P/Q$ to $\mathbb P^1$, including its pole divisor in the resolution. Set

$$
 B'=(\pi^{-1}B)_{\mathrm{red}},\qquad
 \omega=d\log z_1\wedge\cdots\wedge d\log z_n .
$$

The form $\omega$ is a section of $K_Y+B'$. It vanishes as such a section along each divisor $E$ above the boundary with center contained in $\Delta$. To see this, suppose the center has generic point in a torus orbit of codimension $c$. Use toric coordinates $y_1,\ldots,y_c$ in the vanishing directions and $y_{c+1},\ldots,y_n$ in the unit directions. At the generic point of $E$ write $y_i=\tau^{a_i}u_i$ for a uniformizer $\tau$ and units $u_i$, with $a_i=0$ for $i>c$. Up to sign $\omega=\bigwedge_i d\log y_i$. In its residue along $E$ each term contains all $n-c$ factors $d\log\bar y_i$ with $i>c$. They are dependent, since the center is contained in the proper intersection of $\Delta$ with the orbit and thus has dimension less than $n-c$. A zero residue is exactly vanishing of the logarithmic top form as a section at the generic point of $E$.

If the center is inside the torus and has codimension at least two, the section also vanishes. On directions tangent to $E$ the differential of $\pi$ has rank at most $n-2$, and the normal direction adds at most one. These arguments hold over the algebraic closure.

### 2.2. Proofs of the estimates

For (6) put $D=(B'\cup\pi^{-1}\Delta)_{\mathrm{red}}$ and $\mathcal L=K_Y+D$. The zero divisor $A_\omega$ of $\omega$ as a section of $\mathcal L$ contains every component of $\pi^*\Delta$ with coefficient at least one. For components on the boundary this follows from Section 2.1. For the others it follows from regularity of the ordinary form and inclusion of those components in $D$. With $M=\max_E\operatorname{ord}_E\pi^*\Delta$ we have $M A_\omega\ge\pi^*\Delta$. Each $z^\alpha/G$ has poles bounded by $\pi^*\Delta$, as it is a ratio of a coordinate and the hyperplane section. Hence (5) gives

$$
 \log\frac{\max_{\alpha}|z^\alpha|_v}{|G(z)|_v}\le M\lambda_v+c_v .
$$

Outside $S$ the reduction belongs to the torus. Any contact with $D$ must therefore be through $\pi^*\Delta$ and contributes at least $\log p$ to $\lambda_p$. So

$$
 \sum_{v\in S}\lambda_v
 \le h_{\mathcal L}-N^{(1)}_S(D)
 \le\epsilon h(z)+C.
$$

Take $\epsilon=\theta/M$. Subtracting the entire truncated count here is essential. Merely comparing global heights up to the factor $M$ would lose the desired coefficient on that count.

For (7) take $D$ to be the reduced union of $B'$ and the inverse image of $\infty$ under $P/Q$. Integrality of $P(z)/Q(z)$ precludes all contacts outside $S$. Every component of $\pi^*\Delta$ is still in $A_\omega$. The case of an interior center of codimension at least two was proved in Section 2.1. An interior center of codimension one is generically a pole of $P/Q$ by coprimality. Now sum (5) with the maximum over $\alpha$ at **all places**. The left side gives $H_{\operatorname{supp}Q}(z)$ by the product formula for $Q(z)$. The right side is bounded by $M\epsilon h(z)+C'$, proving (7). Exceptional sets on the resolution project into computable proper closed subsets of the torus.

One cannot insist that $Q$ become a monomial in (7). For example $(v-1)/(u-1)$ is integral at $u=2^a,v=2^{am}$ for all positive $a,m$. These points are Zariski dense, as each of infinitely many first coordinates has infinitely many second coordinates. Large $m$ makes the height contribution from the denominator small relative to the total.

## 3. Effective descent on exceptional sets

**Lemma 3.** Under V, given a proper closed $Z\subset T_0$ over $\mathbb Q$, one can compute a finite list of translates of lower-dimensional subtori contained in $Z$ and covering $Z(\mathbb Q)\cap\Gamma^n$. Each can be parametrized by $z_i=c_i\prod_j u_j^{a_{ij}}$ with $c_i\in\Gamma$, $u_j\in\Gamma$ and a matrix of full column rank.

Decompose into irreducible components. If a rationally irreducible component is geometrically reducible, all its rational points lie in the smaller intersection of conjugate components. Dimension zero is decidable by algebraic computations.

Suppose $W$ is geometrically irreducible of dimension $d>0$. At a smooth point $z$ take the $d$-plane $G(z)$ obtained from the tangent space by $v\mapsto(v_i/z_i)_i$. If the generic fiber of this logarithmic Gauss map has positive dimension, take a curve in it over an algebraic closure of the function field of $W$. On the smooth projective model of the curve some place has a nonzero order vector $e=(\operatorname{ord} z_i)_i\in\mathbb Z^n$, as some coordinate is nonconstant. Every linear form $\ell$ annihilating the generic plane gives $\sum_i\ell_i d\log z_i=0$ on the curve. Taking residues gives $\ell(e)=0$. Thus one fixed nonzero integer vector belongs to the logarithmic tangent plane at the generic point of $W$.

Make $e$ primitive. The ideal of $W$ is stable under $\partial_e=\sum e_i z_i\partial_{z_i}$. This derivation acts diagonally on any finite set of monomials. Interpolating in its distinct integer eigenvalues shows that every weight component of every Laurent polynomial in the ideal itself belongs to the ideal. Thus $z_i\mapsto a^{e_i}z_i$ preserves $W$. A unimodular change of coordinates makes this the first factor and $W=\mathbb G_m\times W_0$. Recurse on $W_0$ and restore the free coordinate. The dimension of the Gauss image is computable by elimination. In the positive-fiber case search over primitive $e$ and check stability on ideal generators.

In the remaining case the Gauss map is generically finite onto its image. Resolve a projective closure with boundary the reduced inverse image of the complement of the torus. Wedges of $d$ of the forms $d\log z_i$ are global sections of the log canonical bundle. Their ratios give the Plücker coordinates of the Gauss map. Hence $\mathcal L$ is big, since this image has dimension $d$. Choose one nonzero wedge and the height presentation of Section 1.2. There are no contacts outside $S$ for lifts of $\Gamma^n$-points. Apply (3) with $\mathcal A=\mathcal L$, the same height presentation, $\epsilon=1/2$, $r=1$ and $C=-1$. Away from the exceptions and zeros of the chosen section this contradicts $h_{\mathcal L}\ge0$. Projecting down and including the complement of the isomorphism open therefore confines all relevant points to a computable proper closed subset of $W$. Induction proves Lemma 3.

### 3.1. A consequence for a sum of units

For fixed $b_i\in\mathbb Q^\times$ and $u_i\in\Gamma$ assume $F=\sum_{i=1}^s b_i u_i$ has no nonempty vanishing subsum. Then for every rational $\theta>0$ we obtain effectively

$$
 \big(\nu_3 F-\min_i\nu_3 u_i\big)\log3
 \le\theta\,h([u_1:\cdots:u_s])+C . \tag{8}
$$

Divide by $u_1$ and apply Lemma 1. On each exceptional translate supplied by Lemma 3 combine equal characters. Their new coefficients are nonzero by the subsum assumption. The minimum weight changes by at most a constant from the fixed multipliers. Moreover the parameter height is bounded by a computable multiple of the original height plus a constant. A rational left inverse to the exponent matrix expresses a positive power of each parameter as a constant times a monomial in the original coordinates. Decrease the tolerance in Lemma 1 accordingly. The dimension strictly drops.

For an odd start $x>1$ reaching 1 with $k$ runs $1^{a_i}0^{b_i}$, let $A_i=\sum_{j\le i}a_j$, $S_i=\sum_{j\le i}(a_j+b_j)$, $S_0=A_0=0$, $d=A_k$, $t=S_k$, $q=(x+1)/2^{a_1}$. The odd sources $x_i$ satisfy $2^{b_i} x_{i+1}=3^{a_i}(x_i+1)/2^{a_i}-1$ with $x_1=x$, $x_{k+1}=1$. Telescoping yields

$$
 3^d q=2^{t-a_1}
 +\sum_{i=1}^k 2^{S_{i-1}+a_i-a_1}3^{d-A_i}
 -\sum_{i=1}^{k-1}2^{S_i-a_1}3^{d-A_i}. \tag{9}
$$

The $2k$ terms on the right have distinct orders at 2, so no nonempty subsum vanishes. The minimum order at 3 is zero. Their projective height is at most $(t-a_1)\log2+d\log3$. The stepwise estimate $2^t\le4^d x$ gives $d\log3\le\theta(\log q+d\log12)+C$ by (8). Thus for every rational $\eta>0$ one has $d\le\eta\log_2q+C_{k,\eta}$ effectively. The same argument works for any fixed odd end $y$ by multiplying the first term on the right by $y$. An odd run cannot end at a multiple of 3. The constants now depend on $y$. This proof for a fixed end does not use Kawamata's theorems.

### 3.2. Why higher abc alone leaves a gap

Moving the left side of (9) to the right gives a primitive zero sum of $2k+1$ terms with radical at most $\operatorname{rad}(6q)$. A direct application of [sharp higher abc](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean) leaves an exceptional hypersurface for more than three terms. Absence of vanishing proper subsums alone cannot remove it. For example $1+2z+z^2-(1+z)^2=0$ at $z=2^m,\ m>1$ has no nonempty vanishing proper subsum and the first three orders at 2 are distinct. Yet the height is $2\log(1+z)$ and the logarithmic radical is at most $\log2+\log(1+z)$. This illustrates a limitation of the general inference. It does not assert that these examples arise from Collatz words. In (8) a fixed loss of multiplicity is affordable because the local proximity estimate has an arbitrarily small coefficient.

For actual words there are [two infinite families of two-run first visits](two-run-radicals.md) where this failure occurs, with radical ratios at least $4/3-o(1)$ and $10/9-o(1)$ respectively. Under V those two lines exhaust the obstruction at two runs. For arbitrary fixed $k$, [the simple-prime estimate](run-prime-support.md) gives an effective positive lower bound proportional to $t$, up to an additive constant, for the logarithmic sum of primes $p>3$ occurring exactly once in $q$. For starts with a large part supported on a few small primes, [the estimates from logarithmic forms](smooth-shift-runs.md) are unconditional and allow growing word lengths and block counts.

## 4. One free integral coordinate

Let $f$ be a fixed Laurent polynomial over $\mathbb Q$, $z\in\Gamma^n$, $X$ a positive integer and $F=X+f(z)\ne0$.

**Lemma 4.** For each rational $\theta>0$, outside an effective proper closed subset of $\mathbb G_m\times T_0$,

$$
 \nu_2 F\log2\le\log X+\theta h([1:X:z_1:\ldots:z_n])+C. \tag{10}
$$

On a smooth projective log resolution of the toric boundary and $F=0$ with full reduced boundary $D$, consider

$$
 \omega=d\log X\wedge\bigwedge_i d\log z_i,\qquad
 \eta=d\log F\wedge\bigwedge_i d\log z_i .
$$

These are sections of $K_Y+D$, with $\eta=(X/F)\omega$ since the differential of $f$ disappears in the wedge. By Section 1.2, $h_{\mathcal L}\ge\sum_v\log^+|X/F|_v$. Outside $S$ a contact can occur only if $p\mid X$ or $\nu_p F>0$, as the $z_i$ are units. When $p\nmid X$ and $\nu_p F>0$ the contribution $\log p$ is absorbed by $\log^+|X/F|_p$. Therefore

$$
 N_S^{(1)}(D)\le\log X-\nu_2 X\log2+\sum_{p\notin S}\log^+|X/F|_p .
$$

Substitute in (3), cancel the last sum and use the lower bound $(\nu_2 F-\nu_2 X)\log2$ at 2. This gives (10) with coefficient exactly one in front of $\log X$.

Exceptional components with nondense projection to the torus can be treated by Lemma 3. A proper component with dense projection is generically finite over the torus. This is the remaining case.

## 5. Algebraic functions of rational units

**Lemma 5.** Let $W\subset\mathbb A^1\times T_0$ be proper, irreducible and dominant over $T_0$. Outside a computable proper closed subset of the **base**, all points of $W$ with $X\in\mathbb Q$ and $z\in\Gamma^n$ are covered by a finite computable list of parametrizations

$$
 z_i=c_i u_i^N,\qquad u_i\in\Gamma,\quad c_i\in\Gamma,\qquad X=P(u)/Q(u), \tag{11}
$$

where $N\ge1$ and $P,Q$ are coprime Laurent polynomials over $\mathbb Q$. The list may be empty.

### 5.1. Passing to a finite cover

The case of dimension zero is immediate. If $W$ is geometrically reducible, its rational points lie in the smaller intersection of conjugate components, whose image is contained in a proper closed subset of the base. Otherwise take the normalization $U$ of $T_0$ in $\mathbb Q(W)$. This is an affine, normal, geometrically irreducible variety finite and surjective over $T_0$. After excluding a proper closed subset of the base we have an isomorphism with an open part of $W$ over the base. The complements of the birational isomorphism loci have dimension less than $n$, as do the closures of their projections. The relevant points give rational points of $U$.

If $U\to T_0$ is geometrically finite étale, over $\overline{\mathbb Q}$ it is dominated by a power map $[N]\colon T_0\to T_0$. This is the classification of finite étale covers of a torus, or follows from the Riemann existence theorem and $\pi_1((\mathbb C^\times)^n)=\mathbb Z^n$. One can take $N$ to be the degree, since a subgroup of that index contains $N\mathbb Z^n$. The equation of $W$ therefore splits over $\overline{\mathbb Q}(u)$ after substituting $z_i=c_i u_i^N$. There are only finitely many representatives $c_i$ of $\Gamma/\Gamma^N$. Factorization is effective. If a resulting rational function $r$ is not defined over $\mathbb Q$, the rational points on its graph satisfy $r(u)=r^\sigma(u)$ for some distinct conjugate. This is a proper closed condition after clearing denominators. The images of these exceptions and of poles are proper, since the base map in (11) is finite. The remaining functions have rational coefficients.

### 5.2. Ramified covers

Apply Kawamata's Theorems 26 and 27 to the normal variety $U_{\mathbb C}$ finite and surjective over the torus. Its logarithmic Kodaira dimension $\bar\kappa(U)$ is nonnegative and the map is étale if $\bar\kappa(U)=0$. Thus in the ramified case $\bar\kappa(U)>0$. There is a finite étale cover $\rho\colon\widetilde U\to U$ with a dominant map $\psi\colon\widetilde U\to V$, where $V$ is normal, finite over a quotient torus and satisfies

$$
 \bar\kappa(V)=\dim V=\bar\kappa(U)>0 .
$$

One may choose an irreducible component of the cover dominating $V$. It is still finite étale and surjective over $U$. Since $V$ is finite over a torus, it is affine and has $\dim V$ algebraically independent invertible regular functions. Resolve a projective closure by $Y\to\bar V$ with reduced boundary $D$ over $\bar V\setminus V$. Here we use Kawamata's definition for a singular open variety on p. 271, taking a proper birational resolution over $V$. Exceptional divisors over interior singularities are not added to the boundary. The bundle $\mathcal L=K_Y+D$ is big and has a nonzero section given by the wedge of the logarithmic differentials of the independent units.

These data may be found over a number field $K$, as explained in Section 5.3. Enlarge a computable finite $S$ so that $U\to T_0$ remains finite and $\rho$ remains finite étale outside $S$, the maps and projective models extend, and the inclusions of boundaries used for reduction hold. Include also the primes ramified in $K$. A rational point of $U$ above $z\in\Gamma^n$ extends to an integral section away from $S$ by the valuative criterion for the finite map. Its lifts to $\widetilde U$ are defined over fields of degree at most $\deg\rho$ over $K$, unramified outside $S$ over $K$, by pulling the finite étale cover back to the section. Their images in $V$ are integral away from $S$.

Let $R=[K:\mathbb Q]\deg\rho$. For any subfield $F$ of a lifting field containing $K$,

$$
 d(F)\le \sum_{p\in S_{\mathrm{fin}}}(\log p+\log R),
$$

where the sum is over rational primes under the excluded finite places. In fact the local different exponent is at most $e-1+e\nu_p(e)$ for ramification index $e$. Over the maximal unramified part use an Eisenstein polynomial of a uniformizer. The nonzero terms of its derivative at the uniformizer have distinct valuations modulo $e$, so the valuation is at most that of the leading term. Summing with residue degrees gives the displayed bound.

Outside a proper closed subset of $V$ there is a unique lift to $Y$, and $N_S^{(1)}(D)=0$ since the image of its reduction stays in $V$. Apply (3) over $K$ with $r=\deg\rho$, $\mathcal A=\mathcal L$, $\epsilon=1/2$ and an integer $C$ below the negative of the discriminant bound. This contradicts $h_{\mathcal L}\ge0$ off the zero locus of the chosen section and the exceptional set. Hence all the images are in an effective proper closed subset of $V$. Its inverse image under $\psi$ is proper by dominance. Its image in $T_0$ is proper by finiteness and equality of dimensions. Take the finite union of conjugates over $\mathbb Q$. This gives the required exception on the base.

### 5.3. Effectivity of the geometric reduction

No a priori bound for the degree of the cover in Kawamata's existence theorem is required. It suffices to find one finite system of the following algebraic data.

* A finite étale surjection to $U$ with geometrically integral source, a dominant morphism from it to a positive-dimensional affine geometrically integral $V$ and $\dim V$ independent invertible regular functions on $V$.
* A projective closure $\bar V$, a smooth projective $Y$, a morphism $Y\to\bar V$ which is an isomorphism over a specified dense open, and the reduced inverse image $D$ of the boundary, with simple normal crossings.
* For a very ample $H$ on $Y$, a positive integer $m$ and a nonzero section of $m(K_Y+D)-H$. This witness exists by bigness.

Enumerate finite presentations of these data over number fields. Finiteness has witnesses from monic equations for algebra generators, and finite étaleness from charts on which the finite module is free and relative differentials vanish. Dominance, geometric integrality, dimensions and algebraic independence can be checked with polynomial algorithms. Smoothness and normal crossings are checked in charts by the Jacobian criterion. For sections one can enumerate trivializing charts and regular formulas agreeing on overlaps.

For existence over $\overline{\mathbb Q}$ spread one such complex system, including the identities, finite open covers and witnesses, over a finitely generated $\overline{\mathbb Q}$-algebra. After localization the required properties persist on a nonempty open of the base. For geometric integrality and fiber dimensions this uses constructibility in finite-type families. For the nonzero witnesses one retains the chosen nonzero coefficients or minors. Specialize to a closed point over $\overline{\mathbb Q}$. The resulting finite data are defined over a number field. This proves termination of the search. For any data found, bad-prime exclusions can be computed by clearing denominators and spreading the same finite witnesses. This is a computability argument with no practical time bound.

## 6. From the exceptional graphs to an arithmetic estimate

**Lemma 6.** Fix $m\ge0$, $b_1,\ldots,b_m\in\mathbb Z$, positive integers $A,B$ and rational $\xi>0$. Suppose $t\ge0$, $X$ is a positive integer and

$$
 v_i=2^{s_i}3^{-u_i},\quad 0\le s_i\le At,\quad |u_i|\le At,\quad
 v_i\le BX,\qquad F=X+\sum_i b_i v_i\ne0,\quad \nu_2 F\ge t .
$$

The exponents are integers. Suppose $X+\sum_{s_i<r} b_i v_i\ne0$ for every integer $0\le r\le t$. Then

$$
 t\le \log_2 X+\xi t+C(m,b,A,B,\xi) \tag{12}
$$

with a computable constant. The $s_i$ need not be distinct and other subsums may vanish.

### 6.1. The finite descent

We may assume $X<2^t$. Initially take independent coordinates $z_i=v_i$. At each stage preserve the parametrization

$$
 v_i=c_i z^{\alpha_i},\qquad z\in\Gamma^n,\quad c_i\in\Gamma,\qquad
 \operatorname{rank}(\alpha_i)_{1\le i\le m}=n .
$$

Thus $h(z)\le C_0(t+1)$ for a computable $C_0$ as in Section 3.1. Initially each height $h(v_i)$ is at most $At\log 6$, and at each subsequent stage use a rational left inverse of the exponent matrix. For $n=0$ all $v_i$ are fixed and one can multiply by a fixed odd common denominator and compare with $2^t$. If $f=\sum_i b_i c_i z^{\alpha_i}$ vanishes identically, (12) is immediate from $F=X$.

At $n>0$ apply Lemma 4 with sufficiently small rational tolerance using $h([1:X:z])\le t\log 2+C_0(t+1)$. This gives (12) off the exceptional set. For any proper closed exception **on the base**, apply Lemma 3 and start again with $X$ free and smaller $n$. Composition of the exponent matrices preserves full column rank. For exceptional components above the whole base apply Lemma 5. Substitute (11) and rename the parameters $z$. At this point the dimension is unchanged and $X=P(z)/Q(z)$ with coprime Laurent polynomials. We only need points where $P(z)Q(z)\ne0$. Put $R=P+Q f$. We have $R(z)=Q(z)F\ne0$, so $R\equiv0$ gives an empty case.

Apply Lemma 1 to $R$ at 2, $P$ at 3 and $Q$ at 2 and 3, and Lemma 2 to $Q$. Each further proper exception on the parameter torus goes to Lemma 3, strictly decreasing the dimension. Thus the transition from a free coordinate to a rational function at a given dimension occurs only once along a branch.

### 6.2. Separating supports

For any fixed rational $\lambda>0$, the preceding bounds outside the discarded sets give an integer $1\le E\le\lambda t+C_1$ such that

$$
 \begin{aligned}
 w_2(R)&\ge t+\nu_2 Q(z)-E,\\
 w_3(P)&\ge \nu_3 Q(z)-E,\\
 \nu_p Q(z)-E&\le w_p(Q)\le W_p(Q)\le \nu_p Q(z)+E
 \qquad(p=2,3).
 \end{aligned} \tag{13}
$$

The first two inequalities follow from (6), $R(z)=Q(z)F$ and the integrality of $P(z)/Q(z)$. The last line follows from (6), the elementary lower bound on $\nu_p Q(z)$ and (7). In all cases choose the tolerance small enough that the combined losses after division by $\log p$ are at most $\lambda t$ plus a computable constant. Increase that constant so $|\nu_2 c_i|\le E$ and all nonzero coefficients of $\sum_{i\in I} b_i c_i z^{\alpha_i}$ for all subsets $I$ have orders at 3 at least $-E$. There are only finitely many such coefficients. All bounds may be rounded up.

If $t\le(7m+4)E$, the final estimate below already holds. Otherwise among the $m+1$ integers

$$
 r_j=t-(7j+4)E,\qquad 0\le j\le m,
$$

choose $r$ with $|s_i-r|>3E$ for all $i$. The closed intervals of radius $3E$ are disjoint and there are at most $m$ marks. Define

$$
 f_{\rm lo}=\sum_{s_i<r} b_i c_i z^{\alpha_i},\qquad
 f_{\rm hi}=f-f_{\rm lo}.
$$

For the nonzero polynomials the bounds are $W_2(f_{\rm lo})<r-2E$ and $w_2(f_{\rm hi})>r+2E$. Collecting like characters within a part can only improve the bound. Thus

$$
 W_2(Q f_{\rm lo})<r+\nu_2 Q(z)-E,\qquad
 w_2(Q f_{\rm hi})>r+\nu_2 Q(z)+E.
$$

By (13) and $r\le t-4E$, $w_2(R)$ also exceeds the first threshold. In the identity

$$
 P=R-Qf_{\rm hi}-Qf_{\rm lo}
$$

no monomial of $Q f_{\rm lo}$ can cancel against either of the first two terms. Hence

$$
 \operatorname{supp}(Qf_{\rm lo})\subseteq\operatorname{supp}P.
$$

Now use the other prime. If $f_{\rm lo}\ne0$, additivity of the weights and (13) give

$$
 w_3(f_{\rm lo})=w_3(Qf_{\rm lo})-w_3(Q)
 \ge w_3(P)-w_3(Q)\ge-2E .
$$

Accounting for the coefficients yields $\nu_3 f_{\rm lo}(z)\ge-3E$, also valid at zero with valuation $+\infty$.

The rational number $X+f_{\rm lo}(z)$ is nonzero by hypothesis. Its denominator divides $3^{3E}$ because the original $b_i$ are integers and the original $v_i$ have only powers of 3 as denominators. Its order at 2 is at least $r$ by the full congruence and $s_i\ge r$ for each omitted term. Its absolute value is at most $B' X$ with $B'=1+B\sum_i|b_i|$. Consequently

$$
 2^r\le3^{3E} B'X,\qquad t\le \log_2 X+(7m+10)E+\log_2 B'. \tag{14}
$$

We used $3^{3E}\le2^{6E}$. Taking $\lambda=\xi/(7m+10)$ and the maximum over the finite tree proves (12).

## 7. Two applications

### 7.1. A computable list for the special subspace input

Use the notation of [`CollatzSparseForms.lean`](../../ConjectureLab/CollatzSparseForms.lean). Let $k,h\ge1$ and $c_i\in\mathbb Q$ for $1\le i\le k$. Suppose $x\ge1$, $u,t\ge0$, $H=3^u x>1$ and

$$
 x^h H\le 2^{th},\qquad V_i=2^{s_i}3^{b_i}\le H,\quad
 s_i,b_i\ge0,\qquad H+\sum_i c_i V_i\in 2^t\mathbb Z . \tag{15}
$$

One can compute $H_0=H_0(k,h,c)$ such that $H>H_0$ forces

$$
 H+\sum_{i\in I} c_i V_i=0 \quad\text{for some } I\subseteq\{1,\ldots,k\}. \tag{16}
$$

If no such equation holds, take a common positive denominator $D_0$ for the $c_i$, put $X=D_0 x$, $v_i=V_i/3^u$ and use coefficients $D_0 c_i$ in Lemma 6. The estimate $H\le2^{th}$ gives $s_i\le ht$, $|u-b_i|\le ht$. Also $v_i\le x$. The full sum is $D_0(H+\sum_i c_i V_i)/3^u$ of order at least $t$ at 2. All required partial sums are nonzero. Take $\xi=1/(2(h+1))$ to get

$$
 t\le\log_2 x+\frac{t}{2(h+1)}+C',\qquad
 \log_2 x\le\frac h{h+1}t ,
$$

where the second inequality uses $H\ge x$ in (15). Take $C'\ge0$ an integer including the cost of $\log_2 D_0$. Thus $t\le2(h+1)C'$ and $H_0=2^{2h(h+1)C'}$ suffices.

For the list of hyperplanes in `Sparse.Input` take (16) and add $a Z_0-b Z_1$ with $1\le a,b\le H_0$. These cover the bounded cases by $a=V_1,b=H$. All first coefficients are nonzero. For [`Sparse.Excludes h D c`](../../ConjectureLab/CollatzSparseDescent.lean) one can therefore take any integer

$$
 D>\max\left(H_0,\sum_i |c_i|\right).
$$

Indeed $D V_i\le H$ forces $H\ge D$ and $|\sum_{i\in I}c_i V_i|<H$. For $k=0$ use coprimality of 2 and 3. The effectivity conclusion concerns precisely (15). It gives no general effective subspace theorem.

### 7.2. Direct proof for blocks without trimming a suffix

For one word $w$ of length $p$ with $j$ ones write $2^p T^p x=3^j x+c_w$ on its parity class, where $0\le c_w\le3^p$ by the sum over odd positions. For $p\le L$ put

$$
 M=(3^L+2^L)!,\qquad a(w)=\frac{M c_w}{3^j-2^p},\qquad B=M3^L .
$$

The denominator is nonzero and divides $M$. For $n$ repetitions with source $Y=Mx'$ and output $Z=M T^{pn}x'$,

$$
 2^{pn}(Z+a(w))=3^{jn}(Y+a(w)).
$$

If $Y+a(w)=0$, the equation for one copy gives $T^p x'=x'$. In the absence of a short return both shifted values are nonzero. Also

$$
 2^{pn}\le Y+B,\qquad 2^{pn}Z\le(B+1)^2 3^{jn}Y.
$$

The first follows by divisibility of $Y+a(w)$. The second follows by the triangle inequality and the first bound, using $Y\ge1$.

For $m\le K$ blocks let $Y_i$ be the scaled sources and $Y_{m+1}$ the last output. Let $s_i,u_i$ be the elapsed time and odd count before block $i$, with $s_{m+1}=t$, $u_{m+1}=d$. Put $a_i=a(w_i)$, $a_0=0$, $X=Y_1=Mx$ and $v_i=2^{s_i}/3^{u_i}$. Without a short return we have for each $1\le j\le m$,

$$
 X+\sum_{i=1}^j(a_i-a_{i-1})v_i
 =v_j(Y_j+a_j)=v_{j+1}(Y_{j+1}+a_j)\ne0. \tag{17}
$$

For $j=m$ the order at 2 is at least $t$. Also $v_i\le (B+1)^{2K} X$ by multiplying the growth bounds and using $Y_i\ge1$. These are exactly the conditions of Lemma 6. Take $\xi=\delta/(1+\delta)$ and the maximum over the finite list of coefficient vectors. Absorbing $\log_2 M$ proves (1). The empty word is immediate. Condition (17) is useful even with neighboring equal shifts, which give a zero coefficient.

## 8. Growing block counts

For $j\ge1$ compute $C_j=\max(1,C(j,j,1/j))$ and strictly increasing integers $B_j$ with $B_j\ge jC_j$. Define

$$
 g(b)=\max\big(\{j:B_j\le b\}\cup\{0\}\big).
$$

This is a computable nondecreasing unbounded function. At $b=\lfloor\log_2 x\rfloor$ with $g(b)\ge1$, a first-visit path covered by at most $g(b)$ blocks with words of length at most $g(b)$ satisfies

$$
 d\log_2 3\le 2\log_2 x/g(b),\qquad
 t\le (1+2/g(b))\log_2 x .
$$

This diagonal bound gives no estimate on the growth rate of $g$.

For an alternative uniform statement fix $m\ge1$, take $C(m,L,1)\ge0$ and put $B=\log_2 x+C(m,L,1)+1$. Group $k$ blocks into successive groups of $m$ or fewer. In the absence of a short return, the next group after $s$ steps has length at most $2\log_2 x+2s+C(m,L,1)$ by $T^s x\le2^s x$. Hence

$$
 t+B\le 3^{\lceil k/m\rceil}B. \tag{18}
$$

At any fixed start with no repeated state, take an arbitrary positive integer $A$ and set $m=4A$. If $2^k\le t^A$ then $t\le3B\sqrt t$, so $t\le(3B)^2$. Thus $2^k>t^A$ past a computable threshold. For $L=1$ no assumption about absence of repeats is required.

For a cycle of least period $p>L$ start a lap at a minimum $x_0\le16p^{16}$ by the [cycle minimum bound](cycle-rows.md). Rotating the cut splits at most one block into at most four blocks, since each side consists of full copies and a possible fragment. There is no short return by minimality of $p$. If $2^k\le p^A$ for a cover in any rotation, then (18) with $m=4A$ gives

$$
 p\le3\cdot3^{3/m}\big(5+C(m,L,1)+16\log_2 p\big)\sqrt p .
$$

For example, $\log_2 p\le8p^{1/4}$ for $p\ge1$, so $p\le[9(133+C(m,L,1))]^4$. This gives effective thresholds for any fixed multiplier of $\log_2 p$ in the lower bound on the number of blocks. It does not establish a positive limiting fraction of parity changes, exclude every nontrivial cycle or exclude escape.

For a different set of quantifiers, [the counting and binary certificate argument](mantissa-runs.md) gives explicit unconditional bounds with a growing number of odd runs, at the cost of an exceptional fraction in the sampling sets.
