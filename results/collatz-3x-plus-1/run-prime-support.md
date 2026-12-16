# Simple prime divisors of Collatz starts with a bounded number of runs

Let $T(2n)=n$ and $T(2n+1)=3n+2$. Start at an odd integer $x>1$ and suppose the first visit to 1 has input parity word

$$
  1^{a_1}0^{b_1}\cdots 1^{a_k}0^{b_k},
  \qquad a_i,b_i\ge 1.
$$

Write

$$
 d=\sum_i a_i,\qquad B=\sum_i b_i,\qquad t=d+B,\qquad
 q=\frac{x+1}{2^{a_1}},\qquad
 R_1(q)=\sum_{\substack{p>3\\ \nu_p(q)=1}}\log p,\qquad
 R(q)=\log\operatorname{rad}(6q).
$$

All logarithms are natural unless marked. In particular $t$ counts steps of $T$, and the ordinary time is $t+d$. The first odd run gives $a_1=\nu_2(x+1)$.

**Conditional theorem.** Assume V as specified below. For each $k\ge1$ one can compute rational $\eta_k>0$ and an integer $C_k\ge0$ such that every such first visit satisfies

$$
 R_1(q)\ \ge\ \eta_k t-C_k. \tag{1}
$$

In particular, for each finite set of primes $S_0$ containing 2 and 3 there are effectively only finitely many such paths for which every prime outside $S_0$ dividing $x+1$ does so to order at least two. This includes all powerful $q$, and all $q$ of the form $u v^m$ where the prime divisors of $u$ belong to $S_0$ and $m\ge2$ is arbitrary. The assertion is uniform in $m$. Indeed the left side of (1) is then bounded by $\sum_{p\in S_0}\log p$, and a bound on $t$ gives a finite search. More generally, for any $m\ge2$ the same lower bound holds for $\sum_{p>3,\ m\nmid\nu_p(q)}\log p$.

We also give a coefficient for the radical including the primes occurring to higher order. Let $H$ be the logarithmic projective height of the $2k$ signed unit terms in (2) below, or of those terms together with minus their sum. These conventions differ by at most $\log(2k)$. For every rational $\epsilon>0$ one has effectively

$$
 H\ \le\ (\lambda_k+\epsilon)R(q)+C_{k,\epsilon},
 \qquad
 \lambda_1=1,\quad \lambda_2=4/3,\quad \lambda_k=k-1\quad(k\ge3).
$$

The coefficient at two runs is sharp by the [classification of two exceptional lines](two-run-radicals.md). For $k\ge3$ Section 5 actually replaces $k-1+\epsilon$ by $k-1-\delta_k$ for some computable $\delta_k>0$. There is no optimality claim in this range. For an unconditional result on the part of $q$ outside a set of primes, with multiplicities retained, see [the logarithmic estimates for repeated words](smooth-shift-runs.md).

The arithmetic input V is Theorem A, pp. 2–3 of the manuscript OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026, with effective exceptional sets and the option of prescribing a constant. We use the statement and height conventions in [Sections 1–3 of the effective repeated-word estimate](effective-runs.md). We have not verified the external proof or its Lean build. We use only rational points and the part of that estimate which does not need Kawamata's theorems. Sections 1, 3 and the polynomial arguments below are unconditional.

The proof keeps track of the factors appearing **exactly once** after each specialization to a torus. A loss on exceptional divisors of a resolution can be made arbitrarily small by using V twice. A loss from true multiplicity in the torus persists. The special signs of the run sum and its orders at 3 force a simple root in every relevant one-variable direction.

## 1. The run sum

Put $W_i=2^{b_i}$, $U_i=(2/3)^{a_i}$ for $i\ge2$ in the latter definition, and set

$$
 P_i=\prod_{j=1}^i W_j,\quad P_0=1,\qquad
 Q_i=\prod_{j=2}^i U_j,\quad Q_1=1.
$$

Let $x_i$ be the odd source of run $i$, with $x_1=x$ and $x_{k+1}=1$. The identity $3^{a_i}(x_i+1)/2^{a_i}=1+W_i x_{i+1}$ shows $3\nmid x_{i+1}$ and gives by substitution

$$
 \begin{aligned}
 3^{a_1}q=G
 &=\sum_{i=1}^{k-1}Q_i P_{i-1}(1-W_i)+Q_kP_{k-1}(1+W_k)\\
 &=1-\sum_{i=1}^{k-1}Q_i(1-U_{i+1})P_i+Q_kP_k. \tag{2}
 \end{aligned}
$$

The first line has $2k$ signed terms. Their orders at 2 strictly increase from 0 to $B+d-a_1$. No nonempty subsum vanishes. Multiplication by $3^{d-a_1}$ gives a primitive integer tuple, since the minimum orders at 2 and 3 are both zero after multiplication. Its last coordinate is $2^{B+d-a_1}$ and its sum is $3^d q$. In particular $H\ge B\log 2$.

We will often use

$$
 3^d x\le 2^t,\qquad (\log_2 3-1)d\le B,\qquad t\le3B. \tag{3}
$$

The first inequality follows by dropping the positive error terms in the affine formula for $T^t$. The last uses $3^2>2^3$.

## 2. Counting primes once on a torus

Let $\Gamma=\{2^i3^j:i,j\in\mathbb Z\}$, $z\in\Gamma^r$, and let $F$ be a nonzero rational Laurent polynomial. For a nonempty finite set of exponents $I$ put

$$
 h(z)=h([1:z_1:\cdots:z_r]),\qquad H_I(z)=h([z^\alpha]_{\alpha\in I}).
$$

Define $F_{\rm red}$ to be the product of the distinct nonunit irreducible factors of $F$ over $\mathbb Q$, and $F_1$ to be the product of just the factors of multiplicity one in $F$. Multiplication by a nonzero rational constant or a Laurent monomial is immaterial. Empty products have height zero. We always evaluate away from $F(z)=0$.

**Lemma 1 (two uses of V).** Under V, given rational $\theta>0$, outside a computable proper closed subset of the torus we have

$$
 \begin{aligned}
 H_{\operatorname{supp} F}(z)
 &\le e\sum_{\substack{p\notin S\\ \nu_p F(z)>0}}\log p+\theta h(z)+C,\\
 H_{\operatorname{supp} F_1}(z)
 &\le\sum_{\substack{p\notin S\\ \nu_p F(z)=1}}\log p+\theta h(z)+C . \tag{4}
 \end{aligned}
$$

Here $e$ is the largest multiplicity in $F$, taken as 1 for a monomial. The finite exceptional set of places $S$ contains $2,3,\infty$ and any specified finite set of places. All constants are computable. One may choose $S$ in advance sufficiently large for the finitely many geometric models and coefficient lists used in the proof.

**Proof.** The assertion is immediate in dimension zero or for a monomial. For the first inequality let $I=\operatorname{supp}F$. On a smooth projective toric compactification $X$ with boundary $B_X$, make the monomial map $\phi=[z^\alpha]_{\alpha\in I}$ a morphism. Also refine the fan of $\mathbb P^r$ to use $h(z)$ for a big height. The pullback $\Delta$ of the hyperplane of coefficients of $F$ contains no toric stratum. This follows by restricting to each orbit, where the surviving characters of the corresponding face are distinct.

Take a projective log resolution $\pi:Y\to X$ of $B_X+\Delta$. Put $B'=(\pi^{-1}B_X)_{\rm red}$ and let $D$ be the reduced strict transform of $\Delta$. Use the invariant form $\omega=\bigwedge_i d\log z_i$ as a section of each of

$$
 \mathcal L_0=K_Y+B',\qquad \mathcal L_1=K_Y+B'+D .
$$

Its zero divisors are respectively $A$ and $A+D$. Every exceptional divisor above $\Delta$ with positive order in $\pi^*\Delta$ occurs in $A$ with coefficient at least 1. For an interior center the differential has deficient rank there. Over the boundary, in local toric coordinates the residue of the form contains all the logarithmic differentials along the center's orbit. These are dependent since the center is in a proper subvariety of that orbit. See [Section 2.1 of the effective estimate](effective-runs.md) for the coordinate proof. The remaining components of $\pi^*\Delta$ have coefficients at most $e$ because the characteristic is zero. Consequently, with $M=\max_E\operatorname{ord}_E(\pi^*\Delta)$,

$$
 \pi^*\Delta\le eD+M A\le e(A+D)+M A. \tag{5}
$$

The functions $g_\alpha=z^\alpha/F$ have poles bounded by $\pi^*\Delta$. Write $\lambda_{i,v}$ for the nonnegative local heights of the two sections as in [Section 1.2 of the effective estimate](effective-runs.md). Then

$$
 \log\max_\alpha |g_\alpha(z)|_v
 \le e\lambda_{1,v}+M\lambda_{0,v}+c_v .
$$

For clarity, use generating lists $b_{ij}$ of sufficiently positive auxiliary bundles and lists of embedding sections $a_{ij}$ of their sums with $\mathcal L_i$, including the products $\omega b_{ij}$. By (5) the section $g_\alpha\omega_1^e\omega_0^M$ is regular, where the subscript identifies the bundle. Multiply by $b_{1j}^e b_{0l}^M$. A sufficiently high power of the resulting section is a homogeneous polynomial in the embedding coordinates $a_{1j}^e a_{0l}^M$ and the other monomials of bidegree $(e,M)$. This follows from Serre vanishing for the ideal of the image under the Segre and Veronese embeddings. One can search for that power by linear algebra. Taking maxima gives the displayed inequality, with a computable coefficient bound $c_v$ vanishing away from finitely many places.

Sum over all places. The left side is $H_I(z)$ by the product formula. The two right-hand heights are bounded by V with tolerance $\theta/(e+M)$ each. The truncated count for $B'$ is zero, since the image point is a torus point of units outside $S$. For $B'+D$ a prime of contact must have $\nu_p F(z)>0$, and contributes once. All reductions and inclusions used here hold after removing finitely many computable primes from the models. The images of the two exceptional sets, together with the complement of the isomorphism open, lie in a computable proper closed subset. This proves the first inequality, with coefficient one for a reduced $F$ even when its closure has singularities.

For the second inequality enlarge $S$ to include the primes of denominators and nonunit scalar factors in the factorizations. For $p\notin S$ each factor has nonnegative order, and the unit prefactor has order zero. For any such polynomial $J$ the product formula gives

$$
 \sum_{p\notin S}\nu_p J(z)\log p
 =\sum_{v\in S}\log|J(z)|_v
 \le H_{\operatorname{supp}J}(z)+O_J(1)
$$

by the triangle inequality and the unit property of all monomials. Apply the first inequality to $J=F_{\rm red}$, with tolerance $\theta/2$. It gives

$$
 \sum_{p\notin S}(\nu_p F_{\rm red}(z)-1)_+\log p\le(\theta/2)h(z)+C'.
$$

If $p\notin S$ divides $F_1(z)$ and $\nu_p F_{\rm red}(z)=1$, precisely one factor contributes and $\nu_p F(z)=1$. All primes dividing $F_1(z)$ for which this fails cost at most the last displayed sum. Apply the first inequality again to the reduced $F_1$ with tolerance $\theta/2$ and take the union of the exceptional sets. This proves (4). $\square$

## 3. A simple root in every direction of increasing zero lengths

Fix any genuine path as in Section 1. In (2) keep $U_i$ fixed and replace $W_i$ by $W_i T^{r_i}$, where $r_i$ are nonnegative integers with $n=\sum_i r_i>0$. Here $T$ in a polynomial denotes an indeterminate. Write $P(T)$ for the result.

**Lemma 2.** The polynomial $P(T)$ has a simple nonzero complex root.

**Proof.** Let $h$ and $j$ be the first and last indices with $r_i>0$. With $s_i=\sum_{\ell\le i}r_\ell$ we have

$$
 P(T)=1-\sum_{i=1}^{k-1}Q_i(1-U_{i+1})P_i T^{s_i}+Q_kP_k T^n
     =A-\sum_{l=1}^{n-1}B_l T^l+C T^n. \tag{6}
$$

Here $B_l\ge0$, and $A\ne0$ since all the terms added to 1 in the constant coefficient have positive order at 2. The coefficient of $T^n$ is

$$
 C=Q_j P_j x_{j+1}>0.
$$

Indeed all terms from index $j$ onwards in the second line of (2) sum to $Q_jP_j x_{j+1}$ by the recurrence for the odd sources. This also holds when $j=k$.

There is an extra restriction from the prime 3. Write $D_i=\sum_{\ell=2}^i a_\ell$ with $D_1=0$. The orders at 3 of the negative contributions in the first expression in (6) are $-D_{i+1}$, strictly decreasing with $i$. As $3\nmid x_{j+1}$, we get

$$
 \nu_3 A=-D_h,\qquad \nu_3 C=-D_j,\qquad
 \nu_3 B_{s_{j-1}}=-D_j\quad\text{if }h<j. \tag{7}
$$

The last group of internal terms ends at index $j-1$, and in each group the minimum order occurs once.

Divide all exponents in the support by their greatest common divisor, keeping the coefficients. A simple nonzero root of the resulting polynomial gives simple nonzero roots before the division. For the rest of the proof let $n$ and the indices refer to the divided exponents. If $n=1$ the claim is immediate. If $n=2$ the middle coefficient must be present. A double root would require $B_1^2=4AC$, impossible by (7) since $h<j$ and $\nu_3 A>\nu_3 B_1=\nu_3 C$.

Suppose now $n\ge3$. If $A<0$, Descartes' rule of signs gives exactly one positive root counted with multiplicity. If $A>0$ and $P$ is negative somewhere on the positive axis, there are two distinct positive roots and at most two with multiplicity. Both cases give the claim.

It remains to consider $A>0$ and $P(r)\ge0$ for all $r>0$. Use the continuous family

$$
 P_\lambda(T)=A-\lambda\sum_{l=1}^{n-1}B_l T^l+C T^n,\qquad 0\le\lambda\le1 .
$$

On the rays $T=r\exp(2\pi i m/n)$, $1\le m<n$, we have

$$
 \left|\lambda\sum_l B_l T^l\right|
 \le\lambda\sum_l B_l r^l\le A+C r^n=|A+C T^n|.
$$

Even in case of equality, a zero requires $T^l$ positive real for every $l$ with $B_l>0$. Together with $T^n>0$ this contradicts the greatest common divisor being 1. Thus none of these rays contains a zero throughout the homotopy. The nonzero constant and leading coefficients bound all roots away from zero and infinity uniformly in $\lambda$. By the argument principle on truncated sectors, the number of roots counted with multiplicity between any two successive rays in this list is constant. At $\lambda=0$ it is one. There are $n-2$ such sectors, so at least one root is simple at $\lambda=1$. $\square$

The assertion that $P$ is not a perfect power would be insufficient for (1). A polynomial can have all its roots multiple while its multiplicities have greatest common divisor 1. The sector argument gives the required statement about individual roots.

## 4. Exceptional sets and proof of (1)

### 4.1. Keeping the two groups of parameters separate

We describe a finite descent. At a node write

$$
 b=b^0+L f,\qquad (a_2,\ldots,a_k)^{\mathsf t}=a^0+K g,
 \qquad f\in\mathbb Z^r,\quad g\in\mathbb Z^s,
$$

using integer data with both matrices of full column rank. Initially the matrices are identities and the translations zero. Substitute the corresponding Laurent monomials for $W_i,U_i$ in (2), with torus parameters

$$
 z=(2^{f_1},\ldots,2^{f_r},(2/3)^{g_1},\ldots,(2/3)^{g_s})\in\Gamma^{r+s}.
$$

Call the resulting Laurent polynomial $F$. Where the node contains a path, no sum of coefficients from merging identical characters can be zero, by the distinct orders at 2 of the original terms at that path. If a group vanishes identically, discard the node. Otherwise

$$
 H=H_{\operatorname{supp} F}(z)+O(1),\qquad h(z)\le C_0(B+1). \tag{8}
$$

The first comparison uses fixed rational multipliers and duplication or removal of identical projective coordinates. For the second use rational left inverses of the two matrices and (3). Both constants are effective at the node. Also the exponent differences of the support span dimension $r+s$. In the first line of (2) ratios of successive unsigned terms recover the $W_i$ and $U_i$ alternately. Merging equal characters preserves their differences, and the row spaces of $L,K$ span the two parameter spaces.

Whenever we apply Lemma 1 at such a node, cover its proper exceptional set on $\Gamma^{r+s}$ by the computable finite list of translates from [Lemma 3 of the effective estimate](effective-runs.md). This step also assumes V. On each translate a nonzero character relation holds,

$$
 z_W^u z_U^v=\kappa\in\Gamma .
$$

Taking $\nu_3$ and $\nu_2+\nu_3$ gives two separate linear constraints,

$$
 v\cdot g=-\nu_3\kappa,\qquad
 u\cdot f=\nu_2\kappa+\nu_3\kappa .
$$

At least one constraint is nontrivial. Solve over the integers by unimodular changes of variables. A consistent system gives a node of the prescribed type with strictly smaller total dimension. Enlarging a translate to the points satisfying these constraints alone is harmless, as the estimates at the next node will be proved for every path there. This procedure terminates with a finite tree. When $B$ is bounded, including when $r=0$, use (3) to handle the node directly.

### 4.2. Width of the factors of multiplicity one

Consider the real polyhedron $b^0+Lf\ge\mathbf 1$ and discard it if empty. If bounded, it gives an effective bound on $B$. Otherwise its recession cone has a nonempty compact rational section

$$
 \mathcal C=\{v: Lv\ge0,\ \mathbf 1^{\mathsf t}Lv=1\}.
$$

Compactness follows from injectivity of $L$. Put $I=\operatorname{supp}F_1$ and define

$$
 w(v)=\max_{\alpha,\beta\in I}(\alpha_W-\beta_W)\cdot v.
$$

If the node has even one path, $w(v)>0$ on $\mathcal C$. Indeed the existence of a direction of width zero is a rational linear feasibility condition. If it holds, multiply a rational solution by a positive integer to obtain an integral vector $v'$ with $r_i=(Lv')_i\ge0$ and $\sum_i r_i>0$. At a path of the node replace each $z_{W,i}$ by $z_{W,i}T^{v'_i}$, keeping $z_U$ fixed. This gives exactly (6) before dividing the exponents. The factor $F_1$ specializes to a nonzero monomial in $T$ since the width is zero and $F(z)\ne0$ at $T=1$. Every other nonunit factor of $F$ has multiplicity at least two and cannot specialize to the zero polynomial. Thus the specialization has no simple nonzero root, contradicting Lemma 2.

We can therefore discard any node with zero minimum width. This test requires no search for a path. At every remaining node compute the positive rational minimum $c$ of $w$ on $\mathcal C$ by linear programming. There is a computable constant $C_1$ such that

$$
 w(f)\ge (c/2) B-C_1 \tag{9}
$$

on the affine polyhedron. To see this, introduce the variable $w$ bounded below by all the linear forms in the maximum defining $w(f)$. Minimize $w-(c/2)\mathbf 1^{\mathsf t}(b^0+Lf)$ on the resulting polyhedron. The objective is nondecreasing on every recession direction by homogeneity and the definition of $c$. Thus its infimum is finite and computable.

For a ratio of two monomials of $I$, the value of $\nu_2+\nu_3$ is exactly $(\alpha_W-\beta_W)\cdot f$, since this combination kills the $U$-parameters. Projecting the height onto the two coordinates shows

$$
 w(f)\le \left(\frac1{\log2}+\frac1{\log3}\right)H_I(z). \tag{10}
$$

Using $\nu_2$ alone here could include an unwanted contribution from the odd lengths.

### 4.3. Choice of tolerances

Compute the width bound before calling Lemma 1. By (9) and (10), choose a rational $\gamma>0$ and a computable $C_2$ with $H_I(z)\ge\gamma B-C_2$. Take $\theta$ in (4) small enough that $\theta C_0\le\gamma/2$ in (8). Outside the resulting exceptions, $F(z)=3^{a_1}q$ gives

$$
 R_1(q)\ge H_I(z)-\theta h(z)-C
 \ge(\gamma/2)B-C'\ge(\gamma/6)t-C'.
$$

Apply Section 4.1 to the exceptions. Take the smallest positive coefficient and a common upper bound on the constants over the finite tree, absorbing the bounded nodes by (3). This proves (1). No estimate of the running time of this procedure is asserted.

## 5. A radical coefficient from the number of distinct roots

For $k\ge3$ the following argument actually saves a computable positive constant from $k-1$. It uses the effective smallness of the odd count in addition to (4).

**Lemma 3.** For $k\ge3$ let $N$ be the number of distinct complex roots of (6), of degree $n$. Then

$$
 n<(k-1)N. \tag{11}
$$

**Proof.** Since the constant is nonzero, replacing $T$ by a positive integral power multiplies both sides by the same integer. Reduce to greatest common divisor 1 as in Lemma 2. A polynomial with $l$ nonzero terms has no nonzero root of multiplicity $l$ or greater. Indeed, evaluating the first $l$ powers of the Euler operator $T\,d/dT$, beginning at power zero, yields a Vandermonde matrix on the distinct exponents.

There are at most $k+1$ terms. If all multiplicities are at most $k-1$, Lemma 2 supplies a simple root, proving the strict inequality. Otherwise there are exactly $k+1$ terms and a root $\rho$ of multiplicity $k$. All $r_i$ in (6) must then be positive, so the coefficient signs are $+,-,\ldots,-,+$. Write the terms as $c_i T^{e_i}$, $0=e_0<\cdots<e_k=n$.

For any root $\sigma$ of multiplicity at least $k-1$, the vector $(c_i\sigma^{e_i})_i$ is in the kernel of the rows $(e_i^l)_i$ for $0\le l\le k-2$. This kernel has dimension two, with basis $(c_i\rho^{e_i})_i$ and $(e_i c_i\rho^{e_i})_i$ by the multiplicity of $\rho$. Thus, for some $b\in\mathbb C$,

$$
 (\sigma/\rho)^{e_i}=1+b e_i\qquad(0\le i\le k).
$$

If $|\sigma/\rho|\ne1$, the exponential $|\sigma/\rho|^{2x}$ and the polynomial $|1+bx|^2$ of degree at most two agree at $k+1\ge4$ real arguments. This contradicts Rolle's theorem applied three times since the third derivative of the exponential never vanishes. If $|\sigma/\rho|=1$, the polynomial is identically 1, so $b=0$. The greatest common divisor condition gives $\sigma=\rho$. Thus every other root has multiplicity at most $k-2$.

In particular $\rho$ is real by conjugation and negative by Descartes' rule. The kernel vector $(c_i\rho^{e_i})_i$ of the rows with $0\le l\le k-1$ has alternating signs. Indeed it is proportional to $(1/\prod_{j\ne i}(e_i-e_j))_i$ by Lagrange interpolation. Since the signs of the $c_i$ change at the first gap and the last gap, both these exponent gaps are even. Therefore $n\ge k+2$.

For $N\ge3$ we now have $n\le k+(N-1)(k-2)<(k-1)N$. If $N=2$, the other root must be simple by Lemma 2, giving $n=k+1$, a contradiction. The case $N=1$ is likewise impossible. $\square$

To transfer (11) use the descent of Section 4 with $I=\operatorname{supp}F_{\rm red}$. For every rational direction in $\mathcal C$ rescale to $v'$ as in Section 4.2. The specialization of $F_{\rm red}$ is a nonzero Laurent polynomial vanishing at all $N$ distinct roots of (6), since at $T=1$ all factors are nonzero. Its degree after removal of a monomial is at most $w(v')$. Thus

$$
 w(v')\ge N>\frac{\mathbf 1^{\mathsf t}Lv'}{k-1}.
$$

The minimum of the new $w$ on $\mathcal C$ is attained at a rational point of the linear program including the epigraph variable. Consequently, on a node admitting a path its computed minimum $c$ is strictly greater than $1/(k-1)$. Discard a node violating this necessary condition. For the rest we may use any rational $c'$ strictly between $1/(k-1)$ and $c$ in place of $c/2$ in (9).

To keep the coefficient precise, observe that

$$
 H_I(z)\ge w(f)\log 2-O(d+1),\qquad
 H\le B\log2+O_k(d+1).
$$

For the first inequality project onto a pair of exponents realizing the width and take the order at 2. The contribution of $g$ is bounded by a computable multiple of $d+1$ by the left inverse of $K$. The second follows by bounding each coordinate in the primitive integer tuple of Section 1. By [equation (8) and Section 3.1 of the effective estimate](effective-runs.md), for every rational $\tau>0$ one has $d\le\tau B+C_{k,\tau}$ effectively, using (3) and the height upper bound. This is a separate application of V, already including its own exceptional descent.

Apply the first part of (4) to $F_{\rm red}$ with $e=1$, noting that its nonzero prime contacts outside $S$ are the same as those of $F$. Use (8), and choose $\tau$ and the tolerance in (4) sufficiently small at the node. This gives

$$
 R(q)\ge c''H-C''
$$

for a computable rational $c''$ strictly between $1/(k-1)$ and $c'$, away from the new proper exceptional set. Continue the descent and take the minimum of these coefficients. We have proved that for $k\ge3$ there is a computable rational $\delta_k>0$ with

$$
 H\le(k-1-\delta_k)R(q)+O_k(1).
$$

For $k=1$ apply (4) to $1+W_1$ on the one-dimensional torus. The finite exception has computably bounded rational points, and the tolerance can be absorbed since $H=h(W_1)+O(1)$. For $k=2$ use [the two-run argument](two-run-radicals.md).

## 6. Quantifiers

The finite search from (1) can be applied to a computably growing number of runs, without a useful rate. For example, fix $S_0$ and for each $j\ge1$ compute an upper bound $T_j$ for all paths of the indicated prime type with at most $j$ runs. Enlarge the bounds to be strictly increasing with $T_j\ge j$. As $x<2^t$, every such start with $\lfloor\log_2 x\rfloor\ge T_j$ must use more than $j$ runs if it reaches 1. Thus $j$ can be replaced by the computable unbounded inverse of the thresholds. This gives no estimate of their growth. The conclusion concerns the arithmetic of starts of first visits. Neither convergence, exclusion of cycles nor a clock for unrestricted starts follows.
