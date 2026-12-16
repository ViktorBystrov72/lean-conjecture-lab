# Truncating prime orders in sparse sums with moving coefficients

This note is conditional on **V**, the effective truncated Vojta inequality at rational points as in [the moving-frame theorem, §1](vojta-moving-forms.md). The source of V is [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A, December 11, 2026](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). Its proof and its formal developments have not been checked here. All effective Diophantine conclusions below use this input.

In a sum of $s$ monomials we can cap the order of the output at $s-1$ if the heights of the coefficients and the prime support of the variables are charged separately. For a first visit with $k$ runs of ones this reduces the cap in [the general integer estimate, (16)](vojta-moving-forms.md) from $k(2k-1)$ to $k$. This controls the sum of **all** excess orders above the cap. It complements the [lower bound for primes of order one](run-prime-support.md).

## 1. Statement

All logarithms are natural. Use the maximum projective height $h$, and for an affine list $z$ write $h^*(z)=h([1:z])$. For a finite nonempty $I\subset\mathbb Z^r$ put
$$
         H_I(w)=h([w^\mu]_{\mu\in I}).
$$
Let $\mathcal P$ be any finite set of primes, $L=\sum_{p\in\mathcal P}\log p$ and $\Gamma_{\mathcal P}$ the group of nonzero rational numbers supported on $\mathcal P$, allowing either sign. Let
$$
         F(w)=\sum_{i=1}^s c_i w^{\mu_i},\quad
         w\in\Gamma_{\mathcal P}^r,\quad c_i\in\mathbb Q^\times,
         \qquad I=\{\mu_1,\ldots,\mu_s\}.
$$
Assume that no nonempty subsum vanishes, including the whole sum. For rational $z\ne0$ write $\nu_p^+(z)=\max(0,\nu_p z)$.

**Theorem 1, conditional on V.** Given the exponent list and rational $\delta>0$ one can compute a constant $C$ such that
$$
    H_I(w)\le
      \sum_{p\notin\mathcal P}\min(\nu_p^+(F(w)),s-1)\log p
        +\delta h^*(w)+C(1+h^*(c)+L).                            \tag{1}
$$
There is no additional exceptional set. The constant is independent of the coefficients, $\mathcal P$ and the point. The list may have repeated exponents, since one can merge them at a cost $O_s(1+h^*(c))$ in the new coefficient heights. No merged coefficient vanishes by hypothesis.

For instance take any nonzero rational $z_1,\ldots,z_s$ without a zero subsum and use $1,z_2/z_1,\ldots,z_s/z_1$ as the monomials, with all coefficients one. Then $h^*(w)=h([z_1:\cdots:z_s])$ and we may take $\mathcal P$ to consist of just the primes in the ratios. For every $\epsilon>0$ rational we get
$$
 h([z_1:\cdots:z_s])\le
   (1+\epsilon)\sum_{p\notin\mathcal P}
         \min\left(\nu_p^+\left(\sum_i z_i/z_1\right),s-1\right)\log p
       +C_{s,\epsilon}(1+L).
$$
The ratio height is unchanged by common rational scaling. For primitive integers and this choice of $\mathcal P$ the excluded primes are exactly those dividing some $z_i$.

## 2. A squarefree polynomial over a coefficient variety

We first allow a base parameter $z$ on an integral subvariety $Z\subseteq(\mathbb P^1)^m$ defined over $\mathbb Q$, in the open of finite entries. Use $h_Z(z)=\sum_i h([1:z_i])$ there. Denote the function field by $K=\mathbb Q(Z)$. Let
$$
                  G=\sum_{\mu\in J} b_\mu(z)W^\mu
                                     \in K[W_1^{\pm1},\ldots,W_r^{\pm1}]
$$
have all listed coefficients nonzero in $K$ and be squarefree in this Laurent ring. Monomial factors are units.

**Lemma 2, conditional on V.** Given rational $\theta>0$, off a computable proper closed subset of $Z\times\mathbb G_m^r$, at rational points with $w\in\Gamma_{\mathcal P}^r$ we have
$$
      H_J(w)\le
         \sum_{\substack{p\notin\mathcal P\\ \nu_p G(z,w)>0}}\log p
           +\theta h^*(w)+C_{Z,G,\theta}(1+h_Z(z)+L).            \tag{2}
$$
The exceptional set can include all points where a coefficient has a pole or vanishes, and the zeros of $G$. If $J$ is a singleton the left side is zero.

### 2.1. Compactification and divisors

Work over a smooth projective model $Z_0$ birational to $Z$. On a dense open $U$ we have an isomorphism, all coefficients are units and a chosen rational top differential $\tau$ on $Z_0$ has neither zeros nor poles. For dimension zero at a rational point use $1$ as the differential. We may arrange that the complement of $U$ is supported on an effective divisor $B_Z$ by shrinking the open. The height of $B_Z$ in a fixed presentation is at most $O(1+h_Z(z))$ on a suitable open. Indeed an ample twist gives a difference of generated bundles, and the coordinates of the two maps to projective spaces are rational functions of the original affine entries on finitely many smaller charts. The height upper bound follows by polynomial evaluation. The same reasoning applies to any fixed embedding height of $Z_0$.

Choose a smooth projective toric compactification $X$ with boundary $B_X$ on which the monomial maps for $J$ and for $\{0,e_1,\ldots,e_r\}$ are morphisms. A smooth projective common refinement of the associated fans suffices. Over $U\times X$ let $\Delta$ be the pullback of the hyperplane with coefficients $b_\mu(z)$ under the first map. No toric stratum in any fiber is contained in $\Delta$ over this open. On an orbit the surviving terms are distinct characters of a face, up to one common monomial, with nonzero coefficients. Over the generic point the horizontal divisor has multiplicities one by squarefreeness and characteristic zero.

On $Z_0\times X$ take a projective log resolution $\pi:Y\to Z_0\times X$ of the closure of $\Delta$ and the boundary. Denote by $B$ the reduced inverse image of the union of the two boundaries and by $D$ the reduced strict transform of the components of $\Delta$ dominating the base. Write $\pi_Z$ for the map to $Z_0$ and
$$
       \omega=\pi^*\left(\tau\wedge
                      \bigwedge_{i=1}^r\frac{dW_i}{W_i}\right).
$$
For a sufficiently large effective integral multiple $F_Z$ of $B_Z$, this is a regular section, using the natural inclusion, of both bundles
$$
        \mathcal L_0=K_Y+B+\pi_Z^*F_Z,\qquad
        \mathcal L_1=K_Y+B+D+\pi_Z^*F_Z .
$$
Its zero divisors in them are $A$ and $A+D$. We can choose $F_Z$ and $M\ge1$ effectively so that for every $\mu\in J$
$$
            \operatorname{div}_{\infty}(W^\mu/G)\le D+M A.       \tag{3}
$$
Here $\operatorname{div}_{\infty}$ is the pole divisor. We give the details because treating strict transforms and exceptional divisors with the same multiplicity would change the cap in (1).

Over $U$ the logarithmic volume form is regular as a section of $K_Y+B$. The only possible poles of the functions in (3) lie above $\Delta$, by the monomial map and its hyperplane. At a nonexceptional prime over $\Delta$ they are at most simple. In fact over $U$ the divisor $\Delta$ has no vertical component. A vertical divisor would have to contain a whole fiber over the generic point of a base divisor, contrary to the nonzero coefficient condition.

Let an exceptional prime have center in $\Delta$ over $U$. For a center in the torus the rank of the differential on that divisor is deficient since the center has codimension at least two. The volume form vanishes there as an ordinary top form. For a center in the toric boundary work in a smooth toric chart at its generic orbit, with boundary parameters $x_1,\ldots,x_j$ and the remaining torus coordinates invertible. The residue of $\omega$ along the exceptional prime is a sum of terms, each containing the pullbacks of $\tau$ and of **all** the logarithmic differentials in the invertible orbit coordinates. This follows by writing $x_i=u_i t^{m_i}$ along the exceptional prime with parameter $t$ and expanding the wedge. These base and orbit differentials have zero wedge on the prime, since the center is contained in a proper subvariety of the product of the base open and that orbit. Thus the residue vanishes and the prime occurs in $A$ with coefficient at least one. This argument includes centers projecting into proper subvarieties of $U$. For every prime over the complement of $U$ one may enlarge $F_Z$ so that $A$ has positive order there whenever needed, since the pullback of $B_Z$ has positive order. There are only finitely many divisor coefficients to check. This proves (3).

### 2.2. Heights and contacts

The sections $\omega_i$ of $\mathcal L_i$ so obtained give the global height bound
$$
               H_J(w)\le h_{\mathcal L_1}(P)+M h_{\mathcal L_0}(P)+O(1)
                                                                    \tag{4}
$$
on a dense open, where $P$ is the lift of $(z,w)$. Indeed by (3) the sections $(W^\mu/G)\omega_1\omega_0^M$ are regular. They give the monomial map on that open. For an effective height comparison, present $\mathcal L_1+M\mathcal L_0$ using a sufficiently positive generated auxiliary bundle and include the products of all these sections with its generators among the generators of the sum. The projective maximum at each place is at least the maximum of this sublist. Summing gives (4) by the product formula and additivity up to a computable bounded term. Equivalently one can compare presentations by making the generated positive bundles very ample, passing to high powers and expressing sections in the embedding coordinates. The identities and bounds on their coefficients can be found by projective linear algebra.

Apply V to $B$ and $B+D$ with the pullback of the product of a fixed ample embedding on $Z_0$ and the second monomial map on $X$. This is big since that product map is generically finite. Its height is $h^*(w)+O(1+h_Z(z))$ on the chosen open. Use tolerance $\theta/(M+1)$ for both calls. The additional fixed base heights in (4) are $O(1+h_Z(z))$.

Off finitely many fixed primes the models, morphisms, boundary conditions and stated identities hold over the integers. A contact with $B$ occurs only over a prime in $\mathcal P$ or a prime of reduction outside $U$ on the base. These cost at most $L+O(1+h_Z(z))$ in total. To see the base bound, one can take any fixed homogeneous equation vanishing on the closed complement and nonzero at the point, in a finite defining list, using primitive integral projective coordinates. The sum of log primes dividing this nonzero value is bounded by its logarithmic size. On the remaining reductions the coefficients are units, the point reduces into the torus, and contact with $D$ forces $\nu_p G(z,w)>0$. The count is truncated. Thus (4) gives (2). Taking images of the excluded closed sets and adding the complements of the finitely many required opens gives a computable proper closed subset. $\square$

## 3. Counting multiplicities in layers

Maintain $Z$ as in §2, with $\mu_i$ distinct and $c_i$ nonzero rational functions on $Z$. Work over $K=\mathbb Q(Z)$. Factor in the Laurent ring
$$
  F=c_0 W^\gamma\prod_\ell f_\ell^{m_\ell},\qquad
                     G_j=\prod_{m_\ell\ge j} f_\ell .
$$
The $f_\ell$ are nonassociate nonunit irreducibles. This construction is effective. For example over $K$ one may form the squarefree layers by repeated gcd with all first derivatives after stripping monomials, since the characteristic is zero. No splitting field of the factors is needed.

Each $m_\ell\le s-1$. Choose a one-parameter monomial substitution $W_i=T^{v_i}$ distinguishing all exponents in each of the finitely many supports, also distinguishing the $\mu_i$. Such an integer vector exists off finitely many proper hyperplanes. Each nonunit factor becomes a Laurent polynomial with a nonzero root over an algebraic closure of $K$, and the specialized $F$ has $s$ distinct powers. A nonzero root of order at least $s$ would give a zero vector under the Vandermonde matrix obtained by the first $s$ powers of $T\,d/dT$, an impossibility.

For the supports $J_j$ of $G_j$ one has exactly
$$
                       H_I(w)=\sum_{j=1}^{s-1} H_{J_j}(w).        \tag{5}
$$
Use $G_j=1$ for an empty layer. For any linear functional, the maximum on the support of a product is the sum of the maxima, because the product of the initial polynomials is nonzero. Apply this at each place to $\mu\mapsto\log|w^\mu|_v$ and sum, using the product formula for the monomial unit. This proves (5) without any estimate for a cancellation of coefficients.

Apply (2) to every nonempty layer with tolerance $\delta/(s-1)$ when $s\ge2$. Off a fixed proper closed subset of the base, all coefficients in the factorizations are defined and the nonzero coefficients remain nonzero. Except at primes costing $O(1+h_Z(z))$ they are units, including $c_0$. This follows by bounding the numerator and denominator of each fixed rational function by evaluation. For every other $p\notin\mathcal P$, the orders of all evaluated $G_j$ are nonnegative and add up to the order of $F$. Thus the number of layers paying for that prime is at most $\min(\nu_p^+F,s-1)$. The exceptional primes just mentioned cost at most $s-1$ copies of their logarithms, irrespective of the orders of $F$ there. We have proved (1) with $h_Z(z)$ in place of $h^*(c)$ off a computable proper closed subset of $Z\times\mathbb G_m^r$.

## 4. Descent on exceptional sets

We prove that same estimate on every point of the base domain with all $c_i(z)$ defined and nonzero and no nonempty vanishing subsum. We allow arbitrary fixed lists of rational functions $c_i(z)$, and constants depending on that presentation. Induct in lexicographic order on
$$
                           (r,\dim Z).
$$
The case of one monomial or $r=0$ is immediate. Start Theorem 1 with $Z=(\mathbb P^1)^s$ and the affine coordinates $c_i=z_i$. Here $h_Z(z)\le s h^*(c)$. Whenever exponents coincide, merge their coefficients. The new nonvanishing assumption follows by taking unions of the original groups, and the cap can only decrease.

Suppose we are on the exceptional subset of §3. Portions over a proper closed subset of $Z$ are handled by the second index of the induction, component by component. In particular we can restrict to affine opens with fixed denominators nonzero. A rationally irreducible component with several geometric components can be replaced for rational points by their lower-dimensional intersection. For the remaining exceptions, on a suitable dense base open there is a nonzero Laurent equation
$$
                    \sum_{\nu\in J} b_\nu(z) w^\nu=0             \tag{6}
$$
with distinct exponents and coefficients nonzero in $\mathbb Q(Z)$. This follows by taking a nonzero equation on the generic fiber and clearing denominators, or directly by taking a nonzero equation of the closed subset on an affine product chart. If a coefficient specializes to zero, handle the resulting proper base subset by induction. We may therefore suppose all coefficients nonzero at the point.

Take a minimal vanishing subsum in (6). If it has two terms, the corresponding monomial ratio has height $O(1+h_Z(z))$ by the coefficient ratio. Otherwise use [the integer inequality, (13)](vojta-moving-forms.md) on this subsum after common scaling to primitive integers, with $\tau=1/2$. Outside $\mathcal P$ the orders in this primitive tuple are exactly the orders of the list of $b_\nu(z)$ in the subsum scaled to primitive integers. Indeed common scaling subtracts the minimum order and all monomials are units there. The sum $N_{\mathcal P}$ in that inequality is at most the number of terms times the projective height of the coefficient list, hence $O(1+h_Z(z))$. We obtain
$$
             h([1:w^{\nu-\nu'}])\le C(1+h_Z(z)+L)               \tag{7}
$$
for some pair in the subsum, by taking the ratio of two entries and removing the coefficient ratio. The constants are uniform because only finitely many pairs and subsums occur.

Divide $\nu-\nu'$ by its coordinate gcd to get a primitive vector $v$. Then (7) holds for $w^v$ as well by the power rule for heights. Extend $v$ to a unimodular matrix and write the new torus coordinates as $(u,w')$, of which $u=w^v$ and $w'$ has $r-1$ entries. They are still in $\Gamma_{\mathcal P}$. With integer $e_i$ and new exponent vectors $\mu'_i$ we have
$$
        c_i(z)w^{\mu_i}=c_i(z)u^{e_i}(w')^{\mu'_i}.
$$
Take $Z\times\mathbb P^1$ as the new base, adjoining $u$. Its base height at the point is $O(1+h_Z(z)+L)$ by (7). The transformed coefficient functions are fixed at this branch, including after any mergers, and their values cannot vanish on the points under consideration. The left side of (1) differs from $H_{\{\mu'_i\}}(w')$ by at most $O(h([1:u]))$, by applying the local maximum bounds in both directions. We also have $h^*(w')\le C' h^*(w)$ for the explicit integer transformation. Apply induction at the smaller torus dimension with tolerance $\delta/\max(1,C')$ and the unchanged prime set. The evaluated sum is unchanged. This proves (1).

All exceptional branches are finite in number at each step. The decrease in the torus dimension allows the base dimension to increase. Between such decreases the base dimension must strictly drop. This proves termination and effectivity. $\square$

## 5. First visits and arbitrary odd ends

Use the notation of [the run equation, (14)](vojta-moving-forms.md). In particular $x=x_1$ and $y=x_{k+1}$ are odd, $a_i,b_i\ge1$, $d=\sum_i a_i$, $B=\sum_i b_i$, $t=d+B$, and $q=(x+1)/2^{a_1}$. Write
$$
 W_i=2^{b_i},\quad P_i=\prod_{j=1}^i W_j,\qquad
 U_i=(2/3)^{a_i}\ (i\ge2),\quad Q_i=\prod_{j=2}^i U_j,\quad Q_1=1 .
$$
Combining the two terms at each internal break gives
$$
   3^{a_1}q=1-\sum_{i=1}^{k-1}Q_i(1-U_{i+1})P_i + Q_k P_k y.    \tag{8}
$$
There are $k+1$ terms. They have distinct orders at two, since the orders are $0$ and $\sum_{j\le i} b_j+\sum_{2\le j\le i}a_j$ for $1\le i\le k$, using oddness of $y$. Thus no nonempty subsum vanishes. The support is given by $1,P_1,\ldots,P_k$, so its monomial height is $B\log2$, and $h^*(W)\le B\log2$. The affine height of the coefficients in (8) is $O_k(1+d+\log y)$ by direct multiplication.

Apply (1) with $\mathcal P=\{2,3\}$, $s=k+1$ and any rational $0<\delta<1$. With $E_k(q)=\sum_{p>3}(\nu_p q-k)_+\log p$ this gives
$$
 (1-\delta)B\log2\le
      \log q-\nu_3(q)\log3-E_k(q)+C_{k,\delta}(1+d+\log y).      \tag{9}
$$
The proof of [(15) in the moving-frame estimate](vojta-moving-forms.md) before eliminating $y$ gives, for every rational $\tau>0$,
$$
             d\log3\le \tau\log q+(1+\tau)\log y+C_{k,\tau}.     \tag{10}
$$
Also $3^d x\le 2^t y$ implies $\log q\le B\log2+\log y+\log2$, since $d\log(3/2)\ge0$ and $x+1\le2x$.

It follows that for every rational $\epsilon>0$ there is a computable $C_{k,\epsilon}$ with
$$
 \boxed{\quad
      d\log3+\nu_3(q)\log3+
             \sum_{p>3}(\nu_p q-k)_+\log p
         \le \epsilon\log q+C_{k,\epsilon}(1+\log y).
       \quad}                                                     \tag{11}
$$
Indeed (9) and the lower bound for $B\log2$ first bound the last two terms by $\delta\log q+O_{k,\delta}(1+d+\log y)$. Take $\delta<\epsilon/2$, then choose $\tau$ small enough in (10) after the implicit constant is known, including the new term $d\log3$. This order of choices avoids a dependence of (9) on the tolerance in (10).

At a first visit to $1$ the last error in (11) is a constant. In particular if every prime $p>3$ dividing $q$ has order at least $k+1$, then the last two terms on the left contribute at least $\log q/(k+1)$. Taking $\epsilon<1/(k+1)$ bounds $q$ and then $d$ effectively. The [simple-prime theorem](run-prime-support.md) gives finiteness for the larger class with no order-one primes outside a fixed set. The feature of (11) is instead an arbitrarily small relative **total excess** above the explicit cap $k$, even in the presence of unrestricted small orders.

There is also a direct consequence for testing a proposed number of runs. Choose any computable sequence of increasing integers $K_j$ and positive rational tolerances $\epsilon_j\to0$, and for $y=1$ take the maximum of the constants in (11) for $k\le K_j$. Beyond a computable increasing sequence of thresholds in $\log q$ this gives the bound $2\epsilon_j\log q$ with cap $K_j$ and all $k\le K_j$ at the corresponding threshold. No useful rate for the thresholds is supplied. For genuinely arbitrary $y$ one can also use [(15)](vojta-moving-forms.md), which charges the excess in $qy$ with a larger cap and keeps the coefficient of $\log y$ explicit.

## References and limitations

The input V and the published EF results are given in [the moving-frame argument](vojta-moving-forms.md). For the toric height comparison with fixed coefficients see [the simple-prime argument, §2](run-prime-support.md) and [the logarithmic residue computation](effective-runs.md). The compactifications and modifications use smooth projective toric refinements and characteristic-zero log resolution, as in H. Hironaka, [*Resolution of singularities of an algebraic variety over a field of characteristic zero, I*](https://doi.org/10.2307/1970486) and [*II*](https://doi.org/10.2307/1970547).

The distinction between the coefficient height cost in (1) and the output prime count is essential. Bounds (9)–(11) do not supply convergence or an unrestricted first-visit algorithm. No priority claim is made.
