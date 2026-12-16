# A uniform bound for rational interpolation of exponentials at integer nodes

Let $0=e_0<e_1<\cdots<e_l=n$ be integers with $\gcd(e_1,\ldots,e_l)=1$. We first bound the number of nodes on which a nonconstant rational function agrees with an exponential. Our bound depends only on the degrees of the numerator and denominator. The base of the exponential may be any nonzero complex number.

**Theorem 1.** Let $F=U/V$ with coprime polynomials over $\mathbb C$, $U(0)=V(0)=1$, and $b=\deg U+\deg V>0$. Suppose
$$
          V(e_i)\ne0,\qquad F(e_i)=\lambda^{e_i}\quad(0\le i\le l),
                          \qquad\lambda\in\mathbb C^\times .
$$
Then
$$
                                 l\le18b .                        \tag{1}
$$

**Consequence for recurrences with two characteristic roots.** Let $\alpha,\beta\in\mathbb C^\times$ with $\alpha/\beta$ nontorsion, and let $P_1,P_2$ be nonzero complex polynomials. Then
$$
                 P_1(m)\alpha^m+P_2(m)\beta^m=0
$$
has at most $18(\deg P_1+\deg P_2)+1$ distinct integer solutions, including negative integers. In fact, remove the common polynomial factor, which contributes at most its degree in solutions. A constant reduced quotient gives at most one remaining solution. Otherwise for any finite list of at least two remaining solutions subtract its smallest member and divide all the differences by their gcd. This affine change of variable preserves both reduced degrees. Normalize the reduced quotient $-P_2/P_1$ by its value at the smallest member. The new exponential base is $\alpha/\beta$ raised to the gcd, so (1) applies. This proves the claim and also covers torsion ratios whenever the reduced quotient is nonconstant.

For context, [Amoroso and Viada, Theorem 1.2](https://doi.org/10.4064/aa147-4-4), gives a uniform bound for nondegenerate recurrences with any number of distinct characteristic roots. Here we treat two such roots and obtain linear dependence on the degrees. The count does not locate the last zero.

**Theorem 2.** For the sparse polynomial
$$
                  P(Z)=\sum_{i=0}^l c_i Z^{e_i},
                       \qquad c_i\in\mathbb C^\times ,
$$
let $N$ count its distinct complex roots. Then
$$
              \frac{n}{Nl}\le\frac12+\frac12 N^{-1/9}.            \tag{2}
$$
If $P$ has a simple root and $l\le k$, then
$$
             \boxed{\displaystyle
              \frac{n}{Nk}\le\frac12+\frac12(64/k)^{1/21}.}         \tag{3}
$$
For a nonprimitive list of exponents, divide all exponents by their gcd first. This leaves the mean multiplicity $n/N$ unchanged and preserves the existence of a simple root. In (2) use the value of $N$ after division.

Both theorems are unconditional. The second bound in Theorem 2 uses the window estimate of [SM, §1](sparse-root-mean.md). The coefficient $1/2$ is approached by $(1+Z)(1-2Z^h)^m$ when $h,m$ tend to infinity and $k=l$. We do not assert optimality of the error or of any constant in the interpolation estimate.

The proof of Theorem 1 uses one rational prime throughout. If a suitable quotient of conjugates is a principal unit at two, we first count its possible values modulo two at shallow depths using a tree of distances. In the deeper residue classes we count zeros of analytic functions using a common polynomial that controls their logarithmic derivatives. The remaining case uses integral valuations and a height estimate.

## 1. Preparations and reduction to the prime two

Suppose $l>2b$. We recall the reductions of [the valuation tree argument, §1](sparse-root-tree.md). Write $a=\deg U$ and $c=\deg V$. The homogeneous linear equations for the coefficients of $U,V$ at any $b+2$ nodes have zero determinant. Its rows are
$$
             (1,e,\ldots,e^a,-\lambda^e,-\lambda^e e,\ldots,
                                               -\lambda^e e^c).
$$
The determinant is a nonzero polynomial in $\lambda$. Its top coefficient, up to sign, is the product of the Vandermonde determinants on the first $a+1$ and the last $c+1$ chosen nodes. Thus $\lambda$ is algebraic. Any two solutions of the full system have cross difference of degree at most $b$ vanishing at all the nodes. Comparing with the coprime solution of the declared degrees gives uniqueness up to a scalar, so $U,V\in\mathbb Q(\lambda)[X]$.

For any complex embedding of this field apply Rolle's theorem to
$$
          U(X)\overline U(X)-\exp(\alpha X)V(X)\overline V(X),
                         \qquad \alpha=2\ln|\lambda|,
$$
where the symbols denote the images under the embedding and the bar conjugates coefficients. If $\alpha\ne0$, after $2a+1$ derivatives we obtain an exponential times a nonzero polynomial of degree $2c$ with at least $l-2a>2c$ zeros. Thus all conjugates of $\lambda$ have modulus one. Now $U\overline U=V\overline V$ since the polynomials have degrees at most $2b$ and agree at all the nodes. In particular $a=c=b/2$ and $b\ge2$.

We will use the following torsion case, including for quotients of conjugates. For a nonconstant rational function $R$ of total degree $b'$ in the same interpolation problem with a root of unity as base of order $q$, one has $l\le3b'$. Indeed it suffices to treat $l>2b'$, when $R$ is defined over the field of that root of unity by the preceding argument. For $q\mid6$ count the zeros of $R^q-1$, whose numerator has degree at most $qb'/2$ by equality of the two degrees. Otherwise there exist units $u,v$ modulo $q$ with $u+v\equiv2\bmod q$ and $u\not\equiv1\bmod q$. If $p^2\mid q$, take $1\pm q/p$. In the squarefree case take $3,-1$ at a prime $p\ge5$ dividing $q$ and $1,1$ at all other prime factors. For the corresponding cyclotomic automorphisms,
$$
                         (\sigma_u R)(\sigma_v R)=R^2
$$
at all nodes and hence identically by clearing denominators. The signed vectors of orders of zeros and poles of the two functions on the left are permutations of the vector for $R$, on a common list containing all conjugate points. Their average is the vector for $R$. Equality of Euclidean norms forces both vectors to equal that average. The normalization at zero then gives $\sigma_u R=R$, contradicting the gcd condition. This proves the torsion assertion.

Assume now $\lambda$ is nontorsion. In a finite Galois extension of $\mathbb Q$ containing $\lambda$, fix a prime over two. Write $\nu$ for its valuation normalized by $\nu(2)=1$, and use $|x|=2^{-\nu(x)}$. Use the inertia subgroup and the decomposition group at that prime. We need the standard facts that an element fixed by inertia has integral valuation and that the residue field automorphism $x\mapsto x^2$ lifts to the decomposition group. They follow from the unramified fixed field of inertia in the completion and the decomposition exact sequence. No assumption of tame ramification is made.

We may replace $\lambda,F$ by any simultaneous conjugates. Products and quotients of the resulting functions interpolate the corresponding products and quotients of the bases, and their total degrees are at most the sums of the original total degrees. Their reduced numerators and denominators still have equal degrees, since a common factor cancels equally on the two sides. A base different from one gives a nonconstant function by the gcd of the nodes and the normalization.

* Suppose some inertia element $\tau$ moves a chosen conjugate of $\lambda$. Then $\gamma=\tau(\lambda)/\lambda$ is a unit different from one. If it is torsion, the torsion assertion applied to $G=(\tau F)/F$ gives $l\le6b$. Otherwise $\mu=\tau(\gamma)/\gamma$ is a principal unit, meaning $\nu(\mu-1)>0$. It is nontorsion. In fact if it were torsion all $\tau^j(\gamma)$ would be $\gamma$ times roots of unity. Their product over the order of $\tau$ telescopes to one, which would force $\gamma$ to be torsion. The respective interpolating functions $G=(\tau F)/F$ and $R=(\tau G)/G$ have total degrees at most $2b$ and $4b$.
* Suppose inertia fixes every conjugate and some conjugate of $\lambda$ is a unit. Choose that conjugate, and take a lift $\sigma$ of residue Frobenius. Set $\gamma=\lambda$ and $G=F$. Then $\mu=\sigma(\gamma)/\gamma^2$ is a principal unit, with an interpolating function $R=(\sigma G)/G^2$ of total degree at most $3b$. It is nontorsion, since iterating $\sigma(\gamma)=\mu\gamma^2$ through the finite order of $\sigma$ would otherwise force $\gamma$ to be torsion.
* In all other cases the valuations of every conjugate of $\lambda$ at the chosen prime are nonzero integers. We treat these in Section 4.

Consequently in the first two cases it remains to treat a nontorsion principal unit $\mu$ and a reduced rational function $R=A/C$ satisfying
$$
       R(e_i)=\mu^{e_i},\qquad \deg A=\deg C=d,\qquad 2d\le4b .
                                                                    \tag{4}
$$
In both cases we also have $G(e_i)=\gamma^{e_i}$ with $\gamma$ a unit, the degrees of the reduced numerator and denominator of $G$ equal to each other and at most $b$, and
$$
     \nu(\gamma^m-1)\ge1 \ \Longrightarrow\ \nu(\mu^m-1)\ge1
                                               \qquad(m\in\mathbb Z).
$$
Indeed $\tau,\sigma$ preserve the valuation and taking products or inverses preserves congruence to one modulo two. We extend $\nu$ to a field splitting the polynomials as necessary.

## 2. Counting shallow residue classes

We prove a statement about rational functions over a finite extension of $\mathbb Q_2$. No interpolation assumption is needed in this section.

**Lemma 3.** Suppose $R=A/C$ has coprime numerator and denominator of degree $d\ge1$. Let $E$ be a finite set of distinct rational integers such that all $R(x)$, $x\in E$, are units and
$$
        \nu\big(R(x)/R(y)-1\big)<1\qquad(x,y\in E,\ x\ne y).
                                                                    \tag{5}
$$
Then $|E|\le1+3d$.

### 2.1. A finite tree and a potential

Form the rooted tree of the distinct points in $E$ and the zeros and poles of $R$. Coincident zeros or coincident poles are given their multiplicities at the corresponding leaf. The level of the branching point of two leaves $x,y$ is $\nu(x-y)$. More explicitly, at each real level $t$ use the equivalence classes of $\nu(x-y)\ge t$, starting at the smallest pairwise valuation. These classes refine one another as $t$ increases. Keep edges of length equal to the difference of the levels. Terminate all leaves at a common level more than two above the largest pairwise valuation. This gives a finite metric tree. The set $E$ is disjoint from the zeros and poles by hypothesis.

Write $R(X)=a\prod_{i=1}^d(X-\alpha_i)/\prod_{i=1}^d(X-\beta_i)$. At a point $v$ of the tree let $t(v,z)$ be the level of the last common point of the paths from the root to $v$ and to the leaf $z$. Use the potential
$$
        H(v)=\nu(a)+\sum_i t(v,\alpha_i)-\sum_i t(v,\beta_i).
$$
In particular $H(x)=0$ for $x\in E$. Down each edge the slope is the number of zeros below it minus the number of poles below it. Split edges at all branching points. Let $\Gamma$ be the union of the closed edges of nonzero slope.

Orient these edges in the direction of increasing $H$ and give each the positive integral weight equal to the absolute value of the slope. At each nonleaf the incoming and outgoing weights agree, including the root since the total orders of zeros and poles agree. The resulting flow decomposes into $d$ directed paths from poles to zeros. Indeed follow any remaining unit of flow from a pole until a zero, subtract it and repeat. There is no directed cycle. Thus after matching the $\beta_i$ to the $\alpha_i$ we have
$$
       \Gamma=\bigcup_{i=1}^d[\beta_i,\alpha_i],
       \qquad \mathcal M=\{v\in\Gamma:H(v)=0\},\qquad
                         |\mathcal M|\le d .                       \tag{6}
$$
For the last bound $H$ increases strictly along each of the matched paths.

### 2.2. Distance to a marked point

For different $x,y\in E$, the path $[x,y]$ is at distance strictly less than one from $\Gamma$. To see this, suppose the distance were at least one. For every matched pair the valuation
$$
 \begin{aligned}
   \nu\left(\frac{(x-\alpha_i)(y-\beta_i)}
                   {(x-\beta_i)(y-\alpha_i)}-1\right)
      &=\nu(x-y)+\nu(\alpha_i-\beta_i)\\
      &\quad-\nu(x-\beta_i)-\nu(y-\alpha_i)
 \end{aligned}                                                      \tag{7}
$$
equals the distance between the disjoint paths $[x,y]$ and $[\alpha_i,\beta_i]$. Indeed each valuation on the right is the root level plus the lengths of the edges shared from the root to the two leaves in question. In the signed sum an edge separating $\{x,y\}$ from $\{\alpha_i,\beta_i\}$ contributes its length. The opposite sign could occur only for the crossing partition $\{x,\beta_i\}$ and $\{y,\alpha_i\}$, which is impossible for disjoint paths. All other contributions cancel. The positive edges form precisely the connecting segment.

All the ratios in (7) would therefore be one modulo two. Multiplying them contradicts (5). If $[x,y]$ meets $\Gamma$, the first contact from $x$ has $H=0$, since $H$ was constant up to that point. If they are disjoint, $H$ is constant on $[x,y]$ and along a shortest segment from that path up to the first contact with $\Gamma$. Thus in both cases the path meets an open ball of radius one centered at a point of $\mathcal M$.

### 2.3. Counting the components

Assume $|E|\ge2$ and take the minimal subtree spanned by $E$. Its branching vertices have degree three, since the branches at integer nodes come from the two possible next binary digits. Their levels are integers, so any two distinct such vertices have positive integer distance. An open ball of radius one can contain at most two branching vertices. Otherwise three of them would be pairwise at distance one. Their median would be a branching vertex at distance one half from each, which is impossible.

Each of the at most $d$ open balls about $\mathcal M$ meets the subtree in a connected set or the empty set. None contains a leaf in $E$, by the choice of the terminal level. Their union in this subtree has at most $d$ connected components containing at most $2d$ branching vertices altogether. Removing a connected open subtree containing $a$ trivalent vertices and no leaves increases the number of remaining components by at most $a+1$, since it has at most $a+2$ outgoing directions. Equivalently, cut at its boundary points and count the ends of the resulting tree by the degree sum formula. This bound adds over the components of the union, including when their closures touch. The complement has at most $1+d+2d$ components. No component contains two leaves of $E$ by Section 2.2. This proves Lemma 3. $\square$


## 3. Counting deep solutions

### 3.1. A local derivative estimate

We use [the local zero estimate, Theorem 3](sparse-root-local.md#4-counting-two-neighboring-classes-together), abbreviated SL. For nonzero polynomials $A,C$ with $A/C$ nonconstant and for $|\beta|r\le1/4$, put
$$
                         W=A'C-AC'-\beta AC .
$$
Consider one center $x_0$ or two centers $x_0,x_1$ at distance $2r$. Write $m,p_0$ for the counts of zeros, with multiplicities, of $C,W$ respectively on the common **closed** disk of radius $2r$ around either center. For arbitrary scalars $a_i$, the functions
$$
                   g_i(Z)=A(x_i+Z)-a_i C(x_i+Z)\exp(\beta Z)
$$
have at most
$$
                            2+m+2p_0                              \tag{8}
$$
zeros in total on their respective disks $|Z|\le r$. This includes the case where the exponential only converges on the open disk of radius $2r$. The proof in SL, §§1–4, uses the coefficient of $Z^{-1}$ in the logarithmic derivative and the divisibility of the difference of the two dominant indices by powers of two. The key for summation is that $C,W$ are independent of the constants $a_i$.

### 3.2. From a principal unit to all the nodes

Return to (4). Define
$$
       c_t=\nu(\mu^{2^t}-1),\qquad T=\min\{t\ge0:c_t\ge1\}.
$$
These values are finite since $\mu$ is nontorsion. We have $c_0>0$ and $c_{t+1}\ge\min(2c_t,1+c_t)$ by squaring, so $T$ exists and $c_{T+1}\ge2$. Raising a principal unit to an odd integer power preserves the valuation of its difference from one, by the geometric sum formula and inversion. Hence
$$
              \nu(\mu^{x-y}-1)=c_{\nu_2(x-y)}\qquad(x\ne y).
$$
Choose one representative from the nodes in each occupied residue class modulo $2^T$. For two distinct representatives $x,y$ this last valuation is strictly less than one. Thus $\nu(\gamma^{x-y}-1)<1$ by Section 1. We can apply Lemma 3 to the lower degree function $G$ on the representatives. The number $s$ of occupied classes satisfies
$$
                               s\le 1+3b .                         \tag{9}
$$

Put
$$
               r=2^{-T-1},\qquad
               \beta=2^{-T-1}\log_{\rm an}(\mu^{2^{T+1}}),
$$
where $\log_{\rm an}$ is the two-adic power series logarithm. The valuation of the logarithm is $c_{T+1}\ge2$, so $|\beta|r\le1/4$. In particular the exponential of $\beta Z$ converges for $|Z|<2r$. These logarithm and exponential assertions follow from $\nu_2(j)\le j-1$, $\nu_2(j!)\le j-1$ and the inverse series identity for arguments of valuation greater than one.

Inside each occupied class modulo $2^T$ take one representative $x_i$ for each occupied subclass modulo $2^{T+1}$. There are at most two, and their distance if both occur is $2r$. Use $a_i=\mu^{x_i}$ in Section 3.1. For a node $e$ of that subclass the function $g_i$ vanishes at $Z=e-x_i$ in the disk $|Z|\le r$. Indeed $e-x_i$ is a multiple of $2^{T+1}$, so the exponential there equals $\mu^{e-x_i}$.

The polynomial $W$ has degree $2d$ by its last term and $\beta\ne0$. The closed disks of radius $2r$ for different classes modulo $2^T$ are pairwise disjoint. Thus every zero of $C$ or $W$ is counted at most once in the sum of (8) over the $s$ classes. By (9) and $d\le2b$,
$$
                  l+1\le 2s+d+2(2d)
                         \le 2+6b+5d\le16b+2 .                    \tag{10}
$$
This proves (1) in the principal unit cases.

## 4. Nonzero integral valuations at two

It remains to consider the case where every conjugate of $\lambda$ has nonzero integral valuation at the chosen prime. We use binary logarithms in this section.

### 4.1. Controlling the range of the nodes

The algebraic norm of $\lambda$ is rational of absolute value one because every conjugate has complex modulus one. Thus the valuations of the conjugates add to zero and some conjugate has positive valuation. Choose it, so $\eta=\nu(\lambda)\ge1$.

Take the determinant from Section 1 on the first $a+1$ and last $a+1$ nodes, where $2a=b$. In its expansion the lowest power of $\lambda$ comes from the first $a+1$ exponents in the last group of columns. Its coefficient is a nonzero integer of absolute value at most $n^{a(a+1)}$, by the two Vandermonde products. Every other power is larger by at least
$$
                              D=e_{l-a}-e_a .
$$
After division by the lowest power, vanishing of the determinant forces the coefficient just described to have valuation at least $\eta D$. Consequently
$$
                           D\le b^2\log_2 n .                     \tag{11}
$$

We give the height details for passing from the central interval to the full range. Write $\lambda_1,\ldots,\lambda_f$ for the distinct conjugates. Use the absolute values of $\mathbb Q$ normalized by $|p|_p=p^{-1}$ and the ordinary absolute value at infinity, extending each to a splitting field. Set
$$
       h(\lambda)=\frac1f\sum_v\sum_{j=1}^f
                                  \log_2\max(1,|\lambda_j|_v).
$$
The place at two alone gives $h(\lambda)\ge1/2$, since the nonzero integer valuations sum to zero. For integral polynomials $J,K$ of degree at most $D'$ and coefficient $\ell^1$ norm at most $H$, if $\lambda^m=J(\lambda)/K(\lambda)$ with $m>0$ and $K(\lambda)\ne0$, we have
$$
                           m h(\lambda)\le D'h(\lambda)+\log_2 H . \tag{12}
$$
Indeed in the expression for $h(\lambda^m)$ we can use all $f$ conjugates with repetitions. Replace each maximum by $\max(|J(\lambda_j)|_v,|K(\lambda_j)|_v)$. The change in the sum is zero by the ordinary product formula for the nonzero rational norm of $K(\lambda)$. The coefficient bound enters only at infinity.

Shift the nodes by $u=e_a$. There are at least $b+1$ nodes in $[u,u+D]$ since $l>2b$. Use any $b+1$ of their shifts to determine $\lambda^{-u}F(X+u)$ by its values $\lambda^{e_i-u}$. The linear system with $b+1$ rows has a one-dimensional kernel by the cross difference argument of Section 1. Its signed maximal minors give a nonzero solution. At $X=-u$ or $n-u$ evaluation of that solution expresses $\lambda^{-u}$ or $\lambda^{n-u}$ as a quotient of integral polynomials in $\lambda$. The denominators are nonzero because the solution is proportional to the shifted coprime numerator and denominator and both endpoint values are defined and nonzero.

Each minor is a polynomial in $\lambda$ of degree at most $(a+1)D\le bD$. The sum of the absolute values of the coefficients of each evaluated numerator or denominator is bounded by
$$
                            H=(b+2)!\, n^{a(a+1)} .
$$
Indeed each evaluation can be written as a determinant with one added row of powers of the evaluation point in the appropriate block and zeros elsewhere. Each column of order $j$ contributes a factor at most $n^j$ to a product in the determinant, and there are two blocks of orders $0,\ldots,a$.

Use the endpoint with $m=\max(u,n-u)\ge n/2$, inverting the quotient for the left endpoint when needed. Since $b+2\le n$ and $b\ge2$, $\log_2 H\le 2b^2\log_2 n$. From (11), (12) and $h(\lambda)\ge1/2$,
$$
                   n/2\le bD+2\log_2 H\le3b^3\log_2 n.
$$
For $n\ge16$ the inequality $\log_2 n\le\sqrt n$ gives $n\le36 b^6$, which also holds for smaller $n$. In particular
$$
                    \log_2 n\le6+6\log_2 b\le6b .                \tag{13}
$$

### 4.2. A residue class estimate

For each zero or pole $\xi$ of $F$, with repetitions, choose a nearest node $y_\xi$ in the two-adic absolute value. At any remaining node $e$ after these at most $b$ discards we have
$$
            \nu(e-\xi)=\min\{\nu_2(e-y_\xi),\nu(y_\xi-\xi)\}.
$$
The equality follows by the ultrametric inequality and maximality of $\nu(y_\xi-\xi)$ in case of a tie.

Let $Q=2^{\lceil\log_2 b\rceil}$, so $b\le Q<2b$. For a residue class $I$ modulo $Q$ let $b_I$ count the $\xi$ with $y_\xi\in I$. On the remaining nodes of $I$, every other zero or pole contributes a constant valuation, since $\nu_2(e-y_\xi)$ is then independent of $e$. For a center in $I$ the displayed minimum varies by at most $\log_2 n$, since $0\le \nu_2(e-y_\xi)\le\log_2 n$. Therefore for remaining nodes $e,e'$ in this class,
$$
            |e-e'|\le|\eta(e-e')|
                        =|\nu(F(e))-\nu(F(e'))|\le b_I\log_2 n ,
$$
where absolute values in this display are ordinary real ones. There are at most $1+b_I\log_2(n)/Q$ remaining nodes in $I$. Summing and using (13),
$$
                      l+1\le b+Q+\frac bQ\log_2 n\le9b .
$$
This proves the last case and completes the proof of Theorem 1. $\square$

## 5. The mean multiplicity

We give the deduction from Theorem 1 to make the constants explicit. The product identity and sumset estimate are proved in [the valuation tree argument, §3](sparse-root-tree.md). For a root $z$ of multiplicity $m_z$ let
$$
       D_i=\prod_{j\ne i}(e_i-e_j),\qquad
       A_z(e_i)=D_i c_i z^{e_i}/(D_0c_0),
                    \qquad\deg A_z=l-m_z .
$$
The degree follows by the partial fraction formula there. Let $\mathbf a_z$ be the vector of multiplicities of the linear factors of $A_z$, normalized to constant one on a common list. For $x>0$ let $\mathcal A_x$ consist of the vectors for $m_z\ge l/2+x$. Then
$$
           n\ge2\int_0^{l/2}|\mathcal A_x+\mathcal A_x|\,dx,\qquad
               \int_0^{l/2}|\mathcal A_x|\,dx\ge n-lN/2 .          \tag{14}
$$
Indeed each sum of vectors at level $x$ gives a root $zw$ of multiplicity at least $2x$ of $\sum_i D_i c_i^2 Z^{e_i}$, with normalized interpolant $A_z A_w$. Different sums give different roots. The second inequality counts the excess multiplicities above $l/2$.

Every nonempty level has $\ell^1$ diameter strictly less than $l$. The distance between distinct points is at least $l/18$ by applying (1) to the reduced quotient $A_z/A_w$, whose total degree is that distance and which interpolates $(z/w)^{e_i}$. Apply [the sumset estimate, Lemma 3](sparse-root-tree.md#31-an-estimate-for-sets-with-bounded-diameter-and-positive-separation) with multipliers $3,3,2$ of product $18$ and sum $8$. This yields
$$
                       |\mathcal A_x+\mathcal A_x|
                                    \ge|\mathcal A_x|^{1+1/8}.
$$
By convexity in (14) and $n\le Nl$,
$$
              2n/l-N\le(n/l)^{8/9}\le N^{8/9},
$$
which proves (2).

If a simple root exists and $l\le k$, suppose $\Delta=n/(Nk)-1/2>0$. By (2) and SM, (1), respectively,
$$
                 \Delta\le\tfrac12 N^{-1/9},\qquad
                 \Delta\le 2n^{2/3}/k\le 2N^{2/3} k^{-1/3}.
$$
Raise the first inequality to power $18$ and the second to power three and multiply. This gives $\Delta^{21}\le2^{-15}/k$, proving (3). $\square$

## 6. Application and scope

Let $T(2u)=u$, $T(2u+1)=3u+2$. For an odd $x>1$ with first visit to one and parity word $1^{a_1}0^{b_1}\cdots 1^{a_k}0^{b_k}$, let $q=(x+1)/2^{a_1}$. As in [SP, Lemma 2](run-prime-support.md), substitute $2^{b_i}Z^{r_i}$ for $2^{b_i}$ in SP, (2), for nonnegative integral $r_i$ with positive sum. The resulting polynomial has nonzero constant, degree $\sum_i r_i$, at most $k+1$ terms and a simple root. Thus (3) applies to every such specialization after dividing out a common factor of the exponents.

Consequently in the radical estimate of [RP, Theorem 1](run-root-products.md), one may also take
$$
    H_{\rm run}\le(c_k+\epsilon)\ln\operatorname{rad}(6q)+O_{k,\epsilon}(1),
             \qquad c_k=\frac k2\left(1+(64/k)^{1/21}\right).
$$
Here $H_{\rm run}$ is the logarithmic projective height of the signed terms of the first line of SP, (2). One may take the minimum with other applicable coefficients. This height estimate is **conditional on the unverified input V** of RP. Use (3) in the width comparison of RP, §4, (17), with a rational upper approximation to $c_k$ within $\epsilon/2$ for the linear programs. The additive constant is effective under V for each fixed $k$ and rational $\epsilon>0$. The uniform polynomial estimates do not give uniform arithmetic thresholds as $k$ varies.

## References and status

* [SL, A local zero bound for rational interpolation of exponentials](sparse-root-local.md), especially Theorem 3 for pairs of adjacent classes at the prime two.
* Francesco Amoroso and Evelina Viada, [*On the zeros of linear recurrence sequences*](https://doi.org/10.4064/aa147-4-4), Acta Arithmetica **147** (2011), Theorem 1.2, for general background.
* [A valuation tree for exponential interpolation and multiple roots of sparse polynomials](sparse-root-tree.md), §§1 and 3, for the elementary reductions, product identity and sums of dilates. The latter use Giorgis Petridis, [*New proofs of Plünnecke-type estimates for product sets in groups*](https://arxiv.org/abs/1101.3507), Proposition 2.1 and Theorem 3.1.
* [SM, Mean root multiplicity of a sparse polynomial with a simple root](sparse-root-mean.md), §1 for the estimate with a simple root.
* Andrew V. Sutherland, [*Galois extensions, Frobenius elements, and the Artin map*](https://math.mit.edu/classes/18.785/2025/LectureNotes7.pdf#page=4), MIT 18.785, Fall 2025, Lecture 7, especially Corollary 7.11 and Proposition 7.12. For inertia and the maximal unramified subextension see Jean-Pierre Serre, [*Local Fields*](https://doi.org/10.1007/978-1-4757-5673-9), GTM 67, Springer, 1979, Chapters III–IV.
* [SP, Simple prime divisors of Collatz starts with a bounded number of runs](run-prime-support.md), and [RP, Products of multiple roots and prime divisors of starts with few odd runs](run-root-products.md), for the application.

This is a research manuscript pending independent review. The proofs require no numerical verification.
