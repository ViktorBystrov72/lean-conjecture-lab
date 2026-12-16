# Exactly two exceptional lines for the radical of a two-run Collatz sum

Use $T(2n)=n$, $T(2n+1)=3n+2$. Consider the first visit to 1 from an odd $x>1$ with input word

$$
 1^a0^b1^c0^v,\qquad a,b,c\ge1,\quad v\ge3 .
$$

Here $v$ is necessarily odd. Write $d=a+c$, $t=d+b+v$ and $q=(x+1)/2^a$. The telescoping equation is

$$
 F=3^d q=3^c-3^c2^b+2^{b+c}+2^{b+c+v}. \tag{1}
$$

Let $H$ be the absolute logarithmic projective height of the four signed terms on the right of (1) together with $-F$, and let $R$ be the logarithm of their radical. Explicitly,

$$
 H=\log\max(3^c2^b,2^{b+c+v},F),\qquad
 R=\log\operatorname{rad}(6q).
$$

Indeed the tuple is primitive. The orders at 2 of the first four terms are strictly increasing. No nonempty proper subsum of the five terms vanishes.

**Unconditional result.** There are two infinite families of such first visits, on the lines

$$
 \begin{array}{c|c|c}
 & (c,v) & n\\ \hline
 \mathcal L_4 & (1,3b-9)&4\\
 \mathcal L_{10} & (2,9b-12)&10 .
 \end{array} \tag{2}
$$

On these lines $H\to\infty$ and $R\le (1-1/n)H+O(1)$. Each line contains a sequence with $d\to\infty$. Thus an inequality $H\le(1+\epsilon)R+O(1)$ outside the vanishing subsums would fail on genuine first visits. For $0<\epsilon<1/(n-1)$ every algebraic exceptional set making this inequality true must contain the corresponding curve of tuples.

**An exact clock on their union.** The bit length and number of trailing zero bits of $x+1$ determine both first-visit times on the two families together. A single additional integer equality makes this a sound and complete membership test, described in Section 1.1. It requires no Collatz iteration.

**Conditional result.** Assume the effective truncated height statement V from [the effective repeated-word estimate](effective-runs.md), including computability of its exceptional set. For every rational $\epsilon>0$ one can compute a constant $C_\epsilon$ such that

$$
 \begin{aligned}
 H&\le(1+\epsilon)R+C_\epsilon
 &&\text{off both lines},\\
 (1-1/n)H&\le(1+\epsilon)R+C_\epsilon
 &&\text{on }\mathcal L_n .
 \end{aligned} \tag{3}
$$

Consequently the conditional limiting ratios $H/R$ on the two lines are $4/3$ and $10/9$ respectively. The conditional limit off both lines is 1 as $H\to\infty$. In particular the conditional limsup over all two-run first visits is $4/3$. This classifies the positive-dimensional obstruction for the radical of (1). The proof uses no assertion that V has been externally verified.

## 1. Genuine first visits on both lines

Reversing the last run and then the first gives

$$
 y=2^c\frac{1+2^v}{3^c}-1,\qquad
 1+2^b y=F/3^c,\qquad x=2^a\frac{1+2^b y}{3^a}-1 .
$$

Conversely if $3^c\mid 1+2^v$ and $3^{a+c}\mid F$ these formulas give the indicated path. Both quotients are odd. From $2^j Q-1$ with $Q$ odd the first $j$ steps lead through $2^{j-i}3^iQ-1$ to $3^jQ-1$, verifying the odd inputs. The exact zero lengths follow from oddness of the next source. Since $v\ge3$, the visit is the first one. An earlier visit would force the final zero length to be 1.

Set $z=4^m$, $m\ge1$. The following parametrizations cover the positive lengths in (2) with $v$ odd and at least 3.

$$
 \begin{array}{c|ccc|c}
 n & c & b & v & (3^c,-3^c2^b,2^{b+c},2^{b+c+v})\\ \hline
 4 & 1 & 2m+2 & 6m-3 & (3,-12z,8z,z^4)\\
 10 & 2 & 2m+1 & 18m-3 & (9,-18z,8z,z^{10})
 \end{array}
$$

In both cases $3^c\mid1+2^v$ since $v$ is an odd multiple of 3. Also

$$
 F=z^n-nz+n-1=(z-1)^2 Q_n(z),\qquad
 Q_n(z)=\sum_{i=0}^{n-2}(n-1-i)z^i . \tag{4}
$$

As $z\equiv1\bmod 3$ and $3\mid Q_n(1)=n(n-1)/2$, we have $3^3\mid F$, and $a=1$ always works. For unbounded $a$ take $m=3^j$ with $j\ge c$ and put $h=\nu_3(z-1)=j+1$. The last equality follows by repeatedly cubing $4$ and factoring the difference of cubes. Since $\nu_3 Q_n(1)=c<h$, we have $\nu_3 F=2h+c$. In particular $a=2h$ works. Along this sequence

$$
 d=2j+2+c,\qquad t=d+n\log_2 z-c,\qquad
 d=2\log_3\log_2 x+O(1).
$$

For the last estimate use $x+1=2^a F/3^{a+c}$, $\log_2 z=2\cdot3^j$ and $F/z^n\to1$.

The height is $n\log z+O(1)$. By (4) the radical divides $6(z-1)Q_n(z)$, giving $R\le(n-1)\log z+O(1)$. This proves the unconditional result. For the assertion about closed sets, any polynomial vanishing at all sufficiently large members of a line vanishes identically after the displayed substitution in $z$. The off-line class is also infinite. For instance take $a=c=1$, $v=3$ and even $b\ge6$, which gives $y=5$.

### 1.1. The first-visit clock from two lengths

Write $\ell(N)=\lfloor\log_2 N\rfloor+1$ for $N>0$. On any odd $x>1$ compute

$$
 a=\nu_2(x+1),\qquad l=\ell(x+1)-a,\qquad
 A=2^{l-1}3^{a+1},\qquad L=4\left\lceil\ell(A)/4\right\rceil .
$$

If $A<2^L<8A$ fails, report nonmembership. If $2^L<3A$, choose $(c,n)=(1,4)$, otherwise choose $(c,n)=(2,10)$. On the promise that the word belongs to (2), the answer is

$$
 d=a+c,\qquad t=a+L,\qquad D=t+d=2a+c+L
$$

where $D$ counts separate $3x+1$ and halving steps. To verify membership without the promise, require $2n\mid L$ and check

$$
 3^{a+c}\frac{x+1}{2^a}=2^L-n\,2^{L/n}+n-1. \tag{4a}
$$

To prove the formula, on a true member put $L_*=2mn$. For $z=4^m\ge4$ and $n=4,10$ we have $n z<z^n/4$, hence
$$
 \frac34\,2^{L_*}<F<2^{L_*}.
$$
The bit length of $q$ is $l$. For $c=1$ we have $A\le F<2A$, implying $A<2^{L_*}<8A/3$. For $c=2$ we have $3A\le F<6A$, implying $3A<2^{L_*}<8A$. The two intervals are disjoint, and their union lies within an interval of multiplicative width 8. As $4\mid L_*$, the only possible power of 16 there is the first one strictly above $A$, exactly $2^L$. This identifies $L_*$ and $c$. In Section 1 we saw $t=d+L_*-c$.

Conversely (4a) gives $m=L/(2n)\ge1$, one of the two parameter rows, and $3^{a+c}\mid F$. The inverse formulas of Section 1 apply and give exactly the proposed $x$ and first visit. This proves completeness and soundness. An even input can be treated by removing its power of 2 and adding that exponent to both clocks, when membership refers to its odd part.

## 2. The only multiple roots along affine progressions

This section is also elementary. Fix $c\ge1$ and a ray of even lengths

$$
 b=b_0+m l,\qquad v=v_0+(n-m)l,\qquad l\ge0,
 \qquad 0\le m\le n,\quad n>0,\quad \gcd(m,n)=1
$$

with $b_0,v_0\ge1$. The index $m$ here is a slope, independent of the parameter in Section 1. Passing to a subsequence merely replaces the variable by a positive integral power, which does not change whether a nonzero root is multiple. With $T=2^l$ the polynomial in (1) is

$$
 P(T)=A-BT^m+LT^n,\quad
 A=3^c,\quad B=(3^c-2^c)2^{b_0},\quad L=2^{b_0+c+v_0}. \tag{5}
$$

For $m=0$ the constant $A-B$ is odd and nonzero. For $m=n$ the leading coefficient $L-B$ is nonzero by the order at 2. Both are binomial cases with simple roots. Suppose $0<m<n$, set $s=n-m$ and let $P$ have a multiple root $w$. Necessarily $w\ne0$. Combining $P(w)=P'(w)=0$ gives

$$
 w^m=\frac{n A}{s B},\qquad w^s=\frac{m B}{n L},
 \qquad B^n m^m s^s=n^n A^s L^m. \tag{6}
$$

The integers $n,m,s$ are pairwise coprime. For each prime $p\ge5$, (6) precludes $p\mid ms$ and gives $\nu_p n=\nu_p(3^c-2^c)$. At 3, since $B$ and $L$ are units,

$$
 m\nu_3 m+s\nu_3 s=n\nu_3 n+cs .
$$

In particular $3\nmid n$ and exactly one of $m,s$ is divisible by 3. The odd part of $n$ is $3^c-2^c$.

If $3\mid m$, then $m\nu_3 m=cs$ implies $m\mid c$ and $s\le\nu_3 m$. But then
$n\ge3^c-2^c\ge3^m-2^m>m+\nu_3 m$, a contradiction since $m\ge3$.

Thus $\nu_3 s=c$, $m$ is a power of 2 and $s$ is a power of 2 times $3^c$. If $n$ were odd it would equal $3^c-2^c$, impossible because $n>s\ge3^c$. Therefore $m,s$ are both odd, so $m=1$ and $s=3^c$. Put $u=\nu_2 n$. The identity

$$
 1+3^c=2^u(3^c-2^c)
$$

has just $c=1,2$, with $(n,u)=(4,2),(10,1)$. Indeed for $c\ge3$ the ratio on the left to $3^c-2^c$ is strictly between 1 and 2. Equation (6) now reduces to $B^n=n^n L$, or
$n(b_0-u)=b_0+c+v_0$. These are exactly the two lines (2). Conversely, on these lines (5) becomes (4) after scaling the variable by a nonzero constant. Its only multiple root is the double root at $z=1$, since $P_n'(z)=n(z^{n-1}-1)$ for $P_n(z)=z^n-nz+n-1$, and $P_n$ vanishes at such a root of the derivative only when $z=1$. This proves the classification.


## 3. The height input and a torus observation

For (3) we assume Theorem A of OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026, pp. 2–3, as stated in [Section 1 of the effective estimate](effective-runs.md). This reference is a manuscript. We use only rational points. The other consequence of that same assumption needed here is [Lemma 3 of the effective estimate](effective-runs.md). It supplies an effective finite covering of the $\Gamma$-points of a proper closed subset of a split torus by translates of proper subtori, for $\Gamma=\{2^i3^j:i,j\in\mathbb Z\}$. That lemma uses logarithmic differentials and descent in dimension, without the finite-cover theorem of Kawamata.

Here is the application on the open part. Let $G=\sum a_i Z^{u_i}$ be a Laurent polynomial on a torus of dimension $r$ and let $B$ be the boundary of a smooth projective toric compactification on which $\phi=[Z^{u_i}]$ is a morphism. One can use a smooth projective refinement of the normal fan of the Newton polytope. Suppose the exponent differences span the character space over $\mathbb Q$, and the closure $\Delta$ of the zero divisor in the torus is reduced, with $B+\Delta$ a geometric normal crossings divisor. Since the hyperplane $\sum a_i W_i=0$ contains no orbit of the monomial image, its pullback is exactly $\Delta$. Thus

$$
 K+B+\Delta\sim\Delta,\qquad
 \mathcal O(\Delta)=\phi^*\mathcal O(1).
$$

The first identity uses the invariant logarithmic volume form. The bundle is big since $\phi$ is generically finite onto its image. Use its presentation by the monomial coordinates for both heights in V. Outside a computable proper closed set, for $Z\in\Gamma^r$ and $G(Z)\ne0$ this gives

$$
 h(\phi(Z))\le(1+\epsilon)
 \sum_{\substack{p\notin S\\ \nu_p G(Z)>0}}\log p + O_\epsilon(1). \tag{7}
$$

Choose the tolerance $\epsilon/(1+\epsilon)$ in V. Here $S$ includes $2,3,\infty$ and finitely many computable bad primes. Outside $S$ a torus point of units reduces in the torus and each prime of contact costs just once. The constant is computable. When two monomials coincide up to nonzero fixed rational factors we may merge them if the resulting coefficient is nonzero. The height changes by a bounded computable amount. This also follows by height comparison under fixed linear embeddings and their inverses on the images.

## 4. Descent for the actual two-run points

Put
$$
 U=(2/3)^c,\qquad X=2^b,\qquad Y=2^{b+v}.
$$
Then
$$
 G=F/3^c=1-X+UX+UY,\qquad
 H=h([1:X:UX:UY])+O(1).
$$
The $O(1)$ is at most $\log4$ in absolute value by (1). All contact sums in (7) below are bounded by $R$ since $G$ and $q$ differ by a power of 3. The signs of the individual monomial coordinates do not change their height.

### 4.1. The three-dimensional torus

The coordinates $X,UX,UY$ are an invertible monomial change on the torus. In $\mathbb P^3$ the four coordinate hyperplanes and the extra hyperplane $G=0$ have normal crossings. Apply (7) and then the effective covering by translates to the exceptional set. On each proper translate there is a nonzero character relation

$$
 U^\alpha X^\beta Y^\gamma=\kappa,\qquad \kappa\in\Gamma .
$$

If $\alpha\ne0$ the order at 3 fixes $c$, and a nonintegral or nonpositive value gives no paths. If $\alpha=0$, the order at 2 fixes a nontrivial linear combination of $b$ and $v$. If only finitely many positive pairs are allowed, $c$ is bounded as well by $3^c\le 1+2^v$. Otherwise the allowed pairs are on an integral ray as in Section 2, possibly after reversing its direction. These reductions are effective by elementary linear algebra over the integers. Enlarging the set of points to all positive pairs on the ray is harmless.

### 4.2. A ray with variable $c$

On a ray put $T=2^l$, $C=2^{b_0}$, $D=2^{b_0+v_0}$. The variables are now $(T,U)$ and
$$
 G=A_0(T)+U B_0(T),\qquad
 A_0=1-C T^m,\qquad B_0=C T^m+D T^n,\qquad 0\le m\le n .
$$

We check the normal crossings hypothesis with coefficient one, since losing a fixed multiplicity here would affect (3). The nonconstant factors of each $A_0,B_0$ on the torus have simple roots. In the endpoint cases $m=0$ or $m=n$, the relevant constant or monomial is nonzero. Remove the greatest common divisor $D_0$ in the Laurent polynomial ring. The graph
$$
 A_0/D_0+U(B_0/D_0)=0
$$
is smooth in the torus, since the coefficient of $U$ does not vanish at any point of the graph. At each common root of $A_0,B_0$ the two quotients are units. The graph meets the corresponding vertical component transversely. These are all the possible crossings inside the torus.

For the boundary, when $0<m<n$ the four support points
$(0,0),(m,0),(m,1),(n,1)$ are the vertices of a quadrilateral, and each edge polynomial is a binomial. At $m=0$ or $m=n$ the merged support is a triangle with nonzero vertex coefficients. On a smooth toric refinement the closure meets no fixed point, since a vertex contributes a single nonzero monomial there. At an open boundary orbit the equation either has a single surviving monomial or restricts to a binomial with simple zeros in the characteristic-zero orbit. Its derivative in the orbit direction at a zero is nonzero, giving transverse intersection with the boundary. Hence the full divisor in (7) is reduced with geometric normal crossings.

The support spans dimension two, and the monomial height in (7) equals $H+O(1)$ with an effective constant. Apply (7). On a remaining exceptional translate a character relation $U^\alpha T^\beta=\kappa$ fixes $c$ by the order at 3 if $\alpha\ne0$. Otherwise it fixes $l$, which bounds $c$ by $3^c\le1+2^v$. Only fixed-$c$ cases remain.

### 4.3. Fixed $c$

For fixed $c$ use $\mathbb P^2$ with coordinates $[1:X:Y]$. The form $1-(1-U)X+UY$ has three nonzero coefficients. Thus the boundary and its line have normal crossings. The height is $H+O_c(1)$. After (7), any remaining exceptional translate leaves only a finite set of parameters or a ray of the kind in Section 2.

On such a ray use $\mathbb P^1$, with boundary $\{0,\infty\}$ and the **reduced** zero divisor of (5). Neither endpoint is a zero. If $N$ is the number of distinct roots of (5), the log canonical height is $N h(T)$ up to a computable constant. The same contact test as in (7) gives
$$
 N h(T)\le(1+\epsilon)R+O_\epsilon(1).
$$
The proper exceptional set on this curve is finite and computable, and can be absorbed by bounding its rational points. Also $H=n h(T)+O(1)$. Section 2 gives $N=n$ except for the two rays in (2), where $N=n-1$. Applying the same curve argument directly on (2) covers those two rays even if an earlier exception did not list them. This proves (3).

All steps involve finitely many computations given V. Apart from (2), any bounded cases coming from these steps have computably bounded $b,c,v$, and also $a$ by $3^{a+c}\le F$. The proof supplies no practical running time.

## 5. Consequences and scope

Off (2), $R\le H+\log6$ and (3) give the stated limit. On (2), combine (3) with (4). The obstruction in (4) is a repeated prime contribution away from the fixed places. It does not force a high relative order at 3. In fact on both rays $v$ and $b$ grow linearly in the parameter $m$, whereas the displayed unbounded choices of $d$ grow logarithmically in $m$.

One can also deduce an effective bound on repeated prime factors of $q$ in the off-line case. Put $q_{\mathrm{out}}=\prod_{p>3,\,p\mid q}p$. Then
$$
 d\log3+\log(q/q_{\mathrm{out}})
 =\log F-R+\log6\le \epsilon R+C_\epsilon+\log6 .
$$
This is stronger than controlling just the number of odd inputs in that case. It does not extend unchanged to the two exceptional lines. The [single-place estimate](effective-runs.md) gives the corresponding effective bound for the odd count in every fixed number of runs, including these lines.

The exceptional polynomial in the [sharp higher abc statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean) is allowed to be nonconstant for five terms. The two explicit curves show why even distinct orders at 2 among all four unit terms cannot dispense with it. Nothing here rules out paths with arbitrarily many runs, a nontrivial cycle, or escape.
