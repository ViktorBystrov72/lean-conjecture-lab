# Polynomial values on short Collatz words and a square with an exact clock

Use $T(2n)=n$ and $T(2n+1)=3n+2$. Start at an odd integer $x>1$. Our paths are first visits to 1 with input word

$$
 1^{a_1}0^{b_1}\cdots 1^{a_k}0^{b_k},\qquad
 a_i,b_i\ge1,\qquad b_k\ge3 .
$$

Let $A_i=\sum_{l\le i}a_l$, $S_i=\sum_{l\le i}(a_l+b_l)$, $A_0=S_0=0$, $y_i=T^{S_{i-1}}x$, $y_{k+1}=1$, $d=A_k$, $t=S_k$. Thus $d$ counts odd inputs, $t$ counts shortcuts and $t+d$ is the ordinary first-visit time. A run below means a pair $1^{a_i}0^{b_i}$.

## An example

**Unconditional clock.** For odd $x>1$, the condition that $1+\sqrt{27x+16}$ be an integral power of 2 is equivalent to a first visit with exactly two runs

$$
 1^2 0^{r-1} 1^1 0^{r-2},\qquad r=5+18m,\quad m\ge0 .
$$

In this case $r=\log_2(1+\sqrt{27x+16})$, and the two times and the odd count are

$$
 t=2r,\qquad t+d=2r+3,\qquad d=3 .
$$

For example $x=35$ gives $r=5$. Equivalently the family is
$x=((2^{5+18m}-1)^2-16)/27$. Its membership test and clock require no orbit iteration.

**Conditional classification.** For each fixed $K\ge1$, under the effective truncated Vojta statement V, one can compute the finite list of all other odd $x>1$ for which $27x+16$ is a square and the first visit uses at most $K$ runs. Section 5 proves both assertions. The example illustrates a classification valid for general polynomials.

## Results and arithmetic input

For a nonzero integer $N$ write
$$
 R_1(N)=\sum_{\substack{p>3\\ \nu_p(N)=1}}\log p.
$$
A simple root of a polynomial is a root of multiplicity exactly one over $\mathbb C$. Say that $N$ is **powerful outside $S$** if every prime outside $S$ dividing $N$ has order at least two. Finite sets $S$ of primes may contain 2 and 3 or omit them.

**Theorem 1.** Assume V. Let $J\in\mathbb Z[X]$ have at least one simple root and fix $k$. One can compute $\eta>0$ and $C$ such that, for all the indicated paths with $J(x)\ne0$,

$$
 R_1(J(x))\ge\eta t-C \tag{1}
$$

apart from the following explicit exceptions. Exceptions require a unique simple root $\alpha$, necessarily rational, with $\alpha<0$ and $\nu_3\alpha<0$. For a given path put

$$
 \alpha_i=x-\frac{2^{S_i}}{3^{A_i}}y_{i+1}.
$$

The tests are
$$
 \begin{array}{ll}
 \mathrm{I} & \alpha=\alpha_h,\quad 1\le h\le k,\\[2mm]
 \mathrm{II} & 4(\alpha_h-\alpha)(x-\alpha_j)=(\alpha_h-\alpha_j)^2,
                      \quad 1\le h<j\le k .
 \end{array} \tag{2}
$$

Every path satisfying one of these tests lies on an infinite family of genuine first visits of the same run count with bounded $R_1(J(x))$. This last assertion is unconditional. In particular, (1) needs no exceptions for $J(X)=X+c$ with $c\in\mathbb Z$, or for any squarefree polynomial of degree at least two. Here and below values equal to zero are treated separately.

**Theorem 2.** Assume V. Fix $K$, a finite set $S$ of primes and $J$ as in Theorem 1. The odd $x>1$ with first visit in at most $K$ runs and $J(x)\ne0$ powerful outside $S$ form an effectively computable union of a finite set and finitely many families. In each family all lengths are fixed except one $b_h=b$ or two $b_h=b,\ b_j=b+\kappa$, with $b$ ranging over an arithmetic progression bounded below. In particular $d$ is constant on a family, $t$ is affine in $b$ and $x$ is linear or quadratic in $2^b$.

**Theorem 3.** Assume V. Let $J\in\mathbb Z[X]$ be nonconstant and not an $m$th power in $\mathbb Q[X]$ for any $m\ge2$. For fixed $K$ the same conclusion holds for the condition that $J(x)$ be a **positive** integer $m$th power for some $m\ge2$. The exponent may vary. For any prescribed $m$ the conclusion also holds for signed values if $J$ is not identically an $m$th power. For signed values with varying exponent there can be an extra exclusion of the parameters $b$ for which a fixed positive affine function of $b$ is a power of 2. Section 4 gives the test and an example.

These are effective statements about prescribed classes of first visits. The finite lists and progressions give arithmetic tests and clocks on those classes. The computation of the lists has no practical time bound.

Statement V is the effective assertion of Theorem A, pp. 2–3 of OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026. This is a manuscript. Its proof and the external Lean build have not been verified here. All uses of V are conditional. We need [the simple-prime estimate and its torus lemmas](run-prime-support.md) and [the descent on exceptional sets](effective-runs.md) from that same assumption. No finite-cover theorem is needed here.

## 1. Polynomial restrictions in directions of increasing zero lengths

The odd sources obey $3^{a_i}(y_i+1)/2^{a_i}=1+2^{b_i}y_{i+1}$. In particular $3\nmid y_{i+1}$. The affine error after $i$ runs is

$$
 E_i=2^{S_i}y_{i+1}-3^{A_i}x
     =\sum_{l=1}^i 2^{S_{l-1}}3^{A_i-A_l}(3^{a_l}-2^{a_l}). \tag{3}
$$

It is positive, odd and prime to 3. For oddness use the first summand, and for the order at 3 use the last. Consequently

$$
 \alpha_i=-E_i/3^{A_i},\quad
 0>\alpha_1>\cdots>\alpha_k,\quad
 \nu_3\alpha_i=\nu_3(x-\alpha_i)=-A_i .
$$

Strict decrease follows by adding the new negative summand in $-E_i/3^{A_i}$.

View $x$ in (3) at $i=k$ as a Laurent polynomial in $W_i=2^{b_i}$ and $U_i=(2/3)^{a_i}$. More explicitly, with $V_i=\prod_{l\le i}U_lW_l$ and $V_0=1$ this polynomial is

$$
 \mathcal X=V_k-\sum_{i=1}^k V_{i-1}(1-U_i). \tag{4}
$$

Keep $U_i$ fixed and replace $W_i$ by $W_i Z^{r_i}$, where the $r_i$ are nonnegative integers, not all zero. Let $h_1<\cdots<h_m$ be the indices with $r_i>0$ and $n_l=\sum_{a=1}^l r_{h_a}$. Grouping (4) by powers of $Z$ gives

$$
 P(Z)=\alpha_{h_1}
 +\sum_{l=1}^{m-1}(\alpha_{h_{l+1}}-\alpha_{h_l})Z^{n_l}
 +(x-\alpha_{h_m})Z^{n_m}. \tag{5}
$$

All internal coefficients are strictly negative, and the leading coefficient is positive.

**Lemma 1.** The polynomial $J(P(Z))$ has a simple nonzero root for every such choice of the $r_i$ unless $J$ has just one simple root and the path satisfies (2). In that case there is a choice with no simple nonzero root.

**Proof.** First let $\alpha,\alpha'$ be distinct complex numbers. At most one of the fibers of $P$ over these values can lack a simple nonzero point. If a fiber of a degree $n$ polynomial has no such point and does not contain 0, it has at most $\lfloor n/2\rfloor$ distinct points and contributes at least $\lceil n/2\rceil$ zeros of $P'$ counted with multiplicity. A fiber containing 0 can additionally have that point simple, hence contributes at least $\lfloor n/2\rfloor$. At most one of the two fibers contains 0. Together they would give at least $n$ zeros of $P'$, impossible. A simple point over a simple root of $J$ gives a simple root of the composite.

If there is exactly one simple root $\alpha$ of $J$, it is rational by conjugation over $\mathbb Q$. Write $A=\alpha_{h_1}-\alpha$. If $A=0$ and $m=1$, $P-\alpha$ is a monomial, giving test I. If $A=0$ and $m\ge2$, remove the lowest monomial from $P-\alpha$. The result has a negative constant and a positive leading coefficient with just one sign change, hence a simple positive root.

Suppose $A\ne0$. Divide all nonzero exponents by their greatest common divisor, which preserves existence of simple nonzero roots. If the new degree is 1 there is such a root. If the new degree is at least 3, the sign and sector argument in [Lemma 2 of the simple-prime estimate](run-prime-support.md) applies directly. For completeness, if $A<0$ there is one simple positive root. If $A>0$ and the polynomial takes a negative value on the positive axis, there are two simple positive roots by Descartes' rule. Otherwise write it as $A-\sum B_iZ^i+CZ^n$ with $B_i\ge0$ and $C>0$. On each ray $\arg Z=2\pi l/n$, $1\le l<n$, one has $\sum B_i|Z|^i\le A+C|Z|^n$. A zero on such a ray under continuous scaling of the internal coefficients from 0 to 1 would force $Z^i>0$ at every supported exponent, contrary to the greatest common divisor condition. Roots stay uniformly away from 0 and infinity. Thus each of the $n-2$ sectors between successive rays in the list keeps the single simple root present when the scale is zero, counted by the argument principle.

Only degree 2 remains. There is an internal term, so $m=2$ with $r_h=r_j>0$ for $h=h_1$, $j=h_2$. The double-root condition is exactly test II. In that test
$$
 \alpha=\alpha_h-\frac{(\alpha_h-\alpha_j)^2}{4(x-\alpha_j)}
 <\alpha_h<0,\qquad \nu_3\alpha=-A_j,
$$
using $\nu_3(\alpha_h-\alpha_j)=-A_j<-A_h$. For test I the order is $-A_h$. Conversely use the direction increasing just $b_h$ in case I and increasing $b_h,b_j$ equally in case II. The composite then has no simple nonzero root because every other root of $J$ already has multiplicity at least two. $\square$

### Actual families on the exceptions

In either converse direction increase the indicated lengths by an arbitrary positive multiple of $2\cdot3^{A_k-1}$. Since 2 to this power is 1 modulo $3^{A_k}$, the new full formula (3) still gives an integer $x$. It is positive for large increments by (5). The parity word holds because the endpoint congruence modulo $2^t$ fixes exactly the prescribed parity class. Indeed, a prescribed affine formula $3^d x+c=2^t y$ first forces the initial parity by reduction modulo 2 and then the remaining ones by division and induction. Since the last zero length is at least 3, an earlier hit of 1 is impossible. After any earlier visit the word would end in $10$.

In case I, $P(Z)-\alpha$ is a constant times a monomial. In case II it is a constant times the square of a rational linear polynomial in $Z$ for the direction with both increments 1. Evaluating at powers of 2 thus allows only a fixed finite set of primes to order one, as all other factors of $J$ have multiplicity at least two. The starts tend to infinity, with only finitely many possible zero values of $J$. This proves the claimed unconditional obstruction.


## 2. Proof of Theorem 1

We detail the changes to [the proof of the simple-prime estimate](run-prime-support.md). It is important that equal characters may now cancel. No assumption about nonvanishing subsums of an expansion of $J$ is required.

At each node of the descent write $b=b^0+Lf$ and $a=a^0+Kg$ with integer matrices of full column rank and use torus parameters $z=(2^{f_l},(2/3)^{g_l})$. Here $a$ includes $a_1$ and $K$ in this paragraph denotes an exponent matrix. Substitute these monomials in $F=J(\mathcal X)$ using (4) and collect terms, allowing cancellation. An identically zero $F$ gives no paths with $J(x)\ne0$. For the rest let $F_1$ be the product of the factors of multiplicity one in this Laurent polynomial and let $I$ be its support. A monomial or the empty product has width zero.

Write $B=\sum b_i$. We have $t\le3B$ from $3^d x\le2^t$ and $\log_2 3>3/2$. As in the cited proof $h(z)\le C_0(B+1)$ by rational left inverses to $L,K$. For the unbounded polyhedron $b^0+Lf\ge\mathbf 1$ consider again the compact rational section
$$
 \mathcal C=\{v:Lv\ge0,\ \mathbf 1^{\mathsf t}Lv=1\},\qquad
 w(v)=\max_{\mu,\nu\in I}(\mu_W-\nu_W)\cdot v ,
$$
where the subscript $W$ selects the exponent coordinates for the powers of 2. Bounded and empty cases are handled directly.

If the node admits any path outside the tests (2), $w$ has positive minimum on $\mathcal C$. Otherwise choose a rational direction of zero width and scale it to an integral $v'$ with nonnegative $r_i=(Lv')_i$, not all zero. At the specified path replace the first group of parameters by $z_{W,l} Z^{v'_l}$ while fixing the second group. The specialization of $F_1$ is a nonzero monomial, since $F(z)\ne0$ and the width is zero. All other nonunit factors of $F$ occur at least twice. Thus the polynomial $J(P(Z))$ from (5) would lack a simple nonzero root. This contradicts Lemma 1. Nodes with zero minimum can therefore be discarded when proving (1) off (2).

For a positive minimum, linear programming yields $w(f)\ge c B-C_1$ for some computable $c>0$. The width is bounded by $(1/\log2+1/\log3)H_I(z)$ using $\nu_2+\nu_3$ on ratios of monomials to cancel the second group of parameters. Thus $H_I(z)\ge c'B-C_2$. [Lemma 1 of the simple-prime estimate](run-prime-support.md), the double application of V, gives
$$
 H_I(z)\le R_1(J(x))+\theta h(z)+C_3
$$
outside a computable proper closed subset, with any rational $\theta>0$. Choose $\theta C_0<c'/2$. On the exceptional set, [Lemma 3 of the effective repeated-word estimate](effective-runs.md) supplies proper translates. Each nontrivial character equation on a translate gives separate linear constraints on $f$ and $g$ by $\nu_2+\nu_3$ and $\nu_3$. At least one constraint reduces the dimension. The finite descent proves (1).

All estimates here are simultaneous for the paths outside both tests. If a polynomial has at least two simple roots, there are no tests to apply. If its only simple root is nonnegative or is integral at 3, the tests cannot hold by Section 1.

## 3. Effective parametrization of the exceptional paths

We now assume V, fix $k$, and impose that $J(x)\ne0$ is powerful outside $S$. Equation (1) bounds $t$ effectively away from (2), since the left side is at most $\sum_{p\in S}\log p$. A finite search by parity words handles this part. If an integer root $x$ of $J$ needs to be tested separately, the elementary bound
$t\le4(\log_2 3)^k\log_2(x+1)$ from [the repeated-word calculation](smooth-shift-runs.md) suffices for fixed $k$.

For (2), factor $J$ over $\mathbb Q$. Outside a fixed finite set of primes $\mathcal P$ including $2,3,S$, all coefficients, denominators and scalar factors can be taken integral with the scalar factors units. We can ensure
$$
 \nu_p(J(x))=1\quad\Longleftrightarrow\quad \nu_p(x-\alpha)=1
 \qquad(p\notin\mathcal P). \tag{6}
$$
Indeed all factors other than $X-\alpha$ occur with multiplicity at least two. Exclude also the primes of their nonzero values at $\alpha$. A prime dividing $x-\alpha$ then divides none of them.

Put $v=-\nu_3\alpha>0$. For test I we have $A_h=v$ and for test II $A_j=v$. Thus there are only finitely many possible odd lengths up to the indicated index, computable by composing $v$ into positive parts. In both cases $\alpha_h\ge\alpha$, so
$$
 2^{S_{h-1}}\le E_h=-3^{A_h}\alpha_h\le -3^{A_h}\alpha .
$$
The lower bound uses the last term of (3). This bounds all $b_i$ with $i<h$.

### 3.1. Test I

Here
$$
 x-\alpha=\frac{2^{S_h}}{3^{A_h}}y_{h+1}.
$$
By (6), $y_{h+1}$ is powerful outside $\mathcal P$. The suffix is a first visit with $k-h$ runs. If $h=k$ take $y_{h+1}=1$. Otherwise apply (1) for the polynomial $J_0(X)=X$, whose root 0 cannot meet (2), to compute the finite list of possible suffixes. This use of (1) is independent of the parametrization in this section. The remaining length $b_h$ is free and $x$ is linear in $2^{b_h}$.

### 3.2. Test II

Write $D=\alpha_h-\alpha>0$ and define the affine error of the intervening runs by
$$
 E'=\sum_{l=h+1}^{j}
 2^{S_{l-1}-S_h}3^{A_j-A_l}(3^{a_l}-2^{a_l}).
$$
It is positive and odd, prime to 3, and independent of $b_h,b_j$. From (3),
$$
 \alpha_h-\alpha_j=\frac{2^{S_h}}{3^v}E',\qquad
 x-\alpha_j=\frac{2^{S_j}}{3^v}y_{j+1}.
$$
Substitute these in (2). Taking the order at 2 and then removing the powers of 2 gives
$$
 R=\nu_2 D=2S_h-S_j-2,\qquad
 E'^2=c\,y_{j+1},\qquad c=3^v2^{-R}D>0. \tag{7}
$$

The rational $c$ is fixed by data already bounded. Hence $y_{j+1}$ is powerful outside a computable finite set, even without using (6). As in Section 3.1 we obtain a finite list of suffixes by (1) for $J_0(X)=X$. The positive integer $E'$ is now determined if it exists. Its last summand bounds $2^{S_{j-1}-S_h}$, leaving finitely many possibilities for all $b_l$ with $h<l<j$. The first equation in (7) fixes $b_j-b_h=\kappa$. We are left with $b_h=b$, $b_j=b+\kappa$. In particular $x$ is quadratic in $2^b$.

For later filtering note also that
$$
 \frac{x-\alpha}{D}=
 \left(1-\frac{\alpha_h-\alpha_j}{2D}\right)^2. \tag{8}
$$

### 3.3. Progressions and exact membership

In each of the finitely many tables impose the positive lengths and $b_k\ge3$. Formula (3) expresses $x$ as $P(2^b)/3^{A_k}$ for a fixed rational polynomial of degree one or two, allowing a fixed negative shift in $b_j=b+\kappa$. Clear any remaining fixed denominators. The leading coefficient is positive. The condition $x>1$ and the exclusions of zero values are decidable by polynomial inequalities and root tests. For large $b$ they hold automatically. Integrality of $x$ is an eventually periodic test on $b$, by taking $2^b$ modulo the fixed denominator. When this holds, the prescribed parity word and the first visit follow as in Section 1.

In test I only primes in a fixed finite set can occur to order one in $x-\alpha$, since the suffix is fixed. For test II use (8). By (6) only a fixed finite set of primes can therefore occur to order one in $J(x)$ in either table. For each of these primes outside $S$ test whether $J(x)$ is divisible by $p$ but not $p^2$. The residue of $x$ modulo $p^2$ is determined by its numerator modulo $p^2$ times its fixed denominator, on the integral progression. Such tests are eventually periodic even at 2, since $2^b$ modulo a fixed integer follows an eventually periodic sequence with computable initial segment and period. This leaves finitely many progressions and sporadic starts. Taking the union for $1\le k\le K$ proves Theorem 2.

Given $x$, test the sporadic list and solve the linear or quadratic equation for $2^b$ in each table. A positive integral power of 2 determines $b$ and the progression test decides admissibility. The table already specifies all odd lengths. Add the lengths to obtain the first-visit time. Only the preparation of this finite description uses the conditional effective thresholds.


## 4. Arbitrary perfect powers

Factor a nonconstant $J$ as
$$
 J=c\prod_{\ell=1}^r G_\ell^{e_\ell}
$$
with $c$ a nonzero integer and the $G_\ell$ distinct primitive irreducible integer polynomials up to associates. Remove from consideration the finitely many integral zeros, testing them separately. If $m$ divides every $e_\ell$ and $J(x)$ is an integer $m$th power, the scalar $c$ is a rational $m$th power as well. This would make $J$ an $m$th power as a polynomial. Conversely an integer polynomial that is a power in $\mathbb Q[X]$ is already the same power of an integer polynomial, by primitivity.

Assume the hypothesis of Theorem 3. Choose the fixed finite set $S$ to contain the prime divisors of $c$ and of all nonzero pairwise resultants of the $G_\ell$. If $J(x)$ is an $m$th power there is some $e_\ell$ not divisible by $m$. Every prime outside $S$ occurring exactly once in $G_\ell(x)$ would occur to order $e_\ell$ in $J(x)$. Thus $G_\ell(x)$ is powerful outside $S$. This confines all such $x$ to the finite union of the lists and tables from Theorem 2 for the irreducible factors. Each factor has simple roots in characteristic zero.

It remains to filter a table $x=P(2^b)$, with fixed rational $P$ of degree one or two. Factor
$$
 J(P(Z))=c' Z^a\prod_{i=1}^l F_i(Z)^{m_i},
$$
where $c'\in\mathbb Q^\times$, $a\ge0$, and the distinct primitive irreducible $F_i$ have nonzero constant terms. On the one-dimensional torus the second inequality of [Lemma 1 of the simple-prime estimate](run-prime-support.md) applied to $F_i$ gives, at $Z=2^b$,
$$
 \sum_{\substack{p\notin S'\\ \nu_p F_i(2^b)=1}}\log p
 \ \ge\ (\deg F_i-1/2)b\log 2-O(1).
$$
Here the support height is $\deg(F_i)b\log 2$, the tolerance is $1/2$, and the proper closed exception on a curve is finite and effective. Enlarge $S'$ to include 2, the primes of $c'$ and the pairwise resultants. Beyond an effective threshold every $F_i(2^b)$ has a prime outside $S'$ occurring once. Such a prime occurs to order $m_i$ in the full value.

If $l\ge1$, any possible $m$ must then divide every $m_i$. For each divisor $m\ge2$ of their greatest common divisor the exact condition is that $c'2^{ab}$ be an $m$th power in $\mathbb Q^\times$. This is a sign test and finitely many congruences on valuations, hence periodic in $b$. A rational $m$th root of an integer is integral.

If $l=0$, nonconstancy implies $a>0$. For a nonzero valuation of $c'$ at any odd prime, $m$ must divide that valuation, again leaving a finite test. If all odd valuations vanish, the value is $\pm2^{ab+\nu_2 c'}$. For a positive sign every exponent at least 2 gives a perfect power. A requirement of positive sign in any table is eventually constant and decidable by a polynomial sign test. This proves the positive version. For prescribed $m$ the proof only used that $J$ was not an $m$th power as a polynomial, and the test on $ab+\nu_2 c'$ is a congruence together with the sign restriction.

For a negative sign with a varying exponent, a positive integer $ab+\nu_2 c'$ must have an odd divisor greater than one. Equivalently it must not be a power of 2. The finite initial part can be checked separately. For example take $J(X)=-3X-1$ on the one-run family $x=(2^{2n}-1)/3$, $n\ge2$, with $a_1=1$ and $b_1=2n-1$. The value $-2^{2n}$ is an integer perfect power precisely when $n$ is not a power of 2. Thus one cannot generally replace this last condition on the parameter by eventual periodicity. This completes the classification.


## 5. The square $27x+16$

Let $J(X)=27X+16$ and $\alpha=-16/27$. Suppose first that $J(x)=W^2$ for an odd $x>1$, taking $W>0$. Then $W$ is odd and
$$
 \nu_2(x+1)=\nu_2(W^2+11)=2
$$
since an odd square is 1 modulo 8. Thus $a_1=2$ for every such first visit.

Test I fails because each $\alpha_h$ has order 0 at 2, whereas $\alpha$ has order 4. In test II we have $A_j=3$ and $j\ge2$, so necessarily $h=1$, $j=2$, $a_2=1$. Then
$$
 \alpha_1=-5/9,\qquad D=\alpha_1-\alpha=1/27,\qquad E'=1.
$$
Equations (7) give $y_3=1$ and $S_2=2S_1-2$. Since this is a first visit, $k=2$, and $b_2=b_1-1$. Put $r=b_1+1$. Equation (3) now reads
$$
 27x=2^{2r}-2^{r+1}-15,\qquad 27x+16=(2^r-1)^2 . \tag{9}
$$

Conversely suppose $1+\sqrt{27x+16}=2^r$. Then $2^r-1\equiv\pm4\bmod27$, since 3 cannot divide both factors of the difference of these squares. The negative choice would make $2^r$ divisible by 3. Hence $2^r\equiv5\equiv2^5\bmod27$, or $r\equiv5\bmod18$. Indeed 2 has order 18 modulo 27, as $2^9\equiv-1$ and $2^6\not\equiv1$. Thus $r=5+18m$ for some $m\ge0$. Conversely each such $r$ gives a positive odd integer $x>1$ by (9). The full affine equation (9) is that for the stated word with lengths $2,r-1,1,r-2$. It gives the input parities by the endpoint congruence argument in Section 1. The final zero length $r-2\ge3$ makes it a first visit, and its two times follow by summing the lengths. This proves the unconditional claim, including the converse from the word to (9).

We have shown that every exceptional path with the specified square lies in this family. Every other square has $R_1(J(x))=0$, so (1) bounds its time effectively for each fixed run count under V. This proves the conditional claim in the example.

## Scope

The periods, sporadic lists and constants in the general classification depend on the run bound. The exact square family (9) has an elementary clock without any such external input. The general result does not bound the number of runs for an arbitrary start, prove convergence or exclude a nontrivial cycle.
