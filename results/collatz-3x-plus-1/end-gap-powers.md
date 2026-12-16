# Perfect powers and long runs of zeroes in a Collatz first visit

For $T(2n)=n$ and $T(2n+1)=3n+2$ consider an odd $x>1$ whose first visit to 1 has input word
$$
 1^{a_1}0^{b_1}\cdots1^{a_k}0^{b_k},\qquad
 a_i,b_i\ge1,\qquad b_k\ge3.
$$
Put $A_i=\sum_{l\le i}a_l$, $S_i=\sum_{l\le i}(a_l+b_l)$, $A_0=S_0=0$, $B=\sum b_i$, $d=A_k$ and $t=S_k$. The ordinary first-visit time is $t+d$. Write $y_i=T^{S_{i-1}}x$ and $y_{k+1}=1$. In particular
$$
 3^{a_i}(y_i+1)/2^{a_i}=1+2^{b_i}y_{i+1},\qquad
 q=(x+1)/2^{a_1},\qquad G=3^{a_1}q=1+2^{b_1}y_2 . \tag{1}
$$
Here $a_1=\nu_2(x+1)$, $q$ is odd, and $3\nmid y_{i+1}$ for $1\le i\le k$.

For a finite set $S$ of primes containing 2 and 3 put
$$
 [N]_{\bar S}=\prod_{p\notin S}p^{\nu_p(N)}
$$
for any nonzero integer $N$. A perfect power means a positive integer of the form $w^m$ with $w\ge1$, $m\ge2$. In particular the value 1 is included. All logarithms without a subscript are natural.

## Results

The following finiteness results are **unconditional**. They use the classical subspace theorem, and the proofs give no computable bound on the largest exceptional start.

**Theorem 1.** Fix $k,S$ and $\epsilon>0$. Among first visits with
$$
 \max(b_1,b_k)\ge\epsilon t \tag{2}
$$
there are only finitely many with $[q]_{\bar S}$ a perfect power. The same quantity is obtained from $x+1$ or $G$. The exponent need not be prescribed.

On the same set of paths, only finitely many have $27x+16$ a square, apart from
$$
 x=\frac{(2^r-1)^2-16}{27},\qquad r=5+18l,\quad l\ge0 . \tag{3}
$$
Each start in (3) has the exact input word $1^2 0^{r-1}1^1 0^{r-2}$, hence $t=2r$ and $t+d=2r+3$. Its membership test is $1+\sqrt{27x+16}\in 2^{\mathbb Z_{\ge0}}$.

Since $3^d x<2^t$ and $\log_2 3>3/2$, we have $B\le t\le3B$. Thus **for one or two runs there is no extra condition** in Theorem 1, by taking $\epsilon=1/6$.

For a polynomial $J\in\mathbb Z[X]$ having at least one simple complex root, define
$$
 \alpha_i=x-\frac{2^{S_i}}{3^{A_i}}y_{i+1}.
$$
Call the path exceptional for $J$ if $J$ has just one simple root $\alpha$ and one of the following tests holds:
$$
 \begin{array}{ll}
 {\rm I}&\alpha=\alpha_h,\quad 1\le h\le k,\\[1mm]
 {\rm II}&4(\alpha_h-\alpha)(x-\alpha_j)=(\alpha_h-\alpha_j)^2,\quad 1\le h<j\le k.
 \end{array} \tag{4}
$$
Such an $\alpha$ must be rational, negative and have negative order at 3.

**Theorem 2.** Fix $k,S,\epsilon,J$ as above, with $J(x)\ne0$. Off (4), only finitely many paths have $[J(x)]_{\bar S}$ a perfect power and $b_k\ge\epsilon t$. More generally, it suffices that for some $h$ one has $b_h\ge\epsilon t$ and either of the following conditions.

* The odd end $y_{h+1}$ belongs to a prescribed finite set.
* The rational number $\alpha_h$ belongs to a prescribed finite set on which $J$ does not vanish.

The first condition includes the final run. The second includes an arbitrary prescribed initial word through the $h$th odd run, with $b_h$ free, provided $J(\alpha_h)\ne0$.

**Theorem 3.** Let $J$ be a nonconstant integer polynomial which is not an $m$th power in $\mathbb Q[X]$ for any $m\ge2$. Fix $k$ and a rational $\epsilon>0$. The paths with $b_k\ge\epsilon t$ and $J(x)$ a positive perfect power are a union of a finite set and finitely many arithmetic progressions in the lengths. In any infinite progression all lengths are fixed except $b_k$ alone, or $b_h$ and $b_k$ increasing equally for some $h<k$. The start is linear or quadratic in $2^{b_k}$, the odd count is constant and the time is affine in $b_k$. The progressions can be determined effectively. The proof does not determine all the sporadic paths.

**Theorem 4.** Fix $C_0\ge0$ and $0\le\lambda<1/3$. For exactly three runs with
$$
 (\log_2 3)a_2\le C_0+\lambda b_1, \tag{5}
$$
each of the following occurs only finitely often, without condition (2).

* $G$ is a perfect power.
* $[q]_{\overline{\{2,3\}}}$ is a square.
* $27x+16$ is a square.

In particular an arbitrary fixed bound on the middle odd length $a_2$ suffices. The denominator $3^{a_2}$ in (5) enters through a Padé approximation. This condition leaves open paths with long middle odd runs relative to $b_1$.

The proofs use the polynomial arguments of [the simple-prime estimate, Section 3](run-prime-support.md) and [the polynomial classification, Sections 1 and 5](polynomial-shifts.md). Those arguments are elementary. The conditional Vojta estimates in the same notes would give effective finiteness without the gap hypotheses. None of them is used here.

## 1. The Laurent polynomials and their directions

Set $U_i=(2/3)^{a_i}$, $W_i=2^{b_i}$ and $V_i=\prod_{l\le i}U_l W_l$, with $V_0=1$. Successive substitution in (1) gives
$$
 \mathcal X=V_k-\sum_{i=1}^k V_{i-1}(1-U_i),\qquad
 x=\mathcal X,\qquad G=(\mathcal X+1)/U_1,\qquad
 \alpha_i=-\sum_{l\le i}V_{l-1}(1-U_l). \tag{6}
$$
In particular $\alpha_i$ is independent of $b_i$ and of every subsequent length. The orders at 3 of the summands defining $\alpha_i$ are $-A_l$, strictly decreasing, so $\nu_3\alpha_i=-A_i$. Each $\alpha_i$ is negative and has order zero at 2. We shall use $x\le2^B$ and $G\le1+2^B$, obtained from $y_i<2^{b_i}y_{i+1}$.

If $b_h\ge\epsilon t$, then for a constant $c>0$ depending only on $k,\epsilon$,
$$
 \min_{1\le i\le h} y_i\ge \exp(ct)
$$
for sufficiently large $t$. Indeed, with $\gamma=\log_2 3$ we have
$1+2^{b_i}y_{i+1}\le(y_i+1)^\gamma$ from (1) and $a_i\le\log_2(y_i+1)$. Since also $y_{i+1}+1\le(y_i+1)^\gamma$, the assertion follows backwards from $h$. The multiplicative formula for the shortcut gives
$$
 V_h y_{h+1}/x=\prod_v(1+1/(3v))=1+O(e^{-c't}) \tag{7}
$$
with computable $c'>0$. The product is over all odd inputs through run $h$, each at least the source of its run. Even the crude bound of $t$ factors suffices. At the place 2 we have the other estimate
$$
 \nu_2(x-\alpha_h)=S_h\ge b_h . \tag{8}
$$

Here is the algebraic obstruction that we use. Keep the $U_i$ fixed at any genuine path and replace $W_i$ by $W_i Z^{r_i}$, where the $r_i$ are nonnegative integers, not all zero. Then $G(Z)$ has a simple nonzero root by [Lemma 2 of the simple-prime estimate](run-prime-support.md). Off (4), $J(\mathcal X(Z))$ also has a simple nonzero root by [Lemma 1 of the polynomial classification](polynomial-shifts.md). These lemmas concern univariate polynomials over $\mathbb Q$. For the use below, it matters that they apply to **every** nonnegative direction. In the case of $G$ one may equivalently use $J(X)=X+1$ since $U_1$ stays constant and $-1$ has order zero at 3.

## 2. Bounding the exponent

We use the weighted logarithmic estimates [(28) and (29) of the repeated-word note](smooth-shift-runs.md), from [Bugeaud, Theorems 2.2–2.3](https://arxiv.org/pdf/1609.07926#page=4), following Matveev and Yu. Write $\Psi(v)=1+\max(0,\log v)$.

**Lemma 1.** Suppose $F$ is a nonzero integer of $|F|\le\exp(Ct)$ and $D\ne0$ a rational number supported on a fixed finite set of primes, of logarithmic height at most $Ct$. Suppose that for a fixed $c>0$ at $v=2$ or $\infty$,
$$
 0<|F/D-1|_v\le\exp(-ct). \tag{9}
$$
If $[F]_{\bar S}=w^m$ for $w\ge2$ and a prime $m$, then $m$ is bounded effectively in terms of the fixed data.

**Proof.** The prime $m=2$ is already bounded. Otherwise write $F/D$ as a sign, powers of the finitely many fixed primes, and $w^m$. Each of the exponents times the logarithmic height of its base is $O(t)$, also when the logarithmic height is replaced by its maximum with 1. Take $H=\max(1,\log w)$ for the last base $w$. Its exponent $m$ is odd, so its order at 2 is minimal. By the cited weighted estimates with $Y$ an appropriate constant times $t$, we obtain
$$
 t\ll H\Psi(t/H).
$$
The ratio $t/H$ is bounded effectively, since $u/\Psi(u)\to\infty$ effectively. Also $mH\ll t$, proving the assertion. $\square$

For $[F]_{\bar S}=1$ we may take $m=2$ throughout. Otherwise any perfect power has an exponent with a prime divisor, so it suffices to consider prime exponents. When $m$ is fixed we can absorb the fixed-prime exponents modulo $m$ into a constant and write
$$
 F=C W^m,\qquad C\in\mathbb Z\setminus\{0\}\ \text{in a finite list},\quad W\in\mathbb Z_{\ge1}. \tag{10}
$$
This includes a possible negative sign in $C$.

For $F=G$ at a large first gap take $D=1$, since $\nu_2(G-1)=b_1$. At a large final gap take $D=V_k/U_1$ using (7) and $(x+1)/x=1+1/x$. Then $F/D=3^d(x+1)/2^t$ cannot be 1 by the order at 3. This treats Theorem 1 for $q$.

For $F=J(x)$ in Theorem 2 at a fixed $\alpha_h$ take $D=J(\alpha_h)$. Equation (8) and the odd denominator of $\alpha_h$ give (9) at 2 for large $t$, as $x\to\infty$ and $J$ is nonconstant. At a fixed $y_{h+1}$ take
$$
 D=c_J(V_hy_{h+1})^e,\qquad e=\deg J,\qquad c_J=\operatorname{lc}(J).
$$
Equation (7) and the exponential lower bound on $x$ give the upper bound in (9) at infinity.

We check possible equality here. Write $V_hy_{h+1}=x-\alpha_h$. If $J(x)=D$, comparison of the leading terms gives $|\alpha_h|=O_J(1)$ since $x-\alpha_h>x>0$ and $(x-\alpha_h)^e-x^e\ge e x^{e-1}|\alpha_h|$. Moreover $A_h\le \nu_3(c_J)/e$ since $3\nmid y_{h+1}$ and $J(x)$ is integral. The denominator of $\alpha_h$ divides $3^{A_h}$, so this leaves finitely many $\alpha_h$. Each equation $J(x)=c_J(x-\alpha_h)^e$ has only finitely many solutions unless it is an identity. An identity with a simple root requires $e=1$ and gives test I. Thus equality causes only finitely many paths off (4). The bounds in this paragraph are effective.

For $27x+16$ square one already has $m=2$ and $C=1$. Every such odd $x$ has $a_1=2$ since an odd square is 1 modulo 8 and $27(x+1)=(27x+16)+11$. Hence $\alpha_1=-5/9$ and $27\alpha_1+16=1$, so the two alternatives of Theorem 2 apply to the two gaps of (2).


## 3. A fixed exponent and the subspace theorem

We give the specialization argument, following the use of analytic expansions in [Corvaja and Zannier, *Finiteness of odd perfect powers with four nonzero binary digits*, Section 2, first and second cases](https://www.numdam.org/item/AIF_2013__63_2_715_0/). In this proof all vector coordinates are rational. We use the following two classical results.

* [Schlickewei's subspace theorem in the form stated by Bilu, Theorem 2.3′, p. 5](https://arxiv.org/pdf/0907.2098#page=5). For rational $\{2,3,\infty\}$-integer vectors $\mathbf v$ of length $s\ge2$, choose at each of these places $s$ independent linear forms with algebraic coefficients in fixed embeddings. For every $\delta>0$ the solutions of $\prod_{v\in\{2,3,\infty\}}\prod_i |L_{iv}(\mathbf v)|_v\le H(\mathbf v)^{-\delta}$ lie in finitely many proper rational subspaces. We use the projective multiplicative height $H(\mathbf v)=\prod_v\max_i|v_i|_v$, with this product over all places of $\mathbb Q$.
* [Evertse, Schlickewei and Schmidt, *Linear equations in variables which lie in a multiplicative group*, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2). A linear equation with fixed nonzero coefficients and right side 1 has only finitely many nondegenerate solutions in a group of finite rank. Here nondegeneracy excludes every vanishing nonempty subsum on the left.

Suppose there are infinitely many paths in one of the cases above. Pass to a sequence with $t\to\infty$ and fix $h$, the prescribed end or shift when relevant, $m,C$ in (10), and every residue $a_i,b_i\bmod m$. Set
$$
 Z_i=2^{\lfloor b_i/m\rfloor},\qquad R_i=(2/3)^{\lfloor a_i/m\rfloor}.
$$
Then each $W_i,U_i$ is a fixed rational multiple of $Z_i^m,R_i^m$, respectively. Write $\mathbf z=(Z_1,\ldots,Z_k,R_1,\ldots,R_k)$.

### 3.1. Approximating the integer root

In every case $F$ is the value of a fixed Laurent polynomial in $\mathbf z$. Also $D$ is a nonzero constant times the $m$th power of a fixed Laurent monomial $M(\mathbf z)$, since even the factors $U_i,W_i$ of $V_h$ have this property. Hence with fixed $\theta\ne0$ rational and $f$ Laurent over $\mathbb Q$ we have
$$
 W^m=\theta M(\mathbf z)^m(1+f(\mathbf z)),\qquad
 f=F/D-1,\qquad |f(\mathbf z)|_v\le\exp(-ct). \tag{11}
$$
The exponent $m$ and the place $v\in\{2,\infty\}$ are fixed. For sufficiently large $t$ the binomial series
$\mathcal B(f)=\sum_{l\ge0}\binom{1/m}{l}f^l$ converges and $\mathcal B(f)^m=1+f$. At 2,
$$
 \nu_2\binom{1/m}{l}\ge-l(\nu_2 m+1)
$$
by the product formula for the binomial coefficient and $\nu_2(l!)\le l$. At infinity convergence and the usual tail estimate hold on $|f|\le1/2$. Thus for any fixed truncation after degree $N$ the error at 2 is at most $2^{-(N+1)(\nu_2 f-\nu_2 m-1)}$, and at infinity is $O_{N,m}(|f|^{N+1})$.

The quotient $W/(M(\mathbf z)\mathcal B(f))$ is one of the finitely many algebraic $m$th roots of $\theta$ in the chosen completion. Fix it on an infinite subsequence. The monomial has logarithmic height $O(t)$. For any chosen constant $A>0$, taking $N$ sufficiently large and then fixed gives
$$
 \left|W-\sum_{i=1}^r c_i M_i(\mathbf z)\right|_v\le\exp(-At) . \tag{12}
$$
Here the $c_i$ are fixed algebraic numbers and each $M_i$ is a fixed Laurent monomial. The implied bound on the heights of the $M_i$ is $O_N(t)$. There is no bound independent of $N$ needed for these monomials.

### 3.2. Extracting a Laurent identity

The integer $W$ has $\log W\le C_1t$ for a fixed $C_1$ independent of $N$. Choose $A>C_1+1$ in (12). Use the rational vector $(W,M_1(\mathbf z),\ldots,M_r(\mathbf z))$, appending the monomial 1 if desired. At $v$ take the form in (12) and the last $r$ coordinate forms. At the other two places use all coordinate forms. These are independent lists. Each monomial is a unit outside $\{2,3,\infty\}$, so its full contribution cancels. The contribution of $W$ at the two places other than $v$ is at most $\exp(C_1t)$. Thus the product is at most $\exp(-t)$, whereas the projective height is at most $\exp(C_2 t)$ for a constant $C_2\ge1$ now allowed to depend on $N$. The subspace theorem applies with $\delta=1/C_2$.

Take a rational hyperplane containing infinitely many of the vectors. If the coefficient of $W$ is zero, solve its equation for one monomial and substitute in (12), decreasing $r$. The same argument works on the subsequence. If all monomials disappeared, the inequality $|W|_v\le\exp(-At)$ would be impossible since $W$ is a nonzero integer of size at most $\exp(C_1t)$. Hence after finitely many eliminations
$$
 W=R(\mathbf z),\qquad F(\mathbf z)-C R(\mathbf z)^m=0 \tag{13}
$$
on an infinite subsequence, with $R$ a fixed rational Laurent polynomial.

### 3.3. Isolating a direction in the zero lengths

Expand the second expression in (13) and collect like terms. At each point partition the terms into minimal vanishing subsums. Choose one partition on an infinite subsequence. In each part divide by one term and apply the nondegenerate unit equation theorem to the ratios of its monomials. They belong to a finite direct power of $\langle 2,3\rangle$. The case of two terms is immediate. Passing to a further subsequence makes every such ratio constant. If (13) was already a Laurent identity, no ratios need to be fixed.

For a monomial $\mathbf Z^u\mathbf R^v$, the order $\nu_2+\nu_3$ is precisely $\sum_i u_i\lfloor b_i/m\rfloor$. The contribution of all $R_i$ vanishes. The vectors of floors $\lfloor b/m\rfloor$ are unbounded since $t\le3B$. Choose a subsequence of strictly increasing coordinate sums, then two vectors ordered coordinatewise. This is Dickson's lemma, or one can successively extract a nondecreasing subsequence in each coordinate of $\mathbb N^k$. Write $r_i$ for the nonnegative coordinate differences, not all zero.

At the first of the two points substitute $Z_i\mapsto Z_i Z^{r_i}$ keeping **all** $R_i$ fixed. The ratios in every part stay constant because the difference of their orders $\nu_2+\nu_3$ between the two points was zero. Thus (13) becomes an identity of Laurent polynomials in $Z$. In the original parameters it replaces $W_i$ by $W_i Z^{mr_i}$ and keeps $U_i$ unchanged. In particular the left side $F$ can have no simple nonzero root in this direction, contradicting Section 1. The argument uses the full Laurent polynomial for $F$ in (6) even when a fixed end was used in $D$.

This proves Theorem 2 and the assertion for $q$ in Theorem 1. For $27x+16$ the only exceptional square paths are (3), by the [elementary calculation in Section 5 of the polynomial classification](polynomial-shifts.md). In brief, $\alpha=-16/27$ has positive order at 2, excluding I. In II we have $A_j=3$ and $a_1=2$, forcing $h=1,j=2,a_2=1$. Substitution gives $y_3=1$, $S_2=2S_1-2$, whence $k=2$ and $b_2=b_1-1$. With $r=b_1+1$ one obtains $27x+16=(2^r-1)^2$. Integrality forces $2^r\equiv5\bmod27$, or $r\equiv5\bmod18$. Conversely the affine word formula gives (3) and the claimed word for every such $r\ge5$. The last zero length is at least three, excluding an earlier visit. This proves Theorem 1.


## 4. The classification at a large final gap

We prove Theorem 3. The argument in this section concerns actual integer perfect powers, including all prime divisors of the value. Factor
$$
 J=c\prod_i J_i^{e_i}
$$
with $c\ne0$ integral and distinct primitive irreducible integer polynomials $J_i$ up to associates. Enlarge $S$ to contain the prime divisors of $c$ and all nonzero pairwise resultants. Each $J_i$ has simple roots in characteristic zero.

If $J(x)>0$ is an $m$th power, some $e_i$ is not divisible by $m$, since otherwise $c$ would also have to be a rational $m$th power, contrary to hypothesis. For such $i$, $[J_i(x)]_{\bar S}$ is an $(m/\gcd(m,e_i))$th power, since each prime outside $S$ divides at most one factor. By Theorem 2 at the final gap, all but finitely many of the paths in question therefore fall under test I or II for a linear $J_i$ with root $\alpha$.

### 4.1. Reducing the tests

We include the details to identify which progressions are effective. By (6), $\alpha_h-\alpha_j$ for $h<j$ has order $-A_j$ at 3, as does $x-\alpha_j$. In test II
$$
 \alpha=\alpha_h-\frac{(\alpha_h-\alpha_j)^2}{4(x-\alpha_j)}<\alpha_h,\qquad
 \nu_3\alpha=-A_j .
$$
Thus $v=-\nu_3\alpha$ equals $A_h$ in I and $A_j$ in II. The odd lengths up to this index are confined to a computable finite list. Also
$$
 2^{S_{h-1}}\le-3^{A_h}\alpha_h\le-3^{A_h}\alpha
$$
by the last summand in (6). This bounds all $b_i$ for $i<h$.

In test I the linear factor $J_i(x)$ equals its leading coefficient times $2^{S_h}y_{h+1}/3^{A_h}$. Its outside part being a perfect power implies the same for $y_{h+1}$ outside an enlarged fixed set. If $h<k$, the suffix from $y_{h+1}$ is a first visit with last zero length at least $\epsilon$ times its own shortcut time. Apply Theorem 2 to the suffix with polynomial $X$, which has no exceptions. There are only finitely many such suffixes. Their final zero lengths bound $t$ by $b_k\ge\epsilon t$, so there are only finitely many paths here.

In test II let $D=\alpha_h-\alpha>0$ and
$$
 E'=\sum_{l=h+1}^{j}2^{S_{l-1}-S_h}3^{A_j-A_l}(3^{a_l}-2^{a_l}).
$$
This is an odd positive integer independent of $b_h,b_j$. Since
$\alpha_h-\alpha_j=2^{S_h} E'/3^v$ and $x-\alpha_j=2^{S_j}y_{j+1}/3^v$, taking the order at 2 and substituting in (4) gives
$$
 R_0=\nu_2 D=2S_h-S_j-2,\qquad
 E'^2=3^v2^{-R_0}D\,y_{j+1}. \tag{14}
$$
The rational multiplier is in an effectively computable finite set. If $j<k$, the suffix start is a square outside a fixed set of primes. Applying Theorem 2 with polynomial $X$ again leaves only finitely many paths.

Infinite families can therefore come only from I with $h=k$ or II with $j=k$. In I every length except $b_k$ has been bounded effectively. In II, $y_{j+1}=1$ in (14) determines $E'$ if it exists. Its last summand bounds $2^{S_{k-1}-S_h}$, hence all $b_l$ with $h<l<k$. The first equation of (14) fixes $b_h-b_k$. Thus there are finitely many computable tables with $x=P(2^b)$ for $b=b_k$ and $P$ a fixed rational polynomial of degree one or two, by (6). The leading coefficient is positive.

The inequalities on the lengths, including $b_k\ge\epsilon t$, are linear conditions on $b$. Integrality of $x$ is eventually periodic by reduction of $2^b$ modulo a fixed denominator. Every positive integral $x>1$ so obtained gives the indicated path. Indeed the affine endpoint congruence modulo $2^t$ forces all input parities, successively reducing modulo 2 and dividing one step at a time. The last zero length is at least 3, so an earlier visit to 1, which would force a terminal $10$, is impossible.

### 4.2. Testing the perfect powers on each table

We need a one-variable consequence of Sections 2–3. For a nonconstant irreducible polynomial $F_0\in\mathbb Z[Z]$ with $F_0(0)\ne0$, there are only finitely many positive $b$ for which $F_0(2^b)\ne0$ and $[F_0(2^b)]_{\bar S}$ is a perfect power. Indeed take $t=b$ in Lemma 1 and $D$ equal to the leading term at $2^b$. The relative error is exponentially small and nonzero for all sufficiently large $b$, since the lower terms form a nonzero polynomial. Use (10), fix $b\bmod m$ and apply the real expansion and subspace argument of Section 3 in the single variable $Z=2^{\lfloor b/m\rfloor}$. The identity $F_0(2^{b\bmod m}Z^m)=C R(Z)^m$ on infinitely many $Z$ is impossible since the left side has a simple nonzero root.

Now factor
$$
 J(P(Z))=c'Z^a\prod_i L_i(Z)^{n_i}
$$
over the rationals with $c'\ne0$, $a\ge0$, and the $L_i$ distinct primitive nonconstant irreducible integer polynomials with $L_i(0)\ne0$. Include in $S$ all prime divisors of the numerator and denominator of $c'$ and of all pairwise resultants. For $b$ outside a finite set, an exponent $m$ giving a perfect power must divide every $n_i$, by the one-variable assertion and the same divisibility argument used at the start of Section 4.

When some $L_i$ is present, the remaining candidate exponents divide the fixed greatest common divisor of their multiplicities. For each such $m\ge2$, it is necessary and sufficient that $c'2^{ab}$ be an $m$th power in $\mathbb Q^\times$ and the total value be positive. This test is exact whenever $m$ divides all multiplicities and no factor vanishes. It is eventually periodic by the sign and the valuations at 2 and the fixed odd primes. A rational $m$th root of an integer is integral.

When there is no $L_i$, nonconstancy gives $a>0$. For positive sign, a nonzero valuation of $c'$ at an odd prime leaves only the finitely many candidate exponents dividing that valuation. If there are no such valuations the value is a pure power of 2 and every sufficiently large admissible $b$ works. Negative total sign is excluded. All inequalities and nonvanishing tests on these tables have effective cutoffs. Thus the infinite progressions themselves can be computed, although the finiteness arguments outside them give no bound for the last sporadic path. This proves Theorem 3.


## 5. A middle gap and a rational Padé argument

The references for the Padé polynomials below are [Corvaja and Zannier, *Annales de l'Institut Fourier* 63 (2013), Lemmas 2.4–2.5, pp. 725–727](https://www.numdam.org/item/AIF_2013__63_2_715_0.pdf#page=12). We give the argument for the varying rational arguments needed here. Degrees that are unequal allow the cost of the integer root to be balanced against the ordinary size of the numerator polynomial.

For $m\ge2$ and positive integers $r,s$ these lemmas give polynomials $P,Q$ of degrees $s,r$ with integer coefficients of absolute value at most $(2m)^{4(r+s)}$, satisfying
$$
 P(Z)-(1-Z)^{1/m}Q(Z)\in Z^{r+s+1}\mathbb Q[[Z]]. \tag{15}
$$
The next pair, of degrees $s+1,r+1$, has nonzero cross determinant with the first pair at every $Z\ne0$. This formulation multiplies each pair in the cited lemmas by its common denominator. For rational $z$ with $b=\nu_2 z>1+\nu_2 m$, let $\xi=(1-z)^{1/m}$ denote the binomial series in $\mathbb Q_2$. The coefficient bound on 2-adic denominators in Section 3.1 and (15) give
$$
 \nu_2(P(z)-\xi Q(z))\ge(r+s+1)(b-1-\nu_2 m). \tag{16}
$$
If $W$ is an odd integer with $\nu_2(W^m-(1-z))\ge n$ and $m$ odd, then $\nu_2(W-\xi)\ge n$ by factoring the difference of powers. For $m=2$ choose the sign of $W$ so $W\equiv\xi\bmod4$ and obtain $\nu_2(W-\xi)\ge n-1$. Thus if $s\ge r$, for one of the two consecutive degree pairs we have a **nonzero integer**
$$
 L=\operatorname{den}(z)^s(P(z)-W Q(z)),\qquad
 \nu_2 L\ge\min\{n-1,(r+s+1)(b-1-\nu_2 m)\}, \tag{17}
$$
where $r,s$ now denote the pair used. The denominator is odd. Its contribution to the ordinary size of $L$ must be included.

### 5.1. Proof of Theorem 4

Suppose an infinite sequence exists for one of the three conditions of Theorem 4. By Theorem 1 and $B\le t\le3B$ one must have $b_1,b_3=o(B)$ and $b_2=B-o(B)$. Write
$$
 F=1+c\,2^{b_1}y_2
 =1-c\,2^{b_1}(1-U_2)+c\,2^{b_1+b_2}U_2 y_3 .
 \tag{18}
$$
Use $c=1$ for $G$ in the first two cases and $c=12$ for $27x+16$ in the third, since $a_1=2$ there. We have $1<F\le 1+c\,2^B$. If $b_1$ stays bounded along a subsequence, then $a_2$ does also by (5). The nonzero odd rational $D=1-c\,2^{b_1}(1-U_2)$ is then in a finite set, and $\nu_2(F/D-1)\ge b_2$. Lemma 1 and Section 3 apply directly to this fixed $D$ for $G$, including when only its outside part is a square. For the third case test (4) is impossible at $k=3$. Thus we may assume $b_1\to\infty$.

For the second condition $G=3^e W_0^2$ with $W_0$ odd. Since $G\equiv1\bmod8$ when $b_1\ge3$, $e$ is even. Consequently in all cases $F=W^m$ for some integer $W$ and a prime $m$, possibly varying. Set
$$
 z=c\,2^{b_1}(1-U_2),\quad b=\nu_2 z=b_1+\nu_2 c,\quad
 n=b+b_2+a_2=B+o(B).
$$
The number $z$ is nonzero and
$$
 \log_2\operatorname{den}(z)\le\gamma a_2\le \lambda b+O(1),\quad
 |z|\le 2^{b+O(1)},\quad
 \nu_2(W^m-(1-z))=n . \tag{19}
$$

We need $\log(2m)=o(b)$. For odd $m$ apply the weighted estimate at 2 to $W^m/(1-z)$, first with base $(1-z)^{-1}$ and exponent 1, then $W$ with exponent $m$ of order zero at 2. Before choosing a sign we may take $W>0$. The first height is $O(b)$ by (19). With $H=\max(1,\log W)\ll B/m$ the second gives
$$
 n\ll b H\Psi(B/H)\ll b (B/m)\log(2m).
$$
The last inequality uses monotonicity of $H\Psi(B/H)$. Hence $m\ll b\log(2m)$, which implies $\log(2m)=O(\log(2b))$. The case $m=2$ needs no estimate.

Use (17) with initial degrees
$$
 r=\left\lfloor\frac{(1-1/m)B}{2b}\right\rfloor,\qquad
 s=\left\lfloor\frac{(1+1/m)B}{2b}\right\rfloor .
$$
These are positive for large $B$, since $b=o(B)$. The possible increase by 1 has no effect on the estimates below. We have $\nu_2 L\ge B-o(B)$. On the other hand, by (19), the coefficient bound in (15) and $\log_2|W|\le(B+O(1))/m$,
$$
 \begin{aligned}
 \log_2|L|
 &\le s(\lambda b+O(1))+\max(sb,rb+B/m)
                   +O((r+s)\log(2m)+\log(s+1))\\
 &\le \tfrac12(1+\lambda)(1+1/m) B+o(B)\\
 &\le \tfrac34(1+\lambda)B+o(B).
 \end{aligned}
$$
The last coefficient is less than 1. This contradicts $\nu_2 L\le\log_2|L|$. Theorem 4 follows.

### 5.2. Perfect powers of the start itself

A different rational argument gives a result at a large first gap for the unshifted start.

**Proposition 5.** Fix $k$, an integer $m_0\ge5$ and a real number $\tau>2/(m_0(2-\gamma))$, with $\gamma=\log_2 3$. There are only finitely many starts $x=W^m$ with $m\ge m_0$ and $a_1+b_1\ge\tau B$. For $k=1,2$ only finitely many starts are squares or powers of exponent at least 5, with no gap condition. For two runs the assertion leaves open cubes which are neither squares nor powers of exponent at least 5.

**Proof.** In any unbounded sequence of perfect-power starts we must have $a_1=o(B)$. Otherwise take $F=x$, $D=-1$ at 2 since $\nu_2(x+1)=a_1$. Lemma 1 and Section 3 apply with $J(X)=X$, which has no exceptions. Thus here $b_1$ is at least a positive multiple of $t$. If $a_1$ is bounded on a subsequence, Theorem 2 at $\alpha_1=U_1-1$ suffices. In particular this treats even exponents, since an odd square is 1 modulo 8 and forces $a_1=1$.

We are left with $m$ odd, $a_1\to\infty$. Take $z=(2/3)^{a_1}$, $b=a_1$ and $n=a_1+b_1$. By (1),
$$
 (-W)^m=1-z-z\,2^{b_1}y_2,\qquad
 \nu_2((-W)^m-(1-z))=n .
$$
As before $h(1-z)\ll b$ and $\log W\le B(\log 2)/m$. Applying the weighted estimate to $(-W)^m/(1-z)$ at 2 gives $m\ll_\tau b\log(2m)$ and $\log(2m)=o(b)$. Use (17) for the integer $-W$ with $r=s=\lfloor n/(2b)\rfloor$ initially. This gives $\nu_2 L\ge n-o(n)$. Since $0<z<1$ and $\operatorname{den}(z)=3^b$, the ordinary size satisfies
$$
 \log_2|L|\le s\gamma b+B/m+O((r+s)\log(2m)+\log(s+1))
 \le \left(\gamma/2+1/(\tau m_0)\right)n+o(n).
$$
The coefficient is less than 1, a contradiction.

For one run Theorem 2 applies directly. For two runs Theorem 2 excludes any unbounded subsequence with $b_2$ at least a positive multiple of $t$. Thus $b_1/B\to1$. For squares apply Theorem 2 at the fixed $a_1=1$. For exponents at least 5 choose $2/(5(2-\gamma))<\tau<1$, possible since $3^5<2^8$. This proves the assertion. $\square$
