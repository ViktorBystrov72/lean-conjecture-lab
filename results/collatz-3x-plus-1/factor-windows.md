# Products of primes in short intervals with a small exceptional set

This is an auxiliary estimate for [Arithmetic at the common
clock](arithmetic-clocks.md). It contains no Collatz assumptions. The
proof follows the short Dirichlet polynomial method of
[J. Teräväinen](https://doi.org/10.1017/S0305004116000232) and
[K. Matomäki and J. Teräväinen](https://doi.org/10.1090/tran/8869).
Their work addresses much shorter intervals. We can use a longer
interval here to obtain any prescribed logarithmic saving in the
exceptional set. We give the details because a qualitative almost-all
statement would be insufficient for the application.

## 1. Statement

Let $r\ge1$ be a fixed integer and $0<\alpha<\beta<\gamma<1$.
Write $l=\log X$ and
$$
 P_-=\exp(l^\alpha),\qquad P_+=\exp(l^\beta),\qquad
 H=\lfloor\exp(l^\gamma)\rfloor,\qquad
 S=\sum_{P_-<p\le P_+}\frac1p .
$$
Letters $p,q$ used for prime factors denote primes. Let $\mathcal E$
consist of the products $p_1\cdots p_r q$ of distinct primes with
$P_-<p_i\le P_+$ and $q>P_+$. For every fixed $\epsilon>0$ and
$B>0$, all but $O_{\epsilon,B}(X l^{-B})$ integers
$x\in[X/2, X]$ satisfy
$$
 \left|\frac{\#(\mathcal E\cap(x,x+H])}{H S^r/(r!\log X)}-1\right|
 \le\epsilon .
 \tag{1}
$$
The implied constant may also depend on the fixed $r,\alpha,\beta,\gamma$.
By the prime number theorem and partial summation,
$S=(\beta-\alpha)\log\log X+o(1)$. No prime-power or repeated-prime
weight appears in (1).

We use the classical prime number theorem with error
$O(v\exp(-c\sqrt{\log v}))$ for $\sum_{m\le v}\Lambda(m)-v$,
the mean value theorem for Dirichlet polynomials, the Halász–Montgomery
inequality, and a standard consequence of the Vinogradov–Korobov
zero-free region for a dyadic Möbius sum. The needed forms are stated
below. See [Iwaniec and Kowalski, *Analytic Number Theory*, Chapters
9–10](https://doi.org/10.1090/coll/053) and
[Teräväinen, arXiv v2, Lemmas 3, 5, 8](https://arxiv.org/abs/1510.06005v2).
For exponential sums we use the classical second derivative test and
van der Corput differencing, as in
[Graham and Kolesnik](https://doi.org/10.1017/CBO9780511661976).

## 2. Sparse samples of a long polynomial

Let $Y=X^{1-o(1)}\le X$, $w$ a fixed smooth function compactly
supported in $(0,4]$, and define
$$
 Q(t)=\sum_m \Lambda(m)w(m/Y)m^{-1-it}.
$$
We first show that if
$$
 T_0=\exp(2 l^{1/3})\le T\le X
$$
and $\mathcal T\subset[T,2T]$ has spacings at least 1 and cardinality
$T^{o(1)}$, then for every fixed $B>0$
$$
 \sum_{t\in\mathcal T}|Q(t)|^2\ll_B l^{-B}.
 \tag{2}
$$
The estimates are uniform when the two $o(1)$ bounds are uniform.
The powers of $\log X$ lost in decompositions can be absorbed
by proving (2) with arbitrarily large $B$.

**Decomposition.** Use the following order-three form of Heath-Brown's
identity. Let $M=2^j-1$ be the smallest such number at least
$(4X)^{1/3}$, and put $a(m)=\mu(m)\mathbf1_{m\le M}$.
With Dirichlet convolution $*$ and $\mathbf1(m)=1$, for $m\le4X$
we have
$$
 \Lambda=3a*\log-3a*a*\mathbf1*\log
              +a*a*a*\mathbf1*\mathbf1*\log .
 \tag{3}
$$
In fact $\delta_1-a*\mathbf1$ is supported above $M$, its third
convolution power vanishes up to $4X$, and
$\mathbf1*\Lambda=\log$. Expand the cube and convolve with $\Lambda$.

Split every variable dyadically into $N_i\le m_i<2N_i$ with $N_i$
a power of two. The cutoff at $M$ introduces no partial dyadic range.
There are $O(l^6)$ boxes with at most six variables and
$\prod_i N_i\asymp_w Y$ that contribute. For each box separate
$w(m_1\cdots m_j/Y)$ by Fourier inversion of $v\mapsto w(e^v)$.
This gives an integral of products of factors
$$
 D_i(t')=\sum_{N_i\le m<2N_i} g_i(m)m^{-1-it'},\qquad
 g_i=\mu,\ \mathbf1\ \text{or }\log,
$$
at $t'=t-\xi$, against a weight of modulus bounded by a fixed
rapidly decreasing function of $\xi$. The contribution from
$|\xi|>T/2$ is $O_C(l^6 T^{-C})$ per box and point for every $C$.
On the remaining range $t'\in[T/2,5T/2]$ and the spacings are unchanged.
By the triangle inequality in $\ell^2(\mathcal T)$ it suffices
to estimate these products uniformly for each such shift.

**Pointwise bounds.** For $N_i\ge X^{1/200}$,
$$
 |D_i(t')|\ll_C l^{-C}\qquad(C>0).
 \tag{4}
$$
For the Möbius function use Teräväinen's Lemma 8 at one variable.
It gives $O(\exp(-(\log N_i)^{1/10}))$ when
$\exp((\log N_i)^{1/3})\le |t'|\le N_i^{A\log\log N_i}$ for fixed
$A>0$. These inequalities hold here for all large $X$, since
$N_i\le4X$, $N_i\ge X^{1/200}$, $|t'|\ge T_0/2$, and
$|t'|\le 3X$.

For $\mathbf1$ and $\log$ we record the elementary estimates,
also obtaining an extra bound when $N_i$ is large. Write $N=N_i$.
For the phase $f(v)=-t'\log v/(2\pi)$, the second derivative
test on any subinterval of $[N,2N]$, divided by $N$, gives
$$
 \ll \sqrt T/N+1/\sqrt T.
$$
This suffices for (4) when $T\le N^{3/2}$. For
$N^{1/2}\le T\le N^{201}$ the normalized sum has a power saving in
$N$. One way to see this is to use phases with successive derivatives
of orders $j\ge2$ of magnitude comparable to $T/N^j$, through
sufficiently many fixed orders. If $T>N^{3/2}$, difference with
$1\le h\le\lfloor N^{1/4}\rfloor$. The differenced phase has the
same property, with one fewer derivative and new size $hT/N$.
Indeed each next derivative has constant sign and can be integrated
over an interval of length $h$. The new size is above $N^{1/2}$
and the upper exponent has dropped by at least $3/4$. The van der
Corput inequality bounds the square of the normalized sum by
$O(N^{-1/4})$ plus a constant times the average of the absolute
normalized differenced sums. Iterating a bounded number of times
reduces to the second derivative bound. This works on all subintervals
by extending the summands by zero. Partial summation for $1/m$
or $(\log m)/m$ costs at most $O(l)$ on the normalized bound. This
proves (4) for these functions as well.

For $N\ge X^{2/5}$ we need a saving in $T$. Here $g_i\ne\mu$
because of the cutoff at $M$. Difference once with
$1\le h\le J=\lfloor N/T^{1/3}\rfloor$. The second derivative for
the difference has size comparable to $hT/N^3$. Hence the square
of the normalized unweighted sum is
$$
 \ll J^{-1}+(JT/N^3)^{1/2}+(N/(JT))^{1/2}
 \ll T^{1/3}/N+T^{-1/3}.
$$
Partial summation gives
$$
 |D_i(t')|\ll l(T^{1/6}N^{-1/2}+T^{-1/6})\ll l T^{-1/30}
 \tag{5}
$$
because $T\le X$. Thus every product with a factor of this length
satisfies (2) by the cardinality bound and the trivial bound
$O(l)$ on other factors.

**The remaining products.** All lengths are now below $X^{2/5}$.
Accumulate factors until their length product $N$ first reaches
$X^{11/20}$. Then $X^{11/20}\le N<X^{19/20}$. Since the total length
product is $X^{1-o(1)}$, the remaining factors have product at least
$X^{1/25}$ for large $X$. One of them has length at least $X^{1/200}$.
Use (4) on this factor and trivial bounds on the other remaining
factors.

For the accumulated product write $A(t')=\sum_{N\le m<64N} a_m m^{-it'}$.
We have $|a_m|\le l^{O(1)}d_6(m)/m$, where $d_j$ is the $j$-fold
divisor function. Thus $\sum |a_m|^2\ll l^{O(1)}/N$.
For instance $d_6(m)^2\le d_{36}(m)$ follows by matching the row
and column sums of a nonnegative integer $6$ by $6$ matrix at each
prime power, and $\sum_{m\le z}d_{36}(m)\ll z(1+\log z)^{35}$
by summing reciprocals of the first 35 factors. By the
Halász–Montgomery inequality on the shifted set, applied on
boundedly many dyadic intervals,
$$
 \sum_{t\in\mathcal T}|A(t-\xi)|^2
 \ll (N+|\mathcal T|\sqrt T)\log(3T)\sum_m|a_m|^2
 \ll l^{O(1)}.
$$
This saves every desired power on multiplication by (4).
Integrating in $\xi$ and summing the boxes proves (2).

## 3. The mean square after including a short prime factor

Split $(P_-,P_+]$ into dyadic intervals, allowing clipped endpoints.
Fix one box of $r$ such intervals, writing $\mathcal P_i$ for its
prime sets in $[P_i,2P_i)$, and put
$$
 Y=\frac{X}{P_1\cdots P_r},\qquad
 D_i(t)=\sum_{p\in\mathcal P_i}p^{-1-it},\qquad
 D(t)=\prod_{i=1}^r D_i(t).
$$
Here $Y=X^{1-o(1)}$, $P_i\ge P_-/2$, $P_i\le P_+$, and each
$D_i(t)=O(1)$. Take $0\le w\le1$ as in §2 with $w=1$ on
$[2^{-r-2},3]$. Put
$$
 Q_0(t)=\int_0^\infty w(v/Y)v^{-1-it}\,dv.
$$
For a fixed smooth compactly supported function $\varphi$ let
$\widehat\varphi(t)=\int\varphi(v)e^{-itv}\,dv$. For
$\delta\asymp H/X$ and every $B>0$ we have
$$
 \int_{\mathbb R}|\widehat\varphi(-\delta t)|^2
 |D(t)|^2|Q(t)-Q_0(t)|^2\,dt \ll_{\varphi,B} l^{-B}.
 \tag{6}
$$

For $|t|\le T_0$, the prime number theorem and partial summation
give $Q(t)-Q_0(t)\ll(1+|t|)\exp(-c\sqrt l)$, sufficient here.
Above $T_0$, $|Q_0(t)|=O_C(|t|^{-C})$ for each $C$ by integration
by parts in the logarithmic variable. By conjugation it suffices to
bound the contribution of $Q$ for positive $t$.
Write $T_1=X/\sqrt H$. The mean value theorem gives
$$
 \int_0^{2T}|Q(t)|^2dt\ll l^2(1+T/Y).
 \tag{7}
$$
For $T\ge T_1$ use the decay of $\widehat\varphi$ and sum over
dyadic ranges. This is sufficient since $\delta T_1\asymp\sqrt H$
and $T_1/Y\le P_+^r/\sqrt H=o(1)$.

On $[T_0,T_1]$ take $E>B+10$. Where $|D_1(t)|\le l^{-E}$ use
(7) with $T=T_1$. For the remaining set on a dyadic interval
$[T,2T]$, every 1-separated subset has size $T^{o(1)}$, uniformly.
Here is the moment argument. Let $P=P_1$ and
$j=\lceil\log T/\log P\rceil$. The coefficients of $D_1(t)^j$
as a polynomial in $m^{-it}$ supported up to $N=(2P)^j$ have
sum of squares at most
$$
 j!\left(\sum_{p\in\mathcal P_1}p^{-2}\right)^j
 \le j!(2/P)^j
$$
by unique factorization. For a Dirichlet polynomial
$F(t)=\sum_{m\le N} a_m m^{-it}$ and a 1-separated set in $[T,2T]$,
$$
 \sum |F(t)|^2\ll(1+\log N)(T+N)\sum_m|a_m|^2.
$$
Indeed bound each sample by the mean of $|F|^2$ on the centered
unit interval plus the integral of $2|F F'|$ there, then apply
Cauchy–Schwarz and the mean value theorem to both polynomials.
Since $P^j\ge T$, the cardinality in question is at most
$$
 O((1+\log N)4^j j!\, l^{2Ej})=T^{o(1)}.
$$
For this last estimate use $j\le1+\log T/\log P$,
$\log P\gg l^\alpha$, $\log T\ge 2 l^{1/3}$ and $\log N=O(l)$.

In each unit interval meeting the remaining set, take a point in
its closure maximizing $|Q|$ subject to $|D_1|\ge l^{-E}$. Split
these points into two 1-separated sets using alternate intervals.
The integral of $|Q|^2$ on the remaining set is bounded by the two
sums in (2). Apply (2) with arbitrarily large exponent before
summing over $O(l)$ dyadic ranges. This proves (6). This step is
where at least one short prime factor is needed.

## 4. Returning to intervals

Put $p_*=p_1\cdots p_r$. For a fixed box the function of $u=\log x$
$$
 \frac1\delta\sum_{p_i\in\mathcal P_i}\frac1{p_*}
       \sum_m\frac{\Lambda(m)w(m/Y)}m
       \varphi\left(\frac{\log(p_*m)-u}{\delta}\right)
$$
has Fourier transform $\widehat\varphi(-\delta t)D(t)Q(t)$.
Replacing the inner sum by integration with $\Lambda(m)$ replaced
by 1 gives the same formula with $Q_0$. Therefore the difference
has squared $L^2(du)$ norm $O_B(l^{-B})$ by (6) and Plancherel.
For $X/2\le x\le X$ the weight $w$ is identically one in the
support of the kernel for large $X$. Indeed $m/Y$ is between
$2^{-r-2}$ and 3 there, also for real $m$. The integral main term
is thus $(\prod_i\sum_{p\in\mathcal P_i}1/p)\int\varphi$ by the
logarithmic substitution.

Sum over all $O_r(l^r)$ boxes and divide by $r!$. By taking $B$
larger first, the squared mean error on $[X/2,X]$ in measure
$dx/X$ remains smaller than every fixed inverse power of $l$.
The main term is $S^r\int\varphi/r!$.

Repeated primes among the $p_i$ and higher powers in $\Lambda(m)$
can be removed with the same strength in **mean absolute error**.
For repeated $p_i$ the reciprocal weight of the tuples is at most
$\binom r2 S^{r-2}\sum_{p>P_-}p^{-2}$ if $r\ge2$. After integration
in $du$, each kernel has bounded absolute integral, and the sum over
$m\asymp X/p_*$ of $\Lambda(m)/m$ is bounded. This gives a negligible
error. For $m$ a higher prime power, $m\asymp X/p_*\ge X^{1-o(1)}$
on the contributing range. The elementary count
$O(\sqrt X\log X)$ up to $3X$ gives a total reciprocal-weight error
$O(X^{-1/2+o(1)})$ after summation over tuples. A prime $m$ in
this range exceeds $P_+$, so in the remaining sum each product is
represented by exactly $r!$ ordered tuples.

For fixed nonnegative $\varphi$ with positive integral the estimate
now gives, outside a real exceptional set of measure $O_B(Xl^{-B})$,
$$
 \sum_{n\in\mathcal E}\varphi\left(\frac{\log(n/x)}\delta\right)
 =
 (1+o(1))\frac{x\delta}{\log X}\,\frac{S^r}{r!}\int\varphi .
 \tag{8}
$$
Indeed one may discard points where the absolute error in the
normalized weighted formula exceeds $l^{-1}$, using the preceding
bounds with larger exponents. Every surviving summand has weight
$\log m/n=(1+o(1))(\log X)/x$ uniformly on the kernel support.

Finally fix $0<\eta<1/10$. Partition $[X/2,X]$ into a bounded
number, depending on $\eta$, of intervals $[y,(1+\eta)y]$ with
the last one truncated. On such an interval put $\delta=H/y$.
Then $\log(1+H/x)/\delta\in[1-2\eta,1]$ for large $X$. Take smooth
nonnegative minorant and majorant functions of the variable
$\log(n/x)/\delta$ bounding all the indicators of $(0,b]$,
$1-2\eta\le b\le1$, with integrals $1+O(\eta)$. Apply (8) to both.
Since $x\delta/H\in[1,1+\eta]$, the relative error is $O(\eta)+o(1)$.
Choose $\eta$ small enough in terms of $\epsilon$. The count in
$(x,x+H]$ is constant between successive integers because $H$ is
integral. Apart from at most two boundary cells, every bad integer
accounts for a whole unit of exceptional measure. This proves (1).

The argument uses no Riemann hypothesis. It gives no estimate of this
type for prime starts alone, which correspond to $r=0$.
