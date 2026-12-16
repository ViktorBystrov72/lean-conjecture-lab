# All first visits from shrinking arcs of one real signal

16 December 2026 · [Fixed arc](arc-clock.md) · [Sampled arc](arc-samples.md) · [First-visit rounding](residue.md)

For a positive integer $x$ let $d(x)$ count odd inputs before the
first visit to 1 under $T(2v)=v$, $T(2v+1)=3v+2$. Give it value
$\infty$ on nonarrival. Write $t(x)$ for the number of applications
of $T$ and $D(x)=t(x)+d(x)$ for ordinary time. All three counts
are zero at 1.

We construct a **single computable continuous function** $f$ on the
circle. At scale $k$, only real readings of $2\Re(e^{i\varphi}f)$
on a regular grid are needed. Both the phase and the location of
the grid can be unknown and can change at every scale. Put
$T_*=\max(8,1+\lceil\log_2 k\rceil)$ for $k\ge3$. The readings use

* $O(T_*^5)$ points on an arc of length $O(2^{-k}T_*^3)$ in turns,
* absolute precision $2^{-k-O(T_*^2)}$ per point.

They determine, for every $x\le T_*$ at once, whether its first
visit uses at most $\lceil(\log_2 T_*)/2\rceil$ odd inputs and, if
so, both first times exactly. This gives a limit formula for every
$x$, with no parameter taken from its trajectory. The number of
readings does not include the cost of constructing the signal or
of processing the numbers. There is no finite test of nonarrival.

## 1. A universal series

Use $e(s)=\exp(2\pi i s)$ and the weights
$$
               w_j=2^{1-16^j},\qquad \lambda_j=w_{j+1}/w_j .
$$
These very small weights allow one fixed function to work at all
scales. For a series with absolutely summable coefficients and no
constant term define
$$
 U z^a={\bf1}_{a\equiv2\bmod3}z^{(2a-1)/3}
$$
with zero understood outside the indicated class. On a bounded
sequence of such series iterate the affine operation
$$
 P_j(z)\longmapsto
   (1-3\lambda_j/4)z+\tfrac12 P_j(z^2)
                          +\tfrac32\lambda_j (UP_{j+1})(z).       \tag{1}
$$
Start with all $P_j(z)=z$. The supremum of the coefficient
$\ell^1$ norms is a complete norm, and the Lipschitz constant is at
most $1/2+3\lambda_0/2<3/4$. Thus $L$ iterations have error at most
$4(3/4)^L$ from the fixed point $(F_j)$. Each fixed coordinate of
each iterate is a finite polynomial. Define $f(s)=F_0(e(s))$.
Neither the input integer nor any oracle is used in (1).

For $b_n=[z^n]F_0$ and $g(n)=nb_n$ we have
$$
 \begin{array}{ll}
 b_n=3^{d(n)}2^{-t(n)}w_{d(n)},\qquad
           w_{d(n)}/2<g(n)\le w_{d(n)} &\text{on arrival},\\
 b_n=g(n)=0 &\text{otherwise}.
 \end{array}                                                     \tag{2}
$$
Indeed the coefficients at 1 in (1) are all 1 at the fixed point.
This follows by substituting the coefficients at 2 and using
uniqueness for the resulting bounded recurrence at 1. At all
other indices the coefficient equations follow the forward map
with factor $1/2$ or $3\lambda_j/2$, incrementing $j$ on the odd
branch. Iteration gives (2) by telescoping the weights and using
[the strict residue bound](residue.md). An infinite path contributes
zero since every multiplier is at most $1/2$. In particular
$g(2^k x)=g(x)$ even for nonarrival. The construction modifies
[the ordinary-time generator](arc-clock.md#1-a-function-defined-without-any-starting-integer)
by using a separate price for each successive odd input.

## 2. The finite readout

Take integers $k\ge3$, $X\ge1$, $M\ge0$. Set
$$
 \begin{split}
 T_*&=\max(8,1+\lceil\log_2 k\rceil),&
       h&=2+2M+\lceil\log_2 X\rceil,& m&=16^M,\\
 p&=2^h,& q&=2^k,& Q&=pq,\\
 A&=2p4^M,& R&=m+MT_*+2h+12 .
 \end{split}                                                     \tag{3}
$$
For the full function assume
$$
                     (M+1)T_*+2h+12\le 8m .                      \tag{4}
$$
Section 5 gives a polynomial version without (4). Let $J$ be the
sum of $R$ independent differences of two uniform integers in
$[0,A)$. Expectations below are finite sums with known rational
weights. The instrument gives real readings
$$
 h_j=2\Re(e^{i\varphi} f(s_0+j/Q))+\epsilon_j,\qquad
          |\epsilon_j|\le 2^{-k-2h-m-12}
$$
at every integer $|j|\le R(A-1)+1$. For $1\le x\le X$ put $N=qx$
and compute
$$
 S_k(x)=\frac{N}{4\sin^2(\pi x/p)}\,
   \mathbb E\!\left[e(-xJ/p)(2h_J-h_{J-1}-h_{J+1})\right].        \tag{5}
$$

**Theorem.** The following bound is uniform in $s_0$ and $\varphi$.
$$
       \left|S_k(x)-e^{i\varphi}e(Ns_0)g(x)\right|
                                        \le w_M/64 .             \tag{6}
$$
Thus $|S_k(x)|$ determines the answer to the odd-budget question.
If $d\le M$, the value lies between $w_d/2-w_M/64$ and
$w_d+w_M/64$. Otherwise it is at most $w_{M+1}+w_M/64$. These
intervals are disjoint since $w_{j+1}/w_j\le2^{-15}$. One may
use $w_j/4$ as successive thresholds, taking the first $j\le M$
with $|S_k(x)|>w_j/4$. There is slack for a further absolute error
$w_M/64$ in evaluating (5). For the identified odd count the times
are
$$
       t=\lceil\log_2(x3^d)\rceil,\qquad D=t+d .                  \tag{7}
$$
All logarithms in (3), (7) and the budget choice are obtainable by
integer comparisons.

## 3. Isolation of the two signs

A frequency $a=\pm n$ of the real signal has multiplier $N D_n K_a$
in (5), where
$$
 D_n=\frac{|1-e(n/Q)|^2}{|1-e(x/p)|^2},\qquad
 K_a=\left|\frac1A\sum_{u=0}^{A-1}e(u(a-N)/Q)\right|^{2R}.
                                                                    \tag{8}
$$
This follows by performing the second difference and then averaging.
The series is absolutely convergent. At $a=N$ both factors equal 1,
giving the required main term by (2).

Suppose $d(n)\le M$ and $a\ne N$. We claim
$$
                   \|(a-N)/Q\|_{\mathbb R/\mathbb Z}\ge 1/A .
                                                                    \tag{9}
$$
Indeed the distance of $a$ to any $N+lQ$ is at least the distance
of $n$ to $q|x+lp|$. The latter multiple of $q$ is positive. If
the distance of the absolute values is nonzero, the
[signed off-center inequality](../../ConjectureLab/CollatzArcBound.lean)
says it is at least $q/(2\cdot4^M)=Q/A$. This inequality includes
arrivals before $k$ shortcuts. For completeness, such an arrival
requires $n\le q/2$. For a later arrival the signed residual $r$
has the same first $k$ parities as $n$ and stays nonzero, so
$q\le4^{d(n)}|r|$.

If $n=q|x+lp|$ with $l\ne0$, then $y=|x+lp|$ has the same odd
count as $n$. Its distance from $p|l|$ is exactly $x$. Applying the
same bound at scale $h$ gives $p\le2\cdot4^M x$, contrary to (3).
For $l=0$ only $a=-N$ remains and the actual distance to $N$ is
$2N$. This proves (9) for every translate and both signs. The finite
geometric sum in (8) now gives $K_a\le 2^{-2R}$, using
$|\sin\pi v|\ge2\|v\|_{\mathbb R/\mathbb Z}$.

## 4. A uniform mass bound for the second difference

For comparison put $\lambda=1/(2k)$ and
$c_n=3^{d(n)}2^{-t(n)}\lambda^{d(n)}$ on arrival, zero otherwise.
Then
$$
                        \sum_{n\ge1}N D_n c_n\le4p^2 .           \tag{10}
$$
On $2^j\le n<2^{j+1}$ the first visit cannot precede $j$.
If $u_j(n)$ is the count of odd inputs in $j$ steps, we have
$n c_n\le\lambda^{u_j(n)}$. The $j$-bit parity bijection gives the
sum bound $(1+\lambda)^j$ on this octave, as in
[the progression estimate](arc-samples.md#1-a-progression-bound).
Use $|1-e(x/p)|\ge4x/p$ to get
$$
 \frac{ND_n}{n}\le
   \begin{cases}3n/q & (n<q),\\ p^2q/(4n)&(n\ge q).\end{cases}
$$
For $j<k$ the total is at most $6\exp(1/2)<10$ by summing the
geometric bound on $2^{j+1}/q$. The remaining octaves give at most
$p^2\exp(1/2)/(4(1-5/8))<2p^2$ because
$(1+\lambda)/2\le5/8$. This proves (10) since $p\ge4$.

For $d\le M$ we have $b_n/c_n=w_d(2k)^d\le2^{MT_*}$ at successful
indices. Equations (9)–(10) give an error from these frequencies,
apart from $N$ and including both signs, of at most
$8p^2 2^{MT_*-2R}$. For $d>M$ the ratio is bounded by
$2^{1-16m+(M+1)T_*}$. Indeed the exponent $1-16^d+dT_*$
decreases from $M+1$ onwards by (4). Their total contribution is
at most $8p^2 2^{1-16m+(M+1)T_*}$ by (10) and $K_a\le1$.
The reading errors contribute at most
$q p^2 2^{-k-2h-m-12}/4$ by (5). These three bounds sum to
less than $2^{1-m}/64$ by (3)–(4), proving (6).

## 5. Computation without a guessed trajectory

For the stated asymptotic result take $X=T_*$ and
$M=\lceil(\log_2 T_*)/2\rceil$. Then
$T_*^2\le m<16T_*^2$, $h\le2+4M$, and (4) follows from
$M\le T_*$ and $T_*\ge8$. Thus $p=O(T_*^2)$, $A=O(T_*^3)$ and
$R=O(T_*^2)$. There are at most $2R(A-1)+3$ angles in an arc of
length at most $2(R(A-1)+1)/Q$. For each fixed $x$,
$$
 g(x)=\lim_{k\to\infty}|S_k(x)|,\qquad
 d(x)=\min\{j\ge0:g(x)>w_j/4\},\qquad \min\varnothing=\infty .    \tag{11}
$$
This limit together with (7) allows the value $\infty$.

There is another finite implementation for arbitrary $M,X,k$
in (3). Use the polynomial retaining precisely the first visits
with $d\le M$ and $t\le L=k+h$ in (2). The proof of (6) works
without (4) if $g(x)$ on the right is replaced by zero for $d(x)>M$.
Indeed (7) implies $t(qx)\le k+h$ for $d(x)\le M$. The bound on
the other retained frequencies is unchanged and the entire
high-count term is absent. This truncation is valid **for the
functional**. It need not approximate the full signal to the stated
pointwise precision.

To evaluate that polynomial one can start the recursion at
$P_{0,j}=z$, $P_{1,j}=z+z^2/2$ for $0\le j\le M$. At depth $l\ge2$
use (1) on the previous depth when $j<M$. At $j=M$ use only
$z+P_{l-1,M}(z^2)/2$. The fixed correction at 1 removes the return
along $1\to2\to1$. The coefficient recursion proves the stated
truncation at $P_{L,0}$. For evaluation at $z=e(s)$ one has
$$
             (UP)(e(s))=\frac{e(-s/3)}3
                   \sum_{a=0}^2 e(a/3)P(e((2s+a)/3)).
$$
After $i$ levels with $j$ odd branches the possible angles are
$(2^i s+a)/3^j$ with $a\bmod3^j$. Reusing identical evaluations
costs $O((L+1)3^M)$ complex arithmetic operations per angle.
This count excludes precision costs. It has exponential dependence
on the chosen budget. The [integer decoder](offset-graph.md)
is preferable for large examples.

The analytic estimates and the operation count here are paper
arguments. The construction requires no Diophantine conjecture and
no assumption that every positive orbit reaches 1.

## 6. Reproduction and scope of the checks

[ArcSigns](../../ConjectureLab/CollatzArcSigns.lean) proves the
integer form of (9) as `Arc.signed_gap` with arbitrary signed
frequency and arbitrary integer translate. It takes the hypothesis
$2\cdot4^M x<2^h$. The analytic operations in (1), (5) and (10)
are outside this formalization.

The [program](verify_microscopic_clock.py) evaluates (5) on the
polynomial of §5. It works in the monomial basis, so the large number
of grid indices need not be stored or visited. Both signs in (8)
are included. The instrument position and the phase are given in
units of $1/Q$ turns to generate the synthetic data. The threshold
test uses only the enclosure for $|S|$. The half-angle enclosures
from [Sampled arc](verify_arc_samples.py) bound the phase, $D_n$
and the base
$$
   \frac{1-\cos(2\pi A(a-N)/Q)}{A^2(1-\cos(2\pi(a-N)/Q))}
$$
of the $R$-th power in (8), with value 1 at a zero denominator.
Repeated squaring rounds both endpoints outwards. Taking integer
square roots of distance bounds to the resulting rectangle gives
the interval for the modulus. The very small weights make even
modest budgets expensive.

~~~sh
python3.13 -B verify_microscopic_clock.py 3 --limit 27 --budget 2 --scale 24 --center 1234567 --phase 3875
python3.13 -B -m unittest -v test_microscopic_clock test_arc_clock test_arc_samples
~~~

At these settings the polynomial has 1,269 terms. The functional
uses 40,107,423 grid indices with $Q=34\,359\,738\,368$. The same
parameters give ordinary times $0,7,5,9$ at $x=1,3,5,12$ and
exclude a visit within two odd inputs at 27. The
[tests](test_microscopic_clock.py) include the direct convolution
of actual real samples on small grids and compare the common-grid
answers on $[1,32]$ with direct iteration.
