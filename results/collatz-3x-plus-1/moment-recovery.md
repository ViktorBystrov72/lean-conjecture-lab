# Recovering the odd count from position sums that omit it

Write $T(2x)=x$ and $T(2x+1)=3x+2$. At the first visit of a positive
integer $x$ to 1 let $t$ count shortcuts and let $d$ count odd inputs.
The ordinary date is $D=t+d$. Consider the finite parity word
$$
 \epsilon_i=T^i x\bmod2\quad(0\le i<t),\qquad
 \epsilon_i=0\quad(i\ge t).
$$
Zero padding here stops the word at the first visit. In particular
$x=1$ has the zero word. Suppose the supplied information is
$$
 P_j=\sum_{i\ge0}\binom ij\epsilon_i,\qquad 1\le j\le r,
 \qquad\epsilon_0,\ldots,\epsilon_{p-1}
 \tag{1}
$$
with $p\ge1$. The omitted coordinate $P_0=d$ is the one we seek.
An upper bound $H$ on the largest nonzero index can be supplied or
inferred. For $r\ge1$ one always has the valid choice
$$
 H=\max\{i\ge0:\binom ir\le P_r\},
 \tag{2}
$$
since each nonzero position contributes its own binomial coefficient.
A smaller known upper bound can be used instead. The support bound can
be much smaller than $t$ when the final string of halvings is long.

## 1. Results and scope

* The first bit and $O(\sqrt H)$ moments suffice for exact recovery.
  With $1\le p\le H$, $O(\sqrt{H/p}\log(2p))$ moments suffice.
* If $p=\lfloor\delta(H+1)\rfloor$, $0<\delta<1$ fixed, the worst-case
  number of moments necessary and sufficient is
  $\Theta_\delta(\log(H+2))$. The lower bound applies to actual words
  up to a first visit to 1, including pairs of starts congruent modulo
  $2^p$, for each prescribed common prefix. Their clocks can be large
  compared with $H$.
* Once $d$ is known, the [terminal residue theorem](residue.md) of this
  project gives $D=\lceil\log_2(x6^d)\rceil$. The last step uses the
  full integer $x$.

These are statements about sufficient information and exact ambiguity.
We assume the position sums in (1) are correct. We give no method for
computing them from an arbitrary integer without obtaining trajectory
information, and no method for deciding whether a visit exists. The
lower bound concerns functions of (1) and $H$. It imposes no such
restriction on a function allowed to read all of $x$.

## 2. A polynomial certificate

If $p>H$, count the known bits. Otherwise let $R$ be a real polynomial
of degree at most $r$ with
$$
 R(0)=1,\qquad R(i)\ge0\ (p\le i\le H),\qquad
                       \sum_{i=p}^H R(i)<1 .
 \tag{3}
$$
Write $1-R(z)=\sum_{j=1}^r a_j\binom zj$. This expansion has no constant
term by the value at zero. Then
$$
 \boxed{\displaystyle
 d=\left\lceil\sum_{j=1}^r a_j P_j+
                      \sum_{i=0}^{p-1}R(i)\epsilon_i\right\rceil .}
 \tag{4}
$$
Indeed the argument of the ceiling differs from $d$ by
$-\sum_{i=p}^H R(i)\epsilon_i\in(-1,0]$. For a rational polynomial all
operations can be exact, with $a_j$ obtained by forward differences.

### A positive polynomial near one endpoint

Let $T_m(\cos\theta)=\cos(m\theta)$ denote the Chebyshev polynomial,
unrelated to the shortcut map. For integers $m\ge1$ put
$$
 Q_m(z)=\frac{1-T_m(1-2z/H)}{2m^2 z/H}.
$$
This is a polynomial of degree $m-1$ with removable value $Q_m(0)=1$,
as seen by substituting $z/H=\sin^2(\theta/2)$.
For $1\le i\le H$,
$$
 0\le Q_m(i)=
  \left(\frac{\sin(m\theta/2)}{m\sin(\theta/2)}\right)^2
 \le\frac{H}{m^2 i}.
$$
For $p=1$ take $R=Q_m^2$ with $m^4\ge2H^2$. Then
$\sum_{i=1}^H R(i)<2H^2/m^4\le1$, by bounding the sum of $i^{-2}$
after the first term by an integral. This gives degree $2m-2$.

For general $p$, let $m=\lceil\sqrt{2H/p}\rceil$ and
$s=2+\lceil\log_2 p\rceil$. The same integral comparison gives
$$
 \sum_{i=p}^H Q_m(i)^s
  \le \left(\frac H{m^2p}\right)^s
                    \left(1+\frac p{s-1}\right)<1 .
$$
Taking $R=Q_m^s$ proves the general upper bound.

### A stable formula for a long prefix

For a fixed positive fraction of the support the simpler choice
$R(i)=(1-i/(H+1))^r$ also works. In fact
$$
 r\ge\frac{H+1}{p}\log(4(H+1))
   \quad\Longrightarrow\quad
            0\le\sum_{i=p}^H R(i)\epsilon_i\le\tfrac14 .
$$
Use ordinary power sums $U_j=\sum_{i\ge0}(i/(H+1))^j\epsilon_i$,
$j\ge1$, which are triangular linear combinations of $P_1,\ldots,P_j$.
Then $d$ is the nearest integer to
$$
 \sum_{j=1}^r(-1)^{j+1}\binom rj U_j+
                   \sum_{i<p}R(i)\epsilon_i .
$$
It suffices to supply each $U_j$ to absolute error $2^{-r-3}$,
since the accumulated additional error is at most $1/8$.
For $p$ a fixed positive fraction and the least such $r$, these
approximations use $O_\delta((\log(H+2))^2)$ bits in total,
in addition to the prefix and the bound $H$.

### Recovering the entire word at the square-root bound

Knowing $P_0$ as well, one can compute the sum of any polynomial of
degree at most $r$ over the unknown positions after subtracting any
known prefix. At index $l$ use
$$
 \sum_{i=l}^H Q_m(i-l)^2\epsilon_i .
$$
Its integer part is exactly $\epsilon_l$, since the tail beyond $l$
contributes less than one. Thus the first bit and the indicated
$2m-2$ moments determine the whole zero-padded word. This observation
also follows from a bound on the order of vanishing at one of a
polynomial with coefficients in $\{-1,0,1\}$. The argument above
gives explicit rounding formulas.


## 3. A gap before the first adjustable coefficient

Fix $0<\delta<1$. We prove that for every integer $r\ge1$ and
$H\ge C_\delta^r$, with a sufficiently large $C_\delta$, there is
a polynomial $A$ satisfying
$$
 [z^i]A\in\{-1,0,1\},\qquad
 \operatorname{supp} A\subseteq[\lfloor\delta(H+1)\rfloor,H],
 \qquad A(z)\equiv1\pmod{(z-1)^{r+1}}.                 \tag{5}
$$
The positive and negative parts therefore give two binary words
with equal coordinates $P_1,\ldots,P_r$ and counts differing by one.
Their common initial zeroes may be changed to any shared prefix
of the indicated length. Both the location of the gap and the small
coefficient alphabet matter here.

Choose $n=\lceil c_\delta(r+1)\rceil$ with
$c_\delta/(c_\delta+1)>\delta$, and put
$\Delta=\lfloor(H+1)/(n+r+1)\rfloor$. Then
$n\Delta\ge\delta(H+1)$ on increasing $C_\delta$.
For every polynomial $f$ of degree at most $r$, Lagrange
interpolation gives
$$
 f(0)=\sum_{i=0}^r b_i f((n+i)\Delta),\qquad
 b_i=(-1)^i\binom{n+i-1}i\binom{n+r}{r-i}.
 \tag{6}
$$
Indeed these are the products of $(n+k)/(k-i)$ for
$0\le k\le r$, $k\ne i$. They are integers of absolute value
at most $C_0^r$ with $C_0$ depending only on $\delta$.
Apply (6) to $f(u)=\binom uj$ for $0\le j\le r$.
Thus $\sum_i b_i z^{(n+i)\Delta}$ is congruent to 1 at the required
order.

To reduce the coefficients to the three allowed values, put
$M=2^{r+1}$ and for $q\ge1$ use
$$
 B_q(z)=1-\prod_{k=0}^r(1-z^{q2^k}).
$$
Each $B_q$ is congruent to 1 modulo $(z-1)^{r+1}$, and its support
is $q,2q,\ldots,(M-1)q$, with coefficients $\pm1$ by uniqueness
of binary expansion. For $q=1+lM$ these supports are disjoint as
$l$ varies over nonnegative integers. Indeed $a q=a'q'$ with
$1\le a,a'<M$ gives $a=a'$ modulo $M$, hence equality and $q=q'$.
Replace $b_i$ by
$$
 \operatorname{sgn}(b_i)\sum_{l=0}^{|b_i|-1} B_{1+lM}(z).
$$
Its degree is at most $(1+C_0^r M)M<\Delta$ by increasing $C_\delta$.
The translated supports for distinct $i$ lie in disjoint blocks and
the last degree is at most $(n+r+1)\Delta-1\le H$. This proves (5).

## 4. Realization at a first arrival

Any binary word $w$ of length $h$ is the beginning of an actual
first-arrival word for which all later letters are zero.
Write $d=\sum w_i$ and
$$
 C_w=\sum_{i:w_i=1}2^i3^{\sum_{l>i}w_l}.
$$
By the [affine word identity](positions.md), if
$2^h y=3^d x+C_w$ for integers $x,y$, then $x$ has exactly the
specified first $h$ input parities and $T^h x=y$. Indeed reduction
modulo two gives the first parity, and peeling off its update gives
the shorter equation. The word determines a unique input residue
modulo $2^h$.

For $d\ge1$, $C_w$ is a unit modulo 3 by its last odd position.
The powers of 2 run through every unit modulo $3^d$.
For completeness $v_3(4^{3^j}-1)=j+1$ follows by induction since
cubing $1+3^s u$ with $s\ge1$ and $3\nmid u$ increases this valuation
by one. Factoring an exponent into its power of 3 and its unit part
then gives order $3^{d-1}$ for 4 modulo $3^d$. The parity of the
exponent of 2 is detected modulo 3, so 2 has order $2\cdot3^{d-1}$.

Take arbitrarily large $t>h$ with $2^t\equiv C_w\bmod 3^d$,
also allowed when $d=0$ with vacuous congruence. Then
$$
 x=(2^t-C_w)/3^d,\qquad T^h x=2^{t-h}.
$$
We can ensure $x>2^h$, so $T^i x\ge x/2^i>1$ for $i\le h$.
The remaining halvings give the first visit at $t$. Apply this to
both words of (5) with $h=H+1$. Their shared prefix gives the same
residue modulo $2^p$ and their moments are unaffected by the
additional halvings. This proves the lower bound in §1 by taking
$r$ proportional to $\log H$ with sufficiently small coefficient.

The construction pays for this direct realization in the length of
the final run of zeroes. A different construction in
[Pairs with equal position sums](moment-twins.md) uses a common
continuation after a meeting and treats comparable input, support
and clock lengths under a stated counting input.


## 5. Short prefixes and previous results on restricted polynomials

There is a standard lower bound complementary to §3. Take two different
binary words on $0,\ldots,N$ with equal sums of
$\binom ij$ for $0\le j\le r$, including the count. These exist if
$$
 2^{N+1}>\prod_{j=0}^r\left(1+\binom{N+1}{j+1}\right),
$$
by summing each binomial column and counting possible vectors.
In particular $r\le c\sqrt{N/\log(N+2)}$ works for sufficiently large
$N$ and a sufficiently small absolute $c>0$.
The difference polynomial vanishes to order at least $r+1$ at one.
Remove its initial monomial factor and adjust the sign to get
$B(0)=1$. Then $1-B(z^p)$ satisfies (5) with support in $[p,pN]$.
This gives another lower bound with $N=\lfloor H/p\rfloor$
when that ratio grows. Section 4 realizes the two resulting words at
actual first visits.

The general square-root scale and the polynomial test for a moment
obstruction belong to the literature on restricted coefficients.
See [Borwein, Erdélyi and Kós, *Littlewood-Type Problems on* $[0,1]$](https://doi.org/10.1112/S0024611599011831),
[Erdélyi's account](https://arxiv.org/abs/2409.09553), §3, and
[Krasikov, *Multiplicity of zeros and discrete orthogonal polynomials*](https://arxiv.org/abs/math/0204317),
Theorems 1–3. In particular the following sharper rounding degree for
$p=1$ follows directly from the kernel in the proof of Krasikov's
Theorem 3, (14).

Take $1\le s\le H$ and real orthonormal polynomials $g_0,\ldots,g_{s-1}$
of the indicated degrees for counting measure on $1,\ldots,H$.
For $J(i)=\sum_{j<s}g_j(0)g_j(i)$ the cited evaluation gives
$$
 J(0)=\frac{(H-s)!(H+s)!}{H!^2}-1 .
$$
If $J(0)>1$, use $R(i)=J(i)^2/J(0)^2$. Its sum on $1,\ldots,H$
is $1/J(0)<1$ by orthonormality. Its degree is at most $2s-2$.
The kernel is rational since the Gram matrix in the monomial basis
is an invertible integer matrix. One sufficient condition is
$s^2>(H+1/2)\log2$. Indeed the log of the factorial ratio is the
sum for $j=1,\ldots,s$ of
$\log((H+1/2+j-1/2)/(H+1/2-j+1/2))$, at least
$\sum_{j=1}^s 2(j-1/2)/(H+1/2)=s^2/(H+1/2)$.

The 2026 manuscripts of Jon McBee
[on unimodular coefficients](https://hexagonmath.org/2612.01722v1)
and [on sharp multiplicity](https://hexagonmath.org/2612.01732v1)
study complex phases and the disk constraint. In particular the latter
gives an asymptotic upper claim and a real absolute-sum test at the
constant $\pi/2$ in the square-root scale. We do not need those
unrefereed claims. Bounds on complex phases alone do not produce
an alphabet of three integers with a prescribed initial gap.

The argument of §3 combines integer extrapolation with disjoint
copies of the classical Prouhet–Thue–Morse product. The Collatz
application also uses the freedom to append a long terminal run
in §4. The comparisons here do not establish absolute priority.
