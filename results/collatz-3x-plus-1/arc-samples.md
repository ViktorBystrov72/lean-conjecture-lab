# Reading the Collatz function from finitely many samples of an arc

16 December 2026 · [Local integral](arc-clock.md) · [Lean bounds](../../ConjectureLab/CollatzArcProgression.lean) · [Implementation](verify_arc_samples.py)

Use $e(s)=\exp(2\pi i s)$ and the continuous periodic function
$f(s)=F(e(s))$ given by the contraction in [Arc clock (2)–(4)](arc-clock.md).
It can be approximated uniformly without specifying a starting integer.
Its Fourier coefficients are
$$
 b_n=2^{-D(n)}\quad(n\ge1),\qquad b_n=0\quad(n\le0)
$$
where $D$ is ordinary first-arrival time, $2^{-\infty}=0$ and $D(1)=0$.
Write $g(n)=nb_n$, $\nu=\log_4 6$ and $u_k(n)$ for the odd count
before shortcut date $k$. We use
$$
  b_{2^k n}=2^{-k}b_n,\qquad
  g(n)\le6^{-d}\ \text{at a first arrival with $d$ odd inputs},
  \qquad g(2^k x+r)\le (2|r|/2^k)^\nu\quad(r\ne0,\ 2^kx+r>0).
                                                               \tag{1}
$$
These follow from [Arc clock (9)–(11)](arc-clock.md) for $x\ge1$.

We give two sampling formulas. The first recovers the **entire**
function in the norm of absolutely summable Fourier coefficients.
The second reads one time from a finite sum of values on a grid, with
explicit constants. It also determines all first visits within any
given odd budget on a finite range of inputs from a common grid.
The sample counts and cost of producing the values can be large.
The problem of recognizing nonarrival in finite time remains open.

## 1. A progression bound

For every $k,b\ge0$ and $q=2^k$,
$$
 \boxed{\quad q\sum_{m\ge1} b_{qm+b}
              \ \le\ \frac{12}5\,6^{-u_k(b)} .\quad}           \tag{2}
$$
The $m=0$ term is excluded. In particular $\sum b_n\le12/5$.
On $2^j\le m<2^{j+1}$ the contribution is at most
$(7/12)^j 6^{-u_k(b)}$.

Indeed $n=qm+b\ge2^{k+j}$ so a first hit cannot precede $k+j$.
Bound $qb_n$ by $2^{-j}6^{-u_{k+j}(n)}$. The first $k$ parities
are fixed. Over the indicated range of $m$ the next $j$ parities
give each binary word once. To check this, stop at $k$ where the
state is $3^{u_k(b)}m+T^k b$. The multiplier is odd, and the
$j$-bit parity map is a bijection on residues modulo $2^j$.
The mean price of one more parity is $(1+1/6)/2=7/12$.
Summing the geometric series proves (2). [Lean](../../ConjectureLab/CollatzArcProgression.lean)
proves the finite and infinite inequalities by pairing the two
lifts at each bit.

## 2. Recovering the whole boundary function

Take any normalized smooth window $\psi$ on any nonempty open arc,
extended by zero on the rest of the circle. Put $a_r=\widehat\psi(-r)$
and for $q=2^k$ define
$$
 A_q(s)=\sum_{j=0}^{q-1}
      (\psi f)\left(\frac{s+j}{q}\right).
$$
This uses only values of $f$ in the arc. For
$\|h\|_{\mathrm A}=\sum_{m\in\mathbb Z}|\widehat h(m)|$ we have
$$
 \boxed{\quad
    \|A_q(\cdot)-A_q(1/2)-f\|_{\mathrm A}
         \ll_\psi q^{-\nu}. \quad}                             \tag{3}
$$
In particular this is uniform in the output angle. A $C^2$ window
with $|a_r|\ll(1+|r|)^{-4}$ suffices. With sup-norm error $\epsilon$
in the observed values there is an additional pointwise error
at most $2q\|\psi\|_\infty\epsilon$.

To prove (3), absolute convergence gives
$$
 \widehat A_q(m)=q\sum_{r\in\mathbb Z} a_r b_{qm+r}.
$$
The $r=0$ contribution is $b_m$. For $0<|r|\le q/2$ there are no
negative output frequencies. For $r>0$, (2) bounds the sum over
$m\ge1$ by $(12/5)6^{-u_k(r)}$. The positive residual trajectory
gives $2^k\le4^{u_k(r)}r$, hence this is at most
$(12/5)(r/q)^\nu$. For $r<0$, separate the term $m=1$, bounded
by $2(2|r|/q)^\nu$ by (1). Apply (2) with $b=q+r$ to all $m\ge2$.
The negative residual trajectory gives $2^k\le3^{u_k(q+r)}|r|$,
so the bound for this part is at most $(12/5)(|r|/q)^\nu$.
For $|r|>q/2$ even the sum over all $m$ is bounded by $(12/5)q$.
Thus the sum of the absolute errors at nonzero frequencies is at most
$$
  8q^{-\nu}\sum_r |r|^\nu |a_r|
       +\frac{12}5 q\sum_{|r|>q/2}|a_r| .                      \tag{4}
$$
The second term is $O_\psi(q^{-2})$. Finally
$f(s)+f(s+1/2)=f(2s)$ by (1), hence $f(1/2)=0$. Subtracting
$A_q(1/2)$ makes the constant coefficient of the error bounded
by the sum of the errors at nonzero frequencies. This proves (3)
without integrating an unknown constant. This identity uses the
Collatz coefficients. It does not describe analytic continuation
through the unit circle.

## 3. Direct finite sampling for one input

Let $q=2^k$, $p=2^\ell\ge2x$, $Q=pq\ge8$, $N=qx$ and $h=Q/8$.
Let $J=U_1+U_2-U_3-U_4$ for independent uniform integers $U_i$ in
$[0,h)$. Use the finite weighted sum
$$
                    S=N\,\mathbb E\big[f(J/Q)e(-NJ/Q)\big].     \tag{5}
$$
There are $4h-3$ distinct angles, all in $(-1/4,1/4)$. Each weight
is an integer divided by $h^4$. No random sampling is needed.
The same evaluations of $f$ work for every $1\le x\le p/2$.
For other arcs one can translate all sample points, still using
the actual angle in the phase factor. Use $h=Q/2^a$ with a fixed
larger $a$ for a shorter arc. The bounds below then hold with changed
constants and a two-sided absolute error for translated points.

**Theorem.** For the centered choice in (5), put
$j=\lfloor\log_4(2p/(3x))\rfloor\ge0$. Then
$$
 0\le S-g(x)\le
 \boxed{\ E=\frac{160}{6^{\lfloor k/2\rfloor}}+
       \frac{96x}{5p\,6^j}+\frac{12\cdot8^4}{5N^3}\ }.          \tag{6}
$$
All constants and powers on the right require only rational
arithmetic. In particular the three terms are
$O(q^{-\nu})$, $O((x/p)^{1+\nu})$, and $O((qx)^{-3})$.
Errors in the observed samples of magnitude at most $\epsilon$ add
at most $N\epsilon$ to the absolute error.

**Proof.** For the representative $-Q/2<r\le Q/2$ the Fourier
multiplier is
$$
 K_r=\left|\frac1h\sum_{v=0}^{h-1} e(rv/Q)\right|^4
     =\left(\frac{\sin(\pi r/8)}{h\sin(\pi r/Q)}\right)^4,\quad K_0=1 .
$$
Thus $S=N\sum_{n\ge1} b_n K_{n-N\bmod Q}$, with all summands
nonnegative. The central term is $g(x)$. The following estimates
use the centered representatives.
$$
 K_r\le\min(1,(4/|r|)^4)\quad(r\ne0),\qquad
 \sum_r K_r\le 8,\qquad \sum_r r^2 K_r\le64,\qquad
 \sum_r |r|^\nu K_r\le32.                                     \tag{7}
$$
The first uses $|\sin(\pi r/Q)|\ge2|r|/Q$. For the second bound,
apply finite Parseval to the law of $U_1+U_2$. This triangle has
maximum $1/h$ and sum 1. Its circular first difference has squared
norm $2/h^3$, including $h=1$. Consequently
$\sum_r |1-e(r/Q)|^2 K_r=2Q/h^3$. The lower bound
$|1-e(r/Q)|\ge4|r|/Q$ gives the third estimate. Use $\nu<4/3$ and
Hölder with exponents $3,3/2$ for the last one.

* For $|r|>N/2$, use $K_r\le(8/N)^4$ and $\sum b_n\le12/5$.
  This gives the last term of (6).
* For $|r|\le N/2$, the residue $R=N+r$ lies in $[N/2,3Q/4]$.
  If $r\ne0$, the first representative contributes
  $N b_R\le 2(2|r|/q)^\nu$ before multiplication by $K_r$.
  Since $2^{1+\nu}=2\sqrt6<5$, (7) gives the first term of (6).
* At each of these residues, including $r=0$, all remaining
  representatives $R+mQ$ with $m\ge1$ contribute at most
  $(12/5)(x/p)6^{-u_{k+\ell}(R)}$ by (2). Positivity gives
  $Q\le4^{u_{k+\ell}(R)} R$, so $u_{k+\ell}(R)\ge j$.
  Sum with (7) to obtain the middle term.

For a translated window each term acquires a phase of modulus one
and the central term is unchanged. This proves the asserted variant.

## 4. A finite budget and a rational check

Write $S_L$ for (5) with the [inverse polynomial (14)](arc-clock.md)
of depth $L$. Retain only the first visits through $L$ shortcuts.
The missing central term, if any, is at most $N2^{-L-1}$. All other
terms in the retained sum are nonnegative and their full total is
at most $E$. Given $a\le S_L\le b$ we therefore have
$$
        \max(0,a-E)\le g(x)\le\min(1,\max(b,N2^{-L-1})).          \tag{8}
$$
The bounds do not require $N$ to appear in that polynomial.

Given $X\ge1,M\ge0$, the following is one sufficient choice for
**all** inputs $1\le x\le X$ simultaneously.
$$
 \begin{split}
 q&=4^{M+6},\qquad
 p=2^{\lceil\log_2 X\rceil+\lceil M\log_2(6)/(1+\nu)\rceil+10},\\
 L&=\lceil\log_2(qX6^M)\rceil+6 .
 \end{split}                                                   \tag{9}
$$
Take $b-a\le 6^{-M}/64$. Then (8) has width less than $6^{-M}/8$.
Indeed $6^{-j}\le6(3x/(2p))^\nu$, so the second term in (6) is
at most $231(x/p)^{1+\nu}$. The other two terms and the polynomial
tail satisfy the claim directly. One may round the exponents further
upwards using integer comparisons. For example $p\ge2^{2M+10}X$
also suffices.

A first visit with $d\le M$ gives $g(x)>6^{-M}/2$ by
[strict rounding](residue.md). Otherwise $g(x)\le6^{-M}/6$.
This gap determines membership in the budget. In the first case
there is exactly one possible $x/2^D$ in the interval among these
larger values, since consecutive candidates differ by a factor of
two. The [clock formula](delay.md) then determines both counts.
The cost of (9) is exponential in $M$, even ignoring the preparation
of the samples. The [integer test](offset-graph.md) is more economical.
For an unbounded search one can increase $M$ and reuse the universal
inverse tree. No finite $M$ is guaranteed to suffice at every input.

The [program](verify_arc_samples.py) computes the sample functional
in the monomial basis. This avoids forming the long grid explicitly.
For a nonzero residue use
$$
          K_r=\left(\frac{1-\cos(2\pi r/8)}
                   {h^2(1-\cos(2\pi r/Q))}\right)^2 .
$$
The cosines at dyadic angles can be enclosed using the half-angle
identity with the sign determined by the quadrant. Integer square
roots round both bounds outwards. The interval arithmetic includes
rounding the weighted sum. For fixed finite parameters refinement
converges, since the nonzero denominators are bounded away from
zero on the finite set being used. The [tests](test_arc_samples.py)
also evaluate (5) directly in complex arithmetic on small grids.

~~~sh
python3.13 -B verify_arc_samples.py 3 --scale 12 --period 2048 --depth 25
python3.13 -B verify_arc_samples.py 27
python3.13 -B -m unittest -v test_arc_samples test_arc_clock
~~~

The default parameters represent 4,194,301 sample angles by 3,573
monomials. The interval at $x=3$ is approximately
$[0.01998644,0.02343751]$ with the displayed endpoints rounded for
readability. It gives $D=7$. The same polynomial gives $D=0,5,9$
for $x=1,5,12$ respectively. At 27 it gives $[0,27/16384]$, which
is inconclusive. These parameters are smaller than the sufficient
choices (9) for the longer clocks.

## 5. A refinement from logarithmic forms

There is a link between arc recovery and the number of runs in
sparse-input trajectories. It improves (3) beyond the elementary
power estimate. This section uses the paper argument
[Sparse input runs (6)](sparse-input-runs.md) with $S=\{3\}$,
including the logarithmic bounds of Yu and Matveev. No conjectural
height inequality is needed. For every fixed $c<\tfrac32\ln 6$,
as $k\to\infty$,
$$
   \|A_q(\cdot)-A_q(1/2)-f\|_{\mathrm A}
    \ll_{\psi,c} q^{-\nu}
        \exp\!\left(-c\,\frac{\ln k}{\ln\ln k}\right).          \tag{10}
$$

To see this, revisit the proof of (4). The range $|r|>k$ already
saves a power of $k$, using the fourth-power decay, and negative
$r$ with $|r|\le k$ give an exponential saving in $k$ by
$2^k\le3^{u_k(q+r)} |r|$. Here the separated term at $m=1$ has
first date at least $k$ if successful, since $q+r>q/2$.
For positive $r\le k$ the part with $m\ge k$ saves a power of
$k$ by the dyadic shell estimate of §1. If
$a=u_k(r)>k/2+\log_2 k$, use $6^{-a}$ directly in (2).

It remains to treat $1\le r,m\le k$ with
$(k-\log_2 k)/2\le a\le k/2+\log_2 k$. After $k$ steps from
$qm+r$ the state has the form
$$
                 y=3^a m+z,\qquad 1\le z=T^k r\le k^3.
$$
Indeed $2^k z\le4^a r$. We have $3\nmid z$ since $a>0$ for
large $k$. To use a theorem for **odd** inputs, take $e\in\{0,1\}$
such that $2^e y\equiv2\bmod3$ and put $v=(2^{e+1}y-1)/3$.
Then $v$ is odd, reaches $y$ in $e+1$ shortcuts with just one odd
input, and
$$
                   v+1=3^{a-1}m2^{e+1}+(2^{e+1}z+2)/3.
$$
In the cited theorem there is one incoming term, and the height
parameter $W=O(\log k)$ including the additive error. A successful
$v$ needs $t'\ge\log_2 v\gg k$ shortcuts to reach 1. If the number
of odd runs up to its first visit is $b$, the theorem gives
$t'/W\le[C(1+\ln(t'/W))]^{\lceil2b/3\rceil}$ for large $k$.
Taking logarithms and using that $u/\ln(C(1+u))$ eventually
increases gives
$$
                 b\ge(3/2-o(1))\ln k/\ln\ln k .
$$
The odd count from $y$ is at least $b-1$. Thus
$q b_{qm+r}=2^{-a}b_y\le6^{-a}6^{1-b}/m$.
Nonarrival contributes zero. Sum the harmonic factor $1/m$ up
to $k$, absorb $O(\ln k)$ into the slack in $c$, and sum over
$r$ with the same finite moment as in (4). This proves (10).

Only the progression estimates in §1 and the arithmetic bounds cited
from Arc clock are checked in Lean here. The sampling, norm and
logarithmic-form arguments are mathematical proofs on paper.

[Microscopic arcs](microscopic-clock.md) gives a different fixed
function whose real projection on much shorter grids suffices even
with an unknown common phase. The weights there decay much faster
in the odd count.
