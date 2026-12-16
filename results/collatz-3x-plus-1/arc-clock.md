# Reading every first Collatz time on an arbitrary arc

16 December 2026 · [Arithmetic proof](../../ConjectureLab/CollatzArcBound.lean) · [Complex series estimate](../../ConjectureLab/CollatzArcRecovery.lean)

Let $D(x)$ be the first number of ordinary Collatz steps to 1, with
$D(1)=0$ and $2^{-\infty}=0$. We construct **one continuous function**
$F$ on the circle independently of $x$. Its values on any open arc
determine all the numbers
$$
                          g(x)=x\,2^{-D(x)}.                    \tag{1}
$$
The formula is local, linear in the values of $F$ and has an explicit
error uniform in the input. No guess of an odd count is required.
There is no finite zero test here. In particular the formula allows
nonarrival and does not settle the Collatz conjecture.

The starting point is the functional equation of Berg and Meinardus,
*Functional equations connected with the Collatz problem*, Results
Math. **25** (1994), 1–12. In particular see
[Neklyudov, Example 4.8 and Theorem 4.9](https://arxiv.org/abs/2106.11859)
for the generating function of the total stopping time in shortcut
steps. We use separate branch weights to count ordinary steps.
The issue addressed here is recovery from a proper arc, with a rate,
and its consequences for local regularity. No priority claim is intended.

## 1. A function defined without any starting integer

Use $e(s)=\exp(2\pi i s)$, $\omega=e(1/3)$ and angles in turns.
For an analytic polynomial $P$ with zero constant term set
$$
 (\mathcal L P)(z^3)=
       \frac12 P(z^6)+\frac1{12z}\sum_{j=0}^2\omega^j P(\omega^j z^2).
                                                               \tag{2}
$$
The apparent singularity is removable. Only terms of index $2\bmod3$
survive in the sum, so the right side depends only on $z^3$.
On the sum of absolute coefficients, $\|\mathcal L\|\le 3/4$.
In fact $\mathcal L$ takes a monomial $z^m$ to
$\frac12 z^{2m}+\frac14{\bf1}_{m\equiv2\bmod3}z^{(2m-1)/3}$,
omitting the second term unless indicated. Define
$$
 F(z)=\frac78\sum_{l=0}^\infty \mathcal L^l(z),\qquad f(s)=F(e(s)).
                                                               \tag{3}
$$
Here the operand is the identity polynomial. The first $L$ terms
give a uniform approximation on the closed unit disk of error at most
$\frac72(3/4)^L$. Thus this definition is an ordinary convergent
construction with an effective modulus. The series can be prepared
once without reference to any query.

Write $F(z)=\sum_{n\ge1}b_n z^n$. Since $F=\frac78 z+\mathcal L F$,
$$
 b_{2v}=\tfrac12 b_v,\qquad
 b_{2v+1}=\tfrac14 b_{3v+2}+\tfrac78{\bf1}_{v=0}.
                                                               \tag{4}
$$
In particular $b_1=1$. Each shortcut $T(2v)=v,\ T(2v+1)=3v+2$
above 1 removes one or two ordinary steps. Hence $b_x=2^{-D(x)}$
at a visit. Otherwise $|b_x|\le 2^{-l}\|F\|_1$ for every $l$, where
the norm is the sum of absolute coefficients. Thus $b_x=0$.
This proves the coefficient interpretation for all positive $x$.
It also proves uniqueness among bounded coefficient sequences with
zero constant term.

On the whole circle, Cauchy's coefficient formula already reads
$b_x$. The next construction uses just an arbitrarily short part
of the boundary and does not perform analytic continuation.

## 2. Local formula and explicit precision

Choose a $C^1$ periodic function $\psi$ supported on the desired arc,
with integral 1 and finite
$$
 B_\psi=\sum_{r\in\mathbb Z}|r|\,|\widehat\psi(r)|,\qquad
       \widehat\psi(r)=\int_0^1\psi(s)e(-rs)\,ds .
$$
For $k\ge0$ let $N=2^kx$ and compute the scalar
$$
 I_k(x)=\int_0^1 f(s)e(-Ns)
             \left(N\psi(s)-\frac{\psi'(s)}{2\pi i}\right)ds.   \tag{5}
$$
Only the known test function is differentiated.

**Theorem.** Simultaneously for every $x\ge1$,
$$
 \boxed{\, |I_k(x)-g(x)|\le 2^{1-k}B_\psi,\qquad
  D(x)=\log_2\frac{x}{\lim_{k\to\infty} I_k(x)} \,}.            \tag{6}
$$
The limit is nonnegative real. The logarithm is interpreted as
$+\infty$ when the limit vanishes. If $\tilde f$ has uniform error
at most $\epsilon$ on the arc, the resulting readout has additional
error at most
$$
          \epsilon\left(N\|\psi\|_{L^1}
                          +\|\psi'\|_{L^1}/(2\pi)\right).       \tag{7}
$$
In particular (3), (5) can be taken together in a **single** limit,
using for example $L=8(k+\operatorname{bitlength}(x)+1)$.
Each integral for a polynomial then reduces to a finite weighted sum.

**Explicit windows.** Convolve four copies of the probability density
$\ell^{-1}{\bf1}_{[-\ell/2,\ell/2]}$ on the circle and translate the
result by $c$. Take $0<\ell<1/4$. This gives a nonnegative $C^2$
window on an arc of length $4\ell$ with
$$
 \widehat\psi(r)=e(-rc)\left(\frac{\sin(\pi r\ell)}{\pi r\ell}\right)^4,
 \qquad B_\psi\le \frac1{\sqrt3\pi\ell^2},\qquad
 \|\psi'\|_{L^1}\le 2/\ell .                                   \tag{8}
$$
Use 1 for the quotient at zero. To check the moment bound translate
back to $c=0$. The Fourier coefficients are nonnegative. The
twofold convolution is a triangle with squared $L^2$ norm
$2/(3\ell)$ and derivative of squared $L^2$ norm $2/\ell^3$.
Parseval and Cauchy–Schwarz give (8). The last bound follows by
differentiating one box, a difference of two masses divided by
$\ell$, then convolving. In particular one can use arcs shrinking
around **any** chosen point, provided $2^k\ell^2\to\infty$.
For fixed windows and a known $x$, balancing (6) and (7) gives
error $O_\psi(\sqrt{x\epsilon})$ when $x\epsilon\le1$.

## 3. Why the neighbours disappear

Write $u_k(v)$ for the number of odd inputs in $k$ shortcuts and
write $(t,d)$ for the two first-visit counts when they exist,
so $D=t+d$. The elementary inequalities
$$
  n3^d\le 2^t,\qquad 0\le g(n)\le 6^{-d}                       \tag{9}
$$
follow by retaining just the linear term of the affine path.
Also $g(2^kx)=g(x)$ including nonarrival.

Take a nonzero integer $r$ and $n=2^k x+r>0$. We claim
$$
                           g(n)\le 2^{1-k}|r|.                 \tag{10}
$$
A nonarrival contributes zero. If $t<k$ then $n\le2^{k-1}$
and the right side is at least one. Otherwise the first $k$
parities agree with those of the signed integer $r$, by the
binary residue correspondence. A positive $r$ stays positive,
and each odd step satisfies $3v+1\le4v$. Thus
$2^k\le 4^{u_k(n)}r\le4^d r$. A negative $r$ stays negative and
$|3v+1|\le3|v|$ there, giving $2^k\le3^d|r|$. With (9) this proves
(10). For $x\ge2$ one can omit the factor two in (10), since in
the early case the distance is already at least $2^k$.
In fact for all $x$,
$$
              g(n)\le (2^{1-k}|r|)^{\log_4 6}.                \tag{11}
$$
The same proof with $6^{-d}$ gives this sharper estimate.

Integrate each monomial in (5) by parts. Absolute convergence of
(3) justifies the initial interchange, and the resulting series is
absolutely convergent since $g(n)\le1$ and $\widehat\psi$ is summable.
This gives
$$
                  I_k(x)=\sum_{n\ge1} g(n)\widehat\psi(N-n).
                                                               \tag{12}
$$
The central term equals $g(x)$. The sum of the absolute values of
all other terms is bounded by (10) times the corresponding weights.
This proves (6). With (11) one can use
$2^{(1-k)\log_4 6}\sum_r |r|^{\log_4 6}|\widehat\psi(r)|$ instead.
The window in (8) has finite moment of this order too.

## 4. Consequences on every open arc

**All starts at once.** The same $f$ and the same normalized window
are used for all $x$. In fact the distributions
$$
     e(-2^kx\,s)\frac{f'(s)}{2\pi i}
        \ \longrightarrow\ g(x)\,ds                            \tag{13}
$$
converge on the circle with the error in (6) on each smooth test,
without the normalization if one includes its integral on the right.
Here the left side means differentiation in the distributional
sense before modulation. This follows directly by integration by
parts in (5), so no differentiability of $f$ is presumed.

**Natural boundary.** The function $F$ has no analytic continuation
across any nonempty open arc of the unit circle. More strongly $f$ is
not absolutely continuous on any such arc. Otherwise choose $\psi$
smooth, supported in that arc with integral 1. The ordinary
Riemann–Lebesgue lemma gives $I_k(1)\to0$ from the integrable
derivative, while (6) gives $I_k(1)\to1$.

In fact $f$ has **unbounded variation on every open arc**. If it
had bounded variation on one, take the same smooth cutoff. Then
$\psi f'/(2\pi i)$ would be a finite complex measure. Its negative
Fourier coefficients are absolutely summable since they are
$\sum_{n\ge1}g(n)\widehat\psi(-j-n)$ at $-j$, $j>0$, and $g(n)\le1$.
Subtract the continuous density formed by those negative frequencies.
The remaining finite measure has only nonnegative frequencies, hence
is absolutely continuous by the F. and M. Riesz theorem. This again
contradicts (13) at $x=1$.

A further consequence is a local uniqueness test. If $f$ on any arc
is supplied up to addition of an absolutely continuous function on
that arc, (5)–(6) **in the limit** still give all times exactly.
This statement does not give a rate for the unknown added function.

## 5. A finite, rational implementation

The [example program](verify_arc_clock.py) uses $c=0,\ell=1/6$.
It applies (5) to polynomials whose coefficients have already
stabilized at first hits. Use
$$
 P_0(z)=z,\qquad P_1(z)=z+z^2/2,\qquad
          P_{l+1}(z)=\tfrac78 z+\mathcal L P_l(z)\quad(l\ge1).
                                                               \tag{14}
$$
The monomials of $P_l$ are exactly $2^{-D(n)}z^n$ for first visits
in at most $l$ shortcuts. This follows from (4), observing that
the term at 1 is held fixed. The program streams these monomials
from the inverse tree, discarding the edge returning to 1. It does
not construct a trajectory from the query. Reading a single full
coefficient of $P_l$ would be easier if the whole polynomial were
available. The purpose of the program is to check the **localized**
formula by exact arithmetic.

For $r\ne0$, let $a_r$ be the entry at $r\bmod 6$ of $(0,1,3,4,3,1)$.
Then
$$
 \widehat\psi(r)=\frac{81a_r^2}{\pi^4 r^4},\quad
 \sum_r\widehat\psi(r)=4,\quad B_\psi<7 .
$$
All the coefficients are real and nonnegative, including
$\widehat\psi(0)=1$. Use $81<\pi^4<98$ and round each term outwards
on a dyadic grid. Let $[l_0,u_0]$ enclose the polynomial readout.
The omitted $b_n$ are at most $2^{-l-1}$. Since $n\le N+|N-n|$,
the omitted sum in (12) is at most $(4N+7)2^{-l-1}$. Thus
$$
 \boxed{\displaystyle
 \max(0,l_0-C_x2^{-k})\le g(x)\le
       \min(1,u_0+(4N+7)2^{-l-1}),\quad
 C_1=14,\quad C_x=7\ (x\ge2).}                                \tag{15}
$$
A strictly positive lower endpoint certifies arrival. If exactly
one value of the form $x/2^D$ with $D$ a nonnegative integer is in
the interval, return $D$. If zero is still possible or more than
one date fits, report an inconclusive result.

~~~sh
python3.13 -B verify_arc_clock.py 3 --scale 12 --depth 25
python3.13 -B verify_arc_clock.py 3 --scale 3 --depth 5
python3.13 -B -m unittest -v test_arc_clock
~~~

The general proof of (6) uses neither these window parameters nor
positivity of the Fourier coefficients.

## 6. Precision and scope

The factor $N$ in (7) matters. The frequency grows exponentially
in $k$, and $g(x)$ can be very small. In terms of the unknown odd
count, the [strict rounding estimate](residue.md) gives
$$
                   \tfrac12 6^{-d}<g(x)\le 6^{-d}.
$$
Consequently for each fixed window, precision through
$k=\lceil d\log_2 6\rceil+O_\psi(1)$ in (6), with sufficiently small
numerical error, distinguishes a successful input from its two
neighbouring ordinary times. This is an a posteriori work estimate.
One can increase $k$ without knowing $d$. The inverse polynomials can
have exponentially many terms. No practical speedup over the
[marked blocks](marked-jump.md) or [offset decoder](offset-graph.md)
is inferred.

[ArcBound](../../ConjectureLab/CollatzArcBound.lean) proves the
two signed estimates, the possible early case and the centered clock
equivalence. [ArcRecovery](../../ConjectureLab/CollatzArcRecovery.lean)
proves the bounds for $g$, (10), the infinite complex series estimate
`Arc.estimate` and the limit `Arc.recover` for arbitrary kernels with
a uniformly bounded absolute first moment. The fixed-point construction,
identification with the integral, stronger exponent (11), regularity
consequences and Python implementation are arguments outside Lean.
The separate [rotation formula](circle-clock.md) uses real inverse-path
measures and has different analytic inputs. None of those inputs are
required here.
At scale 12 and depth 25 the same 3,573 monomials give ordinary
dates $0,7,5,9$ at $x=1,3,5,12$ respectively. For instance the
interval at 3 is
$$
 \left[\frac{764504179705}{35184372088832},
       \frac{850407198529}{35184372088832}\right].
$$
It contains $3/128$ and excludes both adjacent dyadic candidates.
At 27 the lower endpoint is zero. At scale 3 and depth 5 even the
input 3 gives the whole interval $[0,1]$.

For finite samples of this same function, see [Sampled arc](arc-samples.md).
[Microscopic arcs](microscopic-clock.md) uses a fixed sequence of
prices for successive odd inputs and reads only a real projection
on a shrinking interval with unknown center.
