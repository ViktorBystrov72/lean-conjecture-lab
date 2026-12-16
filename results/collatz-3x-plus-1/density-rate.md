# A uniform rate for Collatz entrance densities and real Fourier decay

16 December 2026 · Research manuscript

Write $T(2v)=v$, $T(2v+1)=3v+2$, $\gamma=\log_2 3$, $\sigma=1-\gamma/2$. Let $A\ge1$ be real. We consider functions on the positive integers satisfying
$$
   |g(x)|\le1,\qquad
   |g(x)-g(Tx)|\le (A/x)^\alpha\quad(x>A)                       \tag{1}
$$
for some fixed $\alpha>0$. Complex values are allowed. The functions can vary with $A$. A basic example is any bounded test of the first entrant into an arbitrary set $E\subseteq[1,A]$ of positive integers, with one symbol for never entering. In this example the second difference in (1) is zero. In particular $g(x)={\bf1}_{x\to1}$ is allowed with $A=1$.

## 1. Results

**Theorem 1.** Every $g$ in (1) has a natural mean $p_g$. Put $d=\log_2(X/A)$, and assume $d\ge2$. For any fixed smooth compactly supported function $\phi$ on $(0,\infty)$ and every $D>0$,
$$
 \boxed{\displaystyle
 \frac1X\sum_{x\ge1}g(x)\phi(x/X)
        =p_g\int_0^\infty\phi(z)\,dz+O_{\alpha,\phi,D}(d^{-D}).} \tag{2}
$$
For every $0<\beta<1/28$, uniformly for intervals $I\subseteq[1,2]$,
$$
 \boxed{\displaystyle
 \frac1X\sum_{x/X\in I} g(x)=p_g |I|+O_{\alpha,\beta}(d^{-\beta}).} \tag{3}
$$
We may also use any $I\subseteq[0,2]$ with the same error order. All bounds are uniform in $A$ and $g$. In particular the first-entrant distribution in an octave is within $O_\beta(d^{-\beta})$ in total variation of its natural limiting law, uniformly over all choices of $E\subseteq[1,A]$, even when $A$ varies with $X$. There is no requirement on the rate of growth of $X/A\to\infty$. The limiting law used in this comparison is that for the particular set $E$ being tested. The analogous conclusion from (2) for a fixed nonnegative smooth sampling density holds to every inverse power of $d$.

**Theorem 2.** Let $a$ be fixed and prime to three. For the probability $F_a$ of the real correction $B$ in [Integer clocks](integer-clocks.md), IC, and each $\epsilon>0$,
$$
 \boxed{\displaystyle
           \left|\int e^{i\xi B}\,dF_a(B)\right|
             \ll_{a,\epsilon}(\log(2+|\xi|))^{-1/2+\epsilon}.}   \tag{4}
$$
The bound holds for first-entry correction measures as well. A version with a smooth change of variable and a Lipschitz amplitude is given in §6. The subsequent [Terminal Fourier estimates](terminal-fourier.md), (1)–(2), remove $\epsilon$ by combining the difference estimate with the scalar modulus discrepancy.

**Dependencies.** For Theorem 1 the dynamical input is IC (34a) for the single modulus $3$. We also use the project bound [Two logarithms](approximations.md) with exponent 14. Theorem 2 uses [All dates](all-dates.md), AD (2), (3), (20), and the finite pair estimate JP (3) in [Joint projection](joint-projection.md), which comes from [Universal return law](shift-entrance.md). The new argument here is a scalar renewal equation on log size. The errors of this equation have small primitives because IC permits the whole future as a test. These results use paper proofs in companion manuscripts without external review or formal verification here. In particular (3) for the success indicator does not compute $p_g$ or give a test for nonarrival.

## 2. The error on a unit interval of log size

Let
$$
 f(t)=g(\lfloor2^t\rfloor),\qquad
 (\mathcal P f)(t)=\tfrac12 f(t-1)+\tfrac12 f(t+\gamma-1),\qquad
 e(t)=f(t)-\mathcal P f(t)
$$
with $g(0)=0$. Put $a_0=\log_2 A$. For every $B_0>0$ and any interval $J\subseteq[H,H+1]$ with $H\ge a_0+2$ we have
$$
                  \left|\int_J e(t)\,dt\right|
                           \ll_{\alpha,B_0}(H-a_0)^{-B_0}.      \tag{5}
$$
All intervals can be taken half-open.

To see this, write $Y=2^H$ and $\mathcal I=2^J\subseteq[Y,2Y]$. The integral of $f$ multiplied by $\ln2$ equals $\sum_{x\in\mathcal I}g(x)/x+O(1/Y)$ by integrating $dz/z$ on each unit cell. The same statement for the two translates uses $\mathcal I/2$ and $3\mathcal I/2$. Apply (1) once to the even and odd inputs in $\mathcal I$. The even part then gives half the sum on $\mathcal I/2$. In the odd part $y=(3x+1)/2$ ranges in the class $2\bmod3$ on $3\mathcal I/2+1/2$. Since $1/x=3/(2y)+O(Y^{-2})$, we obtain
$$
 \sum_{x\in\mathcal I}\frac{g(x)}x
   =\frac12\sum_{x\in\mathcal I/2}\frac{g(x)}x
      +\frac32\sum_{\substack{y\in3\mathcal I/2\\y\equiv2\bmod3}}
                   \frac{g(y)}y+O_\alpha((A/Y)^\alpha+1/Y).
                                                                    \tag{6}
$$

We compare the last sum with one third of the unrestricted one. For $p=\lfloor(H-a_0)/4\rfloor$ and $y\in[3Y/2,3Y]$, repeated halving bounds imply
$$
       |g(y)-g(T^p y)|
           \le\sum_{j<p}(2^j A/y)^\alpha
           \ll_\alpha 2^{-3\alpha(H-a_0)/4}.
$$
All the inputs in this comparison are above $A$. In IC (34a) the function $g(T^p y)$ is a bounded test of the reported position. The fixed modulus $3$ is admissible as soon as $H-a_0$ is sufficiently large in terms of $B_0$. Thus for any subinterval $\mathcal I'$ of the indicated range,
$$
 \left|3\sum_{\substack{y\in\mathcal I'\\y\equiv2\bmod3}}g(y)
                 -\sum_{y\in\mathcal I'}g(y)\right|
       \ll_{\alpha,B_0} Y(H-a_0)^{-B_0}+2^p .
$$
For a bounded gap enlarge the constant and use the trivial bound. Summation by parts with $1/y$ and substitution in (6) prove (5).

Define the bounded primitive $E(t)=\int_{-\infty}^t e(s)\,ds$. Indeed $f=0$ on $(-\infty,0)$, and
$$
         E(t)=\tfrac12\int_{t-1}^t f(s)\,ds
                      -\tfrac12\int_t^{t+\gamma-1} f(s)\,ds .
$$
By (5) on unit intervals, for some constant $p_g$ and every $B_0>0$,
$$
          E(t)=\sigma p_g+O_{\alpha,B_0}((t-a_0)^{-B_0})
                              \qquad(t\ge a_0+2).              \tag{7}
$$
The constant is bounded absolutely. We will identify it with the natural mean.

## 3. Inverting the scalar operator on smooth tests

For the Fourier transform with kernel $\exp(-i\omega t)$ the multiplier of $1-\mathcal P$ is
$$
               m(\omega)=1-\tfrac12(e^{-i\omega}
                                       +e^{i(\gamma-1)\omega}).
$$
It vanishes only at zero, with $m(\omega)=i\sigma\omega+O(\omega^2)$. For $|\omega|\ge1$ we claim
$$
                   |m(\omega)|\gg (1+|\omega|)^{-28}.           \tag{8}
$$
Indeed its real part bounds a positive constant times
$$
           \|\omega/(2\pi)\|^2+\|(\gamma-1)\omega/(2\pi)\|^2
$$
where the double bars mean distance to the nearest integer. For large $|\omega|$ let $q$ be the nearest integer to $|\omega|/(2\pi)$ and $p$ the sum of $q$ and the nearest integer to $(\gamma-1)|\omega|/(2\pi)$. The sum of the two distances times a fixed constant bounds $|q\gamma-p|$ from above. The exponent-14 bound in [Two logarithms](approximations.md) gives $|q\gamma-p|\gg p^{-14}$, and $p\asymp|\omega|$. The other frequencies away from zero follow by continuity. This proves (8).

For $\psi\in C_c^\infty(\mathbb R)$ define $R_\psi$ by
$$
       \widehat R_\psi(\omega)=\frac{i\omega}{m(\omega)}
                                      \widehat\psi(\omega).
$$
The quotient is filled in by continuity at zero. Every derivative has at most polynomial growth. More precisely the order-$j$ derivative is $O_j((1+|\omega|)^{1+28(j+1)})$ by (8), since the positive derivatives of $m$ are bounded and the origin is removable. Thus $R_\psi$ is a Schwartz function, $\int R_\psi=\sigma^{-1}\int\psi$, and $(1-\mathcal P)R_\psi=\psi'$. It follows that
$$
                     (\psi*f)(H)=(R_\psi*E)(H) .                \tag{9}
$$
For example let $K(t)=\int_{-\infty}^t R_\psi(u)\,du$. Then $(1-\mathcal P)K=\psi$ by integration and the limit at $-\infty$. Move the two translates in the convolution to the other factor, obtaining $K*e$, and integrate by parts. These integrals converge since $f,e$ vanish on a left half-line, $E$ is bounded, and $K$ decays rapidly at $-\infty$.

At $H=\log_2 X$ we now obtain
$$
              (\psi*f)(H)=p_g\int\psi+O_{\alpha,\psi,D}(d^{-D})
                                                                    \tag{10}
$$
for every $D>0$. Indeed for convolution variables $u\le d/2$ use (7) at $H-u$, and for $u>d/2$ use boundedness of $E$ and rapid decay of $R_\psi$. Take $\psi(u)=(\ln2)2^{-u}\phi(2^{-u})$. The convolution becomes
$$
                   \int_0^\infty g(\lfloor Xz\rfloor)\phi(z)\,dz .
$$
Replacing this by the sum in (2) costs $O_\phi(1/X)$. This proves the smooth assertion.

## 4. Sharp interval boundaries

For $I\subseteq[1,2]$ let $\psi_0(u)=(\ln2)2^{-u}{\bf1}_{2^{-u}\in I}$. Smooth it by convolution with a nonnegative smooth probability density supported in $[-\delta,\delta]$ obtained by scaling a fixed one, and write the result as $\psi_\delta$. The $L^1$ error is $O(\delta)$ uniformly in $I$ by bounded variation. For each $j,B\ge0$ we have
$$
       |\partial_\omega^j\widehat\psi_\delta(\omega)|
                          \ll_{j,B}(1+\delta|\omega|)^{-B}
                         \quad(0<\delta\le1)
$$
by the product formula, the support of $\psi_0$ and the rapid decrease of the fixed smoothing transform. Thus the derivative estimate following (8) and Fourier inversion give for each integer $k\ge2$,
$$
  |R_{\psi_\delta}(u)|\ll_k
               (1+|u|)^{-k}\delta^{-28(k+1)-2}.                 \tag{11}
$$
For the decay in $u$ integrate by parts $k$ times, bounding the integral of the absolute derivative with $B>28(k+1)+2$. For bounded $u$ the same bound follows at order zero.

Take $\delta=d^{-\beta}$ with $\beta<1/28$. In (9) the tail $u>d/2$ costs
$$
                      O_k(d^{1-k+\beta(28(k+1)+2)}).
$$
Take $k$ large enough to make this $O(d^{-\beta})$. For $u\le d/2$ use (7) with arbitrarily large $B_0$ and bound the integral of the kernel by (11) at $k=2$. Undoing the smoothing and counting the two boundary cells, each of length $1/X$ on the $z$ axis, proves (3) for $I\subseteq[1,2]$. For $I\subseteq[0,2]$ split into dyadic octaves. Those with log size at least $\log_2 X-d/2$ have gap at least $d/2$ and the errors sum geometrically. The rest have total normalized mass $O(2^{-d/2}+1/X)$. This proves (3) and identifies $p_g$ as the natural mean. The total variation assertion follows by taking arbitrary indicators of the possible entrant values and the failure symbol, with constants independent of the number of these values. $\square$

### 4.1. An odd progression and two examples

For every fixed $\beta<1/28$ the same sharp interval estimate holds in a prescribed odd class $x\equiv b\bmod Q$ if $Q\le\exp(\kappa d)$ and the sum on the left in (3) is multiplied by $Q$, for some absolute $\kappa>0$. A similar assertion holds in (2) with $\kappa$ depending on $D$. Indeed for an octave use $p=\lfloor d/4\rfloor$ as in (6). Discarding the initial part of the path in $g$ costs $O_\alpha(2^{-3\alpha d/4})$ in the normalized sum provided $Q\le X$, and IC (34a) removes the class at cost $O_B(d^{-B}+Q2^p/X)$ with a suitable $\kappa$. Choose a fixed $B>1$ for (3) and $B>D$ for (2), use partial summation for smooth weights and decrease $\kappa$ for the octaves of gap at least $d/2$. On a discarded initial interval of relative length $O(2^{-d/2})$ the trivial cost in a class is $O(2^{-d/2}+Q/X)$. For fixed smooth weights supported away from zero the smallest gap differs from $d$ by at most a fixed constant.

First, for $A=1$ the success probability in an octave or up to $X$ is
$$
              p+O_\beta((\log X)^{-\beta})
$$
where $p$ is the first-visit density of AD (20). For the global minimum $m(x)=\min_{l\ge0}T^l x$ we also obtain
$$
        \left\|\mathcal L_{\rm octave}(m)-\pi\right\|_{\rm TV}
                          \ll_\beta(\log X)^{-\beta},            \tag{12}
$$
where $\pi$ is the natural limiting distribution in [Minimum local time](minimum-local-time.md), ML (26)–(28). Indeed take $A=\sqrt X$ and $g(x)={\bf1}_{m(x)\in D}$ for any $D\subseteq[1,A]$, which is invariant above $A$. The remaining tails have mass $O(A^{-c})$ by ML (8), since the first failing record there bounds the minimum from above. Equivalently use that tail in the limit and subtract the tested full initial set for the finite law. The same reasoning gives the smooth version of (12) to arbitrary order. In particular for the success indicator the factor $p_N$ multiplying a logarithm in [Short prefixes](short-prefix.md) (5) can be replaced by $p$ with $o(1)$ error. This last observation uses (3) at $X=2^N$.

Second, suppose $E\subseteq[1,A]$ is finite. At first entry let $a$ be the entrant and $k,d_*$ the shortcut and odd counts there, and write
$$
                  v(x)=x3^{d_*}2^{-k}/a .
$$
On entry $0<v(x)\le1$. Let $g(x)=G_a(v(x))$ on the corresponding event, and give it any constant value on nonentry. If the functions and the constant are bounded by one and each $G_a$ has Lipschitz constant at most $A$, then (1) holds with $\alpha=1$. Indeed above $A$ the entrant and the existence of entry are unchanged, and at an odd input the ratio between the two terminal coordinates is $(1+1/(3x))^{-1}$. At an even input they agree. The natural mean on the part entering through $a$ is, in the notation of AD (2), (20),
$$
                 \frac1{\sigma\ln2}
                      \int G_a((a-B)/a)\frac{d\mu_{E,a}(B)}{a-B}.
                                                                    \tag{13}
$$
The formula for continuous tests follows from the interval form in AD §4.4. Whenever the set and functions vary, apply the fixed-data identification first. Theorem 1 has uniform constants, so it still compares each finite average to the corresponding integral without any uniformity requirement on the proof of the identification.

## 5. Averaging over nearby starts at high frequency

Fix $E,a$ and let $\nu$ be the image of $\mu_{E,a}$ in $y=a-B$. By AD (3), §8 this measure and the first-entry values $y(x)=a v(x)$ are supported on $[c_0a,a]$ for an absolute $c_0>0$. We show
$$
         \left|\int e^{i\xi y}\nu(dy)\right|
                  \ll_{E,a,\epsilon}(\log(2+|\xi|))^{-1/2+\epsilon}.
                                                                    \tag{14}
$$
Take $0<\epsilon<1/2$. Put $H=\log_2|\xi|$ large,
$$
       \Delta=H^\epsilon,\quad X=2^{H+\Delta},\quad
        L=\lfloor 2^{2\Delta}\rfloor,\qquad p_0=\lfloor H/3\rfloor .
$$
Use the test $G_a(v)=v\exp(i\xi a v)$, zero for other entrants and nonentry. Its Lipschitz constant is at most $1+a|\xi|$, so in Theorem 1 we may take $A=\max(\max E,1+a|\xi|)$. The gap is $\Delta+O_a(1)$. Choose a fixed nonnegative smooth $\phi$ of integral one supported inside $(1,2)$. By (2), (13), with $D$ sufficiently large depending on $\epsilon$,
$$
     \frac1X\sum_{x\ge1}\phi(x/X)g(x)
          =\frac1{a\sigma\ln2}\int e^{i\xi y}\nu(dy)+O_{E,a,\epsilon}(H^{-1}).
                                                                    \tag{15}
$$
We will bound the average on the left using only finite equalities of labels.

For any integer $0\le b<L$, shifting $g(x)$ to $g(x+b)$ in that average costs $O_\phi(L/X)$ by translating the smooth weight. For a uniform integer $x$ in $[X,2X)$,
$$
 \Pr\{(u_{p_0}(x),T^{p_0}x)\ne
            (u_{p_0}(x+b),T^{p_0}(x+b))\}
                         \ll\sqrt{(\Delta+1)/H}.                \tag{16}
$$
Indeed the event depends only on the starting residue modulo $2^{p_0}$, since at equal counts the high parts cancel. Its probability is at most twice the fair residue probability for large $H$. Apply JP (3) with initial count gap zero. This argument also bounds the total contribution under the bounded sampling weight, uniformly for each individual $b$.

All positions through the comparison time are above $\max E$ by halving. If the finite labels agree they give identical eventual entry results, including both clocks and endpoint. For $x$ entering through $a$ we then have
$$
           y(x+b)=y(x)(1+b/x).
$$
When averaging first over $b$ and then over $x$, replace every shifted test by the expression using the data at $x$, extending the exponential and linear amplitude to the slightly larger interval. For a nonretained $x$ use zero. The average error is $O(\sqrt{(\Delta+1)/H})$ by (16). No simultaneous agreement over the whole block of shifts is required. Replacing the amplitude $v(x)(1+b/x)$ by $v(x)$ costs $O(L/X)$. The remaining exponential sequence in $b$ has step in radians of absolute value $|\xi|y(x)/x\asymp_a 2^{-\Delta}$, hence its average is $O_a(2^\Delta/L)$ by the geometric sum. Thus the left side of (15) is
$$
                     O_{E,a}(\sqrt{(\Delta+1)/H}+2^{-\Delta}),
$$
which proves (14).

For $E=\{a\}$ the full correction measure in the reflected coordinate $y$ is this first-entry measure when $a$ is nonperiodic. In the periodic case let $w<1$ be the multiplier of the least positive lap. By AD (2) the full measure is
$$
               \sum_{j\ge0}w^j(y\mapsto w^j y)_*\nu.
$$
For terms with $w^j|\xi|\ge\sqrt{|\xi|}$ use (14) and sum the geometric weights. The complementary terms have total mass $O_a(|\xi|^{-1/2})$. Reflection and division by $h(a)$ from IC prove (4). $\square$

## 6. Smooth changes of the terminal coordinate

The argument of §5 gives the same estimate in (14) with integrand $b(y)\exp(i\xi\Phi(y))$ for a bounded Lipschitz amplitude $b$ and a real $C^{1,\eta}$ phase on a neighborhood of $[c_0a,a]$, $\eta>0$, whose derivative has no zero there. In (13) use the corresponding test multiplied by $v$, scaled by a fixed bound and extended to $[0,1]$ with Lipschitz constant $O(1+|\xi|)$. At the input shifts replace the amplitude by its value at $y(x)$ and use the linear phase at $y(x)$. The phase error is $O(|\xi|(L/X)^{1+\eta})=o(H^{-1})$, and the step is still comparable to $2^{-\Delta}$. This covers in particular the first-entry phase $-\log_2 v$ and either the raw or the natural-density weight on it.

For context, quantitative renewal via Diophantine estimates on the characteristic function is studied by [J.-B. Boyer](https://arxiv.org/abs/1506.07625), and logarithmic Fourier decay via renewal in a self-similar setting by [J. Li and T. Sahlsten](https://arxiv.org/abs/1902.00426). The arguments above use the explicit scalar identity (5)–(9) and finite-label synchronization. No identification with a self-similar probability is used.
