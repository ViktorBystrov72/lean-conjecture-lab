# A square-root logarithmic bound for terminal Collatz Fourier transforms

16 December 2026 · Research manuscript

We use the scalar log-size identity from [A uniform rate for Collatz entrance densities](density-rate.md), DR §2, and the idea in DR §5 of averaging over nearby starts. The improvement here is a discrete difference whose terms vanish on finite agreement. This lets us **multiply** the small modulus discrepancy and the small fraction of disagreements. We need only the scalar estimate [Integer clocks](integer-clocks.md), IC (34a), at modulus three, the two-input bound [Joint projection](joint-projection.md), JP (3), and the qualitative entrance law and simple-path estimate [All dates](all-dates.md), AD (20) and §8. JP (3) uses [Universal return law](shift-entrance.md), §§1–2. No quantitative irrationality estimate or joint projection theorem is used below. These inputs are paper arguments in this project.

## 1. Statement

Write $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_k$ count odd inputs before date $k$. Fix a finite set $E$ of positive integers and $a\in E$. At the first entrance of $x$ into $E$ through $a$, put
$$
   c_x=3^{u_k(x)}2^{-k},\qquad y(x)=xc_x=a-B ,
$$
where $k$ is that entrance date. Otherwise put $c_x=0$. In the positive case $c_0 a\le y(x)\le a$ for some absolute $c_0>0$ by AD §8. Here $c_0$ denotes a lower bound, separate from the sequence indexed by positive $x$. Let $\nu$ be the first-entrance measure of AD (2) for $E,a$, in the coordinate $y=a-B$. Put $\sigma=1-(\log_2 3)/2$.

**Theorem.** If $b$ is a bounded Lipschitz amplitude and $\Phi$ is real $C^{1,\eta}$ with nonvanishing derivative on a neighborhood of $[c_0a,a]$, $0<\eta\le1$, then
$$
 \left|\int b(y)e^{i\xi\Phi(y)}\,\nu(dy)\right|
           \ll_{E,a,b,\Phi} (\log(2+|\xi|))^{-1/2}.               \tag{1}
$$
In particular for the probability law $F_a$ of the real correction at all visits to $a$, $3\nmid a$,
$$
             \boxed{|\widehat F_a(\xi)|
                         \ll_a(\log(2+|\xi|))^{-1/2}.}           \tag{2}
$$
These estimates strengthen the powers $-1/2+\epsilon$ in DR (4), (14) and §6. They do not give a matching lower bound.

Take $|\xi|=2^H$ with $H$ sufficiently large. For a function of one real variable put $A(y)=b(y)e^{i\xi\Phi(y)}$ and set
$$
 g(x)=xc_x A(xc_x),\qquad f(s)=g(\lfloor 2^s\rfloor),\qquad g(0)=0 .
$$
All expressions with $c_x=0$ are defined to be zero. Use the primitive
$$
 E_f(s)=\tfrac12\int_{s-1}^s f(v)\,dv
          -\tfrac12\int_s^{s+\gamma-1} f(v)\,dv,\qquad
                       \gamma=\log_2 3.                         \tag{3}
$$
Its derivative almost everywhere is $e(s)=f(s)-(f(s-1)+f(s+\gamma-1))/2$. For each **fixed** $\xi$, AD (20) with interval tests and approximation gives the natural mean
$$
 p_g=\frac1{\sigma\ln2}\int A(y)\,\nu(dy).
$$
Consequently $E_f(s)\to \sigma p_g$ as $s\to\infty$ by partial summation. We prove $E_f(H+d_0)=O(H^{-1/2})$ for one sufficiently large fixed $d_0$, and a summable bound $O(H^{-1/2}(1+d)^{-2})$ for the integral of $e$ over any subinterval of $[H+d,H+d+1]$, $d\ge d_0$. This proves (1).

## 2. Discrete differences on agreement

In this proof $X=2^{H+d},\ q=\lfloor d/4\rfloor,\ M=2^q,\ n=\lfloor(H+d)/4\rfloor$. Intervals used in sums lie in $[X/2,4X]$. Take $d_0$ so large that $q\ge1$ and
$$
            3M|\xi|\,c\,|\Phi'(xc)|\le 1/4                     \tag{4}
$$
whenever a positive coefficient $c=O_a(1/X)$ from such an interval is used at distance at most $5M$ from its point of origin. Indeed $M|\xi|/X=2^{q-d}$. The nearby arguments of $b,\Phi$ stay in the indicated neighborhood. One can extend $b$ there with the same Lipschitz bound.

We use the following elementary rule. On one progression of step dividing $m$, with unit complex character $\omega^x$, suppose
$$
          D(x,c)=K(x,c)-\omega^{-m}K(x-m,c)+\mathcal E(x,c).
$$
Then on an interval, summing $\omega^x D(x,c_x)$ gives the sum of
$$
                 \omega^x(K(x,c_x)-K(x,c_{x+m}))              \tag{5}
$$
on the common interior, with total error at most the sum of $|\mathcal E|$ and $O(m\sup|K|)$ for the boundary. This follows by translating the second sum by $m$. In particular the main summand is zero whenever $c_x=c_{x+m}$.

Through the first $q+n$ steps both inputs are above $\max E$ by halving, since $q+n\le (H+2d)/4$. Thus equality of the two counts and positions at any of these times implies equality of the coefficients. By JP (3), for $1\le m\le 3M$ the number of disagreements at date $n$, even on a subinterval, is at most
$$
                     O\big(X\sqrt{(1+\log m)/n}\big).          \tag{6}
$$
Indeed the event is determined by the inputs modulo $2^n$, and each residue on the full range occurs $O(X/2^n)$ times. This upper bound also holds for a subset of the range. We will need a weighted version of (6).

## 3. A signed estimate with two savings

Let $\omega$ be either nontrivial cube root of unity. We claim that for every interval $I\subset[X/2,4X]$,
$$
 \left|\sum_{x\in I\cap\mathbb Z}\omega^x c_x A(xc_x)\right|
                 \ll H^{-1/2}(1+d)^{-2}.                       \tag{7}
$$
First take $b=1,\Phi(y)=y$. In (5) use $m=M$ and
$$
 K(x,c)=\frac{c\,\exp(i\xi xc)}
                  {1-\omega^{-M}\exp(-i\xi M c)} .             \tag{8}
$$
Then $\mathcal E=0$ and the denominator is bounded away from zero because $3\nmid M$ and (4) holds. In general use
$$
 K(x,c)=\frac{c\,A(xc)}
              {1-\omega^{-M}\exp(-i\xi M c\,\Phi'(xc))}.
$$
The denominator has the same bound. Put $\delta=M/X$. Moving by at most $M$ changes the amplitude by $O(\delta)$, changes the exponent in the denominator by $O(|\xi|\delta^{1+\eta})$ in absolute value, and the linear approximation of the phase in the numerator has error $O(|\xi|\delta^{1+\eta})$ in radians. Consequently
$$
      |\mathcal E(x,c)|\ll X^{-1}(\delta+|\xi|\delta^{1+\eta})
                           \ll X^{-1}\delta^\eta .
$$
The total error here and at the boundary is exponentially small in $H+d$. Also $|K|\ll 1/X$, and moving just the argument $x$ by at most $M$ while fixing $c$ changes $K$ by $O(X^{-1}(\delta^\eta+2^{q-d}))$.


For each $x$ write $u=u_q(x),\ y=T^q x$. Then
$$
 T^q(x+M)=y+3^u,\qquad
 (c_x,c_{x+M})=(3^u/M)(c_y,c_{y+3^u}).
$$
In (5) replace the first argument of both $K$'s by $x_*=M3^{-u}y$. The affine identity gives $0\le x_*-x\le M$ since the additive correction is at most $(3/2)^u-1$, by deleting the zero steps. On agreement this replacement costs **zero**, so its total cost by (6) is
$$
         O\big((\delta^\eta+2^{q-d})\sqrt{(1+q)/n}\big).        \tag{9}
$$
Retain $x_*\in I$ in place of the common interior for $x$, at further cost $O(M/X)$ by counting integer points near the boundaries.

For fixed $u,y$ the difference now depends only on $u,y$. It vanishes outside the event $B_u(y)$ that $y,y+3^u$ have different labels at date $n$. This implication is required only when there is an actual preimage in the enlarged range, where the preceding halving argument applies. Put
$$
  W_u(y)=\sum_{\substack{x:\ u_q(x)=u\\T^q x=y}}\omega^x,
      \qquad J_u=3^u I/M .
$$
For this definition use all integer inputs with the same parity rule. Every input counted for $y\in J_u$ is positive by the bound on $x_*-x$. The exact translation by $M$ is a bijection of the two fibers at $y,y+3^u$. Thus $W_u(y+3^u)=\omega^M W_u(y)$, so $|W_u|$ is periodic modulo $3^u$. Moreover, for any fixed $D>0$,
$$
        \sum_{u=0}^q\ \sum_{y\in J_u\cap\mathbb Z}|W_u(y)|
                       \ll_D X q^{-D}+M.                       \tag{10}
$$
In fact first sum over preimages $x\in I$ instead of $x_*\in I$, with cost $O(M)$ in this norm. Test by the conjugate signs of the resulting weights as functions of $u,y$. Apply IC (34a) for the three classes modulo three at time $q$ and sum with the three character coefficients. The unrestricted terms cancel. Taking real and imaginary parts if necessary proves (10). Bounded $q$ is covered by the counting bound after enlarging the constant.

On each class of $y\bmod 3^u$ in $J_u$, the number of bad $y$'s is at most
$$
           O\left(\frac XM\sqrt{(1+q)/n}\right)
$$
by JP (3), since the step $3^u$ is odd, $B_u$ uses only $n$ low bits and $X/M\ge 2^n$. To use this as a **fraction** when $I$ is short, first enlarge the nonnegative sum with $|W_u|$ to the full range $I_0=[X/2,4X]$. Then each progression has $\asymp X/M$ members and (10) applies on the enlarged range. Thus
$$
 \frac1X\sum_{u=0}^q\ \sum_{y\in J_u\cap\mathbb Z}
         |W_u(y)|{\bf1}_{B_u(y)}
                  \ll_D \sqrt{(1+q)/n}\,(q^{-D}+M/X).           \tag{11}
$$
This is the required product of savings. The enlarged range here is used just for the nonnegative bound. Combining (11), (9) and $\sup|K|\ll 1/X$ proves (7) with $D=4$.

## 4. The log-size error and the starting height

For $J\subset[H+d,H+d+1]$ write $I=2^J$. Integrating $f$ on $J$ with weight $\ln 2$ gives $\sum_{x\in I}c_x A(xc_x)+O(1/X)$, since $g$ is bounded and the log cell has length $\log_2(1+1/x)$. Use $I/2$ and $3I/2$ for its two translates. At $x=2y$ we have $c_x=c_y/2$ and at $x=(2y-1)/3$ we have $c_x=3c_y/2$. These are exact since all these initial values exceed the entrance set. Hence
$$
 \begin{split}
  (\ln2)\int_J e(s)\,ds
  ={}&\tfrac12\sum_{y\in3I/2}(3{\bf1}_{y\equiv2\bmod3}-1)c_y A(yc_y)\\
    &+\tfrac32\sum_{\substack{y\in3I/2\\y\equiv2\bmod3}}
           c_y\big[A((y-\tfrac12)c_y)-A(yc_y)\big]+O(1/X).
 \end{split}                                                     \tag{12}
$$
All sums are over integers. Moving the endpoints of the odd image interval by $1/2$ has been included in the boundary cost. The first line is bounded by (7) on expanding the centered weight into the two characters.

For the second line apply (5) on the indicated progression with $\omega=1,\ m=3M$ and
$$
 K(y,c)=c A(yc) R_m(\xi c\Phi'(yc)),\qquad
 R_m(z)=\frac{\exp(-iz/2)-1}{1-\exp(-imz)} .
$$
Use the continuous value at zero. For $|mz|\le1/4$, $|R_m(z)|\ll 1/m,\ |R_m'(z)|\ll1$, by factoring out the two linear terms. When $\Phi(y)=y,\ b=1$ the finite difference is exact. For general $\Phi,b$ the error in the rule is $O(X^{-1}\delta^\eta)$. Indeed changes of the argument by at most $m$ cost $O(\delta)$ in amplitude and $O(|\xi|\delta^{1+\eta})$ in the linear approximation to the phase. The change of the argument of $R_m$ costs $O((|\xi|/X)\delta^\eta)$, using its bounded derivative. After these replacements the identity is just $R_m(z)(1-e^{-imz})=e^{-iz/2}-1$. By (6) the whole second sum costs
$$
          O\left(M^{-1}\sqrt{(1+q)/n}+\delta^\eta\right).
$$
Together with (7) this proves the summable bound for (12).

At $d=d_0$, for the integrals in (3) use the unrestricted difference with $m=1,\ \omega=1$ and
$$
               K(x,c)=\frac{c A(xc)}
                          {1-\exp(-i\xi c\Phi'(xc))}.
$$
Here $c>0$ implies $|\xi|c|\Phi'(xc)|\gg_{a,\Phi}2^{-d_0}$, and (4) supplies an upper bound less than one. Use $K(x,0)=0$. Thus $|K|\ll_{d_0}1/X$ and the same estimate for linearization gives total error $O_{d_0}(X^{-\eta})$. Bound (6) at $m=1$ now gives $E_f(H+d_0)\ll H^{-1/2}$. Summing (12) over the successive unit intervals in (3) proves (1).

For $E=\{a\}$, the full visit measure in the $y$ coordinate equals $\nu$ if $a$ is nonperiodic. If it is periodic with lap multiplier $w<1$, it equals $\sum_{j\ge0} w^j(y\mapsto w^j y)_*\nu$ by AD (2). Apply (1) at frequency $w^j\xi$ while $w^j|\xi|\ge\sqrt{|\xi|}$. The remaining weights sum to $O_a(|\xi|^{-1/2})$. Reflecting about the endpoint and dividing by $h(a)$ gives (2). $\square$

The bound uses a finite merger test only for controlling the error of a difference. It does not require an algorithm for eventual entry or assume that every start succeeds.
