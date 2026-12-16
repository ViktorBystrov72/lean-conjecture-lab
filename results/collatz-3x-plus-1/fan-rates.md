# Arbitrary logarithmic accuracy for averages over powers of three

16 December 2026 · Research manuscript

Write $T(2x)=x,\ T(2x+1)=3x+2,\ \gamma=\log_2 3,\ \sigma=1-\gamma/2$. Suppose $g$ is a real function of positive integers with
$$
 |g|\le1,\qquad |g(x)-g(Tx)|\le(A/x)^\vartheta
               \quad(x>A),\qquad 1\le A\le H^{c_*},             \tag{1}
$$
where $\vartheta>0$ is fixed and $c_*>0$ is a sufficiently small absolute constant. The function may vary with $H$. Its natural mean $\bar g$ exists by [Density rate](density-rate.md), DR (3). For $1\le z<2$ put
$$
 f_{H,j}(z)=g(\lfloor2^H3^j z\rfloor),\qquad
             A_{H,K}(z)=K^{-1}\sum_{j=0}^{K-1}f_{H,j}(z).
$$

**Theorem.** For every fixed $D>0$ and integer $1\le K\le H$,
$$
 \boxed{\displaystyle
       \|A_{H,K}-\bar g\|_{L^2[1,2]}
       \ll_{D,\vartheta}(\log H)^{-D}+(\sqrt H/K)^{1/8}.}       \tag{2}
$$
For $b$ fixed, $0<\omega<1/2,\ |j_i|\le H^{1-\omega}$, and real tests $g_i$ as in (1),
$$
  \left|\int_1^2\prod_{i=1}^b g_i(\lfloor2^H3^{j_i}z\rfloor)\,dz
                   -\prod_{i=1}^b\bar g_i\right|
       \ll_{b,\omega,D,\vartheta}
        (\log H)^{-D}+\sum_{i<k} e^{-c(j_i-j_k)^2/H}.            \tag{3}
$$
For discrete marks of the first entrant into arbitrary $E_i\subset[1,A]$ with the nonentry symbol, the total variation distance from the product of the natural laws has the same bound with an additional factor $\sqrt{A+1}$ on the first term only. Thus every fixed power of $\log H$ is allowed for the number of possible marks, with arbitrary inverse powers of the logarithm for the first error.

These estimates improve [Averaging over powers of three](fan-mixing.md), FM §8. We use FM (12), (14), its extension to (1) in §8.1 and the last smoothing step in §8.2. The new ingredients at lower heights are a Fourier test almost invariant under an irrational rotation, the finite-label estimate [Clock multiplicity](clock-multiplicity.md), CM (4), and the scalar projection [Integer clocks](integer-clocks.md), IC (34a), only at modulus three. We use the exponent-14 bound of [Two logarithms](approximations.md). The project inputs and this argument have the status of research manuscripts. No uniform negative power of $H$ is claimed in place of $(\log H)^{-D}$.

## 1. A high-frequency test at the height of its oscillations

In angular coordinates put
$$
 f(t)=g(\lfloor2^t\rfloor),\quad F_h(\theta)=f(h+\theta)
        \quad(0\le\theta<1),\qquad R\theta=\{\theta+\gamma\}.
$$
Use the circle of length one and $e(s)=\exp(2\pi i s)$. Fix the absolute constants
$$
      \beta=1/4000,\qquad a=\beta/500000,\qquad
      B=\lfloor H^\beta\rfloor,\qquad J\ge H^{3/8}.
$$
Decrease $c_*$ to at most $\beta$. Let $\Psi$ be a trigonometric polynomial with frequencies $K/2\le |k|\le2K$ and
$$
       \|\Psi\|_\infty\le1,\qquad
                  \|\Psi\circ R-\Psi\|_\infty\le C/J             \tag{4}
$$
for an absolute constant $C$. Complex tests and their translates are allowed. The letter $K$ in §§1–3 denotes a frequency scale, independently of the averaging length in (2).

**Lemma 1.** If $X=2^h\ge H^{30\beta}$ and $H^{-a}\le K/X\le H^a$, then
$$
              \left|\int_0^1 F_h(\theta)\Psi(\theta)\,d\theta\right|
                                  \ll_\vartheta H^{-c}            \tag{5}
$$
for some $c=c(\vartheta)>0$.

### 1.1. Local averaging on equal labels

Set
$$
  m=\lfloor(\beta/100)\log_2 H\rfloor,\quad M=2^m,\quad
      v=\lfloor m/500\rfloor,\quad L=2^v\asymp H^{10a}.
$$
Partition the integers into aligned blocks of $L$ consecutive integers. In each block partition by the label $(u_m(x),T^m x)$, with $u_m$ counting odd inputs before step $m$. Let $C_x$ be the class of $x$ in its block. The pattern repeats with period $M$, since translating the input by $M$ preserves $u_m$ and adds $3^{u_m}$ to the final position. For $|d|<L$ put
$$
 b_d(y)=\frac{{\bf1}_{\lfloor y\rfloor+d\in C_{\lfloor y\rfloor}}}
                       {|C_{\lfloor y\rfloor}|},\qquad
              \bar b_d=\frac1M\int_0^M b_d(y)\,dy.
$$
These are nonnegative, $\sum_d b_d=1$, and
$$
                 \max_d \bar b_d\ll\sqrt m/L .                 \tag{6}
$$
Indeed at each integer the largest possible summand is $1/|C_x|$. Its sum over one period is the total number of classes. CM (4) with parameters $b=v,n=2v,t=m$ gives mean number $O(1+v/\sqrt m)$ per block, as in [Exceptional slopes](terminal-slopes.md), ES (2). Only this mean is used.

Write $y=X2^\theta$. Discard the partial blocks at the ends of $[X,2X)$, at cost $O(L/X)$. On each full block replace $g(x)$ by $g(T^m x)$, constant on classes. The error is $O(m(2^m A/X)^\vartheta)$ by halving and (1). This is the only place in (5) where the power saving may depend on $\vartheta$. Retain the fractional coordinate of $y$ when averaging over each class, and replace the weight $1/(y\ln2)$ by a constant on the block, with total cost $O(L/X)$. Cauchy–Schwarz bounds the squared absolute integral by the weighted mean square of the class averages of $\Psi$, plus these errors. Expanding that square by the identity for an orthogonal projection and restoring the original weights and partial blocks gives the bound
$$
 C\left|\sum_{|d|<L}\int_0^1
       b_d(X2^\theta)\overline{\Psi(\theta)}
       \Psi(\theta+\Delta_d(\theta))\,d\theta\right|+O_\vartheta(H^{-c}),
 \qquad
      \Delta_d(\theta)=\log_2(1+d/(X2^\theta)).                 \tag{7}
$$
Indeed the translated real argument is exactly $y+d$, so this expression requires no sampling approximation at unit scale. The endpoint error after expanding still costs $O(L/X)$ by the row sums of $b_d$.

### 1.2. The periodic coefficients under rotation

We need a uniform estimate for any interval $I\subset[0,1)$ and every $d$:
$$
 \left\|\frac1B\sum_{j<B}{\bf1}_I(R^j\theta)
          b_d(X2^{R^j\theta})-|I|\bar b_d\right\|_{L^2(d\theta)}
                                     \ll H^{-\beta/15}.          \tag{8}
$$
For the constant part use the interval discrepancy $O(B^{-1/15})$ from FM §8.1, by $\|n\gamma\|\gg n^{-14}$. For the mean-zero part expand $b_d(Ms)-\bar b_d$ in Fourier modes on $0\le s<1$. Its variation on the circle is $O(M)$, so the coefficients are $O(M/|n|)$ and the $L^2$ tail beyond $H^{2\beta}$ is $O(MH^{-\beta})$. Substitution of $s=X2^\theta/M\bmod1$ preserves this bound up to an absolute factor, since $X\ge M$ and the resulting density is bounded. Rotations are isometries, and the indicator cannot increase the norm.

For one nonzero mode the squared norm of the rotated average is $O(B^{-1}+MB^{14}/X)$. The diagonal terms cost $1/B$. For distinct $j,k<B$ split the angle at the wrapping points of both rotations and the endpoints of the two interval conditions. On each of the boundedly many remaining intervals the phase in turns is
$$
       \frac{nX}{M}2^\theta
                   (2^{j\gamma-l_j}-2^{k\gamma-l_k}),
           \qquad l_i=\lfloor\theta+i\gamma\rfloor .
$$
Its derivative is monotone with magnitude at least $c |n|X B^{-14}/M$, by the mean value theorem and $\|(j-k)\gamma\|\gg B^{-14}$. Integration by parts proves the bound. Summing the norms with the Fourier coefficients costs $O(M\log H)$ times the single-mode norm. With $X\ge H^{30\beta}$ this is smaller than the claimed error. This proves (8).

### 1.3. Averaging the frequency over its location

In (7) change variable by $R^j$ and average over $0\le j<B$. By (4) the two appearances of $\Psi$ can be evaluated at $\theta,\theta+\Delta_d(R^j\theta)$, at total cost $O(B/J)$ since $\sum_d b_d=1$. The jump of $\Delta_d$ when viewed on the circle causes no problem: it is evaluated at the representative in $[0,1)$.

Divide $[0,1)$ into $\lceil H^{\beta/64}\rceil$ equal intervals $I$ and fix one point $s_I$ in each. On $R^j\theta\in I$ replace $\Delta_d(R^j\theta)$ by $\Delta_d(s_I)$. Bernstein's inequality gives $\|\Psi'\|_\infty\ll K$, and $|\Delta'_d|\ll L/X$, so the total error is $O((K/X)L H^{-\beta/64})$. For every $d,I$ the remaining weight is now the left average of (8). Replace it by $|I|\bar b_d$ at total cost $O(L H^{\beta/64-\beta/15})$, using Cauchy–Schwarz. Turn the resulting sum over $I$ back into an integral in $s$, at the same discretization cost as before. All three costs save a fixed power of $H$. We are left with
$$
     \sum_d\bar b_d\int_0^1\!\int_0^1
             \overline{\Psi(\theta)}\Psi(\theta+\Delta_d(s))
                                             \,d\theta\,ds .
$$
By Parseval the inner product at a fixed $s$ is
$\sum_k|\widehat\Psi(k)|^2 e(k\Delta_d(s))$.
For $d\ne0$ the derivative of $\Delta_d$ is monotone of magnitude comparable to $|d|/X$. Thus the mean over $s$ of the exponential is $O(\min(1,X/(K|d|)))$. Bound the term $d=0$ by one. Since $\sum_k|\widehat\Psi(k)|^2\le1$, (6) bounds the absolute value of the whole expression by
$$
                   C\frac{\sqrt m}{L}(1+H^a\log(2L)).
$$
This is a negative power of $H$ by the choice of $L$, proving (5). $\square$


## 2. Transporting one frequency band

Suppose $\Psi$ obeys (4), with the same frequency support, and $K\ge H^{40\beta}$. Fix a real $\eta$ and put
$$
          I(t)=\int_t^{t+1} f(w)\Psi(w-\eta)\,dw,\qquad
                 t_0=\log_2 K+(a/2)\log_2 H .
$$
For $t\ge t_0$ we have, for every $P>0$,
$$
 I(t)=\tfrac12 I(t-1)+\tfrac12 I(t+\gamma-1)
   +O_{P,\vartheta}\big((t-\log_2 K)^{-P}+J^{-1}\big).           \tag{9}
$$
Here the same phase origin $\eta$ is retained at all heights.

To check (9), write $Y=2^t,\ r=t-\log_2 K$. Replace the angular integral by the sum on integers $x\in[Y,2Y)$ with summand
$$
             g(x)\Psi(\log_2 x-\eta)/(x\ln2).
$$
The error is $O(K/Y)$ by the derivative bound and endpoint rounding. Use (1) once, with error $O((A/Y)^\vartheta)$. The even terms give half the corresponding sum at $Y/2$. The odd terms go to $y=(3x+1)/2\equiv2\bmod3$ in $[3Y/2,3Y)$ up to endpoints. They have weight $3/(2y\ln2)+O(Y^{-2})$. Changing the phase to $\Psi(\log_2 y-\eta)$ costs $O(K/Y+1/J)$ in the sum by (4) and periodicity.

To remove this class take $p=\lfloor r/4\rfloor$. On the last interval $g(y)$ differs from $g(T^p y)$ by $O_\vartheta((2^p A/Y)^\vartheta)$ by halving. For $u=u_p(y),Z=T^p y$,
$$
                   |2^p3^{-u}Z-y|\le2^p
$$
by the affine formula, since the correction is at most $(3/2)^u-1$. Replace the argument $y$ of the test and weight by $2^p3^{-u}Z$, retaining $g(Z)$. This costs $O(K2^p/Y)$ in the sum. The new summand is a function of $u,Z$, bounded by $C/Y$ on the range in question, and it can be clipped to that bound elsewhere. IC (34a) with modulus three replaces the restricted sum by one third of the unrestricted one at cost $O_P(p^{-P}+2^p/Y)$. Undo the replacements and restore the integral. All errors other than $J^{-1}$ are $O_{P,\vartheta}(r^{-P})$ by $r\ge(a/2)\log_2 H$, $Y\ge H^{40\beta}$, $A\le H^\beta$. This establishes (9).

For $t\ge t_0$ iterate (9) along the random walk with independent steps $-1,\gamma-1$ of equal probability, stopping upon reaching a point below $t_0$. The drift is $-\sigma$, so the expected number of steps is at most $(t-t_0+1)/\sigma$, first stopping at bounded time and using the lower bound $t_0-1$. The expected number of visits to any unit interval is bounded by an absolute constant. After its first visit, a visit $j$ steps later requires the sum of the intervening increments to be at least $-1$, of probability $O(e^{-cj})$ by the drift. This proves the bound by the strong Markov property. The last height lies in $[t_0-1,t_0)$ and satisfies Lemma 1 with a translated test. Summing the errors by unit intervals gives
$$
       |I(t)|\ll_{P,\vartheta}
            H^{-c}+(1+t-t_0)/J+(\log H)^{1-P}
                         \quad(t\ge t_0,\ P>1).                 \tag{10}
$$
If $t<t_0$ and $K\le 2^t H^a,\ 2^t\ge H^{30\beta}$, Lemma 1 applies directly. This is why (9) only needs the scalar comparison down to a gap proportional to $\log H$.

## 3. The rotation at a polylogarithmic height

Let $\displaystyle P_J F=J^{-1}\sum_{j=0}^{J-1} F\circ R^j$. Given $D>0$, choose a constant $B_0>1$ sufficiently large depending on $D$, and put $T_0=(\log H)^{B_0}$. For $T_0\le h\le 3T_0,\ J\ge H^{3/8}$, we claim
$$
                       \|P_J F_h-\bar g\|_2
                               \ll_{D,\vartheta}(\log H)^{-D}. \tag{11}
$$
The angular mean of $F_h$ is $\bar g+O_\vartheta(h^{-1/32})$ by DR (3) and partial summation, since $\log_2 A=o(h)$. This covers the constant term by taking $B_0>32D$.

To bound the squared norm of the nonconstant part, decompose the nonzero frequencies into smooth dyadic bands $K=2^j,\ j\ge0$, using real nonnegative multipliers $\chi(k/K)$ supported on $1/2\le |k/K|\le2$, summing to one. One may take $\chi(x)=\eta_0(x)-\eta_0(2x)$ with a smooth even cutoff equal to one on $[-1,1]$ and decreasing to zero by 2. Write $D_K$ for this multiplier. The convolution kernel has $L^1$ norm $O(1)$, and its mean-zero primitive has $L^1$ norm $O(K^{-1})$. These follow by periodizing the inverse Fourier transforms of the fixed smooth functions $\chi(x)$ and $\chi(x)/(2\pi i x)$ at scale $K$. The contribution of each band to the squared norm is
$$
        \langle F_h,\Psi_K\rangle,\qquad
               \Psi_K=P_J^* P_J D_K F_h .
$$
After division by an absolute constant, $\Psi_K$ satisfies (4), since $P_J$ commutes with translations and the difference of adjacent rotation averages costs at most two summands divided by $J$. Every contribution is nonnegative.

For $K<H^{40\beta}$ use the bound $C K^{14}/J$ for the rotation multiplier on that band, by the geometric sum and the Diophantine estimate. Since $560\beta<3/8$, the total contribution is $O(H^{-c})$ by Parseval. For $K>2^h H^a$ the bounded variation $O(2^h)$ of $F_h$ and the primitive bound give $O(2^h/K)$ per band, and the sum is $O(H^{-a})$. In the remaining $O(T_0)$ bands, use (10) at $t=\eta=h$ or the direct estimate immediately following it. Taking $P>B_0+2D+3$ controls the sum by $O_{D,\vartheta}((\log H)^{-2D})$, proving (11).

## 4. Completion of the theorem

Choose $B_0$ also large enough that $B_0\min(a_4,1/128)>D+1$, with $a_4$ from FM (12). From a starting height $H_0\in[H^{3/4},4H]$ take the FM §8.1 iteration to the first height $h\le 3T_0$, which is at least $T_0$ for large $H$. All intervening heights satisfy the drift condition for FM (12) since $\log_2 A=o(T_0)$. For any dyadic $J_0\in[\sqrt{H_0},H_0^{17/32}]$, the proof of FM (26) gives
$$
        \|P_{J_0}(F_{H_0}-F_h)\|_2
          \ll_\vartheta T_0^{-a_4}+T_0^{-1/128}
                                 +(\sqrt{H_0}/J_0)^{1/4}.
$$
Here the chosen shorter dyadic averaging length at each height divides $J_0$. Apply (11) with the full $J_0$. The result for $P_{J_0} F_{H_0}-\bar g$ has error $O_{D,\vartheta}((\log H)^{-D}+(\sqrt{H_0}/J_0)^{1/4})$.

Return to the averaging length $K$ in the theorem. If $K/\sqrt H$ is bounded the displayed claim (2) is immediate. Otherwise choose $J_0$ the largest dyadic integer at most $\min(H^{17/32},(K\sqrt H)^{1/2})$. Split into consecutive blocks of $\lfloor\sigma J_0\rfloor$ terms and a shorter remainder. Full blocks have starting heights in $[H,(1+\gamma)H]$ and allow the preceding estimate once $K/\sqrt H$ exceeds a sufficiently large absolute constant. FM (11) converts from angular to row averages at additional $L^2$ cost $O((J_0/H)^{1/4}+J_0^{-1/2})$ by boundedness. The remainder costs $O(J_0/K)$. This proves (2) and the same bound with the original $A$ at heights in $[H^{3/4},2H]$, by using the common stopping scale $T_0$ and the corresponding starting height in the choice of $J_0$.

In FM §8.2 the errors preceding (27), other than ties, have a power saving in $H$. Its Gaussian average is approximated by a probability mixture of consecutive blocks at heights comparable to $H^{1-\min(\omega/4,1/64)}$ with block length divided by the square root of that height at least a fixed power of $H$. Use (2) on each block with its probability weight. This replaces the error in FM (27) by $O_{b,\omega,D,\vartheta}((\log H)^{-D})$. The harmless shift of initial height by $\gamma\min_i j_i=o(H)$ is allowed, decreasing $c_*$ once. Telescoping the product proves (3). For the discrete version apply the same bound on each row to signed tests of the marks, then average over independent signs as in FM §8.3. Cauchy–Schwarz on at most $A+1$ coordinates gives precisely the stated additional factor. $\square$
