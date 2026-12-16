# Rapid logarithmic Fourier decay for curved Collatz phases

16 December 2026 · Research manuscript

Use $T(2x)=x,\ T(2x+1)=3x+2$, counting odd inputs before date $k$ by $u_k(x)$. At the first entry into a fixed nonempty finite set $E$ through $a\in E$, write $c_x=3^{u_k(x)}2^{-k}$ and $y=xc_x$. Set $c_x=0$ in all other cases. The first-entry measure $\nu=\nu_{E,a}$ in this coordinate is the measure in [All dates](all-dates.md), AD (2), transported by $B\mapsto a-B$. On entry $c_0a\le xc_x\le a$ for an absolute $c_0>0$ by AD §8. Here $c_0$ is a lower bound. Write $M_a$ for the full visit measure of [Integer clocks](integer-clocks.md), IC, in the same coordinate, and put $\gamma=\log_2 3,\ \sigma=1-\gamma/2$.

**Theorem.** Let $b$ be a bounded Lipschitz amplitude and $\Phi$ real and $C^2$ on a neighborhood of $[c_0a,a]$, with $|\Phi''|$ bounded below there by a positive constant. For every $D>0$,
$$
       \boxed{\displaystyle
        \left|\int b(y)e^{i\xi\Phi(y)}\,\nu(dy)\right|
             \ll_{D,E,a,b,\Phi}(\log(2+|\xi|))^{-D}.}              \tag{1}
$$
The first derivative is allowed to vanish. In particular the Fourier transform of the law of $\log y$ has this bound. For $M_a$ the same logarithmic phase bound holds with $b=1$, or with $b$ bounded Lipschitz on $[0,a]$. For the normalized correction law $F_a$, $3\nmid a$, this gives the bound for $\log(a-B)$. We do not obtain power decay in $|\xi|$ for these limiting measures.

The input at high log sizes is the scalar comparison IC (34a) at modulus three, as used in [Density rate](density-rate.md), DR §2, and [Terminal Fourier estimates](terminal-fourier.md), TF. At the starting size we use the finite-label count [Clock multiplicity](clock-multiplicity.md), CM (4), the phase estimate in [Exceptional slopes](terminal-slopes.md), ES (2), and [Record cuts](record-cuts.md), RC (15). The proof of ES (2) is recalled below. No intersection theorem is needed. These inputs and this argument are research manuscripts without external review or formal verification.

## 1. The phase estimate at a fixed large size

Use $|\xi|=2^H,\ X=2^{H+d}$, with
$$
     d=\delta H,\qquad \delta=1/100000,\qquad
     m=\lfloor H/4\rfloor,\quad M=2^m,\quad
     v=\lfloor m/500\rfloor,\quad L=2^v .
$$
For every interval $I\subseteq[X/2,4X]$ we will show, with some $\epsilon>0$,
$$
  \left|\sum_{x\in I\cap\mathbb Z} c_x b(xc_x)
                               e^{i\xi\Phi(xc_x)}\right|
                          \ll 2^{-\epsilon H}.                    \tag{2}
$$
All terms with zero coefficient are interpreted as zero. Constants may depend on the fixed data. In particular $c_x\ll_a1/X$ on this range.

### 1.1. The number of coefficients to consider

For each fixed $0<\tau<1/10$, outside $O_\tau(X2^{-c_\tau H})$ inputs there are at most
$$
                         O_\tau(H^2 2^{\tau H})                   \tag{3}
$$
possible positive values of $c_x$. To see this put $V=2^{\tau H}$. Except on the stated set, the first passage to $[1,V]$ occurs within $C_\tau H$ shortcuts, allowing only $O_\tau(H^2)$ pairs of time and count there. At each of the at most $V$ possible positions, the future either gives a fixed additional pair for entry through $a$ or gives no such entry. This needs no upper bound on the remaining time.

Here is a direct passage estimate. Use log levels starting at $\log_2(4X)$, decreasing by a factor $1/1.001$ until at or just below $\tau H$. There are $O_\tau(1)$ levels. At a level $s$, test reaching the next level within $r=\lceil s/8\rceil$ steps. For integers counted uniformly in the candidate interval $(2^{s-1},2^s]$, the bad fraction is $O(2^{-cs})$. Indeed, except for this cost the $r$-letter word has $3^{u_r}2^{-r}\le 2^{-r/8}$ and affine correction at most $2^{s/2}$, by the binomial bound, the bounded square-root moment of the correction and counting modulo $2^r$. Then $T^r x\le 2^{s-r/8}+2^{s/2}<2^{s/1.001}$ for large $s$. For the initial interval $[X/2,4X]$ apply the same test at the top directly. At all later levels the first crossing from above is a strict record in the candidate interval, by halving. The inputs here start above the first lower level for large $H$, since the drop of log size grows linearly in $H$. RC (15) transfers the candidate estimates to the original inputs with an exponentially small cost at every level. Summing the step budgets and the errors proves (3).


### 1.2. Cancellation on the classes

The label $\mathscr L_m(x)=(u_m(x),T^m x)$ determines $c_x$ throughout the interval, since there can be no entry before time $m$ by halving. Partition the integers in $[0,M)$ into aligned subblocks $B$ of $L$ points. In each $B$ let $\mathcal P_B$ be the partition by equal labels $\mathscr L_m$. These partitions repeat after any integer translation by a multiple of $M$, since at a fixed count $u$ the position changes by the corresponding multiple of $3^u$. For $e(r)=\exp(2\pi i r)$ set
$$
    G_m(\alpha)=M^{-1}\sum_B\sum_{A\in\mathcal P_B}
                      \left|\sum_{x\in A}e(\alpha(x-\min B))\right|.
$$
The following bounds are ES (2):
$$
     0\le G_m\le1,\qquad \operatorname{Lip}(G_m)\le2\pi L,
                  \qquad\int_0^1G_m^2\ll\sqrt m/L .             \tag{4}
$$
Indeed CM (4) with $b=v,\ n=2v,\ t=m$ bounds the average number of classes per subblock by $O(\sqrt m)$. By Cauchy–Schwarz over classes and Parseval on each class, the integral is at most the total number of classes divided by $M$.

Take $\tau=1/100000$ in (3) and discard every coefficient not in its list, at cost $O(2^{-c_\tau H})$ in (2). Retain **all** members with a listed coefficient, so that the retained indicator is constant on each label class. Remove the two possible partial $M$-blocks at cost $O(M/X)$. On a full block $[z,z+M)$, $M\mid z$, write
$$
                     \alpha_c(z)=\xi c\Phi'(zc)/(2\pi).
$$
For a listed coefficient $c$ used on this block, replace $b(xc)$ by $b(zc)$ and linearize the phase at $zc$. The sum of the absolute errors over all retained inputs is
$$
                    O(M/X+|\xi|(M/X)^2).
$$
The linearized sum for this $c$ on the block is bounded by $C(M/X)G_m(\alpha_c(z))$. Each contributing class has one coefficient, and its constant phase and amplitude can be taken outside its exponential sum.

For fixed $c$ it suffices to sum this nonnegative bound on all full blocks whose $zc$ lie in a fixed slightly larger interval about $[c_0a,a]$, still inside the given neighborhood with curvature bounded away from zero. Indeed $c\asymp_{a,c_0} X^{-1}$ whenever it occurs. On this interval of $z$'s the function $\alpha_c$ is monotone with
$$
          |\alpha_c'(z)|\asymp |\xi|/X^2=2^{-d}/X.
$$
It ranges over an interval of length $O(2^{-d})$. By (4) the sum of $(M/X)G_m(\alpha_c(z))$ is bounded, up to $O((1+L)M/X)$, by the corresponding integral with $dz/X$, by the Lipschitz bound on each block. The integral is
$$
            \ll 2^d\int_{\mathcal I_c} G_m(\alpha)\,d\alpha
             \ll 2^{d/2}m^{1/4} L^{-1/2}                       \tag{5}
$$
by Cauchy–Schwarz, where $|\mathcal I_c|\ll 2^{-d}$. This estimate allows the derivative to pass through zero. Summing (5) and the discretization cost over (3) still gives a negative exponential in $H$, since $v=H/2000+O(1)$ and $\tau+\delta/2<1/4000$. This proves (2).

For $\Phi(y)=\ln y$ the phase is the sum of $\xi\ln x$ and $\xi\ln c$, so the linearized frequency $\xi/(2\pi z)$ is common to all the classes on the block. In that case the proof of (2) can omit §1.1 entirely, factoring out the constant on each class and using (5) just once.

## 2. Passing to the limiting measure

Set $A(y)=b(y)e^{i\xi\Phi(y)}$, $g(x)=xc_x A(xc_x)$, $f(s)=g(\lfloor2^s\rfloor)$ for $x\ge1$ or $s\ge0$, with zero values on missing entries and $f(s)=0$ for $s<0$. For each fixed $\xi$, AD (20) gives the natural mean $p_g=(\sigma\ln2)^{-1}\int A\,d\nu$. For
$$
       E_f(s)=\tfrac12\int_{s-1}^s f(w)\,dw
                      -\tfrac12\int_s^{s+\gamma-1} f(w)\,dw
$$
one has $E_f(s)\to\sigma p_g$ by partial summation. At $s=H+d$, (2) and integration on the log cells give $E_f(s)=O(2^{-\epsilon H}+X^{-1})$.

For $D'\ge d$, $s=H+D'$ and any $J\subset[s,s+1]$, we have for every $A_0>0$
$$
                     \left|\int_J E_f'(w)\,dw\right|
                            \ll_{A_0}(1+D')^{-A_0}.             \tag{6}
$$
Here is a verification uniform in the growing frequency. Put $X'=2^s,\ I=2^J$. The exact even and odd relations $c_{2x}=c_x/2,\ c_{(2x-1)/3}=3c_x/2$ on the relevant ranges give the first line of TF (12) with error
$O((1+|\xi|)/X')$, by the Lipschitz bound for $A$. Thus we need to control
$$
                \sum_{x\in 3I/2}
                       (3{\bf1}_{x\equiv2\bmod3}-1)c_x A(xc_x).
$$
Take $q=\lfloor D'/4\rfloor$, write $Y=T^q x,\ u=u_q(x)$. We have
$$
      c_x=3^u2^{-q}c_Y,\qquad
       |x-2^q3^{-u}Y|\le 2^q ,
$$
since the early positions exceed $\max E$, and deleting the even steps bounds the correction by $(3/2)^u-1$. Consequently the last sum changes by $O(2^{q-D'})$ when $A(xc_x)$ is replaced by $A(Yc_Y)$. The new summand apart from its centered weight is a function of $u,Y$ bounded by $C/X'$ on the range. It can be clipped to that bound elsewhere. IC (34a) with modulus three gives $O_{A_0}(q^{-A_0}+2^q/X')$, proving (6).

Summing (6) from $H+d$ to infinity with $A_0>D+1$ proves (1). The positive fraction $d/H$ is fixed, so no exponent is lost in the final choice of $D$.

For a full visit at a nonperiodic $a$, take $E=\{a\}$. At a periodic $a$ write $w=3^{u_p(a)}2^{-p}<1$ for its lap multiplier at the least positive return $p$. By AD (2), $M_a$ is the sum of $w^j(y\mapsto w^jy)_*\nu$ over $j\ge0$. For $\ln y$ the change in phase is constant on each piece, the amplitudes $b(w^jy)$ have a uniform Lipschitz bound and the weights are summable. This proves the full visit assertion. $\square$
