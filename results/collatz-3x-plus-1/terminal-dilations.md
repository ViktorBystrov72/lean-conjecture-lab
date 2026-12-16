# Which dilations of real Collatz measures overlap?

16 December 2026 · Research manuscript

Let $T(2n)=n$, $T(2n+1)=3n+2$, and let $u_j$ be the number of odd inputs in the first $j$ steps. Put $\gamma=\log_2 3$, $\sigma=1-\gamma/2$. Use the coordinate $y=a-B$ for the affine correction $B$ on arrival at $a$. Write $M_a$ for the full visit measure and $\nu_a=\nu_{E,a}$ for the first-entry measure of a fixed finite set $E$ through $a\in E$, as in [Real correction measures](terminal-density.md), TD. Put $\mathcal S_t\mu=t(y\mapsto ty)_*\mu$ for $t>0$.

**Theorem 1.** For every fixed real $t>0$ and all $a,b\in E$,
$$
                  \boxed{\nu_a\perp\mathcal S_t\nu_b
                             \quad\text{if }a\ne b\text{ or }t\ne1.}       \tag{1}
$$
Thus a nonzero first-entry measure is mutually singular with every nontrivial dilation of itself. There is no Diophantine condition on $t$.

**Theorem 2.** Take any two positive integers $a,b$ and any real $t>0$. A nonzero overlap of $M_a$ and $\mathcal S_t M_b$ is possible only in one of the following two cases, which give the indicated inclusions of measures.
$$
 \begin{array}{lll}
 T^j a=b,\quad t=2^j3^{-u_j(a)}, &j\ge0, &
                           M_a\le\mathcal S_t M_b,\\
 T^j b=a,\quad t=3^{u_j(b)}2^{-j}, &j>0, &
                           \mathcal S_t M_b\le M_a.
 \end{array}                                                        \tag{2}
$$
In each inclusion the entire smaller measure is the common part. There is a nonzero overlap in the first case if $3\nmid a$, and in the second if $3\nmid b$. Outside these cases the measures are mutually singular. In particular for $3\nmid x$, $x>2$, among **all real** $t>0$ the only possible overlap between $M_x$ and $\mathcal S_t\nu_{\{1\},1}$ is at $t=2^j3^{-d}$ for the clocks $(j,d)$ of the first arrival at 1. There the whole of $M_x$ is included. Section 6 gives the circle version.

The assertions concern each fixed comparison separately. They give no common separating set for an uncountable set of scales. They do not exclude a nonempty intersection of closed supports.

**Proof strategy and inputs.** [Separation by an early meeting](terminal-separation.md), TS, proves (1) for $t\in\Gamma=2^{\mathbb Z}3^{\mathbb Z}$. We keep its local comparison of first-entry clock masses. Outside $\Gamma$ the early count of one competitor becomes independent in the limit of the meeting of two reference counts, even at an identical initial count. For rational scales this follows by extending the Fourier argument of [Parity spectra](shift-spectrum.md), SP, to odd multipliers. For irrational scales two elementary discrepancy estimates suffice on a subsequence of resolutions. The observations made before the meeting must also allow an upper bound for the competitor's *later* entrance probability. We prove this separately. The inputs to TS and SP, including the arithmetic estimates using Tao's published work, are specified there. The geometric consequences in §6 use [The closed set of inverse values](terminal-carrier.md), TC. The project arguments are paper proofs without external review or formal verification.

## 1. Comparing two octaves at different scales

Suppose $t\notin\Gamma$. Write $s=2^j/t$ with a fixed integer $j$. For $t$ rational take $j$ so that $s=A/B_0$ in lowest terms has both numerator and denominator odd. For $t$ irrational take $j=0$. Interchanging $a,b$ and inverting $t$ preserves the problem, so an orientation can be chosen before assuming an overlap.

We use the notation and order of limits of TS §§2–5, restating the comparison to specify the changes. Suppose there is a Borel set $D$ and a finite $C\ge1$ such that
$$
       {\bf1}_D\nu_a\le C\mathcal S_t\nu_b,\qquad
       s_0=\lambda_a(D)>0,\qquad
       \lambda_z(dy)=\frac{\nu_z(dy)}{\sigma\ln 2\,y}.
$$
Such a restriction exists for any nonsingular overlap. Approximate $\mathbf1_D$ in $L^1(\lambda_a)$ by $0\le g\le1$ continuous on $[0,a]$, extended constantly beyond the endpoints.

Take $h$ visible bits after the leading 1 in an octave of height $N$, $r=N-h$, and $P$ uniform on the integers $[2^h,2^{h+1})$. Let $w^a_{k,d}(P)$ be the probability of first entry into $E$ through $a$ with clocks $(k,d)$ on a uniform integer in $J_P=2^r[P,P+1)$. The superscript $a,g$ adds the weight $g(x3^d2^{-k})$. For the second system let $w^{b,s}_{k+j,d}(P)$ use a uniform integer in $sJ_P$ and first entry through $b$ with clocks $(k+j,d)$. Use zero for inadmissible indices. Set
$$
 \begin{split}
 G(k)&=\frac{2\sigma^{3/2}}{\gamma\sqrt N}(k-N/\sigma),
                  \qquad \theta=\sqrt{h/N},\\
 H_{N,h}&=\mathbb E_P\sum_{|G(k)|\le1,\ d}
          \big(w^{a,g}_{k,d}-Cw^{b,s}_{k+j,d}\big)_+ .
 \end{split}
$$
For each fixed $h$,
$$
             \limsup_{N\to\infty}H_{N,h}
                          \le\int_{D^c}g\,d\lambda_a.             \tag{3}
$$
Indeed, if $z=k-\gamma d-N$ and $I_P=2^{-h}[P,P+1)$, the interval of terminal values in the second system is $s2^{-j}2^{-z}I_P=t^{-1}2^{-z}I_P$. Division by the number of starts in $sJ_P$ uses $s2^r+O(1)$. The interval density for this system is therefore the density of $\mathcal S_t\nu_b$ over $2^{-z}I_P$. The fixed change of $k$ has vanishing effect on the central Gaussian factor. Thus TS (6)–(8) apply exactly as there.

Use windows $(G(k)-g_i)/\theta\in I=[-1/2,1/2)$, $g_i=i\theta$, $|g_i|\le1/2$. Fix $L>1$ and take the common cut from TS (9),
$$
 \begin{gathered}
 B=h^{3/4},\qquad
 S=\left\lfloor\frac{r+\gamma\sqrt N\,g_i/(2\sqrt\sigma)-B}{\sigma}\right\rfloor,
 \qquad \alpha=S/2+\sqrt N\,g_i/(2\sqrt\sigma),\\
 \xi(u)=2\sqrt\sigma(u-\alpha)/\sqrt h,\qquad
 \mathcal I=\{u\in\mathbb Z:|\xi(u)|\le L\},\qquad u_0=\min\mathcal I,\\
 \pi(u)=2^{-S}\binom Su,\qquad
 L_u=2^{r-S}3^u,\qquad H_u=h+\log_2 L_u.
 \end{gathered}                                                   \tag{4}
$$
The model in each system gives mass $\pi(u)$ to each $u\in\mathcal I$ and starts at date $S$ with count $u$. The starting positions are uniform integers on $L_u[P,P+1)$ and $sL_u[P,P+1)$, respectively. Denote the resulting clock masses by $\widetilde w^a,\widetilde w^{b,s}$.

We take $N\to\infty$ at fixed $h$, followed by $h\to\infty$, allowing the latter limit along a subsequence. Both systems satisfy TS (10)–(11), and the second satisfies TS (12). To see this, the new factor $s$ changes every log length by the same fixed constant. In TS §3 the log length before discarding a ternary class is $B+\sigma(S-l)+O((B+\sigma(S-l))/16)+O_s(1)$ at a good count at date $l$. It therefore exceeds $7(B+\sigma(S-l))/8$ for large $h$, with the same delay and class removal estimate. The final octave averaged over $P$ has height $H_u+\log_2 s$ up to $O_s(1/L_u)$ in total variation. The normalized center shifts by
$$
          \frac{2\sqrt\sigma}{\gamma\sqrt h}(\log_2 s-\sigma j)=o(1).
$$
In the true second system the $O(1)$ errors in the sizes of the cells give total variation $O_s(2^{-r})$ under averaging over $P$. These changes preserve both the true total and the modeled total used in TS (12).

With $\ell=(k,d)$ put $g_\ell=g(2^rP\,3^d2^{-k})$. By TS (16) we may lower bound $H_{N,h}$ by
$$
        \mathbb E_P\sum_i\sum_{\ell\ \mathrm{in\ window}\ i}
            (g_\ell\widetilde w^a_\ell
                      -C\widetilde w^{b,s}_{\ell+(j,0)})_+          \tag{5}
$$
up to a loss of limsup at most
$$
    C\mathcal G\|\lambda_b\|\int_{|\xi|>L}\Pr(\xi+Z\in I)\,d\xi,
    \qquad Z\sim N(0,1),\quad
    \mathcal G=\int_{-1/2}^{1/2}\varphi(z)\,dz,                     \tag{6}
$$
where $\varphi$ denotes the standard normal density. For the first collection uniform continuity allows replacing its weight by $g_\ell$ before applying the count comparison.

## 2. The information needed about a competitor

In each window, introduce a single real $U$ uniform in $[2^{H_{u_0}},2^{H_{u_0}+1})$. This induces the prescribed uniform $P=\lfloor U/L_{u_0}\rfloor$. Put
$$
 X=\lfloor U\rfloor,\quad X'=\lfloor sU\rfloor,\qquad
 A_u=3^{u-u_0}X,\quad A'_u=3^{u-u_0}X'.
$$
These are reference positions with initial count $u$ at time $S$. Put $q=\lfloor\rho h\rfloor$, $m=\lfloor\alpha_0 h\rfloor$, where $0<\alpha_0\le1/8$ is fixed and $\rho>0$ will be sufficiently small. Write
$$
 v=\sigma\rho,\qquad
 \xi'_u=\xi(u)+2\sqrt\sigma\,\frac{u_q(A_u)-q/2}{\sqrt h},\qquad
 \xi''_u=\xi(u)+2\sqrt\sigma\,\frac{u_q(A'_u)-q/2}{\sqrt h}.
$$
For either system a draw of the modeled position at count $u$, independently of $U$ given $P$, has the same label as its reference after $q$ steps except with probability $o(1)$ averaged over $P,U$ and the draw. Indeed the offset is at most $2\max(1,s)L_u$ for large $h$ and each offset has conditional probability $O_s(1/L_u)$. The marginal low bits of each reference are uniform up to exponentially small variation, by the fixed scaling, the length of the octave and the odd multiplier. TS (2), summed as in TS §4, gives $O_s(\sqrt{B/q})+o(1)$. All positions stay above $2^{h/2}$ through $q$ by halving. The use of floors in $X,X'$ alters the unscaled reference start $2^S3^{-u_0}X$ relative to its prefix interval by at most $2^r/L_{u_0}$ at an edge. This has vanishing effect on $g_\ell$.

Fix $1<R<L$ and take the two counts nearest $\xi=-R,R$ in the first system. Let $\mathcal C$ be the event that their labels agree at $q$ and the common coordinate $\xi'$ is in $[-1,1]$. The first system marginally is exactly the early experiment of TS §4 up to vanishing variation. Thus $\Pr(\mathcal C)\to p_R>0$, depending only on $\rho,R$. An interior count with limiting coordinate in $(-R,R)$ shares the common label on $\mathcal C$ up to probability $o(1)$. If $\ell_X$ denotes the first-entry clock pair of the common continuation, let $\mathcal A_X$ be $\mathcal C$ with entry through $a$ in the chosen window. Take an arbitrary value of $\ell_X$ where undefined. For $\int g\,d\lambda_a\ge s_0/2$,
$$
             \liminf\mathbb E[{\bf1}_{\mathcal A_X}g_{\ell_X}]
                                \ge c_1s_0p_R                     \tag{7}
$$
by TS (18), choosing $\rho$ sufficiently small. This lower bound uses only the marginal experiment for $X$. One may use $m=\lfloor h/8\rfloor$ in that marginal regardless of the choice of $\alpha_0$ for the second system.

Let $\mathcal B_u$ denote entry from $A'_u$ through $b$ in the shifted window, meaning $(G(k'-j)-g_i)/\theta\in I$ for its augmented time $k'$. We will show on a subsequence, uniformly along sequences of counts with $\xi(u)\to\xi$, that
$$
                  \limsup\Pr(\mathcal C,\mathcal B_u)
                         \le C_2 p_R e^{-c_2\xi^2}.              \tag{8}
$$
The positive constants on the right can be chosen independently of $L,R,\xi$. There is **no** restriction to exterior counts. It suffices to have the joint limit
$$
      ({\bf1}_{\mathcal C},\xi''_u)\ \Longrightarrow\
              (J,\xi+\sqrt v Z),\qquad J\sim{\rm Bernoulli}(p_R),
                          \quad J,Z\ \text{independent},           \tag{9}
$$
and, given early information $\mathcal F$ determining both variables on the left,
$$
                 \Pr(\mathcal B_u\mid\mathcal F)
                       \le C_3 e^{-c_3(\xi''_u)^2}+o(1)           \tag{10}
$$
uniformly on bounded ranges of $\xi''_u$. Indeed first restrict to a compact range and then use marginal tightness to remove it at fixed $L$. A Gaussian integral gives (8). Neither (9) nor (10) involves any conditioning on success of the first system.

For both cases write $k_0=u-u_0$, $w=u_q(A'_u)$,
$$
             Q=3^{k_0+w},\qquad
             H'=H_u+\log_2 s-q+\gamma w .
$$
For small $\rho$ we have $H'>h/2$. On any fixed compact range of $\xi''_u$,
$$
    H'/h\longrightarrow1-v,\qquad
    \frac{G(S+q+H'/\sigma-j)-g_i}{\theta}
                            =\xi''_u+O_{s,j}(h^{-1/2}).
$$
On a uniform integer in the octave $I'=[2^{H'},2^{H'+1})$, the remaining entry test therefore has probability at most $C_4e^{-c_4(\xi''_u)^2}+o(1)$ by TS (8), with absolute main constants. The test is a function of the label after $m$ more steps because all starts in this octave stay above $E$ through that delay. This will be the unrestricted test for (10).

## 3. Rational scales and mixed odd multipliers

### 3.1. Mixed signs on fair digits

Fix an odd rational unit $\zeta=A/B_0>0$ outside $3^{\mathbb Z}$. For two affine positions in a common variable with fair low bits, take initial odd coefficients $B_0 3^{a_1}$ and $A3^{a_2}$, with arbitrary integer offsets and initial counts $a_1,a_2$. Suppose $|a_2-a_1|\le K_0\sqrt h$ for any fixed $K_0$. Write $G_l^*$ for the signed second count minus the first including these initial counts, and $Z_l$ for the product of the two parity signs at step $l$. There is an unbounded sequence of resolutions $h$, depending only on $\zeta$, for which
$$
            \max_{k\le q}\left|\sum_{l<k} Z_l\right|
                                       =o_{\mathbb P}(h).        \tag{11}
$$
The assertion is uniform under the stated bound, even at a zero count gap.

To select the sequence let $V(j)=v_2(\zeta3^j-1)$ for $j\in\mathbb Z$. Every value is finite. For $b\ge3$ the set $\{j:V(j)\ge b\}$ is empty or a single class modulo $2^{b-2}$, since three has order $2^{b-2}$ modulo $2^b$. Along a sequence $h\to\infty$ we have
$$
                       \max_{|j|\le h} V(j)=O(\log h).          \tag{12}
$$
If the values are unbounded, take increasing records $b=V(j_*)$ as $|j|$ increases, with a maximum taken at each radius, and set $h=\lfloor2^{b/2}\rfloor$. If $|j_*|>h$, all the values in range are smaller. Otherwise there is at most one integer in $[-h,h]$ with valuation at least $b$, by the spacing of the class. Bounded valuations allow all large $h$.

Let $\mathcal F_l$ expose the first $l$ bits of the common variable. Given them, the positions have the form $Y,\zeta3^{G_l^*}Y+c$ with $Y$ uniform on all required binary levels and a known two-adic $c$. For the delay $d_0=\lfloor(\log_2 h)/16\rfloor$ let $F$ be the parity sign after $d_0$ steps, with Fourier transform on the group of order $2^{d_0+1}$ as in SP §1. Then
$$
 \left|\mathbb E(Z_{l+d_0}\mid\mathcal F_l)\right|
     \le b(G_l^*),\qquad
 b(j)=\sum_\eta|\widehat F(\eta)|\,|\widehat F(\zeta3^j\eta)|.   \tag{13}
$$
All multiplications of frequencies use odd units in this group. The function $b$ lies in $[0,1]$, has period $P_0=2^{2d_0}$, and for $0\le i\le\lfloor d_0/2\rfloor$,
$$
      \frac{2^i}{P_0}
      \sum_{\substack{j\bmod P_0\\j\equiv r\bmod 2^i}} b(j)
                                    \ll d_0^{-1/2}                \tag{14}
$$
uniformly in $r$. Indeed averaging within each orbit $O$ of multiplication by $3^{2^i}$ on the odd frequencies gives the product of the sums of $|\widehat F|$ over $O$ and $\zeta3^r O$, divided by $|O|$. The map on orbits is a permutation preserving sizes. Cauchy–Schwarz and SP (5) give (14). In particular the estimate is uniform over the shifted classes needed for (12).

At an inactive step, meaning equal parities, the count gap stays fixed at $j$ and the offset changes to $c/2$ or $(3c+1-\zeta3^j)/2$ with equal probabilities. Inactivity is exactly $c$ even. As in SP (7), its binary valuation capped at $V(j)$ decreases by one whenever positive below the cap and with probability at least $1/2$ at the cap. Thus the expected duration through the next active step is $O(1+V(j))$ conditionally on any history of entrance. The successive active signs form a simple symmetric walk by using an independent sign at every active step, whose type is known before the fresh bit. For $q\le h$ its expected number of visits to any given level through $q$ moves is $O(\sqrt h)$ by the maximum binomial mass. Truncation in calendar time can only remove visits. Consequently
$$
           \mathbb E\#\{l<q:G_l^*=j\}\ll\sqrt h(1+V(j)).
$$

For each fixed $K$ we have along (12)
$$
       \sum_{|j|\le K\sqrt h}(1+V(j))b(j)=o_K(\sqrt h).
$$
Indeed the first $\lfloor d_0/2\rfloor$ indicators of $V(j)\ge i$ can be averaged separately over complete periods by (14), with mean contributions $O(2^{-i}d_0^{-1/2})$, allowing absolute factors for $i\le2$. The remaining indicators are bounded by $O(\log h)$ on a single class of density $O(2^{-d_0/2})$. The two partial periods cost $O(P_0\log h)=o(\sqrt h)$. The signed gap is a martingale with increments bounded by one, so its probability of exiting this range before $q$ can be made uniformly small as $K\to\infty$ with $K_0$ fixed. The visit estimate and Markov's inequality show that $\sum_{l<q} b(G_l^*)=o_{\mathbb P}(h)$.

Finally the centered differences $Z_{l+d_0}-\mathbb E(Z_{l+d_0}\mid\mathcal F_l)$ form martingale differences on each residue class of $l$ modulo $d_0+1$. The sum over the classes of their maximal partial sums in absolute value has expectation $O(\sqrt{h(d_0+1)})$ by the quadratic maximal inequality and Cauchy–Schwarz. The first $d_0$ signs cost at most $d_0$. This proves (11).

### 3.2. Early independence and the remaining progression

For rational $s=A/B_0$ as in §1, put $U=B_0(Z_0+f)$ with integer $Z_0$ and $0\le f<1$. Given $f$, $Z_0$ is uniform on a consecutive interval of integers of length $2^{H_{u_0}}/B_0+O(1)$, and
$$
     X=B_0Z_0+\lfloor B_0f\rfloor,\qquad
     X'=AZ_0+\lfloor Af\rfloor.
$$
The first $q$ bits of $Z_0$ are fair up to exponentially small total variation uniformly in $f$. For (9) use the three parity drivers at the two extremes of the first system and the single count of the second. Continue the right extreme with independent signs after its first count tie with the left one, leaving the left driver and the competitor unchanged. The diagonal predictable variations for the signs are elapsed times. Up to the tie the two extremes have accumulated cross variation $o_{\mathbb P}(h)$ uniformly by SP (1). Both mixed cross variations have the same bound by (11), stopping the one for the right extreme at the tie. Indeed at each step the product of the actual signs is already known from the past. The common offset $u_0$ in all counts cancels from their differences.

The martingale limit argument of TS §4.2 now gives three independent Brownian drivers in the normalized coordinates up to time $v$. For the two extremes the event of a tie before $q$ agrees with contact for the continued drivers. The probability of a first contact exactly at the limiting horizon is zero, and a Brownian difference immediately crosses at first contact. The replacement of a count tie by equality of final labels at $q$ holds with error $o(1)$ as in TS §4.2, using only the marginal pair. Thus the limiting event $\mathcal C$ depends just on the first two drivers. This proves (9), also when the competitor starts at the same limiting coordinate as one of the extremes.

For (10) condition on $f$ and the first $q$ bits of $Z_0$. The remaining position $T^qA'_u$ is uniform on an arithmetic progression with odd step $A Q$ in the octave $I'$ up to endpoint changes and a translation. The linear part maps the endpoints to those of $I'$ up to $O_s(Q2^{-q})$ due to the floor, and the correction is at most $(3/2)^q$. Even allowing an extra $O_s(Q)$ for rounding the progression, this changes the law in total variation by $o(1)$ uniformly. Taking $\rho$ small relative to $\alpha_0$ ensures $A Q\le2^{\sigma m/8}$. Apply the second bound in TS (3) to the unrestricted test of §2, which proves (10).

## 4. Irrational scales

Here $s=1/t$. In this case joint uniformity of two short binary prefixes taken from the low end gives (9). It leaves a restricted set of higher digits of the second position. We control two different features of that restriction.

### 4.1. Two rotation estimates

There are an orientation $t$ or $1/t$, a fixed $0<\alpha_0\le1/8$, and an unbounded sequence of integers $h$ with the following property for every sufficiently small fixed $\rho>0$. Use $t$ for the chosen orientation, $m=\lfloor\alpha_0h\rfloor$, $q=\lfloor\rho h\rfloor$. On every consecutive interval of integers of length $D$, the discrepancy of the points $\{\omega z+\beta\}$ in $[0,1)$, tested on intervals, is $o(2^{-q})$, uniformly in $\beta$ and in the indicated lengths, in **both** ranges
$$
 \begin{array}{lll}
    \omega=t2^m,&D\ge2^{h/2},\\
    \omega=t,&D\ge2^{\sigma m/32}.
 \end{array}                                                     \tag{15}
$$
The discrepancy here is the supremum of the absolute difference between an empirical fraction and the interval length.

If $\|lt\|\ge c l^{-K}$ for every positive integer $l$ with fixed $K\ge1,c>0$, use this orientation and any $\alpha_0<1/(32K)$. For $\omega=t2^a$ with $a=m$ or $0$, pigeonholing its first $\lfloor\sqrt D\rfloor+1$ multiples and reducing the resulting fraction gives a coprime pair $p,d$ with
$$
       1\le d\le\sqrt D,\qquad
       |d\omega-p|\ll D^{-1/2},\qquad
       d\gg 2^{-a}D^{1/(2K)}.
$$
On each complete block of $d$ terms, measure distances from its own first phase. Every point is within $O(D^{-1/2})$ in circular distance of the corresponding point on a regular $d$-mesh. The final incomplete block costs $d/D$. This gives discrepancy $O(2^aD^{-1/(2K)}+D^{-1/2})$. Both ranges in (15) follow, for example for $\rho<\sigma\alpha_0/(1000K)$, on all large $h$.

Otherwise take reduced approximations $p_i/d_i$ with $d_i\to\infty$ and $|t-p_i/d_i|<d_i^{-K_i}$ for $K_i\to\infty$. At least one of numerator and denominator is odd. Passing to a subsequence and inverting the scale if necessary, we can take all $d_i$ odd, still with exponents tending to infinity because $t$ is positive and fixed. Set $\alpha_0=1/8$, fix $0<\eta<\sigma\alpha_0/128$, and use $h=\lfloor(\log_2 d_i)/\eta\rfloor$. The approximating rotations with either $a=m$ or $a=0$ have a complete regular mesh in every block of $d_i$ terms, since $(2^a p_i,d_i)=1$. Relative to the first phase in each block the error is at most $2^m d_i^{1-K_i}=o(2^{-h})$. The discrepancy is therefore
$$
                       O(1/d_i+d_i/D)+o(2^{-h}).
$$
This proves (15) for any $0<\rho<\eta/4$. The selected sequence and orientation precede the choice of $R,L$ and of the continuous test.

### 4.2. Low digits after the first observation

Set $sU=X'+f$ with $0\le f<1$, so $X=\lfloor t(X'+f)\rfloor$. Given $f$, $X'$ is uniform on the integers of a consecutive interval of length $s2^{H_{u_0}}+O(1)$. We have, uniformly in the residues $a_0,b_0$ and in $f$,
$$
 \Pr(X\equiv a_0\bmod 2^q,\ X'\equiv b_0\bmod 2^{q+m}\mid f)
                          =(1+o(1))\,2^{-2q-m}.                   \tag{16}
$$
Indeed write $X'=b_0+2^{q+m}z$. The condition on $X$ requires that
$$
          \left\{t2^m z+\frac{t(b_0+f)}{2^q}\right\}
                        \in 2^{-q}[a_0,a_0+1)
$$
using the least nonnegative residue $a_0$. The length of the range of $z$ exceeds $2^{h/2}$ since $H_{u_0}=h+B+O_L(\sqrt h)$. Apply the first part of (15). The error is small relative to the interval length. The marginal count for $b_0$ has vanishing relative rounding error, proving (16).

In particular the low $q$ bits of the two positions are independently uniform up to $o(1)$ in total variation, giving (9) by the one-system convergence and the binomial central limit theorem. For (10) let $\mathcal F$ specify $f$ and these two strings of $q$ bits. The following $m$ bits of $X'$ are fair up to $o(1)$ in total variation **conditionally**, by the uniform relative error in (16). As the coefficient of the remaining integer in $Y'=T^qA'_u$ is odd, the same is true of the low $m$ bits of $Y'$.

### 4.3. Short intervals under the conditional law

Let $W=2^{\lfloor\sigma m/16\rfloor}$ and choose $\gamma\rho<\sigma\alpha_0/32$ with strict slack. For every interval $J$ of length $2W+2$ the same conditioning satisfies
$$
                    \Pr(Y'\in J\mid\mathcal F)
                              \ll W\,2^{-H'}.                   \tag{17}
$$
Indeed write $X'=b_1+2^q z$ with $b_1$ fixed in $[0,2^q)$. The condition on $X$ now requires
$$
        \{tz+t(b_1+f)2^{-q}\}\in 2^{-q}[a_0,a_0+1).
$$
The map $z\mapsto Y'$ is affine with slope $Q$ on this class. The full range before imposing the condition on $X$ has length $s2^{H_{u_0}-q}+O(1)=2^{H'}/Q+O(1)$. The fraction satisfying it is $(1+o(1))2^{-q}$ by (15). For the numerator enlarge the preimage of $J$ to the full corresponding interval of parameters even if it extends beyond the original range. Its length is $(2W+2)/Q+O(1)$, at least $2^{\sigma m/32}$ for all large $h$ provided $\rho$ is sufficiently small. This follows from $\log_2 Q\le\gamma q+O_L(\sqrt h)$. The second part of (15) therefore bounds the numerator by $O(2^{-q}W/Q)$. This proves (17) with an absolute constant. The support of $Y'$ lies in $I'$ enlarged by $O((3/2)^q+Q)$ at the two endpoints, which is $O(W)$ on further decreasing $\rho$.

For clarity, (16) alone would give no upper bound for an arbitrary later entrance test. Let $F$ be that test from §2 and let $p$ be its probability on a uniform integer in $I'$. Apply TS (4) with radius $W$ using the conditional low digits just proved. Except on conditional probability $O(\sqrt\delta+m^{-1/2})+o(1)$, at least a fraction $\delta$ of the offsets in $[-W,W]$ preserve the label at $m$. An independent uniform offset in this interval gives a displaced integer of conditional mass $O(2^{-H'})$ per point by (17), with $O(W2^{-H'})$ probability beyond $I'$. Thus, uniformly for each $0<\delta<1/16$,
$$
      \Pr(F(Y')\mid\mathcal F)
        \ll \delta^{-1}(p+W2^{-H'})+\sqrt\delta+m^{-1/2}+o(1).
$$
The total variation error in the low bits enters additively. Optimizing as in TS (3) gives $O(p^{1/3})+o(1)$. The Gaussian upper bound of §2 proves (10), completing the irrational case.

## 5. A contradiction for every scale outside the group

The sequence of $h$ is fixed by §3 or §4. Choose $\rho>0$ sufficiently small for the preceding arguments and (7), before choosing $R,L$. In (5) select the single summand $\ell_X$ on $\mathcal A_X$ and use zero otherwise, just as in TS (17). In particular the masses being evaluated remain the unconditional model masses at the specified $P$. Expanding them by $u$ and drawing the modeled starting point independently given $P$ allows the reference replacement of §2 in each summand. Its total error per window is $o(\theta)$ at fixed $L$ by TS (10).

For the positive term retain only the counts with limiting coordinates strictly between $-R$ and $R$. They share the two extremes' label on $\mathcal C$ with vanishing average error. For the negative term retain only the requirement $\mathcal C$ on the first system, and require entry through $b$ somewhere in the shifted window for the second system. This upper bounds the subtracted quantity by (8), now summed over **all** input counts. The two Riemann sums of TS §5 and (6)–(8) give, along the selected resolutions,
$$
 \begin{split}
  \liminf_{h\to\infty}\liminf_{N\to\infty} H_{N,h}
  \ \ge\ &\mathcal G p_R
    \left(2R c_1 s_0-C C_2\int_{\mathbb R}e^{-c_2\xi^2}\,d\xi\right)\\
  &-C\mathcal G\|\lambda_b\|
                    \int_{|\xi|>L}\Pr(\xi+Z\in I)\,d\xi .       \tag{18}
 \end{split}
$$
Indeed all estimates apply along arbitrary convergent sequences of $\xi(u)$ and $g_i$ on the fixed compact ranges, apart from the two boundary coordinates for the positive term. Arbitrarily short neighborhoods of those coordinates cost arbitrarily little by TS (10). The first integral in (18) is finite, independent of $R$. Choose $R$ so the parentheses are positive and then let $L\to\infty$. The factor $p_R$ is positive and independent of $L$. The lower bound is uniform in the continuous approximants with $\int g\,d\lambda_a\ge s_0/2$. This contradicts (3) on taking the approximation error sufficiently small. Together with TS (1) this proves Theorem 1. $\square$

## 6. Visits, compact sets and the circle

For $E=\{a,b\}$ the positive decomposition TD (7) is
$$
 M_z=\sum_{x\in E}\ \sum_{\substack{l\ge0\\T^l x=z}}
                     \mathcal S_{3^{u_l(x)}2^{-l}}\nu_x .
$$
The scalings in this sum all lie in $\Gamma$. For $t\notin\Gamma$, (1) separates every pair of terms across $M_a$ and $\mathcal S_t M_b$. For $t\in\Gamma$, TD (1) applies directly if the exponent of two is nonnegative. Otherwise undo the scaling and apply it with $a,b$ interchanged. This gives (2). The matching terms in each inclusion are identical and all the remaining terms are singular to the smaller measure, by (1).

Take $x>2$ prime to three, and put $\eta=\nu_{\{1\},1}$. In the last decomposition with $E=\{x,1\}$, the only terms of $M_x$ are visits from $x$ itself, since 1 can only reach 1 and 2. If $x$ never reaches 1, then $\eta=\nu_{E,1}$ by the last-earlier-visit subtraction, so (1) separates $M_x$ from every dilation of $\eta$, including when $x$ is periodic. If $x$ first reaches 1 at $(j,d)$, it has no positive return to $x$ and, with $t_*=2^j3^{-d}$,
$$
       M_x=\nu_{E,x},\qquad
       \eta=\nu_{E,1}+\mathcal S_{1/t_*}M_x.                      \tag{19}
$$
For example (19) follows by subtracting the same positive return from 1 to 1 in the first-entry formulas for the singleton and the pair, since this return misses $x$. Equation (1) now gives precisely the stated overlap at $t_*$ and a singular remainder there. This proves Theorem 2. $\square$

For the gauge $\psi$ of TC, the identities TC (1) and $\mathcal H^\psi(tF)=t\mathcal H^\psi(F)$ give
$$
       \mathcal H^\psi(C_{E,a}\cap t C_{E,b})=0
                         \quad(a\ne b\ \text{or}\ t\ne1).
$$
The scaling identity follows from $\psi(tr)/\psi(r)\to t$ in small covers. Likewise $K_a\cap tK_b$ has zero gauge measure off the cases in (2). In those cases the respective set inclusions hold literally by adjoining the specified finite path to an inverse sequence. In (19) one has $K_x\subseteq t_* C_{\{1\},1}$ since 1 cannot occur as an inverse ancestor of $x$. Every other positive real scale gives a null intersection.

Finally let $\Pi(y)=\log_6 y\bmod1$ for $y>0$ and denote rotation by $\theta$ on the circle by $R_\theta$. Define
$$
       \mu_x=\Pi_*\frac{M_x(dy)}{\max(y,1/2)},\qquad
       \nu=\Pi_*\frac{\eta(dy)}{y}.
$$
The measures have no atom at zero before projection, and $\eta$ is supported on $[1/2,1]$ by the first-visit bound in [Residue](residue.md). A nonsingular comparison with $R_\theta\nu$ requires a nonsingular comparison on the line at some scale $6^{\theta+i}$, $i\in\mathbb Z$. Indeed split each measure into the countably many half-open strips where the log map is injective. This argument uses only positive weights. Thus $\nu\perp R_\theta\nu$ for every nonzero angle by (1) with the singleton. When $x$ never reaches 1, $\mu_x\perp R_\theta\nu$ at every angle. When it first reaches 1 in ordinary time $D=j+d$, the unique angle of overlap is
$$
       \theta_*=\log_6 t_*\bmod1=D\log_6 2\bmod1,\qquad
       R_{\theta_*}\nu=\mu_x+\rho,\qquad \rho\perp\mu_x .       \tag{20}
$$
Here $t_*\ge x$ by the affine identity. Hence $y\ge t_*/2>1/2$ on the support of $M_x$, and division by $y$ cancels the scaling prefactor in (19). The countably many strip comparisons with the remainder are singular by (1). In particular negative and positive integer powers of $R_{\log_6 2}$ are distinguished because $\log_6 2$ is irrational.

These exact equalities and singularities supply no effective resolution at which the common mass of two measures can be determined. The assertions allow both unknown cycles and trajectories avoiding every small integer.
