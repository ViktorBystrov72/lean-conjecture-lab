# Affine intersections of real Collatz measures

16 December 2026 · Research manuscript

Use $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_k$ count odd inputs in the first $k$ steps. Put $\gamma=\log_2 3,\ \sigma=1-\gamma/2$. In the real coordinate $y=x3^d2^{-k}$ on paths $T^k x=a,\ u_k(x)=d$, write $M_a$ for the full visit measure of [Integer clocks](integer-clocks.md), IC. Its mass is positive for $3\nmid a$ and zero otherwise. For affine maps write $f_{s,t}(y)=sy+t$.

**Theorem.** Put $\Gamma=2^{\mathbb Z}3^{\mathbb Z}$ and define
$$
 \mathcal A=\{(s,t)\in(\mathbb R\setminus\{0\})\times\mathbb R:
       (f_{s,t})_*M_a\text{ and }M_b\text{ are not mutually singular
       for some }a,b\ge1\}.
$$
Then
$$
             \boxed{\quad \mathcal A\subseteq\Gamma\times\mathbb R,
                    \qquad \dim_{\rm P}\mathcal A=0.\quad}          \tag{1}
$$
Here $\dim_{\rm P}$ denotes packing dimension. In particular the set of translations admitting an overlap at **any** nonzero slope and any pair of endpoints has packing dimension zero. These conclusions hold for arbitrary submeasures, in particular all first-entry measures. With [The closed set of inverse values](terminal-carrier.md), TC (1), they apply to positive intersections of the corresponding compact sets measured in the gauge $\psi(t)=t\sqrt{n\ln\ln n}$, $n=\log_2(1/t)$. Some slopes in the displayed group do occur, for example those in (2) below with nonzero smaller measure. We do not conclude from zero packing dimension that the set of translations is countable.

The companion [Dilations](terminal-dilations.md), DL, classifies all pure positive dilations for individual endpoints. [Exceptional slopes](terminal-slopes.md), ES, treats general $C^{1,\theta}$ maps with a zero-dimensional exceptional set of derivatives. We use the one-pair model of ES §§2–3, including IC (32) from [Mixed moduli](mixed-moduli.md). For rational slopes the additional inputs are the mixed sign argument of DL §3.1 and the uniform activity and first-contact estimates of [Pair activity](shift-collisions.md), CL (1), (16). For irrational slopes we use [Clock multiplicity](clock-multiplicity.md), CM (4), and the rotation construction of DL §4.1. Projection and coalescence estimates in these references are paper arguments in the project, without external review or formal verification here. The arithmetic inputs are described in IC, including the use of [Tao's published estimates](https://doi.org/10.1017/fmp.2022.8).

The test will be the heat kernel evaluated on one early count. For the same system its covariance with the density of a fixed output label is strictly positive. At incommensurable slopes this covariance vanishes. At slopes in $\Gamma$ we bound its loss from the value in the same system. Overlap forces an almost complete match of two parity words, at every sufficiently large resolution. This last quantifier allows a packing dimension bound.

## 1. A common local comparison

For any $n\ge0$ the inclusion
$$
 M_z\le \mathcal S_{2^n3^{-u_n(z)}} M_{T^n z},\qquad
                \mathcal S_c\mu=c(y\mapsto cy)_*\mu               \tag{2}
$$
follows by adjoining the path from $z$, or by [Real correction measures](terminal-density.md), TD (1). If $s$ is rational we may arrange that it is a ratio of odd integers. Indeed for $j=v_2(s)\ge0$, enlarge the second measure by (2) with $n=j$ and undo that scaling. This replaces the slope and intercept by their quotients by $2^j3^{-u_j(b)}$. For $j<0$ enlarge the first measure at $n=-j$, multiplying the slope by $2^{-j}3^{-u_{-j}(a)}$ and keeping the intercept. Each operation preserves nonsingular overlap and preserves membership of the slope in $\Gamma$. For an odd rational slope in $\Gamma$, invert the comparison if necessary to get $s=3^e,\ e\ge0$. Inversion changes $t$ to $-t/s$. These are fixed nonzero linear changes of intercept at each fixed pair of endpoints and rational slope.

Assume an overlap for a fixed pair of endpoints and a fixed affine map $f=f_{s,t}$. Given any $\delta>0$ we may choose a compact interval $J$ of positive length, with $J,J'=f(J)$ in the positive half-line, so that both $M_a(J)$ and $M_b(J')$ are positive and
$$
 d_{\rm TV}\left(
   \frac{M_a|_J}{M_a(J)},\,
   \frac{(f^{-1})_*(M_b|_{J'})}{M_b(J')}\right)<\delta .         \tag{3}
$$
For the two measures on the first line of coordinates take densities relative to their sum. On the overlap both densities are positive on a set of positive measure. At a differentiation point there the mean absolute deviations from their values tend to zero on shrinking centered intervals. Normalizing the two restrictions gives (3). The endpoints at zero cost no mass.

Here and below take $k=2d\to\infty$ even, then let the positive integer $h\to\infty$, possibly along a subsequence independent of the small interval $J$. Use ES §2 with
$$
 \begin{gathered}
 R=2^k3^{-d},\quad B=h^{3/4},\quad
 l=2\left\lceil (h+B)/(2\sigma)\right\rceil,\quad S=k-l,\quad
 u_c=S/2,\qquad \xi(u)=2(u-u_c)/\sqrt l,\\
 \mathcal I=\{u\in\mathbb Z:|\xi(u)|\le L\},\quad
 u_0=\min\mathcal I,\quad R_u=2^l3^{u-d},\qquad R_*=R_{u_0}.
 \end{gathered}                                                  \tag{4}
$$
Fix $L>2$ for now. Partition $J$ into $2^h$ equal cells $J_P$. For $z=a$ use $J_z=J,\ I_P^z=J_P$, and for $z=b$ use $J_z=J',\ I_P^z=f(J_P)$. The superscripts distinguish the systems even if $a=b$. Put
$$
    c_z=M_z(J_z)/|J_z|,\qquad
    \mathscr L_i(x)=(u_i(x),T^i x),\qquad
    \pi_n(i)=2^{-n}\binom ni.
$$
Let $w^z(P)$ be the fraction of integers in $R I_P^z$ with $\mathscr L_k=(d,z)$. For any test $0\le C_h\le1$ coupled with the uniform cell $P$, write
$$
                 D_z=\frac{\mathbb E[C_h w^z(P)]}{c_z\pi_k(d)} .
$$
By (3) and ES (5),
$$
                     \limsup_{k\to\infty}|D_a-D_b|\le\delta       \tag{5}
$$
for every fixed $h,L$. Indeed $f$ is affine, so the second cells have equal lengths as well. In the limiting comparison of cell probabilities the test is $\mathbb E(C_h\mid P)$. The convergence of the finite array for fixed $h$ is sufficient even for varying tests.

## 2. Reference positions and an exact conditional expectation

Take real $U_a$ uniform on $R_*J$ and put $U_b=sU_a+tR_*$, uniform on $R_*J'$. Use the cell of $U_a/R_*$ for $P$. Define
$$
 \begin{split}
 X_z&=\lfloor U_z\rfloor,\qquad A^z_u=3^{u-u_0}X_z,\\
 F^z_u&={\bf1}_{\{\mathscr L_l(A^z_u)=(d-u,z)\}},\\
 Y^z_u(i)&=\xi(u)+\frac{2u_i(A^z_u)-i}{\sqrt l}.
 \end{split}                                                      \tag{6}
$$
Take integers $q$ with $q/l\to\rho>0$ sufficiently small for ES (11), fixing $\rho<1/4$ throughout each argument. Denote the centered Gaussian density of variance $v$ by $\varphi_v$, with $\varphi=\varphi_1$, and put $\chi=\varphi_{1-\rho}$. We need the following two comparisons, uniformly for $u\in\mathcal I$ at fixed $L$:
$$
 \begin{split}
 \limsup_{h\to\infty}\limsup_{k\to\infty}
   \left|D_z-\frac1{c_z}\sum_{u\in\mathcal I}
                           \mathbb E[C_h F^z_u]\right|
               &\le\Pr\{|Z|>L\},\qquad Z\sim N(0,1),             \tag{7}\\
 \frac{\sqrt l}{2c_z}\mathbb E[C_h F^z_u]
               &=\mathbb E[C_h\chi(Y^z_u(q))]+o(1).             \tag{8}
 \end{split}
$$
Equation (7) holds for any test as above on the coupled references. Equation (8) requires the test to use only $X_z\bmod 2^q$ and $\{U_z\}$, or analogous information described below. Braces denote a fractional part.

**Proof.** The full probability of $F^z_u=1$ is
$$
                     c_z\pi_l(d-u)+o(l^{-1/2}).                  \tag{9}
$$
In fact $A^z_u$ is uniform in one class modulo $3^{u-u_0}$ on $R_u J_z$ up to exponentially small rounding errors. The modulus is $3^{O_L(\sqrt l)}$, so IC (32), (1) apply. Given $\{U_z\}$ and $X_z\bmod2^q$, the remaining integer is uniform on a consecutive interval, with at most $O(1)$ endpoint changes from fixing the fractional part. For $|Y^z_u(q)|\le C$, any fixed $C$, the proof of ES (11) gives
$$
 \Pr(F^z_u=1\mid \{U_z\}, X_z\bmod2^q)
      =\frac{2c_z}{\sqrt l}\chi(Y^z_u(q))+o_C(l^{-1/2}).         \tag{10}
$$
The remaining time is $l-q$, the remaining count is $d-u-u_q(A^z_u)$, and the progression has odd step $3^{u-u_0+u_q(A^z_u)}$. The conditional estimate uses only IC (32), (1) in a fixed central band. It still holds if an additional fixed odd factor occurs in the step, provided the whole interval $J_z$ is retained up to the same rounding precision.

The $q$ parity bits on this branch are fair up to exponentially small variation under the unrestricted real sample. Along any sequence with $\xi(u)\to\xi$, the variable $Y^z_u(q)$ tends to $\xi+\sqrt\rho Z$. The identity $\mathbb E\chi(\xi+\sqrt\rho Z)=\varphi(\xi)$, (9) and (6) of ES show that the contribution of $|Y^z_u(q)|>C$ to (9), multiplied by $\sqrt l$, tends to zero as $C\to\infty$ after $h\to\infty$. This holds uniformly by compactness. Bounded tests on the stated information can be inserted in (10), proving (8).

For (7) couple an independent integer draw in $R_u I_P^z$ given $P$ to the reference $A^z_u$. Call its exact-label indicator $\widetilde F^z_u$. We claim
$$
                  \mathbb E|\widetilde F^z_u-F^z_u|=o(l^{-1/2}).
                                                                    \tag{11}
$$
Their two means satisfy (9), the modeled one by ES §2.2 since the map is affine. On the retained central band the event $F^z_u=1,\ \widetilde F^z_u=0$ has probability $o_C(l^{-1/2})$ as in ES §3.2. Indeed for each fixed offset of size at most $2R_u|I_P^z|$, disagreement at $q$ is determined by $q$ low digits and has probability $o(1)$ by SE (13). Intersect with the central band and $F^z_u=1$ using (10) **before** summing offsets with their conditional upper bound $2/(R_u|I_P^z|)$. The discarded part of $F^z_u$ is negligible on letting $C$ increase. The two means now give (11) in the opposite direction as well. The auxiliary draw is taken independently of the test given the cell. Consequently (11) allows the reference substitution even for a test depending on the other system. Finally apply ES (7) to restore the true $w^z$. In the second line of that comparison the exact normalized missing mass here is $\Pr(|Z|>L)$, by the constant derivative in ES §2.2. Use $\pi_S(u)/\pi_k(d)\to1$ at each fixed $h$. This proves (7). $\square$

## 3. A positive covariance in the first system

Choose $u_*$ minimizing $|\xi(u)-1|$, and take
$$
                     C_h=\chi(Y^a_{u_*}(q)).
$$
This is a test in $[0,1]$ and $\mathbb E C_h\to\varphi(1)$. For real $\xi$ start two standard Brownian motions from $1,\xi$, independently up to their first agreement $\tau$ and together thereafter. Let $B_1(v)$ denote the first path starting at 1. Define
$$
       V_\rho(\xi)=\mathbb E\int_0^\rho
              {\bf1}_{\tau\le v}
              \big(\varphi'_{1-v}(B_1(v))\big)^2\,dv .           \tag{12}
$$
For $\xi=1$ the contact is immediate. The heat equation and Itô's product rule applied to $\varphi_{1-v}$ on the two paths show that their expected product of $\chi$ at time $\rho$ equals
$$
                  \varphi(1)\varphi(\xi)+V_\rho(\xi).
$$
In particular $V_\rho(\xi)>0$ for every finite $\xi$. Indeed there is positive probability of contact before $\rho/2$, and the squared derivative vanishes only at zero. The function is continuous by the crossing property of Brownian differences, including convergence to immediate contact at the diagonal. The product expectation is bounded by $\varphi(\xi)$ since $0\le\chi\le1$. Hence $V_\rho$ is integrable.

Apply (8) in the first system and use the coalescing count convergence of ES §3 for $u,u_*$. By (7),
$$
 \limsup_{h\to\infty}\limsup_{k\to\infty}
 \left|D_a-\int_{-L}^L
       \left(\varphi(1)\varphi(\xi)+V_\rho(\xi)\right)\,d\xi\right|
 \le \Pr(|Z|>L).                                                 \tag{13}
$$
Here the mesh is $2/\sqrt l$. One may discard an arbitrarily short interval about 1 before the Riemann sum to use convergence only for distinct starting coordinates. All assertions hold for the fixed interval in (3), however short it is. The integral in (13) is independent of its choice.

## 4. Rational slopes outside the group

Use the reduction of §1 to write $s=A/B_0$ with $A$ a nonzero odd integer, $B_0$ positive odd and $s\notin3^{\mathbb Z}$. Put $U_a=B_0(Z_0+v)$, with integer $Z_0$ and $0\le v<1$. Conditional on $v$,
$$
       X_a=B_0 Z_0+\lfloor B_0v\rfloor,\qquad
       X_b=A Z_0+\lfloor A v+t R_*\rfloor .
$$
The low $q$ digits of $Z_0$ are fair to exponentially small total variation, uniformly in $v$. Given $v$ and those digits, (10) holds on the second system with the extra odd factor $|A|$ in the step, allowing also a reversed enumeration of its interval. Thus (8) applies to $C_h$ there.

Take the unbounded sequence of resolutions of DL §3.1 for the odd ratio $A/B_0$. Its mixed sign bound applies to $q=O(h)$ with $q<h$, since $l\sim h/\sigma$ and we choose $\rho$ sufficiently small. The initial gap is $O_L(\sqrt h)$ and offsets are unrestricted. For a negative ratio the proof is identical: $v_2((A/B_0)3^j-1)$ is finite at every integer $j$, the large-valuation classes are single or empty, and multiplication by an odd unit on the Fourier group permutes the multiplier orbits regardless of sign. In particular there is no gap at which the two multipliers are identical. For clarity, the subsequence is obtained from successive record valuations $d_0$ in increasing $|j|$, taking $h=\lfloor2^{d_0/2}\rfloor$ so that all valuations in $[-h,h]$ are $O(\log h)$ by the spacing $2^{d_0-2}$. If the valuations are bounded, any sufficiently large $h$ works.

By DL (11) the predictable cross variation of the two sign drivers is $o_{\mathbb P}(l)$ through $q$. Their normalized counts at $q$ therefore converge jointly to independent normal variables of variance $\rho$, with the corresponding initial means. This holds also at identical limiting initial coordinates. The convergence is uniform in the fixed fractional part by the offset uniformity. Therefore uniformly for the selected counts,
$$
 \mathbb E[C_h\chi(Y^b_u(q))]
                      =\varphi(1)\varphi(\xi(u))+o(1).
$$
By (7), (8) the analogue of (13) for $D_b$ has only the product term. Since $\int_\mathbb R V_\rho>0$, choosing $L$ large and then $\delta$ small contradicts (5). This excludes all rational slopes outside $\Gamma$.

## 5. Irrational slopes

For these slopes the two low binary strings can decorrelate directly. The second exact visit could still select special continuations of the two strings. We control it by the spectrum of the smooth test and by counting how many different late labels a short block can have.

### 5.1. Selection of scales

Write $\lambda=1/s$ for the inverse slope. We may interchange the two systems, which inverts the slope. There are a fixed $0<\alpha<1/8$, a sufficiently small fixed $\beta>0$, and an unbounded sequence of $h$ such that with
$$
 m_0=\lfloor\alpha h\rfloor,\quad q=\lfloor\beta h\rfloor,\quad
 m=m_0+q,\quad v_m=\lfloor m/500\rfloor,\quad H=2^{v_m},\quad M=2^m ,
$$
the following hold. Here $\rho=\beta\sigma$ in §§2–3.

1. On every consecutive interval of integers $z$ of length at least $2^{h/2}$ the phases $\{\lambda 2^{m_0}z+c\}$ have interval discrepancy $O(2^{-2q})$, uniformly in $c$.
2. The frequencies $n\lambda/2^q\bmod 1$, $0<|n|\le 2^{3q}$, have pairwise circular distance at least $H^{-1}$.

We give the choices to make both properties simultaneous. They are a version of the rotation argument of DL §4.1. Suppose first that $\|j\lambda\|\ge c j^{-K}$ for all integers $j\ge1$, with $K\ge1$, where $\|\cdot\|$ denotes distance to integers. Take $\alpha<1/(32K)$. For a length $D\ge2^{h/2}$ and $\omega=\lambda 2^{m_0}$, Dirichlet approximation and reduction give coprime $p,d$ with $1\le d\le\sqrt D,\ |d\omega-p|\ll D^{-1/2}$ and $d\gg2^{-m_0}D^{1/(2K)}$. On each block of $d$ terms the orbit stays within $O(D^{-1/2})$ of a regular mesh measured from that block's starting phase. The remainder costs $d/D$. This gives discrepancy $O(2^{m_0}D^{-1/(2K)}+D^{-1/2})$. For $0<|j|\le2^{3q+1}$ the separation follows from
$$
               \|j\lambda/2^q\|\ge 2^{-q}\|j\lambda\|
                             \gg 2^{-(3K+1)q}.
$$
Both bounds follow on all large $h$ on taking $(3K+1)\beta<\alpha/2000$.

Otherwise choose coprime approximations $p_i/d_i$ with $d_i\to\infty,\ |\lambda-p_i/d_i|<d_i^{-K_i}$ and $K_i\to\infty$. Passing to a subsequence and inverting the slope if necessary, take $d_i$ odd. Indeed at least one of numerator and denominator is odd, and inversion of a fixed nonzero irrational preserves exponents tending to infinity. Choose $\alpha=1/16,\ 0<\eta<\alpha/4000,\ h=\lfloor(\log_2 d_i)/\eta\rfloor,\ 0<\beta<\eta/10$. The rational approximation to the first rotation has a regular mesh on every block of $d_i$ terms, since the denominator is odd. The error within each block relative to its own initial phase is at most $2^{m_0}d_i^{1-K_i}=o(2^{-h})$. Discrepancy is $O(1/d_i+d_i/D)+o(2^{-h})$. For the second property $2^{3q+1}<d_i$, so $\|j p_i/d_i\|\ge 1/d_i$ at all required nonzero differences. Approximation gives $\|j\lambda/2^q\|\ge 1/(2^{q+1}d_i)>H^{-1}$. This proves both properties. In both cases $\beta$ can be decreased to meet all requirements on $\rho$.

### 5.2. Nonconstant Fourier coefficients of one count test

Regard $C_h$ as a function of $X_a\bmod 2^q$. Write $T_0=\lfloor q^{1/4}\rfloor$ and subtract its conditional mean given the low $T_0$ digits, using the uniform residue measure. Denote the residual function by $C^\circ$, and the original uniform mean by $\bar C$. We have
$$
 \|C_h-\bar C-C^\circ\|_\infty\ll T_0/\sqrt l=o(1),
 \qquad
             \max_j|\widehat C^\circ(j)|=o(l^{-1/2}).             \tag{14}
$$
Use normalized Fourier transforms. The first bound holds because the next $q-T_0$ parity letters are fair given the first $T_0$, and changing the first count costs at most $O(T_0/\sqrt l)$ in the smooth test. Multiplication of $X_a$ by $3^{u_*-u_0}$ permutes the frequencies with each fixed conductor and permutes the low-digit classes. Thus for the second bound we may use a single unscaled input $x$.

The coefficients of conductor $2^r$ with $r\le T_0$ vanish. At a larger conductor use the character $e(-j x/2^r)$ with $j$ odd and $e(v)=e^{2\pi i v}$. Condition on $x\bmod 2^r$ and average the remaining $q-r$ parity bits. The part symmetric under addition of $2^{r-1}$ does not contribute. The antisymmetric part has the form
$$
               (-1)^{T^{r-1}x}\,g(u_{r-1}(x)),\qquad
        \|g\|_\infty\ll l^{-1/2},\quad |g(i+1)-g(i)|\ll l^{-1}.
$$
Indeed $g$ is half a difference of two averages of $\chi$ at distance $2/\sqrt l$, and $\chi$ has bounded first and second derivatives.

Expose $v=\lfloor\sqrt r\rfloor$ low digits and put $u=u_v(x)$. In the argument of $g$ replace this summand $u$ by $\lfloor v/2\rfloor$, at mean cost $O(\sqrt v/l)$. For $x=x_0+2^v z$ the remaining input is $Y=T^v x_0+3^u z$. The remaining sign times the modified $g$ is now a common function of $Y\bmod 2^{r-v}$ with absolute value $O(l^{-1/2})$. The inner average over $z$ is, up to a unit complex phase, its Fourier coefficient at $j3^{-u}\bmod 2^{r-v}$. For $0\le u\le v$ these are distinct for large $r$ by the order of three. Averaging their absolute values with weights $\pi_v(u)$, Cauchy–Schwarz and Parseval give a bound
$$
                 O(v^{-1/4}l^{-1/2}+\sqrt v/l)=o(l^{-1/2})
$$
uniformly over $T_0<r\le q$. This proves (14).

Extend the residual to the circle by $C^\flat(y)=C^\circ(\lfloor2^q\{y\}\rfloor)$. Its mean is zero. Integration on each cell gives, for $n\ne0$,
$$
 |\widehat C^\flat(n)|\le
        |\widehat C^\circ(n\bmod 2^q)|\min(1,2^q/|n|).
$$
In particular the squared tail at $|n|>2^{3q}$ is $O(2^{-q})$, even using only boundedness for the discrete coefficients.

### 5.3. A conditional sum on one class of equal labels

On any set of integers $A$ contained in an interval of $H$ consecutive integers, by the second property of §5.1,
$$
     \sum_{0<|n|\le 2^{3q}}
          \left|\sum_{x\in A}e(n\lambda x/2^q)\right|^2
                            \ll H |A|.                            \tag{15}
$$
Here and below $|A|$ for a finite set counts its elements. To verify this elementary large sieve bound, shift the interval to $[0,H)$, form its exponential polynomial $P$ with coefficients the indicator of the shifted set, and center disjoint arcs of length $1/H$ at the frequencies. Bound $|P|^2$ at the center by its arc average plus the arc integral of $|(|P|^2)'|$. The sum is at most $H\|P\|_2^2+2\|P\|_2\|P'\|_2\ll H|A|$ by Parseval. Consequently
$$
 \int_0^1\left|\sum_{x\in A} C^\flat(y+\lambda x/2^q)\right|^2dy
                   \le o(l^{-1})H|A|+O(2^{-q}|A|^2).             \tag{16}
$$
Use Parseval in $y$, (14), (15) and the squared tail. The same bound holds for the empirical average at $y=\lambda 2^{m_0}z+c$ on the intervals of §5.1. Indeed the squared function has total variation $O(2^q|A|^2)$ by boundedness and the number of jumps in each individual translate. The discrepancy bound in §5.1 and summation by parts give an additional $O(2^{-q}|A|^2)$, uniformly in $c$.

### 5.4. Keeping the exact future of the second system

We prove that
$$
        \mathbb E[C_h F^b_u]=
             \bar C\,\mathbb E F^b_u+o(l^{-1/2})                 \tag{17}
$$
uniformly over the selected counts at each fixed $L$. Given $v=\{U_b\}$, the integer $X_b$ is uniform on a consecutive interval of length $R_*|J'|+O(1)$ and
$$
                 X_a=\lfloor\lambda X_b+\lambda(v-tR_*)\rfloor.
$$
The conditional probability of $F^b_u=1$ is $O(l^{-1/2})$ by (9) and the bounded endpoint changes. Thus the first error in (14) costs $o(l^{-1/2})$ in (17). Remove the partial end blocks of length $M$, at exponentially small cost. For each remaining $X_b=Mz+x$, $0\le x<M$, the residual test is
$$
                   C^\flat(\lambda 2^{m_0}z+c+\lambda x/2^q),
              \qquad c=2^{-q}\lambda(v-tR_*).
$$
The range of complete block indices $z$ has length at least $2^{h/2}$ for large $h$. The second label after $m$ steps is $\mathscr L_m(3^j X_b)$ with $j=u-u_0=O_L(\sqrt l)$.

Partition each aligned subblock of $H$ values of $x$ by equality of these labels. These classes $A$ are independent of the block index $z$, since adding $M$ to $X_b$ changes the final position at count $w$ by $3^{j+w}$. The event $F^b_u$ is constant on each class at a fixed $z$. Let $K_H$ count the classes in a subblock. Over the aligned subblocks of $[0,M)$,
$$
                         \operatorname{avg} K_H\ll \sqrt m.       \tag{18}
$$
Indeed the starts in a subblock lie in an integer interval of length $3^j H$, beginning at $3^j H b$ for consecutive $0\le b<M/H$. These beginning residues are uniform modulo $M$ with their low $v_m$ digits zero. Apply CM (4) with its parameters $b=v_m,\ n=2v_m+\lceil\gamma j\rceil,\ t=m$. For large $m$ we have $200n\le m$, since $v_m\le m/500$ and $j=O_L(\sqrt m)$. This proves (18).

With each $A$ associate the average $D_A(z)$ of the residual test on $A$. Let $\mathbb E_z$ denote the average over complete blocks. By (16) and (18),
$$
 \begin{split}
 \mathbb E_z\frac1M\sum_A |A|\,|D_A(z)|^2
   &\le o(l^{-1})\frac{H}{M}\sum_A1+O(2^{-q})\\
   &=o(l^{-1/2}).
 \end{split}
$$
The sum is over all classes of all subblocks in one period. Multiply each class average by its value of $F^b_u$, then average. Cauchy–Schwarz and the bound $O(l^{-1/2})$ for the probability of $F^b_u$ give $o(l^{-1/2})$ for the residual expectation. No regularity in the sequence of label tests as $z$ varies is needed. Integrating in $v$ gives (17).

Since $\bar C\to\varphi(1)$, (7), (9), (17) give the product term of (13) on the second system, with the same tail bound. This again contradicts (5) for $L$ large and $\delta$ small. Thus no irrational slope permits overlap.

## 6. A loss of covariance at a commensurable slope

It remains to prove the dimension bound. By §1 take $s=3^e$ with fixed integer $e\ge0$. Put $q=\lfloor\rho l\rfloor$ with one sufficiently small fixed $\rho>0$, also less than $\sigma/4$. Given $v=\{U_a\}$ we have
$$
             X_b=3^e X_a+c,\qquad c=\lfloor 3^e v+t R_*\rfloor.
$$
The possible $c$'s are $\lfloor tR_*\rfloor+i$ for $0\le i\le3^e$. Conditioning on $v$ and the low $q$ bits of $X_a$ retains the full interval of the second variable in (10), with extra odd step $3^e$. Thus (8) applies to $C_h$ for the second system. In comparing the two early counts take $X_a$ with exactly fair low bits, at an exponentially small error. All estimates below are uniform in the possible $c$.

Fix $u\in\mathcal I$. The two normalized counts $Y_1(i)=Y^a_{u_*}(i),\ Y_2(i)=Y^b_u(i)$ come from the pair
$$
                 3^{u_*-u_0}X_a,\qquad
                 3^{u-u_0+e}X_a+3^{u-u_0}c .
$$
Let $G_i$ be the second total count minus the first **including** the extra $e$ at the second start, so $Y_2(i)-Y_1(i)=2(G_i-e)/\sqrt l$. Write $A_i$ for the activity of the pair, $M_q=\sum_{i<q}A_i$, and $\tau_l$ for the first time $G_i=0$, including time zero.

### 6.1. A uniform upper bound with its deficit

Write $P_v(x)=\varphi_{1-v}(x)$ for $0\le v\le1/2$, and $g_v(x)=(P'_v(x))^2$. We claim
$$
 \begin{split}
 \mathbb E[\chi(Y_1(q))\chi(Y_2(q))]
 &=\varphi(\xi(u_*))\varphi(\xi(u))
       +\frac1l\mathbb E\sum_{i<q}{\bf1}_{G_i=0}g_{i/l}(Y_1(i))+o(1).
 \end{split}                                                      \tag{19}
$$
Indeed each branch has conditional increment a fair sign divided by $\sqrt l$. The product of the two signs is known before the step and equals $1-2A_i$. Taylor expansion of the product of $P_{i/l}$ at the two coordinates over one step has conditional mean increment
$$
 \frac1l(1-2A_i)P'_{i/l}(Y_1(i))P'_{i/l}(Y_2(i))+O(l^{-3/2}),
$$
since $\partial_v P_v+\tfrac12 P_v''=0$ and the derivatives are uniformly bounded. The terminal time differs from $\rho$ by $O(1/l)$. By CL (1) the maximal partial sum of
$$
                    1-2A_i-{\bf1}_{G_i=0}
$$
divided by $l$ tends to zero in $L^1$. This still holds for the full sum weighted by the displayed derivative product. First freeze the weight at the left endpoints of a fixed partition of the scaled interval. Then the error in the normalized sum from freezing is $O(\sqrt{\text{mesh}}+l^{-1/2})$ in mean by the martingale second moments and Lipschitz continuity. Let the mesh tend to zero. On $G_i=0$ the two coordinates differ by $2e/\sqrt l$ in absolute value, proving (19).

Replacing the indicator in (19) by ${\bf1}_{\tau_l\le i}$ increases the main term. Along every sequence $\xi(u)\to\xi$, the increased covariance term tends to $V_\rho(\xi)$ of (12). For $\xi\ne1$, use the independent stopped Brownian comparison until the first tie, keeping the first driver on its original signs thereafter. This follows from CL (1) as in ES §3, with arbitrary offsets. At $\xi=1$ we have $|G_0|=o(\sqrt l)$. The first tie then occurs by any fixed positive scaled time with probability tending to one by CL (16), with the immediate tie allowed. The first marginal is always a simple symmetric walk in the indicated normalization. The bounded continuous integrand therefore gives the same limit. Compactness and continuity of $V_\rho$ show that the following formula has uniform error for fixed $L$:
$$
 \begin{split}
 \mathbb E[\chi(Y_1(q))\chi(Y_2(q))]
    &=\varphi(1)\varphi(\xi(u))+V_\rho(\xi(u))-\Delta_u+o(1),\\
 \Delta_u&=\frac1l\mathbb E\sum_{i<q}
            {\bf1}_{\tau_l\le i,\ G_i\ne0}\,g_{i/l}(Y_1(i))\ge0 .
 \end{split}                                                       \tag{20}
$$
Uniformity in the offsets follows from the uniform stopped comparison, including when they vary along the sequence.

### 6.2. A positive deficit if the words differ often

Fix $0<\eta<1/4$. There are $d_\eta>0$ and $0<r_\eta<1/2$, depending only on $\rho,\eta$, such that for large $h$, uniformly over $|\xi(u)-1|\le r_\eta$,
$$
        \Pr(M_q\le\eta q)\le1/2
                   \quad\Longrightarrow\quad \Delta_u\ge d_\eta .
                                                                    \tag{21}
$$
To see this, the hypothesis gives $\mathbb E[2M_q]\ge\eta q$. By CL (1), the expected number of nonzero-gap steps is at least $\eta q-o(q)$. For a small enough $r_\eta$ the expected number of steps strictly before the first tie, truncated at $q$, is at most $\eta q/4$. For example first allow $\lfloor\eta q/8\rfloor$ steps and bound the chance of no hit then by CL (16), using $|G_0|\le (r_\eta+o(1))\sqrt l/2$. Take $r_\eta$ small enough to pay at most another $\eta q/8$.

Choose a compact set $K_\eta=\{x:\epsilon_0\le |x|\le R_1\}$ such that uniformly in $i\le q$ the first marginal lies outside it with probability at most $\eta/4$. This is possible by its starting coordinate tending to 1 and the normal limit along each sequence $i/l\to v\in[0,\rho]$, with the point mass at 1 for $v=0$. Equivalently use the maximal binomial atom at times bounded below on the scaled axis and the variance bound at small times. On $[0,\rho]\times K_\eta$, $g_v(x)$ has a positive lower bound. In (20) there remain at least $\eta q/3$ expected steps in this compact range after the exclusions, for all large $h$. This proves (21).

Fix $L>2$ sufficiently large in terms of $\eta,\rho$. If for infinitely many $h$ the hypothesis in (21) holds for **all** the counts in that small interval and **all** possible integers $c$, use those resolutions. Integrate (20) over $v=\{U_a\}$ and sum by (7)–(8). The deficit from the selected interval in the scaled Riemann sum has liminf at least $2r_\eta d_\eta$. All other deficits are nonnegative. By (13) on the first system the difference $D_a-D_b$ then has lower limit at least
$$
                   2r_\eta d_\eta-2\Pr(|Z|>L).
$$
First fix $L$ making this positive and then choose $\delta$ in (3) smaller than this bound. The hypothesized sequence depends on $s,t,h,L$ and the fair low-digit experiment, independently of $J$. The resulting contradiction to (5) proves that for each overlapping intercept and every sufficiently large $h$ there exist $u$ in the indicated range and $0\le i\le 3^e$ for which
$$
      c=\lfloor tR_*\rfloor+i,\qquad \Pr(M_q\le\eta q)>1/2.       \tag{22}
$$
The threshold in $h$ may depend on $t$. All count differences and powers $u-u_0,u_*-u_0$ here are specified by $h,L$, independently of the large even $k$.

## 7. Counting intercepts across all scales

For fixed $u,h$ and each fixed residue of $X_a\bmod 2^q$, the first parity word is fixed. Varying $c\bmod2^q$ runs once through all second words by the odd multiplier $3^{u-u_0}$ and the parity bijection. The number of differing letters is $M_q$. Consequently
$$
 \#\{c\bmod 2^q:\Pr(M_q\le\eta q)>1/2\}
        \le 2\sum_{i\le\eta q}\binom qi
        \le 2^{1+H_2(\eta) q},                                  \tag{23}
$$
where $H_2$ is binary entropy. This follows by summing first over $c$ and then averaging over $X_a$. Taking the union over $O_L(\sqrt l)$ counts and over the finitely many shifts $i$ in (22), we see that for all sufficiently large $h$
$$
         \lfloor t R_*\rfloor\bmod 2^q\in\mathcal R_h,\qquad
         \#\mathcal R_h\ll_{L,e}\sqrt l\,2^{H_2(\eta)q}.          \tag{24}
$$
The sets $\mathcal R_h$ are independent of $t$. One scale alone gives no small dimension bound on $t$.

Write $a_h=\log_2 R_*=\sigma l-\gamma\lfloor L\sqrt l/2\rfloor$, $b_h=a_h-q$. Both sequences tend to infinity with bounded successive differences at fixed $L$, and $q/l\to\rho$. The constraint (24) is periodic on the line with period $2^{-b_h}$, with at most $\#\mathcal R_h$ intervals of length $2^{-a_h}$ per period. Work in a fixed bounded interval of intercepts and on the subset where (24) holds at every $h\ge h_0$. Start with a large $h_1\ge h_0$, and after $h_j$ take the first $h>h_j$ satisfying $b_h\ge a_{h_j}$. This gives
$$
 a_{h_{j+1}}-a_{h_j}=q(h_{j+1})+O_L(1),\qquad
             a_{h_{j+1}}/a_{h_j}\longrightarrow
                         \sigma/(\sigma-\rho)>1.
$$
The bounded overshoot needs no monotonicity. Each retained interval from the preceding step meets a bounded number of the next periods. It thus yields at most $O_{L,e}(\sqrt{l(h_{j+1})}\,2^{H_2(\eta)q(h_{j+1})})$ subintervals. Iteration gives a cover at lengths $2^{-a_{h_j}}$ by at most
$$
                   2^{(H_2(\eta)+o(1))a_{h_j}}
$$
intervals. Indeed the logarithms of the polynomial factors sum to $o(a_{h_j})$ by geometric growth, and the main exponents telescope. Covering at intermediate scales by the next finer cover gives upper box dimension at most $H_2(\eta)\sigma/(\sigma-\rho)$ on this subset.

A countable union over $h_0$ and the bounded intervals gives this upper bound for **packing** dimension of the entire intercept set at fixed slope and endpoints, by countable stability and the upper box dimension bound on bounded sets. Let $\eta\downarrow0$ with the same $\rho$, allowing $L$ and the thresholds to vary. The dimension is zero. Undo the fixed linear transformations of §1 and take the countable union over the possible slopes and endpoints. This proves (1). $\square$

The Hausdorff gauge interpretation uses the fact that restriction to an intersection has positive measure precisely when the two carrier measures have a common nonzero submeasure, up to fixed positive factors under affine changes. The scaling factor for $\mathcal H^\psi$ is the absolute value of the slope by $\psi(cr)/\psi(r)\to c$ for fixed $c>0$. The measure statement (1) was proved independently of the carrier theorem. In particular the proof does not require a stopping-time conjecture for positive integers.

## 8. A necessary condition at each integer resolution

There is a useful refinement of (22) without a count choice or the variable $L$. For any integer $d_0$ write
$$
 H_q(d_0)=\mathbb E\sum_{i<q}
     {\bf1}_{\{T^i(X+d_0)\not\equiv T^i X\bmod 2\}},
$$
with $X$ uniform modulo $2^q$. For overlap at slope $3^e,\ e\ge0$, take $q_n=\lfloor2\rho n\rfloor$ with a fixed sufficiently small $\rho>0$ as in §6. Then
$$
         \boxed{\quad H_{q_n}\!\left(
            \left\lfloor 3^{-e}t(4/3)^n\right\rfloor\right)
                                   =o(n).\quad}                  \tag{25}
$$
Here $n$ runs over **all** large integers. In particular the assertion at slope one applies directly to the original translation $t$.

To prove it take $l=2n$, and choose $h$ such that
$\sigma l=h+h^{3/4}+O(1)$ by integer rounding of the solution. All the comparisons of §§1–3 and §6 remain valid. Indeed this changes $l$ by a bounded amount from the earlier convention and preserves the estimates for log lengths, the central binomial estimates and all limiting time ratios. In §3 take $u_*=u_c$, with limiting initial coordinate zero instead of one. Formulas (12), (13), (19), (20) then use a first motion from zero, and the covariance comparison is unchanged. For (21) use the stronger hypothesis
$\mathbb E M_q\ge\eta q/2$ in place of the probability hypothesis, which was used only through this mean lower bound. Use $|\xi(u)|\le r_\eta$, reducing $r_\eta\le\eta$ if necessary. Since the starting coordinate is now zero, discard the first $\lfloor\eta q/16\rfloor$ times in choosing the compact range $K_\eta$ for the first marginal. On the remaining times the Gaussian variances stay bounded away from zero in the limit, uniformly for fixed $\eta,\rho$. The discarded times still leave at least $\eta q/3$ expected steps after all exclusions for large $n$. The same strict loss in (20) gives the analogue of (22) with
$$
        |\xi(u)|\le r_\eta,\qquad
        c=\lfloor tR_*\rfloor+i,\quad 0\le i\le3^e,\qquad
                           \mathbb E M_q<\eta q/2.              \tag{26}
$$
For each fixed $\eta$ we have first chosen $L$ sufficiently large and then obtained (26) for all sufficiently large $n$.

Write $j_c=u_c-u_0=\lfloor L\sqrt l/2\rfloor$. The first input is $X=3^{j_c}X_a$, uniform in the low digits. The second input in (26) and the auxiliary input
$$
                Y=3^{j_c}X_a+3^{j_c-e}c
$$
differ by the exact factor $3^{u-u_c+e}$, with $j_c\ge e$ for large $n$. Use the smaller exponent as reference. Both input coefficients on the common digits are odd. The pair bound SE (11) at count difference $|u-u_c+e|$ and zero offset gives expected Hamming distance of their first $q$ parity words at most $C(1+|u-u_c+e|)\sqrt q$. Indeed the chance of differing letters at time $i$ is bounded by the probability of still different labels at $i$, with the stated initial count difference. Sum over $i$, allowing cost one at zero.

We have $R_*=(4/3)^n3^{-j_c}$, so
$$
          \left|3^{j_c-e}c-\lfloor3^{-e}t(4/3)^n\rfloor\right|
                          \ll_e 3^{j_c}.
$$
By SE (13), replacing the additive shift of $Y$ by the indicated floor changes the expected Hamming distance by $O_e(\sqrt{q(1+j_c)})=o(q)$ for each fixed $L$. Combining these comparisons with (26), the limsup of the left side of (25) divided by $q_n$ is bounded by $\eta/2+C r_\eta/\sqrt\rho$. Let $\eta\downarrow0$ to prove (25). The bracket identity for the signed gap also gives $g_{q_n}(\lfloor3^{-e}t(4/3)^n\rfloor)=o(\sqrt n)$ by Cauchy–Schwarz.
