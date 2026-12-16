# The critical Gaussian test is necessary for an overlap of Collatz measures

16 December 2026 · Research manuscript

Use $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_d$ count odd inputs in the first $d$ steps. At a visit $T^\ell x=a,\ u_\ell(x)=d$ use the coordinate $y=x3^d2^{-\ell}$. Write $M_a$ for the full visit measure of [Integer clocks](integer-clocks.md), IC. For an integer $A$, put
$$
 g_h(A)=\mathbb E\,|u_h(X+A)-u_h(X)|,\qquad X\bmod 2^h\ \text{uniform}.
$$
Write $[u]$ for the nearest integer with ties rounded upwards. Set
$$
 \lambda=4/3,\quad \Gamma=2^{\mathbb Z}3^{\mathbb Z},\qquad
 W_{\delta,c}(t,n)=\frac1n\sum_{i\in\mathbb Z}
         e^{-\delta i^2/n}g_{\lfloor cn\rfloor}([t\lambda^n3^i]).
$$
The class $\mathcal W_{\delta,c}$ consists of real $t$ for which the suprema of $W_{\delta,c}(t,n)$ over the integer ranges $2^j\le n<2^{j+1}$ are summable over $j\ge1$.

**Theorem.** If the image of $M_a$ by $y\mapsto wy+t$, $w\ne0$, and $M_b$ have a nonzero common part for some positive integers $a,b$, then $w\in\Gamma$ and
$$
 \boxed{\displaystyle
      t\in\mathcal W_{2,1/2},\qquad
      \sum_{n\ge1}\frac{g_n([t\lambda^n])}{n^{3/2}}<\infty .}     \tag{1}
$$
In particular $t\in\mathcal W_{\delta,c}$ for every positive pair with $c+1/\delta=1$. This also applies to submeasures such as first visits. The slope conclusion is [Affine intersections](terminal-affine.md), TA (1). The equivalence of the tests on the boundary and the implication from the first assertion of (1) to the second are [Shift energy](terminal-shift-energy.md), TSE (35c), (45).

This paper proves necessity. It does not prove sufficiency of (1) or existence of a nonzero translation. We use [Weighted capacity](terminal-weighted-capacity.md), WC, for the simultaneous comparison with white sites. Other inputs are TSE §§1–8, the prescribed-label estimate [Joint projection](joint-projection.md), JP (12), [Pair activity](shift-collisions.md), CL (1), [Return estimates](shift-entrance.md), SE §§1–2, and the survival comparison [Shift capacity](shift-capacity.md), CA (8a), (10). These are research manuscripts. The proof has no formal verification or external review. No assumption on universal convergence to one is used.

At the end of the observation the remaining length is of order $\ell^{1-\epsilon}$ for a small fixed $\epsilon>0$. The test is a sum of heat kernels on corresponding rows. We compare its mean difference and its second moments using the same squared terminal discrepancies. A restart at a tie controls the effect of a large displacement of a third row before the departure. After the departure a block with unused signs on each side gives the needed endpoint estimate. One test sees a whole interval of residual lengths. This makes it possible to use widely separated tests in the comparison of measures.

## 1. The test and the integer projection

By the reduction in TA §1 and the module property in TSE we may take $w=3^e$ with $e\ge0$ an integer. We will test $z_0=3^{-e}t$. Let $\ell$ be large and even. Fix a sufficiently small absolute $\epsilon>0$, for instance $10^{-10}$, and put
$$
 R=2\lfloor\ell^{1-\epsilon}/2\rfloor,\qquad q=\ell-R,\qquad
 J=\lceil\sqrt\ell\log\ell\rceil,\qquad
 R_*=\lambda^{\ell/2}3^{-J}.
$$
All constants may depend on the fixed data. In the proof $O(\ell^{-\eta})$ denotes a power saving, with possible decreases of the absolute exponent $\eta>0$. We give details of the losses when multiplied by $\ell/R$.

Use $U$ uniform real in $[0,2^q)$, $X_1=\lfloor U\rfloor,\ X_2=\lfloor 3^e U+tR_*\rfloor$. Put $e_1=0,e_2=e$, and
$$
 \begin{split}
 x_{ij}&=3^{j+J}X_i,\qquad |j|\le J,\\
 Q_i&=\sum_{|j|\le J}\pi_R(\ell/2-j-u_q(x_{ij})),\qquad
 \pi_r(v)=2^{-r}\binom rv ,
 \end{split}
$$
using zero mass outside the support. The filtration reveals the fractional part of $U$ at time zero, then its integer part from the low bits upwards. Each row sign is fair conditionally on the current history. For $j\in I=[-J+e,J]\cap\mathbb Z$ use the two rows with the same initial absolute exponent $j+J$. Their integer sign coordinates are
$$
       Y_j(s)=2j+2u_s(x_{1j})-s,\qquad
       Z_j(s)=2j+2u_s(x_{2,j-e})-s .
$$
These are $\sqrt\ell$ times the coordinates of TSE §5. All contacts below refer to equality of sign coordinates, equivalently of counts including the starting exponents. The physical positions need not agree at contact.

Set $f(x)=\exp(-x^2/(2R))$, and denote a terminal coordinate at $q$ simply by $Y_j$ or $Z_j$. Use
$$
 C_\ell=\frac1{\sqrt\ell}\sum_{j\in I}w_j(f(Y_j)-f(Z_j)),\qquad
 w_j=e^{-4j^2/\ell},\qquad
 L_\ell=\mathbb E C_\ell(Q_1-Q_2),\quad
 U_\ell=\mathbb E C_\ell^2(Q_1+Q_2).                            \tag{2}
$$
The absolute sums of coefficients in $C_\ell,C_\ell^2$ are bounded. Each term uses at most two row counts.

**Projection lemma.** Under overlap, on a sequence of even lengths with
$\ell_{i+1}\ge\ell_i^{1+2\epsilon}$ and for every finite initial segment,
$$
          \left|\sum_i L_{\ell_i}\right|
                      \ll 1+\left(\sum_i U_{\ell_i}\right)^{1/2}. \tag{3}
$$
The same holds on a fixed finite union of such sequences, with a changed constant.

Here are details for the moving endpoint of the observation. Restrict both inverse measures to $G_\infty(K,1)$ of TSE §2 with $K$ fixed sufficiently large to preserve a nonzero common part, pull back the second one to the common $y$ coordinate and normalize both to probabilities. Smooth $C_\ell(R_*y)$ on radius $2^{-\sigma\ell+2\ell^{9/10}}$ as in TSE §3, where $\sigma=1-\frac12\log_2 3$. Denote the result by $\Phi_\ell$. Under either probability indexed by $i=1,2$ we have
$$
 \mathbb E_i\Phi_\ell=\mathbb E C_\ell Q_i+O(\ell^{-\eta}),\qquad
 \mathbb E_i\Phi_\ell^2\le\mathbb E C_\ell^2Q_i+O(\ell^{-\eta}).   \tag{4}
$$
For $|A|\le1,\ \operatorname{Lip}(A)\le2^{\sigma m},\ 1\le m\le R/100$ the covariance bound is
$$
 |\operatorname{Cov}_i(A,\Phi_\ell)|
      \ll\sqrt{m/R}\sqrt{\operatorname{Var}_i(A)\,U_\ell}
                        +O(\ell^{-\eta}).                        \tag{5}
$$

Indeed TSE §§3.1–3.3 through the replacement of $A$ by a prefix weight apply unchanged. The short comparison in §3.2 still uses a fixed small fraction of $\ell$, independently of $q$. In §3.5 take the delay $f_0=\lfloor c_6 R\rfloor$ with an absolute small $c_6>0$, then at most $C\ell/R$ pieces before the final delay. The piece lengths can be taken at most $c_7 f_0$ with $c_7$ sufficiently small. At remaining length $k\ge R$, retained exponents and count deviations are $O(\ell^{3/5})=o(f_0^{3/4})$. Dropped histories have total fair probability $O((\ell/R)e^{-c\ell^{1/5}})$. At the first dropped cut, TSE §3.5 uses only an upper bound on the fraction $f_0/k$ for the scalar estimate, and the normalized sum is $O(R^{-1/2})$. The target regularity restriction can still be shortened at each cut by IC (34a), with error $O(R^{-20})$. The retained prefix has $h=2\lceil2m+\ell^{1/4}\rceil\le R/20$ for large $\ell$.

Use JP (12) with $t=f_0,\ \omega=1/4$, at most four rows and arbitrary offsets. On the interval of length $a_i R_{k,d}/3^{h_1}$ of TSE §3.5, where $a_i$ is the target root and $R_{k,d}=2^k3^{-d}$, the error in the normalized sum is $O(k^{-1/2} f_0^{-1/10240})$. This uses no positive lower bound on $f_0/k$. The minimum exponent increment $b$ of that piece gives the modulus $3^b\le e^{\kappa f_0}$ by the choice of $c_7$. The observation after the delay determines all required counts at $q$ and the retained reverse letters of the target. At the last piece only the scalar restriction remains, as in TSE. The summed projection error over all target indices is
$$
       O\big(\sqrt\ell\log\ell\,(\ell/R)R^{-1/2-1/10240}\big)
                    =O(\ell^{-1/20000}).
$$
Apply TSE (15)–(17) with binomial length $R$. The factor there is $O(\sqrt{h/R})$, giving (5) after absorbing the $\ell^{1/4}$ term. The other power errors of §§3.1–3.3 and §3.6 remain power errors with these parameters. This proves (4)–(5), using Jensen for the square.

For the sequence in (3), at two successive sufficiently large lengths $\ell'<\ell$ one has $\ell'\le R/100$. Insert the earlier smoothed test, divided by an absolute constant, into (5) with $m=\ell'$. The symmetric array with off-diagonal entries $\sqrt{\ell'/R(\ell)}$ for $\ell'<\ell$ has bounded row sums by the spacing. Also $\sum_i i\ell_i^{-\eta}<\infty$. Hence under each probability the variance of the sum of tests is $O(1+\sum_i U_{\ell_i})$, and the means differ by $\sum_i L_{\ell_i}+O(1)$. The test at the midpoint of the two means has sum of errors at least the mass of the common part. Chebyshev's inequality gives (3) as in TSE §4.1.

## 2. What a terminal square measures

Use integer sign coordinates for any two rows $Y,Z$, and let $\tau$ be their first contact. Write
$$
 D(Y,Z)=(f(Y(q))-f(Z(q)))^2,\qquad
 B(Y,Z)=\mathbb E[D(Y,Z){\bf1}_{\tau\le q}],\qquad
 B_{jk}=B(Y_j,Z_k).
$$
All expectations may first condition on the fractional part of $U$. We use two consequences of CL.

* The expectation of $D(Y,Z)$ before contact, with indicator $\tau>q$, differs by $O(\ell^{-1/10000})$ from the value for two independent Brownian motions killed at contact, starting at the specified coordinates and run for the remaining time. This holds also when starting at a fixed history at any time $s\le q$, counting contacts from $s$ onwards, for any further affine pair with initial count gap at most $10\ell$. As in CL, each initial coefficient on the free bits is three to the power of its initial count, up to a common odd multiplier. The integer sign coordinates differ by twice the count gap with its sign.
* With the normalized heat kernel $P(v,y)=\varphi_{1-v}(y)$, where $\varphi_\nu$ is the normal density of variance $\nu$, set
$$
 \Delta(Y,Z)=\frac1\ell\mathbb E\sum_{d<q}
     {\bf1}_{\{\tau\le d,\ Y(d)\ne Z(d)\}}
                       P_y(d/\ell,Y(d)/\sqrt\ell)^2.
$$
Then
$$
 B(Y,Z)=\frac{2\pi R}{\ell}
           \big(\Delta(Y,Z)+\Delta(Z,Y)\big)+O(\ell^{-1/10000}).   \tag{6}
$$

For the first statement, scale space by $\sqrt\ell$ and time by $\ell$. Extend the terminal square on the starting half-plane antisymmetrically over the contact line. Its modulus is at most one and its Lipschitz constant is $O((\ell/R)^{1/2})$. If the pair starts at equality the killed contribution is zero. Otherwise smooth the extension by an isotropic Gaussian of standard deviation $\ell^{-1/1600}$ and evolve backwards by independent heat flow. The function still vanishes on the diagonal. The smoothing error is $O((\ell/R)^{1/2}\ell^{-1/1600})$. The derivatives through fourth spatial order are $O(\ell^{1/400})$, including the corresponding time derivatives by the heat equation. By reflection in the diagonal the value from the unsmoothed extension is the killed Brownian value. The sign-coordinate difference takes even values with steps of magnitude at most two, so stopping the discrete pair at contact does not jump across the line.

For clarity, with $\xi_s,\xi'_s$ the two sign increments out of date $s$, write $c_s=\mathbb E(\xi_s\xi'_s\mid\mathcal F_s)$, either $1$ or $-1$. CL (1), with exponent $1/40$ and exceptional exponent $1/2$, bounds the maximum of partial sums of $c_s-{\bf1}_{Y(s)=Z(s)}$ over a length at most $\ell$ by $O(\ell^{1-1/40})$, outside probability $O(e^{-c\sqrt\ell})$. One may extend the pair with fresh digits to the full length before invoking CL. For a space-time weight of bound and Lipschitz constant $M$, its weighted sum divided by $\ell$ has expected absolute value $O(M\ell^{-1/160})$, also up to a stopping time. Freeze on $\lceil\ell^{1/80}\rceil$ deterministic pieces, using the maximum for the frozen terms and the marginal first absolute moments of displacements for the others, as in TSE §5.1. Apply Taylor's formula stopped at contact. The heat equation cancels the pure terms, the mixed derivative costs $O(\ell^{1/400-1/160})$ by this estimate, and the remainder is $O(\ell^{-1/2+1/400})$. This proves the first assertion with the stated accuracy.

For (6), apply the same argument to the square of the difference of the two heat values, summing from $\tau$ to $q$ on $\tau\le q$. The square starts at zero. Its leading conditional mean increment is
$$
 \ell^{-1}\big(P_y(Y)^2+P_y(Z)^2-2c_sP_y(Y)P_y(Z)\big),
$$
where the arguments are the normalized coordinates at time $s/\ell$. The weighted estimate on the full and the stopped sum replaces $c_s$ by the contact indicator. At a contact the derivatives coincide. All derivative bounds needed are $O((\ell/R)^6)$, since the remaining normalized heat time is at least $R/\ell$. Finally $f(x)=\sqrt{2\pi R/\ell}\,P(q/\ell,x/\sqrt\ell)$. This gives (6).

We need one more fact about pairs in the same system. At a contact their physical positions differ only by the additive corrections to their initial linear terms. The expectation of the square root of each correction is bounded at each date by JP (2). Thus, outside probability $O(\ell^{-3})$ for a pair, all these corrections are at most $\ell^8$. Given the history at contact, on the event that both corrections there are small, SE (13) bounds the failure of equality after another $\lfloor\ell^{4/5}\rfloor$ steps by $O(\ell^{-2/5}\sqrt{\log\ell})$. If there are fewer steps left, the conditional expected squared terminal difference of $f$ is $O(\ell^{4/5}/R)$ by the marginal second moments and the Lipschitz bound $O(R^{-1/2})$. Therefore within one system $B(Y,Z)=O(\ell^{-1/10})$.

By the uniform local binomial estimate,
$$
 Q_1=\sqrt{\frac{2}{\pi R}}\sum_{j\in I}f(Y_j)+O_e(\ell^{-1/2+2\epsilon}\log\ell)
$$
and similarly for $Q_2,Z_j$. Indeed the point error is $O_e(1/R)$ by Stirling in the central band and a tail estimate, including the fixed shift by $e$. There are $O_e(1)$ omitted rows. Define the nonnegative quantity
$$
           A_\ell=\frac1{\sqrt{\ell R}}
                        \sum_{j,k\in I}(w_j+w_k)B_{jk}.
$$
Expanding (2) gives
$$
              L_\ell=\frac1{\sqrt{2\pi}}A_\ell+O(\ell^{-\eta}).
                                                                  \tag{7}
$$
In fact twice the product of the two matched differences at $j,k$ is the sum of the two mixed squares minus the two within-system squares. Their killed contributions cancel to power accuracy by the first assertion above, since the two rows at each index start at the same coordinate. The within-system contributions after contact are negligible as just proved. The error multiplier from summation is at most $O(\sqrt{\ell/R}\log^2\ell)$, allowed by the choice of $\epsilon$.

## 3. Restarting one of the two rows

For a remaining length $H=\ell-s$ and parity-compatible coordinate $x$, put
$$
                  a(s,x)=[z_0 2^H 3^{(x-H)/2}].
$$
Let $T_s(x)$ be the expected terminal square at $q$ for two rows starting at time $s$ with sign coordinates both $x$, physical positions $V,V+a(s,x)$, and fresh fair bits in $V$. It is independent of the common odd multiplier of the unused bits. Here $T_s(x)$ denotes a function of time and a sign coordinate, distinct from the iterate $T^s$ of the integer map.

For an original mixed pair $Y=Y_j,\ Z=Z_k$ keep $Y$ unchanged at a cut $s$, and reset the other row to the count of $Y$ and its physical position plus $a(s,Y(s))$. Call the new row $\widehat Z$. Use the same operation on a pair already started by such a reset. For the same filtration we have
$$
 \begin{split}
 \mathbb E T_\nu(Y(\nu))&\le4\mathbb E D(Y,Z)+O(\ell^{-1/10000})
                            \quad(\nu\le q\text{ a stopping time}),\\
 \mathbb E\big[{\bf1}_E D(Y,Z){\bf1}_{\{\exists d\in[s,q]:Y(d)=Z(d)\}}\big]
      &\le 4\mathbb E[{\bf1}_E T_s(Y(s))]+O(\ell^{-1/10000})
                    \qquad(E\in\mathcal F_s).
 \end{split}                                                     \tag{8}
$$
The first bound holds also with an indicator of any event known at $\nu$ on both terms inside the expectations. The error estimates can use the probability of that event on histories with the bounds below.

Here is a uniform justification of the comparison of the two versions of the second row. At a cut write $V_1,V_2$ for the physical positions and $g=(Z(s)-Y(s))/2$. The normalized displacement of the two versions satisfies
$$
 \frac{|V_2-3^g(V_1+a(s,Y(s)))|}{\max(1,3^g)}
     \ \le\ 1+C_e3^{j+J}3^{u_s(x_{1j})}2^{-s}
                   +Z_s^{\rm add}(x_{1j})+Z_s^{\rm add}(x_{2,k-e}).
                                                                  \tag{9}
$$
Here $Z_s^{\rm add}(v)=T^s v-3^{u_s(v)}2^{-s}v$. This follows by inserting $X_2=3^eX_1+\lfloor3^e\{U\}+tR_*\rfloor$ into the two affine iteration formulas, as in TSE §6.1 before taking a logarithm. It holds also at odd $s$, since $2^H3^{(Y(s)-H)/2}$ is the original unrounded multiplier times $3^{u_s(x_{1j})}2^{-s}$ after including the initial $3^j$. If comparing a row already reset at an earlier time with the current reset, the same formula uses the elapsed segment, with the factor $C_e3^{j+J}$ replaced by one. In particular the right side can be bounded by $2^{\ell^{3/5}}$ except for a probability smaller than any inverse power. This uses $J=O(\sqrt\ell\log\ell)$, JP (2) and the bounded square-root means of the multiplicative factors, with a union over possible dates. For a reset pair one can first condition on the history of its start.

At the first subsequent equality of the counts of $Z,\widehat Z$, their offset is the normalized initial difference in (9) times $3^{u}2^{-d}$, up to sign and the two new additive corrections. Here $u$ counts the steps of odd type on the branch with the **lower initial count** over the intervening $d$ steps. Indeed the higher initial power cancels exactly at the tie. The same square-root estimates give a bound $2^{2\ell^{3/5}}$ for this offset, apart from a superpolynomially small error conditional on a good starting history. SE (13) after $\lfloor\ell^{4/5}\rfloor$ steps, or the terminal Lipschitz estimate for shorter times as in §2, shows that the contribution of this pair after the tie is $O(\ell^{-1/11})$. All bounds condition only on the history at the relevant stopping time, charging exceptions separately.

Before this tie, the killed comparison of §2 gives the same expected terminal square for $Z,\widehat Z$ as for $Z,Y$ killed at their first tie since the cut, up to $O(\ell^{-1/10000})$. Thus on good histories
$$
 \mathbb E[D(Z,\widehat Z)\mid\mathcal F_s]
        \le \mathbb E[D(Y,Z)\mid\mathcal F_s]+O(\ell^{-1/10000}).
$$
This holds at a stopping time as well. The square triangle inequality proves the first line of (8). For the second line, let $\nu$ be the first contact at or after $s$, capped at $q$. On contact the actual second row and the reset there are already at equal counts. Their terminal payoffs differ in expected absolute value by $O(\ell^{-1/24})$ by the same comparison and Cauchy–Schwarz. Consequently the left side is bounded by $\mathbb E[{\bf1}_{E,\ {\rm contact}}T_\nu(Y(\nu))]+O(\ell^{-1/24})$. Drop the contact condition. Apply the first line at $\nu$ to the pair reset at $s$, keeping the original first row and the same filtration. This proves (8). In particular
$$
                  \mathbb E D(Y_j,Z_j)=T_0(2j)+O(\ell^{-1/24}).
                                                                  \tag{10}
$$

## 4. A diagonal square is paid for by the mixed contacts

Define
$$
       S_\ell=\frac1{\sqrt R}\sum_{j\in I}
             e^{-6j^2/\ell}\,\mathbb E D(Y_j,Z_j).
$$
We prove, for some fixed sufficiently small $\alpha>0$,
$$
 S_\ell\ll A_\ell+W_{3,2\alpha}(z_0,\ell/2)+O(\ell^{-\eta}).
                                                                  \tag{11}
$$
The additional term is summable on the sequences of (3) by the open-range necessity in TSE, since $2\alpha+1/3<1$.

We record a useful estimate with the exact exponent. For $a>0$ fixed and $0\le s\le q$, put
$$
 v_s^a(x)=\sum_{j\in I}e^{-a j^2/\ell}p_s(x-2j),\qquad
                  p_s(v)=\Pr\{\xi_1+\cdots+\xi_s=v\}
$$
for independent fair signs $\xi_i$. On the parity $x\equiv s\bmod2$ and $|x|\le \sqrt\ell\log\ell/2$, uniformly in $s$,
$$
           v_s^a(x)\asymp_a
              \exp\!\left(-\frac{x^2}{4\ell/a+2s}\right).        \tag{12}
$$
Without the restriction on $x$ the upper bound still holds. Indeed for the full sum use $\mathbb E\exp(-a(x-S_s)^2/(4\ell))$ and the tangent inequality in TSE (35b). For the lower bound take the sign tilt of parameter $\theta=x/(2\ell/a+s)$. Completing the square with $S_s$ centered at $s\theta$ writes the full sum exactly as
$$
  e^{-x^2/(4\ell/a+2s)}
  \exp\!\big(s(\log\cosh\theta-\theta^2/2)\big)
  \mathbb E_\theta \exp\!\left(-a(S_s-s\theta)^2/(4\ell)\right).
$$
The extra exponent is $O_a(\ell^{-1}\log^4\ell)$. The tilted second moment about $s\theta$ is $O_a(\ell)$, since $|\tanh\theta-\theta|\ll|\theta|^3$. With a fixed positive probability $|S_s-s\theta|\le C_a\sqrt\ell$, on which $j=(x-S_s)/2$ is in $I$ for large $\ell$. This proves (12). In particular by the first part of (8)
$$
       \sum_{x\equiv s\ (2)}v_s^6(x)T_s(x)
                    \le 4\sqrt R\,S_\ell+O(\sqrt\ell\,\ell^{-1/10000}).
                                                                  \tag{13}
$$

Take $r=2\lfloor\alpha\ell/2\rfloor$. At this cut the killed Brownian comparison of §2 for the pair $Z_j,\widehat Z$ gives a sharper bound on the cost in §3. For starting coordinates $x,y$ the killed density at $a',b'$ in the corresponding ordered chamber with elapsed time $q-r\asymp\ell$ is the absolute value of the difference of the two Gaussian product densities with starting coordinates interchanged. This follows by reflection. Against $(f(a')-f(b'))^2$ its integral is
$$
                 \ll \sqrt{R/\ell}\,\frac{|x-y|}{\sqrt\ell}.
$$
Indeed interpolate the two initial points linearly in the difference. A one-coordinate heat density has supremum $O(\ell^{-1/2})$ and derivative with respect to its center of supremum $O(\ell^{-1})$ and integral norm $O(\ell^{-1/2})$. Use $(f(a')-f(b'))^2\le2f(a')^2+2f(b')^2$ and $\int f^2\ll\sqrt R$. The post-contact error is still negligible. Hence
$$
 \mathbb E D(Y_j,Z_j)
   \le 2\mathbb E T_r(Y_j(r))
      +C\frac{\sqrt R}{\ell}\mathbb E|Y_j(r)-Z_j(r)|
      +O(\ell^{-1/10000}).
$$
The two physical starts differ by $a(0,2j)+O_e(3^{j+J}+1)$, conditionally on the fractional part. Therefore by SE (13) and the triangle inequality the last expected gap is at most
$2g_r(a(0,2j))+O_e(\sqrt{1+J})$. After weighting as in $S_\ell$ these terms cost $O(W_{3,2\alpha}(z_0,\ell/2)+\ell^{-\eta})$.

It remains to estimate $\sum_x v_r^6(x) T_r(x)$. On the central band of (12), $v_r^6(x)\le e^{-x^2/(2\ell/3+2r)}$. Take $\alpha<1/12$. For every integer $j$ with $|2j-x|\le\sqrt r$, one has
$$
               v_r^6(x)\ll e^{-4j^2/\ell}=w_j ,
$$
since $2/3+2\alpha<1$. For all these $j$ and $|k-j|\le c\sqrt r$ with a sufficiently small fixed $c>0$,
$$
         \Pr\{\tau_{jk}\le r,\ Y_j(r)=x\}\gg1/\sqrt r ,
                                                                  \tag{14}
$$
where $\tau_{jk}$ is first contact of $Y_j,Z_k$. The marginal lower bound is the local binomial estimate. To bound the loss impose no contact through $r/2$, whose probability is $O(|k-j|/\sqrt r)$ by SE §1.3, then use the largest atom $O(r^{-1/2})$ of the remaining first signs. This proves (14). There are $\gg r$ indicated pairs in $I^2$. Thus
$$
 \sum_x v_r^6(x)T_r(x)
 \ll\frac1{\sqrt\ell}\sum_{j,k\in I}
       w_j\,\mathbb E[{\bf1}_{\tau_{jk}\le r}T_r(Y_j(r))]
                 +O_D(\ell^{-D}).
$$
The omitted tails follow from (12) with $T_r\le1$. Apply the first inequality of (8) to the mixed pair on the indicated event. Divide by $\sqrt R$ and use the definition of $A_\ell$. This proves (11).

## 5. Terminal heat and departures

A departure of a pair at $d$ means equality of the sign coordinates and opposite types of the next signs. Its indicator $D_d$ is known just before the signs are drawn. The sign coordinate of the first row there is denoted by $x$, and $H=\ell-d$. Condition on this history. Until the next contact, the absolute gap divided by two is a killed excursion. CA (10) applies because the physical difference at equality is a fixed odd integer and the common coefficient on the remaining bits is odd. One may replace any offset by a positive representative modulo the needed power of two. In particular for age $a$ sufficiently large and a displacement $u$ of the first coordinate, the chance of still being alive at age $a$ with that displacement is comparable to
$$
                  K_a(u)=\frac{p_a(u)}a\,\mathbb E|u+S_a|.
$$
Here $S_a$ is a sum of independent fair signs.

For $H\ge3R$ consider integer dates $v$ with $R<\ell-v\le3R/2$. For a contribution to the first term of (6) take paths from this departure still alive at $v$ with $\sqrt R\le Y(v)\le2\sqrt R$, in the notation of §2 for the first row. On this band the factor
$$
           \frac{R}{\ell^2} P_y(v/\ell,Y(v)/\sqrt\ell)^2
                        \gg R^{-1}.
$$
For $a=v-d\asymp H$, $|x|\le H/10$, and the $\gg\sqrt R$ possible displacements $u=Y(v)-x$ of the right parity, Stirling gives $K_a(u)\gg H^{-1}e^{-C x^2/H}$. Here $|u|\le a/2$ for large $\ell$ and $\mathbb E|u+S_a|\gg\sqrt a$. Since the surviving excursions from different departures are disjoint at each $v$, (6) yields
$$
 \mathbb E\!\sum_{d:\ H\ge3R,\ |x|\le H/10}
             D_d\,\frac{\sqrt R}{H}e^{-C x^2/H}
                        \ll B(Y,Z)+O(\ell^{-1/10000}).
                                                                  \tag{15}
$$

A sharper version will be used on the range of WC. If
$H\ge H_*=\ell^{1-\epsilon/2}$ and $|x|\le\sqrt H\log^2\ell$, then
$$
                 K_a(u)\gg W_H^*(x),\qquad
 W_H^*(x)=\frac{1+|x|/\sqrt H}{H}\exp(-x^2/(2H)).
$$
Indeed $\mathbb E|u+S_a|\gg\sqrt a+|u|$, and the local binomial mass is bounded below by $c a^{-1/2}e^{-u^2/(2a)}$ since $u^4/a^3=o(1)$. Uniformly,
$$
       |u^2/a-x^2/H|
          \ll (R/H)\log^4\ell+\sqrt{R/H}\log^2\ell+R/H=o(1).
$$
The same summation therefore gives
$$
 \sqrt R\,\mathbb E\!\sum_{d:\ H\ge H_*,\ |x|\le\sqrt H\log^2\ell}
              D_d W_H^*(x)
                        \ll B(Y,Z)+O(\ell^{-1/10000}).            \tag{16}
$$
This comparison retains both the Gaussian coefficient and the linear factor on its tail.

## 6. The second moment with a third row

We prove
$$
                   U_\ell\ll S_\ell+O(\ell^{-\eta}).             \tag{17}
$$
This is the estimate that allows the residual fraction to tend to zero. Let $S^*$ be a third walk from zero with conditionally fair signs in the common filtration. It may be a sign walk of either of the two systems. Write $D_j=D(Y_j,Z_j)$. For $1\le y\le 2\log\ell$ we claim
$$
 \frac1{\sqrt R}\sum_{j\in I}e^{-7j^2/\ell}
       \mathbb E[D_j{\bf1}_{|S_q^*|\ge y\sqrt\ell}]
          \ll e^{-c y^2} S_\ell+O(\ell^{-\eta}).                 \tag{18}
$$
The bound holds even if the third walk is chosen separately for each $j$ in advance.

To see that this suffices, Cauchy–Schwarz gives
$$
                C_\ell^2\ll\frac1{\sqrt\ell}
                      \sum_{j\in I}e^{-7j^2/\ell}D_j .
$$
For all rows $x_{ik}$ in the original indexing write $S_s^{ik}=2u_s(x_{ik})-s$. The binomial bound gives
$$
 Q_1+Q_2\ll \sqrt{\ell/R}
   \left(1+\frac1{\sqrt\ell}\sum_{i=1,2}\sum_{2\sqrt\ell\le|k|\le J}
                                 {\bf1}_{|S_q^{ik}|\ge |k|/2}\right).
$$
Indeed the central rows cost $O(\sqrt{\ell/R})$, and away from the indicated events the outer masses have a summable Gaussian bound in $k/\sqrt R$. Use (18) with $y=|k|/(2\sqrt\ell)$, sum the Gaussian, and absorb the logarithmic multiplier on the power error. This proves (17).

The pair indexed by $j$ starts at equality. If $D_j>0$ there is a unique departure $d<q$ with no return through $q$. At this departure set $x=Y_j(d)=2j+S_d^j$, where $S^j$ is the first sign walk. Choose a sufficiently small absolute $\theta_0>0$. We separate the cases
$$
 |S_d^*|\ge y\sqrt\ell/2\quad\text{or}\quad
                 |x|>\theta_0 y\sqrt\ell                         \tag{19}
$$
from the remaining cases. On the complement of (19) a large displacement after the departure is necessary.

### 6.1. A displacement before the departure

Terms with $|j|\ge\theta_0 y\sqrt\ell/4$ already satisfy (18) by comparing the weights of exponents seven and six. For the remaining terms (19) implies a displacement at least $c_0 y\sqrt\ell$ by $d$ in one of $S^j,S^*$, where $c_0>0$ is absolute.

For dyadic $w\le q$ set
$$
             a_w=(\lfloor d/w\rfloor-1)_+ w
$$
and set $a_{2w}=0$ when $2w>q$. The intervals $[a_{2w},a_w]$ have length at most $2w$ and together join zero to $(d-1)_+$. Since $\sum_{w\le q,\ {\rm dyadic}} (w/\ell)^{1/4}\ll1$, one of the two walks $S'$ and one width $w$ must satisfy
$$
       E=\left\{|S'_{a_w}-S'_{a_{2w}}|
                      \ge c_1 y\sqrt\ell(w/\ell)^{1/4}\right\} .
$$
One omitted sign is harmless. This is the pre-departure partition of TSE §7.3. For large $\ell$ a contributing width is at least eight. Put $a=a_w,\ s=a_{w/4}$. Then $a>0$, $a+w\le d<a+2w$, and $s-a\ge w/2$. For fixed $w$ there are $O(\ell/w)$ possible triples $a_{2w},a,s$. For each such deterministic triple the event $E$ is known at $a$ and
$$
          \Pr(E)\le 2e^{-c y^2\sqrt{\ell/w}} .
$$
The witnessing departure is a contact at or after $s$. Drop all other requirements on its date and retain only $E$ and the existence of a contact on $[s,q]$. The second inequality of (8) now bounds the expectation for that triple by
$$
                    4\mathbb E[{\bf1}_E T_s(Y_j(s))]
                                  +O(\ell^{-1/10000}).
$$
For $w<\ell^{1-10^{-6}}$ one can instead use $\Pr(E)$ alone before applying (8), which is superpolynomially small even after summing the triples. For larger widths the total factor from summing the power errors, including the normalization and the row indices, is $O(\ell^{10^{-6}}\sqrt{\ell/R}\log^2\ell)$, leaving a power saving.

For clarity we bound the main term with the necessary spatial dependence. For each parity-compatible $v$
$$
 \Pr(E,S_s^j=v)
    \le \min\!\left(p_s(v),\
                  C w^{-1/2}e^{-c y^2\sqrt{\ell/w}}\right),
$$
by conditioning at $a$ and using the largest atom of the remaining $s-a$ first signs. Use the geometric mean with exponents $1-\theta,\theta$, for example $\theta=1/100$. The uniform estimate
$p_s(v)\ll s^{-1/2}\exp(-v^2/(2s))$ follows by Stirling on $|v|\le s/2$ and the strict entropy improvement on the complement as in WC §1.1. Hence
$$
 \begin{split}
 \sum_{j\in I}e^{-7j^2/\ell}\Pr(E,Y_j(s)=x)
 &\ll (s/w)^{\theta/2}e^{-c' y^2\sqrt{\ell/w}}
         \exp\!\left(-\frac{x^2}{4\ell/7+2s/(1-\theta)}\right).
 \end{split}                                                     \tag{20}
$$
Indeed complete the square in $j$. The remaining Gaussian sum has order at most $\sqrt s$ since $1\le s\le\ell$. The bound permits a different choice of $E$ for each $j$ with the displayed probability and measurability.

We have $4\ell/7+2s/(1-\theta)\le4\ell/6+2s$. On the central band of (12), the last exponential in (20) is at most a constant times $v_s^6(x)$. The other $x$'s cost less than every inverse power. Multiplying by $T_s(x)$, summing over $x$ and applying (13), we get the bound in (18) for (19), since
$$
       \sum_{w\le q,\ {\rm dyadic}}(\ell/w)^{1+\theta/2}
                        e^{-c' y^2\sqrt{\ell/w}}\ll e^{-c''y^2}.
$$
The extra interval from $a$ to $s$ is essential. No conditioning on a selected departure time has been imposed.

### 6.2. A displacement during the excursion

Condition just before the sign at a departure, put $h=q-d$, and suppose
$|x|\le\theta_0 y\sqrt\ell$. On the complement of (19) the third signs from $d$ to $q$ have to give a displacement of at least $y\sqrt\ell/2$ in absolute value. If $h<2R$ this costs $O(e^{-c\ell/R})$ by the sign inequality alone. This error is negligible even summed over all rows, dates and third rows.

For $h\ge2R$, denote by $F$ the terminal payoff $f$ of **either** member of the pair. We have the uniform conditional bound
$$
 \mathbb E\!\left[F^2{\bf1}_{\text{no return through }q}
              {\bf1}_{|S_q^*-S_d^*|\ge y\sqrt\ell/2}
                         \mid\mathcal F_d\right]
              \ll \frac{\sqrt R}{h}\,e^{-c_2 y^2\ell/h}.          \tag{21}
$$
Partition the sign times into intervals on each half, dyadically from the nearer endpoint. Explicitly, on the first half use integer parts of $h/2^{i+1}, h/2^i$ for $i\ge1$, and reflect these intervals at the other end. At most one middle sign is missing. For a nonempty piece of scale $w=h/2^i\ge1$ its length is $O(w)$, and both the preceding and the following lengths plus one are $\gg w$. In one piece the third displacement must be at least $c_3 y\sqrt\ell(w/h)^{1/4}$ by summability of the thresholds. Survival to the beginning of the piece has probability $O(w^{-1/2})$ by CA (10) summed over the endpoint, or SE §1.3 from height one. Given the history there the displacement costs $O(\exp(-c y^2(\ell/h)\sqrt{h/w}))$. Drop the survival condition during and after the piece. Given the history at its end the squared payoff has expectation $O(\sqrt{R/w})$ by the maximal atom of the remaining marginal signs and $\sum_{v\in\mathbb Z} f(v)^2\ll\sqrt R$. Thus the contribution is at most
$$
            C\frac{\sqrt R}{w}
                    \exp\big(-c y^2(\ell/h)\sqrt{h/w}\big).
$$
Summing proves (21). This estimate uses only the conditional fairness of the third signs.

Now $H=h+R\asymp h$ and $|x|\le H/10$ for large $\ell$ since $y\le2\log\ell$. Choose $\theta_0$ so small that
$$
             e^{-c_2 y^2\ell/h}
                       \le e^{-c_2y^2/2}\,e^{-C x^2/H}
$$
for the constant in (15). Since $D_j\le2f(Y_j)^2+2f(Z_j)^2$, summing (21) over departures and using (15) for the matched pair bounds this contribution for each $j$ by
$$
            C e^{-c_2y^2/2}\big(\mathbb E D_j+O(\ell^{-1/10000})\big)
                                +O_D(\ell^{-D}).
$$
The weights and normalization in (18) now give that estimate, completing the proof of (17).

## 7. Summation over residual scales

On a length sequence as in (3), the term $W_{3,2\alpha}(z_0,\ell/2)$ in (11) is summable. It uses only TSE with $2\alpha+1/3<1$. The proof of that open-range assertion does not use this paper. Combining (3), (7), (11), (17) gives for each finite initial segment
$$
            \sum_i A_{\ell_i}\ll
                  1+\left(1+\sum_i A_{\ell_i}\right)^{1/2}.
$$
Thus $\sum_i A_{\ell_i}<\infty$ also on a fixed finite union of such sequences.

Take a finite family $\mathcal H$ of integer bottom lengths with bounded multiplicity in each dyadic interval satisfying
$$
                \ell^{1-\epsilon/2}\le h\le\ell^{1-\epsilon/4}.
$$
Write $\mathcal A_\ell$ for the sum of the weighted capacities of WC (1)–(2) for these lengths, with parameter $z_0$. The first coordinates and the departures in WC (2) coincide with ours. All dates of departures charged there are strictly before $q$, so the extra digits in that formulation make no difference. By (16) and WC (2),
$$
 \frac{\mathcal A_\ell}{1+\mathcal A_\ell}
   \ll \frac1{\sqrt{\ell R}}\sum_{|j|,|k|\le\sqrt\ell} B_{jk}
                              +O(\ell^{-\eta})
   \ll A_\ell+O(\ell^{-\eta}).                                   \tag{22}
$$
In the last bound $w_j\ge e^{-4}$ on the indicated rows. The point of the joint dual estimate WC (1) is that (22) has no factor for the number of bottom lengths.

For each sufficiently large integer $b$ choose $n_b$ maximizing $W_{2,1/2}(z_0,n)$ on $2^b\le n<2^{b+1}$ and put $h_b=2n_b-\lfloor n_b/2\rfloor$. The $h_b$'s have bounded multiplicity per dyadic interval. To cover them take $\ell_i$ nearest even to $\exp((1+\epsilon/8)^i)$, starting at a sufficiently large $i$. The intervals
$$
             [(1-\epsilon/2)\log\ell_i,\ (1-\epsilon/4)\log\ell_i]
$$
overlap successively and cover a final half-line. The $\ell_i$'s form a finite union of sequences satisfying (3), for example by the index modulo 32. Assign each $h_b$ to one covering length, using the interval containing $\log h_b$. Use these families in (22). The right sides are summable. In particular $\mathcal A_{\ell_i}\to0$, and then $\sum_i\mathcal A_{\ell_i}<\infty$. Applying WC (3) to the chosen $n_b$ and summing the additional $O(n_b^{-1/2})$ proves $z_0\in\mathcal W_{2,1/2}$. Restore the original translation by the module property. This proves (1). $\square$

The two powers $1-\epsilon/2$ and $1-\epsilon/4$ isolate the scales seen by the terminal test. The first keeps the residual Gaussian comparison in (16) uniform. The second places all the tested white sites in the central part of the much larger initial experiment, as needed in WC (8). No uniform comparison of the full past of the integer trajectories with a sequence of independent bits has been used.
