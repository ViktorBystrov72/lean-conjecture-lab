# A summability test for translations of real Collatz measures

16 December 2026 · Research manuscript

Use $T(2x)=x$, $T(2x+1)=3x+2$ on the integers, and let $u_l(x)$ count odd inputs in the first $l$ steps. On a path with $\mathscr L_l(x)=(u_l(x),T^l x)=(d,a)$ write $y=x3^d2^{-l}$. Let $M_a$ denote the full visit measure at $a\ge1$ in this coordinate from [Integer clocks](integer-clocks.md), IC. Put
$$
 \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
 \lambda=4/3,\qquad \Gamma=2^{\mathbb Z}3^{\mathbb Z},\qquad
 \pi_l(d)=2^{-l}\binom ld .
$$
Use zero binomial mass outside the range, and brackets $[v]$ for nearest integer with ties rounded upward. For an integer shift $a'$ let $g_m(a')=\mathbb E|u_m(X+a')-u_m(X)|$ on fair low bits of $X$.

## Results

For a real number $t$ define
$$
 \begin{split}
 b_i(t)&=[t\lambda^i],\qquad
 \mathcal D(t)=\{i\ge0:3b_{i+1}(t)\ne4b_i(t)\},\\
 \mathcal C_s(E,N)&=\inf\left\{\sum_I(|I|/N)^s:
             E\cap[N,2N)\subseteq\bigcup I,\quad
                        \sqrt N\le |I|\le N\right\},\\
 s_0&=1-\frac{3(\gamma-1)}{2+4(\gamma-1)}<3/5 .
 \end{split}
$$
The covers are finite and use real intervals. The empty set has zero cost.

**Theorem 1.** If $(y\mapsto wy+t)_*M_a$ and $M_b$ have a nonzero common part for some $a,b\ge1$ and $w\ne0$, then $w\in\Gamma$ and, for every $s_0<s\le1$,
$$
          \boxed{\displaystyle
              \sum_{h\ge1}\mathcal C_s(\mathcal D(t),2^h)<\infty .} \tag{1}
$$
The same conclusion holds for arbitrary submeasures, in particular first entries. The slope restriction is [Affine intersections](terminal-affine.md), TA (1). The conclusion for the intercept strengthens the vanishing of the individual terms in [Arithmetic restrictions](terminal-translations.md), TT. The set in (1), requiring all indicated $s$, is a Borel module over $\mathbb Z[1/6]$ of packing dimension zero. The sufficient condition in [Translation law](terminal-shift-law.md), TSL (22), uses the same sum at $s=1/2$.

The main estimate involves all shifts in a Gaussian range. For $\delta,c>0$ set
$$
 \begin{split}
 W_{\delta,c}(t,n)&=\frac1n\sum_{j\in\mathbb Z}
        e^{-\delta j^2/n}\,g_{\lfloor cn\rfloor}([t\lambda^n3^j]),\\
 \mathcal W_{\delta,c}&=\left\{t:
        \sum_{h\ge1}\sup_{2^h\le n<2^{h+1}} W_{\delta,c}(t,n)
                                      <\infty\right\}.           \tag{2}
 \end{split}
$$
Here $n$ ranges over positive integers and $g_0=0$. The sum is bounded at each $n$ since $g_m(A)\le\sqrt m$ by the signed count martingale. Each $\mathcal W_{\delta,c}$ is a Borel module over $\mathbb Z[1/6]$. Equivalently one may require summability of $W_{\delta,c}(t,n_i)$ on every geometrically growing sequence, meaning $\inf_i n_{i+1}/n_i>1$. Indeed each dyadic range contains boundedly many terms of such a sequence. For the converse take maximizers in even and odd dyadic ranges separately.

**Theorem 2.** For $\delta,c>0$ the following tests hold.

* Under the overlap assumption of Theorem 1, $t\in\mathcal W_{\delta,c}$ for **every** pair with $c+1/\delta<1$.
* Conversely, if $t\in\mathcal W_{\delta,c}$ for **some** pair with $c+1/\delta>1$, all the translation conclusions TSL (3), (4) hold.
* All pairs with $c+1/\delta=1$ define the same module, for example $\mathcal W_{2,1/2}$. More generally $\mathcal W_{\delta,c}$ depends only on
$$
             a_*=\frac{\min(c,2)+2/\delta}{1+1/\delta}.
                                                               \tag{2a}
$$
These modules decrease by inclusion as $a_*$ increases.

In the sufficient case, for every $a$ and every Borel $B\subset(0,\infty)$ with $B+t\subset(0,\infty)$,
$$
 \begin{split}
 \|\tau_{t\lambda^{-m}}M_a-M_a\|_{\rm TV}&\longrightarrow0
                                            \quad(m\to\infty),\\
 \mathcal V(B+t)&=\mathcal V(B),\qquad
 \mathcal V=\sum_{j\in\mathbb Z,\,b\ge1}3^{-j}(y\mapsto3^{-j}y)_* M_b.
 \end{split}                                                       \tag{3}
$$
Here $\tau_v$ translates by $v$ and the norm denotes total variation mass. For the second line Borel sets suffice, and the equality extends to the completion. In particular there is overlap at the original intercept $t$ for some slope in $\Gamma$ and some pair of roots. Indeed choose $b=2^r$ with $r\ge2$ large. This root is nonperiodic and prime to three, so $M_b$ is a nonzero first-entry measure supported on $[c_0b,b]$ by [All dates](all-dates.md) §8. Take $c_0 b>\max(0,t)$. On that interval $M_b$ is dominated by the translate of $\mathcal V$ by $t$. Decompose only the latter measure into its countably many terms. At least one has nonzero common part with $M_b$, preserving $t$.

As a consequence of necessity, for every fixed $B>0$ both
$$
     \frac1n\sum_{|j|\le B\sqrt n} g_{\lfloor cn\rfloor}([t\lambda^n3^j])
 \quad\text{and}\quad
     \frac1n\max_{|j|\le B\sqrt n} g_{\lfloor cn\rfloor}([t\lambda^n3^j])^2
$$
are summable on geometric sequences for every fixed $0<c<1$. Choose $\delta>1/(1-c)$ in (2). For the second expression use the uniformly bounded successive differences in $j$ proved below. The first controls the second after increasing $B$ by a fixed constant. The infinite metric $g=\lim_m g_m$ has a weaker summability conclusion in §10.

**Corollary (a single sequence).** Consider the series
$$
           \boxed{\displaystyle
             \sum_{n\ge1}
                 \frac{g_{\lfloor\beta n\rfloor}([t(4/3)^n])}{n^{3/2}} .}
                                                                  \tag{3a}
$$
Overlap as in Theorem 1 requires convergence for **every** $0<\beta<1$. Convergence for **one** $\beta>1$ suffices for both conclusions of (3) and hence for overlap at the same intercept for some slope and endpoints. The two open ranges are equivalent respectively to those of Theorem 2 by §12. Each term can be estimated within absolute factors from one integer by the deterministic recurrence CA (1).

In particular $\delta=1$ with any fixed $c>0$ is sufficient in (2). This leaves open the role of $\mathcal W_{2,1/2}$ and of (3a) at $\beta=1$, as well as the separate gap in $s$ in Theorem 1. There is no assertion that any of the inclusions is strict or that a nonzero intercept exists.

Theorem 3 below uses a single period of a shared uniform real variable at each resolution. For short observations the squared Hellinger distances between the two resulting experiments are summable on geometric sequences. For long observations we use only first and second moments of sums of individual count tests. We control dependence across resolutions by the effect of an initial part of the inverse word on a binomial count. To obtain the first power in (2), we separate large deviations before a departure from those during its excursion. For the former we leave a fresh interval of signs between the large increment and the departure. This recovers a pointwise estimate on the count even when the exceptional event involves a third branch. The two-sided change of horizon in §8.5 then gives (2a).

**Inputs.** The one-resolution experiment and the covariance loss come from TA §§1–3, 6, 8. We give the quantitative versions used here. We use IC (6), (7), (9), (17), (25), (32), (34a), including [Mixed moduli](mixed-moduli.md), and its use of the [published estimates of T. Tao](https://doi.org/10.1017/fmp.2022.8). For pairs we use [Return estimates](shift-entrance.md), SE §§1–2, [Pair activity](shift-collisions.md), CL (1), and the conditional comparison in [Shift capacity](shift-capacity.md), CA (10). The one-branch bounds TSL (11), (14a) depend only on IC. Necessity for long observations uses [Joint projection](joint-projection.md), JP §5.1 (12), with up to four branches and unrestricted offsets. Sufficiency uses the two-branch projection and iteration of TSL §§3–6. The passage to (1) uses the covering estimate of [Shift digits](shift-digits.md), ED, in the form TT (5). For (3a) we also use CA (1), (8), (11), (20). These project manuscripts and this one give paper arguments without formal verification or external review. There is no assumption of universal convergence to one.

For the module assertion, finite count distances are symmetric and subadditive by translation of the fair bits. A bounded change in the integer costs $O(1)$ by SE (13). We have $|g_m(3A)-g_m(A)|\le2h(1,0)$ in the notation of SE, by comparing $X,X+A$ at counts zero with $3X,3(X+A)$ at counts one, as in TSL §1. Also $2g_{m+1}(2A)=g_m(A)+g_m(3A)$ by the first common letter, and $g_{m+1}(2A)\le g_m(2A)+1$. These facts give stability under addition, negation and division by three or two, with $O(n^{-1/2})$ total rounding cost in (2). They also give the successive-difference bound used above. Borel measurability follows from the countable tests. By TA §1 it therefore suffices for necessity to work with $w=3^e$, $e\ge0$ integral, and prove (2) for $z=3^{-e}t$ in this reduced case. Changes of intercept in the reduction multiply by fixed elements of $\pm\Gamma$.

## 1. A finite experiment

Fix $0<\rho<1$. For a large even integer $l$ put
$$
 \begin{split}
     n&=l/2,\qquad q=\lfloor\rho l\rfloor,\qquad
     J=\lceil\sqrt l\log l\rceil,\qquad -J\le j\le J,\\
     d_j&=n-j,\qquad R_j=2^l3^{-d_j}=\lambda^n3^j,\qquad R_*=R_{-J}.
 \end{split}
$$
Use two maps $f_1(y)=y$, $f_2(y)=3^e y+t$ with targets $a_1=a$, $a_2=b$. Write $f_i(y)=s_i y+t_i$. For real $U$ define
$$
 \begin{split}
 X_i(U)&=\lfloor s_i U+t_i R_*\rfloor,\qquad
       x_{ij}=3^{j+J} X_i(U),\\
 Q_i(U)&=\sum_{j=-J}^J\pi_{l-q}(d_j-u_q(x_{ij})).
 \end{split}                                                     \tag{4}
$$
Every $Q_i$ is periodic with period $2^q$. Expectations of functions of $U$ use the uniform real distribution on $[0,2^q)$. In particular each $x_{ij}$ has uniform low $q$ bits, even conditionally on $\{U\}$, since both $s_i$ are odd integers. Thus $\mathbb E Q_i=\sum_{|j|\le J}\pi_l(d_j)=1+O_A(l^{-A})$ for every $A>0$. Also, for each fixed $1\le v<\infty$,
$$
                      \|Q_i\|_{L^v}\ll_{v,\rho} 1.              \tag{5}
$$
Indeed each term has supremum $O(l^{-1/2})$ and mean $\pi_l(d_j)\ll l^{-1/2}e^{-c j^2/l}$. Interpolate these two bounds and sum the resulting norms.

Define, with value zero in a quotient of two zeros,
$$
                     E_l=\mathbb E\frac{(Q_1-Q_2)^2}{Q_1+Q_2}.
$$
The integrand lies between $(\sqrt{Q_1}-\sqrt{Q_2})^2$ and twice this quantity.

**Theorem 3.** Under the overlap hypothesis at slope $3^e$, for every sufficiently small fixed $\rho>0$ and any geometrically growing sequence of even integers $l_i$,
$$
                       \boxed{\displaystyle\sum_i E_{l_i}<\infty.} \tag{6}
$$
The threshold for $\rho$ can be absolute. The two maps and the data of the sequence remain fixed. The quantities $Q_i,E_l$ use no terminal target. A common nonzero submeasure is the only connection needed to the choice of $a,b$.

## 2. Keeping a prefix of the inverse word

Temporarily use a single root $a$. Write the inverse letters as $g_1,g_2,\ldots$, with totals $S_d$ and
$$
 W_d=3^d2^{-S_d},\qquad B_d=\tfrac13\sum_{i\le d}W_i,\qquad
             v_d=(a-B_d)/W_d .
$$
Legal words have integer $v_i$ throughout. Write $G_d=G_d(K,1)$ for the event $|S_i-2i|\le K+i^{3/4}$ for $1\le i\le d$, with $K\ge1$ fixed. Let $M_a^K$ be the image, under $y=a-\lim B_i$, of the unnormalized IC inverse law restricted to $G_\infty=\bigcap_d G_d$. These measures increase to $M_a$ as $K\to\infty$ by IC (17), (25). In more detail, first impose any finite set of the restrictions and pass to the limit on those cylinders by (25). The uniform exceptional bound of (17) then applies to their union over finite lengths.

For a weight $P$ of modulus at most one on the first $b$ reverse letters, write $\rho_d(P)$ for the sequence indexed by $s$ of total legal weights $W_dP$ at $S_d=s$ restricted to $G_d$. Write $\Pi_d$ for the law of the sum of $d$ independent geometric letters of probabilities $2^{-g}$ for $g\ge1$. We need, with constants independent of $b,P$,
$$
       \|\rho_{d+1}(P)-\rho_d(P)*\Pi_1\|_{\ell^1}
            \ll_{A,K}d^{-A}
       \quad\text{if } b\le d-3d^{4/5},\quad A>0 .               \tag{7}
$$
To verify it, in IC (9) replace the two cuts there by
$m=d-\lceil d^{4/5}\rceil$ and $r=d-\lceil2d^{4/5}\rceil$. At either cut $v=m,r$ the bounds on $G_v$ give $B_v\ll_K1$ and $3^{d+1-v}W_v\le1$ for large $d$. First impose regularity only to $m$ in both densities. A violation later with a good prefix through $r$ requires a deviation from the mean on one of the next at most $3d^{4/5}$ letters' partial sums by at least $c d^{4/5-1/4}$. A geometric Chernoff bound and a union bound give $O(d e^{-c d^{3/10}})$. Transport this estimate by IC (6) through $r$, at cost $O_K(d)$. For the two terms restricted just to $m$, use IC (7) on the remaining $d+1-m$ letters projected down by one ternary digit. The projected density includes an independent last letter in the sum variable. The error in the sum norm is smaller than any inverse power of $d$ after transport through $m$ by IC (6). Both cuts retain $P$ and the transport bound uses only its modulus. This proves (7).

In particular, when $b\le d_0-3d_0^{4/5}$ and $d\ge d_0$, we have
$$
 \begin{split}
 \|\rho_d(P)-\rho_{d_0}(P)*\Pi_{d-d_0}\|_{\ell^1}
          &\ll_{A,K}d_0^{-A},\\
 \left|\sum_s\rho_{d_0}(P)(s)-\int_{G_\infty}P\,d\mathbb M_a\right|
          &\ll_{A,K}d_0^{-A},                                  \tag{8}
 \end{split}
$$
where $\mathbb M_a$ is the unnormalized inverse word law. The first bound is telescoping. To identify the limiting scalar in the second, fix $b,P$ and restrict at first to $G_k$ for fixed $k\ge b$. This is a finite union of cylinders and IC (25) applies. The loss on replacing $G_k$ by $G_d$ at $d\ge k$ is arbitrarily small uniformly in $d$ as $k\to\infty$, by IC (17) with coefficient $1/2$. Indeed $G_d(K',1/2)$ forces all the required inequalities after $k$ for $k\ge(2K')^{4/3}$. Thus the scalar limit has the stated value and telescoping supplies the uniform rate. This identification uses no rate in IC (17).

We record two consequences. For large $m$,
$$
 \begin{array}{ll}
  \rho_m(1)(s)\ll_{a,K}\Pi_m(s)+O_{a,K,A}(m^{-A})
                    & (|s-2m|\le\sqrt m\log m),\\
  \displaystyle\sum_{|s-2m|>\sqrt m\log m}\rho_m(1)(s)
                    \ll_{a,K,A}m^{-A} & (A>0).
 \end{array}                                                     \tag{9}
$$
Use (8) down to $\lfloor m^{1/4}\rfloor$. The retained total there is $O_K(m^{1/4})$ and the retained mass is bounded by IC (17). On the indicated band the ratio of any remaining mass $\Pi_{m-v}(s-u)$ to $\Pi_m(s)$ is bounded for $v=\lfloor m^{1/4}\rfloor$ and retained $u$. Indeed $\Pi_m(s)=2^{-s}\binom{s-1}{m-1}$. Passing to the new mass removes $u$ binary trials with $v$ successes. In the ratio of factorials the factors are $2^u$ times $v$ descending factors from $m-1$ and $u-v$ descending factors from $s-m$, divided by $u$ descending factors from $s-1$. Their logarithm after cancellation is $O_K(m^{-1/4}\log m)$. Off the band use geometric concentration.

In sums over all starts at a fixed $\mathscr L_L(x)=(d,a)$ the initial even run of length $i$ gives $S_d=L-i$ with weight $2^{-i}$ after normalization of the count by $2^L3^{-d}$. Thus for any $d>d_0$ in (8) the normalized weighted sum with $G_d,P$ equals, up to $O_{A,K}(d_0^{-A})$,
$$
             \sum_{s}\rho_{d_0}(P)(s)
                         \pi_{L-s}(d-d_0).                      \tag{10}
$$
Here terms with $L-s<0$ are zero. This follows by summing $2^{-i}\Pi_{d-d_0}(L-s-i)$ over $i\ge0$, which counts binary words with $d-d_0$ ones among $L-s$ bits.

## 3. From small real intervals to binary observations

Write $\mu_i=(f_i^{-1})_*M_{a_i}^K$. When it has positive mass use $\bar\mu_i=\mu_i/\|\mu_i\|$. Constants below can depend on the fixed data, including $K$ and these masses. For any measurable $2^q$-periodic $C$ with $|C|\le1$ put
$$
 r_l=2^{-\sigma l+2l^{9/10}},\qquad
 \Phi_l(y)=\frac1{2r_l}\int_{y-r_l}^{y+r_l} C(R_*v)\,dv .
$$
In particular $|\Phi_l|\le1$ and $\operatorname{Lip}(\Phi_l)\le 1/r_l$. We prove that for some absolute $\delta>0$,
$$
 \begin{split}
       \int\Phi_l\,d\bar\mu_i
          &=\mathbb E[C Q_i]+O(l^{-\delta}),\\
       |\operatorname{Cov}_{\bar\mu_i}(A,\Phi_l)|
          &\ll \sqrt{m/l}\,
               \big(\operatorname{Var}_{\bar\mu_i}(A)\,
                              \mathbb E[|C|^2 Q_i]\big)^{1/2}
                         +l^{-\delta}.                          \tag{11}
 \end{split}
$$
For the second assertion $1\le m\le(l-q)/100$, $|A|\le1$ and $\operatorname{Lip}(A)\le2^{\sigma m}$. Real tests suffice. For sufficiently small absolute $\rho$ we allow any such $C$. For general fixed $\rho<1$ we require $C$ to be a linear combination, with sum of absolute coefficients at most one, of bounded tests of $\{U\}$ and the counts at $q$ of at most two rows of (4) per term. Each test has modulus at most one. The constants are uniform in the functions and may depend on $\rho$. For $\Phi_l^2$ the first line gives an upper bound with $C^2$ on the right by Jensen's inequality whenever $C^2$ is admissible. We prove the two lines together. The power $\delta$ in §§3–4 is an error exponent unrelated to the Gaussian weight in (2).

### 3.1. A date with a range of counts

First work at one target $a$ in its own coordinate. Put $v_l=\lfloor0.46 l\rfloor$ and
$$
 F_j(x)={\bf1}_{\{\mathscr L_l(x)=(d_j,a),\ G_{v_l}\}},
$$
using the reverse letters at that visit. For every $|\Psi|\le1$ with Lipschitz constant at most $2^{\sigma l-l^{9/10}}$ we have
$$
        \int\Psi\,dM_a^K
            =\sum_{|j|\le J}\frac1{R_j}\sum_{x\in\mathbb Z}
                  \Psi(x/R_j)F_j(x)+O_{a,K,D}(l^{-D})
                   \qquad(D>0).                                \tag{12}
$$
Only positive starts can reach positive $a$. We may replace $G_{v_l}$ by $G_{d_j}$ at cost $O_{a,K}(e^{-c\sqrt l})$ per summand in $j$. This is the regularity extension of TSL §4.1 since $0.89d_j\le v_l\le0.97d_j$ for large $l$. It follows by transporting the probability of a large tail deviation through a regular prefix of length $\lfloor0.85d_j\rfloor$ by IC (6).

Put $b_0=\lfloor n-l^{17/20}\rfloor$ and $d_0=b_0+\lceil4l^{4/5}\rceil$. For large $l$ we have $v_l<b_0<d_0<d_j$ and $b_0\le d_0-3d_0^{4/5}$. On either a good word or a good infinite path the difference of the true coordinate from $a-B_{b_0}$ is at most
$$
             C_K 2^{-2\sigma b_0+b_0^{3/4}},
$$
by summing $W_i/3$ beyond $b_0$. After multiplication by the Lipschitz constant this is exponentially small in a power of $l$, even summed over all the counts using IC (17). Use $P=\Psi(a-B_{b_0})$ in (10) with $L=l$. At $|s-2d_0|\le\sqrt{d_0}\log d_0$ the sum of $\pi_{l-s}(d_j-d_0)$ over the indicated $j$ equals $1+O_D(l^{-D})$. Indeed $l-s\asymp l^{17/20}$ and the center $d_0+(l-s)/2$ is within $\sqrt{d_0}\log d_0/2$ of $n$, leaving a margin of order $\sqrt l\log l$. Off that band use (9). Summing (10) and applying (8) now gives (12).

### 3.2. Replacing an interval average by one representative

Fix $i$, write $f=f_i$, $s=s_i$, $a=a_i$ and $I=f^{-1}$. For $y$ real put
$$
                X(y)=\lfloor R_* f(y)\rfloor,\qquad
                       x_j(y)=3^{j+J}X(y).
$$
Here $I$ denotes the inverse map. The function $\Psi=(A\Phi_l)\circ I$ is admissible in (12). Substitute the integral for $\Phi_l$. Replacing $A(I(x/R_j))$ by $A(y)$ throughout this average costs $O(2^{\sigma m}r_l)$ times the bounded total from (12) with $\Psi=1$. The expression for $\int A\Phi_l\,d\mu_i$ is therefore, up to smaller than any power errors,
$$
 s\int_{\mathbb R} A(y)C(R_*y)
         \sum_{|j|\le J}
           \frac1{2H_j}\sum_{|x-R_j f(y)|\le H_j}F_j(x)\,dy,
               \qquad H_j=R_j s r_l .
$$
We can replace each inner average by $F_j(x_j(y))$ at a total cost $O(l^{-\delta})$. We detail the estimate because a probability bound without the exact count factor would be insufficient here.

Both integrands vanish outside a fixed bounded interval of $y$. We have $\log_2 H_j=2l^{9/10}+O(\sqrt l\log l)$, and each admissible $x$ differs from $x_j(y)$ by an integer $w$ with $|w|\le2H_j$. In this paragraph only, use an auxiliary date $q_0=\lfloor\rho_0 l\rfloor$ with a small absolute $\rho_0>0$ regardless of the length of the test. For fixed $w$, if the two labels at $q_0$ agree, so do the tests $F_j$, since $d_j-q_0\ge v_l$ and the relevant reverse letters remain in the continuation. For uniform low $q_0$ bits of $X(y)$, SE (13) bounds the probability of distinct labels by $O(\sqrt{\log(2+|w|)/q_0})=O(l^{-1/20})$.

Given one residue of $X(y)$ modulo $2^{q_0}$, the measure in $y$ on which either fixed input $x_j(y)$ or $x_j(y)+w$ has the prescribed label at $l$ is at most $C_{a,s}2^{-q_0}l^{-1/2}$. Indeed at $q_0$ its count $u$ is fixed and its position runs in a progression of step $3^{j+J+u}$. TSL (11) bounds the number of successful positions by
$$
  C_a\frac{2^{l-q_0}3^{-(d_j-u)}}{3^{j+J+u}\sqrt l}
                          = C_a R_*2^{-q_0}l^{-1/2}.
$$
Each position uses an interval of $y$ of length $1/(sR_*)$. The count tolerance and the modulus restriction in TSL (11) hold for small enough fixed $\rho_0$. The event of disagreement at $q_0$ depends only on those same low bits. Summing over the disagreeing residues, the offsets with the factor $1/(2H_j)$, and then the $O(\sqrt l\log l)$ counts costs $O(l^{-1/20}\log l)$. The rounding in counting the offsets is exponentially small. Thus
$$
 \int A\Phi_l\,d\mu_i
     =s\int_{\mathbb R} A(y)C(R_*y)
                       \sum_{|j|\le J}F_j(x_j(y))\,dy
          +O(l^{-\delta}).                                     \tag{13}
$$

### 3.3. The remaining count after a coarse observation

Take $b_*=\lceil2m+l^{1/4}\rceil$, $h=2b_*$ and
$$
                        P=A(I(a-B_{b_*})).
$$
For large $l$, $h\le l/20$ and $b_*\le h-3h^{4/5}$. On $F_j(x_j(y))=1$ the difference between $A(y)$ and $P$ is exponentially small in $b_*$. Indeed $|f(y)-x_j(y)/R_j|\le R_*^{-1}$ and the good prefix through $v_l$ bounds the correction from $b_*$ to $v_l$ by $C_K2^{-2\sigma b_*+b_*^{3/4}}$. The remaining correction is at most $W_{v_l}(3/2)^{d_j-v_l}$, exponentially small in $l$ even after the Lipschitz cost. The same approximation holds on the infinite good paths. This change in (13) costs less than any inverse power, by the same formula with constant tests or by the bounds in §3.2.

For short observations the following direct argument proves the reduction. It permits arbitrary bounded tests and uses only IC for the projection.
Fix $U=R_*y\bmod 2^q$ with $0\le U<2^q$. The integration over the real line in (13) now sums over $y=(U+2^q k)/R_*$ for all integers $k$, with factor $s2^q/R_*$ in front of the expectation in $U$. For each $j$ the count $u=u_q(x_{ij})$ is fixed. The position after $q$ steps varies over a full class of step
$$
          Q=s3^{j+J+u},\qquad
          R'=2^{l-q}3^{-(d_j-u)},\qquad Q/R'=s2^q/R_* .
$$
A positive final label restricts these positions to $[1,aR']$. The required test there is the label $(d_j-u,a)$ at $l-q$ with $G_{v_l}$ and the prefix weight $P$. All are read from the label after a further $\lfloor c_0l\rfloor$ steps for a small absolute $c_0>0$, since $d_j-u-\lfloor c_0l\rfloor\ge v_l$. This includes the case where the remaining number of ones equals the number of reverse letters retained. In the latter case disregard the initial zeros of the remaining word.

Use IC (34a) on that interval, with a fixed large power, say 20. Choose $c_0$ small first, then $\rho$ small enough that $\log Q$ is in the allowed range and $Q2^{c_0l}/R'$ is exponentially small. This removes the class with error $O_a(l^{-20})$ per $j$ in the normalization $Q/R'$. Again we may extend $G_{v_l}$ to $G_{d_j-u}$ using TSL §4.1, since $0.89(d_j-u)\le v_l\le0.97(d_j-u)$. Apply (10) at length $l-q$, count $d_j-u$, with $d_0=h$ and a sufficiently high power. Equation (13) becomes
$$
 \begin{split}
 \int A\Phi_l\,d\mu_i
   &= \sum_{S}\rho_h(P)(S)\,\mathbb E[C\,Q_{i,S,h}]
                      +O(l^{-\delta}),\\
 Q_{i,S,h}
   &=\sum_{|j|\le J}\pi_{l-q-S}(d_j-u_q(x_{ij})-h).
 \end{split}                                                     \tag{14}
$$
On $G_h$, $S\le3h$ for large $l$, so all lengths are positive. Also $\mathbb E Q_{i,S,h}\le1$ by the binomial marginal of each $u_q(x_{ij})$ and summation over $j$.

### 3.4. Projection with a distinguished row

We prove (14) also for the indicated sums of count tests at any fixed $\rho<1$. We detail the projection since for $q>\sigma l$ a bounded real interval does not even span one full period in (4).

Write $R(k,d)=2^k3^{-d}$. We use JP (12), the extension of TSL (12) to nonzero initial exponents, with at most four inputs
$$
                    3^{h_i}X+c_i,\qquad
        0\le h_i\le k^{2/3},\qquad c_i\in\mathbb Z
$$
with arbitrary offsets. The input called the target has exponent $h_1$. On an interval of length $H=aR(k,d)/3^{h_1}$, take a test of the joint labels after $f$ steps of modulus at most one, zero unless the target has count increment $d$ and position $a$ after $k$ steps. The final label is read from the continuation. Assume $|d-k/2|\le c_2 k$ and $0<c_3\le f/k\le c_4$ with $c_2,c_4$ sufficiently small absolute constants. Restricting the uniform integer $X$ in this interval to one class modulo an odd $Q\le e^{c_5 f}$ changes the mean by $O_{a,c_3}(k^{-1/2-\xi_0})$ for some absolute $c_5,\xi_0>0$. Endpoints may be rounded, at exponentially small cost.

Indeed use $\omega=1/4$ in JP (12). We have $k^{2/3}\le f^{3/4}$ for large $k$, $H\ge 2^{2f}$ for small enough $c_2,c_4$, and $R(k,d)/(3^{h_1}H)=1/a$. Here $d$ counts only the new odd steps. We spell out how the initial exponents cancel. In the comparisons of JP §4, condition on the first $f$ bits of $X$. The full exponent of the target, actual or retained auxiliary, is $C$, including $h_1$. Its position is affine in the remaining integer with coefficient $3^C$. This follows from JP (8), (9) also for a negative rounded relative exponent, because the total exponent including the reference count is nonnegative. The exceptional events are read from the low bits, and retained auxiliary counts have $0\le C-h_1\le2f$ by the central windows and the mesh error $o(f)$. Use value zero on auxiliary labels without the prescribed target outcome. With $Q_0=Q$ or $1$, TSL (11) bounds the proportion of the conditional progression that can contribute by
$$
    C_a\frac{R(k-f,d+h_1-C)}{3^C Q_0\sqrt k}\,
                       \frac{2^f Q_0}{H}\ll_a k^{-1/2}.
$$
Indeed $R(k-f,d+h_1-C)=R(k,d)3^{C-h_1}2^{-f}$. All remaining counts and moduli fit TSL (11) by the small upper bound on $f/k$.

For the density comparison of JP §5 let $r$ be its reference, $u,v$ its two counts, $L_0=\lfloor f/2\rfloor$ and $h'_1$ the rounded exponent of the target relative to this reference. Its period and reference interval length are
$$
          P_0=3^{h_r+u+v}Q_0,\qquad
          H'=H\,3^{h_r+u+v}2^{-L_0}.
$$
Increasing the reference position by $P_0$ increases the target position in JP (9) by $3^C Q_0$ where $C=h_r+u+v+h'_1$. This is exact even for $h'_1<0$ since the floor has a fixed translation and the increment is integral. Thus at most $O_a(H'/(P_0\sqrt k))$ points of any given class in that interval can contribute by the same bound at time $L_0$. This applies to both discarded positive densities JP (10) and the absolute signed discrepancy JP (11), exactly as in TSL (14). The number of other rows is bounded and JP sums the category errors for that fixed number. Boundary errors are exponentially small since $H\ge2^{2f}$ and $h_i=o(f)$. This proves the projection estimate.

### 3.5. Passing to a long observation

By linearity fix one summand in $C$ and one target row $x_{ij}$ in (13). Fix the fractional part $\theta$ of $R_*y$ in that integral. Every row needed is of the form $3^{a_i(0)} X+c_i(0)$ for $X=\lfloor R_*y\rfloor$, with fixed integer offsets depending on $\theta$ and exponents $j'+J+e_{i'}$ for its row index $(i',j')$. Include the additional input $X$ itself with exponent zero. Relabel the target as row one. There are at most four inputs. We integrate over the entire real line, hence sum over **all** integers $X$, with coefficient
$$
                    s/R_* = 3^{a_1(0)}/R(l,d_j).
$$
The terminal event of row one restricts this sum to a finite interval.

At elapsed date $v$ write $a_i(v)$ for the absolute exponents updated by the corresponding counts, $a_*(v)$ for the minimum, $h_i=a_i(v)-a_*(v)$, $k=l-v$ and $d=d_j-(a_1(v)-a_1(0))$. The current positions can be expressed as $3^{h_i}X'+c_i'$ with integer offsets and a minimizing row as reference $X'$. The normalized sum in this history is over all integers $X'$ with coefficient $3^{h_1}/R(k,d)$. The target event implies
$$
                       1\le 3^{h_1}X'+c_1'\le aR(k,d).
$$
This gives an interval of length $aR(k,d)/3^{h_1}$ up to endpoint rounding. Its location may be arbitrary. We keep the weight $P$ on the first $b_*$ reverse letters of the target and the regularity restriction $G_{v_k}$, $v_k=\lfloor0.46k\rfloor$. Here $b_*=\lceil 2m+l^{1/4}\rceil$ from §3.3 and $h=2b_*\le(l-q)/20$ for large $l$. Thus this weight is retained even at the last cut.

Take $f=\lfloor c_6(l-q)\rfloor$ for a sufficiently small fixed $c_6>0$ such that $f<q$ and all projection estimates below apply. Split $[0,q-f)$ into a bounded number of pieces of length at most $c_7f$ for a sufficiently small fixed $c_7>0$. Use $[q-f,q)$ as the last piece. The number of pieces can depend on $\rho$. At the starts and ends of pieces keep only histories in which every accumulated count differs from half the elapsed length by at most $l^{3/5}$. In the fair experiment the discarded probability is $O_\rho(e^{-c l^{1/5}})$ by the binomial marginals. On retained histories $h_i=O(l^{3/5})$ and $|d-k/2|=O(l^{3/5})$.

At a piece of length $p$ first weaken $G_{v_k}$ to $G_{v_{k-p}}$ in the normalized sum. The cost is $O_{a,K,\rho}(l^{-20})$. Indeed drop the other tests in the absolute error and project the target progression of step $3^{h_1}$ by IC (34a) after a sufficiently small fraction of $k$ steps. Both restrictions are still read from that label because the number of ones left exceeds $v_k$. At modulus one apply TSL §4.1, since $0.89d\le v_{k-p}\le v_k\le0.97d$ for small enough $c_6$. This use of projection avoids multiplying an exponential tail bound by the number of residue classes.

Group the reference integers by their low $p$ bits. For each residue the new exponents and offsets are fixed. The next minimum position runs over a full class of step $3^b$, $b=a_*(v+p)-a_*(v)\in[0,p]$. Indeed every coefficient on the unused integer is $3^{a_i(v+p)-a_*(v)}$. Subtract the appropriate power of the new minimum to see that the new offsets are fixed, irrespective of their sizes. With updated quantities denoted by primes, the exact coefficient identity is
$$
             2^p\frac{3^{h_1}}{R(k,d)}
                         =3^b\frac{3^{h'_1}}{R(k-p,d')}.
$$
Thus one may use a fair average over these low bits, followed by the new normalized sum restricted to the class and multiplied by $3^b$. Even on a first discarded history this latter sum in absolute value is $O_{a,\rho}(l^{-1/2})$ by TSL (11) on the target progression of step $3^{h'_1+b}$. Indeed the exponents and count deviations can increase from a retained start by at most $p$, and $p\le c_6(l-q)$. This justifies charging discarded histories by their fair probabilities.

After a nonfinal piece, at least $f$ steps remain until $q$. Apply §3.4 at the new date to remove the class of step $3^b\le e^{c_5 f}$. The entire test is read from the joint labels after these $f$ steps, since only the counts at $q$ and the target continuation with its reverse prefix are needed. The cost in the normalized sum is $O_{a,\rho}(l^{-1/2-\xi_0})$ since the interval length times its coefficient is $a$ up to an exponentially small error. In particular the successive replacements compare expectations with a fair history to the current cut and an actual integer continuation thereafter. They do not assert preservation of the full intermediate parity strings.

After the last piece the count test is known. Use IC (34a) directly on the remaining target progression of step $3^{h'_1+b}$ and length $aR(l-q,d')$, with a small fixed fraction of $l-q$ as delay. First choose that fraction to retain $G_{v_{l-q}}$, then take $c_6$ sufficiently small for the modulus bound. The error is $O_{a,\rho}(l^{-20})$ in the normalization. Extend regularity to $G_{d'}$ by TSL §4.1 and apply (10) with $d_0=h$. The resulting count is $d'=d_j-u_q(x_{ij})$ in the fair law, exactly as in (14). Dropped histories can be restored in this formula by the bounded prefix mass and their exponentially small probability. Integrate over $\theta$, sum over the $O(\sqrt l\log l)$ target rows, and use the coefficient bound on $C$. The total projection error is $O(l^{-\delta})$ for any fixed $\delta<\min(\xi_0,1/20)$. This proves (14) for the longer observations.

### 3.6. A binomial estimate

Put $L=l-q$. For any $h\ge1$ with $4h\le L/2$ we claim
$$
 \sum_{S=h}^{4h}\Pi_h(S)\,
     \sum_v\frac{(\pi_{L-S}(v-h)-\pi_L(v))^2}{\pi_L(v)}
                         \le \frac{4h}{L-4h}.                   \tag{15}
$$
Use $0\le v\le L$ in this sum. In $L$ fair bits let $V$ be the total number of ones and $S$ the time of the $h$-th one. On $S\le4h$ the event $S=s$ is determined by the first $4h$ bits, and the conditional distribution of $V$ is $h+\operatorname{Bin}(L-s,1/2)$. By conditional Jensen, the left side is bounded by the same expected squared discrepancy of the law of $V$ conditional on the whole first $4h$ bits.

For clarity, in the Walsh basis on all $L$ bits let $P_r$ be the sum of the characters indexed by subsets of size $r$ divided by $\sqrt{\binom Lr}$. The $L+1$ functions $P_r$ are permutation invariant and orthonormal, so form an orthonormal basis for functions of $V$. The squared discrepancy of the conditional law relative to $\pi_L$ is the sum of squares of the conditional means of $P_r$ for $r\ge1$ by Parseval. After conditioning on the first $4h$ bits only the characters supported there remain. Thus the expected discrepancy is
$$
                  \sum_{r=1}^{4h}\frac{\binom{4h}r}{\binom Lr}
                    \le\sum_{r\ge1}(4h/L)^r
                    =\frac{4h}{L-4h}.
$$
This proves (15).

For each $S$ in the central band in (9), Cauchy–Schwarz gives
$$
 \begin{split}
 |\mathbb E[C(Q_{i,S,h}-Q_i)]|^2
  &\le \mathbb E[|C|^2 Q_i]\,
           \sum_v\frac{(\pi_{L-S}(v-h)-\pi_L(v))^2}{\pi_L(v)} .
 \end{split}                                                     \tag{16}
$$
Indeed apply it over $U,j$ with weight $\pi_L(d_j-u_q(x_{ij}))$. In the second factor the counts $u_q(x_{ij})$ have identical binomial marginals. For each value of such a count the $v=d_j-u_q(x_{ij})$ in that marginal sum are distinct as $j$ varies. The support of the shifted binomial lies in $[0,L]$. This also explains why no factor $J/\sqrt l$ occurs in (16).

On the central band (9) bounds $\rho_h(1)$ by a fixed multiple of $\Pi_h$ plus a remainder of arbitrarily small inverse power in total mass. Drop this remainder and the tails at that cost in (14), using $|\mathbb E[C(Q_{i,S,h}-Q_i)]|\le2$. More precisely retain at each $S$ the fraction of weight giving the minimum of $\rho_h(1)(S)$ and the stated multiple of $\Pi_h(S)$. Apply (16), (15) on the retained part and Cauchy–Schwarz over prefixes. This gives
$$
 \left|\int A\Phi_l\,d\mu_i
                -\mathbb E[CQ_i]\int A\,d\mu_i\right|
 \ll \sqrt{h/l}\,
       \left(\int |A|^2\,d\mu_i\,\mathbb E[|C|^2 Q_i]\right)^{1/2}
           +O(l^{-\delta}).                                     \tag{17}
$$
For both the constant term and the squared weight we used (8) with $d_0=h$ and the approximation of $A$ by $P$ on infinite good paths. The factor $\sqrt{h/l}$ is $O(\sqrt{m/l}+l^{-3/8})$. Take $A=1,m=1$ for the first assertion of (11). For its second assertion use $(A-\int A\,d\bar\mu_i)/2$ in (17) and normalize. Use any fixed $\delta<\min(\xi_0,1/20)$ in (11).

## 4. Proof of Theorem 3

Choose $K$ so large that $\mu_1,\mu_2$ still have a nonzero common part, possible by monotone convergence. Their probability normalizations do too. In (11) use at each scale the test
$$
                       C_l=\frac{Q_1-Q_2}{Q_1+Q_2},
$$
with value zero at a zero denominator. Let $\Phi_l$ be its average as in §3. The difference of the means under $\bar\mu_1,\bar\mu_2$ is $E_l+O(l^{-\delta})$, and $\mathbb E[C_l^2 Q_i]\le E_l$. By (11) and the squared test the two variances are at most $E_l+O(l^{-\delta})$.

For $l'<l$ in the geometric sequence with $l'\le(l-q)/100$, insert $A=\Phi_{l'}$, $m=l'$ in (11). This bounds the absolute covariance under either law by
$$
 C\sqrt{l'/l}\sqrt{(E_{l'}+(l')^{-\delta})(E_l+l^{-\delta})}
                                +C l^{-\delta}.
$$
For the remaining ratios use Cauchy–Schwarz, increasing $C$ by a fixed factor. On a geometric sequence the matrix of $\sqrt{\min(l,l')/\max(l,l')}$ has bounded row sums. Also $\sum_j j l_j^{-\delta}<\infty$. Consequently the sum of the first $m$ tests has variance at most $C(1+\sum_{j\le m}E_{l_j})$ under each law. Its means differ by $\sum_{j\le m}E_{l_j}+O(1)$. If this sum diverges, testing against the midpoint of the two means gives two errors tending to zero by Chebyshev's inequality. Their sum is at least the mass of the common part of the probability laws, a contradiction. This proves (6). $\square$

### 4.1. What is needed for a long observation

Fix any $\rho<1$ and use a test $C_l$ that is a linear combination of bounded tests of **one** row count at $q$ per term with uniformly bounded sum of absolute coefficients. Then (11) applies to $C_l$ and $C_l^2$ after fixed rescaling. Let
$$
             L_l=\mathbb E[C_l(Q_1-Q_2)],\qquad
             U_l=\mathbb E[C_l^2(Q_1+Q_2)] .
$$
For every finite initial segment of a geometrically growing sequence under the overlap hypothesis we have
$$
             \left|\sum_j L_{l_j}\right|
                      \ll 1+\left(\sum_j U_{l_j}\right)^{1/2}.
                                                                    \tag{17a}
$$
Indeed the same calculation with $U_l$ in the covariance bounds gives variance $O(1+\sum_j U_{l_j})$ for the sum of the smoothed tests under each law. The difference of means is $\sum_j L_{l_j}+O(1)$. The midpoint test has sum of errors bounded below by the common mass. Chebyshev's inequality gives (17a). The constant can depend on the sequence's lower ratio bound. This argument uses no assertion about the full Hellinger distance at large $\rho$.

## 5. The covariance lost after a tie

We give a quantitative version of TA (19)–(20). The author of TA suggested using its covariance comparison at a finite horizon. Here we estimate the whole difference of the two densities, and use an antisymmetric extension for the comparison up to the first tie.

Let $\varphi_v$ be the centered Gaussian density of variance $v$, and set
$$
 P(v,x)=\varphi_{1-v}(x),\qquad \chi(x)=P(q/l,x),\qquad
             G(v,x)=P_x(v,x)^2 .
$$
Write $e_1=0,e_2=e$ and introduce the paths
$$
 Y_{ij}(r)=\frac{2(j+e_i)+2u_r(x_{ij})-r}{\sqrt l},
                              \qquad 0\le r\le q .
$$
The addition of $e_i$ makes a tie equivalent to equality of the exponents on the unused common digits. In fact, conditionally on $\{U\}$, each $x_{ij}$ is an affine function of $\lfloor U\rfloor$ with coefficient $3^{j+J+e_i}$. All the signs at the next step are individually fair given the already revealed low bits and $\{U\}$. A pair of signs is either identical or opposite, with the type known before either sign is read. Uniformly in $U$,
$$
                Q_i=\frac2{\sqrt l}\sum_{|j|\le J}\chi(Y_{ij}(q))
                                +O_e(l^{-1/2}\log l).            \tag{18}
$$
Indeed the local Gaussian approximation to each binomial mass has error $O(l^{-1})$ uniformly, by Stirling's formula on the band of width $\sqrt l\log l$ and a tail bound outside. The even density permits reversing the sign of the argument. A displacement $2e_i/\sqrt l$ in that argument costs another $O_e(l^{-1})$ per summand.

Take two such paths $Y,Z$ starting at $x,y$. Let $\tau$ be their first tie, with value infinity if there is none, and let $A_r$ indicate opposite signs on the step out of $r$. Define
$$
 \Delta(Y,Z)=\frac1l\mathbb E\sum_{r<q}
          {\bf1}_{\{\tau\le r,\ Y(r)\ne Z(r)\}}\,G(r/l,Y(r)).
$$
For some absolute $\delta_1>0$ there is a bounded Lipschitz function $K_l(x,y)$, with both bounds uniform in $l$ and independent of the offsets, such that
$$
      \mathbb E[\chi(Y(q))\chi(Z(q))]
                = K_l(x,y)-\Delta(Y,Z)+O(l^{-\delta_1}).         \tag{19}
$$
We may condition throughout on any value of $\{U\}$, with uniform error.

### 5.1. A weighted use of the pair estimate

By CL (1), for a fixed small $\alpha>0$ the partial sums of
$$
                   1-2A_r-{\bf1}_{\{Y(r)=Z(r)\}}
$$
up to every time through $q$ are $O(l^{1-\alpha})$ except on a set of probability $O(\exp(-c l^{1/2}))$. We can take $\alpha=1/40$ because the initial unscaled gap is $O_e(\sqrt l\log l)$. For a weight $W(r/l,Y(r),Z(r))$ of supremum and Lipschitz constant at most $D$, the expectation of the absolute value of the weighted sum divided by $l$ is $O(D l^{-\alpha/4})$. This holds also for a sum stopped at $\tau$. Indeed partition the time interval into $\lceil l^{\alpha/2}\rceil$ consecutive pieces of almost equal lengths and freeze $W$ at each left endpoint. The frozen terms cost $O(Dl^{-\alpha/2})$ by the maximum bound, with exponentially small exceptional cost. Each coordinate has expected absolute displacement $O(l^{-\alpha/4})$ within its piece by the second moment of the fair increments. This bounds the remaining error also for the stopped sum, by dropping the stopping restriction in the absolute error.

Replace $Z$ after $\tau$ by $Y$, calling the resulting path $Z^*$. Apply Taylor's formula to the product of the two functions $P$ along each pair. Since $P_v+P_{xx}/2=0$, for the original pair the conditional mean increment is
$$
 \frac{1-2A_r}{l}\,P_x(r/l,Y(r))P_x(r/l,Z(r))+O(l^{-3/2}).
$$
All needed derivatives are bounded on $0\le v\le q/l$. For the modified pair the expression is the same before $\tau$, and the leading term from $\tau$ onward is $G(r/l,Y(r))/l$. The weighted estimate replaces $1-2A_r$ by the tie indicator in the original product, both in the full sum and up to $\tau$. At a tie the two derivatives coincide. It follows that the expected terminal product for $(Y,Z^*)$ exceeds that for $(Y,Z)$ by $\Delta(Y,Z)+O(l^{-\alpha/4})$.

### 5.2. The common value before separation

For $x<y$ put $H(v,w)=\chi(v)(\chi(w)-\chi(v))$ on $v\le w$ and extend it antisymmetrically across the diagonal. For $x>y$ use the same expression on $v\ge w$ and the corresponding extension. For $x=y$ put $H=0$. These functions have bounded supremum and Lipschitz constant. The scaled difference changes by $0,\pm2/\sqrt l$ from an integer multiple of $2/\sqrt l$. Thus the ordering is preserved up to $\tau$ and
$$
       \chi(Y(q))\chi(Z^*(q))=\chi(Y(q))^2+H(Y(q),Z^*(q)).
$$
Smooth $H$ by convolution with independent centered Gaussians of standard deviation $l^{-\alpha/40}$ in both variables. The uniform error is $O(l^{-\alpha/40})$. Apply the backward heat semigroup for two independent standard Brownian motions to this smoothed function with terminal time $q/l$. The resulting function vanishes on the diagonal at every time by antisymmetry. Its spatial derivatives up to order four are $O(l^{\alpha/10})$ by differentiation of the smoothing kernel, and the heat equation supplies the corresponding time derivatives.

Apply Taylor's formula along $(Y,Z)$ stopped at $\tau\wedge q$. The terminal value on a tie is zero. The mixed derivative times $(1-2A_r)/l$ is the only leading term, with total remainder $O(l^{-1/2+\alpha/10})$. The mixed derivative has Lipschitz constant $O(l^{\alpha/10})$ also in time. The stopped weighted estimate in §5.1 bounds the expected mixed term by $O(l^{\alpha/10-\alpha/4})$, since there is no tie strictly before $\tau$. Removing the smoothing at both ends proves (19) with
$$
 K_l(x,y)=\mathbb E\chi(x+S_q/\sqrt l)^2+
          \mathbb E H(x+\sqrt{q/l}\,N_1,y+\sqrt{q/l}\,N_2),
$$
where $S_q$ is a sum of $q$ independent fair signs and $N_1,N_2$ are independent standard normals. On each of the two half-planes this is uniformly Lipschitz. The second term vanishes on the diagonal for both choices of extension, so the same bound holds globally.

### 5.3. Cancellation within one system

In a pair from the same system the positions at the first tie differ by the difference of their additive corrections
$$
             Z_r(v)=T^r v-3^{u_r(v)}2^{-r}v .
$$
Indeed the starting positions are multiples of the same $X_i$, and the main terms agree at a tie. Each correction has uniformly bounded expected square root by the one-step contraction of JP (2). The probability that either exceeds $l^6$ at any time through $q$ is therefore $O(l^{-2})$. On $\{\tau\le q\}$ with both corrections small **at** $\tau$, condition on the history there. The offset is an integer of magnitude at most $2l^6$, and the unused digits enter both positions with the same odd coefficient. By SE (13), the expected number of subsequent times at different counts is $O(\sqrt{l\log l})$, by summing the live probability. Thus $\Delta=O(\sqrt{(\log l)/l})$ within either system.

Reindex the second family, writing
$$
        Y_j=Y_{1j},\qquad \widetilde Y_j=Y_{2,j-e},\qquad
        \mathcal I=[-J+e,J]\cap\mathbb Z .
$$
The initial values of these two paths are identical. For $I\subseteq\mathcal I$ put
$$
 C_I=\frac2{\sqrt l}\sum_{j\in I}
                 \big(\chi(Y_j(q))-\chi(\widetilde Y_j(q))\big),
              \qquad \Delta_{jk}=\Delta(Y_j,\widetilde Y_k).
$$
The paired difference $C_{\mathcal I}$ approximates $Q_1-Q_2$ uniformly to $O_e(l^{-1/2}\log l)$ by (18), since only $O_e(1)$ rows are omitted. For some absolute $\xi>0$, uniformly in $I$,
$$
 \frac4l\sum_{j\in I,k\in\mathcal I}\Delta_{jk}
       \le \mathbb E[C_I(Q_1-Q_2)]+O_{e,\rho}(l^{-\xi})
       \le \sqrt{E_l\,\mathbb E[C_I^2(Q_1+Q_2)]}
                                      +O_{e,\rho}(l^{-\xi}).      \tag{20}
$$
Indeed apply (19) to the four products at $j,k$, always writing the path from $j$ first. The four $K_l$ terms cancel. The two cross deficits both enter with a plus sign. Retain just the one displayed and use the preceding estimate for the within-system deficits. There are $O(l\log^2 l)$ pairs, and $|C_I|\ll\log l$, so the power errors retain a power saving. The last inequality is Cauchy–Schwarz. All averages hereafter include the uniform fractional part of $U$.

## 6. Departures and residual shifts

We first prove the short-horizon part of necessity in Theorem 2. For every $\delta>1$ we seek membership for all sufficiently small $c>0$. Section 8.5 extends this to the stated range. Fix $1/2<\rho<1$ and put
$$
                  \kappa=1-\rho,\qquad \lambda_0=\frac{2}{1+\rho}.
$$
It suffices, for every such $\rho$, to prove membership for
$\delta=\lambda_0+\omega$ with arbitrarily small $\omega>0$. Indeed the weights decrease as $\delta$ increases, and $\lambda_0\downarrow1$ as $\rho\uparrow1$. Take $\omega$ sufficiently small depending on $\rho$ and then
$$
  0<\epsilon<\omega/100,\qquad 0<c\ll_{\rho,\omega,\epsilon}1,\qquad
  m=\lfloor cn\rfloor,\qquad r=2m,\qquad l=2(n+m).               \tag{21}
$$
Here $n$ denotes the length parameter **after** the cut at $r$, so the half-length in (4) is $n+m$. We take $n$ sufficiently large. In particular $r+m<q/2$. Write
$$
 \begin{split}
    W(n)&=W_{\delta,c}(z,n),\qquad
    V(n)=n^{-\beta}+\sup_{\kappa n/2\le N\le2n}W(N),
         \qquad 0<\beta<\min(\xi,1/10),\\
    A(N,i)&=[z\lambda^N3^i].
 \end{split}
$$
The letter $V$ here refers to an interval of lengths, distinct from the measure $\mathcal V$. We specify dependence on $c$ where it matters for absorption. Constants multiplying a separate inverse power of $n$ may depend on all fixed data.

### 6.1. Resetting a pair at an even time

For the pair $Y_j,\widetilde Y_k$ set
$$
    H_s=\tfrac12\sqrt l\,(\widetilde Y_k(s)-Y_j(s)),\qquad
    S_s=2u_s(x_{1j})-s,\qquad
    B_d=\sum_{s<d}{\bf1}_{\{H_s=0,\ A_s=1\}} ,
$$
where $A_s$ is the opposite-sign indicator of §5. The letter $B_d$ now counts forward departures. Both $H$ and $|H|-B$ are martingales. Write $\mathcal F_s$ for the fractional part of $U$ and the first $s$ low bits of its integer part. For even $s$ put $N_s=n+m-s/2$. For $0\le s\le s+h\le q$ we have
$$
 \begin{split}
  \mathbb E(B_{s+h}-B_s\mid\mathcal F_s)
      &\le g_h(A(N_s,j+S_s/2))+C R_s,\\
  g_h(A(N_s,j+S_s/2))
      &\le \mathbb E(|H_{s+h}|\mid\mathcal F_s)+|H_s|+C R_s,\\
  \mathbb E\max_{s\le q,\ s\ {\rm even}}R_s^2
      &\ll_e 1+\sqrt n\log(n+2).
 \end{split}                                                     \tag{22}
$$

To prove this write $X',Y'$ for the two positions at $s$, $u,v$ for the two odd counts since the start, and $Z_1,Z_2$ for their additive corrections. Since $X_2=3^e X_1+c_*$ with $c_*=\lfloor3^e\{U\}+tR_*\rfloor$ and $H_s=k-j+v-u$,
$$
             Y'=3^{H_s}\big(X'+3^{j+J-e}c_*3^u2^{-s}-Z_1\big)+Z_2.
$$
Use the third position $\widehat Y=X'+A(N_s,j+S_s/2)$ at the count of $X'$. Indeed $3^{j+J-e}tR_*3^u2^{-s}=z\lambda^{N_s}3^{j+S_s/2}$. Order $Y',\widehat Y$ by count. The higher position equals $3^{|H_s|}$ times the lower plus an integer $D$ known at the cut. Solving for $\widehat Y$ instead when $H_s<0$ gives in both cases
$$
       |D|/3^{|H_s|}\le1+C_e3^{j+J}3^u2^{-s}+Z_1+Z_2 .
$$
The unused digits cancel in $D$. Put $R_s=\sqrt{1+\log(1+|D|/3^{|H_s|})}$. By SE (3), (15) the conditional expected absolute count difference of $Y',\widehat Y$ after another $h$ steps is bounded by $|H_s|+C R_s$. For $X',\widehat Y$ it is precisely the $g_h$ in (22), since the common coefficient on the unused digits is odd. Apply the triangle inequality in both directions, subtracting $|H_s|$ for the departure count. Finally $\mathbb E\sqrt{3^u2^{-s}}\le1$ and $\mathbb E\sqrt{Z_i}\ll1$. The expected maximum of the logarithms of one plus these three nonnegative variables is $O(\log(n+2))$ by a union bound and integration of the tail. The deterministic multiplier contributes $O_e(1+J)$ to $R_s^2$. This proves (22), also at bounded even stopping times.

For a canonical pair $X,X+A(N,i)$ at equal counts on fresh fair bits, the first inequality of (22) holds with $N_s=N-s/2$, initial index $i$ in place of $j$, and $\mathbb E R_s\ll1$ at each fixed time. This is exactly the comparison TSL (6) with $x=z\lambda^N3^i$ and a finite remaining horizon. The factor $3^{j+J}$ in the rounding error is absent.

### 6.2. Sums on a band

For $b\ge0$ integral use
$$
 \begin{split}
    L_b&=\{i\in\mathbb Z:b\sqrt n\le |i|<(b+1)\sqrt n\},\\
    I_b&=\{j\in\mathbb Z:(b-1)_+\sqrt n\le |j|\le(b+2)\sqrt n\},
                       \qquad B=b+1 .
 \end{split}
$$
Use $b\le J/(3\sqrt n)$ so $I_b\subset\mathcal I$ for large $n$. The other shells in $W(n)$ together cost less than every inverse power of $n$ by $g_m\le\sqrt m$. Both sets have $O(\sqrt n)$ elements independently of $b$.

Choose $0<\eta<1/10$ sufficiently small in terms of $\epsilon,\delta$, then $c$ sufficiently small. We repeatedly use
$$
  \delta\frac{(j'+v/2)^2}{N'}
       \le (\delta+\epsilon)b^2+C_{\delta,\epsilon}
                        +C_{\delta,\epsilon}v^2/n                 \tag{23}
$$
for $|j'|\le(b+3+\eta B)\sqrt n$ and $(1-5c)n\le N'\le(1+5c)n$. To see this use $(x+y)^2\le(1+\theta)x^2+(1+1/\theta)y^2$ with $x=(1+\eta)b$, taking $\theta,\eta,c$ small enough. We may impose further smallness on $\eta,c$ below. For any $s\le 3m\le3c n$ and any fair sign sum $S_s$, $\mathbb E\exp(C_{\delta,\epsilon} S_s^2/n)\ll1$ by the Gaussian tail after decreasing $c$.

If $|N-n|\le2c n$ and $0\le h\le 3m$, then
$$
 \frac1n\sum_{|j'|\le (b+3+\eta B)\sqrt n}g_h(A(N,j'))
                  \ll_{\delta,\epsilon} e^{(\delta+\epsilon)b^2} V(n).
                                                                    \tag{24}
$$
Indeed split $[0,h)$ into a bounded number of intervals of length at most $cn/2$ with even starting dates $s$. Their number is absolutely bounded since $3m\le3cn$, for large enough $n$. At each start apply the canonical version of (22). The new exponent is $j'+S_s/2$ and the new length parameter $N'=N-s/2$ is in (23). The remaining interval length is at most $\lfloor cN'\rfloor$. In a sum of expectations we may use one common first sign walk for all $j'$, as it has the same distribution for every initial index. Given $S_s$ the new exponents are distinct integers. Multiply and divide by the weights in $W(N')$, use (23) and average. The correction terms contribute $O((b+4)/\sqrt n)$, absorbed by the displayed bound. This proves (24). The same proof applies to partial sums over any subset of the band.

## 7. Bounds for the long count tests

We will show, with constants allowed to depend on all the fixed parameters, that
$$
       \mathbb E[C_{I_b}^2(Q_1+Q_2)]\ll
                              e^{(3\omega/2)b^2}V(n).           \tag{25}
$$
In particular the square root of this estimate costs less in the exponent than $\delta-\lambda_0=\omega$. We use the Gaussian cost of reaching the terminal band from an early departure, and separately control large displacements before that departure.

### 7.1. The height of a tilted excursion

For a matched pair $Y_j,\widetilde Y_j$ write $H^j$ for the gap of §6.1. It starts at zero. Express $|H^j_q|$ as a sum over departures $d<q$ of the heights at $q$ of the excursions killed on their first return. At most one term is positive. Conditional on the history **before** the sign of a departure let $K_i$ denote that killed height at age $i\ge1$, and let $Z_i$ denote the sum of the first $i$ signs from that departure of either member, with the member fixed. Thus $K_1=1$ and $\mathbb E K_i=1$. For $h=q-d$ and any real $\theta$,
$$
            \mathbb E[K_h e^{\theta Z_h}]
                    \ll(1+h\theta^2)(\cosh\theta)^h.             \tag{26}
$$
Indeed tilt the signs by $e^{\theta Z_h}/(\cosh\theta)^h$, giving conditional sign mean $\tanh\theta$. At each earlier age $i$ the restricted tilt uses the corresponding density at $i$. The CA (10) upper bound and CA (8a) give
$$
             \Pr_\theta(K_i>0)\ll i^{-1/2}+|\tanh\theta|.
$$
This follows by averaging $|Z_i+B_i'|/i$ with $Z_i$ tilted and $B_i'$ an independent fair sign sum, using the first two moments. The estimate works for either orientation by translating the fair input and changing the sign of the integer offset at the tie. After the first step, the tilted conditional mean increment of the killed height is at most $|\tanh\theta|$ while alive and zero thereafter, since activity is predictable. Summing proves (26).

Put $X_d=j+S_d/2$ with $S$ the first sign walk from §6. At a departure both sign sums through $d$ coincide. Write $L=l-q$. For every small $\epsilon_0>0$ and $0<\epsilon'<\epsilon_0/4$, (26) gives
$$
   \mathbb E\!\left[K_h
       \exp\left(-\frac{(1-\epsilon')(2X_d+Z_h)^2}{L}\right)\right]
            \ll_{\epsilon_0}
       \exp\left(-\frac{4(1-\epsilon_0/2)X_d^2}{L+2h}\right).
$$
For the proof set $L'=L/(1-\epsilon')$. Use $e^{-x^2/L'}\le \exp(\theta x+L'\theta^2/4)$ and $\cosh\theta\le e^{\theta^2/2}$ with $\theta=-4X_d/(L'+2h)$. The factor $1+h\theta^2\ll1+X_d^2/(L'+2h)$ is absorbed by the slack in $\epsilon_0$.

Let $S^*$ be any third sign walk from zero, adapted to the same filtration and conditionally fair. It can also be one of the two members. For $y\ge0$, if $|S_d^*|<y\sqrt n/2$ then $|S_q^*|\ge y\sqrt n$ requires a displacement of at least $y\sqrt n/2$ after $d$. By TSL (15a) the conditional expected height on that event is at most $C e^{-c_0 y^2}$ with an absolute $c_0>0$. Apply that bound starting just after the departure, allowing one sign for this first step and enlarging $C$ for small $y$. No independence is required. By Hölder's inequality on the probability with density $K_h$, the preceding Gaussian estimate with the event $|S_q^*|\ge y\sqrt n$ inserted on the left is at most
$$
 C_{\epsilon_0}\exp\left(-\frac{4(1-\epsilon_0)X_d^2}{l+q-2d}\right)
      \left(e^{-c_{\epsilon_0}y^2}
                      +{\bf1}_{\{|S_d^*|\ge y\sqrt n/2\}}\right). \tag{27}
$$
For instance interpolate the Gaussian bound with exponent $1-\epsilon_0/4$ and the event bound with exponent $\epsilon_0/4$, using that the Gaussian factor is at most one.

### 7.2. Comparison of weights before the departure

Choose $\omega$ small enough that $\delta=\lambda_0+\omega<\lambda_0^2$. Choose $\epsilon_0>0$ so small that $\delta<(1-\epsilon_0)\lambda_0^2$ and $2\epsilon_0\le\omega/100$. Extend $N_d=n+m-d/2$ to odd $d$ in the next inequality only. With $v=1-d/l\ge\kappa$,
$$
 n\left(\frac{\delta}{N_d}-\frac{4(1-\epsilon_0)}{l+q-2d}\right)
   \le \frac{n}{n+m}
           \left(\frac{\delta}{v}-\frac{2(1-\epsilon_0)}{2v-\kappa}\right)
   \le \omega+2\epsilon_0 .
$$
Indeed the parenthesis is increasing on $[\kappa,1]$, since $2v/(2v-\kappa)\ge\lambda_0$. The bound at one is positive. This explains the choice of $\delta$ just above $\lambda_0$.

For dyadic $w=1,2,4,\ldots$ with $w\le q$ and a possible departure date $d$ put
$$
 a_w=(\lfloor d/w\rfloor-1)_+ w,\qquad
 M_d=\max\left(1,\
   \max_{\substack{w\le q\ {\rm dyadic}\\ S'\in\{S,S^*\}}}
   \frac{|S'_{a_w}-S'_{a_{2w}}|}{\sqrt n(w/n)^{1/4}}\right).
$$
Take $a_{2w}=0$ for $2w>q$. The intervals have length at most $2w$. The dates decrease from $(d-1)_+$ to zero. By telescoping and including at most one last sign,
$$
  |S_d|+|S_d^*|\le C M_d\sqrt n,\qquad
             |S_d-S_{a_w}|\le C M_d\sqrt n\,(w/n)^{1/4},
$$
with absolute constants since $q\le3n$.

Fix a dyadic $w_0$ between $\nu n/2$ and $\nu n$, with $\nu>0$ sufficiently small depending on the fixed parameters. Require $2w_0\le\lfloor c\kappa n\rfloor$. For every $w\le w_0$ and $s=a_w$ put $X_s=j+S_s/2$. We claim
$$
 e^{-4(1-\epsilon_0)X_d^2/(l+q-2d)}
     \le C\exp\big((3\omega/2)b^2+C_1\omega M_d^2\big)
                                     e^{-\delta X_s^2/N_s}       \tag{28}
$$
with $C_1$ absolute. To see this, multiply $X_d^2/n$ by the coefficient difference just estimated. We have $|X_d|/\sqrt n\le b+2+CM_d$, so this costs at most $(6\omega/5)b^2+C'\omega M_d^2$ by the elementary square inequality. Replacing $N_d$ in the positive term by $N_s\ge N_d$ can only help. Replacing $X_d$ by $X_s$ there adds at most
$$
        (C/\kappa)\nu^{1/4}M_d(b+2+M_d).
$$
Take $\nu$ small so this is bounded by $(\omega/5)b^2+C''\omega M_d^2$. All constants multiplying $\omega M_d^2$ can thus be absolute. We will require $\omega$ sufficiently small compared with the absolute Gaussian constants below, before fixing $\epsilon_0$ and $\nu$.

### 7.3. A fresh interval before the departure

Let $D_d^j$ indicate a departure at $d$ of the matched pair at $j$. For any choices of $S^*$ as above, one per $j$, we claim
$$
 \frac1n\sum_{j\in I_b}\sum_{d<q}
       \mathbb E\left[D_d^j
             e^{-4(1-\epsilon_0)X_d^2/(l+q-2d)}
                 {\bf1}_{\{|S_d^*|\ge y\sqrt n/2\}}\right]
          \ll e^{-c_8 y^2} e^{(3\omega/2)b^2} V(n)
                         \qquad (y\ge0).                         \tag{29}
$$
Here and below the case $y=0$ removes the indicator.

First treat $M_d\le2$ with $w=w_0$, $s=a_w$. There are $O_\nu(1)$ possible $s$. All dates with the same $s$ are in $[s,s+2w)$ and all the starts $s$ are even. In (28) the weight involving $X_s$ is known at $s$. Drop the restriction on $M_d$ after applying the bound and count all departures in this interval truncated at $q$. By (22) their conditional expectation is at most $g_{\lfloor cN_s\rfloor}(A(N_s,X_s))+C R_s$, since $N_s\ge\kappa n$. For $s=0$ sum the metric multiplied by $e^{-\delta X_s^2/N_s}$ over the distinct initial $j$. For $s>0$ the point masses of $S_s$ are $O_\nu(1/\sqrt n)$ since $s\ge w_0$. For each $j$ the sum over $X_s$ with the Gaussian weight is bounded by $N_s W(N_s)$ before multiplication by this point bound. The normalized total in either case is $O_\nu(V(n))$. The correction costs $O_{e,\nu}(n^{-1/4}\sqrt{\log(n+2)})$ by (22), also absorbed. Since $y$ must be bounded in this case, this suffices.

Otherwise group by $M\le M_d<2M$ with dyadic $M\ge2$, and by a maximizing width $W$ and one of the two sign walks attaining the maximum. For large $n$ a maximizing width here is at least eight, since an increment of length at most $2W$ cannot reach the threshold for bounded $W$. Put
$$
                 w=\min(W/4,w_0),\qquad s=a_w,\qquad a=a_W .
$$
We have $a>0$ and $a+W\le d<a+2W$. Since $s>d-2w$, we have $s-a\ge W/2$. In particular there are fresh signs before $s$. For fixed $s$ the possible $d$ lie in $[s,s+2w)$ and there are at most three corresponding values of $a$. For each such $a$, $a_{2W}$ is determined by $a,W$. The event
$$
              E=\{|S'_{a}-S'_{a_{2W}}|
                             \ge M\sqrt n\,(W/n)^{1/4}\}
$$
for the chosen sign walk is known at $a$ and has probability at most $2\exp(-c_9 M^2\sqrt{n/W})$ by the sign bound on a deterministic interval of length at most $2W$. Consequently for each possible integer $v$,
$$
              \Pr(E,\ S_s=v)\le C W^{-1/2}
                                        e^{-c_9 M^2\sqrt{n/W}} .  \tag{29a}
$$
Condition at $a$ and use the largest binomial atom on the remaining $s-a$ steps. This reasoning does not condition on the maximizing width. Only the necessary event $E$ is retained.

Apply (28), keeping $E$ and dropping the other restrictions. Count all departures in $[s,s+2w)$ truncated at $q$, using (22) as above. By (29a) and (2), for fixed $j$ the weighted metric part costs at most
$$
      C W^{-1/2}e^{-c_9 M^2\sqrt{n/W}} N_s W_{\delta,c}(z,N_s).
$$
The correction term costs $O_e(n^{1/4}\sqrt{\log(n+2)}\sqrt{\Pr(E)})$ by Cauchy–Schwarz. After summing over $O(\sqrt n)$ indices and dividing by $n$, these bounds including the factor from (28) give
$$
     C e^{(3\omega/2)b^2} V(n)
       (1+\sqrt{n/W})\exp\left(4C_1\omega M^2-c_{10}M^2\sqrt{n/W}\right)
$$
per choice of $s,a$ and sign walk, for some absolute $c_{10}>0$. The number of choices is $O_\nu(1+n/W)$. As $W\le3n$, choose $\omega$ absolutely small so the positive exponent is absorbed by half the negative one. Summing over dyadic $W$ and then $M$ gives (29), since $M\gg y$ on the event in question by the telescoping estimate in §7.2. All bounds are uniform even if the chosen third walk depends on the row indices.

### 7.4. Proof of (25)

For $x,y\in\mathbb R$,
$$
 |\chi(x)-\chi(y)|^2
    \ll_{\rho,\epsilon'} |x-y|
       \left(e^{-(1-\epsilon')x^2/(1-q/l)}
                    +e^{-(1-\epsilon')y^2/(1-q/l)}\right).
$$
Indeed use the evenness of $\chi$ and bound separately the difference by its supremum and by the derivative times the distance on the interval between $|x|$ and $|y|$. Absorb the linear derivative factor into $\epsilon'$. Apply this to the matched pair, so $|x-y|=2|H_q^j|/\sqrt l$. By Cauchy–Schwarz over $j\in I_b$, $C_{I_b}^2$ is bounded by a constant times
$$
 \frac1n\sum_{j\in I_b}|H_q^j|\,
       \big(e^{-(1-\epsilon')Y_j(q)^2/(1-q/l)}
             +e^{-(1-\epsilon')\widetilde Y_j(q)^2/(1-q/l)}\big).
$$
Insert any additional indicator $|S_q^*|\ge y\sqrt n$. For each of these two sums use the killed excursions and (27) with the corresponding member as the sign walk on the excursion. At a departure the two standardized positions agree, and the sign sum there is the $S_d$ of §7.2 for either member. Apply (29) with $y=0$ to the first term in the parentheses of (27), and with the given $y$ to the second. This bounds the expectation by
$$
              C e^{-c_{11}y^2}e^{(3\omega/2)b^2} V(n)
$$
for some $c_{11}>0$. Finally, (18) bounds $Q_1+Q_2$ by a constant plus
$$
         \frac C{\sqrt n}\sum_{i=1}^2\sum_{\sqrt n\le |k|\le J}
                      {\bf1}_{\{|2u_q(x_{ik})-q|\ge |k|/2\}} .
$$
Indeed outside these events the noncentral terms have a summable Gaussian bound in $k/\sqrt n$. For each indicator apply the preceding estimate using that row as the third walk and $y=|k|/(2\sqrt n)$. Their normalized Gaussian sum is bounded. This proves (25).

## 8. A lower bound on the same tests

### 8.1. Detecting departures with a moderate preceding displacement

For a mixed pair $Y_j,\widetilde Y_k$ and $j\in I_b$, let $B^{\rm good}$ count departures at $d<r+m$ with $|S_d|\le\eta B\sqrt n$. Let $B^{\rm bad}=B_{r+m}-B^{\rm good}$. We claim
$$
               \Delta_{jk}\gg_{\rho,\epsilon}
                      e^{-(\lambda_0+\epsilon)b^2}
                           \frac{\mathbb E B^{\rm good}}{\sqrt n}.
                                                                    \tag{30}
$$
Condition just **before** the sign of such a departure. At equal counts the difference of positions is an odd integer offset. The first position has fair remaining digits. CA (10) applies, replacing a negative offset by its positive residue modulo $2^q$ if needed. Fix a small $\epsilon_2>0$ and an integer $q-\epsilon_2 l\le v<q$. Write $h=v-d\asymp l$ and $x=2j+S_d$. The probability that the gap stays positive in absolute value through $v$ and that $S_v-S_d=u$ is at least a constant times $p_h(u)/\sqrt h$. Indeed CA (8a) uses $\mathbb E|u+B_h'|\gg\sqrt h$ by symmetry and the usual binomial bound.

The exponent from the sign sum together with the heat derivative at $v$ is
$$
        \frac{u^2}{2h}+\frac{(x+u)^2}{l-v}.
$$
It has minimum $x^2/(l-v+2h)$ at $u_*=-2h x/(l-v+2h)$. Take $u=u_*+\operatorname{sgn}(x)w$, $\sqrt l\le w\le2\sqrt l$, choosing the positive direction at zero and only using integers of the correct parity. Then $|x+u|\ge\sqrt l$ and the exponent exceeds its minimum by $O_\rho(1)$. Also $|u|=O(\sqrt l\log l)$ on all our bands, so $p_h(u)\gg_\rho l^{-1/2}\exp(-u^2/(2h))$ by Stirling's bounds. The factor preceding the exponential in $G(v/l,(x+u)/\sqrt l)$ is bounded below. Summing over these $\gg\sqrt l$ choices gives an expected contribution at least
$$
               c_\rho l^{-1/2}\exp(-x^2/(l+v-2d)).
$$
Since $|x|\le(2(b+2)+\eta B)\sqrt n$, $d<3m$ and $l=2(n+m)$, the exponent cost is at most $(\lambda_0+\epsilon)b^2+O_{\rho,\epsilon}(1)$ after choosing $\epsilon_2,\eta,c$ sufficiently small. At each $v$ the surviving excursions from different departures are disjoint and satisfy $\tau\le v$. Sum over these departures and then over $v$, recalling the factor $1/l$ in $\Delta$. This proves (30).

### 8.2. A band of starting pairs

For a small absolute $\eta_0>0$, take all $j\in I_b$ and $k=j+d_0$ with $|d_0|\le\eta_0\sqrt r$. They are in $\mathcal I$ for large $n$. For each such pair, uniformly in the fractional part of $U$ and $|i-j|\le\sqrt r$,
$$
                 \Pr\{\tau\le r,\ S_r=2(i-j)\}\gg1/\sqrt r.      \tag{31}
$$
Indeed the unconditional mass is at least $c'/\sqrt r$ by the local binomial bound for even $r$. By the first-descent estimate in the proof of SE (11), $\Pr(\tau>r/2)\ll |d_0|/\sqrt r$. The signs of the first branch on the second half are fair given the history at $r/2$. Thus the mass lost by requiring $\tau\le r$ is at most $C|d_0|/r$. Choose $\eta_0$ small enough.

Use the second inequality of (22) at $s=r$, $h=m$ on $\{\tau\le r\}$. On $\{\tau=d\}$ for $d\le r$, start the martingale $|H|-B$ at $d$, where the gap is zero. We obtain
$$
 \begin{split}
 \frac{c'}{\sqrt r}
          \sum_{|i-j|\le\sqrt r} g_m(A(n,i))
 &\le\mathbb E\left[{\bf1}_{\{\tau\le r\}}
                         g_m(A(n,j+S_r/2))\right]\\
 &\le 2\mathbb E B_{r+m}+O_e(n^{1/4}\sqrt{\log(n+2)}).           \tag{32}
 \end{split}
$$
This step removes the initial excursion before the first tie.

### 8.3. Departures after a large preceding displacement

For each fixed $d_0$ in the selected range,
$$
 \frac1n\sum_{j\in I_b}\mathbb E B^{\rm bad}(j,j+d_0)
       \ll_{\delta,\epsilon}
         e^{-c_5\eta^2 B^2/c}e^{(\delta+\epsilon)b^2} V(n)
                      +O_e(n^{-1/5})                              \tag{33}
$$
with absolute $c_5>0$ and the first constant independent of small $c$.

For this estimate no third branch is needed. In each experiment use the first even time $s\le r+m$ with $|S_s|\ge\eta B\sqrt n/2$. If it exists it precedes or equals every counted bad departure, by the unit steps. Its probability of existence is $O(\exp(-c_5\eta^2 B^2/c))$ by the maximal inequality for the first sign walk. Apply (22) at that time to all remaining departures through $r+m$. The correction term gives $O_e(n^{-1/5})$ after summation and normalization, by the maximum bound of (22).

The remaining bound is the expectation of $g_{r+m-s}(A(N_s,j+S_s/2))$ on the event of this crossing. It depends only on the first sign path and the index $j$. In the sum of these expectations we may therefore use a single first sign path for every $j$. Its stopping time is common and its overshoot is at most two. The new indices are distinct with $|j+S_s/2|\le(b+3+\eta B)\sqrt n$. At each stopped history (24) gives the bound for their sum, since $|N_s-n|\le2c n$. Multiplication by the probability of crossing proves (33).

### 8.4. Summability at the first power

Write $A_b(n)=n^{-1}\sum_{i\in L_b} g_m(A(n,i))$. Sum (32) over $j\in I_b$ and divide by $n$. Every $i\in L_b$ has $\gg\sqrt r$ choices of $j$ in that sum. Average over the $\asymp\sqrt r$ choices of $d_0$. For the good departures use (30), and for the bad ones use (33). Since $\sqrt{n/r}\ll c^{-1/2}$ and the deficits are nonnegative, we obtain
$$
 \begin{split}
 A_b(n)\le{}&
   C_{\rho,\epsilon,c} e^{(\lambda_0+\epsilon)b^2}
                 \frac4l\sum_{j\in I_b,k\in\mathcal I}\Delta_{jk}\\
 &+C_{\delta,\epsilon}e^{-c_5\eta^2(b+1)^2/c}
                     e^{(\delta+\epsilon)b^2}V(n)+O_e(n^{-1/5}).
 \end{split}                                                     \tag{34}
$$
The constant in the second line is independent of small $c$. In particular the loss from inverting (30) has not been applied to the error for bad departures.

Define the test
$$
           C_l=\sum_{0\le b\le J/(3\sqrt n)}
                              e^{-(\omega-\epsilon)b^2} C_{I_b}.
$$
The sum of absolute coefficients of the individual count tests is bounded independently of $n$, since each $I_b$ contains $O(\sqrt n)$ rows. Their suprema are bounded in terms of $\rho$. Thus §4.1 applies. With the notation there, by (25) and the triangle inequality in the weighted $L^2$ norm,
$$
              \sqrt{U_l}
                 \ll\sqrt{V(n)}
                       \sum_{b\ge0}e^{-(\omega-\epsilon)b^2
                                               +(3\omega/4)b^2}
                 \ll\sqrt{V(n)} .
$$
Multiply (34) by $e^{-\delta b^2}$, apply the first inequality in (20) and sum. Since $\delta-\lambda_0-\epsilon=\omega-\epsilon>0$, the total power error still has a power saving. The omitted shells in $W(n)$ have already been bounded in §6.2. For any prescribed $\zeta>0$ we may take $c$ sufficiently small that the sum of the weighted coefficients in the second line of (34) is at most $\zeta$. We conclude, for constants fixed after this choice, that
$$
                 W(n)\le C L_l+\zeta V(n)+C' n^{-\beta},
                          \qquad U_l\ll V(n).                     \tag{35}
$$

Let $M_h=\sup_{2^h\le n<2^{h+1}}W(n)$, and take one maximizing $n_h$ in each dyadic range. The interval $[\kappa n_h/2,2n_h]$ lies in a union of at most $C_\kappa$ adjacent dyadic ranges, each used at most $C_\kappa$ times as $h$ varies. Since the $M_h$ are bounded by the signed count martingale, for some fixed $D_\kappa$ we have
$$
              \sum_{h=h_0}^H V(n_h)
                    \le D_\kappa\left(1+\sum_{h=h_0}^H M_h\right)
$$
uniformly in the upper index $H$, absorbing the bounded number of boundary terms. Choose $\zeta D_\kappa<1/4$. The lengths $l_h=2(n_h+\lfloor cn_h\rfloor)$ grow geometrically on the even and odd subsequences separately for large $h_0$. Apply (17a) on these two sequences and sum (35) through $H$. With $P_H=\sum_{h=h_0}^H M_h$ this gives
$$
                    P_H\le C(1+\sqrt{1+P_H})+(1+P_H)/4.
$$
It follows that $P_H$ is bounded uniformly in $H$. This proves necessity at $\delta=\lambda_0+\omega$ for sufficiently small $c>0$. The choice in §6 and monotonicity in both parameters give this conclusion for every Gaussian exponent greater than one. The module property gives the assertion for the original intercept.

### 8.5. Changing the horizon

Put $v=1/\delta$ and abbreviate $F_h(n,j)=g_h([t\lambda^n3^j])$. The author of JP suggested using the second comparison in (22) to enlarge the Gaussian width. We give both directions, keeping the exact change of width. For integers $0\le r<n$ and $h\ge0$, let $Z_r$ have the law of $\operatorname{Bin}(2r,1/2)-r$. Then
$$
 \begin{split}
 F_{2r+h}(n,j)-F_{2r}(n,j)
     &\le \mathbb E F_h(n-r,j+Z_r)+C,\\
 \mathbb E F_h(n-r,j+Z_r)
     &\le F_{2r+h}(n,j)+F_{2r}(n,j)+C
       \le 2F_{2r+h}(n,j)+C .
 \end{split}                                                    \tag{35a}
$$
These are the canonical comparisons in (22) averaged at a deterministic cut with initial gap zero. They hold for arbitrary finite lengths by the same proof with as many fair bits as needed. The expectation of the rounding and correction error is bounded absolutely by TSL (6). The first difference counts departures in the indicated time interval.

After summation over $j$ with weight $\exp(-j^2/(vn))$ the weight of $i=j+Z_r$ becomes
$$
 L_{n,r}(i)=\mathbb E e^{-(i-Z_r)^2/(vn)}
                    \le e^{-i^2/(vn+r)} .                        \tag{35b}
$$
Use $e^{-x^2/(vn)}\le e^{\theta x+vn\theta^2/4}$, $\mathbb E e^{-\theta Z_r}=(\cosh(\theta/2))^{2r}\le e^{r\theta^2/4}$ and minimize over $\theta$. If $r\asymp n$, then for $|i|\le\sqrt n\log n$ there is also a reverse bound up to a constant depending only on $v$ and the lower bound on $r/n$. Indeed for $|u-ri/(vn+r)|\le\sqrt r$ the binomial probability at $u$ is $\gg r^{-1/2}e^{-u^2/r}$ by Stirling's formula, uniformly since $u=O(\sqrt r\log r)$. Sum there using
$$
             \frac{(i-u)^2}{vn}+\frac{u^2}r
                =\frac{i^2}{vn+r}
                    +\frac{vn+r}{vnr}\left(u-\frac{ri}{vn+r}\right)^2.
$$
Outside this range of $i$ the Gaussian on the right of (35b) costs less than any inverse power after summation against $F_h$ for $h=O(n)$. Changing $vn+r$ by $O(1)$ changes the weight by a bounded factor on the range. Changing any horizon by $O(1)$ costs $O(n^{-1/2})$ in the normalized sum since $|g_{h+1}-g_h|\le1$. The constant errors in (35a) have this same normalized cost.

Consider $0<c\le2$, and take $0<\alpha<c/2$ with
$$
              v'=\frac{v+\alpha}{1-\alpha},\qquad
              c'=\frac{c-2\alpha}{1-\alpha}.
$$
We claim
$$
                 \mathcal W_{1/v,c}=\mathcal W_{1/v',c'} .
                                                               \tag{35c}
$$
For the forward inclusion, given any large $N$, take $n$ nearest to $N/(1-\alpha)$, $r=n-N$, $h=\lfloor c'N\rfloor$. Then $2r+h=cn+O(1)$ and $vn+r=v'N+O(1)$. By the second inequality of (35a) and the lower bound for (35b),
$$
               W_{1/v',c'}(t,N)\ll W_{1/v,c}(t,n)+N^{-1/2}.
$$
The two lengths are comparable by fixed constants. Taking dyadic suprema and summing proves the inclusion.

For the converse take $r=\lfloor\alpha n\rfloor$. Split the interval $[0,\lfloor cn\rfloor)$ at $2r$. The last piece has length $c'(n-r)+O(1)$. Split the preceding part into a bounded number of intervals with even starts $2s$ and lengths at most $\lfloor c'(n-s)\rfloor$. This is possible since $n-s\ge(1-\alpha)n$. On every piece, including the last, apply the first inequality of (35a) at its start and use (35b). Since
$$
               vn+s\le v'(n-s)\qquad(0\le s\le r),
$$
the normalized cost of the piece is $O(W_{1/v',c'}(t,n-s)+n^{-1/2})$. Sum these bounds by telescoping the left sides before taking dyadic suprema. Again all lengths are comparable and each dyadic range is used by a bounded number of other ranges. This proves (35c).

The invariant of this change is $(c+2v)/(1+v)$. Any two pairs with $0<c\le2$ and that same invariant are related by this change, reversing the roles if necessary. Indeed if $v'>v$ take $\alpha=(v'-v)/(1+v')$, and the formula for $c'$ follows from the invariant. The condition $c'>0$ gives $2\alpha<c$. Horizons $c\ge2$ give the same module as $c=2$ at fixed $v$. In fact by (35a) at the cut $2n$ (the proof also allows $r=n$), followed by SE (13),
$$
   0\le g([t\lambda^n3^j])-F_{2n}(n,j)
        \ll 1+\mathbb E g([t3^{j+Z_n}])
        \ll_t 1+\sqrt{|j|}+n^{1/4}.
$$
Its normalized Gaussian sum is $O_{t,v}(n^{-1/4})$. This proves (2a), including equality with the full metric in the weighted test at $a_*=2$. For two distinct values of $a_*$ choose the same sufficiently small $v>0$ to realize both with positive $c\le2$. Monotonicity of $g_h$ in $h$ gives the inclusion in the stated direction.

Finally take any $a_*<1$. Choose $1<\delta$ so close to one that $2/(1+\delta)>a_*$. Section 8.4 gives membership at this $\delta$ and some $c>0$, hence at an invariant larger than $a_*$. This proves the full necessity assertion. For $a_*>1$ choose $v>1$ sufficiently close to one that $2v/(1+v)<a_*$. Then $c=a_*(1+v)-2v$ is positive and at most two. Thus it remains only to prove sufficiency for $\delta=1/v<1$, as done in §11. The boundary $a_*=1$ corresponds exactly to $c+1/\delta=1$. $\square$

## 9. Covering the arithmetic defects

Fix $s_0<s<1$. Use $c$ from Theorem 2. For $N=2^h$ sufficiently large take $T=2^{-d}N$ with a fixed integer $d\ge1$ so large that $6T\le cN-1$. Partition $[N,2N)$ into $2^d$ intervals of length $T$. In a block starting at $a_0$ put
$$
                  n=a_0+2T-1,\qquad u=n-m\in[T,2T)
$$
for each integer $m$ in the block. For fixed block number the values of $n$ grow geometrically in $h$.

Define $E_*(z)=\{m\ge0:\|z\lambda^m\|>2/15\}$, with $\|\cdot\|$ denoting distance to the nearest integer. For every integer $|j|\le\sqrt n$ let $A=[z\lambda^n3^j]$. Then
$$
                   A3^{u-j}2^{-2u}
                        =z\lambda^m+O(3^{-j}\lambda^{-u}).
$$
The error is exponentially small in $N$ for fixed $d$. Thus for $m\in E_*(z)$ the left side has distance greater than $1/8$ to the nearest integer. We claim uniformly in $j$ that
$$
 \mathcal C_s(E_*(z)\cap[a_0,a_0+T),N)
             \ll_{s,d} \frac{g_{\lfloor cn\rfloor}(A)}{\sqrt n}
                                  +N^{-s/2}.                     \tag{36}
$$

Here are the changes to TT (5) for this displaced count. If $A=0$ the indicated set is empty. Otherwise take $|A|=2^\nu b$ with $b$ odd and positive. At the time $2u$ the number of ones to test is $u-j$, a nonnegative integer for large $N$. The selected indices must have $2u>\nu$ by integrality in the opposite case. Discard $0<2u-\nu\le10\sqrt T$ at a cost $O_{s,d}(N^{-s/2})$. In ED §2 use the points
$$
                      (\gamma(u-j),-(2u-\nu)).
$$
These lie outside every triangle of ED (7). Membership would imply $v\le u-j$ and $d_i\ge 2u-\nu$ by the lattice restrictions there. The final side would then give a representative of $3^{u-j}b$ modulo $2^{2u-\nu}$ of magnitude at most $2^{2u-\nu}/8$. This contradicts the phase test. The margins to the boundary of the rectangle of ED suffice because $|j|\ll_d\sqrt T$ and $T\le u<2T$.

Apply the local probability construction ED (6)–(8) at each retained point. Its integer sites $(v',r)$ have $|r-2u|\le\sqrt T+2$ and $|\gamma(v'-r/2)+\gamma j|\le\sqrt T+3$. They still satisfy the white-site test $\||A|3^{v'}2^{-r}\|>2^{-8}$. All sites are reachable, have marginal probability $\gg_d1/\sqrt T$ by the local binomial bound and occur before $6T$. The interval weights of ED (9) use the same times as before. Its rectangle bounds (11) are uniform in the center, so a common transverse displacement $-\gamma j$ does not affect them. In the positive-gap estimate ED §4 the subsequent Gaussian bounds are summed over strips about the current random position, also uniformly in the center. Thus the expected weight per excursion is $O_s(1)$. At ties CA (20) and the pointwise bound of ED (11) apply as in TT (5). Counting only the departures before $\lfloor cn\rfloor\ge6T$, their expected number is $g_{\lfloor cn\rfloor}(|A|)=g_{\lfloor cn\rfloor}(A)$. The lower bound ED (10) now controls $\sqrt T$ times the retained normalized covering cost at scale $T$. Reflect the covers by $m=n-u$ and enlarge lengths below $\sqrt N$ to $\sqrt N$. Since $T=2^{-d}N$, the normalized cost changes by at most a fixed factor. This proves (36).

Average (36) over $|j|\le\sqrt n$ and add over the fixed number of blocks. By (2) and the lower bound on its Gaussian weight for $|j|\le\sqrt n$,
$$
                     \sum_{h\ge1}\mathcal C_s(E_*(z),2^h)
                                    <\infty .                    \tag{37}
$$
The case $s=1$ follows by monotonicity.

For clarity, the passage from (37) to (1) preserves the summability exponent. Enlarging a set of indices by $C\sqrt N$ in $[N,2N)$ costs at most a fixed multiple of the sum of its costs at $N/2,N,2N$. Enlarge intervals of the three covers and split or extend their lengths into $[\sqrt N,N]$, as in TT §3. This operation and finite unions preserve the $\ell^1$ bound. Write $\varepsilon_m=z\lambda^m-b_m(z)$. The integer $3b_{m+1}(z)-4b_m(z)=4\varepsilon_m-3\varepsilon_{m+1}$ is zero when both indices are outside $E_*(z)$. Conversely a run of vanishing defects on $[m-L,m+L)$ gives $4^L3^L\mid b_m(z)$ and $|\varepsilon_m|\le(3/4)^L/2$. This recovers (37) from (1) by a fixed enlargement. With $L=\lceil C_K\sqrt N\rceil$ as in TT (7), it also gives
$$
           \operatorname{dist}(z\lambda^m,6^{\lfloor K\sqrt N\rfloor}
                                    \mathbb Z)\le2^{-K\sqrt N}
$$
outside sets whose costs on the dyadic ranges are in $\ell^1$, for every fixed $K>0$. Using $K+1$ first proves stability under addition and multiplication by $r/6^i$ for integer $r$ and $i\ge0$. This proves the module assertion and transfers (1) from $z$ to the original intercept by the fixed factors of TA §1.

The all-exponent condition is Borel by taking a countable sequence $s\downarrow s_0$, since each cost lies in $[0,1]$ and depends on finitely many Borel tests at a fixed scale. The case $s=1$ implies a zero asymptotic fraction of nonzero defects. The finite-word covering argument of TT §3 then gives packing dimension zero. This finishes Theorem 1. $\square$

## 10. The infinite metric

There is a quantitative consequence for the limit metric even though the preceding departures were observed only on a short interval. For any fixed $B\ge0$ set
$$
 D_B(n)=\frac{1+\max_{|j|\le B\sqrt n}g([t\lambda^n3^j])}{\sqrt n},
 \qquad D_B^*(h)=\max_{2^h\le n<2^{h+1}}D_B(n).
$$
If $t\in\mathcal W_{\delta,c}$ for any $\delta,c>0$, there exists $C=C_{\delta,c,B,t}$ such that
$$
             \boxed{\displaystyle
             \sum_{h\ge1}\exp\big(-C/D_B^*(h)^2\big)<\infty .}    \tag{38}
$$
In particular this holds under overlap. It implies $D_B(n)\to0$, including the necessary condition TSL (2). It gives a bound of order $\exp(C/x^2)$ for the number of dyadic ranges on which $D_B$ exceeds $x\in(0,1]$. It does not imply summability of any fixed power of $D_B$.

Write $M_k=\sup_{2^k\le m<2^{k+1}}W_{\delta,c}(t,m)$ for $k\ge0$ and
$$
           R_h=2^{-h/4}+\sqrt{M_h}
                           +\sum_{k=0}^h 2^{k-h}M_k .
$$
Then $\sum_h R_h^2<\infty$ since $\sum_k M_k<\infty$. We show uniformly for $0<v\le1$ that
$$
                       D_B^*(h)\le C_1v+C_1e^{C_1/v^2}R_h .      \tag{39}
$$

Start at $m_0=n\in[2^h,2^{h+1})$. While $m_i$ is above a fixed large threshold put $d_i=\lfloor\min(c/4,1/8)m_i\rfloor$ and $m_{i+1}=m_i-d_i$. Take the threshold so large that these lengths decrease at least geometrically. For $G(m,j)=g([t\lambda^m3^j])$, TSL (7) gives
$$
 G(m_i,j)\le g_{\lfloor cm_i\rfloor}([t\lambda^{m_i}3^j])+C+
                   \mathbb E G(m_{i+1},j+U_i-d_i),
               \qquad U_i\sim\operatorname{Bin}(2d_i,1/2).
$$
Iterate with independent binomials, starting at $|j_0|\le B\sqrt n$. At parameter $m_i$ the accumulated index is $J_i=j_0+\operatorname{Bin}(2(n-m_i),1/2)-(n-m_i)$ in law. At the last bounded parameter $m$ we have $\mathbb E G(m,J_i)\ll_{t,B,c}1+n^{1/4}$ by SE (13), since $\log(2+|[t\lambda^m3^{J_i}]|)\ll_t 1+m+|J_i|$. This and the $O(\log(n+2))$ additive constants cost $O(2^{-h/4})$ after division by $\sqrt n$.

At $i=0$ the normalized short metric costs $O_{B,\delta,c}(\sqrt{M_h}+n^{-1/2})$. Indeed a value $L$ of that metric persists at height at least $L/2$ over $\gg L$ consecutive indices by the bounded differences in the introduction, when $L\ge1$. Here $L\le\sqrt{cn}$, so all those indices may be taken on a fixed enlarged band where the Gaussian weight is bounded below.

At later dates with $m_i<v^2 n$ use $g_{\lfloor cm_i\rfloor}\le\sqrt{cm_i}$, giving a total $O_c(v)$ after normalization. For $i\ge1$ with $m_i\ge v^2n$, the probability of $|J_i|>(B+1)\sqrt{m_i}/v$ is at most $2\exp(-c_6m_i/(nv^2))$ by the binomial tail. Indeed the threshold exceeds $|j_0|$ by at least $\sqrt{m_i}/v$. The normalized cost of all these tails is
$$
          \ll_c\sum_{m_i\ge v^2 n}\sqrt{m_i/n}\,
                              e^{-c_6 m_i/(nv^2)}\ll_c v
$$
by the geometric spacing. On the remaining band each point has probability $O_c(1/\sqrt n)$ since $n-m_i\gg_c n$. The normalized mean of the short metric there is at most
$$
                     C_c e^{\delta (B+1)^2/v^2}
                                 (m_i/n)W_{\delta,c}(t,m_i).
$$
Only boundedly many $m_i$ occur in each dyadic range. Summation proves (39). Since $D_B^*(h)$ is bounded by SE (13), we can enlarge $C_1$ so $v=D_B^*(h)/(2C_1)$ is admissible. Substitution gives (38) by increasing $C$ to absorb the factor $D_B^*(h)$ in the resulting lower bound for $R_h$.

## 11. Sufficiency of the weighted test for $0<\delta<1$

Suppose $t\in\mathcal W_{\delta,c}$ with these parameters. We give the replacement for TSL (15c)–(17), using the finite distance on the residual interval. All subsequent limit and domination arguments in TSL §§5–6 then apply. The translation parameter at the top will be $s=t\lambda^{-m}$ with $m=0$ or $m=L$, where $L$ is the bottom length threshold in that argument.

### 11.1. The Gaussian weight at a fixed terminal label

Use TSL §4 with an even current length $l$, target count $d$, $j=l/2-d$, $p=2\lfloor\alpha l/2\rfloor$, $l'=l-p$ and $q=\lfloor\theta l'\rfloor$. Here $\theta$ is the small fraction for the extra comparison steps in TSL §3. Both this fraction and then $\alpha$ may be as small as needed, respecting all upper bounds of that argument. Let $S_i=2u_i(X)-i$ for the first branch on fair bits. The initial shift is
$$
          A_j=[t\lambda^n3^j],\qquad n=l/2-m ,
$$
where at the bottom we allow nonpositive $n$. At $p$ replace the actual second position by the first position plus $[t\lambda^{n-p/2}3^{j+S_p/2}]$ at the first count. Write $\mathcal E_j$ for disagreement of the actual and replacement labels after another $q$ steps.

For any fixed $\epsilon_1>0$ the Gaussian in TSL (15) can be taken as
$$
            \exp\big(-(2-\epsilon_1)(j+S_{p+q}/2)^2/l\big).      \tag{40}
$$
Indeed, in the proof of TSL (14a) at remaining time $k=l-p-q$ and remaining count $d'$, remove the initial even run of length $i\le\sqrt k$ and the regular reverse prefix of $\lfloor(d')^{1/4}\rfloor$ letters. The residual negative-binomial mass is $\Pi_v(w)=(v/w)\pi_w(v)$ with $w=k-O_K(\sqrt k)$, $v=d'-O(k^{1/4})$. For a sufficiently small linear count tolerance the ratio $v/w$ stays in a compact subinterval of $(0,1)$. Stirling's bound and the binary relative entropy inequality give
$$
             \pi_w(v)\ll k^{-1/2}\exp(-2(v-w/2)^2/w).
$$
Since $|(v-w/2)-(d'-k/2)|\ll_K\sqrt k$, this gives the coefficient $2-\epsilon_1$ at cost of a fixed constant. Larger initial even runs and the mixing errors are unchanged, as is the passage to the odd progression in TSL (14a). Now $d'-k/2=-j-S_{p+q}/2$ and $k\le l$, proving (40). The regular reverse restriction with fixed constant $K$ is essential for this use of the estimate.

### 11.2. The error at lengths large compared with the bottom

Choose $\epsilon_1,\eta_1>0$ small, and then a fixed $D>4$ large, so that
$$
          (2-\epsilon_1)(1-\eta_1/2)^2>\delta/(1/2-1/D).
$$
For $l\ge DL$ we have $(1/2-1/D)l\le n\le l/2$. Choose $\theta,\alpha$ sufficiently small as in §11.1, also ensuring $p\le\lfloor c(n-p/2)\rfloor$ and $n-p/2\ge l/4$ for all large $l$. Write
$$
 V_l^*=\sup_{l/4\le N\le l} W_{\delta,c}(t,N).
$$
We claim that over the retained indices of TSL (16), or any subset of them,
$$
 \frac1{\sqrt l}\sum_j
      \mathbb E\left[{\bf1}_{\mathcal E_j}
            \exp\big(-(2-\epsilon_1)(j+S_{p+q}/2)^2/l\big)\right]
            \ll V_l^*+\sqrt{\log(l+2)/l}.                         \tag{41}
$$

By TSL (5)–(7) the unconditional probability of $\mathcal E_j$ is $O((1+g_p(A_j))/\sqrt q)$. On $|S_{p+q}|\le\eta_1|j|$ the exponential in (41) is at most $e^{-\delta j^2/n}$ by construction. Summation gives $O(V_l^*+l^{-1/2})$. For $|j|<\sqrt l$ the same estimate holds without a displacement condition by a constant lower bound on $e^{-\delta j^2/n}$.

On the shell $b\sqrt l\le |j|<(b+1)\sqrt l$, $b\ge1$, we use the following immediate consequence of (2). At any $l/4\le N\le l$, for distinct indices $i$ of absolute value at most $2(b+1)\sqrt l$ and any $0\le h\le p$,
$$
           \frac1l\sum_i g_h([t\lambda^N3^i])
                      \le e^{16\delta(b+1)^2} V_l^*.             \tag{42}
$$
Here take $\alpha<c/8$, ensuring $p\le\lfloor cN\rfloor$. Indeed $i^2/N\le16(b+1)^2$, the indices are distinct and $N/l\le1$. This estimate is used only with an additional small probability.

If $|S_{p+q}|>\eta_1|j|$, either the first $p$ or the next $q$ steps have displacement of magnitude greater than $\eta_1 b\sqrt l/2$. In the second case apply TSL (15b) conditionally at $p$ to the actual and replacement second positions, using the sign walk of the first branch. The resulting bound averaged over histories is
$$
      C q^{-1/2}\exp(-c_7\eta_1^2 b^2/\theta)\,(1+g_p(A_j)).
$$
The normalized offset correction has bounded mean by TSL (6). Sum by (42).

In the first case write $J_p$ for the absolute count gap of the two original branches at $p$. Conditional on that history the cost is at most $C(J_p+R_p^*)/\sqrt q$ by TSL (5), (6), with $\mathbb E\max_{s\le p}(R_s^*)^2\ll\log(l+2)$ as in TSL §4.4. The correction on the large displacement event gains a Gaussian factor by Cauchy–Schwarz. To bound the $J_p$ term use the first even time $s\le p$ at which $|S_s|\ge\eta_1 b\sqrt l/4$. The terminal displacement requires such a crossing and its probability is $O(\exp(-c_8\eta_1^2 b^2/\alpha))$.

As in TSL §4.4, split $J_p$ over the killed excursions of all departures before $p$. For a departure before $s$, the remaining signs after its first step must have displacement at least $\eta_1 b\sqrt l/8$ for large $l$. TSL (15a) bounds the expected contribution by $O(\exp(-c_9\eta_1^2 b^2/\alpha))$ per such start at height one. Their expected number is at most $g_p(A_j)$. At $s$ and later, after dropping the final displacement condition, their conditional expected contribution equals the expected number of remaining departures through time $p$. By the finite canonical comparison in (22) it is bounded by
$$
             g_{p-s}([t\lambda^{n-s/2}3^{j+S_s/2}])+C R_s^* .
$$
In the sum over $j$ take a single first sign walk and hence one $s$. At a stopped history the indices $j+S_s/2$ satisfy the bounds of (42) by the bounded overshoot and are distinct. Use (42) before averaging over the event of crossing. The correction terms are bounded by the same maximum estimate and Cauchy–Schwarz. The two Gaussian factors from the $p$ and $q$ ranges each dominate $e^{16\delta(b+1)^2}$ with summable slack on choosing $\theta,\alpha$ sufficiently small. This gives (41).

### 11.3. The last bounded number of transitions

For $L<l<DL$ the sum on the left of (41) is $o(1)$ as $L\to\infty$, uniformly in these lengths and $m=0,L$. Indeed first take $|j|\le C_0\sqrt l$ for a fixed $C_0$. On that band
$$
                    \max_j g_p(A_j)=o(\sqrt l).                  \tag{43}
$$
To see this along any sequence, pass to a subsequence on which $n/l$ has a limit. For a positive limit (38) applies with a fixed enlarged band, by monotonicity $g_p\le g$. For a nonpositive limit use SE (13) directly, since $\log(2+|A_j|)\ll_t1+\max(n,0)+C_0\sqrt l=o(l)$. This proves (43) by contradiction. Use the unconditional probability bound from §11.2 on that band. Outside it drop the disagreement, then split at $|S_{p+q}|=|j|$. The Gaussian in (40) on the smaller side and a binomial tail on the other give a total $O(e^{-c_{10} C_0^2})$ after normalization. Let $C_0$ tend to infinity.

Start the TSL iteration at even length $k$ with target count $k/2$. For fixed $L$ and $k\to\infty$ the top error tends to zero by (38) at $n=k/2-m$ and the unconditional disagreement bound. At subsequent lengths the normalized coefficient for any current count is bounded, as in TSL §5. The $O(l^{-1/2-\xi'})$ projection errors of TSL (15) sum over its retained band with total $O(w_l l^{-\xi'})$ per length for some $\xi'>0$. They are summable along the geometric cuts. For $l\ge DL$ the sum of the right sides of (41) tends to zero with $L$ by (2), since $[l/4,l]$ meets only boundedly many dyadic ranges and each range is used boundedly many times. For $L<l<DL$ there are boundedly many transitions, handled by (43) and its tail estimate. This supplies the vanishing error used in TSL (17) for both choices of $m$.

All the remaining terms are unchanged. In particular the central bottom lower bound in TSL (18) uses $m=L$ for the small translations and $m=0$ with a finite set of allowed outcomes for the local symmetry. The order of limits in TSL (19) keeps $K$ fixed during the iteration, then removes the restriction on the reverse letters. The two domination arguments of TSL §§6.1–6.2 give (3). This proves sufficiency and completes Theorem 2. $\square$

The estimate (38) retains the loss caused by wide displacements near the end of a long trajectory. A displacement of order $\sqrt l$ when only $r\ll l$ steps remain in a bridge can cost a factor of order $\exp(-C l/r)$. The conditional excursion estimate by itself controls the signs after a departure. It supplies no polynomial lower bound in $r/l$ for the weight of the preceding path. The short intervals of §§6–8 avoid any such bound.

## 12. A series on one sequence of integers

Here we remove the transverse variable and the dyadic supremum from the two open ranges in Theorem 2. Use a real horizon parameter $0<\beta\le2$, and set
$$
       R_\beta(n)=\frac{g_{\lfloor\beta n\rfloor}(b_n(t))}{\sqrt n},
       \qquad \mathcal R_\beta=
          \left\{t:\sum_{n\ge1}\frac{R_\beta(n)}n<\infty\right\}.
                                                                  \tag{44}
$$
Write $\mathcal W(\beta)$ for the common module with parameter $a_*=\beta$ in (2a). We will prove the inclusions
$$
    \mathcal W(\beta)\subseteq\mathcal R_\beta
                 \subseteq\mathcal W(\beta')\qquad(0<\beta'<\beta\le2)
                                                                  \tag{45}
$$
and $\mathcal R_2=\mathcal W(2)$. For every $\delta,c>0$ of parameter $\beta$, we have
$$
       \boxed{\displaystyle
       \sum_{n\ge1}\frac{W_{\delta,c}(t,n)}n<\infty
                        \quad\Longleftrightarrow\quad
       \sum_{n\ge1}\frac{g_{\lfloor\beta n\rfloor}([t\lambda^n])}
                                  {n^{3/2}}<\infty .}             \tag{46}
$$
In particular all the $\mathcal R_\beta$ are Borel modules over $\mathbb Z[1/6]$, by the same rounding bounds as in the introduction.

### 12.1. Delaying the start of the finite comparison

Use $v=1/\delta$ and take $c\le2$ by the tail estimate of §8.5. For brevity put $W(n)=W_{1/v,c}(t,n)$ and retain $F_h$ and $Z_r$ from that section. With $r=vn+O(1)$, the second inequality of (35a) applied at $(n+r,0)$ gives
$$
          W(n)\ll R_\beta(n+r)+n^{-1/2}.                         \tag{47}
$$
Indeed on $|j|\le\sqrt n\log n$ the mass at $j$ of $Z_r$ is comparable to $n^{-1/2}e^{-j^2/(vn)}$, with constants depending on $v$. Outside that range the weight in $W$ gives a negligible tail by $g_{\lfloor cn\rfloor}\le\sqrt{cn}$. The total horizon $2r+\lfloor cn\rfloor$ differs from $\beta(n+r)$ by $O(1)$ by (2a). Taking $r=\lfloor vn\rfloor$ and summing with weight $1/n$ gives the right-to-left implication of (46).

For the second inclusion in (45), choose $v,c$ now corresponding to $\beta'$. Take $vn\le r\le(v+\epsilon)n$ with a sufficiently small fixed $\epsilon>0$. We still have the lower bound on the mass of $Z_r$ just used, uniformly over these integers. Also $2r+\lfloor cn\rfloor\le\lfloor\beta(n+r)\rfloor$ for large $n$. Thus the right side of (47) with $\beta$ holds throughout this range. Average over $r$. For $N\le n<2N$ this gives
$$
          W(n)\ll N^{-1/2}
                  +\sum_{N\le m\le C_{v,\epsilon} N}
                                      \frac{R_\beta(m)}m .
$$
Taking the supremum and summing over dyadic $N$ proves the inclusion. If $\beta=\beta'=2$ we may take $c=2$ and the same argument applies since $2r+2n=2(n+r)$ identically. This proves $\mathcal R_2\subseteq\mathcal W(2)$.

For the remaining implication of (46), the hypothesis $\sum_n W(n)/n<\infty$ is invariant under the changes in §8.5. To see this in (35c), the first comparison uses $n$ nearest to $N/(1-\alpha)$, with bounded multiplicity. In the converse comparison partition $[0,2r)$ into a sufficiently large fixed number $m_0$ of pieces with endpoints $2\lfloor i r/m_0\rfloor$, $0\le i\le m_0$. Each map $n\mapsto n-\lfloor i r/m_0\rfloor$ has bounded multiplicity since it is a fixed positive multiple of $n$ up to bounded rounding. All lengths are comparable, so these comparisons work upon summation with weight $1/n$. The tail at $c\ge2$ is summable as well.

Fix a small $\epsilon>0$ with $32\epsilon<\min(1,v,c,\beta)$. Write $r=\lfloor\epsilon n\rfloor$ and $N=n-r$. The first inequality of (35a) gives
$$
       R_\beta(n)\le
          \frac{F_{2r}(n,0)}{\sqrt n}
             + C W_{1/v',c'}(t,N)+O(n^{-1/2}),
       \quad
       v'=\frac{\epsilon}{1-\epsilon},\qquad
       c'=\frac{\beta-2\epsilon}{1-\epsilon}.                    \tag{48}
$$
Indeed $v'N=r+O(1)$ and $c'N=\beta n-2r+O(1)$. Use the local binomial upper bound on $|j|\le\sqrt N\log N$ and the binomial tail elsewhere. Since $(c'+2v')/(1+v')=\beta$, the weighted sum of the second term is finite by the preceding paragraph. It remains to handle $F_{2r}(n,0)$. This part has no initial Gaussian spread. We obtain one by summing over the initial dates, using a common reverse process.

### 12.2. One reverse process for different initial dates

For a fixed real $x$ and an integer $h\ge0$ let $E_h(x)$ be the sites of the fair sign walk at times $0\le d\le h$ satisfying
$$
                  \big\|x3^{(d+y)/2}2^{-d}\big\|>1/16 ,
$$
where $y$ is the sign sum. Use the capacity $\mathcal C$ of CA (5)–(8), with horizon $h$. In particular $\mathcal C$ is monotone and subadditive in the set of sites by the minimum-source formula there. We claim, uniformly in $x,h$,
$$
              1+g_h([x])\asymp 1+\mathcal C(E_h(x)).             \tag{49}
$$

Put $A=[x]$. The expected number of times at which
$|x-A|3^{u_d}2^{-d}>1/32$ is bounded absolutely, since the expected square root of $3^{u_d}2^{-d}$ is $\vartheta^d$ with $\vartheta=(1+\sqrt3)/(2\sqrt2)<1$. These exceptional sites have bounded capacity by placing their walk probabilities directly there. Outside them the white set at threshold $1/8$ for $A$ is contained in $E_h(x)$, which is itself contained in the white set at threshold $1/32$ for $A$. CA (1) bounds $g_h(A)$ by a constant times the capacity at $1/8$. The lower-bound proof of CA §4 bounds the capacity at $1/32$ by $C g_h(A)$ as well. Indeed at a tie the absolute correction difference must exceed $1/32$, so the point mass at such ties sums to $O(g_h(A))$ by CA (20), while all positive gaps are covered by CA (11) unchanged. Use symmetry for negative $A$. For $A=0$ or $h=0$ the additive constant suffices. This proves (49).

Take an integer bottom level $L_0\ge0$. For $L\ge L_0$ and $z\equiv L\bmod 2$ mark a site if
$$
                        \|t\,2^L3^{(z-L)/2}\|>1/16 .
$$
Starting at $(L,z)$, run fair signs down to level $L_0$, decreasing the level by one and adding the sign to $z$ at each step. Let $\psi_{L_0}(L,z)$ be the probability of reverse initiation at the starting site by CA (7), using these marks. This number is nonnegative and depends only on $t,L_0,L,z$. For $2n\ge L_0$, let $p_d(y)=\Pr(S_d=y)$ for the fair sign walk. Then
$$
 \begin{split}
  1+F_{2n-L_0}(n,j)
    &\asymp 1+
        \sum_{L=L_0}^{2n}\sum_{z\equiv L\ (2)}
                     p_{2n-L}(z-2j)\,\psi_{L_0}(L,z).
 \end{split}                                                     \tag{50}
$$
In fact use $x=t\lambda^n3^j$ in (49) and substitute $L=2n-d$, $z=2j+y$. This gives exactly the indicated marks. The dual identity CA (8) now applies. From every reachable site all its continuations are reachable as well, so the reverse probabilities there agree with the ones defined without any restriction on the starting row. Only finitely many terms are used at each fixed $n,j$. This is the reason for using the real phase before rounding.

### 12.3. Summation at the early dates

Take a large integer $N$, and use the two intervals
$$
             N\le n<(1+\epsilon)N,\qquad
      (1+2\epsilon)N\le m<(1+3\epsilon)N .
$$
Set $L_0=2N-2\lceil2\epsilon N\rceil$. Then $2\lfloor\epsilon n\rfloor\le2n-L_0\le8\epsilon N$ and $2m-L_0\le\lfloor cm\rfloor$ for all large $N$. At any fixed $L,z$ with $L_0\le L\le 2(1+\epsilon)N$ and $z\equiv L\bmod 2$, the early-date walk probabilities satisfy
$$
       \sum_{n:\,2n\ge L}p_{2n-L}(z)
           \ll \sqrt N\exp\big(-z^2/(32\epsilon N)\big),         \tag{51}
$$
where $n$ ranges over the first interval. Indeed
$p_d(z)\ll(d+1)^{-1/2}\exp(-z^2/(4d))$ for $d>0$ by Stirling in the central half and a binomial tail bound outside it. Sum $(d+1)^{-1/2}$ for $0\le d\le8\epsilon N$, including $p_0(z)={\bf1}_{z=0}$.

For every $m$ in the second interval the weight of this same site in the Gaussian sum is
$$
 \begin{split}
  \sum_j e^{-j^2/(vm)}p_{2m-L}(z-2j)
     &=\mathbb E \exp\big(-(z-S_{2m-L})^2/(4vm)\big)\\
     &\ge \exp\big(-(z^2+2m-L)/(4vm)\big)
       \gg_v\exp\big(-z^2/(32\epsilon N)\big).
 \end{split}                                                     \tag{52}
$$
The equality uses parity, the inequality uses Jensen's inequality and the last comparison uses $32\epsilon<v$. Multiply (51) and the comparison with (52) by the common nonnegative $\psi_{L_0}(L,z)$ and sum. Using monotonicity in the horizon and (50) in both directions gives
$$
  \frac1{N^{3/2}}\sum_n F_{2\lfloor\epsilon n\rfloor}(n,0)
              \ll N^{-1/2}+W_{1/v,c}(t,m).
$$
The extra ones in (50) on the right cost $O(N^{-1/2})$ since the Gaussian sum of the weights is $O_v(\sqrt m)$. Average over the second interval of $m$. The first intervals cover all sufficiently large integers by taking successive left endpoints $N'=\lceil(1+\epsilon)N\rceil$, and the second intervals have bounded multiplicity. The weighted hypothesis therefore gives convergence for the first term of (48) with weight $1/n$. Together with (48) this proves (46), and the first inclusion of (45) follows since the sum of the dyadic suprema dominates the logarithmic average. $\square$

### 12.4. The resulting tests

By (45), membership in every $\mathcal R_\beta$ for $0<\beta<1$ is equivalent to membership in every $\mathcal W(\beta)$ in that range. Likewise membership in some $\mathcal R_\beta$ for $\beta>1$ is equivalent to membership in some $\mathcal W(\beta)$ there. To see either implication from $\mathcal R$ use a slightly smaller parameter still on the required side when needed. For $\beta\ge2$ one can always replace the horizon by $2n$ or by infinity, since the residual error at $j=0$ in §8.5 is $O_t(1+n^{1/4})$. In particular
$$
          \sum_{n\ge1}\frac{g([t\lambda^n])}{n^{3/2}}<\infty
                \quad\Longrightarrow\quad \text{both conclusions of (3)}.
                                                                  \tag{53}
$$
This sufficient hypothesis uses all integer indices with their indicated weights. The proof does not infer the unweighted dyadic sum of TSL (1) from it. At the boundary we have $\mathcal W(1)\subseteq\mathcal R_1$ by (45). No reverse inclusion there is asserted.

## 13. Sufficiency on the boundary with a logarithmic factor

We now take the exact horizon $n$ in the single-sequence test. Put
$$
        A_i=\sum_{2^i\le n<2^{i+1}}\frac{R_1(n)}n,\qquad
        \Lambda(x)=\log(e+1/x)\quad(x>0)
$$
using natural logarithms and $e=\exp(1)$ here. A product $x\Lambda(x)^{3/2}$ at zero means zero.

**Theorem 4.** Both conclusions of (3) follow if
$$
          \boxed{\displaystyle
                 \sum_{i\ge0} A_i\Lambda(A_i)^{3/2}<\infty.}      \tag{54}
$$
In particular it is sufficient that
$$
      \sum_{n\ge1}
          (1+\log(1+\log n))^{3/2}\,
               \frac{g_n([t\lambda^n])}{n^{3/2}}<\infty .         \tag{55}
$$
Indeed (55) gives $\sum_i A_i(\log(i+2))^{3/2}<\infty$. If $A_i\ge(i+2)^{-2}$ this bounds the term of (54) up to a constant. Otherwise $A_i\Lambda(A_i)^{3/2}\ll A_i^{3/4}\le(i+2)^{-3/2}$. No necessity of either strengthening is claimed.

We use the iteration of TSL §5 with variable lengths. There are three changes. We keep the exact Gaussian exponent at projection, bound the error after an exponential change of probability on a short sign walk, and average the choices of cut lengths. The last step uses only the series in (54).

### 13.1. The lengths

Define for $i\ge0$
$$
             B_i=\sum_{j\ge0}2^{-|i-j|}A_j .
$$
These numbers are bounded and $B_{i+1}$ lies between $B_i/2$ and $2B_i$. We have
$$
                    \sum_i B_i\Lambda(B_i)^{3/2}<\infty.          \tag{56}
$$
Indeed $\Lambda$ decreases, so the summand is bounded by the sum of $x\Lambda(x)^{3/2}$ over the individual terms $x=2^{-|i-j|}A_j$. Use $\Lambda(x)\le\Lambda(A_j)+|i-j|\log 2$ for positive terms and sum the geometric weights.

As in §11 use a large integer bottom threshold $L$ and $m=0$ or $m=L$. The translation is $t\lambda^{-m}$. For $h=0,1,\ldots$ use the interval of lengths $[X,2X)$ with
$$
 X=2^hL,\qquad i=h+\lfloor\log_2 L\rfloor,\qquad
 Z=1+\min\{\log(h+2),\,\Lambda(B_i)\},                            \tag{57}
$$
where $\Lambda(0)=+\infty$. Consecutive values of $Z$ have ratio between $1/2$ and $2$. Let $M$ be a sufficiently large fixed constant. Partition $[X,2X)$ into $\lceil MZ\rceil$ equal intervals and choose one even length uniformly in the middle third of each, independently. For large $L$ all these sets are nonempty. Include $l_0=2\lfloor L/2\rfloor$ at the bottom. Read the lengths in decreasing order, starting with a top even length $k$. We specify the top transition below.

For a chosen length $l$ the next length is $l-p$ with $p$ even and
$$
                  0<p\le P=\lceil8 X/(MZ)\rceil.
$$
This follows from the sizes of consecutive intervals, also across a boundary and at $l_0$. Use an additional delay $q=\lfloor D P\rfloor$ for a sufficiently large fixed $D$, chosen before $M$. In particular $3^p\le e^{\kappa q}$ for the constant of JP (12). Increase $M$ so that all upper bounds on $p/l,q/l$ from TSL §§3–4 hold with room to spare. We will further increase $M$ below. The two numbers $P,q$ are fixed throughout this interval $[X,2X)$, irrespective of the random choices.

At the top use a fixed small fraction as in TSL. Specifically choose the largest interval whose upper endpoint is at most $(1-\alpha_0)k$ with $\alpha_0>0$ small and fixed. Keep that interval and all the preceding ones down to the bottom. For $M$ sufficiently large and $k$ sufficiently large at fixed $L$, the first cut removes between $\alpha_0 k$ and $2\alpha_0 k$ steps. A fixed additional delay fraction can be chosen to work throughout this range, by first choosing that fraction and then $\alpha_0$ small enough. Every subsequent length has coefficient bounded by an absolute multiple depending on $\alpha_0$ after normalization by $\pi_k(k/2)$, as in TSL §5.

### 13.2. The exact Gaussian and the tilt

Retain the counts of TSL (16), so $|j|=|l/2-d|\le w_l\sqrt l$ with $w_l=\sqrt{C_0\log(2+\log_2 l)}$. Use the notation of §11.1 for the event $\mathcal E_j$, the walk $S$ and $n=l/2-m$. For every nontop transition the proof of TSL (15) gives, up to a fixed factor, per retained count the error
$$
  \frac1{\sqrt l}\left(l^{-\xi_2}+
       \mathbb E\left[{\bf1}_{\mathcal E_j}
                 \exp\left(-\frac{(2j+S_{p+q})^2}{2(l-p-q)}\right)
                   \right]\right)                                \tag{58}
$$
for some fixed $\xi_2>0$. To justify uniformity, JP (12) with two branches and zero initial exponents gives the projection error $O(l^{-1/2}q^{-\xi})$. Here $q\gg l/(1+\log(1+\log l))$. All the other modulus and label restrictions in TSL (15) use only upper bounds on the cut fractions and $3^p\le e^{\kappa q}$. For the Gaussian, in §11.1 remove only initial even runs of length at most $(l-p-q)^{1/4}$ in the main term. Longer runs have negligible total weight. The remaining shift in deviation is $O_K(l^{1/4})$ and the remaining length differs from $l-p-q$ by $O_K(l^{1/4})$. On $|2j+S_{p+q}|\le\sqrt l\log l$ the change in the exponent is bounded. Outside, the earlier Gaussian with any fixed small slack is smaller than every inverse power, which can be charged to the first term of (58). This proves (58) retaining the regularity constant $K$ as in TSL.

For each $j$ put $\theta=-2j/l$ and
$$
          D_s^\theta=e^{\theta S_s}/(\cosh\theta)^s,\qquad
          d\mathbb P_\theta=D_{p+q}^\theta\,d\mathbb P .
$$
The density through $s$ is $D_s^\theta$ by conditional fairness. The tangent bound used in (35b) yields
$$
   \exp\left(-\frac{(2j+S_{p+q})^2}{2(l-p-q)}\right)
          \le e^{-2j^2/l}D_{p+q}^\theta.                          \tag{59}
$$
In fact apply $e^{-x^2/(2b)}\le e^{\theta x+b\theta^2/2}$ with $x=2j+S_{p+q}$ and $b=l-p-q$, then use $\log\cosh\theta\le\theta^2/2$.

Take a fixed large $C_1$ and first consider $|j|\le C_1\sqrt{Zl}$. Here $(P+q)\theta^2\ll1$ uniformly. Write $J_p$ for the count height of the original pair at $p$. We have
$$
          \mathbb P_\theta(\mathcal E_j)
                        \ll q^{-1/2}(1+\mathbb E_\theta J_p).
                                                                  \tag{60}
$$
Condition at $p$. Apply TSL (15b) to the actual and replacement second branches, using the first branch as the sign walk. It gives a bound $C(J_p+R_p^*)e^{-c u^2}/\sqrt q$ for disagreement and displacement at least $u\sqrt q$ on that walk, with $R_p^*$ as in TSL §4.4. For $0\le u<1$ use TSL (5) directly. On successive integral shells the tilt of the last $q$ signs costs at most $\exp(|\theta|(u+1)\sqrt q)$, so summation preserves the bound without the displacement restriction. Also $\mathbb E_\theta R_p^*\ll1$ by Cauchy–Schwarz since $\mathbb E(R_p^*)^2\ll1$ and $\mathbb E(D_p^\theta)^2\le\exp(2p\theta^2)$. This proves (60).

### 13.3. The price of the tilt before departures

Use the first sign walk through $P$, extending it if necessary. For an integer $y\ge0$ let $\tau_y$ be the first even time $s\le P$ with $|S_s|\ge y\sqrt P$, or infinity if there is none. In particular $\tau_0=0$. The stopping probabilities satisfy
$$
                       \Pr(\tau_y\le P)\ll e^{-c_2 y^2}
$$
with absolute $c_2>0$ by the maximal sign inequality under the original fair law.

Express $J_p$ as a sum of the killed heights at $p$ over departures at $d<p$. Given the history before a departure, the tilted mean of that height is bounded by (26), since $(p-d)\theta^2\ll1$. The density on the preceding history is $D_d^\theta$. If $y$ is the integer part of the maximum of $|S_s|/\sqrt P$ over even $s\le d$, then $D_d^\theta\le C e^{C y}$ by $|\theta|\sqrt P\ll1$, allowing one last sign. This choice guarantees $\tau_y\le d$. Drop the upper bound on the maximum and count all departures from $\tau_y$ through the step out of $P-1$ in the fair experiment. By (22) for the canonical pair,
$$
 \mathbb E_\theta J_p
 \ll \sum_{y\ge0}e^{C y}
       \mathbb E\left[{\bf1}_{\{\tau_y\le P\}}
          \big(F_P(n-\tau_y/2,j+S_{\tau_y}/2)+C R^*_{\tau_y}\big)\right].
                                                                  \tag{61}
$$
Here monotonicity extends the remaining metric horizon to $P$. The maximum of $(R_s^*)^2$ through $P$ has expectation $O(\log(l+2))$ by TSL §4.4. Thus the total correction in (61) is $O(\sqrt{\log(l+2)})$ by Cauchy–Schwarz and the stopping probabilities. No comparison of the tilted and fair probabilities of a departure was made without first bounding the density before that departure.

Assume $h\ge3$. At a stopped history with $\tau_y=s\le P$ put
$$
       N=n-s/2,\qquad r=N-P,\qquad
       i'=j+S_s/2,\qquad b=2N-P=l-2m-s-P .
$$
In this paragraph $b$ is an integer length. We have $r\asymp l$ and $l/2\le b\le l$ since $m\le L$ and $M$ is large. Uniformly for the retained central $j$ we have
$$
           e^{-2j^2/l}\le C\exp(C y+c_2 y^2/2)\,e^{-(i')^2/r}.
                                                                  \tag{62}
$$
Indeed $0\le l/2-r=m+s/2+P\ll L+P$. Multiplying $1/r-2/l$ by $j^2$ costs $O(C_1^2 Z(L+P)/l)=O_{C_1}(1)$ since $Z\le1+\log(h+2)$ and $l\ge2^h L$. The cross term is $O_{C_1}(1+y)$ by $|S_s|\le y\sqrt P+2$. The remaining square costs $O(1+y^2/M)$ with an absolute implied constant. Choose $M$ large enough to absorb its quadratic coefficient in $c_2/2$.

In the sum over $j$ after (61), the first sign walk has the same fair law for all $j$. Use a single such walk in these expectations. The $i'$ are then distinct integers at every stopped history. As in (47), the second inequality of (35a) applied at $(b,0)$ after $2r$ steps gives
$$
            \frac1l\sum_{i'\in\mathbb Z} e^{-(i')^2/r} F_P(N,i')
                         \ll R_1(b)+l^{-1/2}.                    \tag{63}
$$
Indeed $b-r=N$ and $2r+P=b$, precisely the boundary horizon. The local binomial comparison applies with $r\asymp l$, while $F_P\le\sqrt P$ suffices beyond $\sqrt l\log l$.

Combining (58)–(63) shows that the total normalized error at $l$ on the central band is at most
$$
     C l^{-\xi_3}
        + C\sqrt Z\sum_{s=0}^{P}\omega_{h,s}\,
                                   R_1(l-2m-s-P)                 \tag{64}
$$
for some $\xi_3>0$. The nonnegative weights are independent of $l$ within $[X,2X)$ and have bounded total, uniformly in $h,L$. In fact take
$$
       \omega_{h,s}=\sum_{y\ge0} e^{C' y+c_2y^2/2}\Pr(\tau_y=s)
$$
with $C'$ sufficiently large. The bound on their sum follows from the maximal inequality. In (64) the factor $\sqrt Z$ comes from $\sqrt{l/q}$. The correction from $R^*$ costs $O(\sqrt{Z\log(l+2)/l})$ by summing the original Gaussian in (59). The retained count window has width $O(\sqrt l\,w_l)$, so all the other power errors retain a power saving.

### 13.4. Summation and the bottom

Average (64) over the choices of the cut lengths. Every integer $l$ in $[X,2X)$ is selected with probability at most $C_M Z/X$ because the intervals are disjoint. For fixed $s$, the map $l\mapsto l-2m-s-P$ is injective on this range, with image in $[X/2,2X]$ on the retained lengths. Thus the expected total of the second term of (64) on the interval is at most
$$
          C Z^{3/2}(A_{i-1}+A_i+A_{i+1})
             \ll B_i\Lambda(B_i)^{3/2}.
$$
Use $l<2X$ for the upper endpoint of the image, and use the convention at zero in (56). The sum tends to zero with $L$ by (56). The power errors total $O(\sum_{h\ge0}(1+\log(h+2))(2^h L)^{-\xi_3})=o(1)$.

For $|j|>C_1\sqrt{Zl}$ simply drop the disagreement in (58) and use (59). The normalized Gaussian sum is $O(e^{-c_3 C_1^2 Z})$ per length. Including the $O_M(Z)$ lengths and taking $C_1$ large gives a bound
$$
                         C_M\big((2+h)^{-3}+B_i^3\big)
$$
on the interval by (57). The second terms sum to $o(1)$ by (56). For the first terms truncate at any fixed large $h_0$. At each fixed $h\le h_0$ the entire normalized error, including the central part, is $o(1)$ uniformly as $L\to\infty$. Indeed the number of lengths is bounded, $q\gg_h l$, and (43) applies on every fixed central band. To justify (43) here, (54) implies membership in $\mathcal R_1$, hence in $\mathcal W(1/2)$ by (45), so (38) holds. For nonpositive limiting $n/l$ use SE (13) as in §11.3. Outside the fixed band use (59) and let the band grow. This reasoning includes $h<3$ and either value of $m$. Finally let $h_0\to\infty$.

The top error tends to zero for fixed $L$ as $k\to\infty$ by (38) and the fixed top fraction. The binomial bridge argument at TSL (18) is uniform for all our choices of dates. In fact the sum of the probabilities of violating the retained windows on that bridge is
$$
        O\left(\sum_{h\ge0} (1+\log(h+2))
                      (2+\log_2 L+h)^{-c_4 C_0}\right)=o(1)
$$
for the large fixed window constant $C_0$. Here the deviation of the conditional mean is at most $C\sqrt{l_0}$ as in TSL §5 for every fixed bottom band $C$. The unrestricted binomial convolution to the bottom is independent of the cuts. The two bottom requirements of TSL (18) hold at $l_0=2\lfloor L/2\rfloor$ for $m=0,L$ as before. We may therefore average the whole lower bound over the choices of cuts. First send $k$ to infinity, then $L$ to infinity, keeping $K$ fixed and finally removing the regularity restriction and exhausting the central band as in TSL (19). Its two domination arguments prove (3) for the original $t$ and every integer $m=L\to\infty$. This proves Theorem 4. $\square$
