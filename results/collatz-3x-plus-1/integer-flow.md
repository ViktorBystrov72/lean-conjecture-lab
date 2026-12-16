# Joint Collatz labels on an integer octave beyond the available binary digits

16 December 2026 · Research manuscript

Use $T(2x)=x,\ T(2x+1)=3x+2$ and let $u_l$ count odd inputs through $l$ steps, excluding the endpoint. Throughout this paper $b$ is a fixed positive integer and
$$
      \gamma=\log_2 3,\qquad \sigma=1-\gamma/2,\qquad
      h_s=N-\sigma s,\qquad
      t=\lfloor N/\sigma-N^{3/4}\rfloor,\qquad
      f=\lfloor h_t/4\rfloor .
$$
Here $2^N$ is the nominal initial scale, and all limits are for $N\to\infty$. In particular $h_t\asymp N^{3/4}$.

At a date $s$ write the counts as $a_i$ and let $a_0=\min_i a_i$, choosing the first minimizing index as reference. Use the representation
$$
 \begin{split}
    Y_i&=3^{a_i-a_0}X+c_i,\quad c_{\rm ref}=0,\\
    P_s&=2^{N-s}3^{a_0},\qquad I_s=[P_s,2P_s).
 \end{split}
$$
The vector of counts and **relative offsets** $(a_i,c_i)_{i=1}^b$ is called the relative state. With fresh binary digits for $X$, after $q$ steps this new relative state is determined by the low $q$ digits alone. Indeed adding $2^q$ to $X$ increases each position by $3^{a_i-a_0+u_q(Y_i)}$, which cancels in the relative offsets at the new minimum count. Thus the relative state evolves by a well-defined transition on fair digits. In particular equality of any two labels at a given date is a property of this state.

## 1. The comparison

**Theorem 1.** At a date $0\le S\le t$, suppose the given nonnegative integer counts and integer offsets satisfy
$$
   \max_i|a_i-S/2|\le N^{3/5},\qquad \max_i |c_i|\le 2^{N^{3/5}}.
$$
Start the integer process using $X$ uniform in $I_S\cap\mathbb Z$. Consider also the following experiment.

1. Run just the relative state from $S$ to $t$ on common fair binary digits.
2. At $t$, given that state, sample $X_t$ uniformly from the integers of $I_t$, using the minimum count at $t$ to define $P_t$. Start the full positions there by the displayed formula for $Y_i$, and continue as actual integer trajectories. On an empty interval use arbitrary values.

For the joint observation $F$ consisting of the relative state at $t$ **and** all counts and positions from $t+f$ onward, there exists $\zeta_b>0$ such that
$$
 \boxed{\displaystyle
 d_{\rm TV}\big(\mathcal L_{\rm integer}(F),
                \mathcal L_{\rm experiment}(F)\big)\ll_b N^{-\zeta_b}.}
                                                                  \tag{1}
$$
This includes the entire partition by equality of finite labels at $t$. The observation excludes the individual absolute positions at $t$. They need not have the uniform reference distribution then.

If $S\le(1-\epsilon)N/\sigma$ with $\epsilon>0$ fixed, the same conclusion holds with $X$ restricted to any class modulo an odd $Q\le\exp(\kappa_b h_S)$ for sufficiently small $\kappa_b>0$. An initial translation of the endpoints of $I_S$ by $O(2^{h_S/2})$ is harmless in either version. Constants in size thresholds may depend on $\epsilon$.

The main input is [Joint projection](joint-projection.md), JP (1). Only its ternary case is needed after the initial date. Later applications use [The limiting kernel](list-kernel.md), LK, [Integer clocks](integer-clocks.md), IC, and [Minimum local time](minimum-local-time.md), ML. All estimates are paper proofs without external review or formal verification. No statement of universal convergence is assumed.

## 2. Proof of Theorem 1

### 2.1. Bounds along the reference law

The fair-digit relative state can be sampled for the entire interval from $S$ to $t$ using one string of independent bits. All its count increments are marginally binomial. Except for $O_b(\exp(-cN^{1/5}))$ probability,
$$
 \max_{S\le s\le t}\max_i|a_i(s)-s/2|\le 2N^{3/5},
 \qquad
 \max_{S\le s\le t}\max_i |c_i(s)|\le 2^{C_b N^{3/5}}.             \tag{2}
$$
For the counts use the maximal sign bound. For the offsets, at $s$ let $r_i=a_i(s)-a_i(S)$, and let $j$ be the minimizing index at $s$. With $Z_i$ the correction determined by the intervening $s-S$ letters, the formula is
$$
 c_i(s)=3^{r_i}2^{S-s}c_i(S)+Z_i
       -3^{a_i(s)-a_j(s)}\big(3^{r_j}2^{S-s}c_j(S)+Z_j\big).
$$
All multipliers $3^{r_i}2^{S-s}$ are at most $2^{C N^{3/5}}$ on the count event. Each correction has bounded square-root mean by JP (2), so a union bound handles all dates and branches. This proves (2). The same proof bounds these corrections simultaneously by $2^{N^{3/5}}$ on every segment between the deterministic cuts below.

At any such good state
$$
          \log_2 P_s=h_s+O(N^{3/5}),\qquad h_s\ge h_t .
$$
Thus $I_s$ is long and positive, and all initial relative exponents $a_i-a_0$ and logarithmic offset sizes are $O_b(N^{3/5})$.

### 2.2. Cut dates

Choose a small fixed $\rho>0$ depending on $b$. At a cut $s<t$ write $D=t-s$. If $D\le\rho h_t$, take $q=D$ as the last step to $t$. Otherwise take
$$
              q=\lfloor \rho\min(D,h_s)\rfloor,\qquad s'=s+q .
$$
For each nonfinal step the next comparison length is
$$
        L=\min\{t-s',\,\lfloor h_{s'}/4\rfloor\}.
$$
For the last step it is $L=f$. These definitions give, for large $N$,
$$
          L\gg_\rho h_t,\qquad q\le 10\rho L,\qquad
                  L\le h_{s'}/4 .                              \tag{3}
$$
Indeed in the nonfinal case $D-q\ge(1-\rho)D$, $h_{s'}\ge(1-\sigma\rho)h_s$ and $D>\rho h_t$. In the final case use $D\le\rho h_t$. There are $O_\rho(\log N)$ cuts since $h_s=h_t+\sigma D$ and $\min(D,h_s)\ge\sigma D$. The cut spacing ensures that a nonfinal comparison has already retained the entire future by $t$. Only the final comparison needs the extra $f$ steps.

### 2.3. One replacement

Take the uniform reference on $I_s$ and reveal its low $q$ bits. On a good state the residue differs from a uniform one by $O(2^q/P_s)$ in total variation. For a given residue the next counts and offsets are fixed. Let $r_i$ now denote the count increment on this piece, and $j$ a minimizing index at $s'$. The new reference value is
$$
    X'=3^{a_j(s)-a_0(s)+r_j}2^{-q}X+
                          3^{r_j}2^{-q}c_j(s)+ Z_j .
$$
Conditional on the residue it runs uniformly in a class modulo $3^p$, $p=a_0(s')-a_0(s)\in[0,q]$, on the translated interval
$$
         I_{s'}+3^{r_j}2^{-q}c_j(s)+Z_j .
$$
These identities follow directly from the affine formula, including the change of reference. On the good segment the translation is bounded by $2^{C_b N^{3/5}}$. Replacing this interval by $I_{s'}$ in the progression costs at most $C(2^{C_bN^{3/5}}+3^p)/P_{s'}$ in total variation, exponentially small in $h_{s'}$ by (3).

Apply JP (1) on $I_{s'}$ with time $L$, modulus $3^p$, initial exponents $a_i(s')-a_0(s')$ and offsets $c_i(s')$. Subtracting the common initial count $a_0(s')$ changes no comparisons. For instance take $\omega=1/10$ in JP. Then $N^{3/5}=o(L^{1-\omega})$, $P_{s'}\ge2^{2L}$, and $3^p\le e^{\kappa L}$ for sufficiently small $\rho$ by (3). Thus after the next $L$ steps all labels and their future change in law by $O_b(L^{-\xi})$ when the restriction modulo $3^p$ is removed. The desired observation is a function of those labels for nonfinal steps. At the final step the already computed relative state at $t$ is fixed before this replacement and retained as additional data. For that step the labels are needed only at $t+f$.

For the initial restriction in the theorem use JP at $S$ with $L_0=\lfloor h_S/4\rfloor$ before any cuts. The assumption on $S$ makes $h_S\gg_\epsilon N$ and $t-S\ge L_0$. The allowed modulus follows after decreasing $\kappa_b$. A translation of $I_S$ of the stated size costs $O((2^{h_S/2}+Q)/P_S)$.

### 2.4. Summation of errors

To compare successive experiments, generate the relative states by fair bits up to a chosen cut, and there use a fresh integer uniform reference followed by the actual deterministic future. At the next cut replace this by an additional segment of fair bits and a fresh uniform integer there. Section 2.3 bounds the difference conditionally on the previously generated history and on the next low residue when good. The probability of a bad state or segment in the fair history is estimated before conditioning further, by (2), and the residue law has the exponentially small discrepancy already given. Summing the resulting errors over the cuts costs $O_b((\log N)N^{-3\xi/4})$ plus smaller terms. The same argument covers the final segment with its extra observation delay. If $S=t$, the unrestricted assertion is immediate. This proves (1), for instance with $\zeta_b=\xi/2$ after increasing constants. $\square$

**Fixed prefix.** In (1) one may replace every $I_s$ by $[P_s P,P_s(P+1))$ with the same integer $P$, uniformly in $P$. The lengths and the errors from switching the reference stay unchanged. The linear part of the formula for $X'$ maps the new endpoints to the corresponding endpoints of the next interval, and JP is uniform in the interval location. The results on minima below use the original positive octave.

## 3. Avoiding premature minima

Here and below an input octave means $2^N\le x<2^{N+1}$, with integer $N$. The following scalar estimate will also be useful on the rare event that several distinct labels survive. For every $A>0$, uniformly for a uniform $x$ in the octave,
$$
 \Pr\left\{\min_{0\le l\le t+f} T^l x<2^{h_t/2}\right\}
                                     \ll_A N^{-A}.               \tag{4}
$$
A fixed integer translation changes the sampling law by $O(2^{-N})$.

To prove (4), for each deterministic $l\in[1,t+f]$ the integer count $u_l(x)$ differs in total variation from $\operatorname{Bin}(l,1/2)$ by $O_A(N^{-A-2})$. For $l\le N$ the law is exact. Otherwise use the cuts of §2 up to $l$ in place of $t$, now with $h_l\gg N^{3/4}$. At every nonfinal cut the one-branch projection IC (34a) at the comparison length $L$ retains both the next count and the actual position, and therefore also the count at $l$. Take its exponent $D$ large enough that $(\log N)N^{-3D/4}=O(N^{-A-2})$, reducing $\rho$ in (3) to accommodate the allowed modulus. Its normalized boundary cost $O(3^p2^L/P_{s'})$ is exponentially small. At the last cut the terminal count is already determined by the newly drawn low bits. No comparison after $l$ is required. The proof of §2 thus gives the asserted total variation bound for the scalar count. No joint approximation of the entire parity string is being used.

By the binomial tail and a union bound over $l$, with the required probability $u_l(x)\ge l/2-N^{3/5}$ simultaneously. The affine lower bound $T^l x\ge 3^{u_l(x)}2^{-l}x$ gives $\log_2 T^l x\ge h_l-\gamma N^{3/5}\ge h_t/2$, proving (4).

For a positive input $x$ let
$$
 m(x)=\min_{l\ge0}T^l x,\quad
 s(x)=\min\{l:T^l x=m(x)\},\quad d_*(x)=u_{s(x)}(x),\quad
 J_2(x)=s(x),\qquad J_3(x)=s(x)+d_*(x).
$$
These data exist for every positive integer. At $m(x)=1$ they are the first clocks of the original problem. We use the following scalar consequences of ML (6), (8), (26)–(28), uniformly on large real octaves $[Y,2Y)$ and a specified odd progression of modulus at most $Y^\delta$ for a sufficiently small absolute $\delta>0$. Writing $h=\log_2 Y$, the global minimum is tight and converges in law to a common probability $\pi$ on positive integers, and
$$
      d_*(x)=h/(2\sigma)+O_{\mathbb P}(\sqrt h),\qquad
      J_2(x)=h/\sigma+O_{\mathbb P}(\sqrt h).                      \tag{5}
$$
The notation $O_{\mathbb P}(\sqrt h)$ means tightness after division by $\sqrt h$. In particular it suffices to subtract the estimates for intervals from one at their two endpoints. The odd count is also the difference of the two clocks $J_3,J_2$. For the probability of $m(x)=1$ alone IC (35) gives the unrestricted density $p=\pi(1)>0$, and IC (34a) removes the small odd modulus by a short initial cut for this forward-invariant event. The scalar minimum tail $\Pr(m(x)>Y_0)\ll Y_0^{-c}$ on unrestricted octaves follows directly from ML (8), since the first failing record is at least the global minimum.

### 3.1. A terminal observation in the experiment

For the experiment of §1, condition on a relative state at $t$ satisfying (2). Write $a_i=a_i(t)$ and $B_i=a_i-t/2$. In this conditional experiment each marginal absolute position is uniform in an odd progression on a translate by $c_i(t)$ of the interval $[P_i,2P_i)$, where
$$
        P_i=2^{N-t}3^{a_i},\qquad \log_2 P_i=h_t+\gamma B_i .
$$
The modulus is $3^{a_i-a_0}$. Its logarithm and the logarithmic offset sizes are $O_b(N^{3/5})=o(h_t)$, so the translation costs exponentially little in total variation. The first $f$ values from these positions are all greater than $2^{h_t/2}$ for large $N$, by the halving bound. The same is true of the positions at $t+f$. By (5) the eventual minimum is below $2^{h_t/2}$ with probability $1-o(1)$, and each marginal minimum law tends uniformly to $\pi$. Since the minimum values lie in a countable discrete space, this convergence also holds in total variation. No independence of the minima on separate surviving branches is claimed.

On the event that each minimum lies below $2^{h_t/2}$, the clocks computed from the full states at $t+f$, with the counts and times already spent added, equal the corresponding clocks computed from the experimental states at $t$. Denote these augmented clocks by $d_{*,i},J_{c,i}$. Formula (5) and $2\sigma+\gamma=2$ yield jointly, uniformly over the good relative states,
$$
 \begin{split}
 d_{*,i}&=\frac{N}{2\sigma}+\frac{B_i}{\sigma}
                                          +O_{\mathbb P}(\sqrt{h_t}),\\
 J_{c,i}&=\frac{cN}{2\sigma}
           +\frac{c-2\sigma}{\sigma}B_i+O_{\mathbb P}(\sqrt{h_t})
                                             \qquad(c=2,3).
 \end{split}                                                     \tag{6}
$$
Indeed the remaining odd count is $(h_t+\gamma B_i)/(2\sigma)+O_{\mathbb P}(\sqrt{h_t})$, and the remaining shortcut time is twice this main term up to the same error. Since $b$ is fixed, marginal tightness suffices for these simultaneous statements.


## 4. The law of a specified partition

Fix $b$ integer shifts $d_i$, independent of $N$, and use the inputs $x+d_i$ with $x$ uniform on the octave. A repeated shift is allowed. On the fair-bit process starting at date zero with counts zero and these shifts, let $\Pi_n$ be the partition of the indices by equality of $(C_i(n),T^n(X+d_i))$, where $C_i(n)=u_n(X+d_i)$. On the integer process write $\Pi_n^{\rm int}$. Fix a partition $\mathcal P$ with $k\ge2$ blocks, and let $R$ consist of one representative of each block. Put
$$
 \beta=\beta_k=k(k-1)/4,\qquad V(y)=\prod_{i<j}(y_j-y_i),
 \qquad Y_n=(C(n)-(n/2){\bf1})/\sqrt n .
$$
For a vector $y$, $y_R^\uparrow$ means the sorted vector of its representative coordinates. For bounded Lipschitz tests on the closed ordered chamber write
$$
 {\cal K}_k(\phi)=\frac{4^{2\beta}}{\prod_{i=0}^{k-1}i!}
 \int_{y_1<\cdots<y_k}
         \phi(y)V(y)\prod_{i=1}^k p_{1/4}(y_i)\,dy,
 \qquad p_v(y)=\frac{e^{-y^2/(2v)}}{\sqrt{2\pi v}} .
$$
This is the normalization of LK.

**Theorem 2.** The following nonnegative finite limit exists and does not depend on the representatives,
$$
     H_{\mathcal P}=\lim_{n\to\infty}
       \mathbb E_{\rm bits}[{\bf1}_{\Pi_n=\mathcal P}
                                   |V(C_R(n))|].                 \tag{7}
$$
For some $\chi>0$ and uniformly over tests with absolute value and Lipschitz constant at most one,
$$
 N^\beta\mathbb E_{\rm int}[{\bf1}_{\Pi_t^{\rm int}=\mathcal P}
                              \phi(Y_{t,R}^\uparrow)]
     =\sigma^\beta H_{\mathcal P}{\cal K}_k(\phi)+O(N^{-\chi}).
                                                                 \tag{8}
$$
The constant in an error bound hereafter may depend on the fixed shifts. We allow $H_{\mathcal P}=0$.

Let $A_i$ be any one of $d_*,J_2,J_3$ for the input $x+d_i$, using the same clock on all branches. Define its normalized version $W_i$ by
$$
 \frac{\sigma}{\sqrt t}\left(d_*-\frac{N}{2\sigma}\right)
 \quad\text{or}\quad
 \frac{\sigma}{(c-2\sigma)\sqrt t}
             \left(J_c-\frac{cN}{2\sigma}\right)\quad(c=2,3),
$$
respectively. Write $\Pi(A)$ for the equality partition by the **exact** values $A_i$. Then for every fixed $j$ and every bounded function $G$ on the positive integers,
$$
 \boxed{\displaystyle
 N^\beta\mathbb E_{\rm int}\!\left[
    {\bf1}_{\Pi(A)=\mathcal P}\phi(W_R^\uparrow)G(m(x+d_j))\right]
 =\sigma^\beta H_{\mathcal P}{\cal K}_k(\phi)\,\pi(G)+o(1).}       \tag{9}
$$
Here $\pi(G)=\sum_a\pi(a)G(a)$. One may choose the index by rank among the distinct clocks, taking any representative of that rank. At the same precision all three partitions agree on the event in (9), their rankings agree and the corresponding normalized values differ by $o_{\mathbb P}(1)$ when $H_{\mathcal P}>0$. In particular the partition by their joint values gives the same answer. The single minimum factor in (9) can select the basin of 1, with weight $p=\pi(1)$.

### 4.1. Proof on fair binary digits

For any fixed tuple of $k$ indices, the unrestricted fixed-translate estimate LK (7) and its proof give
$$
  \mathbb E[{\bf1}_{\text{tuple distinct at }l}
              (1+\|Y_{l,\rm tuple}\|_\infty)^a]\ll_a l^{-\beta_k}
                                                               \tag{10}
$$
for every fixed $a>0$. The bound applies to any $k$ under consideration, including $k+1$, and follows by using a sufficiently large polynomial exponent in LK (7). All pairwise normalized offsets have bounded square-root means by [Fixed lists](list-error.md), LE (9). These estimates apply before restricting the history to any particular partition.

Write $H_{\mathcal P}(l)$ for the expectation in (7) at date $l$. For $l\le l'\le2l$, consider first histories with $\Pi_l=\mathcal P$. The partition at $l'$ is still $\mathcal P$ exactly if the representatives stay distinct. The conditional argument for LK (8), multiplied by $l^\beta$ in the normalized coordinates at $l$, gives an integrated error $O(l^{-1/32})$ for their contribution to $H_{\mathcal P}(l')-H_{\mathcal P}(l)$. Indeed the error on good states is at most $C l^{\beta-1/32}\prod_{i<j,\ i,j\in R}(1+|Y_{l,i}-Y_{l,j}|)$, integrable as claimed by (10). Bad offsets have probability $O(2^{-l^{1/4}/2})$ times a fixed constant, and the weights are polynomial in $l$.

Any other contribution to $H_{\mathcal P}(l')$ requires the representatives and at least one additional index to be distinct at $l$. This follows because equality is absorbing. The conditional expectation of $|V(C_R(l'))|$ is bounded by $C l^\beta(1+\|Y_{l,R}\|_\infty)^{2\beta}$ by the marginal sign moments. Thus the extra contribution is $O(l^{\beta_k-\beta_{k+1}})=O(l^{-k/2})$ by (10) on each enlarged tuple. It is zero if $k=b$. Dyadic summation proves (7) with error $O(l^{-1/32})$.

At date $n$ use the cut $l=\lfloor n^{1-2\kappa}\rfloor$, $\kappa=1/(1000(\beta+1))$. Histories with more than $k$ blocks there cost $O(n^\beta l^{-\beta_{k+1}})=O(n^{-\kappa})$ after scaling, by (10). On the remaining histories leading to $\mathcal P$, necessarily $\Pi_l=\mathcal P$. Apply LK (3), (6) to the representatives and use (10) as in LK (10). The result is
$$
 n^\beta\mathbb E_{\rm bits}[{\bf1}_{\Pi_n=\mathcal P}
                     \phi(Y_{n,R}^\uparrow)]
     ={\cal K}_k(\phi)H_{\mathcal P}+O(n^{-\kappa}).               \tag{11}
$$
In detail the two scaled errors before replacing $H_{\mathcal P}(l)$ by its limit are $O(\sqrt{l/n}+(n/l)^\beta n^{-1/200})$. The exceptional offsets at $l$ have negligible probability as above. This reasoning retains the full partition even though the chamber comparison concerns only the representatives.

### 4.2. A short initial cut pays for a rare event

Use $q=\lfloor\rho_0 N\rfloor$ with $\rho_0>0$ small enough that
$\rho_0\log3<\kappa_b(1-\sigma\rho_0)$ in Theorem 1. Reveal the low $q$ digits of $x$, exactly uniform in the octave. The relative state at $q$ has the fair-bit law. The event of at least $k$ blocks there has probability $O(N^{-\beta})$ by (10) and a finite union over tuples. It is necessary for $\Pi_t^{\rm int}=\mathcal P$.

Except on a set of unconditional probability $O(e^{-cN^{1/10}})$, the counts at $q$ differ from $q/2$ by at most $N^{11/20}$ and every initial-word correction is at most $2^{N^{11/20}}$, by the sign tail and JP (2). On this set of good histories the offsets meet the hypotheses of Theorem 1, by the formula of §2.1 with the fixed shifts. For the minimizing index $i$ the conditional reference runs uniformly in a class modulo $3^{a_0(q)}$ on
$$
           I_q+3^{a_0(q)}2^{-q}d_i+Z_i .
$$
The translation is $O(2^{h_q/2})$. Consequently (1) applies at $S=q$ to every good history. We compare only on histories with at least $k$ blocks. This gives total error $O(N^{-\beta-\zeta_b})$ for any bounded observation of the kind in (1) so restricted, including the history through $q$. The relative experiment from $q$ is precisely the fair-bit continuation, since the unused common bits have odd multiplier in the new reference. Applying (11) at $n=t$ and using $N/t=\sigma+O(N^{-1/4})$ proves (8).

### 4.3. From the finite partition to the first minimum

In the actual integer law, for every $A>0$ outside probability $O_A(N^{-A})$, every branch has its global minimum below $2^{h_t/2}$ and no position up to $t+f$ below that threshold. This follows from (4), ML (8) and a union bound. On this event the clocks of the minima are functions of the states at $t+f$, and the partition at $t$ refines their equality partition. In particular, if the latter has $k$ blocks, having any extra block at $t$ costs $O(N^{-\beta_{k+1}})$ already at $q$ by (10).

On the histories with at least $k$ blocks at $q$ we may therefore pass to the experiment with the error proved in §4.2. There (2) holds apart from a negligible unconditional probability. By §3.1 the conditional minimum of any one chosen branch has distribution $\pi+o(1)$ in total variation, uniformly in these good states at $t$. By (6) every normalized clock equals the corresponding $Y_{t,i}+o_{\mathbb P}(1)$, uniformly, since $h_t=o(t)$. The errors are paid on a set of probability $O(N^{-\beta})$, which is essential here.

On $\Pi_t=\mathcal P$ the total scaled mass of representative vectors with any gap at most $\epsilon$ in $Y_t$ has limsup tending to zero as $\epsilon\downarrow0$, by (11) and the absolute continuity of its limiting measure. This remains true if the mass vanishes in the limit. Thus outside $o(N^{-\beta})$ the distinct blocks remain distinct in every clock with the same strict ordering. Equality within a block persists at all later dates and gives the same minimum clocks. For any chosen rank, use its representative at $t$ when evaluating the conditional minimum. The rank can change only on the exceptional event just bounded. These arguments prove (9) and the simultaneous assertions. $\square$


## 5. What this determines about the first arrival at 1

Let $\mathcal L(x)$ be any of the first odd count, shortcut time, ordinary time or their full vector at the first arrival at 1. Give it a single extra symbol $\bot$ if the input never reaches 1. For a fixed finite family of translates write
$$
       H_{\rm range}=\lim_{n\to\infty}\mathbb E_{\rm bits}
                          [\max_i C_i(n)-\min_i C_i(n)] .
$$
This number is finite and strictly positive when at least two shifts are different. Indeed the range is a convex function of the centered count vector, which is a martingale. Its expectation is nondecreasing and bounded by the sum of the limiting pairwise mean differences $g(d_i-d_j)$ of [Universal return law](shift-entrance.md), SE (3). It is at least each such difference, and $g(d)\ge4$ for $d\ne0$ by SE §2.1.

For every specified index $j$ we have the following first-arrival formula, in the actual integer octave law,
$$
 \boxed{\displaystyle
  \Pr\{\exists i:\mathcal L(x+d_i)\ne\mathcal L(x+d_j)
                    \mid x+d_j\text{ reaches }1\}
     =\frac{2\sqrt{\sigma}}{\sqrt{\pi N}}\,H_{\rm range}
             +o(N^{-1/2}).}                                     \tag{12}
$$
In particular for $x,x+d$ the coefficient uses exactly $g(d)$. Without conditioning, the joint probability of a successful specified member and at least one different label has the displayed coefficient multiplied by $p$. The $\pi$ in $\sqrt{\pi N}$ denotes the circle constant.

To see this, the part of the expected range from histories with at least three blocks is $O(n^{1/2-\beta_3})=o(1)$ by (10), choosing three representatives including a maximizing and a minimizing coordinate when the range is positive. The remaining contribution is precisely the sum of $H_{\mathcal P}(n)$ over the two-block partitions. Thus
$$
       H_{\rm range}=\sum_{|\mathcal P|=2} H_{\mathcal P}.
$$
Moreover ${\cal K}_2(1)=4\mathbb E[(G_2-G_1)_+]=2/\sqrt\pi$ for independent variance-$1/4$ centered Gaussian variables. Apply (9) with $G={\bf1}_{\{1\}}$ and sum over these partitions. The simultaneous conclusion of §4.3 shows that division into two blocks for the minimum clocks agrees with division by the finite labels at $t$ outside $o(N^{-1/2})$ in this calculation. In a block containing a successful member all members are successful with the same clocks. A second block is either unsuccessful or has different clocks. More than two blocks are negligible by (10) at $q$. The same reasoning excludes a difference of first-arrival labels on the one-block event, using §4.3 to rule out premature minima. This proves the joint formula. The denominator in (12) tends to $p>0$, proving (12).

In (9) the requirement that **every** branch have minimum 1 is different. The uniform marginal result of §3.1 alone gives only the factors
$$
          \max(0,kp-k+1)\quad\text{and}\quad p
$$
as lower and upper bounds multiplying $\sigma^\beta H_{\mathcal P}{\cal K}_k(\phi)$ for nonnegative tests in the liminf and limsup, respectively. A separate simultaneous lower bound of the correct order for three consecutive successful branches follows from [Sharp orders](list-refinement.md), LR (1). The additional comparison in [Averaging over powers of three](fan-mixing.md), §7, yields the exact factor $p^k$. Neither independence of the minima nor $p=1$ is assumed here.
