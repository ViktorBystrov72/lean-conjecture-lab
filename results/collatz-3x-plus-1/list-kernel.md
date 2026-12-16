# A limiting kernel for the first merger of Collatz labels

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$. We consider $b\ge2$ branches driven by the same fresh binary digits. At time $m$ the counts are $a_i\in[0,m]\cap\mathbb Z$, and the positions are $3^{a_i}X+c_i$, where $c_i$ are ordinary integers, and $X$ has independent fair low bits. The initial state may be random independently of these fresh bits. The count at time $N$ is $C_i(N)=a_i+u_{N-m}(3^{a_i}X+c_i)$, where $u_l$ is the number of odd inputs in the first $l$ steps. Write $\mathcal D_N$ for the event that all $b$ pairs of count and current position are distinct. Once two such labels coincide they stay equal.

Put
$$
 \beta=b(b-1)/4,\quad
 Y_l=(C(l)-(l/2){\bf1})/\sqrt l,\quad
 V(x)=\prod_{i<j}(x_j-x_i),\quad
 \mathcal W=\{x_1<\dots<x_b\}.
$$
The notation $x^\uparrow$ means sorting into nondecreasing order. For any real function $\phi$ with absolute value and Lipschitz constant at most one on the closed chamber, let
$$
 {\cal K}_b(\phi)=\frac{4^{2\beta}}{\prod_{i=0}^{b-1}i!}
    \int_{\mathcal W}\phi(y)V(y)\prod_i p_{1/4}(y_i)\,dy,\qquad
 p_v(y)=\frac{e^{-y^2/(2v)}}{\sqrt{2\pi v}} .
$$
In particular ${\cal K}_b(1)>0$. For a pair with $a_i\le a_j$, define its initial normalized offset by
$Z^{ij}_m=|3^{a_i-a_j}c_j-c_i|$ and put $Z_m^*=\max_{i<j} Z_m^{ij}$, using the lower-count index first for each pair. The same definition at later dates uses the current affine representation.

**Theorem 1.** Let $m$ be sufficiently large, $N\ge2m$, $Z_m^*\le2^{C_0 m}$ almost surely, and suppose that $\|Y_m\|_\infty$ has bounded moments of all fixed orders uniformly in the initial law under consideration. With $\eta_m=\Pr(Z_m^*>2^{m^{1/4}})$, $\alpha=1/32$ and $\kappa=1/(1000(\beta+1))$,
$$
 \boxed{\displaystyle
 (N/m)^\beta\mathbb E[{\bf1}_{\mathcal D_N}\phi(Y_N^\uparrow)]
     ={\cal K}_b(\phi)\mathbb E |V(Y_m)|
          +O\big(m^{-\alpha}+(m/N)^\kappa+\eta_m^{1/2}\big) .}     \tag{1}
$$
The constant depends on $b,C_0$ and finitely many uniform moment bounds. In particular the formula is additive and valid even when several initial counts coincide.

**Strict-order version.** Formula (1) also holds with $\mathcal D_N$ replaced by the event of no count tie throughout $[m,N]$, with the offset assumptions and the term $\eta_m^{1/2}$ both removed. Thus under the original hypotheses
$$
 (N/m)^\beta\Pr(\mathcal D_N,\ \text{some count tie in }[m,N])
           \ll m^{-\alpha}+(m/N)^\kappa+\eta_m^{1/2}.            \tag{1a}
$$

**Theorem 2.** For any fixed tuple of integer translates $X+d_i$ with initial counts zero at date zero, there is a finite $H\ge0$ such that
$$
 \begin{split}
 H&=\lim_{n\to\infty}\mathbb E\big[{\bf1}_{\mathcal D_n}|V(C(n))|\big],\\
 n^\beta\mathbb E[{\bf1}_{\mathcal D_n}\phi(Y_n^\uparrow)]
      &={\cal K}_b(\phi)H+O_{b,d_1,\ldots,d_b}(n^{-\kappa}).
 \end{split}                                                     \tag{2}
$$
For three consecutive translates $H>0$. Thus if $\tau$ is their first merger time, $P(\tau>n)\sim {\cal K}_3(1)H n^{-3/2}$, and
$$
       \mathbb E[\min(\tau,n)^{3/2}]
           =\tfrac32 {\cal K}_3(1)H\log n+O(1).
$$
The assertion for general fixed translates permits $H=0$.

**Inputs.** We use [Fixed lists](list-error.md), LE §§1–3, the two-weight argument of [Sharp orders](list-refinement.md), LR §§1–2, [Activity of a Collatz pair](shift-collisions.md), SC (1), and the finite synchronization bound SY (1) in [Synchronization](synchronization.md). The positivity in (2) uses the finite cylinders in LE §5 and LR §2.2. The Gaussian kernel is the classical Karlin–McGregor determinant, recalled in LE §2. All assertions concern finite labels, without any hypothesis on convergence of integer trajectories. This manuscript is a paper argument without external review or formal verification.

## 1. A quantitative comparison on a single interval

Take deterministic initial counts and offsets at $m$, with $m\le N/2$, $Z_m^*\le2^{N^{1/4}}$. Put $x=(a-(m/2){\bf1})^\uparrow/\sqrt N$, $v=(1-m/N)/4$. We first show
$$
 \mathbb E[{\bf1}_{\mathcal D_N}\phi(Y_N^\uparrow)\mid\mathcal F_m]
   =\int_{\mathcal W}\phi(y)\det[p_v(y_j-x_i)]_{i,j=1}^b\,dy
        +O_b(N^{-1/200}).                                       \tag{3}
$$
The notation $\mathcal F_m$ just records the initial state. Uniformity in (3) includes arbitrarily large normalized starting coordinates within the count bounds.

### 1.1. Avoiding the walls

Let $L=N-m$. Sort the initial labels by count with any fixed rule for ties. Let $\tau$ be the first local time of any count tie, possibly zero. Let $S_l=\{\tau>l\}$. Under $S_l$ the ordering is strict throughout since no gap changes by more than one per step. For $N/3\le l\le L$, for any pair and $0<z\le1$,
$$
 \Pr(S_l,\ |C_i(m+l)-C_j(m+l)|\le z\sqrt N\mid\mathcal F_m)
                  \ll z+N^{-1/64}.                              \tag{4}
$$
For that pair use the active simple walk from SC §3. Until a count tie, all its gaps are nonzero. On $S_l$ the number of its moves is within $O(N^{1-\alpha})$ of $l/2$ except for probability $O(e^{-c\sqrt N})$, by SC (1) with $\lambda=1/2$. Apply the estimate to the original pair through horizon $N$, without conditioning on $S_l$. Independent extra digits can be supplied. At the deterministic left endpoint of this active-time window the largest atom of the free walk, started at the initial gap, is $O(N^{-1/2})$. The maximal absolute subsequent displacement through the window has mean $O(N^{(1-\alpha)/2})$ and is independent of that earlier value. Thus the probability of visiting the test interval anywhere in the window is $O(z+N^{-1/64})$. This proves (4).

The probability of $\mathcal D_N\setminus S_L$ is $O_b(N^{-1/64})$. For a tie before or at $L-\lceil N^{3/4}\rceil$ the argument of LR §1.2 applies with threshold $2^{2N^{1/4}}$, using LE (9) up to that time and SY at the actual first tie. This costs $O_b(N^{-1/8})$. For a later tie use (4) at $l=L-\lceil N^{3/4}\rceil$ with $z=N^{-1/16}$ and a union bound. Unless a gap is already this small on that scale, some centered count must subsequently move by at least $N^{7/16}/2$ within $\lceil N^{3/4}\rceil$ steps. The maximal sign inequality makes this exponentially unlikely in a positive power of $N$. Only large $N$ is needed here.

### 1.2. An alternating terminal test

Extend $\phi$ to the alternating bounded function $\psi(y)=\operatorname{sgn}(V(y))\phi(y^\uparrow)$, with value zero on ties. Smooth it by convolution with a smooth nonnegative permutation-invariant kernel of integral one supported in the ball of radius $\epsilon=N^{-1/200}$. Call the result $\psi_\epsilon$. Its spatial derivatives of orders $j\le4$ have uniform bounds $O_b(\epsilon^{-j})$ for a fixed choice of the unit-scale kernel. It is alternating, vanishes on all walls, and differs from $\psi$ by at most $\epsilon$ when all pairwise gaps exceed $2\epsilon$ in absolute value.

Define for real $s\in[0,L]$ and $z\in\mathbb R^b$
$$
 F(s,z)=\mathbb E\psi_\epsilon\big(z+\sqrt{(L-s)/(4N)}\,B\big)
$$
with $B$ a vector of independent standard normals. The function is alternating and satisfies $\partial_s F=-(8N)^{-1}\Delta F$, with the same spatial derivative bounds. Write $X_t=(C(m+t)-((m+t)/2){\bf1})/\sqrt N$ in the fixed initial order. Stop both arguments of $F(t,X_t)$ at $\tau$. Conditional on the history, each centered coordinate step is a fair sign divided by $2\sqrt N$ and the sign products are $1-2A_t^{ij}$, with local indices on the activities. Taylor expansion in space and time, using the heat equation to cancel the diagonal terms, gives
$$
 \begin{split}
 \mathbb E[{\bf1}_{S_L}\psi_\epsilon(X_L)]-F(0,x)
   &=\frac1{4N}\sum_{i<j}\mathbb E\sum_{t<L}
       \partial_{ij} F(t\wedge\tau,X_{t\wedge\tau})
                 {\bf1}_{t<\tau}(1-2A_t^{ij})\\
   &\quad+O_b(N^{-1/2}\epsilon^{-3}+N^{-1}\epsilon^{-4}).
 \end{split}                                                     \tag{5}
$$
All expectations here keep the fixed starting history. At $\tau\le L$ the stopped function is zero. For the remainder, expand the spatial step at time $t$ through order two, and replace the time derivative at the new position by its value at the old position at cost $O_b(N^{-3/2}\epsilon^{-3}+N^{-2}\epsilon^{-4})$ per step.

For one pair put $Q_t=\sum_{v<t\wedge\tau}(1-2A_v^{ij})$, $B_t=\partial_{ij}F(t\wedge\tau,X_{t\wedge\tau})$. As in LR (4), SC (1) gives $\mathbb E\max_{t\le L}|Q_t|\ll N^{1-\alpha}$. We have $|B_t|\ll_b\epsilon^{-2}$, and the conditional mean increment of $B_t$ has absolute value $O_b(N^{-1}\epsilon^{-4})$ by one time derivative and the centered spatial step with bounded second derivative. The product rule in discrete time uses $Q_{t+1}$ times this increment, with $Q_{t+1}$ known before the step. Thus the sum in (5) including its prefactor has absolute value $O_b(N^{-\alpha}\epsilon^{-4})$.

The terminal smoothing costs $O_b(\epsilon+N^{-1/64})$ in the discrete expectation by (4) at $L$. In $F(0,x)$ it costs $O_b(\epsilon)$ because the Gaussian differences have bounded densities for $v\in[1/8,1/4]$. Integrating $\psi$ against that Gaussian and sorting by permutations gives exactly the determinant in (3). Since $\alpha-4/200>1/200$, all errors fit in (3), including the replacement of $S_L$ by $\mathcal D_N$. This proves (3).


## 2. Expansion of the Gaussian term

For ordered $x$ (ties allowed), $v\in[1/8,1/4]$, the integral in (3) equals
$$
       V(x)\left({\cal K}_b(\phi)
                     +O_b(\|x\|_\infty+|v-1/4|)\right) .          \tag{6}
$$
With a tie both sides vanish. Otherwise replace row $i$ by the divided difference of $p_v(y-x)$ as a function of $x$ on $x_1,\ldots,x_i$. This extracts $V(x)$. Each new row is the average of the $(i-1)$-st derivative with respect to translation at a convex combination of its nodes, divided by $(i-1)!$. This divided-difference formula follows by iterating the fundamental theorem of calculus over the simplex of convex coefficients. Its $L^1(dy)$ norm is bounded uniformly by a Gaussian derivative norm. Its $L^1$ distance from the corresponding row at all nodes zero and variance $1/4$ is at most $C_b(\|x\|_\infty+|v-1/4|)$, by one more translation derivative and one variance derivative. Both have bounded $L^1$ norm on the variance interval uniformly in translation. Expand the determinant in permutations and telescope the row replacements to get the same bound on the integrated difference, using $|\phi|\le1$. At coincident zero nodes the derivative polynomials, after factoring out the Gaussian from each column, have successive degrees $i-1$ and leading coefficients $4^{i-1}/(i-1)!$. Their determinant is $4^{2\beta}V(y)/\prod_{i=0}^{b-1}i!$. This proves (6), including its uniformity at large $x$.

## 3. Weighted estimates over many scales

We first restrict to initial states satisfying $Z_m^*\le2^{m^{1/4}}$. One may restrict the initial measure to this event without normalizing. We write expectations over the restricted measure in this section. For any large enough fixed $p$ define
$$
  H_l=|V(Y_l)|,\quad W_l=\prod_{i<j}(1+|Y_{l,j}-Y_{l,i}|),\quad
  U_l=W_l(1+\|Y_l\|_\infty)^p .
$$
At all $l\ge m$,
$$
   \mathbb E[{\bf1}_{\mathcal D_l} U_l]\ll(m/l)^\beta .             \tag{7}
$$
At the dyadic dates $l=2^jm$ this follows from LR (3), (5)–(8) with $U$ as second weight, since $H_l\le W_l\le U_l$. At $m$, a repeated label already forces $H_m=0$. All expected initial weights are bounded by the moment hypothesis. At later dyadic dates the probability of violating $Z_l^*\le2^{l^{1/4}}$ is $O_b(2^{-l^{1/4}/2})$ by LE (9), because $\vartheta^{l-m}2^{m^{1/4}/2}$ is bounded for $l\ge2m$, with $\vartheta=(1+\sqrt3)/(2\sqrt2)<1$. The weights at $2l$ are bounded deterministically by a fixed power of $l$, so the additive errors meet the bound of LR (7). For an intermediate date $l'\in[l,2l]$, condition at $l$ and bound $\mathbb E(U_{l'}\mid\mathcal F_l)\ll_b U_l$ by the moments of the normalized centered sign increments. Distinctness at $l'$ implies distinctness at $l$. This proves (7) everywhere.

The quantity
$$
                  A_l=(l/m)^\beta\mathbb E[{\bf1}_{\mathcal D_l}H_l]
$$
satisfies
$$
 \sup_{l\le l'\le2l}|A_{l'}-A_l|\ll l^{-\alpha}
       \quad(l=m\ \text{or}\ l\ge2m),\qquad
 A_{l'}=\mathbb E H_m+O(m^{-\alpha})\quad(l'\ge m).               \tag{8}
$$
To see the first bound, LR (3) applies with $2l$ replaced by $l'$, coefficient $(l/l')^\beta$, and error $O_b(l^{-\alpha}W_l)$ on states with $Z_l^*\le2^{l^{1/4}}$. In detail use the same argument stopped after $l'-l$ steps with normalization $\sqrt l$ throughout. SC controls the maximal covariance through $l$ steps, including all earlier endpoints. For ties use the final $\lceil l^{3/4}\rceil$ steps or the entire interval if shorter. The early-tie case is then empty for shorter intervals, and the final gap bound of LR §1.2 still follows by the maximal sign inequality on at most $\lceil l^{3/4}\rceil$ steps. This proves the stated extension. Integrate it using (7) and the same exceptional probability as above. To reach arbitrary $l'$, sum over complete doublings from $m$ and a possible final partial doubling. The sum of errors is $O(m^{-\alpha})$.

For the part of the initial measure with $Z_m^*>2^{m^{1/4}}$ we only need
$$
   (N/m)^\beta\Pr(\mathcal D_N,\ Z_m^*>2^{m^{1/4}})
                 \ll \eta_m^{1/2}+O(m^{-\alpha}).               \tag{9}
$$
Here probabilities refer to the full law again. Pick a large fixed integer $B=B(C_0)$ such that $\vartheta^{(B-1)m}2^{C_0 m/2}\le1$. Up to $N<Bm$, (9) follows by the trivial bound $\eta_m$. At $Bm$ the full expected square roots of the offsets are bounded by LE (9). The centered counts have bounded moments of all fixed orders by the initial hypothesis and sign tails. Consequently the expected initial weight $W_{Bm}$ restricted to the exceptional initial set is $O(\eta_m^{1/2})$ by Cauchy–Schwarz. Now iterate LR (7) from $Bm$ including its first scale, paying the exponentially small errors from the unrestricted offset bound there and at all later scales. Their total after division by the geometric rate is $O(m^{-\alpha})$. This proves (9). The part of $\mathbb E H_m$ on the exceptional set is also $O(\eta_m^{1/2})$.

## 4. Proof of the two asymptotics

For (1), work first on the restricted measure of §3. Choose
$$
                l=\max(m,\lfloor N^{1-2\kappa}\rfloor).
$$
For sufficiently large $N$, $l\le N/2$. The bound on offsets needed for (3) at $l$ is $Z_l^*\le2^{N^{1/4}}$. If $l=m$ it is automatic. Otherwise, even when $m<l<2m$, LE (9) gives a failure probability at most $C_b(1+2^{m^{1/4}/2})2^{-N^{1/4}/2}$, exponentially small in $N^{1/4}$ since $m\le N/2$. All terms below have at most polynomial size on that exceptional set.

Use (3) conditional at $l$ on $\mathcal D_l$, then (6) at $x=\sqrt{l/N}\,Y_l^\uparrow$. By (7) this yields
$$
 \begin{split}
 (N/m)^\beta\mathbb E[{\bf1}_{\mathcal D_N}\phi(Y_N^\uparrow)]
   &={\cal K}_b(\phi) A_l\\
   &\quad +O\left(\sqrt{l/N}
                    +(N/l)^\beta N^{-1/200}\right).
 \end{split}                                                     \tag{10}
$$
Indeed the error from (6) is bounded after scaling by a constant times
$\sqrt{l/N}(l/m)^\beta\mathbb E[{\bf1}_{\mathcal D_l}H_l(1+\|Y_l\|_\infty)]$. The absolute error in (3) is paid only on the event of distinctness at $l$. Since $2\kappa\beta+\kappa<1/200$, the second error in (10) is $O(N^{-\kappa})$. The first is $O((m/N)^\kappa)$. Apply (8), then restore the exceptional part by (9). This proves (1).

For the strict-order version, (3) holds for $S_L$ without the offset bound by (4)–(5) and the removal of smoothing. Use $S$ in LR (3), (5) and the same recursion with the indicator of having had no tie since $m$. The two weights in (7), (8) now satisfy the stated estimates for the entire law with no exceptions, since the strict-order estimates use no offset bounds. The initial Vandermonde weight already vanishes on ties. Formula (10) follows with the strict-order indicator as well. Subtraction for $\phi=1$ proves (1a).

For fixed translates, start at any sufficiently large fixed date $m_*$ independent of $n$. The square-root means of all offsets are bounded at every date by LE (9), with a constant depending on the translates. Thus (7) holds for the full law, with $m=m_*$. The first inequality of (8) applies for every large $l$ with a constant allowed to depend on $m_*$ and the translates. Equivalently
$$
 \sup_{l\le l'\le2l}\left|
 \mathbb E[{\bf1}_{\mathcal D_{l'}}|V(C(l'))|]
   -\mathbb E[{\bf1}_{\mathcal D_l}|V(C(l))|]\right|\ll l^{-\alpha}.
$$
Dyadic summation from each $l$ shows convergence to a finite $H$ with error $O(l^{-\alpha})$. Now use (10) with $l=\lfloor n^{1-2\kappa}\rfloor$, multiply by $m_*^\beta$, and use that convergence in its main term. This proves (2) since $\alpha(1-2\kappa)>\kappa$. For three consecutive translates, LR (1) gives $n^{3/2}\Pr(\mathcal D_n)\gg1$ from the finite cylinder of LE §5, so $H>0$. Sum the tail estimate in (2) against $(i+1)^{3/2}-i^{3/2}$ for $0\le i<n$. The power-saving errors give a convergent series and the leading terms give the stated logarithm. $\square$

## 5. Interpretation

When $H>0$ in (2), the ordered centered and normalized counts conditional on survival converge to the probability measure proportional to $V(y)\prod_i p_{1/4}(y_i)\,dy$ on $\mathcal W$. The same holds in (1) if $m\to\infty$, $N/m\to\infty$, $\eta_m\to0$ and $\liminf\mathbb E |V(Y_m)|>0$. This follows by division and the bounded Lipschitz test criterion. Equality of finite labels is sufficient for coincidence of future trajectories with those counts. Distinct finite labels may merge later. Consequently these constants cannot be transferred to actual first clocks simply by identifying the two events.
