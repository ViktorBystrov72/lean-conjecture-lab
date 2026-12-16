# Local densities and separation of real Collatz correction measures

16 December 2026 · Research manuscript

For $T(2x)=x,\ T(2x+1)=3x+2$ let $u_k$ count odd inputs in the first $k$ steps. Put $\gamma=\log_2 3$, $\sigma=1-\gamma/2$. The affine identity on a path to $a$ is
$$
                   T^k x=a=3^{u_k(x)}2^{-k}x+B.
$$
It is convenient to study the real coordinate $y=a-B$. Let $M_a$ be the image in this coordinate of the unnormalized correction measure $h(a)F_a$ from [Integer clocks](integer-clocks.md), IC. Thus $\|M_a\|=h(a)>0$ for $3\nmid a$ and $M_a=0$ otherwise. The probability $F_a$ itself is in the $B$ coordinate throughout. We use the scaling
$$
          \mathcal S_t\mu=t(y\mapsto ty)_*\mu\qquad(t>0).
$$
In particular $\mathcal S_s\mathcal S_t=\mathcal S_{st}$, and division by interval length cancels the prefactor. If $E$ is a fixed finite set and $a\in E$, write $\nu_{E,a}$ for the corresponding measure of **first** entry through $a$ in the $y$ coordinate, as defined by [All dates](all-dates.md), AD (2). It can be zero.

## Statements

**Theorem 1 (exact separation).** For positive integers $a,b$, an integer $j\ge0$, any integer $e$ and $t=2^j/3^e$,
$$
 \boxed{\begin{array}{ll}
 M_a\le \mathcal S_t M_b,
                    & T^j a=b,\quad u_j(a)=e,\\[2pt]
 M_a\perp\mathcal S_t M_b,
                    &\text{otherwise}.
 \end{array}}                                                    \tag{1}
$$
In particular the measures $M_a$ are pairwise mutually singular for distinct $a$. For $3\nmid a$ the two alternatives in (1) exclude each other. Under the inverse word law of IC §7, the real coordinate $y$ determines the entire infinite inverse word almost surely at a given $a$.

**Theorem 2 (local limit).** Let $\mu$ be any nonzero $M_a$ or $\nu_{E,a}$ and let $Y$ have distribution $\mu/\|\mu\|$. Let $J_n(Y)$ be any measurable choice of an interval containing $Y$ with
$$
                    c\,2^{-n}\le |J_n(Y)|\le C\,2^{-n}
$$
for fixed $0<c<C<\infty$. Even after restricting $Y$ to an arbitrary fixed Borel set of positive probability, we have
$$
 \boxed{\displaystyle
        \frac{\mu(J_n(Y))}{|J_n(Y)|\sqrt n}
                \ \Longrightarrow\ \frac{R}{2\sqrt\sigma},\qquad
       \Pr(R\in dv)=\frac{v^2e^{-v^2/4}}{2\sqrt\pi}\,dv
                                    \quad(v>0).}                 \tag{2}
$$
The limit is independent of $Y$ in the joint convergence. The values on all the indicated intervals at the same $Y$ differ by $o_{\mathbb P}(1)$ after this normalization, uniformly over the intervals. At $M_a$ the corresponding ratio for $F_a$ at the reflected point $B=a-Y$ has limit $R/(2\sqrt\sigma\,h(a))$.

**Consequences.** For $\mu$ as above and $I_n(Y)$ the dyadic cell of length $2^{-n}$ containing $Y$, almost everywhere
$$
 \limsup_n \frac{\mu(I_n(Y))}{2^{-n}\sqrt n}=\infty,\qquad
 \liminf_n \frac{\mu(I_n(Y))}{2^{-n}\sqrt n}=0.                    \tag{3}
$$
In particular there is a carrier of full measure having **zero** Hausdorff measure for the gauge $r\sqrt{\log_2(1/r)}$. This settles the question at this gauge in [Terminal gauge](terminal-gauge.md), TG §1. The converse bound there for a larger gauge remains in force. We also give exact additive constants for the entropy orders in TG (2) and prove that the Fourier transform of each correction measure tends to zero at infinity.

**Status.** The main inputs are the fixed-prefix formula (28), the marked local comparison (32) and the bounded clock separation (33) of [Short prefixes](short-prefix.md), SH, together with AD, IC and TG. Only the one-window comparisons of SH are needed for (32) and (33). In particular the results here do not require the independence of marks on separate surviving classes. The proofs depend on recent paper arguments in this project and have no external review or formal verification. Equation (1) characterizes intersection of measures using forward paths. It gives no effective procedure to infer termination of an arbitrary orbit from approximations to the measures.

## 1. First entries occupy disjoint parts of the real line

Fix $E$, write $\nu_a=\nu_{E,a}$ and $p_a=(\sigma\ln2)^{-1}\int y^{-1}\nu_a(dy)$. By AD (3), §8, $\nu_a$ is supported on $[c_0a,a]$ for an absolute $c_0>0$, and it has no atoms. At each visible bit length $n$ and prefix $2^n\le P<2^{n+1}$ put
$$
 I_P=2^{-n}[P,P+1),\qquad
        D_{\rho,P}(s)=2^{s+n}\rho(2^{-s}I_P).
$$
The definitions and a change of variables give
$$
 \begin{split}
    D_{\mathcal S_t\rho,P}(s)&=D_{\rho,P}(s+\log_2 t),\\
    \int_{\mathbb R}D_{\rho,P}(s)\,ds
                   &=\frac1{\ln2}\int\frac{\rho(dy)}y .
 \end{split}                                                     \tag{4}
$$
Use nonnegative measures in the second identity. For instance for fixed $y>0$ the integral of $2^{s+n}$ over $2^sy\in I_P$ equals $1/(y\ln2)$ independently of $P$.

For any integers $j,e$ set $t=2^j3^{-e}$. For the first-entry pair masses of SH §8 with $h=n$ fixed we have
$$
 \lim_{N\to\infty}\sum_{k,d}
       \min\{w^a_{k,d}(P),w^b_{k+j,d+e}(P)\}
  =\frac1\sigma\int_{\mathbb R}
              \min\{D_{\nu_a,P}(s),D_{\mathcal S_t\nu_b,P}(s)\}\,ds .
                                                                    \tag{5}
$$
Indeed the normalized mass of each central pair is given by SH (31) with $s=k-\gamma d-N$. The second pair changes $s$ by $\log_2 t$ and the Gaussian coordinate by $O_e(N^{-1/2})$. The minimum is Lipschitz, and the interval densities in (5) are continuous and compactly supported. Averaging the phases and the Gaussian coordinate as in SH §7.1 gives (5) on a compact central band with the Gaussian integral over that band as an extra factor. The discarded mass is small upon exhausting the bands by the first marginal. This also covers $p_a p_b=0$.

Suppose $(a,j,e)\ne(b,0,0)$. The average over $P$ of the right side in (5) tends to zero as $n\to\infty$. Otherwise choose a violating sequence $n\to\infty$ and then $N\ge n^2$ large enough at each $n$ to approximate the fixed-$n$ average in (5) to within $1/n$. This contradicts SH (33). If a nonzero measure $\rho$ were dominated by both $\nu_a$ and $\mathcal S_t\nu_b$, (4) would give the strictly positive lower bound $(\sigma\ln2)^{-1}\int y^{-1}\rho(dy)$ for every one of these integrals with its prefactor. For finite measures failure of mutual singularity gives such a measure by taking the minimum of densities with respect to their sum. We have proved
$$
       \nu_{E,a}\perp\mathcal S_{2^j3^{-e}}\nu_{E,b}
                  \qquad\big((a,j,e)\ne(b,0,0)\big).            \tag{6}
$$
Both signs of $j$ are allowed in (6). This is a measure statement and permits overlapping topological supports.

## 2. Visits, first visits and reconstruction of the inverse path

Take $E=\{a,b\}$, using a singleton if the endpoints agree. For $z\in E$ let $p_z'$ be the first positive return time to $E$ or infinity. Write $w_l(z)=3^{u_l(z)}2^{-l}$. In the coordinate $y$, AD (2) reads
$$
  M_v=\nu_{E,v}
       +\sum_{\substack{z\in E,\ p_z'<\infty\\T^{p_z'}z=v}}
                      \mathcal S_{w_{p_z'}(z)} M_z
                                    \qquad(v\in E).
$$
Iteration gives the convergent decomposition
$$
        M_v=\sum_{z\in E}\ \sum_{\substack{l\ge0\\T^l z=v}}
                            \mathcal S_{w_l(z)}\nu_{E,z}.         \tag{7}
$$
The directed graph of first returns on the finite set $E$ has at most one outgoing edge at each vertex. Every arbitrarily long path eventually follows a cycle. Its product of weights on a lap is less than one, since a positive Collatz cycle has an odd input and hence strictly positive additive correction. Thus the iterated remainders tend to zero in total mass. Every forward visit to $E$ occurs at exactly one step of this first-return graph counting from the chosen $z$.

Two terms of (7) for $M_a$ and $\mathcal S_t M_b$ are singular unless their initial $z$ is the same and $w_l(z)=t w_{l'}(z)$ by (6). By unique prime factorization, equality of the weights means
$$
                  l'=l+j,\qquad u_{l'}(z)=u_l(z)+e .
$$
For $j\ge0$ this forces $T^j a=b$ and $u_j(a)=e$. When these identities hold, every term for $M_a$ has just such a matching term with the identical measure. Otherwise all terms across the two countable sums are mutually singular. This proves (1). It also proves that the different summands within each decomposition (7) are pairwise mutually singular.

For the reconstruction assertion fix $a$ prime to three. In the notation of IC §7 an inverse prefix of length $d$ has geometric letters $g_1,\ldots,g_d$, total $s$, multiplier $w=3^d2^{-s}$ and positive inverse endpoint $z$. Then $T^s z=a$, $u_s(z)=d$, and $z$ is odd for $d\ge1$. Under the unnormalized inverse law, the image on $y$ of this cylinder is precisely $\mathcal S_w M_z$. Indeed its mass is $w h(z)$, its continuation has the normalized inverse law at $z$ whenever this mass is positive, and the affine recursion gives $y=w(z-B_{\rm tail})$. These assertions follow also by testing all further cylinders and using consistency in IC §7.

At fixed $d\ge1$ the positive-mass cylinders have pairwise singular images. If their totals coincide, (1) at $j=e=0$ separates distinct endpoints, and one endpoint with a given total gives only one word by forward determinism. If $s_2>s_1$, compare the image at $z_2$ to $\mathcal S_{2^{s_2-s_1}}M_{z_1}$ after undoing the second scaling. A nonsingular overlap would require $u_{s_2-s_1}(z_2)=0$. This is impossible since $z_2$ is odd. For every $d$ choose disjoint Borel carriers for the countably many cylinder images, discarding a null set. Their indices recover the prefixes consistently outside a countable union of null sets. This proves almost sure measurable reconstruction. $\square$

## 3. A random mesh and its conditional entropy

First take $\nu=\nu_{E,a}\ne0$ and $p=(\sigma\ln2)^{-1}\int y^{-1}\nu(dy)$. Use independent variables
$$
     Y\sim\frac{\nu(dy)}{\sigma p\ln2\,y},\qquad
     U\sim{\rm Uniform}[1,2),\qquad S=\log_2(U/Y).
$$
The law of $Y$ here has a bounded density and a bounded reciprocal density relative to $\nu/\|\nu\|$. Put
$$
       P_n=\lfloor2^n U\rfloor,\quad
       J_n^*=2^{-S}I_{P_n},\quad
       D_n=\nu(J_n^*)/|J_n^*|.
$$
Thus the intervals contain $Y$ and are nested. Their lengths are between two positive constants times $2^{-n}$ since $Y$ lies in a compact subset of $(0,\infty)$.

We claim the joint convergence
$$
       (Y,D_n/\sqrt n)\ \Longrightarrow\ (Y,R/(2\sqrt\sigma)),
                  \qquad R\ \text{independent of }Y,             \tag{8}
$$
and, for each fixed $q>0$,
$$
                 \sup_{n\ge1}\mathbb E|\ln(D_n/\sqrt n)|^q
                                    <\infty .                   \tag{9}
$$
Here and below $\ln$ is the natural logarithm.

Indeed for fixed $n$ take the true pair of first-entry clocks in an octave with $h=n$ and condition on the specified entrant. By SH (28) and the convergence of the retained fraction to $p$ on each prefix, the joint limiting law of
$$
                 (Y_{\rm actual},G_\tau,\sqrt{N/n}\,w^a_{\tau,d})
$$
as $N\to\infty$ is that of
$$
                     (Y,Z,2\sqrt\sigma\,\varphi(Z)D_n/\sqrt n)
$$
with $Z$ standard normal independent of $Y,U$. The coordinate $G_\tau$ is the normalized shortcut clock of SH §1, and the label mass uses all completions in its denominator. As $n\to\infty$ these latter laws must converge to that of $(Y,Z,\varphi(Z)R)$ with independent $Y,Z,R$, by SH (32). To verify this for any sequence of $n$, choose $N\ge n^2$ large enough at each $n$ to approximate the fixed-$n$ limit within $1/n$ in a metric for weak convergence. Equation (32) of SH holds for every such diagonal sequence. Division by $2\sqrt\sigma\,\varphi(Z)>0$ is continuous at each finite $Z$, giving (8).

For (9), the logarithm of the last coordinate in the true triple has bounded moments of all positive orders uniformly for $N$ large and $1\le n\le N$ by IA (12) in [First Collatz clocks](integer-arratia.md). The normalization there differs by a factor between absolute positive constants from $\sqrt{N/n}$. Pass to the fixed-$n$ limit using truncated logarithms and then monotone convergence. Since $\ln\varphi(Z)$ has all absolute moments, (9) follows. In particular
$$
              \mathbb E\ln D_n
                  =\tfrac12\ln n+\mathbb E\ln(R/(2\sqrt\sigma))+o(1).
                                                                    \tag{10}
$$

The particular random mesh has a useful conditional law. Given $S=s$, $Y$ has distribution $\nu$ restricted and normalized on $2^{-s}[1,2)$. Indeed the change from $U$ to $s$ has differential $(\ln2)2^s y\,ds$, canceling the weight $1/y$ in the law of $Y$. Thus, given $S$ and the occupied cell $J_m^*$, the distribution of the subcell $J_l^*$, $l>m$, is the vector of fractions $\nu(J)/\nu(J_m^*)$ over its $2^{l-m}$ equal subcells $J$. Denote this vector by $p_{m,l}$ and the uniform vector by $u_{m,l}$. Its expected relative entropy in nats is exactly
$$
 \mathbb E\,{\rm KL}(p_{m,l}\Vert u_{m,l})
   = \mathbb E\ln(D_l/D_m)
   = \tfrac12\ln(l/m)+o(1)                                     \tag{11}
$$
as $m,l\to\infty$. This follows by conditioning the left side of the log ratio on $S,J_m^*$. In particular whenever $l/m\to1$,
$$
              \mathbb E\|p_{m,l}-u_{m,l}\|_{\rm TV}\to0           \tag{12}
$$
by Pinsker's inequality. The use of the additively sharp mean in (10) is important for a fixed number of refinements.

## 4. Removing the random mesh

Let $0<c<C$ be fixed, and fix a large integer $b$. Apply (12) at $m=n-b,\ l=n+b$. With probability $1-O_C(2^{-b})$, the entire interval $[Y-C2^{-n},Y+C2^{-n}]$ lies in $J_m^*$. Indeed $U$ is uniform and $2^S=U/Y$ is bounded by a constant depending only on the fixed target. The probability that $U$ is within this constant times $C2^{-n}$ of the grid of step $2^{-m}$ is $O_C(2^{-b})$.

On that event let $J$ be **any** interval containing $Y$ of length between $c2^{-n}$ and $C2^{-n}$. Sandwich it between the unions of fine cells contained in it and meeting it, respectively. The two boundary cells cost at most $2\cdot2^{-2b}$ in the uniform distribution on fine cells. Hence
$$
     \left|\frac{\nu(J)}{|J|D_m}-1\right|
          \le C_1 2^b\big(\|p_{m,l}-u_{m,l}\|_{\rm TV}+2^{1-2b}\big).
                                                                    \tag{13}
$$
Here $C_1$ can depend on $c$ and the fixed target. The same estimate includes $J_n^*$ after enlarging the fixed range of lengths if necessary. At fixed $b$, (12) removes the total variation term in probability as $n\to\infty$. Next let $b\to\infty$ to remove the other term and the boundary exception. By (8), $D_m/\sqrt n$ is tight for fixed $b$, with the same limiting distribution for every $b$. Thus
$$
      \sup_J\left|\frac{\nu(J)}{|J|\sqrt n}-\frac{D_n}{\sqrt n}\right|
                             \longrightarrow0
                           \quad\text{in probability}.           \tag{14}
$$
The suprema can be taken measurably by continuity of interval masses and a countable dense set of choices of relative endpoints, including the two bounding lengths. In particular (8) transfers to any deterministic mesh or centered intervals.

The independence in (8) gives convergence against every bounded measurable weight of $Y$. First use bounded continuous weights and then approximate in $L^1$ of the fixed marginal law of $Y$. Apply this to the Radon–Nikodym derivative of the desired normalized restriction of $\nu$ with respect to that marginal. This proves (2), including the assertion for any Borel subset of positive mass. It also transfers the uniform comparison between intervals, which now involves only $Y$.

For $M_a$ use (7) with $E=\{a\}$. Each nonzero component is a scaled measure $\mathcal S_w\nu_{E,a}$ and has (2) by rescaling the interval, since $w$ is fixed and cancels in the density. Distinct components are mutually singular by (6). For one fixed component $\rho$, at $\rho$-almost every $Y$ we have
$$
      \frac{(M_a-\rho)([Y-C2^{-n},Y+C2^{-n}])}
           {\rho([Y-C2^{-n},Y+C2^{-n}])}\longrightarrow0
$$
by differentiation of measures on the line. The denominator divided by $2^{-n}\sqrt n$ is tight under the normalized component by (2) already proved. Thus the contribution of all other components is negligible in probability, simultaneously for the indicated intervals. This works also on any positive-mass restriction of that component. Truncating the countable mixture in total mass proves Theorem 2 for $M_a$. Reflection and division by $h(a)$ give the statement for $F_a$. $\square$

## 5. The critical Hausdorff gauge and exact entropy constants

Suppose on a set of positive measure the normalized dyadic masses in (3) have finite upper limit. Then for some fixed $K,n_0$ a set of positive measure has every value at $n\ge n_0$ bounded by $K$. Theorem 2 under that very restriction contradicts the unbounded support of $R$. In the same way a positive lower limit on a set of positive measure would contradict the positive probability of $R$ in every interval $(0,\epsilon)$. This proves (3). The same two assertions hold for centered intervals of radius $2^{-n}$ upon normalizing by their length.

For a given $K>0$ and $n_0$, use all dyadic cells of levels $n\ge n_0$ with
$$
                      \mu(I)\ge K\,2^{-n}\sqrt n
$$
and keep only the maximal ones by inclusion. These are pairwise disjoint in the half-open convention. They cover the set of infinite upper limit in (3), their diameters are at most $2^{-n_0}$, and their total cost in the gauge $r\sqrt{\log_2(1/r)}$ is at most $\|\mu\|/K$. Let $n_0$ and then $K$ tend to infinity. This gives a Borel carrier of full measure and zero Hausdorff measure at the stated gauge. The conclusion also holds for the reflected probabilities $F_a$.

Put $\vartheta=H_2(1/\gamma)$, with $H_2$ the binary entropy in bits. For $3\nmid a$ put $V_a=R/(2\sqrt\sigma\,h(a))$. For every fixed $0<q<1/\vartheta$ the Rényi entropy of $F_a$ on the dyadic partition $\mathcal D_n$ satisfies
$$
 H_q(F_a,\mathcal D_n)= n-\tfrac12\log_2 n+
       \begin{cases}
         \dfrac{\log_2 \mathbb E V_a^{\,q-1}}{1-q}, & q\ne1,\\[5pt]
         -\mathbb E\log_2 V_a, & q=1
       \end{cases}
        +o(1).                                                  \tag{15}
$$
Indeed at $B\sim F_a$ put $V_{a,n}=2^n F_a(I_n(B))/\sqrt n$. Then
$$
         \sum_{I\in\mathcal D_n} F_a(I)^q
                =(2^{-n}\sqrt n)^{q-1}\,\mathbb E V_{a,n}^{q-1}.
$$
The two-sided estimate TG (2) bounds the expectation above at every fixed such order. For $q\ne1$ take an order strictly farther from one on the same side to give uniform integrability. For $q=1$ take orders on both sides to control the logarithm. The convergence in Theorem 2 proves (15). This argument gives no new range of admissible orders.

## 6. Binary digits and Fourier transforms

Write $C_m$ for the dyadic level-$m$ cell containing $B\sim F_a$, and $U_{m,l}$ for the next $l-m$ binary digits. If $m\to\infty$ and $m<l$ with $l/m\to1$, then
$$
 \left\|\mathcal L(C_m,U_{m,l})-
    \mathcal L(C_m)\otimes{\rm Uniform}(\{0,1\}^{l-m})\right\|_{\rm TV}
                             \longrightarrow0.                 \tag{16}
$$
Indeed by the Shannon case of (15), the relative entropy in nats of the first law against the second is
$$
  (\ln2)\big(l-m-H_1(F_a,\mathcal D_l)+H_1(F_a,\mathcal D_m)\big)
                     =\tfrac12\ln(l/m)+o(1).
$$
Apply Pinsker. Thus the next block of any length $o(m)$ is close to uniform even jointly with the entire earlier cell. This is an average over the earlier cells.

For a $C^1$ real function $\phi$ on a neighborhood of $[0,a]$ with $\phi'\ne0$ there and any $g\in L^1(F_a)$,
$$
             \int g(b)\exp(i\xi\phi(b))\,dF_a(b)\to0
                                      \qquad(|\xi|\to\infty).    \tag{17}
$$
It suffices by approximation to take continuous $g$. Set $n=\lfloor\log_2|\xi|\rfloor$, $m=n-b_0$, $l=n+b_0$ for a fixed positive integer $b_0$. Within a level-$l$ cell the integrand varies by $O_{\phi,g}(2^{-b_0})+o(1)$ by uniform continuity of the weight and the derivative bound. Hence (16) allows us to replace $F_a$ by the measure uniform inside every occupied level-$m$ cell, retaining its mass, at this cost plus $o(1)$. On each such cell replace $g$ by its value at one endpoint and $\phi$ by its linearization there. At fixed $b_0$ the error is $o(1)$ uniformly, since the phase error is at most $2^{b_0+1}$ times the modulus of continuity of $\phi'$ at $2^{-m}$. The absolute mean of the linear exponential on the cell is $O_\phi(2^{-b_0})$ by the positive lower bound on $|\phi'|$. First let $n\to\infty$ and then $b_0\to\infty$. This proves (17).

In particular the Fourier transforms of $F_a$, $M_a$ and $\nu_{E,a}\le M_a$ tend to zero at infinity. The conclusion also applies to the logarithmic terminal phase on a compact positive range in $y$, by taking the reflected coordinate and extending the phase outside that range with nonvanishing derivative. For example all first-entry measures have this support property. This Fourier conclusion is qualitative and does not assert any power decay.
