# Exact Collatz clocks at all dates, from first entry to the global minimum

16 December 2026 · Research manuscript · [Integer clocks](integer-clocks.md) · [Parallel clocks](carry-graph.md) · [Mixed moduli](mixed-moduli.md)

We give an absolute local limit estimate uniform in the integer date, the starting residue and the set of allowed minima. The central difficulty is to control infinitely many possible minima on the scale of **one** date. Averaging over cuts at different odd counts gives the missing factor. The same argument controls circuit failures on each date. We also prove that any two minima of positive density have different conditional phase laws, and that averaging over all minima preserves a nonconstant periodic profile.

These are paper proofs, without external review or formal verification of the new arguments. They do not decide whether a single orbit can avoid 1.

## Statement and dependencies

Use the shortcut map $T(2v)=v$, $T(2v+1)=3v+2$. The ordinary map halves even inputs and sends an odd input $v$ to $3v+1$. Write $u_k(x)$ for the number of odd inputs to the first $k$ shortcuts. For a path of $k$ shortcuts with $d=u_k(x)$ use the clock
$$
 j=k+(c-2)d,\qquad c\in\{2,3\}.
$$
The choices give shortcut time and ordinary time at the same endpoint. An ordinary visit skipped by a shortcut needs a small adjustment in §2.

For $x\ge1$ let $m(x)=\min_{i\ge0} T^i x$ and let $J_c(x)$ be the first time of this minimum on the chosen clock. Both exist even on an unbounded orbit. A skipped ordinary state $3v+1$ exceeds its predecessor, so it cannot be a minimum. Put
$$
 \gamma=\log_2 3,\qquad \lambda=2-\gamma,\qquad L=\gamma+c-2=c-\lambda,
 \qquad N=\log_2 X,\qquad
 g_c(z)=\sqrt{\lambda/\pi}\exp\left(-\frac{\lambda^3 z^2}{4L^2}\right).
$$
Unmarked logarithms are natural. All starts are positive integers.

**Theorem A.** There are continuous nonnegative $L$-periodic functions $P_{a,c}$ with uniformly convergent sum over $a\ge1$. For any set $D$ of positive integers,
$$
 \frac{Q\sqrt{N'}}{X}
 \#\{x\le X:x\equiv b\bmod Q,\ m(x)\in D,\ J_c(x)=j\}
 =
 g_c\left(\frac{j'-cN'/\lambda}{\sqrt{N'}}\right)
 \sum_{a\in D}P_{a,c}(j-N)+o(1).                         \tag{A}
$$
The error is uniform over **all integer dates** $j$, all $D$ and all $Q,b$ in the ranges below. The estimate is absolute after normalization. It gives a relative estimate on fixed central bands when the profile is bounded away from zero.

Write $Q=2^pM$ with $M$ odd. Let $e=u_p(r)$ where $0\le r<2^p$ represents $b\bmod 2^p$, using $T(0)=0$. Then
$$
 N'=N-p+\gamma e,\qquad j'=j-p-(c-2)e.
$$
The center in $j$ is $cN/\lambda+(L/\lambda)(2e-p)$. When $p=o(\sqrt N)$ one may replace $N',j'$ by $N,j$.

* **Basic range.** For any fixed $H$ one may take $Q=2^p3^q$ with $p+q\le H\log_2(N+2)$. The inputs are §§1–9 of [Integer clocks](integer-clocks.md), abbreviated IC, and §§4–6 of [Parallel clocks](carry-graph.md), abbreviated CG. These companion proofs use Tao's [published estimates](https://doi.org/10.1017/fmp.2022.8). See also the [corrected author version](https://arxiv.org/abs/1909.03562v7), Propositions 1.11, 1.14 and 7.3. In particular IC (7) retains the total division sum by using the nonnegative majorant in Proposition 7.3, beyond the scalar mixing theorem. Section 8 below suffices for the qualitative bound on a simple path.
* **Extended range.** With the additional manuscript [Mixed moduli](mixed-moduli.md), abbreviated MM, one may take every $Q\le X^\kappa$ for some absolute $\kappa>0$. We use MM (12) at a fixed error exponent and IC (32). We can decrease $\kappa$ throughout. No explicit practical size of this exponent is claimed.
* **First entry.** For any fixed finite nonempty $E$ and fixed $a\in E$, replace the event involving $m,J_c$ by first entry into $E$ through $a$ at date $j$. Replace the sum on the right by $P_{E,a,c}$ from §2. The same estimates hold, uniformly in $j,b,Q$ for this fixed $E,a$. Unvisited starts are omitted. For a first entry on the ordinary path, use the rule in §2.
* **Consequences.** Section 6 bounds circuit failures. Sections 10–13 give the optimal prediction rate using a single residue, the conditional law of initial parities, synchronization at a prescribed clock, and one common certificate for a block. Section 14 separates the laws for distinct minima using quantitative [first-visit bounds](residue.md) from the project. Section 15 proves singularity and nonconstancy for every positive mixture using the [synchronization estimate](synchronization.md).

## 1. Removing the last earlier visit

Let $\mu_a=h(a)F_a$ in the notation of IC Theorem 1, with $\mu_a=0$ if $3\mid a$. Once there has been an odd input, no multiple of 3 can occur. At fixed $k,d$ write $B=a-3^d2^{-k}x$. For odd $M$ we use
$$
 \#\{x:T^k x=a,\ u_k(x)=d,\ x\equiv b\bmod M,\ B\in I\}
 =\frac{\binom kd}{3^d M}\big(\mu_a(I)+o(1)\big),
 \qquad |k-2d|\le C\sqrt d.                              \tag{1}
$$
This is uniform in intervals $I$ and the allowed classes. In the extended range $M\le\exp(\kappa_0 d)$ the same $\kappa_0$ works for all fixed $a,C$. Indeed in IC (32) fix the lower cutoff $(\gamma+\lambda/2)d$ and error exponent 3. Every such central band is eventually above that cutoff, and an interval in $B$ becomes a physical interval in $x$. The factor $a$ in the error of IC (32) is harmless for fixed $a$. The starting threshold may depend on $a,C$. Binary digits will be handled in §5.

For each $z\in E$ let $p_z=\min\{i\ge1:T^iz\in E\}$, with $p_z=\infty$ on nonreturn. For finite $p_z$ put
$$
 a_z=T^{p_z}z,\qquad d_z=u_{p_z}(z),\qquad
 w_z=3^{d_z}2^{-p_z},\qquad \phi_z(B)=a_z-w_z(z-B).
$$
For first entry through $a$ the measure in (1) becomes
$$
 \mu_{E,a}=\mu_a-\sum_{\substack{z\in E,\ p_z<\infty\\a_z=a}}
                         w_z(\phi_z)_*\mu_z .                    \tag{2}
$$

Indeed, on a path to $a$ which entered $E$ earlier, choose the **last** earlier visit. It is at some $z$ at time $k-p_z$, with $d-d_z$ odd inputs up to that visit. Conversely every path to $z$ with those counts gives such an exclusion. The families are disjoint. Appending the fixed segment preserves the starting class and changes the correction by $\phi_z$. The ratio of the normalizing factors satisfies
$$
 \frac{3^{d_z}\binom{k-p_z}{d-d_z}}{\binom{k}{d}}\longrightarrow w_z
$$
uniformly on central bands, by falling factorials. The sum is finite, and we may decrease $\kappa_0$ once for the fixed shifts. The resulting measure is nonnegative by the limiting counts on intervals and atomless by the affine pushforwards in (2).

For $E=\{a\}$ and a nonperiodic target, $\mu_{E,a}=\mu_a$. On a cycle of least period $p$ with $\nu$ odd inputs the lap multiplier $w=3^\nu2^{-p}$ is less than 1. Every lap contains an odd input and has a positive additive correction. Thus
$$
 \mu_{\{a\},a}=\mu_a-w(B\mapsto a(1-w)+wB)_*\mu_a,
 \qquad \|\mu_{\{a\},a}\|=(1-w)h(a).
$$
Every single target prime to 3 has positive first-entry mass. For $3\mid a$ all possible starts are $2^i a$, at most one on a given date.

### A bound for the real multiplier

The inputs on a path to its first visit to $a$ are distinct. A repetition would have completed a cycle containing an earlier visit. The logarithmic correction
$$
 E_k(x)=\log\frac{T^k x}{3^{u_k(x)}2^{-k}x}
       =\sum_{\substack{i<k\\T^i x\ {\rm odd}}}\log(1+1/(3T^i x))
$$
is nonnegative and additive under concatenation. By §8 it is bounded by an absolute constant on every simple segment. In particular, for some $K_a<\infty$,
$$
       \delta_a:=a e^{-K_a}\le a-B=3^d2^{-k}x\le a.              \tag{3}
$$
The same bounds hold on the support of $\mu_{E,a}$. Alternatively [high_bound](../../ConjectureLab/CollatzResidueHigh.lean) gives $461/1000$ on distinct inputs at least 16384. If a smaller value occurs before $a$, the rest is one of finitely many first paths to $a$ from such values. Only paths reaching $a$ are needed. When $E=\{1,\ldots,a\}$ and $a\ge16384$, we may take $K_a=461/1000$ directly.

## 2. A central date and its profile

Define
$$
 P_{E,a,c}(u)=
 \sum_{\ell\in\mathbb Z}2^{u-L\ell}
     \mu_{E,a}\{B:a-B\le 2^{-u+L\ell}\}.                        \tag{4}
$$
Reindexing gives $L$-periodicity. For $0\le u\le L$ all sufficiently negative indices vanish by (3). Large positive indices give a geometric series times the total mass. The absence of atoms gives continuity, and a nonzero measure gives a profile bounded away from zero.

For first entry at date $j$ with $d$ odd inputs,
$$
 k=j-(c-2)d,\qquad x=2^{j-Ld}(a-B).
$$
Take $|j-cN/\lambda|\le C\sqrt N$, and write
$$
 u_0=\lfloor(j-N)/L\rfloor,\qquad r=j-N-Lu_0,\qquad d=u_0+\ell .
$$
Then $u_0=N/\lambda+O_C(\sqrt N)$ and $x\le X$ means $a-B\le2^{-r+L\ell}$. No $\ell<-C_a$ is possible. For $|\ell|\le D_0\log(N+2)$ with fixed $D_0$, Stirling's formula gives
$$
 \frac{\binom kd}{3^d}
   =\frac X{\sqrt N}\,2^{r-L\ell}
       \left(g_c\left(\frac{j-cN/\lambda}{\sqrt N}\right)+o(1)\right).
                                                                    \tag{5}
$$
Indeed $k-2d=j-cd=-(\lambda/L)(j-cN/\lambda)+O(\log(N+2))$, and $2^k/3^d=X2^{r-L\ell}$. The errors here and in (1) sum with geometric weights. For $\ell>D_0\log(N+2)$ the number in one class is at most $aX2^{r-L\ell}/M+1$. At most $O(N)$ values of $d$ occur on these central dates. For large fixed $D_0$ the tail is $o(X/(M\sqrt N))$ throughout the allowed range. This proves the central estimate for first entry with odd modulus.

For $E=\{1\}$ one can also use the final segment $4,2,1$ from IC. With $r=u\bmod L\in[0,L)$ this gives
$$
 P_{\{1\},1,c}(u)=\frac{h(4)}4\,2^r
 \left(F_4([4(1-2^{-r}),4])+\frac1{2^L-1}\right).
$$
This explicit form uses $1-B/4>1/2$ for paths to 4 from the project's first-visit bound. The general formula (4) only uses (3).

### One fixed minimum

Put $E_a=\{1,\ldots,a\}$ and
$$
 P_{a,c}=
 \begin{cases}
 P_{E_a,a,c},&m(a)=a,\\
 0,&m(a)<a .
 \end{cases}                                                       \tag{6}
$$
The condition $m(x)=a$ holds precisely when the first entry into $E_a$ is through $a$ and $m(a)=a$. This proves the central part of (A) with odd modulus for each fixed $a$ and hence for each finite $D$. The formula gives no algorithm for testing $m(a)=a$ on every input.

### Ordinary targets skipped by shortcuts

A skipped ordinary state $A$ is even with $A\equiv1\bmod 3$. Then $a=A/2\equiv2\bmod3$ has exactly one ordinary predecessor, namely $A$, and cannot itself be skipped. For $x\ne a$ the ordinary first visit to $A$ exists exactly when the first visit to $a$ exists, and occurs one step earlier.

For a finite set of ordinary targets replace every such $A$ by $A/2$ and merge coincidences to form $E'$. Outside the finite set of starts in $E'$, first entry into $E'$ by shortcuts through $a$ records first ordinary entry through $2a$ one step earlier if $2a$ was replaced by $a$. Otherwise it records entry through $a$ at the same time. If both $a,2a$ were targets and $2a$ was replaced, $2a$ necessarily comes first. Every replaced target is followed immediately by its half, and every such half must have been preceded by its unique predecessor. An earlier visit to another target would therefore give an earlier entry into $E'$ or the same entry through that predecessor. For the shifted contribution use $P_{E',a,3}(j+1-N)$ and date $j+1$ in the smooth factor. The finitely many exceptional starts cost $O_E(1)$.


## 3. Rare events on one date by averaging over cuts

We first work with an odd modulus $M$ and a class $b$. Use either $M=3^q$, $q\le H\log_2(N+2)$, or the extended range $M\le X^\kappa$ with a sufficiently small absolute $\kappa$. This section controls the tail over minima and the inputs on which the parallel certificate fails.

### 3.1. Many cuts precede the first minimum

Let
$$
 K=\lfloor N/8\rfloor,\quad K_0=\lfloor N/128\rfloor,\qquad
 \mathcal D_N=[N/2048,N/1024]\cap\mathbb Z,\quad
 m_0=\lfloor N/4096\rfloor .
$$
Discard $x\le X^{9/10}$ at relative cost $O(X^{-1/10}+M/X)$ in the class. The first $K$ parities are within exponentially small total variation of independent fair bits. Indeed the parity bijection in CG §4 reduces this to counting classes modulo $2^K$ in a progression of odd step $M$. The error before the discard is $O(2^KM/X)$.

Except for $O(2^{-\epsilon N}X/M)$ starts, with some $\epsilon>0$, we have both
$$
 W_K:=3^{u_K(x)}2^{-K}\le2^{-K/8},\qquad
 u_{K_0}(x)>\max\mathcal D_N.
$$
The first follows by binomial concentration since $7/(8\gamma)>1/2$, the second since $\max\mathcal D_N/K_0\to1/8$. The affine correction lies between 0 and $(3/2)^K-1$. Thus
$$
 T^K x<x2^{-K_0}\le T^i x\qquad(0\le i\le K_0)
$$
for large $N$. The first minimum is later than $K_0$. An entry into a fixed $E$ up to $K_0$ is also impossible since $x2^{-K_0}\to\infty$.

For $d\in\mathcal D_N$ cut immediately before the $(d+1)$st odd input. Let $s=s(d,x)$ be its position starting at zero. Then
$$
 y=T^s x\ {\rm is\ odd},\qquad u_s(x)=d,\qquad s<K_0,\qquad
 y\in\mathcal Y=[X^{7/10},X^{6/5}].
$$
Use $x2^{-s}\le y\le (3/2)^s(x+1)$. In particular $m(y)=m(x)$. For either the clock of the minimum or that of first entry into $E$, write $J$ for the chosen time. If $J(x)=j$ then
$$
                 j=s+(c-2)d+J(y).                                \tag{7}
$$
Any required endpoint is preserved. Thus **for fixed $y,j,d$ the value of $s$ is known**. We only need (7) on retained starts. The upper bounds may add paths on which earlier minima would have intervened.

### 3.2. The number of starts at fixed $y,j,d$

Write $x=2^v z$ with $z$ odd, $0\le v\le s-d$. The inverse word from $y$ to $z$ has length $d$, total $t=s-v$ and correction $B_d$. Recall from IC that independent letters have $\Pr(g_i=l)=2^{-l}$ for $l\ge1$, and
$$
 S_j=\sum_{i\le j}g_i,\qquad W_j=3^j2^{-S_j},\qquad
 B_j=\frac13\sum_{i\le j}W_i.
$$
These symbols refer to inverse words when used with the letters. Set
$$
 f^{(M)}_{d,t}(u)=M3^d\Pr(B_d\equiv u\bmod M3^d,\ S_d=t).
$$
Integrality and $z\equiv2^{-v}b\bmod M$ are equivalent to
$$
              B_d\equiv u_{d,s}(y):=y-3^d2^{-s}b\bmod M3^d.       \tag{8}
$$
The shift is independent of $v$. This also works if $3\mid M$, since dividing by $3^d$ divides the full modulus $M3^d$. Forgetting intermediate restrictions gives the upper bound
$$
       \frac{2^s}{M3^d}\sum_{v=0}^{s-d}2^{-v}
                      f^{(M)}_{d,s-v}(u_{d,s}(y)).                \tag{9}
$$
Each word has probability $2^{-t}$ and determines at most one $z$.

Define
$$
 F^{[m_0]}_{d,t}(y)=3^{m_0}\Pr(B_d\equiv y\bmod3^{m_0},\ S_d=t),
 \qquad
 E_d(u)=\sum_t |f^{(M)}_{d,t}(u)-F^{[m_0]}_{d,t}(u)|.
$$
By IC (7) or MM (12) at exponent 8 we have $\|E_d\|_1\ll N^{-8}$ on the group of order $M3^d$ with probability counting measure. For MM choose $\kappa$ so that $\nu_3(M)+\log(M/3^{\nu_3(M)})\le\delta_8 d$ for all $d\in\mathcal D_N$. For the basic range $\log d\asymp\log N$.

The projection only sees $y\bmod3^{m_0}$ in (8). Write $\rho_{m,u}$ and $\rho_m$ for the IC densities at depth $m$ with and without total $u$, and $\pi_l(w)=\Pr(S_l=w)$. Then
$$
 F^{[m_0]}_{d,t}(y)=
 \sum_u \rho_{m_0,u}(y)\pi_{d-m_0}(t-u)
       \le \frac{C}{\sqrt N}\rho_{m_0}(y).                       \tag{10}
$$
The letters after $m_0$ do not affect the retained digits, so they provide an independent sum of length comparable to $N$. Its largest atom is $O(N^{-1/2})$. This is where the estimate reaches the scale of a single date.

Whenever an original path exists at these parameters,
$$
 x=2^s3^{-d}(y-B_d),\qquad
 0\le B_d\le(3/2)^d-1<y/2,\qquad 2^s3^{-d}\le2X/y.              \tag{11}
$$
Keep only parameters satisfying the last inequality and $d\le s<K_0$. By (7), for fixed $j,y$,
$$
 \sum_{d\ {\rm retained}}2^s3^{-d}
 =\sum_{d\ {\rm retained}}2^{j-J(y)-Ld}
 \le\frac{2X/y}{1-2^{-L}} .                                    \tag{12}
$$
Every original path is counted at $\#\mathcal D_N$ cuts. At fixed $y$ the possible prices in (12) form a geometric progression. No independence between the cuts is assumed.

### 3.3. Averaging the error at a moving argument

If $f\ge0$ has integer period $P\le X^{1/3}$ and mean $\|f\|_1$ over a period, then for any fixed integer shift $v$
$$
 \sum_{y\in\mathcal Y\cap\mathbb Z} f(y-v)/y\ll N\|f\|_1.         \tag{13}
$$
On each dyadic interval $[Y,2Y)$ bound the sum of $f$ by $(Y+P)\|f\|_1$ and use $1/y\le1/Y$. The choice of $\kappa$ ensures $M3^d\le X^{1/3}$.

In the error of (9) the shift in (8) can depend on $y$ through $s$. We cannot treat it as fixed. Instead sum the nonnegative bound over **all** $s\le K_0$, taking a fixed integer representative of the shift modulo $M3^d$ for each $s$. By (11), (13) and division by $\#\mathcal D_N\asymp N$, the total error is at most
$$
 \frac{C X}{M N}\sum_{d\in\mathcal D_N}\sum_{s=0}^{K_0}
          \sum_{y\in\mathcal Y\cap\mathbb Z}
               \frac{E_d(u_{d,s}(y))}{y}
       \ll \frac X M N^{-6}.
$$
This estimate is uniform in $j,b$ and incurs no factor $M$.

### 3.4. Transfer of small sets

For any set $\mathcal B_X$ of odd $y$ in $\mathcal Y$, (9)–(13) give
$$
 \frac{M\sqrt N}{X\,\#\mathcal D_N}\sum_{d\in\mathcal D_N}
 \#\{x\le X:x\equiv b\bmod M,\ J(x)=j,\ y(d,x)\in\mathcal B_X\}
 \le \frac C N\sum_{y\in\mathcal B_X}\frac{\rho_{m_0}(y)}y+o(1).
                                                                    \tag{14}
$$
Here cuts are counted on retained starts. The discarded part remains negligible even after multiplication by $\sqrt N$. If an event forces $y(d,x)\in\mathcal B_X$ for every cut on retained starts, the left side bounds its normalized count up to $o(1)$.

By Tao's Proposition 1.14, or by summing IC (7) over totals, the densities $\rho_m$ converge in $L^1(\mathbb Z_3)$ and are uniformly integrable. For every $U>0$, (13) gives
$$
 \frac1N\sum_{y\in\mathcal B_X}\frac{\rho_{m_0}(y)}y
 \le \frac U N\sum_{y\in\mathcal B_X}\frac1y
      +C\sup_m\int_{\rho_m>U}\rho_m .                            \tag{15}
$$
The last term is small for large $U$. Thus a harmonic mass $o(N)$ gives $o(X/(M\sqrt N))$ starts at one date. This implication also holds with successive limits in an exceptional-set threshold. Taking all odd $y$ in range gives an $O(X/(M\sqrt N))$ bound uniformly in $j$.


## 4. Remote dates and the infinite mixture

### 4.1. Deviation at the cut

For $A\ge1$ we have
$$
 \limsup_{X\to\infty}\sup_{M,b,j}
 \frac{M\sqrt N}{X\,\#\mathcal D_N}\sum_{d\in\mathcal D_N}
 \#\{x\ {\rm retained}:x\equiv b\bmod M,\ J(x)=j,\
                         |s(d,x)-2d|>A\sqrt N\}\ll A^{-2}.        \tag{16}
$$
In (9) the part $v>A\sqrt N/3$ has geometrically small weight after projection and (10). In the remaining part, at least one of
$$
 |u-2m_0|>A\sqrt N/3,\qquad
 |t-u-2(d-m_0)|>A\sqrt N/3
$$
must hold in (10). In the first case replace $\rho_{m_0}$ by its nonnegative part restricted to the indicated $u$. Its mean is $O(A^{-2})$ by Chebyshev's inequality for $m_0$ independent geometric letters of variance 2. In the second case use
$$
 \sup_{|w-2(d-m_0)|>A\sqrt N/3}\pi_{d-m_0}(w)\ll A^{-2}/\sqrt N.
$$
Split the independent sum in two nearly equal halves. One deviates by more than $A\sqrt N/6$ at total cost $O(A^{-2})$, and each atom of the other costs $O(N^{-1/2})$. Add the two bounds. The resulting majorants are independent of $s,d$, so (12) and (13) apply. The projection error was already bounded in §3.3.

### 4.2. Far from the center

CG (15) gives $m=O_{\mathbb P}(1)$ and $Q_{\rm CG}=O_{\mathbb P}(\sqrt n)$ in logarithmic density on odd integers of bit length $n$, where $Q_{\rm CG}$ is the maximum absolute parity imbalance up to the minimum. By CG (23),
$$
 J_c(y)=c\log_2 y/\lambda+O_{\mathbb P}(\sqrt{\log y}).
$$
Indeed the logarithmic correction on the simple path to the minimum is bounded by §8, and $2d-k=O_{\mathbb P}(\sqrt n)$ there.

On starts which enter a fixed $E$, the difference of the entry and minimum dates is bounded in terms of $E$ alone. If the minimum occurs first, it is at most $\max E$ and the remainder to first entry is one of finitely many fixed paths. If entry occurs first, the rest to the minimum is a path starting at some $a\in E$. Hence for either choice of $J$ the odd $y\in\mathcal Y$ on which $J(y)$ exists and differs from $c\log_2 y/\lambda$ by more than $A\sqrt N$ have harmonic mass $o(N)$ in the successive limits $X\to\infty$, $A\to\infty$.

Discard also $x<X2^{-\sqrt N}$ at normalized cost $o(1)$ by counting in the progression. Equations (7) and (11) give
$$
 j-\frac{cN}{\lambda}
 = J(y)-\frac{c\log_2 y}{\lambda}
   +\frac{L}{\lambda}(2d-s)
   +\frac c\lambda\log_2(x/X)+o(1).                            \tag{17}
$$
Here $\log_2 y=\log_2 x+\gamma d-s+O((3/2)^d/y)$ uniformly. If $|j-cN/\lambda|>C A\sqrt N$ for sufficiently large absolute $C$, then **every cut** violates at least one of the bounds on the suffix date or the division sum. Count start-cut pairs, divide by $\#\mathcal D_N$ and use (14)–(16). Changing $CA$ to $A$ in the double limit yields
$$
 \lim_{A\to\infty}\limsup_{X\to\infty}
 \sup_{\substack{M,b,j\\ |j-cN/\lambda|>A\sqrt N}}
 \frac{M\sqrt N}{X}\#\{x\le X:x\equiv b\bmod M,\ J(x)=j\}=0.       \tag{18}
$$
This controls the maximum height of a remote column. To control their sum we will use a separate tightness argument.

### 4.3. Summing over minima

Take $\mathcal B_X=\{y\in\mathcal Y:y\ {\rm odd},\ m(y)>H_0\}$. By CG (15) it has small harmonic mass in the sense of (15) as $X\to\infty$ and then $H_0\to\infty$. Each cut on a retained start is strictly before its first minimum and $m(y)=m(x)$. Thus
$$
 \lim_{H_0\to\infty}\limsup_{X\to\infty}\sup_{M,b,j}
 \frac{M\sqrt N}{X}
 \#\{x\le X:x\equiv b\bmod M,\ J_c(x)=j,\ m(x)>H_0\}=0.            \tag{19}
$$

To prove uniform convergence of the profile sum, fix $H_0<H_1$ and any phase $u\in[0,L)$. Take increasing integers $j$, integers $v$ within 1 of $j/c$, and put $N=j-Lv-u$, $X=2^N$. Then $N\to\infty$, $j-N=Lv+u$ and $j-cN/\lambda=O(1)$. Apply §2 with $M=1$ and $H_0<a\le H_1$ along these $X$. Since $g_c(0)>0$, the sum of the profiles on this range is bounded by the inner upper limit in (19) divided by $g_c(0)$, independently of $H_1,u$. This proves uniform convergence. The sum is continuous and bounded away from zero by its term $a=1$.

For $D\cap[1,H_0]$ use §2 and (18). There are finitely many choices of this subset. The actual tail is controlled by (19) and the limiting tail by the uniform convergence just proved. This establishes (A) for every $j,D$ with odd modulus.

### 4.4. Total mass and normalization

Unfolding (4) and integrating $2^v$ from $-\infty$ to $-\log_2(a-B)$ gives
$$
 \int_0^L P_{E,a,c}(u)\,du=\frac1{\log 2}\int\frac{d\mu_{E,a}(B)}{a-B}.
$$
For fixed $A$, summing the central date estimate over $|j-cN/\lambda|\le A\sqrt N$ and normalizing by $M/X$ gives the mean of the profile times $\int_{-A}^A g_c$. Indeed $1/L$ is irrational by the incommensurability of powers of 2 and 3. On blocks of $\lfloor N^{1/4}\rfloor$ successive dates the average of a continuous periodic function tends to its circular mean, uniformly in the initial shift. This follows first for harmonics by the geometric sum, then by uniform approximation. The smooth factor changes by $o(1)$ on each block.

For $M=1$, tightness in natural density from CG (1) permits $A\to\infty$. Under uniform sampling up to $X$ the bit length is $N+O_{\mathbb P}(1)$ and CG (1) gives $J_c(x)=cN/\lambda+O_{\mathbb P}(\sqrt N)$. The difference between the entry and minimum dates on the counted paths is bounded as in §4.2. Since $\int_{\mathbb R}g_c=2L/\lambda$, the natural density for first entry through $a$ is
$$
 p_{E,a}=\frac{2}{\log(4/3)}\int\frac{d\mu_{E,a}(B)}{a-B}.           \tag{20}
$$
To impose an interval condition on $B$ insert its indicator in the integral. This follows by intersecting the conditions in (4) with the interval and using atomlessness. For $E=\{1\}$ the final segment through 4 gives exactly IC (35) with $V=1-B_4/4$, where $B_4$ here denotes the correction at target 4.

Write $p_a$ for the corresponding density in (6), setting it to zero for $m(a)<a$. We have $\sum_a p_a=1$ by tightness of $m$. For **varying** odd moduli we can now obtain tightness inside each class. A finite set of minima and a sufficiently wide fixed central band already give mass as close to 1 as desired, uniformly in the classes. The whole mass of each class under the same normalization is $1+O(M/X)$. The sum of all remote columns is therefore small. For entry into a fixed $E$ use the bounded time difference in §4.2. This proves (20) and the Gaussian limit on the $\sqrt N$ scale uniformly inside the allowed classes.

## 5. The binary part of the modulus

Write $Q=2^pM$, $x=r+2^p z$, $0\le r<2^p$, $z\equiv b_1\bmod M$. By IC (29),
$$
 y=T^p x=v+3^e z,\qquad e=u_p(r),\qquad 0\le v=T^p r<3^e.
$$
Positive $x\le X$ in the class correspond bijectively to
$$
 y\equiv v+3^e b_1\bmod M',\qquad M'=3^eM,\qquad
 0<y\le Y'=v+3^e(X-r)2^{-p}.
$$
The bound $v<3^e$ ensures $z\ge0$ in the reverse direction and $v=0$ occurs only at $r=0$. We have
$$
 Y'=\frac{3^eX}{2^p}(1+O(2^p/X)),\quad
 Y'/M'=(X/Q)(1+O(2^p/X)),\quad \log_2Y'=N'+o(1).
$$
For $Q\le X^\kappa$ with $\kappa$ sufficiently small, $\log_2 Y'\asymp N$ and $M'\le(Y')^{\kappa_1}$ where $\kappa_1$ is admissible for the odd part. Indeed $M'\le X^{(\gamma+1)\kappa}$ and $Y'\gg X^{1-\kappa}$. In the basic range $M'$ remains a power of 3 with exponent $O(\log N)$.

For $x>X^{9/10}$ no entry into a fixed $E$ can occur up to $p$, since $T^i x\ge2^{-p}x$ there. For the minimum we must check that it also occurs later. On the progression in $y$, at $K'=\lfloor(\log_2Y')/8\rfloor$ the parity argument of §3.1 gives, outside an exponentially small relative exception,
$$
 T^{K'}y\le y\,2^{-K'/8}+(3/2)^{K'} .
$$
Use $y\le (3/2)^p(x+1)$ and $p\le\kappa N$. With the additional restriction $\kappa<1/1000$ the right side is below $x2^{-p}$ for large $N$. Thus $m(x)=m(y)$ and the date changes by $p+(c-2)e$. The smooth factor permits replacing $\log_2Y'$ by $N'$ uniformly over all dates, by uniform continuity on compact sets and decay off them. For the phase we have exactly
$$
                         j'-N'=j-N-Le.
$$
The replacement by this phase is uniform also in $D$ by §4.3 and the finite initial sums. This proves (A). The same reduction transfers the integrated law of §4.4 with the shifted center and scale. A shift of order $\sqrt N$ in the center can no longer be discarded in general.


## 6. Circuit failures on a single date

Take the parameters of CG §2. For $n=\lfloor\log_2 x\rfloor+1$, $h=\lceil\log_2(2n)\rceil$, they are horizon $5n$, width $w=\lceil\sqrt n\rceil h$, edge length $L_{\rm e}=4096h$ and correction cap $C_{\rm e}=L_{\rm e}+8$.

**Corollary.** Uniformly in the integer date $j$, the number of $x\le X$ first reaching 1 at date $j$ on the chosen clock for which the circuit returns $\bot$ is $o(X/\sqrt N)$. In any admissible odd class the bound is $o(X/(M\sqrt N))$. For a prescribed binary part $p\le H\log_2(N+2)$ with fixed $H$, the bound $o(X/(Q\sqrt N))$ holds with the modified parameters
$$
 L_{\rm e}=256(24+\lceil2H\rceil)h,\qquad C_{\rm e}=L_{\rm e}+8 .    \tag{21}
$$
The asymptotic size and depth are unchanged. In particular the fraction of failures among the arrivals on **each central date** goes to zero, since the denominator has order $X/(Q\sqrt N)$. For $Q=1$, $X=(4/3)^d$ and the exact pair $(2d,d)$, the same relative conclusion follows from IC (2) and inclusion in a single date.

**Proof for odd moduli.** It suffices to handle a fixed central band of width $A\sqrt N$ on either side, then apply (18) outside and let $A$ grow. Define, with $\tau=J_2$,
$$
 Q_0(v)=\max_{i\le\tau(v)} |2u_i(v)-i|,\qquad
 R_0(v)=\max_{s\le i\le\tau(v)}
    [\gamma(u_i(v)-u_s(v))-(1-1/256)(i-s)].
$$
Discard $x<X2^{-\sqrt N}$ as in §4.2. In the first $K$ steps, replacing $\tau$ by $K$ in these definitions, outside a relative fraction $o(N^{-1/2})$ we have
$$
 Q_{\rm pre}\le\sqrt N\log_2 N/8,\qquad R_{\rm pre}\le4\log_2 N .
$$
For the first bound apply Hoeffding's inequality and a union bound over $K$ prefixes. For the second, the third bound in CG (7) at $V_0=N^4$ gives $O(N^{-1})$. Section 3.1 justifies the fair-bit approximation. Call an odd suffix start $y$ good when
$$
 Q_0(y)\le\sqrt N\log_2 N/8,\qquad R_0(y)\le9h(y).
$$
The exceptional set in $\mathcal Y$ has harmonic mass $o(N)$ by CG (15). Equations (14)–(15) show that, apart from $o(X/(M\sqrt N))$ starts at a given date, there is at least one good cut. It suffices to exclude starts on which all cuts are bad. We use no independence after stopping.

Splitting an interval across such a cut gives
$$
 Q_0(x)\le\sqrt N\log_2 N/4\le w,\qquad
 R_0(x)\le4\log_2 N+9h(y)\le13h(x)+O(1),
$$
since $n=N+O(\sqrt N)$ and $y\le X^{6/5}$. In particular $2^{R_0(x)-L_{\rm e}/256}\le1/2$ for large $X$. This suffices for every full window in CG §2 even though we did not prove $R_0(x)\le10h(x)$ on this set. For $m(x)=1$ the chosen clock gives $j=\tau+(c-2)u_\tau$, so
$$
              \tau=2j/c+O(Q_0(x))=2N/\lambda+o(N)<5n
$$
on the central band, as $2/\lambda<5$. The sufficient conditions in CG §2 now give success.

**Prescribed binary digits.** Apply the same argument to $y=T^p x$ from §5, with $N'=N+O_H(\log N)$. The circuit still runs on $x$. The prescribed prefix adds at most $p$ to the two bounds for $Q_0,R_0$, and $p\le2Hh(x)$ for large $N$. There is sufficient slack for $Q_0$ and the horizon, and (21) handles $R_0$.

**Why the original constants do not suffice in all binary classes.** If $x\equiv-1\bmod2^p$ the first $p$ inputs are odd. For $i\le p$,
$$
 T^i x=(3/2)^i(x+1)-1,\qquad Z_i=(3/2)^i-1.
$$
The correct integer correction is at least $Z_i$ by CG (5). No true states are listed after $\lfloor\log_{3/2}(C_{\rm e}+1)\rfloor$ through the end of this run. If
$$
 p>L_{\rm e}+\lfloor\log_{3/2}(C_{\rm e}+1)\rfloor ,
$$
no edge can cross the gap, and no large such start hits 1 in the run. For instance take $p=\lceil5000\log_2(N+2)\rceil$ and the original parameters. On $x\le X$ the displayed inequality holds for large $N$. IC gives a positive main term on each central date in this class, yet the original circuit fails there. CG's unconditional count of failures is consistent with this example.

## 7. Full lower Hausdorff dimension

For fixed $3\nmid a$ let $\mu_K$ denote the increasing finite measures on infinite legal words constructed in IC §7.1 before normalization. Their limiting image under $B_\infty$ is $\mu_a=h(a)F_a$. On the support of $\mu_K$ we have
$$
 2^{-\lambda j-K-j^{3/4}}\le W_j\le 2^{-\lambda j+K+j^{3/4}},
 \qquad
 0\le B_\infty-B_j\le C W_j2^{K'},\qquad K'=2K+2j^{3/4}.
$$
By IC (27) the mass of a length-$j$ cylinder is at most $C(1+K')^2 2^{K'}W_j$.

Given an interval $I$ of length $0<\eta<1/2$, take $j=\lceil\log_2(1/\eta)/\lambda\rceil$. At fixed $S_j$ the identity $z_j=(a-B_j)/W_j$ allows at most
$$
                    1+\eta/W_j+C2^{K'}
$$
integer values of $z_j$ if $B_\infty\in I$. The pair $(S_j,z_j)$ determines at most one word. Summing over $O_K(j+1)$ possible totals gives
$$
 (B_\infty)_*\mu_K(I)\le C_K\eta
                 \exp(C_K(\log(1/\eta))^{3/4}).
$$
For each $0<\sigma<1$ this is $O_{K,\sigma}(\eta^\sigma)$. By the definition of Hausdorff measure, $(B_\infty)_*\mu_K$ vanishes on every Borel set of Hausdorff dimension less than 1. Monotone convergence in $K$ proves the same for $F_a$. The conclusion also holds for any nonzero $\mu_{E,a}\le\mu_a$ and after weighting by $(a-B)^{-1}$ and changing variables to $-\log_2(1-B/a)$ in (20), by (3). Singularity will follow by a separate argument in §15.

## 8. A qualitative bound on a simple path

Here is an elementary orbit-sparsity argument for (3). It avoids numerical certificates for Theorem A. Suppose the inputs $x_0,\ldots,x_{t-1}$ of a shortcut path are distinct. For $Y=2^m$ put $k=\lfloor m/4\rfloor$. Among the integers $v\in[Y,2Y)$ there are $O(Y e^{-c_0 k})$ exceptions to $3^{u_k(v)}2^{-k}\le2^{-k/8}$ for some $c_0>0$. This follows from the parity bijection and binomial concentration since $7/(8\gamma)>1/2$. The other inputs satisfy
$$
             T^k v\le2Y\,2^{-k/8}+(3/2)^k\ll Y^{1-\eta}
$$
for some $\eta>0$. For $i+k<t$ the images $T^k x_i=x_{i+k}$ are distinct. There are at most $k$ other indices. Thus, decreasing $\eta$ if needed,
$$
           \#\{i<t:x_i\in[Y,2Y)\}\ll Y^{1-\eta}
$$
uniformly on every such segment. Summing the odd-input terms $\log(1+1/(3x_i))$ over dyadic shells gives a uniform bound for $E_t(x_0)$, with contribution $O(Y^{-\eta})$ from inputs at least $Y$. This proves (3) with an absolute $K_a$.

## 9. Relation to other work

David Leen's manuscripts on [stopping-time histograms](https://doi.org/10.5281/zenodo.23252397) and [the joint law of the minimum and phase](https://doi.org/10.5281/zenodo.23652463) give results in $\ell^1$, conclusions for almost all central dates and limit laws under smoothing. An $\ell^1$ error $o(1)$ can move mass of order $1/\sqrt N$ between two consecutive dates. A lower bound on every central date also leaves room for such a change.

The key pointwise result at fixed integer targets is IC Theorem 1. Sections 3–4 here bound the effect of a logarithmically small set on one date, which permits summation over infinitely many minima and control of failures. The selected families in [Balanced clocks](balanced-clock.md) and [Exact clocks with control of every subinterval](local-clocks.md) have additional path restrictions. Our assertions about the full fibers do not give those restrictions for every member. The statements in §§12–15 use further results of the project as specified there. These comparisons make no claim of priority.


## 10. How much can one residue predict?

Choose an $n$-bit start uniformly from $[2^{n-1},2^n)$. A predictor may use $n$ and $x\bmod Q$ for a single modulus $Q=Q_n$ chosen before observing $x$. Let $P=P_{1,c}$ from (6), and let $p_1>0$ be the natural density of starts reaching 1. Write
$$
 \Psi_c(v)=2P(v)-P(v+1),\qquad p=\nu_2(Q),\qquad
 n_b'=n-p+\gamma e(b),\qquad
 z_{j,b}=\frac{j-cn/\lambda-(L/\lambda)(2e(b)-p)}{\sqrt{n_b'}}.
$$
Use $Q=2^p3^q$, $p+q\le H\log_2(n+2)$ in the basic range or $Q\le2^{\kappa n}$ in the extended range. Allow a larger fixed $H$ or a smaller $\kappa$ for the lower endpoint.

Subtracting (A) at $X=2^n$ and $2^{n-1}$ gives
$$
 \frac Q{2^{n-1}}
 \#\{2^{n-1}\le x<2^n:x\equiv b\bmod Q,\ m(x)=1,\ J_c(x)=j\}
 =\frac1{\sqrt{n_b'}}g_c(z_{j,b})\,\Psi_c(j-n)+o(n^{-1/2}).     \tag{22}
$$
A shift by 1 in the smooth factor changes the right side by $o(n^{-1/2})$ uniformly. The shift in the phase must be retained. Changing the inclusion of the endpoints costs $O(Q/2^n)$. We also have
$$
 \Psi_c(v)=2\sum_{\ell\in\mathbb Z}2^{v-L\ell}
 \mu_{\{1\},1}\{B:2^{-1-v+L\ell}<1-B\le2^{-v+L\ell}\}.
$$
Thus $\Psi_c$ is nonnegative, and its integral over a period equals that of $P$ and is positive.

**One guess.** The maximum over $j$ of the right side of (22) is
$$
 \frac{\sqrt{\lambda/\pi}}{\sqrt{n_b'}}\max_{0\le u\le L}\Psi_c(u)
            +o(n^{-1/2})                                         \tag{23}
$$
uniformly in $b,Q$. For the lower bound take a block of $\lfloor n^{1/4}\rfloor$ dates about the shifted center of the class. The smooth factor is $g_c(0)+o(1)$ there. Irrational rotation provides a date with $\Psi_c$ arbitrarily close to its maximum uniformly in the initial phase, by §4.4 applied to a continuous function supported near a maximum. The upper bound follows from the two maxima separately.

Suppose $p/n\to\theta$. Under uniform $b\bmod Q$ the first $p$ parities are independent fair bits. Hence $e(b)$ is binomial, $n_b'/n\to1-\lambda\theta/2$ in probability, and $n_b'\gg n$. Average (23) over classes and divide by the proportion of starts in the octave reaching 1, which tends to $p_1$. The optimal probability of one correct guess among these starts satisfies
$$
 \max_{f_n}\Pr(J_c(x)=f_n(x\bmod Q)\mid m(x)=1)
  \sim\frac{\sqrt{\lambda/\pi}\max\Psi_c}
                 {p_1\sqrt{n(1-\lambda\theta/2)}} .               \tag{24}
$$
The maximum is over arbitrary tables, with no computability assumption. This includes $Q=1$.

**Lists and extra information.** A list of at most $s_n$ guesses in each class has success probability $O(s_n/\sqrt n)$ among starts reaching 1. An additional feature taking at most $s_n$ values per class satisfies the same bound by taking the union of its possible answers. Thus $s_n=o(\sqrt n)$ gives a vanishing probability. A positive fraction of correct answers requires at least $\tfrac12\log_2 n-O(1)$ additional bits in the worst case when only the length and that residue are initially available. This is a restriction on the information used. It gives no time lower bound for an algorithm with access to the full input.

## 11. Initial parities at a fixed date

Return to $x\le X$, $N=\log_2 X$, and $|j-cN/\lambda|\le A\sqrt N$. Sample among starts with $m(x)=1$, $J_c(x)=j$ and a prescribed class modulo an odd $M$, allowing $M=1$. Let $2^pM$ be admissible in (A). Consider the signs
$$
 \xi_i=2{\bf1}_{T^{i-1}x\ {\rm odd}}-1,\qquad 1\le i\le p.
$$
Take $T_N$ a nearest integer to $2N/\lambda$ and $b_N$ a nearest integer of the same parity as $T_N$ to $(\lambda/L)(j-cN/\lambda)$. The law of the signs is asymptotically equal in total variation to that of the first $p$ steps of a simple symmetric random walk conditioned on ending at $b_N$ after $T_N$ steps. The estimate is uniform in the indicated parameters. With MM one may take $p=\lfloor\theta N\rfloor$ for sufficiently small fixed $\theta>0$ and an appropriate $M$. If $p=o(N)$ in the admissible range, the signs are asymptotically independent and fair in total variation.

Indeed a word $\xi$ with $u=\sum_{i\le p}\xi_i=2e-p$ specifies one binary class, hence one class modulo $2^pM$ after the odd condition. Dividing (A) by the corresponding estimate at modulus $M$, the conditional probability of $\xi$ divided by $2^{-p}$ is
$$
 \sqrt{\frac N{N'}}\,
 \exp\left(\frac{\lambda^3}{4L^2}
     \left[\frac{(j-cN/\lambda)^2}{N}
      -\frac{(j-cN/\lambda-Lu/\lambda)^2}{N'}\right]\right)+o(1),
 \qquad N'=N-\lambda p/2+\gamma u/2 .                             \tag{25}
$$
The periodic factor is the same by the exact phase shift in §5 and is bounded away from zero. The ratio is uniformly bounded with a constant depending on $A$.

For the bridge, writing $S_l$ here for a sum of $l$ independent fair signs, the same ratio is
$$
                \frac{\Pr(S_{T_N-p}=b_N-u)}{\Pr(S_{T_N}=b_N)}.
$$
It is uniformly bounded by the maximal atom estimate in the numerator and the central lower bound in the denominator. For $|u|\le B_0\sqrt N$ with fixed $B_0$, the lattice Stirling estimate gives
$$
 \sqrt{\frac{T_N}{T_N-p}}\,
 \exp\left(\frac{b_N^2}{2T_N}-\frac{(b_N-u)^2}{2(T_N-p)}\right)+o(1).
$$
The lattice factors 2 cancel. Substituting the two rounded parameters and $N'=N-\lambda p/2+O_{B_0}(\sqrt N)$ gives (25) up to a uniform $o(1)$. Under fair signs the fraction with $|u|>B_0\sqrt N$ is $O(B_0^{-2})$ by Chebyshev's inequality. Take $X\to\infty$ and then $B_0\to\infty$ to get total variation convergence. For $p=o(N)$ we have $u/\sqrt N\to0$ in probability under fair signs, and (25) tends to 1 in $L^1$.

The proof also works for first entry through any fixed endpoint of positive mass in (2), and for the date of the first global minimum with no condition on its value. On the octave $[2^{n-1},2^n)$ for arrivals at 1 one must additionally bound $\Psi_c(j-n)$ away from zero. Centrality alone does not supply this bound.


## 12. Synchronization at a fixed date and at an exact pair of clocks

Let $W\ge2$ be a block length and $p\ge1$ a deadline in shortcuts. Let $D_p(W)$ be the event that the pairs
$$
 \ell_p(x+i)=\big(u_p(x+i),T^p(x+i)\big),\qquad 0\le i<W,
$$
are not all equal. This depends only on $x\bmod2^p$, even across a period boundary. Equality persists, so $D_p(W)\subseteq D_s(W)$ for $0\le s\le p$. Use the parity bijection to define these events under the law $\mathbb P_0$ of independent fair signs. The project's [synchronization bound](synchronization.md), specifically [Synchronization.sharp_order](../../ConjectureLab/CollatzSyncRate.lean) with last offset $W-1$, gives
$$
 \mathbb P_0(D_p(W))\asymp a_p(W),\qquad
 a_p(W)=\min(1,\log_2 W/\sqrt{p+1}).                            \tag{26}
$$
We retain this order inside every central clock fiber below. Total variation convergence in §11 by itself would not suffice for the lower bound when $W=2$ and $p\to\infty$.

### 12.1. Two samples

In each sample fix $x\equiv b\bmod M$ with $M$ odd and choose $x$ uniformly among the specified starts.

* **One date.** Use the conditions in §11, allowing also first entry into $E$ through $a$ with $\|\mu_{E,a}\|>0$, or first attainment of the minimum with no restriction on its value. Take $n_*=N=\log_2 X$, $t_*=T_N$, $z_*=b_N$.
* **Two clocks.** Take first entry into fixed $E$ through $a$ at $k$ shortcuts and $d$ odd inputs, $|k-2d|\le C\sqrt d$, $d\to\infty$. One can require $B=a-3^d2^{-k}x\in I$ for a fixed interval with $\mu_{E,a}(I)>0$, taking the whole line if no restriction is desired. Put $X=a2^{k-\gamma d}$, an automatic upper bound, and $n_*=\log_2 X\sim\lambda d$, $t_*=k$, $z_*=2d-k$.

Allow $M=3^q$, $p+q\le H\log_2(n_*+2)$ with fixed $H$ in the basic range. With MM allow every $2^p M\le2^{\kappa n_*}$ after decreasing $\kappa$ sufficiently. Let $\mathbb P_*$ be the chosen sample law and $\mathbb P_{\rm br}$ the law of the first $p$ fair signs conditional on $S_{t_*}=z_*$.

**Theorem B.** Uniformly in the indicated parameters and all $W\ge2$,
$$
 \mathbb P_*(D_p(W))=\mathbb P_{\rm br}(D_p(W))+o(a_p(W))
                         \asymp a_p(W).                          \tag{27}
$$
In particular the ratio of the probabilities tends to 1. If $p=o(n_*)$, one may replace $\mathbb P_{\rm br}$ by $\mathbb P_0$ with the same error. If $(\log_2 W)/\sqrt{p+1}\to\infty$, the probability of failure tends to 1.

### 12.2. Uniform densities with respect to fair signs

In both samples,
$$
 \sup_\xi\left|\frac{\mathbb P_*(\xi)}{2^{-p}}
             -\frac{\mathbb P_{\rm br}(\xi)}{2^{-p}}\right|=o(1).
                                                                    \tag{28}
$$
Both densities are uniformly bounded above. On $|u|=|\sum_i\xi_i|\le B_0\sqrt{n_*}$ for fixed $B_0$, both are also bounded below by a positive constant. Constants may depend on the central band and the fixed sample parameters.

For one date this strengthens (25). In the indicated range we already used the lattice Stirling estimate. Outside it the density (25) is at most $C\exp(-c_0 B_0^2)+o(1)$ for every sufficiently large fixed $B_0$. The same holds for the bridge by unimodality of the binomial law on its lattice and Stirling's estimate at the nearest threshold. Taking $X\to\infty$ then $B_0\to\infty$ proves (28).

For two clocks the first $p$ signs specify $e=(p+u)/2$, the correction $Z_p=T^p x-3^e2^{-p}x$ and one class modulo $2^p$. As in §5, $y=T^p x$ is in one class modulo $3^eM$. The remaining parameters are $k'=k-p$, $d'=d-e$ and
$$
 B'=a-3^{d'}2^{-k'}y=B-3^{d'}2^{-k'}Z_p.
$$
The shift is independent of the higher bits. Since $0\le Z_p\le(3/2)^e-1$, it is at most $3^d2^{-k+p}$, exponentially small in the allowed range. Conversely every such first entry from $y$ gives an appropriate positive $x$. Indeed $3^d2^{-k}x=a-B\ge\delta_a-o(1)$ by (3) for the suffix, so $2^{-p}x>\max E$ for large $d$. No earlier entry can occur in the prefix. For the original $x$ this follows directly from (3).

If $|u|\le B_0\sqrt{n_*}$ then $|k'-2d'|=O_{B_0,C}(\sqrt{d'})$. By (1), (2), atomlessness and uniformity in intervals,
$$
 \mathbb P_*(\xi)
    =(1+o(1))\frac{\binom{k-p}{d-e}}{\binom kd}
    =(1+o(1))\mathbb P_{\rm br}(\xi).                            \tag{29}
$$
The denominators $3^{d'}3^e M=3^d M$ cancel. The estimate is relative because $\mu_{E,a}(I)>0$, and $3^eM$ is admissible in (1) after decreasing $\kappa$.

For large $|u|$ the shifted pair may leave every fixed central band in (1). Bound the numerator by the one-date sample for the same entry with $c=2$, $j=k$, $X=a2^{k-\gamma d}$ and no condition on $I$ or $d$. This date is central since
$$
 k-2\log_2 X/\lambda=(\gamma/\lambda)(2d-k)-(2/\lambda)\log_2 a .
$$
The two-clock denominator has order $X/(M\sqrt{n_*})$ by (1), (2). Thus the one-date bound gives the same $C\exp(-c_0 B_0^2)+o(1)$ upper bound on the tail density relative to fair signs. This proves (28).

For **any** event $U$ determined by the first $p$ signs we now have
$$
 |\mathbb P_*(U)-\mathbb P_{\rm br}(U)|\le o(1)\,\mathbb P_0(U).    \tag{30}
$$
The error is relative to the fair-sign mass, which may be exponentially small. To make it relative to the bridge mass for $D_p(W)$ we need one more argument.

### 12.3. A deviation bound on surviving failures

Under independent fair signs, for all $p\ge1$, $W\ge2$ and $B_0\ge1$,
$$
 \mathbb P_0(D_p(W),\ |S_p|>B_0\sqrt p)
        \le C e^{-c_0B_0^2}\,a_p(W).                            \tag{31}
$$
Take $s_i=\lfloor p2^{-i}\rfloor$ down to the first zero. Split $S_p$ into increments on $(s_{i+1},s_i]$. Let $b_i=(1-2^{-1/4})2^{-i/4}$, so $\sum_{i\ge0}b_i=1$. At least one increment must exceed $b_iB_0\sqrt p$ in absolute value. Failure at $p$ entails failure at $s_{i+1}$, which is measurable before this increment and independent of it under the fair-sign law. At time zero failure is certain. By (26), Hoeffding's inequality, $s_i-s_{i+1}\le p2^{-i}$ and $s_{i+1}+1\ge p2^{-i-1}$, the corresponding probability is at most
$$
 C a_{s_{i+1}}(W)e^{-c_1B_0^2 2^{i/2}}
       \le C' a_p(W)2^{i/2}e^{-c_1B_0^2 2^{i/2}} .
$$
Summation proves (31).

Choose $B_0$ large enough to make (31) smaller than half the lower bound in (26). On the remaining event $|S_p|\le B_0\sqrt p\le B_0\sqrt{n_*}$, the bridge density is bounded away from zero by §12.2. It is globally bounded above. This gives $\mathbb P_{\rm br}(D_p(W))\asymp a_p(W)$ and (30) proves (27). For $p=o(n_*)$, the bridge density tends uniformly to 1 on $|S_p|\le B_0\sqrt p$ for fixed $B_0$, by Stirling's formula. The relative tail cost in (31) can be made arbitrarily small. Finally the exact lower bound
$$
 \mathbb P_0(D_p(W))\ge
 \frac{b}{\sqrt{b^2+3(p-b)_+}},\qquad b=\lfloor\log_2W\rfloor ,
$$
gives $\mathbb P_0(D_p(W)^c)\to0$ when $(\log_2W)/\sqrt{p+1}\to\infty$. The uniform density bound transfers this to $\mathbb P_*$.

### 12.4. Prescribed low bits

Additionally prescribe $x\equiv r\bmod 2^{b_0}$ with $b_0\le p$ and $b_0\le C_0\sqrt{n_*}$ for a fixed $C_0$. Condition all three laws on the corresponding initial sign word. The denominators in this conditioning, divided by $2^{-b_0}$, are bounded away from zero by (28) applied at $p=b_0$ since the initial imbalance has absolute value at most $b_0$. Hence (28) and (30) still give uniform convergence of densities relative to the conditional fair-sign law.

For any $r$ the failure probabilities are at most a constant times
$$
 a_p^{(b_0)}(W)=\min(1,(b_0+\log_2W)/\sqrt{p+1}).
$$
They also have a matching lower bound and satisfy (27) with this replacement in either of the following cases.

1. $b_0\le\lfloor\log_2 W\rfloor$ and $r$ arbitrary.
2. $r=2^{b_0}-1$ and $b_0$ arbitrary in range.

For the conditional fair-sign law use [prefix_rate](../../ConjectureLab/CollatzSyncPrefix.lean) with $n=\max(2b_0,b_0+\lceil\log_2W\rceil)$ and [conditioned_lower and boundary_lower](../../ConjectureLab/CollatzSyncCylinder.lean). In the first case when $p<\lfloor\log_2 W\rfloor$, the block contains both residues $0,-1\bmod 2^p$, so failure is certain. In the second case with $b_0>\lfloor\log_2W\rfloor$, the initial gap $b_0$ suffices.

To repeat (31), split only the last $p-b_0$ signs and bound $|S_p-S_{b_0}|$. Each earlier deadline is at least $b_0$. With $s_i=b_0+\lfloor(p-b_0)2^{-i}\rfloor$ we still have $s_i-s_{i+1}\le p2^{-i}$ and $s_{i+1}+1\ge p2^{-i-1}$. This gives (31) with $a_p^{(b_0)}$ and the stated change in the deviation. If $b_0=p$ that deviation is zero. Adding $S_{b_0}$ preserves a positive lower bound on the bridge density on the retained part. This proves the claims.

### 12.5. Common clocks throughout the block

In the extended range take $p=\lfloor\theta n_*\rfloor$ with sufficiently small fixed $\theta>0$. If $\log W=o(\sqrt{n_*})$, a fraction $1-o(1)$ of left endpoints in either sample synchronize the entire block. For prescribed low bits also assume $b_0=o(\sqrt{n_*})$. In the one-date sample the starts $x\le X^{9/10}$ have exponentially small relative mass by counting integers in the class and using the central denominator. For the others $2^{-p}x>\max E$. Therefore no $x+i$ could enter $E$ before synchronization. In the two-clock sample this follows directly from (3). Every member has the same **pair** of first-entry clocks, even if just one date was specified.

For the minimum use also the descent in §5. The common state $y=T^p x$ has a later value below $2^{-p}x$ outside an exponentially small exception. The error there is uniform per class modulo $2^p M$ and remains exponentially small after summing over classes and paying $O(\sqrt{n_*})$ for a date. Thus the minima and their first clocks agree throughout the block.

Requiring the whole block to lie below $X$ removes at most $W$ left endpoints. In the two-clock sample with interval $I$, the correction changes by at most $W3^d2^{-k}=o(1)$ among synchronized members. Atomlessness in (1), (2) lets us impose membership in $I$ on every member at relative cost $o(1)$.

The lower bound in (27) concerns failure to agree **by the deadline**. It gives no lower bound on disagreement of the final clocks. Neither does this argument impose simultaneous regularity on all subintervals of every path in a long block. There is necessarily a member whose initial string of odd inputs is long. The next section uses a certificate compatible with such a string.


## 13. One certificate for a block of consecutive starts

Let $x$ have $n$ bits, $K\ge1$ be a fixed integer and $W=n^K$. The block $[x,x+W)$ may cross $2^n$. There is a logspace-uniform family of bounded fan-in Boolean circuits of size
$$
              O_K((n^{3/2}+W)\operatorname{polylog} n)
$$
and polylogarithmic depth giving a common triple $(k,d,k+d)$ of first-arrival clocks at 1 for **all** members of the block, or $\bot$. Every returned triple is correct on every input.

Among $x\le X$ reaching 1 the fraction of failures tends to zero. This uses CG, the positive lower density of the basin of 1 and fair-bit synchronization. With MM, IC and §§3–6 the fraction also tends to zero on **each central date** of either clock and on each exact layer $|k-2d|\le C\sqrt d$ of first arrivals at 1. The layer may be restricted by any fixed interval $I$ of positive mass in $\mu_{\{1\},1}$. In these pointwise assertions one may impose any class modulo an odd $M\le X^{\kappa'}$ for sufficiently small absolute $\kappa'>0$, with $X=2^{k-\gamma d}$ for two clocks.

**Construction.** Put $h=\lceil\log_2(2n)\rceil$, $p=h^3$ and $r=x\bmod2^p$. If $n\le p+1$ or $W>2^p$ return $\bot$, affecting only finitely many lengths. Otherwise run one CG circuit on $x$. In parallel for $0\le i<W$ compute
$$
               \big(u_p(r+i),T^p(r+i)\big).
$$
Keep any carry of $r+i$ past $2^p$. With $x=2^p z+r$, the actual second coordinates are
$$
                    T^p(r+i)+3^{u_p(r+i)}z .
$$
Thus equality of all local pairs is equivalent to synchronization. Return $\bot$ if the pairs differ or CG fails. Otherwise return its triple for $x$. No member can hit 1 in the first $p$ steps since $2^{-p}x>1$, and the common label ensures equal subsequent clocks.

Each local computation uses $O(p)$ bits since $r+i<2^{p+1}$ and $T^s(r+i)\le(3/2)^s(r+i+1)$ for $s\le p$. Use $p$ layers of additions, shifts, branch selection and counter updates on each local input. Even ripple carries give size $O(Wp^2)$ and depth $O(p^2)$ before comparison. A tree of comparisons adds $O(Wp)$ gates and $O(\log W+\log p)$ depth. Trees for copying the low bits, if needed, fit the same bounds. At fixed $K$ the local indices and $W,p$ fit in the logarithmic workspace of the generator. This proves the size and depth claims with CG. In particular the upper bound for $n$ consecutive starts has the same order up to logarithmic factors as the bound for a single start.

**Failure probability.** For $X^{9/10}<x\le X$ we have $0.9N\le n\le N+1$. By monotonicity in the deadline and block length, every synchronization failure is in $D_{p_-}(W_+)$ with
$$
 p_-=\lfloor(\log_2 N)^3\rfloor,\qquad W_+=\lceil(N+1)^K\rceil .
$$
Over all $x\le X$ its proportion is $O_K(1/\sqrt{\log N})+O(2^{p_-}/X)$ by (26) and counting full binary periods. Small starts cost $o(X)$. Now apply CG and the positive lower density of the basin of 1.

For one date or two clocks use (27) in place of (26), since $p_-=o(N)$ and $2^{p_-}M\le X^\kappa$ for large $X$ when $\kappa'<\kappa$. Failures of CG itself are controlled by §6. For two clocks the layer restricted by $I$ is contained in one central date $j=k$, $c=2$, $X=2^{k-\gamma d}$, and its size has order $X/(M\sqrt N)$ by (1), (2). This justifies using the absolute estimate of §6 without a rate for convergence to the limiting measure. In each case the relative cost of synchronization failure is $O_K(1/\sqrt{\log N})$, while the CG failure bound is only $o(1)$.

If $W\le(\log n)^K$ suffices one can use $p=h$ instead. For $M=1$ or $M=3^q$ with $q=O(\log N)$ the pointwise bound then only requires the basic range. The synchronization failure bound becomes $O_K(\log\log N/\sqrt{\log N})$. None of these constructions requires every neighbor to pass CG separately.

## 14. Distinct minima have distinct phase laws

The discussion after Theorem B in [Leen's synthesis](https://doi.org/10.5281/zenodo.23652463) leaves open whether different minima can have identical profiles. We rule this out using IC, §4.4 and the project's quantitative [residue bounds](residue.md). Neither MM nor the singularity proof in §15 is needed. The phase in this section is $(J_c(x)-\log_2 x)\bmod L$, as in that manuscript. The argument of the profile at a fixed date and upper cutoff is instead $j-\log_2 X$.

### 14.1. Recovering the phase law

Let $\mathcal A=\{a\ge1:m(a)=a,\ 3\nmid a\}$ and $\mu_a^\circ=\mu_{E_a,a}$. For every $a\in\mathcal A$, zero is in the support of $\mu_a^\circ$. Indeed for any $\varepsilon>0$ the initial inverse letter in IC (13) can be taken so large that $2^{-g}(1+3B'_r)<\varepsilon$ on all the chosen regular continuations. Their total weight under $W_{r+1}$ is bounded below for all large $r$, with a constant allowed to depend on $\varepsilon$. Weak convergence in IC §7 gives $\mu_a([0,\varepsilon])>0$. None of the subtracted terms in (2) reaches zero. A nonempty path from $z\le a$ to $a$ has an odd input, since otherwise $z=2^{p_z}a>a$. Thus $\phi_z(0)>0$, and there are finitely many terms. This proves the support assertion and $p_a>0$ by (20). Outside $\mathcal A$ the density $p_a$ is zero by (6) and the multiple-of-3 case.

On the circle of length $L$ define
$$
 \theta_a(B)=-\log_2(a-B)\bmod L,\qquad
 \nu_a=\frac{2}{p_a\log(4/3)}
       (\theta_a)_*\left(\frac{d\mu_a^\circ(B)}{a-B}\right),\qquad
 \Omega_a=\frac{2L}{\lambda p_a}P_{a,c}.
$$
Here $\nu_a,\Omega_a$ depend implicitly on $c$. These are the conditional limiting phase distribution given $m=a$ and the profile of mean 1, by (20). Indeed $J_c(x)-\log_2 x=Ld-\log_2(a-B)$ and (20) holds with interval restrictions on $B$.

In the sense of measures on the circle,
$$
                   d\Omega_a=(\log 2)(\Omega_a\,du-L\nu_a).       \tag{32}
$$
For each $B$ in (4), the factor $2^{u-L\ell}$ has logarithmic derivative $\log 2$ and disappears at $u=-\log_2(a-B)+L\ell$ in a jump of size $1/(a-B)$. There is one such jump per period. Integration against a smooth periodic test function is justified by (3), which gives finite total variation after integration over $B$. Normalizing gives (32). Thus with $\widehat\Omega_a(k)=L^{-1}\int_0^L e^{-2\pi iku/L}\Omega_a(u)\,du$,
$$
 \widehat\Omega_a(k)
  =\frac{\log 2}{\log 2-2\pi i k/L}\widehat\nu_a(k),\qquad
 \widehat\nu_a(k)=\int e^{-2\pi iku/L}\,d\nu_a(u).
$$
The multiplier never vanishes.

### 14.2. The beginning of an arc and a second point for 1

**Theorem C.** For distinct $a,b\in\mathcal A$ we have $\nu_a\ne\nu_b$ and $\Omega_a\ne\Omega_b$ on either clock.

Put $\alpha_a=-\log_2 a\bmod L$ and $\beta=(461/1000)/\log 2$. The support of each $\nu_a$ contains $\alpha_a$ by §14.1. For $a>1$ we have $a\ge16384$ by [small_hits](../../ConjectureLab/CollatzResidueSmallTable.lean). All inputs before the first minimum are distinct and exceed $a$. Therefore [high_bound](../../ConjectureLab/CollatzResidueHigh.lean) implies
$$
            \operatorname{supp}\nu_a\subset[\alpha_a,\alpha_a+\beta]\bmod L .
$$
Also $\beta<\log_2(8/5)<\gamma/2$, since $\log(8/5)>2(8-5)/(8+5)=6/13>461/1000$ and $(8/5)^2<3$. If $a,b>1$ have equal supports, each starting point belongs to the other arc. As $2\beta<L$, this forces $\alpha_a=\alpha_b$. Then $a/b$ is an integer power of 3 or 6, forcing $a=b$ since $3\nmid ab$.

The support of $\nu_1$ lies in $[0,1]$ by [integer_window](../../ConjectureLab/CollatzResidueCeiling.lean). Besides 0 it contains
$$
                              r=\log_2(16/15).
$$
To see this, append $5,8,4,2,1$ to paths ending at 5. The state 5 cannot occur after 1, so the result is a first visit to 1. The weight ratio in (1) tends to $3/16$, and $1-B_{\rm new}=(3/16)(5-B_{\rm old})$. Every neighborhood of zero has positive $\mu_5$-mass by the first part of §14.1, before any subtraction. This gives the point $r$.

Suppose $\operatorname{supp}\nu_a=\operatorname{supp}\nu_1$ for $a>1$. The representative $\alpha_a$ then lies in $[0,1]$ and is nonzero since $3\nmid a$. To contain 0 the arc of length $\beta$ starting there must wrap around, so $\alpha_a\ge L-\beta>r$. After wrapping, its farthest point is at most
$$
       1+\beta-L<1+\log_2(8/5)-\log_2 3=\log_2(16/15)=r.
$$
It misses $r$, a contradiction. On the ordinary clock $1+\beta<L$ already suffices. Equation (32) now gives the profile conclusion.

### 14.3. Uniform separation from one fixed minimum

For each fixed $b\in\mathcal A$ there exist a finite $K$ and an $\epsilon>0$, independent of the other minimum, such that
$$
 \max_{1\le k\le K}|\widehat\nu_a(k)-\widehat\nu_b(k)|\ge\epsilon
                 \qquad(a\in\mathcal A,\ a\ne b).                 \tag{33}
$$
By §8 the supporting arc of $\nu_a$ may be taken of length $O(a^{-\eta})$ as $a\to\infty$. Thus $|\widehat\nu_a(1)|\to1$. But $\nu_b$ is atomless by (3) and atomlessness of $\mu_b^\circ$, since each point of the circle has only finitely many preimages on its support. Hence $|\widehat\nu_b(1)|<1$. The first harmonic suffices for all large $a$. There remain only finitely many pairs. Each differs at some positive harmonic by Theorem C and Fourier uniqueness. This proves (33) and by (32) gives $\|\Omega_a-\Omega_b\|_{L^1(du/L)}\ge\epsilon'>0$.

Let $M_*$ have law $(p_a)$ and let $\Theta$ conditional on $M_*=a$ have law $\nu_a$. This is the joint weak limit of the minimum and phase by §4.4 and tightness. For $b=1$ equation (33) implies
$$
 \sum_{k=1}^K
 \operatorname{Var}\left(\mathbb E[e^{-2\pi i k\Theta/L}\mid M_*]\right)
       \ge\epsilon^2p_1(1-p_1).
$$
Use squared modulus for complex variance. In the two-independent-copies formula retain only pairs for which exactly one minimum equals 1.

**Corollary.** For either clock, independence of the limiting minimum and phase is equivalent to the Collatz conjecture. If every orbit reaches 1, the minimum is constant. If even one orbit misses 1, its tail after the first odd input has no multiples of 3. Its minimum is some $a>1$ in $\mathcal A$, so $p_a>0$. The conditional phase laws at $a$ and 1 then differ. This answers the conditional separation question without establishing independence or dependence unconditionally.


## 15. Singularity and the profile of all minima

The companion manuscript on the size of small intervals for the terminal correction gives finer quantitative results. We include a shorter argument for singularity, adapting its delayed prefix bound and the covering in [rStation 175, §§2, 7](https://rstation.ai/problems/collatz/papers/175). For the large-letter estimate a direct transfer of an exponentially rare event suffices. The proof here uses IC §§2, 4, 7, Tao's scalar mixing estimate and the upper bound for synchronization of one adjacent pair in the project. It requires neither MM nor the numerical certificates of §14.

### 15.1. Large letters under the restricted measure

Return to the restricted word measures $\mu_K$ from §7 for fixed $3\nmid a$. Here $N$ is an integer word index, $S_0=0$ and $S_i$ sums inverse letters as in §3.2. The restriction $G_j=\{|S_i-2i|\le K+i^{3/4},\ 1\le i\le j\}$ holds for all $j$ on the support. For a sufficiently large absolute integer $M$, for $\mu_K$-almost every word and all sufficiently large $N$,
$$
              \sum_{i\le N}g_i{\bf1}_{g_i>M}\le\lambda N/8.         \tag{34}
$$

Put $l(D)=\lfloor99D/100\rfloor$. For an event $H$ on the first $N$ letters let $b_D$ be the sum of weights $W_D$ over legal words of length $D$ under $G_{l(D)}\cap H$, where $l(D)\ge N$. Then
$$
                   b_{D+1}\le b_D+O_{K,A}(D^{-A})\qquad(A>0).
$$
Indeed remove the additional restrictions past $l=l(D)$ in $b_{D+1}$. After the common prefix the difference is the transfer of $\rho_{D+1-l}-\rho_{D-l}$ with the latter lifted to the larger group. Its $L^1$ norm is smaller than every inverse power of $D$ by Tao's Proposition 1.14. In IC (6) we have $O_K(D)$ possible totals $S_l$, $B_l\ll_K1$, and
$$
                 3^{D+1-l}W_l\le2^{\gamma(D+1)-2l+K+l^{3/4}}\le1
$$
for large $D$. The event $H$ stays in the prefix, so the constants are independent of $H$. Along the defining subsequence for $\mu_K$, the full restriction $G_D$ implies $G_{l(D)}$ and there are only finitely many possible words in the first $N$ positions. Summing with a larger exponent from $D_0=\lceil100N/99\rceil$ gives
$$
                     \mu_K(H)\le b_{D_0}+O_{K,A}(N^{-A}).
$$

Now take $e=\lfloor9N/10\rfloor$ and let $H$ be the event
$$
          \sum_{i=e+1}^N g_i{\bf1}_{g_i>M}>(\lambda/16)(N-e).
$$
Choose $M$ so that for an independent geometric letter $\mathbb E[g{\bf1}_{g>M}]<\lambda/32$. There is a positive exponential moment, so $H$ is exponentially unlikely under independent letters. In $b_{D_0}$ drop the prefix restrictions after $e$, keeping $H$. Apply IC (6) at $e$. Again $B_e\ll_K1$, there are $O_K(N)$ totals, and $3^{D_0-e}W_e\le1$ for large $N$ since $2(9/10)>\gamma(100/99)$. The $L^1$ norm of the nonnegative tail density restricted by $H$ is just the probability of $H$ in the independent model. Thus $\mu_K(H)=O_{K,A}(N^{-A})$. By Borel–Cantelli the bound for this last interval holds almost surely at every sufficiently large $N$. Iterate at $N,\lfloor9N/10\rfloor,\ldots$, leaving a finite initial segment. This proves (34).

### 15.2. A covering at many depths

Put $\xi=\lambda/2$, $A_i=S_i-(\gamma+\xi)i$, $b_i'=\min_{j\ge i} A_j$. The restrictions $G_j$ give $A_j/j\to\lambda/2$. The minima exist, $b_N'\ge\lambda N/3$ for large $N$ and $b_0'\le0$. When $b_{i+1}'>b_i'$ we have $b_i'=A_i$ and the increment is at most $g_{i+1}$. By (34), indices with $g_{i+1}\le M$ account for at least $(\lambda/3-\lambda/8)N$ of the increase. Thus at least $\epsilon N$ indices $1\le i<N$, with $\epsilon=\lambda/(8M)$, have $b_i'=A_i$. At each such index $W_{i+j}\le W_i2^{-\xi j}$ for $j\ge1$. Consequently
$$
 B_\infty\in[B_i,B_i+L_0 W_i],\qquad
 L_0=\max(1,1/[3(2^\xi-1)]).
$$
Also $S_i\le S_N\le3N$ for large $N$.

Let $U_{d,N}$ be the union of these intervals at depth $d$ over all legal words with $s=S_d\le3N$, dropping all other restrictions. We claim
$$
                   \sum_{d=1}^N |U_{d,N}|\ll_a\sqrt N .          \tag{35}
$$
At each point of the union choose a covering word with least $s$. Its odd source $x=(a-B_d)/W_d$ and $x+1$ cannot have synchronized by $d$ shortcuts. Otherwise equality of labels would persist to $s$. With $v=\nu_2(x+1)\ge1$ we have $s>v$ since $x$ already had an odd input. The odd source $(x+1)/2^v$ reaches $a$ with the same $d$ odd inputs in $s-v$ steps. Its legal word gives the interval
$$
 [B_d-W_d,\ B_d+(2^v L_0-1)W_d]\supseteq[B_d,B_d+L_0 W_d],
$$
contradicting minimality.

At each fixed $x$ the sum of the multipliers $W_d$ over all visits to $a$ is at most $C_a/x$. At first arrival $W_d\le a/x$, and later visits are possible only on a cycle with lap multiplier strictly below 1. A given visit with fixed $a,x,s$ has a unique inverse word. For $2^j\le x<2^{j+1}$ with $j\ge16$ put $v_j=\lfloor j/16\rfloor$. If $d\ge v_j$, each selected source fails the adjacent-pair test already at $v_j$. By (26) and complete periods in the octave, the sum of $1/x$ over such sources without repetitions is $O(j^{-1/2})$. Summing over $j\le3N+\log_2 a$ gives $O_a(\sqrt N)$, and the small octaves cost $O_a(1)$. If $d<v_j$, then $x\ge2^{16d}$, so $S_d\ge16d-\log_2 a$. Even without legality the weight of all these words is at most
$$
 \sum_{d\ge1}3^d\Pr_{\rm iid}(S_d\ge16d-\log_2 a)
 \le(4/3)^{\log_2 a}\sum_{d\ge1}[6(3/4)^{16}]^d<\infty
$$
since $\mathbb E_{\rm iid}(4/3)^g=2$. The lengths of the selected intervals bound the length of the union from above. This proves (35).

The set of points belonging to at least $\epsilon N$ of the $U_{d,N}$ has length $O_a(N^{-1/2})$ by (35). The lower limit of these sets as $N\to\infty$ has Lebesgue measure zero and carries every $(B_\infty)_*\mu_K$ by the first part of the argument. Hence $F_a$ is singular. Together with §7 this gives an atomless singular measure of full lower Hausdorff dimension.

### 15.3. Every positive mixture retains a periodic variation

Identity (32) itself needs no quantitative bound from §14.2. By (3) and $\mu_a^\circ\le\mu_a$, each $\nu_a$ is singular. The map $-\log_2(a-B)$ is Lipschitz on the support and reduction to the circle preserves null sets. Countable mixtures remain singular. For any $D$ with $p_D=\sum_{a\in D}p_a>0$ put
$$
 \Omega_D=\sum_{a\in D\cap\mathcal A}(p_a/p_D)\Omega_a,\qquad
 \nu_D=\sum_{a\in D\cap\mathcal A}(p_a/p_D)\nu_a .
$$
The first sum converges uniformly by §4.3. As measures,
$d\Omega_D=(\log 2)(\Omega_D\,du-L\nu_D)$, so
$$
                 \Omega_D'(u)=(\log 2)\Omega_D(u)>0
                 \quad\text{for Lebesgue-almost every }u .
$$
The profile is continuous, of bounded variation and nonconstant. Its decrease is carried by the singular part of its derivative. In particular the profile of the first minimum over **all starts** is nonconstant even after mixing all possible minima. The ratio of any two positive mixture profiles has derivative zero almost everywhere. For two distinct individual minima of positive density that ratio is nonconstant by §14.
