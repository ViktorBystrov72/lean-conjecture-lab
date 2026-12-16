# A Fourier estimate for the clock of a Collatz pair

16 December 2026 · Research manuscript

For $T(2x)=x,\ T(2x+1)=3x+2$, a step of a pair is **active** if the parities differ. At an active step the signed gap of the two odd counts moves by a fair sign. The amount of shortcut time taken by a given number of these moves matters in synchronization problems. We give a quantitative estimate for this clock using only the finite block estimate of [Synchronization](synchronization.md) (SY) and elementary arguments. It applies also to pairs that cannot synchronize.

Take initial counts $a_1,a_2\ge0$ and initial positions
$$
 3^{a_1}x+c_1,\qquad 3^{a_2}x+c_2 ,
$$
where $x$ has independent fair low bits and $c_1,c_2$ are arbitrary fixed two-adic integers. For every finite event only a finite initial string of low bits is needed. Let $G_t$ be the second count minus the first at time $t$, including the initial counts. Write
$$
 J_t=|G_t|,\quad A_t={\bf1}_{\{\text{step }t\text{ is active}\}},\quad
 M_k=\sum_{t<k} A_t,\qquad V_k=\sum_{t<k}{\bf1}_{J_t>0}.
$$
A step indexed by $t$ starts at time $t$.

**Theorem 1.** Fix $0<\lambda<1$ and $D>0$. Uniformly for $|G_0|\le n^D$ and all offsets, there are $C,c>0$ depending only on $\lambda,D$ such that for all sufficiently large $n$,
$$
 \boxed{\displaystyle
 \Pr\left\{\max_{k\le n}|2M_k-V_k|>
        \frac{Cn}{\sqrt{\log n}}\right\}\le C\exp(-c n^\lambda).}
 \tag{1}
$$
The comparison is with time spent at a nonzero count gap. Some integer shifts have long initial intervals with $G=0$.

Here is the word version. For binary words $u,v$ of length $L$, let $N_k(u,v)$ count the times $0\le t<k$ with $J_t>0$ at which the next $L$ parity letters of the two positions form $u,v$, respectively. Allow extra digits at the end of the sample. With the same probability bound, simultaneously for $k\le n$ and $1\le L\le\lfloor(1-\lambda)\log_2 n/8\rfloor$,
$$
 \frac12\sum_{u,v}|N_k(u,v)-4^{-L}V_k|
 \le \frac{C\,2^L n}{\sqrt{\log n}} .
 \tag{2}
$$
For example, when $V_k$ is at least a fixed positive fraction of $n$, the normalized total variation tends to zero on this event for $L\le(1/2-\epsilon)\log_2\log n$ with fixed $\epsilon>0$.

**Prior work and scope.** The qualitative clock and its exact tail constant are prior results. See D. Leen, [*Exact rates in Collatz synchronization*](https://doi.org/10.5281/zenodo.23268751), §§3–6, and [*Late synchronization and the geometry of Collatz families*](https://doi.org/10.5281/zenodo.23268753), the section on moving offsets. Leen uses level occupation, affine pairs and a periodic Poisson equation, among other methods. The rStation manuscript [*Conditional clocks and source couplings for Collatz synchronization*](https://rstation.ai/problems/collatz/papers/13/v1), Theorems 3 and 6, gives uniform $O(\sqrt{\log\log m/\log m})$ estimates for the conditional mean absolute clock error and relative tail error, and a stretched-exponential bound for each fixed deviation threshold. Section 5 below gives the shrinking threshold $C/\sqrt{\log m}$ with a stretched-exponential error in that setting. The argument controls the absolute Fourier overlaps for each residue orbit of the multiplier. We cite the preceding works as research manuscripts, without assuming their theorems. No convergence assumption for integer Collatz orbits enters these estimates. This manuscript has not been refereed or formally verified.

## 1. Concentration of a parity spectrum

Write $b_i(x)=T^i x\bmod 2$. For a delay $h\ge4$ and a nonzero binary mask $\eta=(\eta_0,\ldots,\eta_{L-1})$, put
$$
 F_\eta(x)=(-1)^{\sum_{i=0}^{L-1}\eta_i b_{h+i}(x)},\qquad
 r=\max\{i:\eta_i=1\},\qquad m=2^{h+r+1}.
$$
Here $1\le L\le h$. The function is periodic modulo $m$ and changes sign under translation by $m/2$. Indeed the first $h+r$ parity letters are fixed by the lower $h+r$ digits. The coefficient of the remaining digits after those steps is odd. Thus its normalized Fourier transform
$$
 \widehat F_\eta(\xi)=m^{-1}\sum_{x\bmod m} F_\eta(x)e^{-2\pi i x\xi/m}
$$
vanishes off the odd frequencies and has squared norm one.

For each integer $1\le k\le\log_2 m$,
$$
 \sum_{\|\xi/m\|\ge2^{-k}}|\widehat F_\eta(\xi)|^2
       \ll \frac{k}{\sqrt h} .
 \tag{3}
$$
Here $\|\cdot\|$ is distance to the nearest integer. For $0\le a<2^k$, equality of the complete labels of $x$ and $x+a$ by time $h$ ensures $F_\eta(x)=F_\eta(x+a)$. Apply SY (1) to the block of $2^k$ starts for $k\le h/2$. It gives $\mathbb E|F_\eta(x)-F_\eta(x+a)|^2\ll k/\sqrt h$. For $k>h/2$ this inequality follows from boundedness. By Parseval, average the spectral multiplier $|e^{2\pi i a\xi/m}-1|^2$ over these $a$. On the indicated range it averages at least one by the geometric sum bound
$$
 \left|\sum_{0\le a<2^k}e^{2\pi i a\xi/m}\right|\le (2\|\xi/m\|)^{-1}.
$$
This proves (3) uniformly in the mask length and coefficients.

## 2. Absolute overlaps on residue orbits

For two nonzero masks with the same last index $r$, consider
$$
 B(j)=\sum_{\xi\bmod m}|\widehat F_\eta(\xi)|\,
              |\widehat F_{\eta'}(3^j\xi)|,\qquad j\in\mathbb Z.
$$
Negative exponents use the inverse of three modulo $m$. We have $0\le B(j)\le1$. Take $q=2^{2h}$, a multiple of the order of three modulo $m$. We claim that for $0\le s\le\lfloor h/2\rfloor$,
$$
 \frac{2^s}{q}\sum_{\substack{j\bmod q\\2^s\mid j}} B(j)
 \ll h^{-1/2}.
 \tag{4}
$$

On the odd frequencies let $\mathcal O_s$ be the orbits of multiplication by $3^{2^s}$. For $s\ge1$ each orbit consists of all residues in one class modulo $2^{s+2}$. This follows from $v_2(3^{2^i}-1)=i+2$ for $i\ge1$, by repeated differences of squares, giving the exact order. For $s=0$ each orbit is the union of two classes modulo eight. Thus, with $D_k=\{\xi:2^{-k}\le\|\xi/m\|<2^{1-k}\}$, each orbit $O$ satisfies
$$
 |O\cap D_k|/|O|\ll 2^{-k}+2^s/m .
$$
For $F=F_\eta$ or $F_{\eta'}$ use the triangle inequality in the Euclidean space indexed by orbits, then Cauchy–Schwarz within each band and (3). This gives
$$
 \begin{aligned}
 \left(\sum_{O\in\mathcal O_s}\frac1{|O|}
                  \left(\sum_{\xi\in O}|\widehat F(\xi)|\right)^2\right)^{1/2}
 &\ll \sum_{k=1}^{\log_2 m}
       (2^{-k}+2^s/m)^{1/2}
       \left(\sum_{\xi\in D_k}|\widehat F(\xi)|^2\right)^{1/2}\\
 &\ll h^{-1/4}.
 \end{aligned}
 \tag{5}
$$
Indeed $\sum_{k\ge1}2^{-k/2}\sqrt k<\infty$ and the second part costs at most $O(h2^{-h/4})$. The left side of (4) equals
$$
 \sum_{O\in\mathcal O_s}\frac1{|O|}
       \left(\sum_{\xi\in O}|\widehat F_\eta(\xi)|\right)
       \left(\sum_{\xi\in O}|\widehat F_{\eta'}(\xi)|\right)
$$
by uniform averaging over each orbit. Equation (5) proves (4).

Let $\mathcal F_t$ be the first $t$ bits of $x$. At time $t$, order the two positions by count. Conditional on $\mathcal F_t$ they have the form $X,3^{J_t}X+c$ with $X$ uniform at all needed binary levels and $c$ fixed. The pair of masks on the $L$ letters starting at $t+h$ has signed product $Z_{t+h}$ in the original order of the branches. If exactly one mask is nonzero the conditional mean vanishes. If both are nonzero with different last indices it also vanishes by the antiperiod of the one with larger index. For equal last indices Fourier expansion gives
$$
 |\mathbb E(Z_{t+h}\mid\mathcal F_t)|\le b(G_t),\qquad
 b(j)=\max(B(j),B(-j)).
 \tag{6}
$$
The maximum accounts for the order of the branches. The translation $c$ contributes only phases of modulus one. Thus $b$ is an even $q$-periodic function bounded by one satisfying (4) with at most twice the constant. In the vanishing-mean cases take $b=0$.

## 3. Cost of the visits to different levels

We now set $h=\lfloor(1-\lambda)\log_2 n/8\rfloor$, $s_0=\lfloor h/2\rfloor$. The step type is known given $\mathcal F_t$. An active move changes $G$ by a fair sign and other steps leave it fixed. The embedded signed gaps can be taken to be a simple symmetric random walk $(U_i)_{i\ge0}$ starting at $G_0$. Indeed supply one independent sign stream for active steps and another for inactive steps, choosing the stream before the next sign is drawn. Unused active signs remain available to extend this walk even if the pair never moves again.

At gap $j=|U_i|>0$ the time $W_i$ through the next active step, or its truncation at $n$, has a tail bounded by that of
$$
 w_j+\mathcal G,\qquad w_j=2+v_2(3^j-1),
 \qquad \Pr(\mathcal G>k)=2^{-k}\quad(k=0,1,\ldots).
 \tag{7}
$$
This bound is conditional on the history at entrance. In fact if the affine offset of the higher-count position relative to $3^j$ times the lower is $c$, the step is inactive exactly when $c$ is even. Then the new offset is either $c/2$ or $(3c+1-3^j)/2$ with equal probabilities. The valuation capped at $v_2(3^j-1)$ decreases by one below the cap when positive and decreases with probability at least $1/2$ at the cap. This proves (7) also for two-adic offsets, allowing infinite valuation at zero. The cap is $1$ for odd $j$ and $2+v_2(j)$ for even $j$.

For a particular function $b$ of (6), introduce the nonnegative periodic majorant
$$
 f(j)=\left(4+\sum_{s=1}^{s_0}{\bf1}_{2^s\mid j}\right)b(j)
             +C_D\log(n+2){\bf1}_{2^{s_0}\mid j}.
$$
For $0<|j|\le n^D+n$ it dominates $w_{|j|}b(j)$, by taking $C_D$ large enough. It also dominates $\log(n+2){\bf1}_{j=0}$. It has period $q$, maximum $O_D(\log n)$ and average over a period
$$
 \bar f\ll_{\lambda,D} h^{-1/2},
 \tag{8}
$$
since (4) gives a convergent geometric sum after weighting each multiple condition by $2^{-s}$, and $2^{-s_0}\log(n+2)=O_\lambda(h^{-1/2})$.

For clarity we give the concentration bound for sampling such a function on $U$. Solve
$$
 \tfrac12(F(j+1)+F(j-1))-F(j)=f(j)-\bar f
$$
periodically. The first differences of $F$ are obtained by summing $2(f-\bar f)$ and choosing their additive constant to make their sum zero. Thus their maximum magnitude is $O(q\|f\|_\infty)$ and $F$ can be chosen with $\|F\|_\infty=O(q^2\|f\|_\infty)$. Telescoping and the bounded-difference martingale inequality give
$$
 \Pr\left\{\sum_{i=0}^{n} f(U_i)> C_{\lambda,D}\frac n{\sqrt h}\right\}
 \ll \exp\left(-\frac{c_D n}{h q^2\log^2(n+2)}\right)
 \ll_{\lambda,D} e^{-c_{\lambda,D}n^\lambda}.
 \tag{9}
$$
Here $q\le n^{(1-\lambda)/4}$, so the bounded endpoint term is absorbed. This computation does not require aperiodicity of the walk.

For each positive-gap holding interval that starts before $n$, the excess $(W_i-w_{|U_i|})_+$ has a uniformly bounded conditional exponential moment at a small constant $\kappa>0$ by (7). Give all other indices excess zero, including unvisited ones. If $b_i$ is $b(U_i)$ at the start of a visited positive-gap interval and zero otherwise, the conditional exponential moment after multiplying this excess by $b_i$ is at most $\exp(C b_i)$, by convexity for $0\le b_i\le1$. Iterating over the intervals, the probability that $\kappa$ times the sum of weighted excesses exceeds $C\sum_i b_i+n/\sqrt h$ is at most $\exp(-n/\sqrt h)$. Together with (9) this proves, except for probability $O_{\lambda,D}(e^{-c_{\lambda,D}n^\lambda})$,
$$
 \sum_{\substack{t<n\\ J_t>0}} b(G_t)
 +\log(n+2)\,\#\{t<n:J_t=0,\ A_t=1\}
 \ll_{\lambda,D} n/\sqrt h .
 \tag{10}
$$
For the second term note that every active step at zero uses a visit of the embedded walk to zero. No bound on the time spent waiting at zero has been assumed.

## 4. From delayed predictions to the clock

For a fixed pair of masks other than the two zero masks let $Z_i$ be their signed product on the words at time $i$. Use
$$
 X_t={\bf1}_{J_t>0}\big(Z_{t+h}-\mathbb E(Z_{t+h}\mid\mathcal F_t)\big).
$$
The variables are bounded by two, measurable at $t+h+L$, and have mean zero given $\mathcal F_t$. Split $t$ into its $h+L$ residue classes. Within a class the partial sums form a martingale. The maximal inequality on each class bounds, simultaneously for $k\le n$, the absolute sum of the $X_t$ for $t<k$ by $C n/\sqrt h$ except for probability
$$
 O\big((h+L)\exp(-c n/(h(h+L)))\big).
$$
Indeed require the bound $C n/((h+L)\sqrt h)$ in each class. The sum of the conditional means has the same size bound by (6) and (10).

Replacing the test $\mathbf1_{J_t>0}$ by $\mathbf1_{J_{t+h}>0}$ in the sum with $Z_{t+h}$ costs at most $h$ times the number of crossings between zero and positive gap. There are at most twice the number of departures plus one such crossings. To use (10) only through time $n$, take the delayed sums through $t<k-h$ for $k\ge h$. The cost is $O_{\lambda,D}(n/\sqrt h)$. The first $h$ indices cost $O(h)$. Hence with the stated probability bound
$$
 \max_{k\le n}\left|\sum_{\substack{i<k\\ J_i>0}} Z_i\right|
 \ll_{\lambda,D} n/\sqrt h.
 \tag{11}
$$
A union bound covers all the mask pairs and all $L\le h$ since there are only polynomially many. At each $L$ the sums in (11) are the nonconstant Walsh coefficients of the word counts. Parseval and Cauchy–Schwarz give (2), as there are $4^L-1$ such coefficients. For the two one-letter nonzero masks $Z_i=1-2A_i$. Equation (11) and the departure bound of (10) give (1). $\square$

## 5. Interior excursion consequences

Consider a pair whose initial gap is $b+1$ for a fixed nonnegative integer $b$, stopped at its first hit of gap $b$. Let $H$ count active moves up to that hit and let $\tau$ be the shortcut duration. Uniformly in the offsets and for every fixed $0<\lambda<1$,
$$
 \Pr\left\{|\tau-2m|>\frac{C_{\lambda,b}m}{\sqrt{\log m}}\ \middle|\ H=m\right\}
 \ll_{\lambda,b}e^{-c_{\lambda,b}m^\lambda}
 \tag{12}
$$
for large odd $m$. Also
$$
 \Pr(\tau>n)=\frac2{\sqrt{\pi n}}\left(1+O_b((\log n)^{-1/2})\right).
 \tag{13}
$$
The case $b=1$ is the interior excursion from gap two to gap one. For $b=0$ the starting state already has gap one. The same conclusions apply beginning immediately after a departure.

Indeed the embedded walk through this hit is a simple symmetric walk starting one above its killing boundary. The waits are almost surely finite by (7). Reflection or the ballot formula and Stirling's estimate give
$$
 \Pr(H=m)\asymp m^{-3/2}\quad(m\ \mathrm{odd}),\qquad
 \Pr(H>s)=\sqrt{2/\pi}\,s^{-1/2}(1+O(s^{-1})).
$$
Apply (1) with horizon $3m$. On its good event, $H=m$ implies $\tau\le3m$, since otherwise $V_{3m}=3m$ and $M_{3m}<m$. At $\tau$ the clock bound now gives (12), after dividing the exceptional probability by $\Pr(H=m)$. Conditional on the whole active sign sequence through the first hit, the inactive sign arrays remain fair by the construction of §3. Each wait has conditional second moment $O_b(\log^2(m+2))$ by (7). Thus $\mathbb E(\tau^2\mid H=m)\ll_b m^2\log^2(m+2)$. By Cauchy–Schwarz, $\mathbb E(|\tau/m-2|\mid H=m)\ll_b(\log m)^{-1/2}$, taking for instance $\lambda=1/2$.

To prove (13), take $e=C n/\sqrt{\log n}$ in (1) for $\lambda=1/2$. If $\tau>n$ then $H>(n-e)/2$ on the good event. If $\tau\le n$ then $2H\le n+e$ there by evaluating at $\tau$. The two simple-walk tails at $(n\pm e)/2$ and the exceptional probability prove (13).
