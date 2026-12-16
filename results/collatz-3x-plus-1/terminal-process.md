# A Bessel process for the local masses of a real Collatz correction

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, let $u_k(x)$ count odd inputs before shortcut date $k$, and put
$$
        \gamma=\log_2 3,\qquad \sigma=1-\gamma/2.
$$
At the first entrance into a fixed finite set $E$ of positive integers through $a\in E$, write
$$
     k=\text{entrance date},\quad d=u_k(x),\qquad
                   Y(x)=x3^d2^{-k}=a-B .
$$
Write $\mathcal A$ for this entrance event. Let $\nu=\nu_{E,a}$ be the measure in the $y=a-B$ coordinate defined by [All dates](all-dates.md), AD (2). The full visit measure in that coordinate is $M_a$, with mass $h(a)$, and its reflection and normalization give the probability $F_a$ of [Integer clocks](integer-clocks.md), IC. These conventions are those of [Terminal density](terminal-density.md), TD. Only nonzero measures are considered.

## 1. Results

Let $W_t$ be standard Brownian motion in three dimensions starting at the origin, with independent coordinates of variance $t$, and let
$$
                       R_t=\sqrt{2}\,|W_t|.
$$
In particular $R_1$ has density $v^2e^{-v^2/4}/(2\sqrt\pi)$ on $v>0$.

**Theorem 1.** Take $\mu=\nu$ or $M_a$, sample $Y\sim\mu/\|\mu\|$, and write $I_m(Y)$ for its half-open dyadic cell of length $2^{-m}$. On every compact time interval $[0,T_*]$,
$$
 \boxed{\displaystyle
     \left(Y,\ \left(\frac{2^{\lfloor nt\rfloor}
                         \mu(I_{\lfloor nt\rfloor}(Y))}{\sqrt n}
                  \right)_{0\le t\le T_*}\right)
       \ \Longrightarrow\
        \left(Y,\ \left(\frac{R_t}{2\sqrt\sigma}\right)_{0\le t\le T_*}
        \right),\qquad W\ \text{independent of }Y.}              \tag{1}
$$
Use the space of right-continuous paths with left limits with its usual Skorokhod $J_1$ topology. Linear interpolation at the grid times gives the same convergence in the uniform topology. Conditioning $Y$ on any fixed Borel set of positive mass preserves the assertion with its new marginal. For $\mu=F_a$ replace the limit process by $R_t/(2\sqrt\sigma\,h(a))$.

There is a uniform version. For any fixed $0<c<C<\infty$, in probability,
$$
 \max_{0\le m\le nT_*}\ \sup_{\substack{J\ni Y\\c2^{-m}\le |J|\le C2^{-m}}}
 \frac1{\sqrt n}\left|\frac{\mu(J)}{|J|}
                    -2^m\mu(I_m(Y))\right|\longrightarrow0 .      \tag{2}
$$
This includes centered intervals and changes of the dyadic origin. It compares all these intervals simultaneously across the indicated resolutions. The normalization in (2) is by $\sqrt n$ throughout, including near time zero.

Here is the corresponding assertion before passing to the real measure. Take $x$ uniform in the integer octave $[2^N,2^{N+1})$, and let
$$
 P_h=\lfloor 2^{h-N}x\rfloor,\qquad
 w^h_\ell(P_h)=\Pr(\mathcal A,\ (k,d)=\ell\mid P_h),\qquad
 G=\frac{2\sigma^{3/2}}{\gamma\sqrt N}(k-N/\sigma).
$$
The denominator in each mass counts **all** completions of the prefix. Define
$$
  p=\frac1{\sigma\ln2}\int\frac{\nu(dy)}y>0,\qquad
               \lambda(dy)=\frac{\nu(dy)}{\sigma p\ln2\,y}.
$$
By AD (20), $p$ is the natural entrance density. Write $Z$ for a standard one-dimensional normal with density $\varphi$.

**Theorem 2.** Let $n\to\infty,\ n=o(N)$ and set $\theta=\sqrt{n/N}$. On conditioning the sampled start on $\mathcal A$, with its **own** pair $\ell=(k,d)$,
$$
 \boxed{\displaystyle
   \left(Y(x),G,\ \left(\frac{w^{\lfloor nt\rfloor}_\ell
                (P_{\lfloor nt\rfloor})}{\theta}\right)_{0\le t\le T_*}\right)
             \ \Longrightarrow\
           (Y_*,Z,(\varphi(Z)R_t)_{0\le t\le T_*}),}             \tag{3}
$$
where $Y_*\sim\lambda$, and $Y_*,Z,W$ are independent. The path conventions are those in (1). Thus the whole resolution curve of the sampled pair has a common random multiplier depending on its date. The unnormalized pair mass tends to zero at the scales in (3).

**Inputs and status.** We build on the single-resolution results in [Short prefixes](short-prefix.md), SH §§1–3,7–8, and TD §§1–4. Further inputs are [Joint projection](joint-projection.md), JP, [Integer flow](integer-flow.md), IF, the stopped comparison in [List error](list-error.md), LE (5), and [Integer Arratia](integer-arratia.md), IA §§3–4. We give the changes needed to compare several nested prefixes, derive the Brownian law of the preimage lengths and prove tightness. One terminal mark suffices, so joint independence of marks on different surviving classes is not needed. The ingredients from companion research manuscripts have no external review or formal verification here. This result leaves the value of the success density for $E=\{1\}$ open.

## 2. A simultaneous comparison at finitely many resolutions

We first prove (3) at fixed times
$$
                  0<t_1<\cdots<t_J,\qquad
       h_i=\lfloor nt_i\rfloor,\quad P_i=P_{h_i}.
$$
In §§2–4 a subscript $i$ on a prefix denotes this list of times. Put $h_0=0,\ P_0=1$. Larger $i$ means more visible bits and an **earlier** comparison date. The prefixes are nested, $P_{i-1}=\lfloor P_i/2^{h_i-h_{i-1}}\rfloor$. We average over their original law before conditioning on the terminal mark.

### 2.1. Scalar replacement in common output windows

Use the disjoint windows $G\in g+\theta I,\ I=[-1/2,1/2),\ g=j\theta,\ j\in\mathbb Z$, first with $|g|\le A$ for a fixed $A$. Fix $L>0$ and write
$$
 \begin{gathered}
 z_g=\sqrt N\,g/(2\sqrt\sigma),\quad
 B_i=h_i^{3/4},\quad
 S_i=\left\lfloor(N-h_i+\gamma z_g-B_i)/\sigma\right\rfloor,
 \quad \alpha_i=S_i/2+z_g,\\
 \xi_i(u)=2\sqrt\sigma(u-\alpha_i)/\sqrt n,\qquad
 \mathcal I_i=\{u\in\mathbb Z:|\xi_i(u)|\le L\},\\
 D_i(u)=2^{N-h_i-S_i}3^u,\qquad
              \log_2 D_i(u)=B_i+\gamma(u-\alpha_i)+O(1).        \tag{4}
 \end{gathered}
$$
At prefix $P_i$ draw $u\sim{\rm Bin}(S_i,1/2)$, keeping just $u\in\mathcal I_i$, and take a uniform integer in
$$
                          D_i(u)[P_i,P_i+1).
$$
Continue this trajectory from date $S_i$ and count $u$. Keep the pair of first-entrance clocks through $a$, including the spent date and count, only in the indicated output window. Call the resulting subprobability masses $v^i_\ell(P_i)$, and write $w^i_\ell=w^{h_i}_\ell$ in this argument. The initial binomial mass $m_i=\Pr(u\in\mathcal I_i)$ satisfies, uniformly over the selected windows,
$$
    m_i/\theta=2L\varphi(g)+o(1),\qquad
        \mathcal L(\xi_i(u)\mid u\in\mathcal I_i)
                    \ \Longrightarrow\ {\rm Uniform}[-L,L].    \tag{5}
$$
This is the binomial point estimate at a standardized distance $g+o(1)$. The count interval contains $L\sqrt{n/\sigma}+O(1)$ integers.

For each window and prefix separately we have
$$
                  \sum_{\ell\ {\rm in\ window}}
                     (v^i_\ell-w^i_\ell)_+=o(\theta).           \tag{6}
$$
Indeed SH §2 applies with $h=h_i$, as all window widths in units $\sqrt{h_i/N}$ and all input half-widths in units $\sqrt{h_i}$ are bounded constants here. Its intermediate comparison length $B_i/8$ is still admissible and the minimum condition there is automatic on entry. More explicitly the sum of the local projection errors is bounded by a constant times $B_i^{1-D}/\sqrt N$ for any fixed $D>2$, by SH (14)–(16). The omitted bad histories in the final comparison have mass $O(\theta e^{-cB_i})$ by the binomial bridge. This is why no relation such as $n\gg \log N$ is needed.

The same comparison holds with the true masses weighted by any continuous $0\le\psi(Y(x))\le1$ and the model weighted by the same test of the terminal coordinate computed from its starting integer at $S_i$, up to a total additional $o(1)$ over the chosen windows. This is SH §8.1. On histories retained in its one-sided comparison all positions before the delayed observation are above $2^{h_i}$. The total contribution of their logarithmic corrections is $O(2^{-c h_i})$ by AD §8 on the simple path to first entry. One can therefore use the coordinate from the delayed observation for either law. The total available mass of the models over the windows is $O_{A,L}(1)$, so uniform continuity pays $o(1)$. We will need this weighted version only at $i=J$.


### 2.2. The coupled experiment

For each $i$ take a fixed number $b_i\ge0$ of independent samples of the $i$-th model at the given prefixes, conditioning each initial count to lie in its input window. Require $b_J\ge1$, and distinguish one sample at $J$ as the tag. Average over the nested prefixes. We claim that the limiting law needed for the event of one common retained pair in the output window is as follows.

* At time $-t_i$, insert $b_i$ particles at independent uniform locations in $[-L,L]$. Between insertions run standard coalescing Brownian motions on the line, independently up to meeting and together thereafter. Stop at time zero.
* The probability of a common retained pair in the window, weighted by $\psi$ on the tag, converges to
$$
     p\lambda(\psi)\,\Pr\{\text{one Brownian endpoint in } I
                              \text{ shared by all particles}\}. \tag{7}
$$
In particular the event concerns exact equality of the two integer clocks, including the odd count. The inserted points and the Brownian increments are independent. Convergence is uniform in $|g|\le A$. The same assertion applies to a single count level with just one sample, using it as the tag.

We prove the claim in detail. In going from a finer prefix to a coarser one we use all the unused intervening high bits. At no point do we condition the final Brownian positions to be in the window when applying a path comparison.

### 2.3. Replacing the positions at an insertion

Before insertion at $S_i$, the existing group, if present, is represented with absolute counts $a_j$ by
$$
         3^{a_j-a_*}X_{\rm old}+c_j,\qquad
  a_*=\min_j a_j,\qquad
                  X_{\rm old}\ {\rm uniform\ in}\ D_i(a_*)[P_i,P_i+1).
                                                                    \tag{8}
$$
The relative state of these particles is independent of the remaining prefixes through $P_i$. We will justify this inductively by the fresh sampling at the end of §2.4. With probability $1-o(1)$ all counts at this date are within $O(n^{3/5})$ of $\alpha_i$, and the offsets have $\log_2(2+|c_j|)\ll n^{3/5}$. The new samples are separate groups as in (8) with one member and zero offset. Conditional on the prefixes and counts, all group references are independent. The first insertion has only these single-member groups.

Let $a_0$ be the minimum over **all** groups and $X$ the reference of a group attaining it, using a fixed rule on ties. Given $P_{i-1}$ and the histories already retained, average the intervening digits in $P_i$. The resulting law of $X$ is within $O(1/D_i(a_0))$ in total variation of the uniform integer law on
$$
          2^{h_i-h_{i-1}}D_i(a_0)[P_{i-1},P_{i-1}+1).            \tag{9}
$$
The consecutive subintervals have cardinalities within one of a common length, and $X$ determines $P_i$ by their disjointness. Here and below integer laws on real intervals are restricted to their integer points.

Replace all positions at this date by $3^{a_j-a_0}X$, preserving the counts. For a group with reference count $a_*$ different from the selected group write $X_{\rm old}=3^{a_*-a_0}X+v$. Then $|v|\le D_i(a_*)$ and each integer $v$ has conditional probability at most $2/D_i(a_*)$ given $X$ and the retained data. The displacement for its member $j$ is $3^{a_j-a_*}v+c_j$. In the selected group use $v=0$ with certainty. Thus every displacement has logarithmic size $O(n^{3/4})$.

Choose a small fixed $\delta_0>0$ with $4\delta_0<\min_i(t_i-t_{i-1})$, putting $t_0=0$. For every fixed $v$ the disagreement of the two labels for member $j$ after $\lfloor\delta_0 n\rfloor$ steps depends only on that many low digits of $X$. The length in (9) has log size $(t_i-t_{i-1})n+O(n^{3/4})$, and the multiplier is odd. Under the unrestricted reference law this disagreement has probability $O(n^{-1/8})$ by JP (3). Multiply by $2/D_i(a_*)$ and sum over the possible $v$ for each unselected group reference, without conditioning the unrestricted test on $v$. This costs only a constant. It is important to use the atom bound for the group reference, since its other members may lie in sparse progressions. A finite union bound proves agreement for all members at this delay with probability $1-o(1)$. The delay ends before the next insertion. Through that delay all the positions in both descriptions are exponentially large by halving and (4). One can read the subsequent clocks on agreement, and use AD §8 to change the tagged terminal coordinate at cost $o(1)$ on entry.

### 2.4. Retaining the coarser prefix

Suppose first $i>1$. Starting with (9), let $l=S_{i-1}-S_i$. Run the relative counts and offsets for $l$ steps with fair shared digits as in IF §1. At the end sample the new minimum reference as in (8) at index $i-1$, conditional on $P_{i-1}$. We compare the relative state at the end and the full observation beginning a further $f=\lfloor B_{i-1}/8\rfloor$ steps later. This costs $o(1)$ in total variation uniformly on the good initial states and coarser prefixes.

Here are the parameters verifying that the proof of IF (1) applies. At elapsed date $v\in[0,l]$ with minimum count $a(v)$, the reference interval has length
$$
          D(v)=2^{N-h_{i-1}-S_i-v}3^{a(v)}
$$
and left endpoint $P_{i-1}D(v)$. Put
$$
       H(v)=N-h_{i-1}-S_i+\gamma a_0-\sigma v .
$$
We have $H(l)=B_{i-1}+O(n^{3/5})$, $H(v)=H(l)+\sigma(l-v)$. Under the fair law (IF (2)) the exceptional probability is $o(1)$ for the simultaneous bounds
$$
 \begin{split}
   \log_2 D(v)&=H(v)+O(n^{3/5}),\\
   \max_j|a_j(v)-\alpha_i-v/2|&=O(n^{3/5}),\qquad
                       \max_j\log_2(2+|c_j(v)|)=O(n^{3/5}).
 \end{split}
$$
They follow from the marginal sign bound and JP (2) on the additive corrections in the affine formulas. In particular at the next insertion the count bounds are centered at $\alpha_{i-1}$.

Use the cuts of IF §2.2 with $H(v)$ and remaining duration $l-v$, with the final step of length at most $\rho H(l)$ for small fixed $\rho$. At a new cut $v'$ compare for a further $\min(l-v',\lfloor H(v')/4\rfloor)$ steps, using $f$ at the last cut. These comparison durations are $\gg_\rho n^{3/4}$, and the preceding piece has length at most $O(\rho)$ times its comparison duration as in IF (3). Given the low bits of this piece, the new reference is in a class modulo $3^{a(v')-a(v)}$ in the next interval, up to a translation of size $2^{O(n^{3/5})}$ on the good histories. The left endpoint multiplies by the very same slope as the length. Hence translation and residue rounding cost exponentially little uniformly in $P_{i-1}$. JP (1) removes that class in the joint observation since the comparison interval has length at least $2^{2D}$ for comparison duration $D$, the logarithmic offsets and exponents are $O(n^{3/5})$, and $\rho$ can be taken small enough. Its polynomial error sums to $o(1)$ over $O(\log n)$ cuts. As in IF §2.4 these are successive comparisons with a fair relative history up to one cut and a real continuation thereafter. They require no conditional law for each intermediate count of the actual path. The final comparison preserves the relative state at $S_{i-1}$, while the old absolute positions are used only after the delay.

For clarity, this motion of the observation past a delay preserves first entry and the tagged test at cost $o(1)$. In the comparison starting from (9), average also over $P_{i-1}$ for this marginal estimate. The common reference becomes uniform up to exponentially small error on the octave of log size $h_i+\log_2 D_i(a_0)$. Other initial positions are in odd progressions of moduli $3^{O(n^{3/5})}$. Thus AD §4.4 shows that the first minimum of any member from the insertion date occurs at time
$$
          (h_i+\log_2 D_i(a_j))/\sigma+O_{\mathbb P}(\sqrt n).
$$
This is later than $l+f$ by order $n$ in probability. A visit to any fixed bounded set by $l+f$ would force the first minimum within a further bounded number of steps, taking the maximum over that set. Hence the least position up to $l+f$ tends to infinity in probability. The same conclusion through the new delay in the resampled experiment holds by halving from the new interval. On entry we may read the tagged coordinate from the delayed state by AD §8. These marginal error bounds are used after averaging, with all other tests bounded. The other samples to be inserted depend only on the coarser prefixes and independent choices. They may be included before comparing the delayed observations. In the new experiment the relative process so far is independent of the coarser prefixes, as required for (8). This proves the inductive comparison.


### 2.5. The last segment and coalescence

At $i=1$ the reference in (9) is an octave of log size $H=h_1+\log_2 D_1(a_0)\sim nt_1$. The exponents are $O(n^{3/5})$ on the good states. One may take the count deviations to be at most $n^{11/20}$ times a fixed constant throughout at cost $o(1)$ by the same maximal sign bounds, so the literal size threshold $H^{3/5}$ of IF is met. Use IF (1) up to $l=\lfloor H/\sigma-H^{3/4}\rfloor$ with its delay $\lfloor(H-\sigma l)/4\rfloor$. AD §4.4 and the bounded-set argument of §2.4 again exclude any earlier entry up to $o(1)$, the margin now being of order $H^{3/4}$. At this last fair cut the fresh integer in the common reference interval yields, on each member separately, an odd progression of log modulus $O(n^{3/5})$ in an octave of log size $\asymp n^{3/4}$, up to a negligible translation. By AD §4.4, exactly as in IA (8)–(10) and SH §8.1, the conditional mean of the tagged entrance indicator times $\psi(Y)$ is
$p\lambda(\psi)+o(1)$ uniformly on the good histories. The residual first-minimum time is its log size divided by $\sigma$ up to $O_{\mathbb P}(n^{3/8})$. The first entry into $E$, whenever it occurs, differs from that time by at most a constant depending on $E$. Indeed the earlier of the two events leaves one of finitely many bounded states with a determined future.

At the last cut write $a_j(l)$ for the absolute counts and $S_1+l$ for the date. For every retained branch the actual normalized output coordinate in the window is consequently
$$
       \frac{G_j-g}{\theta}
          =\frac{2\sqrt\sigma}{\sqrt n}
                    (a_j(l)-(S_1+l)/2-z_g)+o_{\mathbb P}(1).    \tag{10}
$$
To see the centering, the log size in that branch at the cut is $N-S_1-l+\gamma a_j(l)$. Add $S_1+l$ to its quotient by $\sigma$, then use the definition of $G$. The same computation works for the first minimum before conditioning on entry. No future time estimate on a rare conditioned event is required.

Each segment's length in units $n/\sigma$ tends to $t_i-t_{i-1}$, including the last one. On its fair relative history, increments of
$$
           \frac{2\sqrt\sigma}{\sqrt n}
                    (\text{count}-\text{date}/2-z_g)
$$
therefore give Brownian motions of variance rate one, independent until meetings and then coalescing, in the following precise sense. Start with distinct limiting normalized counts. The stopped comparison LE (5) up to the first tie is uniform in the offsets and polynomially bounded gaps. Delete one of the tied representatives at that tie and continue with unused bits. The independent Brownian comparison stopped at contact has almost surely continuous first-meeting maps, without simultaneous or endpoint ties. Iterate for the fixed number of representatives as in IA §3. There is no macroscopic delay from a count tie to equality of position. For pairs within one segment the initial offsets after §2.3 are zero. At a tie the linear terms cancel, and the difference is bounded by the sum of the two additive corrections. By JP (2) and a union bound the chance of any such difference exceeding $2^{n^{1/4}}$ is exponentially small in $n^{1/4}$. At a first tie with a smaller difference and at least $n^{3/4}$ steps remaining, JP (3) conditional on the past gives $O(n^{-1/4})$ for failure of full agreement by the cut. Ties closer to the end have probability $o(1)$ by convergence of the stopped times. This proves simultaneous convergence of the normalized counts and the **equality partition** of finite labels at each cut. Previously merged representatives stay merged under the replacements.

At each insertion the newly sampled points have a continuous independent limiting law by (5), so they do not land on existing representatives. The surviving distinct representatives have distinct limiting coordinates almost surely. The stopped comparison can be applied conditionally at every stage, first on compact separated configurations and then by exhaustion, as in SH §3.2. At the terminal cut, different limiting classes have different coordinates. By (10) two such classes cannot have the same retained clocks except with probability $o(1)$. Within a common finite class the entry mark and both clocks agree. Each output coordinate has a continuous marginal, so the boundary of $I$ causes no error. The single tagged expectation above now proves (7). For uniformity, any sequence of windows has a subsequence with $g$ convergent, and the same argument applies on that subsequence.

## 3. The Brownian integral

For the coalescing system in (7) write $b_i=k_i+{\bf1}_{i=J}$ with integers $k_i\ge0$ and let $b_*=\sum_i b_i$. Given starting locations $\mathbf x$ at these insertion dates, let $P(\mathbf x)$ be the probability of one common endpoint in $I$. We prove
$$
        \int_{\mathbb R^{b_*}}P(\mathbf x)\,d\mathbf x
                                =\mathbb E\prod_i R_{t_i}^{k_i}. \tag{11}
$$
The tag is at the largest $t_i$, which matters for this identity.

### 3.1. The length of a preimage

For an interval of duration $s>0$ realize the coalescing endpoint map $F_s$ first on the rational starting points using the consistent finite-dimensional systems. It is nondecreasing by order preservation. The right-continuous extension has the correct law at every fixed finite list of real starting points, since rational upper and lower approximations coalesce by time $s$ with probability tending to one. The one-point laws at the integers also imply $F_s(x)\to\pm\infty$ as $x\to\pm\infty$ almost surely by the Gaussian tail. Use independent maps on successive time intervals. Composing them at possibly random input locations from the earlier maps has the required finite-dimensional laws by conditioning. This constructs all the maps needed for (11).

For a fixed interval of length $v>0$, the length $L_s$ of its preimage under $F_s$ has the law of Brownian motion of variance rate two started from $v$ and absorbed at zero, denoted by $D_s^v$. Indeed the preimage is an interval up to its endpoints. For any $w\ge0$, by integration over a left endpoint $x$,
$$
 \begin{split}
      \mathbb E(L_s-w)_+
        &=\int_\mathbb R\Pr\{F_s(x),F_s(x+w)
                                \text{ both in the interval}\}\,dx\\
        &=\mathbb E(v-D_s^w)_+
         =\mathbb E(D_s^v-w)_+ .
 \end{split}                                                     \tag{12}
$$
The second equality follows from translation invariance and the law of the difference of two particles. For the last use the symmetric killed transition density
$$
       p_s^+(x,y)=(4\pi s)^{-1/2}
             (e^{-(y-x)^2/(4s)}-e^{-(y+x)^2/(4s)}),\quad x,y>0 .
$$
Both expressions are $(v-w)_++\int_0^s p_u^+(w,v)\,du$ by the positive-part formula for a stopped Brownian motion and the occupation density formula, or by integration of the heat equation. The formula at $w=0$ uses $\mathbb E D_s^v=v$. The transforms in (12) determine the distribution. Taking successive preimages of the same interval backwards from time zero now gives exactly the finite-dimensional law of $D^v$ by independence of the maps on successive time slices, since the conditional law depends only on the current length. At length zero the set is empty or a singleton up to its endpoints. The preimage of any fixed singleton under the next independent map has zero length almost surely by Fubini and the continuous one-point Gaussian law.

### 3.2. Bias by the length at the earliest insertion

For $v>0$, the integral over the starting points of the probability that **all** endpoints belong to $[0,v)$, allowing several distinct endpoints, equals
$\mathbb E\prod_i(D_{t_i}^v)^{b_i}$ by conditioning on these maps. Divide by $v$. On the starting-point side use the tagged starting location as the translation variable, keeping all relative locations fixed. Its integrated contribution after division is the expectation of $(1-\mathrm{range}/v)_+$, with range the span of the endpoints from those relative positions. For $v\downarrow0$ this converges to the probability that all endpoints agree. The integrand is dominated for $v\le1$ by its integrable version at $v=1$, by the finite Gaussian moments on the other side. The limiting integral is the left side of (11), since a common endpoint is translated over an interval of length one.

On the length side the extra factor $D_{t_J}^v/v$ changes the transition densities on $(0,\infty)$ to
$$
                           (y/x)\,p_s^+(x,y).
$$
Indeed the factors telescope and absorption contributes zero. These are the transition densities of the norm of a three-dimensional Brownian motion of coordinate variance rate two starting at distance $x$ from zero. This follows by integrating its Gaussian density over spheres. The law at the finitely many times therefore converges to the law of $(R_{t_i})_i$ as $v\downarrow0$, with convergence of all polynomial moments by the common Gaussian construction. This proves (11). In probabilistic terms, the sampled label selects a preimage in proportion to its length at the earliest sampling time.


## 4. Finite-dimensional limits

### 4.1. Recovering the true masses

First use a single sample at each fixed level $i$ separately. By (5) and (7), the sum of its modeled masses in the central windows, in expectation over its prefix, tends to
$$
 p \int_{-A}^{A}\varphi(g)\,dg
                 \int_{-L}^{L}\Pr\{x+\sqrt{t_i}Z\in I\}\,dx .
$$
The inner integral tends to one by translation. The corresponding true total, over all pairs, tends to $p$. Taking the model mass to be zero outside the selected windows, (6) and summation over the windows imply
$$
        \mathbb E\sum_\ell |w^i_\ell-v^i_\ell|\longrightarrow 0   \tag{13}
$$
in the successive limits $N,n\to\infty,\ n=o(N)$, then $L\to\infty$, then $A\to\infty$. The same holds for the masses weighted by $\psi$ at the tagged level, with $p$ replaced by $p\lambda(\psi)$ in the argument.

Take a bounded continuous function $F$ of $G$, and coordinate tests $f_i(x)=\exp(-s_i x)$, $s_i\ge0$. The unnormalized expectation in (3), weighted by $\psi$, is
$$
     \mathbb E\sum_\ell w^{J,\psi}_\ell F(G_\ell)
                                 \prod_i f_i(w^i_\ell/\theta),
                                                                  \tag{14}
$$
where $G_\ell$ is determined by the pair. One may replace every $w$ by $v$ at cost tending to zero in (13). Replace the arguments first, keeping the true tag. For the $i$-th change, $w^{J,\psi}_\ell\le w^J_\ell$ and
$\mathbb E(w^J_\ell\mid P_i)=w^i_\ell$ by nesting. The change is bounded by a constant times the discrepancy in (13), using
$$
          u\,|f_i(u/\theta)-f_i(v/\theta)|
          \le(\|f_i\|_\infty+\operatorname{Lip}(x f_i(x)))|u-v|
          \qquad(u,v\ge0).
$$
Finally replace the tagged weights by the weighted estimate. This order of replacement avoids any factor growing with $L$.

### 4.2. Identifying the modeled law

For fixed $A,L$ all modeled arguments $v^i_\ell/\theta$ are bounded by (5). Thus it suffices first to use monomials $x^{k_i}$ there. We replace $G_\ell$ in $F$ by $g$ at a vanishing error on the compact band. At a given window, the modeled expression without $F$ equals
$$
       \theta\prod_i(m_i/\theta)^{b_i}
       \Pr\{\text{all samples have the same retained pair
            in this window}\ \text{weighted by }\psi\}.
$$
Here the probability means the expectation of the event indicator times the tagged weight. Formula (7), (5) and the Riemann sum over the windows yield
$$
     p\lambda(\psi)\int_{-A}^{A} F(g)\varphi(g)^{b_*}\,dg
                    \int_{[-L,L]^{b_*}}P(\mathbf x)\,d\mathbf x. \tag{15}
$$
The powers of $2L$ cancel the uniform starting densities in (7). This proves weak convergence of the bounded modeled statistics at fixed cutoffs by polynomial approximation.

To let $L\to\infty$, first take $F\ge0$. The positive measures in the mass coordinates described by (15) have, at every multi-index, moments converging by (11) to
$$
     p\lambda(\psi)\int_{-A}^{A} F(g)\varphi(g)\,
                            \mathbb E\prod_i(\varphi(g)R_{t_i})^{k_i}\,dg .
$$
The first moments ensure tightness, the higher moments give uniform integrability of each monomial, and these limiting moments determine the measure by exponential integrability of the finitely many Gaussian norms. Hence convergence holds also for the product of the $f_i$. General bounded continuous $F$ follows by taking differences. Let $A\to\infty$, use (13)–(14), and divide by the entrance probability tending to $p>0$. These tests determine the joint law. This proves the finite-dimensional part of (3), including the joint coordinates $Y(x),G$.

### 4.3. The real measure at several resolutions

Use a fixed positive integer $n$ first and the finitely many $h_i=\lfloor nt_i\rfloor$. Let $U$ be uniform on $[1,2)$, independent of $Y_*$ and $Z$. Put
$$
 \begin{split}
   J_m^*&=(Y_*/U)\,2^{-m}
          [\lfloor2^mU\rfloor,\lfloor2^mU\rfloor+1),\\
                   D_m^*&=\nu(J_m^*)/|J_m^*| .
 \end{split}
$$
By the fixed-prefix calculation SH (28), (31), the joint law under $\mathcal A$ as $N\to\infty$ at this fixed $n$ is
$$
 \left(Y(x),G,(w^i_\ell/\theta)_i\right)
       \ \Longrightarrow\
       \left(Y_*,Z,(2\sqrt\sigma\,\varphi(Z)D_{h_i}^*/\sqrt n)_i\right).
                                                                  \tag{16}
$$
To check the joint use of that calculation, condition on the finest prefix. All coarser prefixes are then fixed. On a compact central band the formula for each mass in SH (31) has the same phase $s=k-\gamma d-N$, the same Gaussian variable, and its own interval $2^{-s-h_i}[P_i,P_i+1)$. Each interval density is continuous in $s$ by atomlessness. Thus the phase averaging of SH §7.1 applies to the whole vector. Averaging the finest prefix, whose retained weights tend to uniform on its finite range, gives a single common $U$ as displayed.

For each sequence $n\to\infty$ choose $N\ge n^2$ sufficiently large to approximate (16) within $1/n$ in a metric of weak convergence at that $n$. Apply the finite-dimensional part of (3) on this diagonal, then divide by $2\sqrt\sigma\,\varphi(Z)$, which is strictly positive. This proves joint convergence of $(Y_*,(D_{h_i}^*/\sqrt n)_i)$ to $(Y_*,(R_{t_i}/(2\sqrt\sigma))_i)$ with independence. TD (14) replaces these intervals at the finitely many positive times by any intervals containing the point of comparable lengths. The law $\lambda$ and $\nu/\|\nu\|$ have bounded density ratios in both directions. The joint convergence with the fixed first marginal persists under any fixed integrable weighting of it, first for bounded continuous weights and then by $L^1$ approximation. This proves the finite-dimensional assertion in (1) for $\nu$.

For $M_a$ use TD (7) for $E=\{a\}$. The countably many nonzero components $\rho=w(y\mapsto wy)_*\nu$ are mutually singular. On a sampled component the density in a cell equals that of the original measure in the rescaled cell, for the contribution of that component. The other components have negligible normalized contribution at each fixed positive time. Indeed differentiation gives
$(M_a-\rho)([Y-r,Y+r])/\rho([Y-r,Y+r])\to0$ for $\rho$-almost every $Y$, and the normalized density of the centered comparison interval of comparable length is tight by the result for $\nu$. This holds jointly for any finite list of times. Truncation in total mass gives the assertion for $M_a$, and reflection and division by $h(a)$ give the one for $F_a$. At time zero any fixed initial cell contributes $o(1)$ after normalization. In (3) at time zero the true unscaled mass multiplied by $\sqrt N$ is tight by SH (28) with no extra visible digits, so division by $\sqrt n$ gives the same conclusion.


## 5. Tightness from reciprocal densities

We give the argument for both processes. Denote a positive sampled mass process in (1) or (3), with its indicated normalization, by $U_n(t)$ and put $V_n(t)=1/U_n(t)$. The process $V_n$ is a nonnegative supermartingale on its discrete grid. For (1), conditional on the current occupied cell, the next cell is sampled with probabilities proportional to the two child masses. The mean reciprocal density, divided by its current value, is half the number of positive children. The same argument works for (3) in the filtration containing the sampled label from the start and the successively revealed prefixes. Indeed on the retained law, given that label and current prefix, the two probabilities are $w^{h+1}_\ell/(2w^h_\ell)$ for the respective prefixes. All reciprocals are finite almost surely under the sampled laws. This argument does not require the terminal coordinate itself to be in the filtration.

The finite-dimensional limits on $[a_*,T_*]$, $a_*>0$, are
$$
                     V(t)=1/(A|W_t|),
$$
where $A$ is a strictly positive bounded constant or a strictly positive bounded random variable independent of $W$. This process has continuous finite strictly positive paths there, since three-dimensional Brownian motion does not hit a fixed point at positive times. For example, optional stopping of $1/|x+W_t|$ between concentric spheres bounds the chance of ever hitting radius $r<|x|$ by $r/|x|$.

Consider a deterministic mesh interval $[s,t]$ of duration at most $h$. Write $V_s,V_t$ temporarily for the discrete process there. Fix $K>0,\ 0<\delta<K/2$ and $A_s=\{V_s\le K\}$. Let $U$ and $D$ be the events within $A_s$ of an upward and a downward excursion respectively by at least $\delta$ from $V_s$ during this interval. Optional stopping at the first such excursion, with the endpoint used in its absence, gives
$$
 \begin{split}
  (\delta/2)\Pr(U)
       &\le \mathbb E\big[{\bf1}_{A_s}
                    (V_s-\min(V_t,V_s+\delta/2))\big],\\
  (\delta/2)\Pr(D)
       &\le \mathbb E\big[{\bf1}_{A_s}(V_s-\delta/2-V_t)_+\big].
 \end{split}                                                     \tag{17}
$$
For the first line, if $\tau$ is the upward stopping time,
$\delta\Pr(U)\le\mathbb E[{\bf1}_{A_s}(V_s-V_t)]
                         +\mathbb E[{\bf1}_U(V_t-V_s)]$.
Bound the latter term by $\delta\Pr(U)/2+\mathbb E[{\bf1}_{A_s}(V_t-V_s-\delta/2)_+]$. For the second line use $\mathbb E(V_t\mid\mathcal F_\tau)\le V_\tau$ at the first downward excursion and convexity of the positive part. In particular all tests on the right of (17) are bounded. This also controls a short upward spike followed by a return before the mesh endpoint.

For a fixed mesh pass to the finite-dimensional limit in (17), since $V(s)$ has no atom at $K$. Each resulting right side is $O_{K,\delta}(e^{-c_{K,\delta}/h})$. To verify this, conditional on $A,W_s$ write $r=|W_s|$ and $u=t-s$. On $A_s$, $r\ge1/(K\sup A)>0$ using any fixed upper bound on $A$. The density from §3.2 at variance rate one gives
$$
  \mathbb E(V(s)-V(t)\mid A,W_s)
            = V(s)\operatorname{erfc}(r/\sqrt{2u}).
$$
The probability that $|V(t)-V(s)|>\delta/2$ is exponentially small uniformly there, since the Gaussian displacement must exceed a fixed positive multiple of $r$. For the upper tail expectation needed in the first line of (17), on $|W_t|\ge r/2$ the variable is at most $2K$. In the ball $|W_t|<r/2$ bound its expectation by
$$
       C K r\,u^{-3/2}e^{-r^2/(8u)}
                           \int_{|x|<r/2}|x|^{-1}\,dx ,
$$
also exponentially small uniformly in $r$ above the fixed lower bound. This proves the estimates.

A mesh of $O(1/h)$ intervals now controls all excursions, first as $n\to\infty$, then as $h\downarrow0$. The remaining probability of some mesh value exceeding $K$ has upper limit at most $\Pr(\sup_{[a_*,T_*]}V\ge K)$, which tends to zero as $K\to\infty$. This gives tightness with continuous limits on $[a_*,T_*]$, hence the same for $U_n$ there by inversion. At the origin stop at the first $U_n\ge\epsilon$ by time $a_*$. Conditionally at that stop, the chance of $U_n(a_*)\ge\epsilon/2$ is at least $1/2$ by the supermartingale inequality for $V_n$. Thus
$$
     \Pr\{\sup_{[0,a_*]} U_n\ge\epsilon\}
                        \le2\Pr\{U_n(a_*)\ge\epsilon/2\}.
$$
The upper limit tends to zero with $a_*$ by the finite-dimensional limit. This proves both process assertions, jointly with the terminal coordinates by marginal tightness and the joint finite-dimensional results. The vanishing maximal jump also gives the interpolation assertions. For (1), convergence under fixed restrictions follows by approximation on the fixed marginal of $Y$.

## 6. Changing all the cells simultaneously

For each fixed length multiplier $d_*>0$ and origin $a_0$, use the nested partitions with endpoints $a_0+d_*2^{-m}\mathbb Z$. The tightness proof is unchanged and the finite-dimensional limits agree jointly with (1), with the **same** path, by the simultaneous fixed-scale comparison TD (14) and §4.3. Consequently for any finite collection of such grids the maximum difference from the normalized dyadic densities over all $m\le nT_*$ tends to zero in probability. Indeed their joint laws are tight with continuous limits, and the limits agree at all rational times almost surely.

We give the covering detail needed to use only a finite collection. Fix a small $0<\epsilon<c/20$ and measure lengths temporarily in units $2^{-m}$. Take a finite $\epsilon$-net of lengths in $[\epsilon,2C+1]$, for instance the integer multiples of $\epsilon$ up to the first one exceeding $2C$. For each such length $d_*$ use origins $j d_*/M_0,\ 0\le j<M_0$, where $M_0$ is a fixed odd integer so large that $d_*/M_0<\epsilon/4$. At **every** level $m$, the combined possible left endpoints in these units form a grid of step $d_*/M_0$, since multiplication by $2^m$ permutes residues modulo $M_0$.

For $J=[l,r]\ni Y$ with length $s\in[c,C]$ in these units, one such cell containing $Y$ covers $J$ and has length at most $s+3\epsilon$, using a net length in $[s+\epsilon,s+2\epsilon]$ and a left endpoint just below $l$. Also choose a length $d_*\in[s-3\epsilon,s-2\epsilon]$ and a left endpoint just below
$\min(\max(l+\epsilon,Y-d_*+\epsilon),Y)$, within $\epsilon/4$. The resulting cell contains $Y$, starts at or to the right of $l-\epsilon/4$, and ends no later than $r+\epsilon$. A protrusion on the left is possible only with $Y$ within $\epsilon/4$ of $l$, and a protrusion on the right only with $Y$ within $\epsilon$ of $r$. Thus the part of that cell outside $J$ is covered by $[Y-2\epsilon,Y+2\epsilon]$, itself covered by a grid cell containing $Y$ of length at most $7\epsilon$. Endpoints cost no mass by atomlessness.

Apply the joint grid comparison to the covering cell, the shorter cell and the possible protrusion. After division by $s\sqrt n$ in the original density units the maximum error is bounded by $O_c(\epsilon)\sup_{[0,T_*]} U_n+o_{\mathbb P}(1)$ at fixed $\epsilon$. Let $\epsilon\downarrow0$ and use tightness of the supremum. Suprema are measurable using continuity of interval masses and endpoint approximation. This proves (2). $\square$

In particular at distinct positive resolutions the limiting densities are correlated. For example, for $0<s<t$ the conditional law of the limiting norm at $t$, given its value at $s$, is obtained by adding an independent isotropic Gaussian vector of coordinate variance $t-s$ to any vector of the given norm in the $W$ normalization. Neither the one-resolution law nor a sequence of independent copies of it specifies this evolution.
