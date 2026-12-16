# Large corrections at balanced visits of a Collatz path

## 1. A maximum normalized by the number of visits

Let $T(2x)=x$, $T(2x+1)=3x+2$, and put
$$
 B_i=T^ix\bmod2,\qquad u_i=\sum_{0\le j<i}B_j,\qquad
 S_i=2u_i-i,\qquad Z_i=T^ix-3^{u_i}2^{-i}x.
$$
Thus $Z_0=0$ and $Z_{i+1}=3^{B_i}Z_i/2+B_i/2$.
Call $i$ a balanced visit if $S_i=0$. At such a visit $i=2j$
and the prediction error from the ceiling is
$$
       T^{2j}x-\lceil x(3/4)^j\rceil=\lfloor Z_{2j}\rfloor .
$$
Let $s$ be the first time of the global minimum $a$ and $d=u_s$.
These are defined for every positive integer start since a nonempty
set of positive integers has a least element. Use
$$
 \begin{aligned}
 V_j&=\#\{0\le i<j:S_i=0\},&
 M_j&=\#\{0\le i<j:S_i=0,\ Z_i<1\},\\
 D_s^{\max}&=\max_{i<s:S_i=0}\lfloor Z_i\rfloor,&
 c_*&=\frac1{2\log(27/16)} .
 \end{aligned}
$$
All unmarked logarithms are natural. Use zero for empty maxima.

Fix $a\ge1$ prime to three with $T^ia\ge a$ for all $i\ge0$.
Choose uniformly among the starts with
$$
      T^sx=a,\qquad T^ix>a\ (0\le i<s),\qquad u_s=d,\qquad
                  \frac{2d-s}{\sqrt s}\longrightarrow z\in\mathbb R
 \tag{1}
$$
as $s\to\infty$. A restriction to a fixed interval of $Z_s$
retaining positive limiting mass is allowed. One may also
prescribe any single class of $x$ modulo any odd
$Q\le\exp(\kappa s)$ with a sufficiently small absolute
$\kappa>0$. At $a=1$, $s=2d$, $Z_s<1/4$ this gives the full
layer $\mathcal D_d$ in [Full clock law](full-clock-law.md), FCL.

**Theorem 1.** With $E$ exponential of mean one,
$$
                \frac{D_s^{\max}}{V_s}
                       \ \Longrightarrow\ \frac{c_*}{E}.
 \tag{2}
$$
The limit is independent of the limiting path, local times
and centered exact-cut process in
[Cut fluctuations](cut-fluctuations.md), CF (3). In particular
it is independent of the limiting normal for
$(M_s-pV_s)/\sqrt{V_s}$, where $p$ is defined below.
For a deterministic scale and $b>0$,
$$
   \lim\Pr(D_s^{\max}\le b\sqrt s)
        =\mathbb E\exp(-c_* L_1^0/b),\qquad
      \Pr(L_1^0>l)=\exp(-l^2/2-|z|l)\quad(l\ge0).
 \tag{3}
$$
Here $L_t^0$ is the local time at zero of a Brownian bridge from
zero to $z$ in time one, in occupation-density normalization.
In particular on $\mathcal D_d$ the maximum divided by $\sqrt d$
has limit $\sqrt2\,c_*\mathcal R/E$ with $\mathcal R$ a Rayleigh
variable independent of $E$, $\Pr(\mathcal R>l)=e^{-l^2/2}$.

Consequently a list allowing errors $0,\ldots,B_s$ at each
balanced visit contains **all** the actual states at those
visits with probability tending to zero for $B_s=o(\sqrt s)$,
and with probability tending to one for $B_s/\sqrt s\to\infty$.
This does not impose a lower bound on a certificate allowed to
skip visits. The same laws hold with $Z_i$ in place of its
integer part. For the sample (1) one may also include time $s$
because there $Z_s\le a$ is bounded. The law in (2) has infinite
mean, so even the first moment of the ratio on these finite
samples tends to infinity, by bounded truncation.

## 2. The joint point process

Use the distribution $F$ of the stationary correction
$Z^\infty$ in [Local time and exact cuts](local-time.md),
LT (6), and $p=F(1)$. Interpolate the following on their grids,
linearly in each coordinate,
$$
 A_s(j/s)=S_j/\sqrt s,\quad
 L_s(j/s,h/\sqrt s)=s^{-1/2}\#\{0\le i<j:S_i=h\},\quad
 H_s(j/s)=s^{-1/4}(M_j-pV_j).
$$
Let $\mathbb B_z$ be the bridge in (3), $L_t^v$ its continuous
occupation density, $\widetilde W$ standard Brownian motion
independent of it, and $\sigma^2>0$ the variance in CF (6).
Consider the point measure
$$
    \mathcal N_s=\sum_{\substack{i<s\\ S_i=0,\ Z_i>0}}
                              \delta_{(i/s,Z_i/\sqrt s)}
         \quad\text{on }[0,1]\times(0,\infty] .
$$
Use the vague topology, so continuous tests with compact support
stay away from height zero. Time is ordinary rescaled shortcut
time, including the possibly long intervals between visits.

**Theorem 2.** Jointly with the uniform convergence in law
of the three processes in CF,
$$
 (A_s,L_s,H_s,\mathcal N_s)
   \ \Longrightarrow\
 (\mathbb B_z,L,\sigma\widetilde W(L_\cdot^0),\mathcal N).
 \tag{4}
$$
Given the bridge, generate Poisson points $(t,y)$ of intensity
$$
                       c_*\,dL_t^0\,\frac{dy}{y^2}.
 \tag{5}
$$
At each point put a whole cluster at time $t$, with heights
$$
                  y,\quad y A_1,\quad y A_1A_2,\quad\ldots,
            \qquad A_j=(3/4)^{\tau_j/2},
 \tag{6}
$$
where the $\tau_j$ are independent copies of the first strictly
positive return time to zero of a simple symmetric walk.
Use independent sequences for the different points.
The sum of the clusters is $\mathcal N$. All sampling in
(5)–(6) is conditionally independent of $\widetilde W$.
The field in (4) uses the uniform norm on all real levels.

The marked Poisson pair of [Critical descent](critical-descent.md),
CD (11)–(13), in the band of CD (2), can be retained jointly in
(4) along the subsequences specified there. Its limit is independent
of **all** four coordinates on the right of (4). In particular
conditioning on no record gap longer than that horizon leaves (4)
unchanged. No conditioning on the entire record sequence is intended.

For a fixed $b>0$ the number of visits with $Z_i>b\sqrt s$
therefore has a mixed compound Poisson limit. Given $L_1^0$ the
intensity is $c_* L_1^0/b$, and the cluster size $K$ has law
$$
              \Pr(K\ge j)=2^{1-j}\qquad(j=1,2,\ldots).
 \tag{7}
$$
Indeed $\mathbb E A_1=1/2$ by §3. For a center above $b$
the probability of exceeding $b/r$ conditional on exceeding
$b$ is $r$ for $0<r\le1$. Apply this with the product of
$j-1$ multipliers. The mean number of points above $b$
given the bridge is $2c_*L_1^0/b$, which also shows local
finiteness. There are no points at any prescribed positive
height or at infinity, and none at any prescribed time, almost
surely. Use continuity of $L_t^0$ for the last assertion.

Since the first height of a cluster is its largest, the void
probability above $b$ is $\exp(-c_*L_1^0/b)$ given the bridge.
This gives (3), with the local-time tail from
[Minimum local time](minimum-local-time.md), ML (29).
Also $V_s/\sqrt s\Rightarrow L_1^0>0$ jointly in (4).
Dividing all heights by $L_1^0$ eliminates this variable from
the conditional law of the maximum, proving (2). More generally
one may use the visit coordinates
$$
         (V_i/V_s,\ Z_i/V_s)
$$
in place of $(i/s,Z_i/\sqrt s)$. Then the whole limiting
point measure is independent of the three processes in (4)
and has (5)–(6) with $dL_t^0$ replaced by $dt$. Indeed
$t\mapsto L_t^0/L_1^0$ sends $dL_t^0$ to $L_1^0\,dt$,
and the change of height cancels $L_1^0$. The mapping of
point measures is continuous here by uniform convergence
of the clocks and positivity of their limiting total, first
on compact height sets away from zero. This also yields (7)
with intensity $c_*/b$ for the random threshold $bV_s$.


## 3. The tail produced by one return

Start with independent fair bits. Number the returns to zero of
$S_i$ by $0=T_0<T_1<\cdots$, and set $X_j=Z_{T_j}$. The affine
updates over complete excursions give
$$
 X_j=D_j+A_jX_{j-1},\qquad A_j=(3/4)^{(T_j-T_{j-1})/2}
                           \le\alpha:=3/4.
 \tag{8}
$$
The pairs $(D_j,A_j)$ are independent and identically distributed,
$D_j\ge0$ and $X_0=0$. The two coordinates within a pair can be
dependent. Reversal of the excursion bits preserves their law.
Thus $F$ is stationary for (8) as shown in
[Visit concentration](visit-concentration.md), VC §2, and CF §2.
The generating function of the first return is
$1-\sqrt{1-w^2}$ for $0<w<1$. Indeed the mass of visits has
generating function $\sum_{j\ge0}4^{-j}\binom{2j}j w^{2j}
=(1-w^2)^{-1/2}$, and separating the first return gives the
formula. Taking $w=\sqrt{3/4}$ gives $\mathbb E A_j=1/2$.

By [Fourth-root moments](fourth-root-moments.md), FM (20),
$$
                 \Pr(X>x)\sim 2c_*/x,\qquad X\sim F .
$$
That estimate uses the stationary update at **one bit**.
For an independent excursion pair $(A,D)$ we have
$D+AX\sim F$, hence $\Pr(D>x)\ll1/x$. Dominated convergence
gives $\Pr(AX>x)\sim 2c_*\,\mathbb E A/x=c_*/x$.
For each fixed $0<\epsilon<1$,
$$
 \Pr(D>\epsilon x,\ AX>\epsilon x)
       \le\Pr(D>\epsilon x)\Pr(X>\epsilon x)=O_\epsilon(x^{-2}).
$$
The union of $D>x$ and $AX>x$ implies $D+AX>x$.
Conversely $D+AX>(1+\epsilon)x$ implies this union or
the preceding intersection. These bounds, followed by
$\epsilon\downarrow0$, give
$$
                        \Pr(D>x)\sim c_*/x .
 \tag{9}
$$
The factor $1/2$ relative to the stationary tail comes from
the carryover at returns in (8).

### 3.1. Large values on the return clock

For each fixed $K>0$ the points
$(j/\sqrt s,D_j/\sqrt s)$ with $1\le j\le K\sqrt s$
converge to Poisson points of intensity $c_*\,du\,dy/y^2$
on $[0,K]\times(0,\infty]$. This follows directly from
independence and (9). For a continuous nonnegative test
supported on $y\ge b>0$ multiply the expectations of the
exponentials at the individual sites. Each differs from 1
by $O_b(s^{-1/2})$, and the sum of these differences converges
to the integral of the test exponential minus 1 by the tail
limit and Riemann sums. The sum of the squared differences
tends to zero.

Keep first just the indices with $D_j>\epsilon\sqrt s$
for fixed $\epsilon>0$. With probability tending to one,
no two of them are within $m$ indices of each other for
any fixed $m$, by independence. Also none falls within $m$
indices of the terminal cutoff with high probability.
Conditional on the indicators of these indices and the words
there, the next $m$ multipliers after each are independent
with their common law conditioned on $D\le\epsilon\sqrt s$,
on this separation event. That law differs from the original
by $o(1)$ in total variation. The number of retained indices
is tight. Thus their clusters through $m$ further terms
converge jointly to the corresponding finite clusters (6),
on the return clock $u$. Positions a bounded number of indices
apart have the same limiting time.

To recover all $X_j$ in (8), the terms from small $D_i$ add
at most $4\epsilon\sqrt s$ to each value. On
$\max_{j\le K\sqrt s}D_j\le R\sqrt s$ the terms older than $m$
add at most $4R\alpha^m\sqrt s$. The probability of failure
of this last bound is $O(K/R)$, by (9). There is at most one
retained term in each such window on the separation event.
For a test supported on heights at least $b$, take the two
errors in rescaled height smaller than $b/2$ in sum.
The number of potentially contributing points is then
bounded by the number of pairs $i,h$ with $i\le K\sqrt s$,
$h\ge0$, and $D_i\alpha^h\ge b\sqrt s/2$. Its expectation
is $O(K/b)$, uniformly in $m,\epsilon$, by the tail bound.
Uniform continuity of the test now controls the error by
choosing $R$ large, $m$ large and $\epsilon$ small, all fixed
when taking the limit in $s$. The infinite limiting clusters
follow by the same truncation, or the summable mean in §2.
This proves the point process limit with $X_j$ in place
of $D_j$ and clusters on the return clock.

### 3.2. Separating long excursions and large corrections

Fix $\gamma>0$. Call a zero excursion long when its duration
$\tau$ exceeds $\gamma s$, and call it large when its $D$
exceeds $\epsilon\sqrt s$. Then
$$
                  \Pr(\tau>\gamma s,\ D>\epsilon\sqrt s)
                                          =o(s^{-1/2}).
 \tag{10}
$$
To see this, reverse the excursion and then append independent
fair bits. The resulting sequence has the infinite fair law
by reversal invariance of each first-return word. Now $D$
is the sum in LT (6) through that return. On $\tau>\gamma s$
it lies between the first $k=\lceil C\log s\rceil$ terms of
the series and its whole sum, for large $s$. By LT (7) and
Markov's inequality the discarded tail exceeds
$\epsilon\sqrt s/2$ with probability $O_\epsilon(s^{-2})$
for sufficiently large $C$. The probability that the first
$k$ terms exceed $\epsilon\sqrt s/2$ is
$O_\epsilon(s^{-1/2})$ by FM (20). Given these bits the chance
to avoid zero through $\lfloor\gamma s\rfloor$ is at most
$O_\gamma((k+1)/\sqrt s)$. Indeed the current distance is
at most $k$, and reflection bounds the survival probability
by the sum of at most $2k+2$ binomial atoms. This proves (10).

We record the joint consequence of (10) carefully. Work on
the first $\lceil K'\sqrt s\rceil$ excursions for fixed $K'>K+1$.
At each site record the full word if long, using a null symbol
otherwise. In a second list do the same if large. The joint law
of these lists differs by $o(1)$ in total variation from the
product of their marginal laws. Indeed at one site the sum
of absolute mass differences is at most four times the sum of
the intersection probability and the product of the event
probabilities. First use this bound without the four on
the part where both words are present, then use the fixed
marginals to bound the other three parts. Both marginal
probabilities are $O_{\gamma,\epsilon}(s^{-1/2})$ by the
first-return tail and (9). Sum the bounds over independent
sites and apply (10).

With probability tending to one there is also no long site
within the next $m$ indices of any large site, by independence
at distinct sites. Given both lists, at sites left unrecorded
the words are independent with law conditioned on being
neither large nor long. This law tends in total variation
to the original one. We may therefore retain the $m$ subsequent
multipliers for each large site as in §3.1. The marked large
sites are asymptotically independent of the full long list
in the following sense. For fixed cutoffs we can replace
their joint law with that of independent lists and independent
extra multipliers with error $o(1)$ in total variation.
For the extra multipliers first truncate the number of large
sites at a large fixed bound and use tightness. The same
statement follows by bounding the expected sum of the
individual replacement errors.

### 3.3. Retaining the fluctuations

Use the stationary chain $X_j^*$ started at an independent
$X_0^*\sim F$ with the actual excursion updates, and set
$$
  G_s(v)=s^{-1/4}\sum_{0\le j<\lfloor v\sqrt s\rfloor}
                         (\mathbf1_{\{X_j^*<1\}}-p).
$$
Use linear interpolation on the return mesh. By CF (5)–(7)
it converges to $\sigma\widetilde W(v)$ on $[0,K]$,
and changing to $X_j$ has vanishing scaled cost in probability.

In this stationary construction replace every recorded site
in either list and every site in the next $m$ positions after
a large one by an independent ordinary word drawn conditional
on being neither large nor long. Denote the new process by
$G_s'$. Given both lists and the original words at those
additional positions, the resulting array is independent
with this ordinary law at every site. It has the same
conditional law for every disclosure. The new process is
therefore independent of all the disclosed data. The number
of replacements is tight for fixed cutoffs.

As in CF (8),
$$
                   \|G_s-G_s'\|_{[0,K]}\xrightarrow{\Pr}0 .
 \tag{11}
$$
For completeness both chains through the stated horizon
are bounded by $s^4$ except with probability tending to zero.
Use the bounded square-root moments from (9), LT (7) and
contraction, since the ordinary conditioning has probability
tending to one. After $r=\lceil C'\log s\rceil$ unchanged
excursions their difference is at most $2s^4\alpha^r$ on
that event. By stationarity and LT (8) no original stationary
value is this close to 1 with probability tending to one
if $C'$ is large. Only $O_{\mathbb P}(r)$ rewards can differ.
This proves (11) and gives asymptotic independence of $G_s$
from the joint approximation in §3.2.

The full long list also approximates the rescaled sign walk
and the two fair point processes in CD §4, in the limit
of large $K'$ and small $\gamma$. We recall the argument of
CF §3 and CD §8.1. The probability of completing all these
excursions by time $2s$ is $O(1/K')$ by the expected visit
count. Their total short duration has mean
$O(K'\sqrt\gamma\,s)$ by the first-return tail. Delete the
short excursions and concatenate the long ones. On coverage
and with deleted duration at most $\delta s$ this changes
the walk by at most its modulus of continuity on scale
$\delta$ in the rescaled coordinates. For the two CD measures,
the probability of a positive barrier starting within
$\gamma s$ steps of a zero before time $2s$ is
$O(\sqrt\gamma)+o(1)$ by CD §8.1. Away from such neighborhoods
both the barrier and the logarithmic record test use only
bits of a long excursion. The latter agrees with the full
record test with high probability by CD (16). The change
of endpoint affects a barrier with probability $O(\delta)+o(1)$
by the union bound. The remaining point locations move by
at most $\delta$ and their total masses are tight.

Take $K'$ large, then $\delta$ small, then $\gamma$ small
for this approximation. For fixed cutoffs the independence
estimates of §§3.2–3.3 apply. The approximations for the
large marks in §3.1 use only $K$ and can be made arbitrarily
accurate independently of these three choices. Applying
bounded Lipschitz tests and then removing the cutoffs gives
joint convergence. On the return clock the limiting clusters
and the limiting driving Brownian motion are independent of
each other and of the pair consisting of the sign walk and
the CD measures. The latter pair has independent limits by
CD §4. The same proof with the CD measures omitted needs no
choice of a descent horizon.


## 4. From returns to path time and a bridge

In the fair law the local-time field converges jointly with
the walk by LT §6 and CF §3. Its limit is determined by the
walk. Adjoin it to the convergence of §3.3 by tightness and
uniqueness of the possible joint limit. The clock used for
$G_s$ is exactly $L_s(t,0)$ at mesh times, with the initial
visit included in $V_j$. This gives the time change for $H_s$
as in CF §3.

For the large corrections the inverse clock gives the time
of each return. Here is a precise continuity argument. Use
a joint almost surely convergent representation, first with
a bounded return horizon $K$. On any restriction to positive
heights bounded away from zero with no limiting boundary atom,
there are only finitely many limiting points. Conditional on
the walk, their return levels $u$ almost surely avoid zero,
$L_1^0$ and all the levels where $t\mapsto L_t^0$ is constant
on a nontrivial interval. The last set is countable and the
centers have diffuse $u$ before the change of clock. A point
at such a remaining level $0<u<L_1^0$ has a unique corresponding
time $t$ with $L_t^0=u$. For any sequence of return indices
$j/\sqrt s\to u$, uniform clock convergence traps the
rescaled return time between any two times on opposite sides
of $t$. Points above $L_1^0$ are excluded. This applies
also to several points with the same limiting return level.
Differences of one visit in the clock convention vanish.
The bound $K$ can be removed by tightness of $V_s/\sqrt s$.

Lebesgue measure on $[0,L_1^0]$ maps under this inverse
to $dL_t^0$. We have proved the fair version of (4) with
Brownian motion in place of $\mathbb B_z$, including the CD
measures. This argument does not assume uniform convergence
of the inverse clocks across the jumps at excursion levels.

### 4.1. The reference bridge

Let $\mathbb P_*$ denote the uniform law of the $s$ bits
with $d$ ones. On the first $j=\lfloor ts\rfloor$ steps,
$0<t<1$, its likelihood ratio against independent fair bits is
$$
             \frac{p_{s-j}^{\rm rw}(2d-s-S_j)}
                  {p_s^{\rm rw}(2d-s)}
$$
where $p_l^{\rm rw}$ is the fair sign-walk mass after $l$ steps.
This ratio stays bounded and tends on the scaled path to the
Brownian bridge density as in CF §4. In the Stirling
approximation the lattice factors in numerator and denominator
cancel, because both heights have the required parity.
All the observables through any time strictly before $t$
use only these bits, eventually even for the forward CD tests.
This proves (4) on compact subintervals of $[0,1)$ in the
reference model, with the corresponding bridge law.

We give an end estimate which also controls very small
heights after weighting. Write
$$
 w(y)=(1-e^{-y})^2,\qquad
 \mathcal U_s=\sum_{i<s:S_i=0}
       w(Z_i/\sqrt s)\,\delta_{(i/s,\exp(-Z_i/\sqrt s))}
                     \quad\text{on }[0,1]^2 .
 \tag{12}
$$
This positive finite measure uses a compact height coordinate.
We claim that in the reference model
$$
 \begin{split}
 &\mathcal U_s([0,1]^2)=O_{\mathbb P}(1),\\
 &\lim_{\delta\downarrow0}\limsup_s
   \Pr\big(\mathcal U_s([1-\delta,1]\times[0,1])>\varepsilon\big)=0,\\
 &\lim_{b\downarrow0}\limsup_s
   \Pr\big(\mathcal U_s([0,1]\times[e^{-b},1])>\varepsilon\big)=0
                                  \qquad(\varepsilon>0).
 \end{split}
 \tag{13}
$$
Indeed $w(y)\le\min(1,y^2)$, and by FM (20) for $X\sim F$,
$$
       \mathbb E\min(X^2/s,b^2)\le C b/\sqrt s
                              \qquad(0<b\le1).
 \tag{14}
$$
Integrate $2y\,\Pr(X>y\sqrt s)$ for $0<y<b$.

On an initial segment up to time $s/2$ the bridge has bounded
likelihood ratio. In the fair model each mark at a return is
dominated by a stationary mark of (8) in the same coupling.
The expected number of visits up to $s/2$ is $O(\sqrt s)$
by the binomial bound. First keep the first $\lceil K\sqrt s\rceil$
visits, apply (14), and let $K$ grow after the required tail
bounds. The discarded probability is $O(1/K)$. No independence
between the stopping count and the marks is used.

For the last half we need to work backward. Choose
$k=\lceil C_0\log s\rceil$ large enough that with high probability
each $Z_i$ at $i\ge k$ differs by at most $s^{-3}$ from
$Z_i^{[k]}$, the correction from just its preceding $k$ bits.
Under fair bits extend the past infinitely and use LT (7)
at every position. The union bound and the cost $O(\sqrt s)$
of conditioning on the endpoint suffice. On the last half
one can now use a different infinite extension, retaining
only the last half plus $k$ bits. The stationary marks there
also differ from $Z_i^{[k]}$ by at most $s^{-3}$ with high
probability by the same estimate, since the law of those
bits is bounded by a constant times their fair law. Small
changes in heights alter the integral of any fixed Lipschitz
test in (12) by $o(1)$, even after summing $s$ terms.
For (14) one may equivalently use
$\min((X/\sqrt s)^2,b^2)$ with the same Lipschitz control.

Reading backward from the prescribed right height, visits
to zero are hits of a fixed level of the reversed sign walk.
In the fair extension the expected number in the last $l$
positions is $O(\sqrt{l+1})$ uniformly in that height.
The stationary marks at the first $r$ such hits in the infinite
extension each have law $F$ by VC §2. Apply (14) to the
first $\lceil\eta\sqrt s\rceil$ of them without conditioning
on their number in those $l$ positions. Thus the probability
that the sum of the truncated square weights of (14) over
the last $l\le s/2$ exceeds $\varepsilon$ is at most
$$
   C\left(\frac{\sqrt{l+1}}{\eta\sqrt s}
                   +\frac{b(\eta+s^{-1/2})}{\varepsilon}\right)+o(1)
 \tag{15}
$$
for fixed $\varepsilon,\eta>0$. Rounding the right endpoint
costs at most one extra stationary mark, covered by the bound.
Use $b=1$ and $\eta=\delta^{1/4}$ for $l=\lceil\delta s\rceil$.
For the full half take $\eta$ large and then either a large
mass threshold at $b=1$ or small $b$ at a fixed threshold.
This proves (13).

At any height at least $b>0$ the weight $w$ is bounded below
by $w(b)>0$. The terminal estimate therefore completes the
reference convergence of $\mathcal N_s$, using CF (11) and
CD §4 for the other coordinates. We also obtain joint weak
convergence of the compact measures (12), with the limiting
measure $\mathcal U$ obtained by the identical weighting and
change of coordinates from $\mathcal N$. At heights below $b$
use (13) and its limiting counterpart. In fact the conditional
mean intensity of all the points of $\mathcal N$ is
$2c_*\,dL_t^0\,dy/y^2$, by summing the scaled copies in (6).
Thus the weight is integrable at both ends and the limiting
measure has no mass at compact height coordinates 0 or 1.

## 5. Integer paths and small groups of windows

We first prove the joint limit on the sample (1) with $Q=1$.
The tightness arguments below hold also for odd
$Q\le e^{\kappa s}$ with $\kappa$ small. Use
[Window comparison](window-comparison.md), WC (2), and
the lists of intervals in VC §4.1. They observe the bits
and the sign-walk heights needed on each interval, including
a buffer of $k$ preceding bits. There are a fixed number of
groups of intervals. Each group can be observed in **one**
total variation comparison with the reference bridge.
These groups cover $k\le i\le s-M_0$ with
$M_0=O(\log s)$ a sufficiently large fixed multiple of $k$.

By VC §4.3 we may increase the absolute constant in $k$
so that on the integer sample also,
$$
            \max_{k\le i\le s}|Z_i-Z_i^{[k]}|\le s^{-3}
                     \quad\text{with probability }1-o(1).
 \tag{16}
$$
Use the bound with a larger fixed power as needed for the
threshold in CF (9). At the first $k$ places a single WC
window up to time $k$ suffices. Their total weight in (12)
vanishes in probability, since under a fair prefix its
expectation is $O(k/\sqrt s)$ by stationarity domination
at deterministic bit times and (14), and the reference
prefix has bounded likelihood ratio.

An arbitrary bound on $O(\log s)$ missed marks at the other
end would be inadequate here. Instead, CD (18) with
$M=M_0+k+2$ gives
$$
       \max_{0\le j\le M}|S_s-S_{s-j}|=O_{\mathbb P}(\sqrt M).
$$
Every multiplier over a subinterval $[i,j)$ there has
base-two logarithm
$$
       -(1-\nu/2)(j-i)+(\nu/2)(S_j-S_i),
                    \qquad \nu=\log_2 3 .
$$
Expanding the affine update, uniformly on the last $M_0$
positions we obtain
$$
          Z_i^{[k]}\le k\,2^{O_{\mathbb P}(\sqrt{\log s})}
                            =s^{o_{\mathbb P}(1)} .
 \tag{17}
$$
By (16) the total weight of those positions vanishes in
probability as well. The argument for CD (18) uses just WC
on separated lists, so the exponential range is preserved.

For the remaining positions apply (13) separately to the
intersection with each group, using the truncated marks.
One can take the bound by the whole reference sum in each
case since all terms are nonnegative. For the small-height
estimate use the continuous majorant in (14). The proof of
(13) bounds its full sum with the same vanishing probability
as $b\downarrow0$. These quantities are observed on the
extended windows. Adding the fixed number of estimates
and using (16)–(17) proves (13) on the integer paths. In
particular the compact measures are tight. The same argument
gives tightness for the point measures away from zero height.

### 5.1. Identification by moments of a limit

Take a joint subsequential limit of the path, field, centered
count, the two CD measures if used, and the new measures.
Tightness of the older coordinates follows from CF §6 and
CD §§5–6 for $Q=1$, and from
[Prefix projection](prefix-projection.md), PP §5, in the
exponential range. At positive heights the point measures
are recovered continuously from the compact ones by dividing
by $w$, in the sense of integrating continuous tests with
compact support away from zero. Equation (13) rules out any
remaining mass at height zero in the original coordinates.
Any deterministic time below 1 has a small neighborhood
in a single WC window with a $k$-bit buffer when available.
The restriction there, tested with continuous functions
supported inside it, has the reference limiting law.
Thus a subsequential limit has no atoms on lines of prescribed
time or prescribed positive height, including height infinity.
For the height claim cover each compact time subinterval
before 1 by finitely many such neighborhoods. At time 1
use the terminal estimate in (13).

For $Q=1$ the comparison in CF §5 permits any fixed number
$r$ of windows, **without** the separation requirement, if
their lengths are sufficiently small relative to their
distances from the end. Consider finitely many evaluations
of $A_s,H_s$ before time 1, counts of $\mathcal N_s$ in
rectangles of times before 1 and heights bounded away from
zero, and counts of the two CD measures in time intervals
before 1. Fix a total degree $r$. Subdivide the time intervals
using a finite mesh fine enough for this comparison, including
all specified times as boundaries. Increments of $H_s$ can
use the truncated marks in CF (9) at vanishing scaled cost.
The CD counts can use the local comparisons in CD §5,
with $O(\log s)$ bits on each side. For the new counts we
can use the truncated marks by (16) and the absence of
limiting boundary atoms, using the same fact in the reference
model. Omit the first $k$ places for the new counts or use
their complete available past. Such omissions have vanishing
probability of changing a count.

It follows that the joint law of **any at most $r$**
cell counts, centered increments or path evaluations in
the subsequential limit is exactly the corresponding reference
law. Indeed these observables use at most $r$ extended windows
and the preceding vanishing errors. This suffices even though
the whole partition may have more than $r$ cells. Expand
each polynomial of total degree at most $r$ in the desired
coordinates by writing the interval counts and centered
processes as sums of their pieces. Each term has expectation
given by such a joint law. We use only moments of the
subsequential limit.

These moments exist and determine the required finite-dimensional
laws. At each height cutoff $b>0$, (7) gives an exponential
moment near zero for the cluster size. The Poisson parameter
is a fixed multiple of $L_1^0$, which has a Gaussian tail.
The CD marks have an exponential tail by CD §3. The CF
coordinate is conditionally Gaussian with variance at most
$\sigma^2L_1^0$. Thus the reference finite vector has
exponential moments near zero by Hölder's inequality.
The equality of small joint laws ensures integrability of
each expanded product, and applying the argument separately
at every $r$ gives the reference moments for the same limiting
vector. The mesh is allowed to depend on $r$. Moment
determinacy gives equality of the full finite laws.
By continuity, the terminal estimates, and the identification
of the field from the path in LT §6 this proves (4) with
$Q=1$, jointly with the stated additional measures. It also
proves the compact version by (13).


## 6. A projection estimate for the new weights

To keep one positive exponential range for $Q$ we need
an extension of PP. In PP §§1–4 let $m$ denote the length
parameter there. Take $R\ge c_0 m$ for fixed $c_0>0$, an
integer level $h$, and a past length $k=O(\log m)$ covered
by the window radius in PP. At any subset of positions
whose $k$ past bits are available include the further factors
$$
 \exp\left\{-\mathbf1_{\{S_i=h\}}
       (1-e^{-Y_i})^2\sum_{q=0}^{r}f_{i,q}e^{-qY_i}\right\},
 \qquad
 Y_i=Z_i^{[k]}/\sqrt R,\qquad f_{i,q}\ge0,\quad
                             \sum_q f_{i,q}\le1 .
 \tag{18}
$$
The coefficients are deterministic and may depend on the
position. The estimates PP (2), (3), (6), (7a) continue
to hold, with constants in the allowed exponent independent
of $r$ and of all these coefficients. They may depend on
$c_0$ and on the bound for the window radius. We prove this
for the character estimate PP (3). Its consequences use
the same projections as there.

### 6.1. A bound at visits to one level

For the stationary correction seen in a backward fair reading
from a prescribed endpoint, use $Z_i^*$ for the full sum
in the infinite extension. Uniformly over the level and
the endpoint, for a string of at most $m$ bits and the
associated positions,
$$
 \Pr\left(\sum_{i:S_i=h}\min((Z_i^*)^2/m,1)>v\right)
                                      \le C e^{-c v}.
 \tag{19}
$$
To verify this, let $N_h$ count the visits. It has a uniform
exponential tail in units of $\sqrt m$. Indeed order the
times in the expansion of $\mathbb E N_h^l$ and bound each
transition over a gap $j$ by $C/\sqrt{j+1}$ using binomial
probabilities, including a possible zero gap. Summing each
gap up to $m$ gives $l!(C'\sqrt m)^l$ and hence a bounded
exponential moment after scaling.

For a fixed number $n$ of successive visits in the infinite
extension, their marks read in the opposite order have the
stationary law of (8), by VC §2. Write $Y_0=X_0^*$ and
$Y_j=D_j$ for $j\ge1$ in this construction, so these
nonnegative variables are independent and
$\Pr(Y_j>y)\le C/y$ uniformly by (9) and FM (20).
By Cauchy–Schwarz,
$$
  (X_j^*)^2\le \left(\sum_{i=0}^j\alpha^{j-i}Y_i\right)^2
                  \le 4\sum_{i=0}^j\alpha^{j-i}Y_i^2 .
$$
Consequently
$$
 \sum_{j<n}\min((X_j^*)^2/m,1)
   \le\sum_{i<n}\Psi(Y_i/\sqrt m),\quad
 \Psi(x)=\sum_{l\ge0}\min(4\alpha^l x^2,1)
                  \le C\big(\min(x^2,1)+\log^+x\big)
$$
with the logarithmic term taken as zero at $x=0$.
For small fixed $t>0$ this gives
$$
              \mathbb E e^{t\Psi(Y_i/\sqrt m)}
                                      \le 1+C_t/\sqrt m .
$$
On $Y_i\le\sqrt m$ use (14) with the same tail bound.
On $2^l\sqrt m<Y_i\le2^{l+1}\sqrt m$ use
$O_t(2^{C t l})$ for the exponential and sum over $l\ge0$
with $Ct<1$. Take $n=\lceil c_1 v\sqrt m\rceil$ with
$c_1>0$ small enough that $C_t c_1<t/2$. The exponential
bound for this sum of independent variables gives probability
$O(e^{-tv/2})$ of exceeding $v$. The probability $N_h>n$
is exponentially small in $v$ as well. Nonnegativity allows
use of the first $n$ visits even when $N_h<n$, proving (19)
without conditioning the stationary law on $N_h$.

### 6.2. Dependence on the remaining binary choices

As in PP §2.1, expose the sums of consecutive pairs of
geometric letters and the splits of all pairs of sum different
from three, and the last unpaired letter if present.
Given these data the remaining independent fair choices
use $101$ or $110$ in forward time at disjoint triples.
Every $S_i$ is constant or depends on just one choice, with
the possible values differing by two.

For a function $f$ of the choices let $\|f\|_{\rm c}$ be the
infimum of the sums of absolute coefficients in its linear
representations by indicators of subcubes. A subcube fixes
some choices and leaves the others free. The quantity
dominates the sup norm, equals one on the constant one,
and is submultiplicative since intersections of subcubes
are subcubes or empty. Fixing choices can only decrease it.
Sums, products and convergent power series can thus be
estimated by the usual norm inequalities.

At a given position first fix the choices, if any, at
the two ends of its past window when a triple is only
partially included, and the one affecting $S_i$. There
are at most eight cases. In each case the unscaled correction
has the form
$$
             Z_i^{[k]}=z_0+\sum_j c_j e_j,\qquad
          e_j\in\{0,1\},\quad c_j\ge0,\quad \sum_j c_j\le z_0 .
 \tag{20}
$$
Indeed each whole unexposed triple has multiplier $9/8$
and additive term $5/8$ or $7/8$. Choose $e_j=1$ for
the larger one. The intervening and subsequent fixed factors
are nonnegative and the multipliers of the complete triples
do not vary. Each increment of $1/4$ in an additive term
is smaller than the fixed part $5/8$ with the same subsequent
multiplier. The fixed pieces have nonnegative correction too.
This proves (20).

For $Z$ as in (20) and $a'\ge0$,
$$
  \|e^{-a'Z}\|_{\rm c}
       \le e^{-a'z_0}\prod_j(1+1-e^{-a'c_j})
       \le \exp(-a'z_0+a'\textstyle\sum_j c_j)\le1 .
$$
Integration of $Ze^{-tZ}$ over $0\le t\le a'$ gives
$\|1-e^{-a'Z}\|_{\rm c}\le\min(2,a'\max Z)$,
since $\|Z\|_{\rm c}\le z_0+\sum c_j$.
Let $Z_{i,\max}$ be the largest value of the truncated
correction over all choices before these at most eight cases
are fixed. Set $P_i=0$ if $S_i=h$ is impossible, and otherwise
set
$$
                P_i=\min(Z_{i,\max}^2/R,1),\qquad P=\sum_i P_i .
$$
In each case of fixed boundary choices the norm of the
exponent in (18) is at most $4P_i$. Expanding its exponential,
then summing the at most eight subcube restrictions, bounds
the norm of the factor minus 1 by $C P_i$ with an absolute
constant. Thus the product of all the new factors costs
at most $\exp(CP)$ in the subcube norm. In particular the
degree of the polynomial in $e^{-Y_i}$ does not affect this
bound.

### 6.3. Why the cost is polynomial on sufficient conditioning data

In PP (3) the free geometric string has $N$ letters with
prescribed total $t\le m$. Put $P=0$ if that total fails.
We claim that $\Pr(P>v)\ll e^{-c v}$ with constants
independent of $m,N,t$ and the starting height, before any
division by the probability of the total.

At a position with $P_i>0$ every actual assignment has
$|S_i-h|\le2$. In addition, on the event of the stated total,
$$
                         Z_{i,\max}\le C Z_i^*
 \tag{21}
$$
for the backward stationary extension using the actual
assignment. To see this, if the left edge of the window
cuts a free triple, extend the window leftward to include
its beginning. This can only increase the correction at
the same right edge for every assignment. Now all free
triples except possibly the last one encountered in forward
time are complete. Each complete triple changes its own
additive term by a ratio at most $7/5$ and has fixed
multiplier. A possible final partial triple has prefix
$1$, $10$ or $11$. At the same prefix length the ratio of
multipliers is at most 3 and that of additive terms at
most 5. All earlier additive terms are multiplied by this
last multiplier only once. By positivity the full enlarged
correction in any assignment is at most five times its value
in the actual assignment. The actual stationary extension
dominates that enlarged value. This proves (21), including
the case where both edges meet one triple.

As in PP §2.1 generate the reverse letters using independent
fair bits stopped at the $N$th one. When their total is $t$,
the right height of this forward interval is the prescribed
left height plus $2N-t$. For the upper bound use that
deterministic right height on the **first $t$ reverse bits**
of the infinite fair sequence regardless of the stopping
time. The unused bits give the stationary extension in (21).
Thus $P$ is bounded in this coupling by a constant depending
on $c_0$ times the sum of at most five quantities in (19),
one at each possible nearby level. This proves the claim.
Conditioning on the total before this argument could have
lost uniformity for atypical totals.

### 6.4. The Fourier and spatial comparisons

For any requested power $B$ discard $P>C_B\log m$ at
cost $O(m^{-B-1})$. This is a restriction only on the
conditioning data since $P$ uses maxima over choices.
Together with the second-type factors of PP §2.1, the
subcube norm on the retained data is at most
$$
                         9^{P_{\rm bar}}e^{CP},
$$
where $P_{\rm bar}$ is the possible barrier count in PP (4).
This is a fixed power of $m$ after the two exceptional
sets are removed. Prescribed bits and heights at fixed
positions impose subcubes and cost at most one.

For clarity, the saving in PP §2.2 works for **every**
subcube in this expansion. Select $K_1\log m$ strongly
oscillating choices, rounding up, and fix all remaining
choices outside the selected set. The probability of
insufficient choices is smaller than the requested inverse
power by PP (5) with the conductor constant reduced.
An unused free selected coordinate gives the cosine saving
there. One fixed by a subcube contributes a factor $1/2$
in modulus after averaging. For the first-type small
weights of PP expand the affected ones around 1, losing
the saving on at most $2H+6$ coordinates per difference
as in PP §2.2, with $H$ the window radius. The bound on
a term of the subcube expansion is consequently
$(1+o(1))(\lambda')^{\lceil K_1\log m\rceil}$ for the
fixed $\lambda'<1$ of that proof. Choose $K_1$ large enough
to pay for both polynomial costs above. All discarded
expectations use the original weights of modulus at most
one. This proves PP (3) with (18), including uniformity
in the coefficients.

In PP §3 the prescribed totals and edge bits determine
every new weight crossing a split, since it uses only
one height and its preceding $k$ bits. The other new
factors are internal to one group. The preceding estimate
therefore applies at the character step exactly as for PP (6).
The same applies at both additional splits in PP §4.1,
using $R\ge c_0 m$ also for any smaller middle length.
The interval argument of PP §4 is unchanged. This proves
the claimed extension.

## 7. One exponential range for all tests

Apply PP §5.1 with $m=\lfloor(2-\log_2 3)d/8\rfloor$.
It suffices to compare joint transforms on (1) with those
for $Q=1$. Retain the characteristic functions of finitely
many values of the path and the truncated CF process, and
the Laplace functionals of the two CD measures using their
local approximations. Multiply by
$$
        \exp\left(-\int\sum_{q=0}^r f_q(t)v^q\,
                                          d\mathcal U_s(t,v)\right)
 \tag{22}
$$
for continuous nonnegative $f_q$ with $\sum_q\|f_q\|_\infty\le1$.
Use the version of (12) with $Z_i^{[k]}$ for $i\ge k$
and omit $i<k$. This change has vanishing cost in probability
by (16) and the initial estimate in §5. For fixed tests
the polynomials are Lipschitz in the height coordinate.

The part before $m$ in (22) is exactly (18) with $R=s$
and $h=0$. The rest is determined by $u_m,T^m x$ and
the last $k$ bits of this prefix. The same statement for
the other factors, with a possibly larger logarithmic
edge, is PP §5.1. By §6 use PP (2) with power 4 at the two
input endpoints there. The normalization to the pair costs
$O_a(\sqrt d)$ and all replacement errors vanish on the
pair itself. Hence these transforms agree up to $o(1)$
with the unrestricted transforms. The constant in the
exponent for $Q$ is independent of all fixed choices of
the tests in (22) and of the frequencies for the other
processes.

By (13) and PP §5 all coordinates are jointly tight. Laplace
transforms of finite nonnegative vectors are determined on
any open positive neighborhood with sufficiently small
coordinates, by uniqueness or analytic continuation one
coordinate at a time. This applies to finite lists of
integrals of $f(t)v^q$ for $f\ge0$, also with bounded
Fourier and Laplace factors for the other coordinates.
Linear combinations of these functions are dense in the
continuous functions on the square, for example by polynomial
approximation. Thus the joint law of the compact measure
and the other processes is identified, including the field
as a function of the path. Recovering $\mathcal N$ from
the compact measure as in §5.1 proves Theorem 2 in the
stated exponential range.


## 8. Dates, ordinary starts and finite descent tests

### 8.1. Mixing genuine minima

All statements about (2) and (4) for the four coordinates
hold in the following settings, with any prescribed class
modulo an odd $Q\le X^\kappa$ after decreasing $\kappa$.

* For $1\le x\le X$ prescribe the central date
  $j=s+(c-2)d$, $c=2$ or $3$, with
  $$
      \frac{\lambda j-c\log_2 X}
        {(c-\lambda)\sqrt{2(\log_2 X)/\lambda}}\to z,\qquad
                    \lambda=2-\log_2 3.
  $$
  Use the same bridge to $z$ as in (4).
* For uniform $1\le x\le X$ or $X/2<x\le X$ without
  prescribing a date use standard Brownian motion and its
  occupation density in place of the bridge and its field.
  Here $L_1^0$ has the law of the absolute value of a standard
  normal, as in ML §6.

In either case use all minima or one fixed admissible $a$,
including $a=1$ for the convergent starts. Take zero processes,
ratios and measures if $s=0$. Formula (3) uses the local time
of the path indicated in each case. In the second case the
limiting pair of minimum and terminal coordinate of ML (26)
is independent of all four processes.

To verify this, apply the bounded-test argument of CF §8.1
and PP §5.2 with the new coordinate included. At a fixed pair
multiply the limiting expectations by the scalar count in
ML (15). An interval of zero limiting mass is harmless, and
a finite grid of small masses gives the required uniformity
in the interval of terminal correction. The limiting expectations
are continuous in $z$. For example, approximate each member
of a convergent sequence of endpoint parameters by a sufficiently
large pair at $a=1$, $Q=1$, then apply (4) to the diagonal
sequence. The compact and exceptional parts of the mixture
in ML §§4–5 are bounded using the scalar masses. In the compact
part $s\asymp\log X$. This proves the date and unrestricted
claims. The latter mixture gives Brownian motion with the
same sampling rule (5)–(6) for each endpoint. Subtraction
gives the octave. The normalization by visits follows as
before, since the limiting local time is positive.

For the finite test of [Local descent](local-descent.md), LD (4),
with $s=2d$, use the weights there normalized to probability
and any fixed set of terminal values of positive $\xi$ mass.
At or above the transition, meaning $L-l_d$ bounded below
in CD (2), (2)–(4) hold with $z=0$ and small exponential
odd moduli as in (1). This follows as in PP §5.2. At each
fixed minimum the no-failure event has a positive lower
probability and preserves (4) by independence from the CD
measures in the band, or by its probability tending to one
above the band. The weight apart from constants is the bounded
continuous function $1/v(x)$ of the terminal coordinate
$v(x)=x3^d2^{-s}/a$. The tail in LD (9) handles the other
terminal values. On $\mathcal D_d$ the restriction FCL (4)
on **all** subintervals also preserves (2)–(4) by its
probability tending to one.

### 8.2. High candidates at the first failed descent test

There is a related conclusion when $s$ is selected by the
finite test, which looks ahead by $L$ steps. In this
subsection redefine
$$
 h(v)=\inf\{j\ge1:T^jv<v\},\qquad
 s=r_L(x)=\min\{i\ge0:h(T^ix)>L\},\qquad a=T^s x,\quad d=u_s .
$$
The candidate $a$ need not be a global minimum. Prescribe
$s,d$ as in (1), $L-l_d=O(1)$, and use either high population
of [Stopped local time](stopped-local-time.md), SLT §1.
One has either $Y\le a<2Y$ or $1\le x\le X$ with
$H=X3^d2^{-s}$. In the two cases respectively
$R=Y$ or $R=H$ satisfies
$\exp(c_0s^\delta)\le R\le \exp(Gs)$ with fixed $0<\delta<1$,
$c_0,G>0$. Choose one starting class modulo an odd
$Q\le e^{\kappa s}$ with $\kappa$ sufficiently small depending
on the fixed parameters.

On both populations (2)–(4) hold for visits strictly before
$s$. For every fixed bounded continuous test $f$ of the four
coordinates $\mathcal Y_s$ in (4) with limiting vector
$\mathcal Y_z$,
$$
       \sum_{a_0\ge1}\left|\mathbb E\left[
           \mathbf1_{\{a=a_0\}}\big(f(\mathcal Y_s)
                         -\mathbb E f(\mathcal Y_z)\big)\right]\right|
                                                  \longrightarrow0 .
 \tag{23}
$$
The following conditional forms specify the role of the
terminal string. In each, a fixed probability exponent $B>0$
may enter the choice of $\kappa$.

1. Condition further on **any** set of candidates of probability
   at least $s^{-B}$. For any fixed $0<\epsilon<1/4$, (4)
   and (23) hold if $\mathcal N_s$ uses just
   $i<s-\lceil s^\epsilon\rceil$. The maximum in (2)–(3)
   uses the same shorter range and the denominator can still
   be $V_s$. The shortening can be omitted if
   $|2d-s|>s^\epsilon+1$ eventually, or if $B<1/2$.
2. In the input-bound case, condition instead on any event
   of probability at least $s^{-B}$ determined by the two
   clocks and global minimum from $a$. Then (2)–(4) hold
   **without shortening for every fixed $B$**. In (23) one
   can retain the triple of those data in place of $a$.
   More generally this applies to the observation in
   [Restart clocks](restart-clocks.md), ReC (12), which
   keeps an initial part of the bits from $a$ and its later
   endpoint as specified there, with the length constant
   sufficiently small depending on $B$.

Here is the proof. The projection in [Candidate law](candidate-law.md),
CL (9), and hence SLT (6), ReC (11)–(12) allow the additional
factors (18) with scale $s$. Indeed in CL §2.2 a group of
$N$ free letters uses PP (3) with length parameter a fixed
multiple of $N$, where $s^\eta\ll N\le s$ for fixed
$\eta>0$. Its window radius is $O_\eta(\log N)$ and $s$
is at least a fixed positive multiple of that length parameter.
All crossing factors are fixed by the boundary bits, times
and heights in CL §2.3. The proof of §6 thus gives exactly
the same arbitrary inverse power errors. In ReC the subsequent
steps use just the bound by the unweighted density and the
summed absolute estimate of CL. No further property of the
new factors is needed.

As in SLT §2.2 take $0<\eta<\min(\epsilon,\delta,1/4)$,
$q=\lfloor s^\eta\rfloor+
\lfloor\zeta\lfloor s^\eta\rfloor\rfloor$ with its fixed
$\zeta>0$. Disclose the first $q$ reverse letters of the
reference string and discard their totals $u>3q$ and the
record discrepancies there as in that subsection. Even after
the conditioning in item 1 the loss tends to zero faster than
any requested inverse power by the summed mass bound and
the geometric tails. For each retained word the preceding
bridge has length $s-u$ with $d-q$ ones. The checks crossing
the join use its last $L$ bits. The other earlier barriers
involving these last bits cost $O(Lp_L)=o(1)$ uniformly
before the checks. The total passing probability in this
preceding bridge is bounded below uniformly by SLT (7a).

Freeze these last $L$ bits. On the bridge of length $s-u-L$
the endpoint remains central with limit $z$. The reference
version of (4), including independence from the CD measures,
applies uniformly by subsequences. Requiring no internal
positive barrier preserves the limit by the empty-process
event, as in SLT §4. Changes of the time scale by $O(q+L)$
steps and of the height denominator by the ratio of the
square roots give the same limit. For the compact measure
this follows from (13), uniform continuity away from height
zero in the original coordinates, and (14)–(15) for the small
heights. The omitted tail of the preceding bridge of length
at most $\lceil s^\epsilon\rceil$ is negligible by (13).
For the path, local time and centered count the omitted
increments are deterministically $O(s^{\epsilon-1/4})$ or
smaller. Average with the crossing checks as in SLT §4,
using their probability bound. The errors are uniform
on these preceding bridges. Positivity thus permits absolute
values before summing over terminal integers.

Apply the extended SLT (6) to the transforms (22) and the
two path characteristic functions, with an error exponent
larger than $B$. Truncation of the past and restoration
of the true marks are justified by SLT §3.1. More explicitly,
failure of exponential multiplier decay on some interval
of a sufficiently large logarithmic length is a union of
$O(s)$ local tests. In the full reference measure summed over
$a_0$, the density against the ordinary bridge is bounded by
a constant, by the Chinese remainder estimate CL (12) and
ReC (9). Before division by the conditioning probability we
can therefore bound the exceptional probability by an arbitrarily
high inverse power, then transfer each local test and sum.
The deterministic block argument of SLT §3.1 gives (16)
on the remaining strings, with any fixed power required.
The threshold estimate of that subsection works the same
way. The first $k$ positions can also be retained by using
the analogous local factor with just its available past,
or omitted on the shortened preceding bridges by their
vanishing mass. For the former option, (20)–(21) apply
at each shorter past length without change.

This proves convergence of the transforms of the compact
measure on the shortened range, also with terminal weights
in $[0,1]$. Constant tests approaching zero give tightness
of the mass, by convergence of its Laplace transforms.
Apply the uniqueness argument of §7 and the weighted
subprobability argument of SLT §4 to get (23) for the
shortened process. The clocks converge with the field
as before. The shortening costs at most $O(s^{\epsilon-1/2})$
in the rescaled visit count. When $|2d-s|>s^\epsilon+1$
there is no visit in the omitted part, since the walk steps
have absolute value one.

If $B<1/2$, take the shortening exponent smaller than
$1/2-B$. At any one of the last $\lceil s^\epsilon\rceil$
positions the expected weight of the truncated correction
on the unconditioned reference bridge is $O(s^{-1/2})$ by
(14) and the bounded likelihood ratio on $k$ bits, even
omitting the level restriction. The same bound holds in
the summed reference measure by the preceding domination.
Use the local tests of SLT (6) separately at each position,
then pay the factor $s^B$ for conditioning. The expected
omitted weight is $O(s^{B+\epsilon-1/2})+o(1)=o(1)$ for
the truncated observations. Equation (16) recovers the
full process in probability. This proves item 1, including
(23) on the full unconditioned populations.

Finally for item 2, ReC (12) compares the joint weighted
mass at every value of its continuation observation with
the product of a common continuation law and
$$
            \frac{\bar\rho_F}{\bar\rho_1}
                           =\mathbb E_*[F\mid\mathcal G]
$$
for the whole initial string. Here $\mathcal G$ is the
record and no-barrier event of CL (6). The sum of absolute
errors can be made $O(s^{-D})$ for $D>B+2$, simultaneously
for each fixed transform used above. The conditional reference
law on $\mathcal G$ has the full limit already proved. Indeed
its density is bounded relative to the reference bridge by
ReC (9), so (13) restores its end after the preceding-bridge
argument. Transfer the transforms **on the whole interval**
with ReC (12), divide by the observed event probability
and use the same local exceptional estimates. The weighted
subprobability argument now gives (23) with the indicated
continuation data. This proves item 2. No full unshortened
comparison at an arbitrary single terminal integer is implied.

The weak limits for the high populations in SLT §6 also
extend to the additional coordinate in (4), by (23) and
the same bounded-test mixtures. In particular on early
candidate dates the path in (5) is standard Brownian motion.
On the high part of a central candidate date it is Brownian
motion conditioned to end above the specified standardized
date parameter. With the logarithmic weights of SLT §6.2
it is the bridge to zero independent of the limiting
logarithmic candidate height. The visit normalization in
(2) gives the same law in all three cases.

## 9. Sources and scope

The tail input FM (20) is proved directly for this recursion
in [Fourth-root moments](fourth-root-moments.md), §7.
For the general renewal method see
[C. M. Goldie, *Implicit Renewal Theory and Tails of Solutions
of Random Equations*](https://doi.org/10.1214/aoap/1177005985),
*Annals of Applied Probability* **1** (1991), 126–166.
For the published origin of the parity mixing method see
[T. Tao, *Almost all orbits of the Collatz map attain almost
bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12. The
Collatz-specific transfers and the other process limits
used here are mathematical arguments in the linked companion
manuscripts. This note does not assert bibliographic priority.

The point process in (4) describes extremes on one prescribed
level, here zero. Its weak convergence does not entail
convergence of the unbounded moments of the maximum. No
uniform prediction of the errors on all trajectories or
conclusion about the existence of exceptional orbits follows.
