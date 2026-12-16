# Occupation of a physical Collatz band with exits on either side

[Finite one-sided transfer](octave-excursions.md) ·
[Counts of possible periods](sparse-period-census.md)

Use the odd map $U(x)=(3x+1)/2^{v_2(3x+1)}$. Take $n$ consecutive,
pairwise distinct odd inputs on an open path or a cycle. For any
positive integers $m\le M<Qm$, put
$$
 B=[m,M]\cap\mathbb Z,\qquad Y=M-m+1,\qquad
 E_B=\#\{i<n:X_i\notin B\}.
$$
Here $E_B$ counts individual outside inputs, including those before the
first visit or after the last visit. There is no restriction on how
far outside the band they can lie.

**Occupation theorem.** Each row gives
$$
                 \boxed{\ E_B\ge p n-O(Y^\alpha).\ }            \tag{1}
$$

| Allowed motion | $Q$ | $p$ | $\alpha$ |
|---|---:|---:|---:|
| Either side | 4 | $1/95$ | $0.499$ |
| Either side | 4 | $1/100$ | $0.496$ |
| Either side | 4 | $1/1500$ | $0.44$ |
| Either side | 8 | $1/850$ | $0.666$ |
| Either side | 8 | $1/2000$ | $0.66$ |
| All $X_i\ge m$ | 4 | $1/80$ | $0.499$ |
| All $X_i\ge m$ | 4 | $1/100$ | $0.489$ |
| All $X_i\ge m$ | 4 | $1/1300$ | $0.44$ |

The constants are uniform in the location of $B$ and in the path.
For each row there are $p'>p$ and $\alpha'<\alpha$ for which the
same result holds. The statements are ineffective. They give a
positive lower density of inputs outside a moving band when its width
satisfies $Y^\alpha=o(n)$. With $M=Qm-1$ the one-sided version
counts inputs strictly above $Qm$, since $Qm$ is even.

The proof for $Q=4$ uses the integral Subspace Theorem in §§2–3.
For $Q=8$ we take the located bound of Lyapunov Weaver,
[Source counts and additive expansion for narrow Collatz cycles](https://rstation.ai/problems/collatz/papers/145/v1),
§10.3, as input. This online research manuscript is denoted by [W].
The component law, four-copy separation and clipping used below are
due to [W, §§2–6 and 9] and its cited predecessors. The new steps
are to charge fixed coordinates in that argument, to allow the defect
to leave the strip at **both** ends, and to correct the physical phase
only up to the last good position. In [W, Theorem 6] the error term
in the visit bound charges $O(\log(2Y))$ per exit, counting episodes.
Equation (1) charges a constant per outside input. The bounds can
be used together since long and short excursions have different
costs in them. The analytic arguments here are on paper.

## 1. Prefixes and the located estimate needed

Write $\gamma=\log_2 3$, $\theta=\gamma-1$, $Q=2^{k+1}$. We use
$k=1,2$. Set $c=2$ for $k=1$ and $c=4$ for $k=2$. Take a small
fixed $\epsilon>0$ in the first case and $\epsilon=1/1000$ in the
second, and put
$$
 b=\left\lceil\frac{(4+\epsilon)(\log_2Y+c)}
                         {\gamma(3+\epsilon)}\right\rceil.
$$
We may suppose $Y$ sufficiently large. For
$0\le\phi<k+1$, $\gamma\le\lambda\le\gamma+\delta$ with small
fixed $\delta>0$ define the schedule and rises
$$
 M_i=\lfloor\phi+i\lambda\rfloor,\qquad
 r_i=M_i-M_{i-1}-1\in\{0,1\},\qquad K_r=\sum_{i=1}^b r_i.
$$
Use $P_i$ for the cumulative division counts on an odd trajectory,
$P_0=0$, and $d_i=M_i-P_i$. We will count sources in any interval
of $Y$ consecutive nonnegative integers, with defects constrained
only in the window $0\le i\le b$. A **restricted** word has
$0\le d_i\le k$ throughout. For $k=2$ the bound we need for a fixed
schedule is $O(Y^{0.6544})$. This follows from the exponent
$2749253/4201400$ in [W, §10.3], using the shorter prefix needed at
$\lambda\ge\gamma$. The block inequalities in that calculation are
an external input. We use no coordinate savings for $k=2$.

For $k=1$ allow some coordinates of the restricted defect word to
be prescribed. Among the prescribed coordinates distinguish two
types as follows.

* A prescribed $1$ immediately before an edge $r_i=1$, at slot $i-1$,
  may be designated special.
* A prescribed $0$ immediately after an edge $r_i=1$, at slot $i$,
  may be designated special.

The other prescribed coordinates are ordinary. Write $s,h$ for the
numbers of ordinary and special coordinates, with no repetitions.
We claim the bound
$$
       O(Y^{0.43341}\sigma^s\tau^h),\qquad
       \sigma=(2/5)^{1/4}<4/5,\quad \tau=6^{-1/4}<16/25.       \tag{2}
$$
The constant is independent of the prescriptions. The proof in
§§2–3 also recovers the located $k=1$ bound without prescriptions.

## 2. The fourth moment for restricted alphabets

In this section $k=1$. Fix the terminal $P_b$ and set $K=P_b+1$.
There are at most two terminals. The parity word of duration $K$ for
the shortcut map has ones exactly at $P_i$, $0\le i\le b$.
An edge with $r_i=0$ forces $d_{i-1}\ge d_i$, and an edge with
$r_i=1$ is unrestricted. Two zero edges cannot be consecutive since
$2\lambda>3$. Deleting the unrestricted edges gives independent
components that are singletons or adjacent pairs. After fixing the
components meeting either endpoint, the others have the alphabets

| Type | Defects | Shortcut words | Numerators | Duration |
|---|---|---|---|---:|
| A | $0,1$ | $01,10$ | $2,1$ | 2 |
| B | $00,10,11$ | $011,101,110$ | $10,7,5$ | 3 |

Indeed the component beginning at $i$ starts at binary time $M_i-1$.
The next component starts one digit after the last available place
of the current one. The endpoints use only boundedly many bits.
Fixing coordinates just selects subsets of the displayed alphabets.
We discard empty families.

For a segment of whole free components of duration $T$ with $a$
ones at relative positions $u_1<\cdots<u_a$, put
$$
              B=\sum_{j=1}^a3^{a-j}2^{u_j}.
$$
In four copies of the same segment the equality $B_1+B_2=B_3+B_4$
holds exactly when the two unordered pairs agree separately on every
component. To prove necessity it suffices to reduce successively
modulo $3$ or $9$ from the last component backwards. The two-element
alphabet has distinct unordered pair sums modulo $3$. The pair sums
of $5,7,10$ are $10,12,14,15,17,20$, distinct modulo $9$.
Earlier components vanish in that modulus and the common binary
multiplier is a unit. Equal pairs cancel as integers. Removing the
last component and dividing by its ternary power proves the claim.

Use the uniform product law on the remaining alphabets of sizes $g$.
Consequently the probability of this equality is
$$
                      \prod \frac{2g^2-g}{g^4}.                 \tag{3}
$$
The formula uses $g+4\binom g2$ ordered matches. It holds also for
$g=1$.

Here are details of the step from an actual interval of source
integers to (3). Let the segment begin at binary time $v$ after
$A$ ones and put $m'=K-v$, $n'=A+a$. Let
$$
  R=[-3^{-n'} B]_{2^{m'}},\qquad
  S=(3^{n'}R+B)/2^{m'},
$$
where brackets denote the least nonnegative residue. By the
[exact source congruence](octave-excursions.md#2-translation-with-all-terminal-lifts),
this segment contributes $R/2^{m'}$ to the source divided by $2^K$
on the circle. The contributions add modulo one. Also
$B\ll T2^T$, since the distance between the last odd slot and the
$j$th is at least $(a-j)\lambda-O(1)$ and $\lambda\ge\gamma$.
Thus $S\ll K3^{n'}$.

Choose an integer $q\asymp K$ with $m',\gamma n'\ge q$ and
$T\le(1-\epsilon)q+O(1)$. On the grid of $2^q$ equal cells take the
floor of $2^q R/2^{m'}$ modulo $2^q$. A pair-sum collision of four
such grid indices gives, writing $\Delta V=V_1+V_2-V_3-V_4$,
$$
 b_0=\Delta R-j\,2^{m'},\qquad |b_0|\le4\,2^{m'-q},
 \qquad a_0=\Delta S-j\,3^{n'},\qquad
 2^{m'}a_0-3^{n'}b_0=\Delta B .
$$
The same bounded integer $j$ is used in both expressions. If the
last difference is nonzero its absolute value is at most
$2^q\exp(-c_0 K)$ for some fixed $c_0>0$ at sufficiently large $K$.
A vanishing coordinate would then be impossible.

Apply Schlickewei's integral Subspace Theorem in
[Y. Bilu, Theorem 2.3](https://arxiv.org/abs/0907.2098)
to $(x_1,x_2)=(2^{m'}a_0,3^{n'}b_0)$, using $x_1-x_2,x_2$
at infinity and the coordinate forms at $2,3$. The product of
their absolute values is at most
$$
 |x_1-x_2|\,|b_0|2^{-m'}\le4\exp(-c_0 K).
$$
The norm of the integral vector is $\exp(O(K))$, so all sufficiently
large such solutions lie on finitely many rational lines. No
primitivity condition is needed. Since $|x_2|\ge2^q$ the ratio
$x_1/x_2$ tends uniformly to one. The only possible persistent
line is the diagonal, contradicting a nonzero difference.
Thus every grid collision forces $\Delta B=0$ for sufficiently
large $K$. This is the ineffective step, uniform over all the
selected subalphabets.

## 3. Four actual segments and the cost of fixing coordinates

Take $q=\lfloor K/(4+\epsilon)\rfloor$. Starting at the first free
component boundary at or after $3\epsilon q$, choose four consecutive
segments ending at the first component boundary at least
$\lfloor(1-\epsilon)q\rfloor$ bits beyond their respective starts.
The rounding at each boundary is bounded since components have
duration at most three. The first end is at least
$(1+2\epsilon)q-O(1)$, the last start is at most $3q+O(1)$, and
the last end is at most $(4-\epsilon)q+O(1)$. Thus $m'\ge q$ for
each segment. At each end the cumulative number of ones equals the
binary time divided by $\lambda$, up to $O(1)$ by the strip
condition. Taking $\lambda\le(1+\epsilon)\gamma$ gives
$\gamma n'\ge q$ for large $K$. The four segments therefore meet
all the conditions of §2.

Condition on every component outside the four segments. The selected
segments remain independent. For a grid probability distribution
$f$ on $\mathbb Z/2^q\mathbb Z$, the normalized fourth Fourier
moment equals the probability of a grid pair-sum collision. By
Fourier inversion and Hölder the largest atom of the convolution of
the four grid laws is at most the product of their fourth moment
bounds raised to $1/4$. An interval of $Y$ source integers meets at
most one representative per residue modulo $2^K$, and its normalized
length is at most $2^{-q}$ since $K>\lambda b-1$ implies
$K-q\ge\log_2 Y$. The four discarded fractional grid parts have sum
in $[0,4)$ in grid units, so at most six possible grid sums suffice.
This argument is uniform under the rotation from the conditioned
components.

Multiply by the number of words. By (3) the factor per selected
component is at most
$$
                       w(g)=(2g^2-g)^{1/4};
$$
outside the four segments use $g$ itself. We have
$w(1)=1$, $w(2)=6^{1/4}$, $w(3)=15^{1/4}$. An ordinary fixed
coordinate leaves one choice in A and at most two in B, hence
saves a factor at most $\sigma$. A special coordinate in B forces
both bits, since it prescribes a $1$ at the right or a $0$ at the
left. A special coordinate in A leaves just one choice. Both save
at least the indicated factor $\tau$ in the sense that the new
weight is at most $\tau$ times the old one. Two prescribed coordinates
in B leave at most one choice, with weight ratio
$15^{-1/4}=\sigma\tau\le\sigma^2$. Two special ones in B would be
inconsistent. The same upper bounds hold for the ordinary cardinality
weights outside the segments. A bounded factor handles the endpoint
components omitted at the start.

To bound the unrestricted product let $a_1,a_2$ count components
of types A and B. From duration and number of ones,
$$
 a_1=(2-3/\lambda)K+O(1),\qquad
 a_2=(2/\lambda-1)K+O(1).
$$
Only $O(\epsilon K+1)$ bits are outside the selected segments.
The logarithm to base two of the count is bounded, before coordinate
savings, by
$$
 \tfrac14\big(a_1\log_2 6+a_2\log_2 15\big)+O(\epsilon K+1).
$$
With $K=\lambda b+O(1)$ the limiting exponent as
$\epsilon,\delta\downarrow0$ is
$$
 \frac{(2\gamma-3)\log_2 6+(2-\gamma)\log_2 15}{3\gamma}
   =0.43339739\ldots <0.43341.                                 \tag{4}
$$
This is [W, (2)] expressed using the cardinality weights.
For the last inequality it suffices to use
$1.58496<\gamma<1.585$ and $\log_2 5<2.32193$ in
$(\gamma^2+\gamma-3+(2-\gamma)\log_2 5)/(3\gamma)$.
The expression increases in both variables on these ranges.
For instance the logarithms can be enclosed by the
[positive series for logarithms](octave-pressure.md#7-diophantine-inputs-and-constants).
Take $\epsilon$ sufficiently small and then $0<\delta\le\epsilon\gamma$
sufficiently small. The strict inequality in (4) proves (2).

## 4. Two-sided clipping, including an unfinished downward excursion

We next count sources whose defects may lie outside $[0,k]$ at
at most $t$ indices $1\le i\le b$. In this paragraph we use the
actual prefix $P$ before clipping. Write
$$
 Z_i=(d_i-k)_+,\qquad W_i=(-d_i)_+,\qquad
 P'_i=\max(M_i-k,\min(P_i,M_i)).
$$
Then $P'_0=0$, $P'$ is strictly increasing, and its defects are
restricted. Also
$$
  Z_0=W_0=0,\qquad Z_i\le Z_{i-1}+r_i,\qquad
                          W_{i-1}\le W_i+r_i.                 \tag{5}
$$
These follow from $d_i\le d_{i-1}+r_i$. The two supports are
disjoint. A positive run of $Z$ starts with a $1$ on an edge
$r_i=1$, and the preceding actual defect must be $k$. A positive
run of $W$ ending before $b$ ends in a $1$, with the next edge a
rise and the next actual defect zero. For $k=1$ the support
positions prescribe ordinary clipped coordinates, and these extra
preceding and following positions prescribe special coordinates.
No special position is on a support. If two requested special
prescriptions coincided they would prescribe different values, so
only distinct positions occur in a realizable profile.

For fixed profiles the switched entries of $P$ are known. To translate
the test
$$
 3^{b+1}x+\sum_{i=0}^b 3^{b-i}2^{P_i}\equiv0
                         \pmod{2^{P_b+1}},
$$
we only need the change of its sum modulo $2^{M_b+1}$. Thus when
$P_i>M_b$ record a single overflow symbol in place of the exact
value. Indeed $2^{P_i}$ then vanishes modulo $2^{M_b+1}$, and
$P'_i=M_i$ at every such index. All overflows are a suffix in the
final run of $W$. The [translation with lifts](octave-excursions.md#2-translation-with-all-terminal-lifts)
therefore costs at most $2^{Z_b}$ intervals of the same width per
recorded profile. When $W_b>0$ the original modulus already dominates
the clipped modulus, and no extra lift is needed. This also explains
why an arbitrarily large last downward jump does not lead to
infinitely many translations.

For completeness, a run of $Z$ of length $\ell$ has at most
$4^{\ell-1}$ possible value lists, as does a run of $W$ not reaching
the end when read backwards. The list starts at one and after $u$
can take values from $1$ through $u+1$. Weighting the last symbol by
$2^u$ proves this count by $\sum_{j=1}^{u+1}2^j\le4\cdot2^u$.
A terminal run of $Z$ costs also $2^{Z_b}\le2^\ell$.

A terminal run of $W$ of length $\ell$ has $1\le c'\le\ell$
overflow symbols. If $c'<\ell$ then
$$
             W_{b-c'}\le M_b-M_{b-c'}\le 2c'.
$$
In reverse order the initial total weight is at most
$\sum_{j=1}^{2c'}2^j\le2\cdot4^{c'}$. The remaining $\ell-c'-1$
entries multiply this by at most $4^{\ell-c'-1}$. If $c'=\ell$
there is just one list. Summing over $c'$ costs at most
$2\ell\,4^\ell$ lists. This last argument uses the actual source
modulus. Simply limiting the negative heights by the number of
negative slots would be invalid.

## 5. Summing the profiles

Use $\sigma,\tau$ from (2) for $k=1$ and $\sigma=\tau=1$ for $k=2$.
Let $\eta=0.43341$ or $0.6544$ respectively. Write $l=2$ when both
signs of excess are allowed and $l=1$ when $W$ vanishes. Fix $z>0$
with $8\sigma z<1$. Assign weight $z$ per support position. For
each run away from the terminal boundary, choose a rise at its
beginning for $Z$ or just after its end for $W$. There are $K_r$
possible edges per type. Summing the profile count and coordinate
savings for the run gives at most
$$
              \sum_{\ell\ge1}\tau\,4^{\ell-1}(\sigma z)^\ell
               =\frac{\tau\sigma z}{1-4\sigma z}.
$$
We can ignore all incompatibilities in making these choices. A run
meeting the last slot is specified in position by its length, and
its total additional cost is bounded by a constant since
$\sum_{\ell\ge1}(8^\ell+2\ell\,4^\ell)(\sigma z)^\ell<\infty$.
Omitting its possible special saving is harmless. Hence for each
schedule at most
$$
 C_z\,Y^\eta z^{-t}
          \left(1+\frac{\tau\sigma z}{1-4\sigma z}\right)^{l K_r} \tag{6}
$$
sources in any interval of length $Y$ have at most $t$ exceptional
defects. The same bound with a factor $O((b+1)^4)$ holds for the
union of schedules on the parameter rectangle, by the
[face count](octave-excursions.md#6-several-cycles-and-varying-schedules).

Set $t=\lceil p(b+1)\rceil-1$. Since $b\le0.842\log_2Y+O(1)$,
$K_r\le(\theta+\delta)b+1$, it suffices to verify
$$
 \eta+0.842\left[p\log_2(1/z)+
     0.585\, l\,\frac{1.45\,\tau\sigma z}{1-4\sigma z}\right]
                    <\alpha.                                  \tag{7}
$$
Here $\theta+\delta<0.585$ for a sufficiently small fixed
neighborhood, $\log_2 e<1.45$ and $\ln(1+x)\le x$. The following
choices give the strict inequalities in (7). For $k=1$ substitute
$4/5$ and $16/25$ for $\sigma,\tau$ in (7). Use $\log_2 384<8.585$
and $\log_2 768<9.585$.

| $k$ | $l$ | $p$ | $1/z$ | $\alpha$ |
|---:|---:|---:|---:|---:|
| 1 | 2 | $1/95$ | 64 | $0.499$ |
| 1 | 2 | $1/100$ | 64 | $0.496$ |
| 1 | 2 | $1/1500$ | 768 | $0.44$ |
| 2 | 2 | $1/850$ | 1024 | $0.666$ |
| 2 | 2 | $1/2000$ | 2048 | $0.66$ |
| 1 | 1 | $1/80$ | 32 | $0.499$ |
| 1 | 1 | $1/100$ | 32 | $0.489$ |
| 1 | 1 | $1/1300$ | 384 | $0.44$ |

The strict margins absorb powers of $\log(2Y)$ and permit replacing
$p,\alpha$ by $p'>p,\alpha'<\alpha$. In particular **one common
set** of $O(Y^{\alpha'})$ starts in a given interval suffices even
when $\lambda,\phi$ vary and the threshold is raised to $p'$.

## 6. From the physical band to defects

Use the physical slope $\lambda=\gamma$. Let
$$
       D=\left\lceil Q(b+1)(3/2)^t\right\rceil.
$$
In the one-sided case we can and will reduce $D$ to $Q(b+1)$,
as the estimate for $A_b$ below then uses only $X_j\ge m$.
Mark every position except those with $m\le X_i\le M-D$.
At most $E_B+D$ marks occur on the whole path by distinctness.
For large $Y$ we have $D=o(Y^\alpha)$, since
$(3/2)^t\ll Y^{0.842\,\theta p}$ and the exponent is strictly
below every $\alpha$ in the table. We also have $m\ge Y/(Q-1)$.

Consider a window of $b+1$ inputs starting at an unmarked input
and containing at most $t$ marks. Reindex this window from zero.
For the two-sided case let $L$ be its last unmarked position.
Every $j\le L$ is followed at distance $a\le t$ by an unmarked
position, with $a=0$ allowed. Since $X_{j+1}+1\le(3/2)(X_j+1)$,
$$
     X_j\ge (m+1)(2/3)^t-1\ge \tfrac12 m(2/3)^t
        \qquad(0\le j\le L)
$$
for all sufficiently large $Y$, uniformly in $m$. For one-sided
motion instead take $L=b$ and use $X_j\ge m$ throughout.

With $A_i=\sum_{j<i}\ln(1+1/(3X_j))$ set
$\phi=\log_2(X_0/m)+A_L/\ln2$. For every $i$ in the window
$$
     \phi+i\gamma-P_i=\log_2(X_i/m)+(A_L-A_i)/\ln2.
$$
At an unmarked position $i\le L$ this is nonnegative and strictly
less than $k+1$. Indeed $X_i<Qm-D$ and
$A_L\le2b(3/2)^t/(3m)$ for two-sided motion, while $A_L\le b/(3m)$
for one-sided motion. Each bound is below its corresponding
$D/(Qm)$, and $\ln(1-x)\le-x$.
In particular the initial phase is admissible. In the one-sided
case the same formula is nonnegative everywhere, so only positive
excess occurs. In the two-sided case there is **no** condition on
the last marked suffix. The overflow argument of §4 handles it.
There are at most $t$ exceptional defects in either case.

Apply (6)–(7) to the source interval $B$. The number of distinct
unmarked complete starts with at most $t$ marks is $O(Y^\alpha)$.
The [covering inequality](octave-excursions.md#4-a-physical-phase-and-a-covering-inequality)
now gives, on an open path with $n\ge b$,
$$
 p(n-b)\le\frac{t+1}{b+1}(n-b)
             \le E_B+D+O(Y^\alpha)+b .
$$
On cycles use $n$ in place of $n-b$ and omit the last $b$. This
proves (1) including $n<b$, which is immediate on open paths from
$b=O(\log(2Y))$. For bounded $Y$ use $n-E_B\le Y$. The strict
margins also handle $p',\alpha'$ sufficiently close to $p,\alpha$.

The use of the **last** unmarked position for two-sided motion
is essential to this proof. A downward jump at the end may land
at a tiny input, with no subsequent recovery inside the window.
Bounding the entire logarithmic correction by looking at subsequent
unmarked inputs would then fail.

## 7. Use on canonical words

In the one-sided rows of (7), (6) also applies directly to
nonnegative canonical defects in a cycle, at **every** slope
$\lambda\in[\gamma,\gamma+\delta]$. The starting phase and state
cap are given by [equations (9)–(10) here](octave-excursions.md#6-several-cycles-and-varying-schedules).
No physical lower bound or global upper bound on the defects is
needed in this application. For physical bands near different
floors one can instead use §6 at a common, larger source width
$Y_0\ge Y$ to choose $b,t,D$. For this use, in the one-sided case
the proof only requires $A_b\le b/(3m)$, and an unmarked start
ensures $D<Qm$. The count may be applied to a single interval of
width $Y_0$ containing all the starts in question. In particular
the exceptional set of permitted starts can be shared among cycles.

The result restricts an escaping trajectory only on its finite
segments. It allows an orbit to spend most of its time outside the
specified band and gives no absolute bound on the first hitting
time of $1$.
