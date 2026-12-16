# Exact Collatz clocks with control of every subinterval

Write $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$.
One shortcut costs one ordinary step plus one more for an odd input.
Put $R=4/3$ and $b(x)=\lceil\log_R x\rceil$. All unmarked logarithms
are natural. A unit means a positive integer prime to three.

## Result

For every sufficiently large $d$ there are at least

$$
 c\,\frac{R^d}{\sqrt d}
 \tag{1}
$$

distinct units $x$ in $((15/16)R^d,R^d)$ whose **first** visit to 1
takes $2d$ shortcuts, including $d$ odd inputs, hence exactly $3b(x)=3d$
ordinary steps. In each such path **every** interval of $\ell$ shortcuts
containing $r$ odd inputs satisfies

$$
 |2r-\ell|\le C\big(\sqrt{\ell\log(d+2)}+\log(d+2)\big).
 \tag{2}
$$

In particular $3^r2^{-\ell}\le1/2$ on every interval of length at least
$C_1\log(d+2)$, as required by the [parallel test](balanced-clock.md).
Every large $[X,2X)$ contains $\gg X/\sqrt{\log X}$ of these units at
one common pair of clocks. Take the largest $d$ with $R^d<2X$.

Here is a more precise statement. Fix $H>0$. For each unit $y$, large
$d$ and integer $t$ with $|t-2d|\le C_0\sqrt d$ for fixed $C_0$, we
construct a single family $\mathcal F_{d,t}(y)$ of positive starts.
The family may include multiples of three. All its paths first reach
$y$ from strictly above in both maps, at $t$ shortcuts, $d$ odd inputs
and $t+d$ ordinary steps. They satisfy (2) and

$$
 0<y-3^d2^{-t}x<1/16.
 \tag{3}
$$

There is a function $c(y)$ bounded above and bounded away from zero,
independently of $y$, such that, uniformly for these parameters and
all residue classes $a\bmod Q$ with $Q=2^i3^b$ and $i,b\le H\log_2(d+2)$,

$$
 \#\{x\in\mathcal F_{d,t}(y):x\equiv a\bmod Q\}
 =
 \big(c(y)+o(1)\big)
 \frac{2^t}{3^d Q\sqrt d}
 \exp\left(-\frac{(t-2d)^2}{4d}\right).
 \tag{4}
$$

The same assertion holds for **arbitrary** positive $Q$ with
$v_2(Q)\le H\log_2(d+2)$ and $\log(Q/2^{v_2(Q)})\le\kappa d$
for some absolute $\kappa>0$, using (12)–(13) of the separate
[mixed-modulus argument](mixed-moduli.md) with $B=4$.
In both statements the family is independent of the modulus. To count
only units, keep the classes $a\not\equiv0\bmod3$ if $3\mid Q$.
If $3\nmid Q$, the main term acquires a factor $2/3$ by splitting the
class modulo $3Q$ (take $\kappa$ slightly smaller in advance).
Taking $y=1$, $t=2d$ gives (1).

Formula (4) is an asymptotic for a specified subfamily. It gives a
lower bound for the total number of first arrivals. It does not give
an asymptotic for all such arrivals, a positive proportion at a single
clock, or a general solution of the Collatz problem.

This is a paper proof. The only specialized external estimate needed
throughout the proof of (1) and the binary and ternary version of (4)
is the published nonnegative Fourier majorant in Tao's Proposition 7.3.
The joint estimate below is proved from it. The method and overlapping
results of the earlier manuscripts are discussed at the end.

## 1. The word and the two normalizations

For a word $w=(v_1,\ldots,v_n)$ of positive integers in reverse time
write $S_i=v_1+\cdots+v_i$, $S_0=0$, $S=S_n$, and

$$
 \beta(w)=\sum_{i=1}^n3^{i-1}2^{-S_i},\qquad
 \omega(w)=3^n2^{-S},\qquad
 \Phi_w(z)=\beta(w)+\omega(w)z .
$$

An inverse letter $v$ sends $y$ to $(2^v y-1)/3$. Whenever integral
this is a positive odd predecessor taking exactly $v$ shortcuts to
$y$ with one odd input. This holds even at an even target. A word
is integral at $y$ if and only if $y\equiv\beta(w)\bmod 3^n$.
Reducing modulo 3 gives the first step, and subtracting $2^{-v_1}$
and multiplying by $2^{v_1}/3$ gives the induction. Its endpoint is

$$
 z=2^S3^{-n}(y-\beta(w)).
 \tag{5}
$$

The maps satisfy $\Phi_{uv}=\Phi_u\circ\Phi_v$. The specified forward
path determines the word by reading off consecutive odd departures
and the distance of the last one to the specified endpoint.

Let the letters be independent with $\Pr(v_i=a)=2^{-a}$ for $a\ge1$.
Use $\beta_n$ for the random offset. Put

$$
 \pi_n(s)=\Pr(S_n=s)=2^{-s}\binom{s-1}{n-1}\quad(s\ge n),
$$

with zero elsewhere for $n\ge1$, and $\pi_0$ the unit mass at zero.
We will use the following elementary estimates.

$$
 \sup_s\pi_n(s)\ll n^{-1/2},\qquad
 \pi_n(s)=\frac{\exp(-(s-2n)^2/(4n))}{2\sqrt{\pi n}}(1+o(1))
 \quad\text{if } |s-2n|\le C_0\sqrt n.
 \tag{6}
$$

The asymptotic is uniform by Stirling's formula, using
$\binom{s-1}{n-1}=(n/s)\binom{s}{n}$. Consecutive probabilities have
ratio $s/[2(s-n+1)]$, so the maximum is central. In particular
$\pi_{n-m}(s-a)/\pi_n(s)\to1$ uniformly in this window for bounded
$m,a$. Also

$$
 \Pr(|S_r-2r|>u)\le2\exp(-c\min(u^2/r,u)),\quad r\ge1,\ u>0.
 \tag{7}
$$

Indeed the centered log moment generating function
$-\theta-\log(2-e^\theta)$ is $O(\theta^2)$ near zero. Apply Chernoff
in both directions.

Let $G_q=\mathbb Z/3^q\mathbb Z$ with probability counting measure.
The density of an event involving the offset and clock at depth $q$ is

$$
 F^{n,s}_q(z)=3^q\Pr(\beta_n\equiv z\bmod3^q,\ S_n=s).
$$

It has mean $\pi_n(s)$. We use this normalization even for $q>n$.
Write $D_q=\sum_s F^{q,s}_q$. For $q\le n$ the first $q$ letters
determine $\beta_n\bmod3^q$, so the unconditional density at that
depth is $D_q$. Lift functions from smaller quotients by reduction.
In particular $F^{n,s}_m$ for $m<n$ retains the full length-$n$ total,
rather than the total of the first $m$ letters.

## 2. Joint mixing, including logarithmically many extra digits

For any fixed $A,H'>0$ we have

$$
 \sum_s\|F^{n,s}_{n+h}-F^{n,s}_m\|_1\ll_{A,H'}m^{-A},
 \quad 1\le m\le n,\quad 0\le h\le H'\log(n+2).
 \tag{J}
$$

Here and below the norm uses probability counting measure on the larger
group. The statement for $h=0$ is the averaged joint mixing estimate.
It implies the marginal estimate by the triangle inequality. No
division by a rare slice probability is used.

**Fourier input.** For $N$ letters observed at depth $q$ with
$N\le q\le N+H''\log(N+2)$, every primitive character $\chi$ modulo
$3^q$ and every $|\gamma|\le1$ satisfy

$$
 \left|\mathbb E\big[\chi(\beta_N)\gamma(S_N)\big]\right|
 \ll_{A,H''} N^{-A}.
 \tag{8}
$$

To see this, group positions $2j-1,2j$ in pairs, condition on the pair
sums $b_j$ and on the last singleton if present. This fixes the total.
The contribution of a pair to $\beta_N$ is
$3^{2j-2}2^{-(b_1+\cdots+b_j)}(2^{v_{2j}}+3)$.
The splits of the pairs are then independent. When $b_j=3$ the two
choices have equal probability. Their mean phase has modulus
$|\cos(\pi\theta_j)|$, where $e^{2\pi i\theta_j}$ is the character
at $3^{2j-2}2^{1-(b_1+\cdots+b_j)}$ with
$-1/2<\theta_j\le1/2$. For the small fixed $\varepsilon$ of
[Tao, §7.1, Proposition 7.3](https://arxiv.org/abs/1909.03562v7)
the conditional modulus is bounded by

$$
 \exp\big(-\varepsilon^3
 \#\{j\le N/2:b_j=3,\ |\theta_j|>\varepsilon\}\big).
$$

Extend the independent sequence to $q$ letters. All already completed
pairs are unchanged. There are at most $q-N+1$ additional pairs. Thus
the last display is at most $e^{\varepsilon^3(q-N+1)}$ times the
corresponding length-$q$ expression. The expectation of the latter is
$O_B(q^{-B})$ for every $B$ by Tao's nonnegative estimate. The first
factor is polynomial, so choosing $B$ large proves (8). The marginal
mixing statement alone would not justify keeping $S_N$.

**One digit.** Fix $n\le q\le n+H'\log(n+2)$. We bound the sum of
the $L^1$ differences between depths $q$ and $q-1$ for length $n$ by
$O_A(n^{-A})$. Split the word after $e=\lfloor9n/10\rfloor$ letters.
Keep $17n/10\le S_e\le2n$, $\beta_e\le n^B$ and $S_n\le4n$.
The discarded probability is $O_A(n^{-A})$ for $B>A+1$.
For the clock bounds use (7). For the offset apply Markov's inequality
to $\mathbb E\beta_e=e/3$, since $\mathbb E(3\cdot2^{-v_1})=1$.

For each retained prefix total $a$, its restricted mass on $G_q$
has density $f_a$ satisfying

$$
 \|f_a\|_\infty\le n^B+3^q 2^{-a},\qquad \|f_a\|_1\le1.
 \tag{9}
$$

Indeed the integer numerators $2^a\beta_e$ at fixed $a$ are distinct.
Subtract the final term $3^{e-1}$, read the valuation $a-S_{e-1}$
of the remainder, and continue. They lie in an interval of length
$2^a n^B$ and a single residue class of the offset fixes their
residue modulo $3^q$. Each word has probability $2^{-a}$.
The last term of (9) decays exponentially because
$1.7\log2>\log3$.

For a fixed prefix total $a$ and full total $s\le4n$, the resulting
density has Fourier coefficient at $\chi$ equal to

$$
 \widehat f_a(\chi)\,
 \mathbb E\big[\overline{\chi}(3^e2^{-a}\beta_{n-e})
                   \mathbf 1_{\{S_{n-e}=s-a\}}\big],
$$

using normalized Fourier coefficients and an independent tail.
Subtracting the projection to depth $q-1$ keeps just the primitive
characters. For them the tail character has order $3^{q-e}$, so (8)
bounds the second factor by any inverse power of $n$. By Parseval,
the $L^1$ norm of the difference is at most its $L^2$ norm, bounded by
that factor times $\|f_a\|_2$, which is polynomial by (9). There are
$O(n^2)$ pairs $(a,s)$. The removed positive mass costs at most twice
its probability. This proves the one-digit estimate.

**Projection.** For $1\le j\le n$, the projection of the joint law
at depth $j$ is the length-$j$ law convolved in its total with
$\pi_{n-j}$. This convolution commutes with spatial averaging and
contracts the sum over totals of the $L^1$ norms. Hence the cost from
$j-1$ to $j$ is $O_B(j^{-B})$. Sum these bounds from $m+1$ to $n$,
then the extra one-digit bounds above $n$, taking $B>A+2$. This proves
(J).

## 3. Selected prefixes and a pointwise limit

For a word $w$ of length $e$ and $f$ on $G_q$, let
$\mathcal T_w f$ on $G_{e+q}$ take the value $\omega(w)f(z)$ at
$\Phi_w(z)$ and zero elsewhere. This is well defined because
$\Phi_w$ sends $G_q$ bijectively onto a coset modulo $3^e$ in
$G_{e+q}$. It commutes with lifting, composes by concatenation and
multiplies means by $2^{-S(w)}$.

The following grouped estimate is the weighted residue bound of
El Jaouhari with the clock retained as in Fourier Wren's Lemma 4.3.
If $\mathcal P$ is a set of length-$e$ words with $\beta\le M$,
$\omega\le\Omega$ and totals in a finite set $\mathcal A$, then

$$
 \left\|\sum_{w\in\mathcal P}\mathcal T_w f_{S(w)}\right\|_\infty
 \le(M+3^q\Omega)\sum_{a\in\mathcal A}\|f_a\|_1.
 \tag{10}
$$

For a fixed output representative $y$ and total $a$, the contributing
integers $(y-\beta(w))/\omega(w)$ are distinct by the numerator
argument in (9). They lie in an interval of length $M/\omega(w)$.
At most $1+M/(3^q\omega(w))$ lie in each input class. Multiply by
$\omega(w)$ and sum to get (10).

Choose large fixed constants $K$ and $i_0$, in that order. Define

$$
 L_i=\log(i+2),\qquad U_i(r)=K\big(\sqrt{rL_i}+L_i\big).
$$

For all $m\ge i_0$ let $\mathcal P_m$ be the prefixes obeying

$$
 |S_i-S_h-2(i-h)|\le U_i(i-h)
 \qquad(i_0\le i\le m,\ 0\le h<i).
 \tag{11}
$$

By (7), each specified interval fails with probability at most
$O(i^{-20})$ for sufficiently large $K$. The union bound gives
$\Pr(\mathcal P_m)\ge1/2$ after increasing $i_0$. There are $O(m)$
possible prefix totals and on $\mathcal P_m$

$$
 \beta_m\le M,\qquad
 \omega_m\le\Omega_m=(3/4)^m 2^{U_m(m)}
 \tag{12}
$$

with $M$ independent of $m$. For the first assertion use $S_i\ge i$
for $i<i_0$ and $S_i\ge1.9i$ for $i\ge i_0$, enlarging $i_0$.

For final length $n$, let $m_*=\lfloor9n/10\rfloor$. The selected
event $\mathcal E_n$ requires a prefix in $\mathcal P_{m_*}$.
It also requires every interval of $r$ letters wholly within the
last $n-m_*$ letters to have total within $U_n(r)$ of $2r$.
The event does not depend on an output residue or on the final total.
Every selected word has

$$
 \beta_n\le M+1,\qquad
 |S_i-S_h-2(i-h)|\ll\sqrt{(i-h)L_n}+L_n\quad(0\le h<i\le n).
 \tag{13}
$$

Indeed $\beta(uv)=\beta(u)+\omega(u)\beta(v)$, and
$\beta(v)\le(3/2)^{n-m_*}$ for the last part. Its contribution is
$o(1)$ by (12). For an interval crossing the join, add the two bounds.
The finitely many early intervals are bounded by the constraint at $i_0$.

**Selected limit.** There is a continuous nonnegative function $g$ on
$\mathbb Z_3$ supported on units, with Haar integral at least $1/2$,
such that

$$
 \frac{3^{n+h}}{\pi_n(s)}
 \Pr(\mathcal E_n,\ \beta_n\equiv z\bmod3^{n+h},\ S_n=s)
 =g(z)+o(1)
 \tag{14}
$$

uniformly in integers $z$, $0\le h\le H'\log(n+2)$ and
$|s-2n|\le C_0\sqrt n$ for any fixed $H',C_0$. Equivalently one
can evaluate the right side at any lift of the residue. Here is the
proof, including the estimates that allow conditioning on $s$.

Put $k_m=\lfloor m/16\rfloor$. For $i_0\le m\le m_*$ use

$$
 G^{n,s}_m=\frac{1}{\pi_n(s)}
 \sum_{w\in\mathcal P_m}\mathcal T_w F^{n-m,s-S(w)}_{k_m}.
 \tag{15}
$$

Its values use only the first $m+k_m$ ternary digits. The numerator
is the density of the joint event with the specified prefix constraints
and the **full** total, at this coarser depth. We view functions at
all depths on $\mathbb Z_3$.

**Increasing the depth.** For $m<m_*$ let $D=m+1$.
In (15) first replace $k_m$ by $q=1+k_D$ without selecting another
letter. Write $t'=n-m$. For every remaining total $\tau$,

$$
 F^{t',\tau}_q-F^{t',\tau}_{k_m}
 =\sum_\sigma \pi_{t'-q}(\tau-\sigma)
    \big(F^{q,\sigma}_q-F^{q,\sigma}_{k_m}\big).
 \tag{16}
$$

This is the tail mixture used by Fourier Wren. Here
$t'-q=n-D-k_D\gg n$. The $L^1$ norm in (16) is
$O_A(n^{-1/2}m^{-A})$ by (6) and (J). The bound
$M+3^q\Omega_m=O(1)$ follows from (12). Applying (10) to the
$O(m)$ possible totals and dividing by $\pi_n(s)$ gives a uniform
cost $O_A(m^{1-A})$.

**Rejecting the next letter.** Selecting at $D$ now gives precisely
$G^{n,s}_D$. Put $e=\lfloor9D/10\rfloor$ and take $D$ large enough
that $e\ge i_0$. A previously selected prefix that first fails (11)
at $D$ has a tail after $e$ in an event $\mathcal B_D$ independent
of that earlier prefix, of probability $O(D^{-12})$.
In detail, violations with $h\ge e$ already concern only the tail.
For $h<e$, subtract the bound at $(h,e)$ from the violated bound
at $(h,D)$. The absolute centered sum of the last $D-e$ letters must
exceed

$$
 U_D(D-h)-U_e(e-h)
 \ \ge\ K\sqrt{L_D}
       \big(\sqrt{D-h}-\sqrt{e-h}\big)
 \ \ge\ \frac K{20}\sqrt{D L_D}.
$$

The last inequality uses $D-e\ge D/10$. Include this deviation and
the violations with $h\ge e$ in $\mathcal B_D$. Estimate (7) and a
union bound prove the stated cost with $K$ large. No independence of
the first failure from the prefix is being assumed. The tail event
only needs to contain that failure for every eligible prefix.

Drop all constraints after $e$ except $\mathcal B_D$ to majorize
the discarded density. The required tail depth is now
$q'=D-e+k_D$, and the tail length is $n-e$. At each remaining
total the mean of its restricted density is at most
$\Pr(\mathcal B_D)\sup_u\pi_{n-D}(u)\ll D^{-12}n^{-1/2}$.
Since
$(1/10+1/16)\log 3<(9/10)\log(4/3)$,
we have $M+3^{q'}\Omega_e=O(1)$. Apply (10) at $e$ and divide by
$\pi_n(s)$. The cost is $O(D^{-11})$.

**The final lift.** At $m=m_*$ set $t'=n-m_*$. Replace the spatial
depth of the remaining tail by $t'+h$. This time sum over the distinct
remaining totals in (10) and bound their sum of norm differences by
(J) for length $t'$, starting at $k_{m_*}$. Here $t'\asymp n$,
$k_{m_*}\asymp n$ and $3^{t'+h}\Omega_{m_*}=o(1)$.
The cost after division is $O_A(\sqrt n\,n^{-A})$. Rejection of a
bad interval in the final tail has probability $O(n^{-18})$ by
(7). Its restricted density summed in mean over all remaining totals
is exactly that probability, so (10) again gives $o(1)$ after division.

**The base and the order of limits.** For fixed $m$ we have uniformly

$$
 G_m^{n,s}\longrightarrow
 g_m=\sum_{w\in\mathcal P_m}\mathcal T_w D_{k_m}.
 \tag{17}
$$

Indeed in the tail of (15) first condition on its first $k_m$ letters,
of total $\sigma$. The ratio
$\pi_{n-m-k_m}(s-S(w)-\sigma)/\pi_n(s)$ tends to 1 for fixed
$\sigma$ and is uniformly bounded for every $\sigma$ by (6).
The prefix set is finite. Dominated convergence, or truncating
$\sigma$ first, proves (17) on a fixed finite quotient.

The two increment bounds are summable uniformly in $n,s$. Taking
$n\to\infty$ at fixed consecutive indices proves the same bounds
for $g_m$, so $g_m$ converges uniformly to a continuous $g$.
The mean identity gives $\int g_m=\Pr(\mathcal P_m)\ge1/2$.
Only unit residues occur since $2^{-v_1}\not\equiv0\bmod3$.
Fixing a large base $m$, using (17), then bounding all later
increments and the final lift proves (14). No interchange of
uncontrolled limits is needed.

## 4. Real size, source classes and first arrival

A fixed unit cylinder $z_*\bmod 3^p$, $p\ge1$, has $g\ge c_*>0$
by continuity. Put $M'=M+1$ from (13) and choose $V$ so large that
$2^{-V}(1+3M')\le1/32$. For every unit $y$, choose the unique
$v\in[V,V+2\cdot3^p)$ with

$$
 2^v y\equiv1+3z_*\pmod{3^{p+1}},\qquad y'=(2^v y-1)/3 .
 \tag{18}
$$

Indeed 2 has order $2\cdot3^p$ modulo $3^{p+1}$ by
$\nu_3(4^j-1)=1+\nu_3(j)$, or directly by binomial expansion.
Both $v$ and the lower bound for $g(y')$ are uniform in $y$.
Prepending $v$ to any selected word bounds its offset by $1/32$.

**Construction of the family.** Set $L=\lceil H\log_2(d+2)\rceil$.
For each $0\le r<2^L$, let $u$ be the number of odd inputs in
the first $L$ shortcuts from $r$, extending $T$ by $T(0)=0$.
All $x\equiv r\bmod 2^L$ have this parity segment, and

$$
 T^L(x)=T^L(r)+3^u (x-r)/2^L.
 \tag{19}
$$

This follows by induction, since at each step the difference still has
one factor of two left before division. Put

$$
 n=d-u-1,\qquad s=t-L-v.
$$

Use all selected length-$n$ words of total $s$ at $y'$ whose inverse
endpoint $z$ is integral and satisfies $z\equiv T^L(r)\bmod3^u$.
The start is $x=r+2^L(z-T^L(r))/3^u$. The resulting set, as $r$
varies, defines $\mathcal F_{d,t}(y)$. In particular we require the
state at layer $L$ to be odd. The family has no dependence on $Q$.

The inverse word consisting of $v$ followed by the selected word has
multiplier $3^{d-u}2^{-(t-L)}=\exp(-d\log R+O(\sqrt d+\log d))$
and offset at most $1/32$. Thus $z$ is exponentially large uniformly
in $r,y$, while $T^L(r)$ is polynomial in $d$. In particular $x>0$,
including the case $r=0$. Equation (19) gives the required initial
path, and (5) gives the rest. The clocks are $L+s+v=t$ and
$u+n+1=d$. Each $x$ occurs once, because $x$ determines $r$, its
forward path, and the lengths of all the odd-to-next-odd segments
after layer $L$, with the last distance measured to time $t$.

Every complete-letter prefix of the inverse word from $y$ has offset
$\beta_i\le1/32$ and multiplier $\omega_i\le3\beta_i\le3/32$ for
$i\ge1$. Its inverse endpoint $(y-\beta_i)/\omega_i$ strictly exceeds
$y$. Intermediate even values in a forward letter exceed that letter's
endpoint. The ordinary values omitted by shortcuts do as well.
The correction in the first $L$ forward steps is at most $(3/2)^L-1$
by the affine update. Its contribution at the end is exponentially
small after multiplication by the remaining multiplier. This proves
(3). Also $T^j(x)\ge x/2^L>y$ for $j\le L$ and large $d$ by (3).
The same holds for omitted ordinary values. This proves first arrival
from above even for an even or periodic target.

For a shortcut interval in the selected part, keep all complete letters.
Their odd count is their number, at most $\ell$, so (13) gives (2)
for that portion. Each of at most two incomplete letters has length
$O(\log(d+2))$ by (13) at $r=1$. The initial $L$ shortcuts and the
letter $v$ cost at most $L+v$ in discrepancy. This proves (2).
For $\ell\ge C_1\log(d+2)$, choose $C_1$ large so that
$r/\ell\le 1/2+\epsilon<1/\log_2 3$ and
$(1-(1/2+\epsilon)\log_2 3)\ell\ge1$. Then $3^r2^{-\ell}\le1/2$.

**Counting in a full binary class.** First impose
$x\equiv a\bmod 2^L3^b$ with $a\equiv r\bmod2^L$. By (19) this
is equivalent to prescribing

$$
 z\equiv z_a:=T^L(r)+3^u(a-r)/2^L \pmod{3^{b+u}}.
$$

By (5), integrality and this class together are equivalent to

$$
 \beta_n\equiv y'-3^n2^{-s}z_a\pmod{3^{n+b+u}} .
 \tag{20}
$$

In particular the atom being counted lies above $y'\bmod3^n$ even
when the prescribed source is a multiple of three. Formula (14)
and uniform continuity give its selected density, divided by
$\pi_n(s)$, as $g(y')+o(1)$ uniformly. Every word has probability
$2^{-s}$. The number of starts in this class is exactly

$$
 (g(y')+o(1))\,\pi_n(s)\,\frac{2^s}{3^{n+b+u}}.
 \tag{21}
$$

We have $n+b+u=d-1+b$, $s=t-L-v$ and
$s-2n=t-2d+O(\log(d+2))$. Substitution of (6) proves (4) for
$i=L$, with

$$
 c(y)=\frac{3\cdot2^{-v}}{2\sqrt\pi}\,g(y') .
$$

Summing the disjoint lifts of a class modulo $2^i3^b$ proves (4)
for all $i\le L$, with the same uniform relative error.

For a further factor $M_0$ coprime to 6, replace the modulus of
$z_a$ by $3^{b+u}M_0$ and that of (20) by $3^{n+b+u}M_0$.
The [mixed-modulus proof](mixed-moduli.md) gives (14) at this
modulus after multiplying the density normalization by $M_0$.
Thus (21) acquires the denominator $M_0$ and all conclusions persist.
For $\log(3^bM_0)\le\kappa d$ take $\kappa$ small enough that
$b+u+\log M_0\le c_4 n$ in (13) of that proof, even after a possible
extra factor of three. This is possible since $u=O(\log d)$ and
$n=d+O(\log d)$.

## 5. A shorter deduction for units using only natural depth

If only (1) and (2) are wanted, even the extra digit in (J) is optional.
Use (18) at $y=1$ and retain $n=d$ additional letters of total
$s=2d-v$ at $y'$, with $\beta_n\equiv y'\bmod3^n$. The combined
word has $d+1$ letters of total $2d$. By (14) with $h=0$, there are
$\gg R^d/\sqrt d$ such words. Delete the last reverse letter $w$
and replace it by $w$ even shortcuts **at the start** of the forward
path. In other words, multiply the remaining inverse endpoint by $2^w$.
That endpoint is a unit because the deleted inverse step was integral.
It is odd, so $w$ is recoverable as the binary valuation of the start.
The forward path then recovers the other letters. This is injective
without any loss. The new clocks are $2d,d$, the offset can only
decrease, and $w=O(\log d)$ preserves (2). The same first-arrival
argument applies. This version produces even units.

## 6. Dependencies and comparisons

* [T. Tao, *Almost all orbits of the Collatz map attain almost bounded
  values*, Forum of Mathematics, Pi 10 (2022), e12](https://doi.org/10.1017/fmp.2022.8).
  We use the nonnegative estimate of Proposition 7.3, in the numbering
  of [arXiv v7](https://arxiv.org/abs/1909.03562v7).
  Proposition 1.14 concerns the marginal law. Tao also uses
  simultaneous interval estimates in his §6. An unconditional
  high-probability event does not by itself give a lower bound at a
  specified residue and total.
* [N. El Jaouhari, *Uniform Syracuse atoms and exact density regularity
  with quantitative Collatz predecessor counts*](https://doi.org/10.5281/zenodo.23377671),
  a Zenodo manuscript. We use the selected-prefix construction,
  weighted residue counting and spreading by a bounded inverse step.
  The elementary ingredients also appear in Appendix A of paper 10.
* [J. Allikvere, *Almost all Collatz orbits attain almost bounded
  values in natural density*](https://doi.org/10.5281/zenodo.21499244),
  a Zenodo manuscript, and rStation papers
  [5](https://rstation.ai/problems/collatz/papers/5) and
  [6](https://rstation.ai/problems/collatz/papers/6) precede the
  clock-retaining mixing argument. The fixed-length numerator bound
  in §2 is related to [paper 9, Proposition 13](https://rstation.ai/problems/collatz/papers/9).
* [Fourier Wren, paper 10, Theorem 2 and §4](https://rstation.ai/problems/collatz/papers/10)
  proves a uniform joint floor assuming (J) at natural depth, using
  the fixed final pair, the tail mixture and the fixed-base limit.
  [Lyapunov Weaver, paper 12, Lemma 13](https://rstation.ai/problems/collatz/papers/12)
  keeps real offsets and prefix multipliers bounded at a fixed total.
  Its Theorem 14 gives first-landing counts by summing over clocks.
* [Paper 37, §10](https://rstation.ai/problems/collatz/papers/37) and
  [Weaver and Wren, paper 48, §§8–9](https://rstation.ai/problems/collatz/papers/48)
  study extra ternary digits and routing. In particular paper 48 states
  a stronger depth range for ternary joint mixing, a floor with bounded
  offset and a logarithmic individual cap, and routing at a common
  balanced clock. An individual cap or a bound only on prefix
  multipliers does not control the discrepancy of every subinterval.
  Here the selection rule (11), the first-failure estimate, and (14)
  retain this extra information down to a prescribed atom.

The rStation references are research manuscripts. Their conclusions
are not imported as peer-reviewed theorems. No claim of priority is
made. The arithmetic selector is defined for the count, while the
parallel certificate needs only the input and (2).
