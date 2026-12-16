# A rational approximation to the distribution at the last Collatz record

[Expansion at a record](record-expansion.md) ·
[Local restart](local-restart.md) ·
[Compact histograms](compact-histogram.md) ·
[Entrance densities](density-rate.md)

## 1. A consistent family of measures

Let $X\ge1$ be an integer and let $x$ be uniform on the integers
of $[X,2X)$. Choose a real level $1\le H\le X$ and put
$$
  D=\log_2(X/H),\quad \gamma=\log_2 3,\quad \lambda=2-\gamma,
          \quad \sigma_0=\lambda/2,\quad \sigma=1/16 .
$$
Use the shortcut map $T(2v)=v,\ T(2v+1)=3v+2$. For the number
$J_i$ of odd inputs before time $i$ set $U_i=i-\gamma J_i$.
Record times are the upper records of $U_i-\sigma i$, including
time zero. At the **last** record $a$ satisfying $U_a\le D$, set
$$
         b=J_a,\qquad Z=T^a x,\qquad W=2^{a-\gamma b-D}.
$$
We keep the whole integer $Z$ and the real number $0<W\le1$.
A capital $W$ without an index denotes this real number.

Write RE for [Expansion at a record](record-expansion.md).
For an integer $z\ge1$ use its first positive record $L(z)$,
$\omega(z)=2^{-U_{L(z)}(z)}$ or zero in the absence of such
a record, and the finite positive measure $\nu_z$ from RE (7).
Define
$$
 \boxed{\displaystyle
 K_H(z,dw)=
  \frac{\mathbf1_{\{\omega(z)<w\le1\}}}{\sigma_0 H\ln 2}\,
       \nu_z\big((z-2H/w,\ z-H/w]\big)\,dw.}                    \tag{1}
$$
Use zero for $z<H$. This formula involves $H$ and the integer map
but no upper scale $X$.

**Theorem 1.** For every $H\ge1$, (1) is a probability measure.
For fixed $H$, $(Z,W)$ tends weakly to $K_H$ as $X\to\infty$.
The following comparison is uniform also for moving $H$.
Assume, for some $\rho>1$,
$$
                     \|q\gamma\|_{\mathbb R/\mathbb Z}
                         \gg_\rho q^{-\rho}\quad(q\ge1).         \tag{2}
$$
For $D\ge2$ and a standard normal $Y$ put
$$
        G=2D/\lambda,\qquad b_*=(D+\sqrt G\,Y)/\lambda,\qquad
        a_*=D+\gamma b_* .
$$
For intervals $I_1,I_2,I_3$ let $E(a,b)$ mean the three tests
$a\in I_1,\ b\in I_2,\ a+b\in I_3$. Then
$$
 \boxed{\displaystyle
 \sum_{z\ge1}\ \sup_{J,I_1,I_2,I_3}
  \left|\Pr(Z=z,\ W\in J,\ E(a,b))
         -K_H(z,J)\Pr(E(a_*,b_*))\right|
                      \ll_\rho D^{-1/(2\rho)}.}                 \tag{3}
$$
Here $J$ is also an interval, and all intervals may be unbounded
or empty with either endpoint convention. In particular they may
depend on $z$. Without (2) the right side can be replaced by
$o(1)$ as $D\to\infty$, uniformly in $H$. This uses just the
irrationality of $\gamma$. The comparison is in the sum of
absolute masses on $Z$, with interval tests on the real phase
and the clocks. A total variation comparison with a continuous
phase or date would be false.

For $H_1\ge H_2\ge1$ the law $K_{H_2}$ is the exact image of
$K_{H_1}$ by the following deterministic map. Starting at $(z,w)$,
choose the last record $r$ of $z$ satisfying
$w\,2^{U_r(z)}\le H_1/H_2$, and return
$$
        \big(T^r z,\ w\,2^{U_r(z)}H_2/H_1\big).                 \tag{4}
$$
This is a finite operation for every $w>0$.

**Theorem 2.** For integers $h\ge2$ there are nonnegative finite
approximations to (1) with error $O_B(h^{-B})$ for every $B>0$
in the total variation norm, uniformly in $H\ge1$. After
normalization their densities in $w$ are step functions with
rational values and breakpoints for rational $H$. In particular
the marginal on $z$ has rational masses. The construction uses
$H\le z\le 2^{h+1}H+C$ for an absolute constant $C$, inverse
words with total at most $20h$ and at most $16h$ forward steps
from each $z$. Section 5 gives the explicit formula.

**Applications.** Section 6 derives the density of every bounded
observation invariant above a given level, and a rate for the
distribution of the global minimum, directly from the law (1).
Section 7 gives a pointwise estimate at moving integer states.
Section 8 gives a sharp threshold for residues of the selected state modulo any
integer, including simultaneous binary and ternary digits. These facts do not
settle universal arrival at 1. In [Compact histograms](compact-histogram.md) we
use (3) for a query about a range of dates. For a single lattice
date one needs the more precise discrete formulas of RE or
[Local restart](local-restart.md).

**Inputs and comparisons.** These are paper proofs. RE uses
[Tilted records, (7)](tilted-records.md), with the nonnegative
estimate in [Tao, Proposition 7.3](https://doi.org/10.1017/fmp.2022.8)
as its external analytic input. The tilted cut goes back to
[Lyapunov Weaver, rStation 191](https://rstation.ai/problems/collatz/papers/191),
an online research manuscript. For first-entrance measures and
the minimum distribution see [All dates](all-dates.md),
[Minimum local time](minimum-local-time.md) and
[Entrance densities](density-rate.md), abbreviated DR. DR (3)
gives a rate with any exponent less than $1/28$ for the sharp
interval using the input exponent 14 there. An improved logarithm
estimate can also be used in that method. Here we retain an
exact state at a tilted record, integrate the lattice expansion,
and obtain the endpoint exponent in (3) for the chosen input (2).

* The journal paper of Bondareva, Luchin and Salikhov,
  [Theorem 1, p. 18](https://doi.org/10.22405/2226-8383-2018-19-1-15-25),
  *Chebyshevskii Sbornik* **19** (2018), 15–25, gives (2) with
  $\rho=4.116201$ by taking the linear form $q\ln3-p\ln2$ for
  $p$ the nearest integer to $q\gamma$ and absorbing small $q$
  in the constant.
* With the separate preprint of G. V. Chudnovsky,
  [Theorem 11.1 and Corollary 11.5](https://arxiv.org/abs/2610.28079v1),
  one may take every $\rho>2$, obtaining every exponent below
  $1/4$ in (3). No endpoint claim at $1/4$ follows from that
  input. We have not checked its reported formalization here.

## 2. An envelope summable over the integer states

Write $v=\log_2 w$ and $u=a-\gamma b=D+v$. In RE (2) at
order zero the mass of an admissible triple is
$$
       \frac{2^v}{H}\,p_a(b)\int
            \mathbf1_{\{H\le2^v(z-B)<2H\}}\,\nu_z(dB).        \tag{5}
$$
In addition $v\le0$, $2^v>\omega(z)$, $0\le b\le a$ and
$\sigma a\le u$. RE (3) allows (5) at a total cost
$O(D^{-1/2})$ in (3). The measure $\nu_z$ has uniformly bounded
mass and is supported in $[0,C]$, where $C$ is from RE (4).

For $j\ge0$ use the shell $H2^j\le z<H2^{j+1}$. The tests
$H\le2^v(z-B)<2H$, $\omega(z)<2^v\le1$ with $B\in[0,C]$
imply
$$
       -j-1<v\le -j+C_1,\qquad 2^v/H\ll 1/(H2^j),\qquad
                         L(z)>j-C_1                           \tag{6}
$$
for a fixed positive integer $C_1$. Indeed $z-B\le z$ and
$z-B\ge z/2$ when $z\ge2C$. The remaining $j$ are bounded
since $H\ge1$. For finite $L(z)$ use $U_L(z)\le L$.
As in RE §4, the number of eligible $z$ in this shell is
$$
                         O(H2^j e^{-c j})                      \tag{7}
$$
by the parity bijection through $\max(0,j-C_1)$ steps.

In (1) the contribution of this shell is $O(e^{-c j})$.
The same holds for (5), since $D-u=-v=j+O(1)$ and the
strip estimate after RE (11) applies. Hence in proving (3)
one may discard $j>D^{1/8}$ on both sides with exponentially
small error in $D^{1/8}$. The same envelope applies to any
measure of uniformly bounded mass on $[0,C]$ in place of
$\nu_z$ in (1).


## 3. Rotation and Gaussian averaging

Under (2), if $F$ is a periodic function of bounded variation
on the unit circle, any block of $M\ge1$ consecutive integers
satisfies
$$
 \left|\sum_b F(\xi-\gamma b)-M\int_0^1 F(t)\,dt\right|
             \ll_\rho \operatorname{Var}(F)\, M^{1-1/\rho}.     \tag{8}
$$
This allows arbitrary choices of the values at jump points, counted
in the variation. Here is an elementary proof. Use the convergents
$p_i/q_i$ of the continued fraction of $\gamma$. The usual
relations $q_{i+1}\ge q_i+q_{i-1}$ and
$|\gamma-p_i/q_i|\le1/(q_iq_{i+1})$ follow by the recursion for
convergents and by writing the remaining continued fraction as a
positive complete quotient. Ignore a repeated initial denominator.
For a block of length $q_i$ absorb its start into the phase and
compare with a translated equally spaced grid. Moving each point
by at most $1/q_{i+1}$ changes any interval count by $O(1)$.
The grid itself has discrepancy $O(1)$ in unnormalized counts.
This gives an error $O(\operatorname{Var}(F))$ on that block
by summation by parts. Equivalently, write a real function of
bounded variation as a difference of increasing functions on a
unit interval and integrate their interval level sets. A constant
part has zero discrepancy.

Decompose $M$ greedily into blocks of lengths $q_i$. Each length
occurs at most $\min(M/q_i,q_{i+1}/q_i)$ times. By (2),
$q_{i+1}\ll_\rho q_i^\rho$. The sum of $q_i^{\rho-1}$ over
$q_i\le M^{1/\rho}$ and the sum of $M/q_i$ over the larger
denominators are each $O_\rho(M^{1-1/\rho})$, since the
denominators grow at least geometrically every two indices.
This proves (8). Without (2), using one fixed large denominator
repeatedly with a final shorter block gives an $o(M)$ factor
uniformly in the phase and after extracting the variation.

Use the function
$$
      g_D(b)=\sqrt{\frac{2}{\pi G}}\,
           \exp\left(-\frac{(\lambda b-D)^2}{2G}\right).
$$
For any real interval $I$,
$$
 \begin{split}
 \sum_{b\in\mathbb Z\cap I}g_D(b)F(-D-\gamma b)
   ={}& \left(\int_I g_D(b)\,db\right)\int_0^1 F(t)\,dt\\
     &+O_\rho\big((\|F\|_\infty+\operatorname{Var}(F))
                                     D^{-1/(2\rho)}\big).
 \end{split}                                                      \tag{9}
$$
Partition the line into consecutive blocks of length
$\lceil\sqrt D\rceil$, starting near $D/\lambda$. On each block
intersected with $I$, apply (8) to partial sums, then summation
by parts against $g_D$. The sum of the suprema of $g_D$ on
the blocks is $O(D^{-1/2})$ by Gaussian decay, as is its total
variation. Replacing the remaining sum by an integral costs
$O(D^{-1/2}\|F\|_\infty)$ by the same variation bound and at
most two boundary cells. This proves (9). Qualitatively the
same proof gives an $o(1)$ factor, since the maximal discrepancy
over all subblocks of length at most $M$ is $o(M)$.

## 4. Proof of the joint law

Fix $z$ in a shell $j\le D^{1/8}$, a value of $B$ from (5),
and the four interval tests in (3). Write $\mathcal V$ for the
set of $v$ with
$$
  2^v\in J,\qquad \omega(z)<2^v\le1,\qquad H\le2^v(z-B)<2H .
$$
It is empty if $z-B\le0$, and otherwise an interval of length
at most one. For a given $b$, the possible $v$ have
$v\equiv-D-\gamma b\bmod1$ and $a=D+\gamma b+v$.

We may replace $p_a(b)$ by $g_D(b)$ in (5), omit the restrictions
$0\le b\le a,\ \sigma a\le u$ and use $E(D+\gamma b,b)$
instead of $E(a,b)$. The cumulative error for these fixed $z,B$
is
$$
            O\left(\frac{(1+j)(1+\log D)^3}{H2^j\sqrt D}\right).
                                                                    \tag{10}
$$
Here are details of the replacements. Discard first
$|\lambda b-D|>\sqrt D\log D$ for large $D$. For pairs originally
present one has $a\asymp D$ and $2b-a=\lambda b-D-v$,
$|v|\le j+1$ by (6). The binomial point bound of RE §3 and
the Gaussian tail give a cost smaller than any inverse power
of $D$ times $1/(H2^j)$ on both sides. There are at most two
candidates per $b$. In the central range the omitted restrictions
hold automatically since $a=G+O(\sqrt D\log D+j+1)$,
$b=D/\lambda+O(\sqrt D\log D)$ and $\sigma<\lambda/2$.
The elementary estimate
$$
     p_a(b)=\sqrt{\frac2{\pi a}}\,e^{-(2b-a)^2/(2a)}
                                      +O(a^{-3/2})
$$
uniform in $b$, follows from the cosine integral in
[Compact histograms, §5](compact-histogram.md). It uses no
distribution result from this paper. Replacing $a$ by $G$ in
the prefactor and denominator and $2b-a$ by $\lambda b-D$
in the numerator changes the normal expression by a relative
$O((1+j)(1+\log D)^3/\sqrt D)$, by taking the log of the
ratio. This bound tends to zero uniformly for $j\le D^{1/8}$.
Use $\sum_b g_D(b)=O(1)$, (6), and sum the additive
$O(D^{-3/2})$ error over the central range. Finally changing
the first and third interval tests can affect only $O(1+j)$
integers $b$ within $j+1$ in value of their endpoints, as their
slopes are $\gamma$ and $1+\gamma$. This proves (10).

The remaining clock tests specify an interval $I$ of real $b$.
Use (9) there with
$$
                  F(t)=\sum_{v\in\mathcal V,\ v\equiv t\bmod1}
                                       2^v/H .
$$
By (6) the supremum and the variation are $O(1/(H2^j))$.
The two integrals in (9) equal
$$
        \frac1{\sigma_0}\Pr(E(a_*,b_*)),\qquad
          \frac1{H\ln2}\int_{2^v:\ v\in\mathcal V} dw ,
$$
respectively, by $\lambda b-D=\sqrt G\,Y$ and $w=2^v$.
Integration against $\nu_z$ gives exactly the term with $K_H$
in (3). Sum (10) and the error in (9) by (7), using $\rho>1$
to absorb $(1+\log D)^3/\sqrt D$. This proves (3) and its
qualitative version. Every estimate is uniform in the individual
tests, including when they are chosen separately at each $z$.

For fixed $H$ let $X\to\infty$ with unrestricted tests. The total
mass of (1) is one by (3). The comparison for each $z$ on
intervals in $w$ and the tail estimate in §2 imply weak
convergence to (1). For the consistency assertion (4), the
corresponding identity holds on every integer path with the
two successive cutoffs. Indeed, after a record the new record
times are exactly the local record times plus the cut date.
The upper bound for $r$ in (4) is
$\log_2(H_1/(wH_2))/\sigma$. On each integer $z$ the only possible
discontinuities of the map are the countably many equalities
$w2^{U_r(z)}=H_1/H_2$ at local records. These have measure zero
by (1). Passing to the limit proves (4), for example by restricting
to finitely many $z$ and to $w$ bounded away from zero first.
This proves Theorem 1.


## 5. The finite positive formula

Define the finite measure
$$
       \nu_{z,h}=\sum_g 3^h2^{-S_h}\,\delta_{B_h} ,
$$
where $g_1,\ldots,g_h$ are positive integers,
$S_i=\sum_{t=1}^i g_t$, $B_i=\sum_{t=1}^i3^{t-1}2^{-S_t}$,
and the tests are
$$
         S_i\ge\frac{\gamma i}{1-\sigma}\ (1\le i\le h),
       \qquad S_h\le20h,\qquad B_h\equiv z\bmod3^h .             \tag{11}
$$
By RE (5), (7) and the geometric tail there,
$$
               \sup_{z,I}|\nu_{z,h}(I)-\nu_z(I)|
                                \ll_B h^{-B}                    \tag{12}
$$
for real intervals $I$. This is interval discrepancy. It does
not compare a discrete measure with an atomless one in total
variation. The densities in (1) use precisely such interval tests.

In (1) replace $\nu_z$ by $\nu_{z,h}$ and retain only $w>2^{-h}$.
For each eligible $z$ in shell $j$ the density error from the
replacement has integral $O_B(h^{-B}/(H2^j))$ by (6), (12).
Only the integers counted in (7) can contribute. The discarded
part $w\le2^{-h}$ needs $z\ge H2^h$ and costs $O(e^{-ch})$
by the shell bound. The resulting measure is thus within
$O_B(h^{-B})$ of (1) in the sum over $z$ of the integrals of
absolute density errors. Normalization to mass one has the same
cost. For sufficiently large $h$ the mass is positive uniformly
in $H$ by Theorem 1. One can use any fixed probability output
in case of a zero sum for small $h$.

For clarity, compute $\omega_h(z)$ as $\omega(z)$ if a positive
record is found within $16h$ and as zero otherwise. Indeed
$L(z)>16h$ implies $\omega(z)\le2^{-h}$. For a word in (11)
with $z-B_h>0$, set
$$
 \begin{aligned}
    l_g(z)&=\max\big(2^{-h},\omega_h(z),H/(z-B_h)\big),\\
    r_g(z)&=\min\big(1,2H/(z-B_h)\big),\\
    m_h(z)&=\sum_g 3^h2^{-S_h}\,[r_g(z)-l_g(z)]_+ .
 \end{aligned}                                                     \tag{13}
$$
Use zero contributions when $z-B_h\le0$. Only
$H\le z\le2^{h+1}H+C$ are needed. The normalized marginal on $z$
is exactly $m_h(z)/\sum_{z'}m_h(z')$, with the common factor
$1/(\sigma_0 H\ln2)$ canceled. For the joint law select each
positive-length term with its weight in (13) and use the
uniform distribution over its interval in $w$.
The tests in (11) use $2^{15S_i}\ge3^{16i}$ and inverses of two
modulo $3^h$. The short forward tests use the same comparison
with their own lengths and odd counts. All endpoints in (13)
are rational for rational $H$, since $2^{-U_L}=3^{J_L}2^{-L}$.
This proves Theorem 2.

## 6. Terminal observations and densities

Let $M(x)=\min_{i\ge0} T^i x$. It exists on every positive orbit.
For any $H>C/(1-2^{-\sigma})$, every state before the cut is
larger than $Z$ by RE §4. Thus $M(x)=M(Z)$. From (3) at fixed
$H$ the distribution on an octave tends in the sum of absolute
masses to the image of $K_H$ under $z\mapsto M(z)$. Write
$\mu$ for this image. It is the same for every such $H$ by
uniqueness of the limit. Under (2) this proves
$$
       \sum_m|\Pr_{[X,2X)}(M(x)=m)-\mu(m)|
                    \ll_\rho (1+\log X)^{-1/(2\rho)} .         \tag{14}
$$
We may fix any sufficiently large absolute $H$ in this argument.
The same bound holds for uniform $1\le x\le X$ by taking successive
upper halves, with at most one endpoint correction per half, down
to $\sqrt X$ and bounding the remaining fraction trivially.
In particular $\mu(1)$ is the natural density of arrival at 1.
The formula does not give the unrestricted $M(z)$ by a finite
decision procedure.

Any countable label $f$ satisfying $f(x)=f(Tx)$ above $A_0\ge1$
also transfers exactly, for $H>A_0$. Examples include the first
entry point into any subset of $[1,A_0]$, allowing nonentry, and
the entire subsequent path from that entrance. The limiting
distribution is the image of $K_H$. Taking $H=2A_0$ gives
an error $O_\rho((1+\log_2(X/A_0))^{-1/(2\rho)})$ in the
sum of absolute masses when $X\ge A_0$, using a trivial bound
for small gaps. In particular, arbitrary sets of states at the
record may be labeled by eventual cycle or by escape.

For comparison with DR (1) let $f$ be complex, $|f|\le1$, and
$$
            |f(x)-f(Tx)|\le(A_0/x)^\alpha\quad (x>A_0)
$$
for some fixed $\alpha>0$. For $H\ge2A_0+2C$, by RE §4,
$$
       |f(x)-f(Z)|\ll_\alpha (A_0/H)^\alpha ,
$$
since $T^i x\ge2^{\sigma(a-i)}(Z-C)$ for $i<a$ and all those
states exceed $A_0$ for this choice of $H$. Hence
$$
 \left|\mathbb E_{[X,2X)}f-\int f(z)\,dK_H(z,w)\right|
           \ll_{\alpha,\rho}(A_0/H)^\alpha+(1+D)^{-1/(2\rho)}.
$$
The octave means have a common limit $p_f$ by first fixing $H$
large, letting both octave scales tend to infinity, then taking
$H$ arbitrarily large. This gives
$|p_f-\int f\,dK_H|\ll_\alpha(A_0/H)^\alpha$.
Choosing $H=\sqrt{A_0 X}$ for large $d=\log_2(X/A_0)$ gives an
error $O_{\alpha,\rho}(d^{-1/(2\rho)})$ on the octave.
Dyadic subdivision to $\sqrt{A_0 X}$ gives the same on $[1,X]$,
and differences of initial segments yield
$$
   \frac1X\sum_{x/X\in I} f(x)
         = p_f |I|+O_{\alpha,\rho}(d^{-1/(2\rho)})              \tag{15}
$$
for every interval $I\subseteq[0,2]$, $d\ge2$. In taking these
differences, segments ending below $\sqrt{A_0 X}$ cost
$O(2^{-d/2})$, and all other endpoints have log gap at least
$d/2$. The constants do not depend on $f,A_0$ or $I$.
This proof of the sharp interval comparison uses the record
law alone. We make no claim here about the additional progression
or smooth-weight variants in DR.

## 7. Individual integer states at a moving height

For every fixed $C_2>1$ the summand of (3), still with its full
supremum, is
$$
        O_{\rho,C_2}\big(H^{-1}D^{-1/(2\rho)}\big)
                \qquad(H\le z\le C_2 H).                      \tag{16}
$$
Indeed only bounded $j$ occur. For an individual $z$ in these
shells RE (11) at order zero costs $O_{C_2}(1/(H\sqrt D))$
by summing over the clock pairs as in RE §4, without summing
over $z$. The errors (9), (10) in §4 each carry $1/(H2^j)$
before summing the states. This proves (16). Without (2) the
bound is $o(1/H)$ as $D\to\infty$.

Let $h_3(z)=\nu_z([0,C])$. As a function of the positive integer
$z$ it extends continuously to $\mathbb Z_3$. Indeed (12) gives
uniform approximation by functions of $z\bmod3^h$. It vanishes
on multiples of three and is bounded above and bounded away from
zero on the ternary units.

Here is the positivity argument, adapting the cylinder step of
[Integer clocks, §4](integer-clocks.md) to the record restriction.
The Haar mean of $h_3$ is
$$
         p_R=\Pr(S_i\ge\gamma i/(1-\sigma)\text{ for all }i\ge1)>0,
                                                                    \tag{17}
$$
since averaging at finite depth cancels the factor $3^h$.
Positivity follows by choosing a sufficiently large first gap.
In fact with $\beta=\gamma/(1-\sigma)<2$ one may take a small
$\tau>0$ with $r=\mathbb E e^{-\tau(g_1-\beta)}<1$.
After a first gap $G_0>\beta$ the probability of a later violation
is at most $e^{-\tau(G_0-\beta)}\sum_{j\ge1}r^j$ by a union bound.
By continuity there is a cylinder $y\bmod3^l$ on which $h_3$
is bounded below by a fixed positive number. From any integer
unit $z$ choose $g\ge\beta$ in a fixed finite range with
$2^g z\equiv 1+3y\bmod3^{l+1}$. The order of two modulo
$3^{l+1}$ is $2\cdot3^l$, by induction from
$v_3(4^{3^j}-1)=j+1$ using the cube expansion. Thus all units
are reached. Prepending $g$ to an inverse record word at
$(2^g z-1)/3$ preserves all record inequalities and legality at
$z$, multiplying the mass by $3\cdot2^{-g}$. Pass to the limit
in RE (7) with the unrestricted real test to get the uniform
lower bound. Continuity extends it from positive units to
all ternary units.

For $z>2C$ the marginal in (1) has the estimate
$$
   K_H(z,(0,1])=
   \frac{h_3(z)}{\sigma_0\ln2}
   \left[\min(1/H,2/z)-\max(\omega(z)/H,1/z)\right]_+
                       +O(z^{-2}).                             \tag{18}
$$
In fact integrate first in $w$ as in (13) and use
$|(z-B)^{-1}-z^{-1}|\le2C/z^2$. The error has summable tail
$O(1/H)$. Since $\omega(z)\le2^{-\sigma}$, (16)–(18) imply
$$
    \Pr(Z=z)\asymp_\delta H^{-1}
       \qquad ((1+\delta)H\le z\le2H,\quad 3\nmid z)
$$
for $0<\delta<1$ and sufficiently large $H,D$ depending only
on $\delta$. The same comparison holds if, for example, one
also prescribes a fixed nonempty open interval of the
standardized count $(\lambda b-D)/\sqrt G$, with constants now
also depending on that interval.

This is an estimate on the particular record assignment, which
selects disjoint subsets for all the indicated $z$. The lower
bound of order $1/z$ for the limiting frequency of each possible
unit minimum itself is already in
[Minimum local time, (33)](minimum-local-time.md). Compare also
the uniform selected paths in [Exact clocks, (4)](local-clocks.md).
For an integer $z$ in the range of (16) satisfying $M(z)=z$,
the paths assigned to $z$ have first global minimum $z$ for
sufficiently large $H$. We have no corresponding upper bound
on *all* such paths from (16).

## 8. Residues at a growing modulus

Here is the limiting experiment in the high-level regime.
Take $\xi\in\mathbb Z_2$, $\eta\in\mathbb Z_3$, and $0<w\le1$
with joint density
$$
       \frac{h_3(\eta)}{\sigma_0\ln 2}\,
               \mathbf1_{\{\omega(\xi)<w\le1\}}\,
                     \frac{dw}{w}\,d\xi\,d\eta                 \tag{19}
$$
where $d\xi,d\eta$ are probability Haar measures. On $\mathbb Z_2$
use the parity path defined by its finite words, and the same
first-record definition of $\omega$. Initial words of length
$l$ depend on the class modulo $2^l$ and are fair bits under
$d\xi$. The parity bijection follows by lifting each class
modulo $2^l$ to two classes modulo $2^{l+1}$, whose states at
time $l$ differ by an odd integer. Consequently the tail
$\Pr(L(\xi)>l)$ is $O(e^{-cl})$ as in RE §4. In particular
the measure in (19) is finite. Its normalization to mass one
follows below.

Independently take $P_*$ uniform on $[1,2]$ and $Y$ standard
normal, also independent of each other, and define $a_*,b_*$
as in §1. Factor an arbitrary positive integer as
$M_0=2^r3^s m$, $\gcd(m,6)=1$. Take an additional independent
uniform residue $V\bmod m$. For a class $d\bmod M_0$, let $C_d$
denote the event
$
     \xi\equiv d\bmod2^r,\qquad \eta\equiv d\bmod3^s,\qquad
                     V\equiv d\bmod m.
$
The resulting model on classes is consistent under reduction
to any divisor. For $M_0$ coprime to six it is uniform and
independent of all the other observations.

**Theorem 3.** Define $\mathcal E$ as the sum over all $d\bmod M_0$
of the supremum, over intervals $I,J,I_1,I_2,I_3$, of
$$
 \begin{split}
  \big|&\Pr(Z\equiv d\bmod M_0,\ x/X\in I,\ W\in J,\ E(a,b))\\
       &-\Pr_{(19)}(C_d,\ P_*\in I,\ w\in J,\ E(a_*,b_*))\big|.
 \end{split}
$$
For $1\le M_0\le H$, $D\ge2$, and every $B>0$ one has
$$
       \mathcal E\ll_{\rho,B}
          D^{-1/(2\rho)}
                   +(1+\log_2(H/M_0))^{-B}.                   \tag{20}
$$
As $D,H\to\infty$, the error tends to zero **if and only if**
$M_0=o(H)$. The condition is necessary even for the marginal
law of the residue, with none of the interval observations.
In particular, along moduli coprime to six,
$Z\bmod M_0$ approaches uniform in total variation exactly in
this range. For the qualitative assertion one may dispense
with (2). Sections 8.3–8.5 give a quantitative obstruction and
a quadratic bound at moduli with a sufficiently large factor
of the form $6^k$.

### 8.1. Sufficiency

First replace $x/X$ in its interval test by $W Z/H$.
On the exact path one has $x/X=W(Z-B_b)/H$ by RE §3, with
$0\le B_b\le C$. A change requires $W Z/H$ to lie within $C/H$
of an endpoint of $I$. For fixed $Z=z$ these are at most two
intervals of $W$. Apply (3) to estimate this error, then again
to transfer the main term with the replacement. Each use costs
$O_\rho(D^{-1/(2\rho)})$ even summed over classes, as the test
may vary separately with every $z$. In the expression with
$K_H$, for fixed $w$ and each class the boundary test restricts
$z$ to two intervals of total length at most $4C/w$.
For the bound below we give a slightly sharper treatment of
small $w$, where this length can be large.

Fix an integer $k\ge1$ and retain $w>2^{-\sigma k}$. The small
part omitted from $K_H$ costs $O(e^{-c' k})$ by (6), (7).
In (19) it also costs $O(e^{-c' k})$, since for
$2^{-j-1}<w\le2^{-j}$ the test $\omega(\xi)<w$ requires
$L(\xi)>j$. Above the cutoff the boundary cost for $I$ discussed
in the preceding paragraph is
$$
         \ll\int_{2^{-\sigma k}}^1
                   \frac{M_0+1/w}{H}\,dw
                      \ll (M_0+k)/H .                         \tag{21}
$$
This uses $\#\{z\equiv d\bmod M_0\}$ in a length-$V$ interval
at most $1+V/M_0$, and the uniform bound on $h_3$. There is a
separate error in replacing the test
$H\le w(z-B)<2H$ in (1) by $H\le wz<2H$. At fixed $w$ only
integers within $C$ of $H/w$ or $2H/w$ can change this test,
so the total cost is $O(1/H)$.

For $w>2^{-\sigma k}$ the condition $\omega(z)<w$ is determined
exactly by $z\bmod 2^k$. Approximate $h_3(z)$ by
$\nu_{z,k}([0,C])$, depending only on $z\bmod 3^k$, for
$k\ge2$. By (12) and integration of $dw/w$ on the retained
range, this replacement on both sides costs $O_B(k^{-B})$,
using spare powers. On the integer side use at most $1+H/w$
possible $z$ for the main interval at each $w$.

Refine to the classes modulo
$$
           M'=m\,2^{\max(k,r)}3^{\max(k,s)}\le M_0\,6^k .
$$
At a fixed $w$ each such class has
$$
             \frac{H\,|I\cap[1,2]|}{w M'}+O(1)
$$
integers with $H\le wz<2H$ and $wz/H\in I$. This includes
the condition $z\ge H$. The main term integrates to (19) with
the two truncations just made, by the Chinese remainder theorem.
The summed counting error is $O(M'/H)$. Interval choices and
Gaussian factors may vary with the original class, since each
is fixed within the refined class. The entire error beyond
(3) is thus
$$
             O_B\big(k^{-B}+e^{-c' k}+(k+M_0\,6^k)/H\big).
$$
Use $k=\lfloor\tfrac12\log_6(H/M_0)\rfloor$ when this is at
least two and the trivial finite bound otherwise. This proves
(20). With $M_0=1$ and all tests unrestricted, taking $D,H$
to infinity proves that the mass in (19) is one. In particular
it gives $p_R\,\mathbb E_{\xi} U_{L(\xi)}=\sigma_0$, where the
expectation here is for Haar $\xi$. This is consistent with the
usual ladder-time identity.

### 8.2. Necessity, even without a test on the source

Suppose along a sequence that $M_0\ge\delta H$ for some
$\delta>0$. Take a fixed closed interval $J_0$ of positive length
inside $(2^{-\sigma},1)$. On this interval the density in $w$
of (19) at class $d$ is $c_d/w$, with $c_d\ge0$ and
$\sum_d c_d=p_R/(\sigma_0\ln2)>0$, since $\omega\le2^{-\sigma}$.

For the true law one may first use (3) to replace $Z,W$ by
$K_H$, at summed interval error $o(1)$, and replace its real
test by $H\le wz<2H$ at cost $O(1/H)$ as above. On $J_0$ the
resulting density for each $d$ is a sum of constants times
indicators of intervals $H/z\le w<2H/z$ for
$z\equiv d\bmod M_0$. Only $O_\delta(1)$ integers $z$ can
contribute, since $H\le z\le2H/\inf J_0$. Hence each density
is constant on some subinterval of $J_0$ of length at least
$c_\delta'>0$. On the two equal halves of this subinterval
it has equal masses, whereas the two integrals of $c_d/w$
differ by at least $c_d(c_\delta')^2/4$, since the absolute
derivative of $1/w$ is at least one there. At least one half
therefore witnesses an absolute discrepancy of at least
$c_d(c_\delta')^2/8$. The interval can be chosen separately
for each class. Summing over $d$ proves a strictly positive
lower bound in the limit. This proves necessity.

This argument still uses the phase interval. We next show
that the phase test can be dropped altogether.

### 8.3. An obstruction from the real size of the state

Write $\Delta$ for the sum of absolute differences on just the
$M_0$ residue probabilities. We will prove that for $D\ge2$,
$H\ge1$, $M_0\ge1$ and every $B>0$,
$$
 \Delta \ \ge\ c\min(1,(M_0/H)^2)
       -O_\rho(D^{-1/(2\rho)})
       -O_B\big((1+\log\min(H,M_0))^{-B}\big)                  \tag{22}
$$
with an absolute $c>0$. The first error can be replaced by
$o(1)$ as $D\to\infty$ without (2). In particular, any
subsequence with $M_0/H$ bounded below has a further uniform
positive lower bound for $\Delta$ as $D,H\to\infty$.

Consider the real random variable $P_*/w$ in (19). It is the
weak limit of $Z/H$ as $H,D\to\infty$, by §8.1 at $M_0=1$
and the identity $Z/H=(x/X)/W+B_b/H$. The density of $P_*/w$
is
$$
 f(t)=\frac{p_R}{\sigma_0\ln2}\mathbb E_\xi F_v(t),\qquad
 v=\omega(\xi),\qquad
 F_v(t)=[\min(1,2/t)-\max(v,1/t)]_+                           \tag{23}
$$
for $t>0$, extended by zero elsewhere. The expectation
in (23) is with respect to probability Haar measure on
$\mathbb Z_2$. Indeed, changing variables $P_*=tw$ cancels
the denominator $w$ in (19) and integrating $h_3$ gives (17).
Almost surely $0<v\le 2^{-\sigma}<1$, and
$\int F_v(t)\,dt=\log(1/v)$ has finite expectation.

Here is an elementary Fourier property of (23). With
$\widehat f(u)=\int e^{iut}f(t)\,dt$ there are an absolute
integer $K$ and $c_1>0$ such that for every $u>0$,
$$
       \max_{1\le j\le K}|\widehat f(ju)|
                       \ge c_1\min(1,u^{-2}).                  \tag{24}
$$
To prove it, the distributional second derivative of $F_v$
has atoms
$$
    \delta_1-\tfrac12\delta_2
         -v^2\delta_{1/v}+\tfrac12v^2\delta_{2/v}.             \tag{25}
$$
In fact the derivative on the open pieces is a constant
multiple of $t^{-2}$. Its jumps at the lower and upper
support endpoints $1$ and $2/v$ are $1$ and $v^2/2$.
The changes of branches at $2$ and $1/v$ contribute the other
two jumps, adding them when they coincide. The remaining
density of the second derivative is piecewise a bounded
constant times $t^{-3}$ on $t\ge1$, with a bounded number
of pieces. Its $L^1$ norm and total variation are bounded
absolutely, so its Fourier transform is $O(1/u)$, uniformly
in $v$. These statements also follow by two integrations by
parts on the open pieces. The integrability in (23) justifies
averaging the resulting identities. Thus
$$
 -u^2\widehat f(u)=
 \frac{p_R}{\sigma_0\ln2}\left[A(u)-\tfrac12 A(2u)+O(1/u)\right],
 \quad A(u)=e^{iu}-\mathbb E_\xi(v^2e^{iu/v}).
$$
One has $2\ge |A(u)|\ge 1-2^{-2\sigma}=\epsilon>0$.
Telescoping with weights $2^{-b}$ shows that among
$A(2^b u)-A(2^{b+1}u)/2$ for $0\le b\le b_0$, at least
one has modulus at least $\epsilon/4$, on choosing $b_0$
with $2^{-b_0}<\epsilon/2$. Indeed their weighted sum is
$A(u)-2^{-b_0-1}A(2^{b_0+1}u)$. This proves (24) for all
sufficiently large $u$ with a bounded choice of $j=2^b$.
Near zero use $\widehat f(0)=1$ and continuity. On the intervening
compact interval inside $(0,\infty)$ first multiply the argument
by a single fixed integer to reach the large range. Increasing
$K$ and decreasing $c_1$ proves (24).

In particular the fractional part of $(P_*/w)/c_2$ is never
uniform for any $0<c_2<\infty$. A nonzero Fourier coefficient
is witnessed at a bounded frequency. We give the approximation
needed to use this argument also for ratios tending to zero.


### 8.4. Proof of the marginal lower bound

For $k\ge2$ put $v_k(z)=\max(2^{-\sigma k},\omega(z))$ and
$h_{3,k}(z)=\nu_{z,k}([0,C])$. These are functions modulo
$2^k$ and $3^k$ respectively, with the same definitions on
the respective compact groups. As in §8.1, truncating $w$
from below at $2^{-\sigma k}$, dropping $B$ from the real
test in (1), and using $h_{3,k}$ give the following weights
on the positive integers:
$$
      \frac{h_{3,k}(z)}{\sigma_0 H\ln2}\,
                                  F_{v_k(z)}(z/H).             \tag{26}
$$
The sum of their absolute errors against the true law of $Z$
is
$$
         O_\rho(D^{-1/(2\rho)})+O_B(k^{-B})+O(1/H).
$$
This follows from (3) with all intervals unrestricted and the
same estimates for truncation and boundaries preceding (21).
In (19) and (23) the analogous truncations cost $O_B(k^{-B})$
in the sum or integral of absolute masses. In (23) the factor
$p_R$ is then replaced by the Haar mean of $h_{3,k}$.

Write $M=M_0$ temporarily, $u=2\pi H/M$, and $1\le j\le K$.
In (26) compute the expectation of $e^{2\pi i jz/M}$ by
summing separately in each class modulo $6^k$. This is a
Riemann sum in $t=z/H$ with mesh $6^k/H$ for
$e^{ijut} F_v(t)$, where $v$ is fixed within the class.
The total variation of this function is $O_K(1+uk)$
by the derivative bound on the pieces and
$\int F_v\le \sigma k\ln2$. On each cell the error of
replacing the integral by the length times one function
value is at most the length times the variation there.
Multiplying by the bounded class weights and averaging over
the $6^k$ classes costs
$$
                   O_K\big(6^k(1/H+k/M)\big).
$$
The resulting integral is the truncated version of
$\widehat f(ju)$ by the Chinese remainder theorem.

For the model marginal on classes the truncated expectation
of $e^{2\pi i jd/M}$ is **zero** when $M>K6^k$.
Indeed the weight on the refined classes modulo
$M'=\operatorname{lcm}(6^k,M)$ depends only on their reduction
modulo $6^k$. The average of the character on each such fiber
vanishes unless $M$ divides $j6^k$.

Take $k=\lfloor\tfrac12\log_6\min(H,M)\rfloor$ for sufficiently
large $\min(H,M)$. All errors apart from the first term of (3)
are $O_{B,K}((1+\log\min(H,M))^{-B})$. The modulus of the difference of the
two expectations is at most $\Delta$ before
truncation, by the triangle inequality for a bounded test.
Apply (24) and absorb bounded $\min(H,M)$ by increasing the
error constant. This proves (22) and the necessity in Theorem 3
for the residue alone.

### 8.5. A matching estimate with sufficiently many factors of six

For every $k\ge2$ the marginal also satisfies
$$
 \Delta \le O_\rho(D^{-1/(2\rho)})+
        O_B(k^{-B}) + O\left(H^{-1}+
           \left(\frac{\operatorname{lcm}(6^k,M_0)}{H}\right)^2\right).
                                                                    \tag{27}
$$
For this estimate use (26) and sum on each refined class
modulo $M'=\operatorname{lcm}(6^k,M_0)$. The integrals over
$t$ give the model masses because $\int F_v=\log(1/v)$
and the two compact group cylinders and the residue modulo $m$
have the indicated product weights. The quadrature error now
uses the trapezoid rule on the full line with mesh $M'/H$.
For every $v>0$ in this calculation the function $F_v$ is
continuous, compactly supported, and its derivative has bounded
variation with an absolute bound by (25). On one interval of
length $d$ the absolute error against the integral of the linear
interpolant is at most $d^2$ times the variation of the derivative
on that interval. Indeed the interpolant slope is the average
of the derivative, within its range of one-sided values.
Summing the resulting bounds costs $O(d^2)$, even counting
endpoint jumps twice. On the whole grid the trapezoid sum is
exactly the mesh times the sum of function values. Use this
uniform bound with $d=M'/H$, the factor $1/M'$ per class,
and the triangle inequality after projection to classes modulo
$M_0$. This proves (27).

For instance fix $\epsilon,A>0$. Take $6^k\mid M_0$ for some
$k\ge\epsilon\log H$, with
$$
       (\log H)^{-A}\le M_0/H\le1,\qquad
       D^{-1/(2\rho)}=o((M_0/H)^2).
$$
As $H\to\infty$ the upper and lower estimates give
$\Delta\asymp(M_0/H)^2$ by choosing $B>2A$.
This quadratic comparison concerns the marginal residue.
The joint statement (20) allows additional interval tests.
All these results concern the selected record state. They
do not reconstruct a terminal clock from the initial residue.
