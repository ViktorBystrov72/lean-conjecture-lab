# Exact dates, paths and local times at the first Collatz minimum

## 1. Results

Use the shortcut map $T(2k)=k$, $T(2k+1)=3k+2$. Write
$$
 a=m(x)=\min_{i\ge0}T^ix,\quad s=\min\{i:T^ix=a\},\quad
 u_i=\#\{0\le k<i:T^kx\ {\rm odd}\},\quad d=u_s .
$$
These quantities exist for every positive integer, whether or not
its orbit is bounded. The two dates at this minimum are
$$
       j_c=s+(c-2)d,\qquad c\in\{2,3\}.
$$
Here $j_2$ counts shortcuts and $j_3$ ordinary steps. The omitted
ordinary values $3v+1$ on odd inputs exceed $v$, so the same first
minimum is used. On the event $a=1$ these are the two first-arrival
times at 1.

Set
$$
 S_i=2u_i-i,\quad Z_i=T^ix-3^{u_i}2^{-i}x,\quad
        v(x)=x3^d2^{-s}/a=1-Z_s/a.
$$
Use the linearly interpolated path $A_x(i/s)=S_i/\sqrt s$ and
its local-time field
$$
 L_x(k/s,h/\sqrt s)
    =\frac1{\sqrt s}\#\{0\le i<k:S_i=h\},
$$
interpolated linearly in both coordinates. At $s=0$ put both
fields equal to zero. Count the exact intermediate positions
$$
 M_x=\#\{0\le i<s:S_i=0,\ Z_i<1\}.
 \tag{1}
$$
These are precisely the even times $i=2k<s$ when $u_i=k$ and
$T^ix=\lceil x(3/4)^k\rceil$. This tests the individual predicted
positions up to the first global minimum. A certificate for the
particular clocks $(2d,d)$ would also need its terminal condition.

Write
$$
 \nu=\log_2 3,\quad \lambda=2-\nu,\quad L=c-\lambda,\quad
 n=\log_2 X,\quad D_0=n/\lambda,\quad N_0=2D_0,\quad
 z_j=\frac{\lambda j-cn}{L\sqrt{N_0}} .
 \tag{2}
$$
Let $p=F(1)>0$, with $F$ the stationary real correction distribution
of [Local time and exact cuts](local-time.md), abbreviated LT.
All assertions below are uniform for starts $1\le x\le X$ in
any single class $x\equiv b\bmod Q$ with $Q$ odd and
$1\le Q\le X^\kappa$, for an absolute $\kappa>0$.
The case $Q=1$ uses all starts.

**At one date.** There is a positive continuous $L$-periodic
function $\Phi_c$ such that, uniformly over all integer dates $j$,
$$
 \frac{Q\sqrt{\pi D_0}}{X}
       \#\{x\le X:x\equiv b\bmod Q,\ j_c=j\}
     =e^{-z_j^2/2}\Phi_c(j-n)+o(1).
 \tag{3}
$$
On each sequence of dates with $z_j\to z\in\mathbb R$, choose
uniformly from the indicated set. Then
$$
 (A_x,L_x)\ \Longrightarrow\
  (\mathbb B_z,L^{(z)}),\qquad \mathbb B_z(t)=\mathbb B(t)+tz ,
 \tag{4}
$$
where $\mathbb B$ is a standard Brownian bridge and $L^{(z)}$
is its shifted path's continuous occupation density as in LT (3).
The topology is uniform for both coordinates, over all real levels
for the second one. In particular, for $y\ge0$,
$$
 \Pr(M_x/\sqrt s>y)\longrightarrow
             \exp\big(-y^2/(2p^2)-|z|y/p\big).
 \tag{5}
$$
The date law (3) and the conditional conclusions (4), (5)
also hold with a prescribed fixed global minimum $a$ provided
$m(a)=a$ and $3\nmid a$. In that case use the corresponding
positive summand $\Phi_{c,a}$ of the profile. In particular this
gives the path and local-time laws on **each central first-arrival
date at 1**.

**Without fixing a date.** For an unrestricted uniform start in
the class,
$$
      (A_x,L_x,z_{j_c})\ \Longrightarrow\
                      (\mathbb W,L^{\mathbb W},\mathbb W(1)),
 \qquad M_x/\sqrt s\ \Longrightarrow\ p\,|G|,
 \tag{6}
$$
where $\mathbb W$ is standard Brownian motion, $L^{\mathbb W}$
its continuous occupation density and $G$ a standard normal.
Take the normalized count to be zero for $s=0$.
The path and field are asymptotically independent of
$(m(x),v(x))$ in the joint limit. The same limits in (6) hold
conditional on each of the fixed minima above, including on
the basin of 1. They also hold on the octave $X/2<x\le X$,
after shrinking $\kappa$ if needed. In particular they hold on
all $n$-bit inputs and on the subset of convergent $n$-bit inputs.
The integer $n$ in the bit-length statement is obtained by
taking $X=2^n$ and adjusting two endpoints.

In all the conditional path statements the full estimate LT (1)
persists with $N=s$ and with the same $F$. The point measure of
the visits in (1), at times $i/s$ and with mass $1/\sqrt s$
per visit, converges jointly to $p$ times the zero-level
local-time measure of the corresponding limiting path. Statements
about a single date use $[1,X]$. The first-arrival histogram
on a single octave can have empty central dates.

The principal estimate for mixing the different minima at this
resolution is, for some $\eta,\eta'>0$,
$$
 \sup_j Q\,\#\{x\le X:x\equiv b\bmod Q,\
                  j_c=j,\ m(x)>Y\}
      \ll \frac{X}{\sqrt n}Y^{-\eta}+X^{1-\eta'}
               \qquad(Y\ge1).
 \tag{7}
$$
Ordinary tightness of the minimum would be insufficient here.
We prove (7) by cutting at the first record that fails a local
descent test and projecting a word with its total retained.

We use the paper arguments in [Full clock law](full-clock-law.md)
(FCL), LT, [Local clocks](local-clocks.md) (LC),
[Mixed moduli](mixed-moduli.md) (MM) and
[Record cuts](record-cuts.md) (RC). The version of FCL needed
here includes §7.1. The scalar first-arrival histogram on the
basin is [Integer clocks](integer-clocks.md) (IC), §9. Our aim
is to retain paths and occupation densities and to control the
sum over minima at a single date. References and comparisons
are given in §9. For a statistic using only finite windows, with
its sharp logarithmic length threshold, see
[Local descent](local-descent.md). No hypothesis about all
orbits converging is used.

## 2. A uniform tail at a single date

### 2.1. The record that labels the prefix

Fix $0<\delta<\lambda/2$. Use RC (8). At a strict record $w\ge2$
test for some $1\le i\le\lfloor\log_2 w\rfloor$ with
$T^iw\le w^{1-\delta}$. Include $1$ in the set $\mathcal V$
of failures by convention. The starting point counts as a record.
The global minimum always fails, so a first failing record $v$
exists and $v\ge m(x)$. Write $L_v=1+\log_2 v$. By RC §2 and
§4.1, for some $\eta>0$,
$$
 \sum_{v\in\mathcal V,\ v>Y}\frac{L_v^2}{v}\ll Y^{-\eta},
 \qquad
 \#\{x\le X:\text{first failure at }v\}\ll X L_v^2/v .
 \tag{8}
$$
The first estimate follows by summing the binomial saving at each
binary rank. The second uses RC (7), (16), (17), including the
common-depth extension in [Record transfer](record-transfer.md).
These bounds concern visits as records, with no upper bound on
the time spent after that record.

Let $s',d'$ be the shortcut and odd counts from $x$ to $v$.
The remaining first-minimum date is determined by $v$ alone.
Indeed all states before $v$ exceed it. Thus
$$
           j'=j_c(x)-j_c(v)=s'+(c-2)d' .
$$
Write $x=2^l x'$ with $x'$ odd. When $d'>0$ the path from $x'$
to $v$ gives a reverse word of $d'$ positive letters of total
$s'-l$, including the case of an even target $v$. As in LC §1
write $U_i$ for the sum of the first $i$ reverse letters and
$$
          \omega_i=3^i2^{-U_i},\quad
          \beta_i=\sum_{k=1}^i3^{k-1}2^{-U_k},\quad
          y_i=(v-\beta_i)/\omega_i .
$$
Here $y_i$ is the odd departure with $i$ odd inputs remaining.
The decomposition into successive record descents before $v$
in RC §2 gives $y_i\ge2^{\delta i}$ and $y_i>v$. Thus
$$
 P_m(v)=\{\omega_i\le\min(1,2v\,2^{-\delta i})
                     \text{ for every }1\le i\le m\}
 \tag{9}
$$
holds through $m=d'$. By the same product calculation as RC (16),
$$
       c_\delta v\,2^{s'-\nu d'}\le x\le v\,2^{s'-\nu d'} .
 \tag{10}
$$
Indeed the extra ratio is a product of $1+1/(3y_i)$, at most
$\exp(\sum_{i\ge1}2^{-\delta i}/3)$.

### 2.2. Smoothing at this record

The following estimate is uniform in $v$ and the total.
For large enough $D\ge C L_v$, any integer $t$ and any odd
$Q\le e^{\kappa_0 D}$, the number of odd starts in a specified
class modulo $Q$ giving a legal word at $v$ of length $D$,
total $t$, and satisfying $P_D(v)$ is at most
$$
       C\,\frac{2^t}{3^D Q\sqrt D}\, L_v^2 .
 \tag{11}
$$
All constants may depend on the fixed $\delta$.

Take $r=\lfloor\theta D\rfloor$, $m=D-r$, $k=\lfloor r/2\rfloor$
with $\theta>0$ sufficiently small, fixed. Retain only $P_m(v)$.
There $\beta_m=\tfrac13\sum_{i\le m}\omega_i\ll L_v$
by (9), and
$$
                     3^r Q\omega_m\le1
$$
by taking $\theta,\kappa_0$ small and $C$ large.
For the specified odd start class $a'\bmod Q$, the spatial atom
is $v-3^D2^{-t}a'$ modulo $3^D Q$. Its density at total $t$
is $3^D Q2^{-t}$ times the count, since a word of that total
has probability $2^{-t}$. Integrality is obtained by projection
modulo $3^D$.

Project the tail of length $r$ from $3^r Q$ to $3^k$, keeping
the full total, by MM (12) with exponent 4. This is applicable
since $\log Q\le\kappa_0 D$ and $r$ is a fixed fraction of $D$.
After transport through the prefix the cost in the density at
that atom is $O(L_v D^{-4})$. Indeed the coefficient for each
prefix total is at most $C L_v+3^r Q\sup\omega_m$ by LC (10)
and MM §2. Different prefix totals use different remaining
totals in the sum of norms in MM (12).

At depth $3^k$ the last $r-k$ letters affect only the total.
Their probability at the required sum is at most $C D^{-1/2}$
by LC (6). The density after this bound is at most that
factor times
$$
       \rho_{m+k}(v;P_m(v))\ll L_v^2,
$$
where $\rho$ is the total weight of legal words in RC.
For this last bound use the delayed restriction in RC (3)
with $H\asymp L_v$ and $c_0=\delta$ in RC (6). Choose its
delay fraction $\tau_0>0$ first, then $\theta$ small enough
that $m\ge\lfloor(1-\tau_0)(m+k)\rfloor$. Our restrictions
include all those needed there, and $m+k$ is sufficiently
large compared to $L_v$. This proves (11).

### 2.3. Summing the records

Choose $\epsilon_0>0$ small. By (8) the first failures above
$X^{\epsilon_0}$ contribute $O(X^{1-\epsilon_0\eta})$ starts
in total. Discard also $x<X^{3/4}$. When $v\le X^{\epsilon_0}$
the first $p_0=\lfloor n/8\rfloor$ shortcuts precede its visit,
since a shortcut decreases its input by at most a factor two.
Outside $O(X^{1-c_0})$ starts with some $c_0>0$ these bits
include at least $p_0/4$ odd inputs. This follows by the
bijection of parity words with binary classes, the binomial
tail and counting complete periods. Consequently $d'\ge c_1 n$
for an absolute $c_1>0$. Choose $\epsilon_0$ small enough for
$d'\ge C L_v$ in (11). All discarded counts remain
$O(X^{1-\eta'})$ even after multiplication by $Q$ if $\kappa$
is chosen sufficiently small. Also require $X^\kappa\le
e^{\kappa_0 c_1 n}$.

For each remaining $v$ and a fixed $j$, $j'=j-j_c(v)$ is fixed.
At each $d'$ use (11) with $t=s'-l$, $D=d'$, and class
$2^{-l}b\bmod Q$. Sum over $l\ge0$ with weights $2^{-l}$.
The cost after multiplication by $Q$ is
$$
          \ll \frac{L_v^2}{\sqrt n}\,2^{j'-Ld'} .
$$
By (10) only terms with $2^{j'-Ld'}\le X/(c_\delta v)$ can
occur. Their sum over $d'$ is at most $C X/v$ before the
prefactor, by the geometric ratio $2^{-L}$. Thus the total
from first failures $v>Y$ is bounded by the right side of (7),
using (8). This proves (7) and also its stronger version with
the first failing record in place of the minimum. For $Y=1$
one may include $v=1$ at the cost of a changed absolute constant.

One additional consequence will be useful. If the first failing
record is at most $Y$ fixed, the stages before it take at most
$n/\delta$ shortcuts, by RC §2. Therefore
$$
        j_c(x)\le 2n/\delta+\max_{v\le Y}j_c(v).
 \tag{12}
$$
No effective bound on the final maximum is needed.

## 3. A fixed minimum and a pair of clocks

Let $\mathcal A=\{a\ge1:m(a)=a,\ 3\nmid a\}$. Every possible
global minimum is odd, since a positive even integer immediately
decreases. At any fixed minimum divisible by three there are only
the starts $2^s a$, as no multiple of three can occur after an odd
input. In particular those fixed minima give zero limiting mass.

Fix $a\in\mathcal A$. The paths counted here are exactly
$$
         T^s x=a,\qquad T^i x>a\ (0\le i<s),\qquad u_s=d.
 \tag{13}
$$
Their inputs before time $s$ are distinct. Moreover
$$
             \tfrac12<v(x)\le1 .
 \tag{14}
$$
For $a=1$ this is [the first-visit bound](residue.md) (2).
For $a>1$, the small-start certificate there excludes
$1<a<16384$ from $\mathcal A$. Hence all earlier inputs in
(13) exceed 16384 and the high-segment bound (4) there gives
$-\log v(x)\le461/1000<\log 2$. These are uses of the existing
deterministic results. If $3\mid a$ and $a$ is a minimum,
then $v(x)=1$, so (14) holds for those starts as well.
The set $\mathcal A$ itself need not be
known. Write
$$
                   Y=2^{s-\nu d},\qquad x=aYv(x).
$$

**Pair law.** There is a nonzero finite atomless measure $\mu_a$
on $[1/2,1]$ with the following property. Assume $d\to\infty$,
$|s-2d|\le C_2\sqrt d$, $(2d-s)/\sqrt s\to z$ and
$Q\le\exp(\kappa_1 d)$ odd. Then for any continuous $\psi$ on
$[1/2,1]$ and bounded continuous $f$ on the path and field space,
$$
 \frac{Q\sqrt{\pi d}}{Y}
 \sum_{\substack{x\ {\rm in}\ (13)\\ x\equiv b\bmod Q}}
           \psi(v(x)) f(A_x,L_x)
  \ \longrightarrow\
 e^{-z^2/2}\int\psi\,d\mu_a\
             \mathbb E f(\mathbb B_z,L^{(z)}).
 \tag{15}
$$
The sum may be restricted to any interval of $v$ if the integral
is restricted in the same way, with error uniform in the interval.
The LT (1) estimate holds on the full pair and after any such
restriction retaining a fixed positive fraction. The choice of
$\kappa_1>0$ is independent of $a$ and $C_2$. We also need an
absolute bound outside the central range. For fixed
$\delta_1>0,\ C_3>\nu+\delta_1$, if
$$
  (\nu+\delta_1)d\le s\le C_3d,\qquad
  |s-2d|/\sqrt d\longrightarrow\infty,
$$
then
$$
  \frac{Q\sqrt d}{Y}
  \#\{x\ {\rm in}\ (13):x\equiv b\bmod Q\}
                   \longrightarrow0 .
 \tag{16}
$$
Here the exponential range can depend on $\delta_1,C_3$.

We give the changes to FCL and LT, including the prefix issue
for (13), the noncentral estimate and the nonzero end height.

### 3.1. The prefix restrictions and exceptional mass

An inverse word at $a$ with partial sums $U_i$ and offsets
$\beta_i$ as in §2.1 is a record path precisely when its odd
predecessors $y_i=(a-\beta_i)/\omega_i$ are integral and exceed
$a$ for every $i\ge1$. Between successive odd departures, any
intermediate even value is at least twice the next endpoint.
The record requirement is hereditary under truncation of the
inverse word. For any prefix it implies $\beta_i<a/2$ by
(14) applied to its own first arrival. Arbitrary initial
halvings of a start above $a$ preserve (13).

For the forward comparison of FCL §2 take the initial threshold
$X_0$ so large that the good lower landing at $X_0$ exceeds $a$.
On a path (13) the passage of $X_0$ at an odd value must then
precede the terminal visit, because $a$ itself is odd.
Take the finite final length bound over values at most $X_0$
that do reach $a$ from above. The lower bound for the remaining
length after a good landing now subtracts the fixed
$\log_2 a$. Increasing the initial scale absorbs this change.
Thus both harmonic estimates of FCL §2 and LT (16) apply to
(13) with arbitrary length. In this paragraph those estimates
are on **odd starts**. Their witnesses concern the final suffix
and persist under extension by a path strictly above the old start.

In FCL (8) use LC (4) to append the same long regular extensions
at the odd unit source of each path. Every new path is still a
record path to $a$. The final clocks identify the old word of
prescribed odd depth, the added odd count and the added time,
as in FCL §3. The reciprocal lower bound per new start is now
$\omega_j3^h2^{-t}/a$ for added clocks $h,t$, since its size
is at most $a\,2^t/(3^h\omega_j)$. Consequently for each
hereditary event $E$,
$$
  \sum_{\substack{\text{record words of depth }j\\
                   3\nmid y_j,\ y_j\in E}}
                     \omega_j \ll a\,\overline\lambda(E)
 \tag{17}
$$
with the upper logarithmic density on odd starts. Dropping a
last letter gives the same factor at most three as in FCL §3
whenever the witness is still present. In particular the total
record weight at every depth is $O_a(1)$.

For the local bound and residue comparison FCL (9), (10) take
the same small fixed $\theta$, $r=\lfloor\theta d\rfloor$,
$m=d-r$. First consider odd starts, with an arbitrary additional
test on the first $m$ inverse letters. Discard
$$
                  U_m<\nu d+\log_2 Q+4 .
 \tag{18}
$$
The extra constant in (18) leaves the parity proof of FCL §4
unchanged. Indeed the first $r$ odd departures then take at
least $\delta_1 d-\log_2 Q-4$ shortcuts in the linear range
of (16), and $x\le aY$. Counting the initial parity exception
costs $O_a(Y e^{-c d})$ even after multiplication by $Q$
for a sufficiently small exponential range.

Here it is important that the projected tail really can be
left free. Retain record prefixes, so $\beta_m<a/2$.
Off (18) one has $\omega_m\le 3^{-r}/(16Q)$. For any
continuation of $i\le r$ letters,
$$
 \omega_{m+i}\le\omega_m(3/2)^i\le 2^{-r}/(16Q),\qquad
 \beta_{m+i}\le\beta_m+2^{-r}/(16Q).
$$
Every integral continued predecessor therefore exceeds $a$.
This holds also at the intermediate projected depth
$m+\lfloor r/2\rfloor$. The atom for the full class is
$a-3^d2^{-s}b$ modulo $3^d Q$. The transfer coefficient in
FCL §4 is at most $a+1$, and the boundary strips have the
same bound there. Thus FCL (9), (10) hold with constants
allowed to depend on $a$, with record weights on the right
of (9). Keep the cutoff until the record property at the
intermediate depth is known, then enlarge to all record
words with the prefix test. With $Q=1$ this gives, in
particular, $O_a(Y/\sqrt d)$ starts at the specified clocks.
Initial halvings are summed with the same geometric weights
as there. For $l>\delta_1 d/2$ the divisibility bound is
negligible on this scale, even with the extra factor $Q$.

The binary comparison of FCL (12), (13) also holds. For a
class at depth $p_1\le c_1 d$ use the intermediate clocks
$s-p_1,d-u_{p_1}$ as in FCL §4 and restrict the recovered
$x$ to $aY/2<x\le aY$. The earlier states exceed $a$ because
$x/2^{p_1}>a$ when $c_1<\delta_1$ and $d$ is large. Hence the
record condition on the remaining path is sufficient. For
the central range one can take a single fixed positive
$\delta_1<2-\nu$ with room to spare, independently of $C_2$.

It follows as in FCL (14), by (17) and the local bound with
a witness on the first $m$ letters, that the normalized
count on odd starts having
$$
       U_i\notin[1.8i,3i]\quad\text{for some }I\le i\le m_*,
       \qquad m_*=\lfloor9d/10\rfloor ,
 \tag{19}
$$
tends to zero as $I\to\infty$ after a limsup over $d$.
The normalization is $\sqrt d/Y$, uniformly throughout the
linear range of (16). Choose $\theta<1/10$ as well, so the
whole witness precedes the projection. This argument requires
no lower local bound and works also when the clock is far
from its mean.

### 3.2. Keeping the central displacement

Use $Q=1$ first. In FCL (16) require record predecessors
through $m$, the same inequalities on the $U_i$, and
$\beta_m<b'$ with $0<b'\le a/2$ in place of the original
offset condition. Take the spatial atom at $a$. Equivalently
test $(a-\beta_i)/\omega_i>a$ at the prefix positions and
let the spatial atom guarantee integrality. The restrictions
are nested and the prefix sets are finite at $m\ge I$.
The free lifts FCL (17), the summability of nonnegative
rejections and FCL (18) use only $\beta_m\le a$,
$U_m\ge1.8m$, the linear number of possible totals and the
joint projection FCL (15). All remain true. In the final
lift from $m_*$ the omitted offset and all subsequent
multipliers are exponentially small, so every integral
continuation remains above $a$. Replacing $\beta_{m_*}<b'$
by $\beta_d<b'$ costs at most $O(Ye^{-c d}+1)$ starts,
by the integer spacing on the pair of clocks. Then remove
(19) in the same order of limits as in FCL §6.3.

These arguments apply with normalization $\sqrt d$ in the
joint density in place of division by $\pi_d(s)$, **uniformly**
over the linear range. Indeed the free-lift estimates before
normalization gain $O(d^{-1/2})$ from the unused letters,
as do the sums of the consecutive rejection costs.
At the final spatial lift the factor $\sqrt d$ still gives
vanishing error. For fixed base $m$ condition on the first
$q_m=m+\lfloor m/16\rfloor$ letters as in FCL §7. For every
fixed total $u$ there,
$$
 \sqrt d\,\pi_{d-q_m}(s-u)
     \longrightarrow \frac{e^{-z^2/2}}{2\sqrt\pi}
$$
in the central regime. Outside it, when $|s-2d|/\sqrt d\to
\infty$, this tends to zero by unimodality and LC (6),
first comparing to the edge of an arbitrary fixed central
window and then increasing its width. The uniform bound on
these quantities permits dominated convergence. The summable
costs of FCL (18) and the subsequent removal of (19) now
prove the vanishing in (16) for odd starts at $Q=1$.

In the central regime the conditional increments in the
Gaussian calculation of FCL §7 have total $-z$ instead of
zero. More explicitly the sum of the normalized block totals
after centering by twice the block lengths tends to $-z$.
The last normalized increment is therefore
$-z-\sum_{i<k}z_i$ for $k$ blocks, and the denominator in
the limiting density is $q_1(-z)$, where $q_t$ is the
centered Gaussian density of variance $t$. The same compact
Riemann sums give the bridge from zero to $-z$ for
$(U_{\lfloor dt\rfloor}-2\lfloor dt\rfloor)/\sqrt{2d}$.
The finite initial letters do not change this limit.

For the scalar counts the same construction gives the limiting
measure $\mu_a$ in the coordinate $1-\beta_d/a$ after summing
the initial halvings. Its scale is fixed by (15). Indeed for
odd starts the normalized limit has the factor $1/2$ from
the last displayed local estimate. At $x=2^l x'$ the suffix
uses $s-l$ and $Y2^{-l}$, and the terminal real correction
is unchanged. The factor $\sum_{l\ge0}2^{-l}=2$ cancels
the $1/2$. The tail after any fixed cutoff in $l$ is uniformly
small by the $O_a(Y2^{-l}/\sqrt d)$ upper bound for
$l\le\delta_1 d/2$, then divisibility. This also proves (16)
for all starts. The continuity proof in FCL §7 works at each
offset threshold, since its short offset-interval estimate
uses only the same prefix bounds. Specifically at length $j$
the initial bound for a change of threshold by $h$ is
$O_a(j(h+e^{-c j}))$, with later lift errors $O_{a,B}(j^{2-B})$.
The exceptional error (19) is uniform in the threshold.
Thus the limit has no atoms, including at the two endpoints
by the same interval estimate. It is nonzero by LC (3), (4)
for the fixed unit target $a$.

### 3.3. The forward path, marks and classes

For the uniform law on the full central pair the denominator is
now bounded below by a positive constant times $Y/\sqrt d$.
Split into the first $\lfloor c_1 d\rfloor$ parity bits and
the part beginning at the $(\lfloor c_1d/5\rfloor+1)$st odd
departure, as in FCL §5 and LT §5.2. The binary estimate in
§3.1 bounds all exceptional events on the first part by their
fair-bit probabilities times a constant. For the other part
use the harmonic estimates of §3.1, (17) and the clock cut
there, exactly as in those sections. The external horizon is
$s$ shortcuts. All clocks in the central range satisfy
$s\sim 2d$. We obtain FCL (3), (4) with that horizon and
the three bounds LT (15). They give tightness of $A_x$ and
$L_x$, and LT §§5.3–6 give the uniform mark estimate and
identify the local-time field from the path. This applies
without any zero-endpoint assumption in those estimates.

At the start of the final $i$ odd letters the forward discrepancy
is now
$$
       S_{s-U_i}=(2d-s)+(U_i-2i).
$$
The tightness of $A_x$ permits replacement of
$1-U_i/s$ by $1-i/d$ as in FCL §7. Indeed the largest
$|U_i-2i|$ is $O_{\mathbb P}(\sqrt d)$ by the identity and
the bound on $\|A_x\|_\infty$. Time reversal of the centered
bridge therefore gives $\mathbb B(t)+tz$ in forward time.
The same finite-dimensional limits with each fixed terminal
interval give independence of the limiting path and the real
coordinate. The identification by the occupation formula in
LT §6 gives the joint limit with the local times.

Finally FCL §7.1, specifically the product weights (19a), applies
to the class comparison in §3.1. It compares the characteristic
functions on any fixed finite list of reverse partial sums with
the same absolute error $O_a(Yd^{-10})$ after multiplication
by $Q$. The constants may depend on the fixed linear range
and on $a$. The exponent in the permissible modulus depends
only on that range, since the prefix transfer costs a fixed
factor $O_a(1)$ and the Fourier powers are fixed. The binary
and reverse exceptional sets used for tightness and the mark
estimate have the same class error by §3.1 and FCL §8.1.
This proves (15), (16) for the specified odd classes. A finite
grid of small $\mu_a$-mass intervals gives the stated uniformity
in the terminal interval by positivity for the errors at the
two ends. The proofs use convergence along any sequence of
the allowed parameters, which gives the claimed uniformity.

## 4. Summation at one date

For $a\in\mathcal A$ set, for real $w$,
$$
 K_a(w;\psi)=2^w\int {\bf1}_{a v\le2^{-w}}\psi(v)\,\mu_a(dv),
 \qquad K_a(w)=K_a(w;1).
 \tag{20}
$$
For the other $a$ put $K_a=0$. With $r_a$ the representative of
$r+\log_2 a$ in $[0,L)$ modulo $L$, define
$$
 \begin{aligned}
 \Phi_{c,a}(r)
   &=\sum_{h\in\mathbb Z}K_a(r-Lh)\\
   &=\frac{2^{r_a}}{a}
       \left(\mu_a\{v\le2^{-r_a}\}
                     +\frac{\mu_a([1/2,1])}{2^L-1}\right)
        \qquad (a\in\mathcal A).
 \end{aligned}
 \tag{21}
$$
Indeed $L>1$ and $v\in[1/2,1]$, so only the first possible
slice can be partial, followed by a geometric sum of full slices.
The functions are continuous and $L$-periodic by atomlessness,
including at $r_a=0$. Each is strictly positive for $a\in\mathcal A$.

For fixed $a\in\mathcal A$ and $|z_j|\le C_4$ consider
$$
 u=\left\lfloor\frac{j-n+\log_2 a}{L}\right\rfloor,\quad
 d=u+h,\quad s=j-(c-2)d.
$$
For $x$ in (13) the restriction $x\le X$ is exactly
$a v(x)\le2^{-w}$, $w=j-n-Ld$. Hence $h\ge0$ by (14).
For every fixed $h\ge0$ we have $d=D_0+O_{a,C_4,h}(\sqrt n)$ and
$$
           \frac{2d-s}{\sqrt s}
       =\frac{cd-j}{\sqrt s}=z_j+o(1).
 \tag{22}
$$
Also $Y=X2^w$. Apply (15) at this pair. It gives, on the scale
$Q\sqrt{\pi D_0}/X$, the term
$$
 e^{-z_j^2/2}K_a(w;\psi)\ \mathbb E f(\mathbb B_{z_j},L^{(z_j)})
 \tag{23}
$$
up to $o(1)$. The expectation is continuous in its end height.
For one verification, approximate each expectation on a sequence
$z_i\to z$ by the conditional expectation on a sufficiently large
pair at $a=1$, $Q=1$, with scaled end height within $1/i$ of
$z_i$ and error at most $1/i$. Such pairs exist by (15) applied
at each fixed $z_i$ and the positivity of the mass. Require
$d_i\ge i$ as well. Applying (15) along this single sequence
proves continuity at $z$. Thus the argument by subsequences
in (22) is uniform on each compact set of $z_j$.

For the tail in $h$ and for noncentral dates, fix $C_5>2/\delta$
and first take $0\le j\le C_5 n$. Discard $x<X^{3/4}$ and the
same initial parity exception as in §2.3. For each fixed $a$,
all remaining paths to $a$ have $d\ge c_1 n$, $s\le C_5n$
and $s-\nu d\ge(3/4)n-\log_2 a$. They lie in a fixed linear
range of (16) with room to spare, independently of $a$ for
all sufficiently large $X$ depending on $a$. Choose $\kappa$
small enough that $X^\kappa$ fits its modulus range and that
of (15) at $d\ge c_1 n$. The upper bound of §3.1 and its
class comparison give total normalized cost $O_a(2^{-Lh})$
for each such $h$. The discarded starts contribute $o(1)$
in aggregate. For $|z_j|\to\infty$ and each bounded $h$, if
the pair remains in this range, then
$|2d-s|/\sqrt d\to\infty$ by
$cd-j=(\lambda j-cn)/L+O_{a,h}(1)$. Apply (16).
For $j>C_5 n$ use (12) and the first-failure version of (7),
first at any fixed $Y$ and then with $Y\to\infty$. Negative
dates have no starts. This proves the fixed-minimum version of
(3), and the absolute error summed over $d$ also tends to zero
uniformly in $j$ at a fixed $a$. A fixed $a$ divisible by three
gives negligible mass even on this scale.

### 4.1. All minima and both clocks retained

We claim
$$
        \sum_{a\in\mathcal A,\ a>Y}
                  \frac{\mu_a([1/2,1])}{a}\ll Y^{-\eta}.
 \tag{24}
$$
Choose, for example, integers $j$ increasing to infinity and
$n=j-L\lfloor j/c\rfloor$ so $z_j\to0$ and $j-n\equiv0\bmod L$.
Use the fixed-minimum result at $Q=1$ for any finite set of
$a>Y$. Its sum is bounded by (7) after normalization and passage
to the limit. The lower bound in (21) now proves (24) by
taking a supremum over finite sets. Thus
$$
                   \Phi_c=\sum_{a\in\mathcal A}\Phi_{c,a}
$$
converges uniformly and is continuous. Its $a=1$ summand is
bounded away from zero. Use (7) and (24) to truncate to a finite
set of $a$ in (3), then apply the fixed-minimum calculation.
This proves (3).

Here is a more precise version. Let $\psi_a$ be continuous
functions on $[1/2,1]$, uniformly bounded over positive integers
$a$, and let $f$ be a bounded continuous test on paths and fields.
Put
$$
 \begin{split}
 B_{j,d,a}={}&\frac{Q\sqrt{\pi D_0}}{X}
    \sum_{\substack{x\le X,\ x\equiv b\bmod Q\\
          j_c(x)=j,\ u_s=d,\ m(x)=a}}
        \psi_a(v(x)) f(A_x,L_x),\\
 B^*_{j,d,a}={}&
        e^{-z_j^2/2}K_a(j-n-Ld;\psi_a)\
                           \mathbb E f(\mathbb B_{z_j},L^{(z_j)}).
 \end{split}
$$
The first sum is empty for negative $d$. Then
$$
       \sup_j\sum_{a\ge1}\sum_{d\in\mathbb Z}
                        |B_{j,d,a}-B^*_{j,d,a}|=o(1).
 \tag{25}
$$
In fact (23) proves this on finitely many minima and offsets
$h$ for central dates. The discarded offsets and noncentral
dates have the bounds just proved, by absolute values for the
true and limiting measures. For the remaining minima the sum
of the absolute bounds uses (7) for the true measures, and
(21), (24) for the approximations. This permits even a choice of
a different subset of pairs $(a,d)$ at every date.

For bounded $z_j$ the positive lower bound on the profile allows
division by the count. Equation (25) gives (4), as well as the
same limit for a fixed allowed minimum. In LT (1) one need only
retain finitely many $a,h$ at arbitrarily small relative cost.
For each retained pair use its *unrestricted* visit error bound
in §3.3 to bound the exceptional count even if the terminal
interval cuts off most of its mass. Division is by the whole
date count, so no small terminal interval denominator occurs.
This proves the mark estimate at those dates.

## 5. Mixing over the dates

We record the limit with the minimum and its terminal coordinate
kept. Write
$$
       \xi_a(dv)=\frac{2}{a\log(4/3)}\frac{\mu_a(dv)}{v}
                  \quad(a\in\mathcal A)
 \tag{26}
$$
and use the zero measure for other $a$. Then
$\sum_a\xi_a([1/2,1])=1$. In the joint limit of (6) the pair
$(m(x),v(x))$ has distribution $\xi$ given by these measures
and is independent of the Brownian path and its local times.

To verify this, work at first over a compact interval of $z_j$.
From (20), by integration over one period,
$$
 \frac1L\int_0^L \sum_{h\in\mathbb Z} K_a(r-Lh;\psi_a)\,dr
       =\frac1{L a\log2}\int\frac{\psi_a(v)}{v}\,\mu_a(dv).
 \tag{27}
$$
The weighted profiles have uniformly convergent sums over $a$
by (24). The sequence $j-n$ modulo $L$ averages every continuous
periodic function to its circle mean uniformly in the initial
phase. Indeed $1/L$ is irrational, so a geometric sum proves
this for every nonconstant Fourier mode, and uniform approximation
gives the assertion. Divide the date interval into blocks of
$\lfloor n^{1/4}\rfloor$ dates. Freeze the continuous functions
of $z_j$ on each block, at a cost tending to zero after total
normalization. Use (25), (27) and the spacing
$\lambda/(L\sqrt{N_0})$ of successive $z_j$. For any continuous
compactly supported $g$, the limit is
$$
 \begin{aligned}
 &\frac QX
 \sum_{\substack{1\le x\le X\\x\equiv b\bmod Q}}
   \psi_{m(x)}(v(x)) f(A_x,L_x)g(z_{j_c(x)})\\
 &\qquad\longrightarrow
 \sum_a\int\psi_a\,d\xi_a\
     \int_{\mathbb R}\frac{e^{-z^2/2}}{\sqrt{2\pi}}\,
            g(z)\,\mathbb E f(\mathbb B_z,L^{(z)})\,dz .
 \end{aligned}
 \tag{28}
$$
Here $L\sqrt{N_0}/(\lambda\sqrt{\pi D_0})=
2L/(\lambda\sqrt{2\pi})$, giving the factor in (26).

At $Q=1$ the dates are tight in the coordinate $z_j$ by
[Parallel recovery](carry-graph.md) (1), or RC (20). Indeed
the bit length is $n+O_{\mathbb P}(1)$, $s=2n/\lambda+
O_{\mathbb P}(\sqrt n)$ and $2d-s=O_{\mathbb P}(\sqrt n)$.
Taking $\psi_a=f=1$ and increasing compact cutoffs $g$ proves
that $\xi$ has total mass one. Since (28) at these cutoffs is
uniform in the class, and the class size times $Q/X$ tends
uniformly to one, the tails of $z_j$ are uniformly tight as
well. We can now remove the compact support restriction on
bounded continuous $g$. This also gives tightness of the
minimum and of the paths and fields, by the central conditional
convergences. The uniform bound in probability in LT (1) is
preserved by the same truncation.

The mixture $\mathbb B(t)+tG$ of the bridges against an independent
standard normal $G$ is standard Brownian motion with endpoint
$G$, by Gaussian covariance. Its local times are determined by
the path as in LT §6. This proves the path and field claim in
(6) and the independence assertion. Restriction to one $a$ of
positive limiting mass is immediate. Applying the result at
$X$ and $X/2$ and subtracting proves the octave version since
the change of center in (2) is negligible on compact scaled
intervals. The normalized visit bounds on an octave follow by
positivity. At either clock, on any fixed finite set of minima,
$$
          j_c-Ld=\log_2 x-\log_2(a v(x)).
$$
Hence $s/N_0\to1$ in probability and both scaled dates and
$(\lambda d-n)/\sqrt{N_0}$ differ from $A_x(1)$ by $o_{\mathbb P}(1)$,
using (14), tightness and $\log_2 x=n+O_{\mathbb P}(1)$.
In particular (6) may keep both scaled dates at once.

Equation (25) also yields a total error $o(1)$ in (28) if one
sums the absolute pair errors with the factor $1/\sqrt{\pi D_0}$
over **all** dates. On compact windows use (25). For the rest
use the tightness just proved for the true counts and the
bounded profile times the Gaussian tail for the approximations.

## 6. The zero level on a bridge of arbitrary end height

Write $q_t(z)=(2\pi t)^{-1/2}\exp(-z^2/(2t))$ and
$f_t(y)=y q_t(y)/t$ for $y>0$. The density of the final local
time at zero of a Brownian bridge of duration $T$ from zero
to $z$ is
$$
                 \frac{f_T(l+|z|)}{q_T(z)}\,dl,\qquad l>0 .
 \tag{29}
$$
We include a verification to specify the normalization. Existence
of the continuous local time for every fixed $z$ at duration one
was proved by (15) and the occupation argument. Scaling gives
all durations. The moment argument in LT §6.1 with terminal
value $z$ in the last Gaussian factor shows that the $r$th
moment times $q_T(z)$, for $r\ge1$, is
$$
      r!\,(\underbrace{q_\cdot(0)*\cdots*q_\cdot(0)}_{r}
                     *q_\cdot(z))(T)
$$
where convolution is in time. Indeed the simplex is dominated
by the integrable product with all spatial arguments zero,
including for the next moment. The Laplace transform in $T$
at $u>0$ is $r!e^{-|z|\sqrt{2u}}/(2u)^{(r+1)/2}$ by the
Gaussian integral. This is also the transform of
$\int_0^\infty l^r f_T(l+|z|)\,dl$, since
$\int_0^\infty e^{-uT} f_T(y)\,dT=e^{-y\sqrt{2u}}$
by reflection or differentiation of the Gaussian resolvent.
Both expressions are continuous for $T>0$ by scaling the
simplex and dominated convergence on compact duration intervals.
Uniqueness of the Laplace transform gives equality. The density
in (29) integrates to one and its exponential moment series
converges everywhere, so its moments determine the law.

At $T=1$ the survival function is
$\exp(-l^2/2-|z|l)$. The threshold $Z_i<1$ in LT (1) gives
the factor $p$ at the zero level. There is no factor of two
since $S_i\equiv i\bmod2$. The marked cumulative function
differs from $p L_x(t,0)$ by $o_{\mathbb P}(1)$ uniformly
in time, including endpoint conventions. This proves (5) and
the convergence of the visit measures. In (28) the endpoint
has law $N(0,1)$. Multiplying (29) by $q_1(z)$ and integrating
over $z$ gives the density $2q_1(l)$ for $l>0$, proving (6)
for the marked count.

## 7. Singularity and variation of the date profiles

The periodic factor in (3) cannot be constant. A useful stronger
statement uses the probability measure $\xi$ of (26). On the
circle of length $L$ let $\sigma_c$ be the law, under $\xi$, of
$$
                   -\log_2(a v)\pmod L .
$$
Then $\sigma_c$ is singular continuous and the distributional
derivative of the profile is
$$
           d\Phi_c=(\log 2)\Phi_c(r)\,dr
                          -\tfrac12\log(4/3)\,\sigma_c .
 \tag{30}
$$
In particular $\Phi_c$ has bounded variation and
$\Phi_c'=(\log 2)\Phi_c>0$ almost everywhere. The same assertion
holds after summing over any nonempty subset of $\mathcal A$,
with the corresponding restriction of $\xi$ before taking the
image, without renormalization. The negative singular parts of
the different components all have the same sign.

We give a proof of the singularity needed here. It uses the
least-total covering argument and future minima of
[rStation 175, §§2 and 7](https://rstation.ai/problems/collatz/papers/175)
and [the terminal-measure paper, §4](terminal-gauge.md).
For the large-letter estimate at a fixed number of final
shortcuts we will use the passage comparison from §3.1.
The proof below needs no entropy estimates.

### 7.1. Total length of a collection of covers

Fix $a\in\mathcal A$ and $B\ge1$ constant. For a positive integer
$k$ and inverse depth $i\ge1$ let $U_{i,k}^*$ be the union of
$$
                [\beta_i,\beta_i+B\omega_i]
$$
over **all** legal words at $a$ with $\omega_i\ge2^{-k}$.
Here the record restriction is dropped, also for $a=1$.
Then
$$
                  \sum_{i\ge1}|U_{i,k}^*|\ll_a B\sqrt k .
 \tag{31}
$$
Indeed the odd sources $y=(a-\beta_i)/\omega_i$ are at most
$a2^k$. For any fixed source, the sum of the slopes over all
visits to $a$ is $O_a(1/y)$, since the first slope is at most
$a/y$ and each return multiplies by the fixed slope of a
period, strictly below one by the positive correction of a
period. If there is no return, just use the first bound.
This also gives finiteness after imposing the slope cutoff.

At any covered point choose a word of least total $t=U_i$
among those covering it at that depth. Its source $y$ cannot
have synchronized with $y+1$ by shortcut time $i$, where
synchronization means equality of the odd counts and current
states. Otherwise these equalities persist through time $t\ge i$.
Writing $l=\nu_2(y+1)\ge1$, we have $l<t$, as the odd count
at time $t$ is positive. The odd source $(y+1)/2^l$ now has
a word to $a$ with the same odd depth $i$, shorter total
$t-l$ and slope $2^l\omega_i$. Its interval
$$
      [\beta_i-\omega_i,\ \beta_i+(2^l B-1)\omega_i]
$$
contains the old interval, a contradiction.

On the octave $2^j\le y<2^{j+1}$, $j\ge16$, put
$m_j=\lfloor j/16\rfloor$. The distinct chosen sources with
$i\ge m_j$ have harmonic sum $O(j^{-1/2})$ by the
[synchronization bound](synchronization.md) (1) for pairs.
That failure test is periodic modulo $2^{m_j}$ and the octave
is a union of whole periods. Use the per-source bound just
proved and sum to $j\le k+\log_2 a$. The finitely many
small sources cost $O_a(1)$ in slope. For the case $i<m_j$
we have $y\ge2^{16i}$ and $U_i\ge16i-\log_2 a$. Even dropping
legality, the sum of the slopes in this case is at most
$$
  \sum_{i\ge1}3^i\Pr_{\rm iid}(U_i\ge16i-\log_2 a)
   \le (4/3)^{\log_2 a}\sum_{i\ge1}(6(3/4)^{16})^i<\infty ,
$$
using $\mathbb E_{\rm iid}(4/3)^{U_i}=2^i$. Multiplying by
$B$ proves (31).

### 7.2. Many depths at the same observed offset

Use the unrestricted central pair $s=2d$ in (13), $Q=1$.
We show that for some fixed $B,\epsilon_1>0$, with probability
tending to one in the successive limits $d\to\infty$ and then
$k\to\infty$, the terminal offset $\beta_d=a(1-v(x))$ lies
in $U_{i,k}^*$ for at least $\epsilon_1 k$ different $i$.
Set $N=\lfloor k/4\rfloor$ in this subsection.

The following estimate controls long letters. For any fixed
$\epsilon>0$ there exists a fixed integer $M$ such that
$$
 \lim_{N\to\infty}\limsup_{d\to\infty}
 \Pr\left(U_N\le3N,\
       \sum_{i\le N} g_i{\bf1}_{g_i>M}>\epsilon N\right)=0 ,
 \tag{32}
$$
where $g_i=U_i-U_{i-1}$. Indeed let $q=\lfloor M/2\rfloor$.
A letter $g_i>M$ contains $g_i-1$ consecutive even inputs,
hence at least $g_i/2$ windows of $q$ consecutive even inputs.
The event in (32) gives at least $\epsilon N/2$ such windows
among the last $3N$ shortcuts. This is an inherited event
at fixed external horizon.

For logarithmically weighted odd starts reaching $a$ from above
apply FCL §2.1 as in LT §5.1. In a local model of length $n_j$
the number of all-even $q$-windows has expectation at most
$2^{-q}n_j$ and variance $O_q(n_j)$ under fair bits, since
disjoint windows are independent. With the first bit fixed
odd, the exceptional probability for an upper bound
$2^{-q}n_j+n_j^{2/3}$ is still $O_q(n_j^{-1/3})$.
Only scales $m_j\ll N$ can intersect the last $3N$ shortcuts
by the landing bounds, and on them
$\sum n_j\le C N$, $\sum n_j^{2/3}\ll N^{2/3}$.
The sum of the exceptional probabilities over the geometric
scales is $O_q(m_0^{-1/3})$, in addition to the passage errors.
The counts on the stopped segments are bounded by those of
their full local models, since we count nonnegative indicators.
Windows crossing joins cost $O(q\log(N+2))$ and the terminal
piece costs a fixed $C_a(m_0)$. Take $q$ so large that
$C2^{-q}<\epsilon/4$. Let $N$ grow and then $m_0$ grow,
with $q$ fixed. This proves that the upper harmonic density of
the witness tends to zero. For fixed $N$ and sufficiently large
$d$ the witness in (32) is determined by the first $N$ reverse
letters. Apply (17) and the clock cut in §3.1 with this witness,
sum over initial halvings and use (15) for the denominator.
This proves (32).

There is also a proof using just the scalar route in
[Window comparison](window-comparison.md), WC §5.2, and its
letter comparison (5). For the successive limits in (32)
it suffices to rule out a sequence $N\to\infty$, $d\ge N^2$
with probability bounded away from zero. Take a fixed small
$\delta>0$ with $3\delta<\epsilon/2$. The first
$\lfloor\delta N\rfloor$ letters have total at most $3\delta N$
except with probability $o(1)$, by (19) and the summation over
initial halvings in §3.2. Split the remaining indices through
$N$ into a fixed number of consecutive intervals of lengths
comparable to $N$, each of length at most $\eta A$ for its
first index $A$, with $\eta$ as in WC §2. Apply WC (5)
separately to each interval. Under its reference law the cost
of conditioning $d+1$ letters on the total $2d+1$ is bounded
on each such block by the complementary local bound LC (6),
since $N=o(d)$. Choose $M$ with
$\mathbb E_{\rm iid}(g_1{\bf1}_{g_1>M})<\epsilon/4$.
By the law of large numbers the long letters sum to at most
$\epsilon/2$ times each block length with probability
$1-o(1)$ under the independent law, hence also under the
reference and actual laws. A finite union bound proves (32)
even without imposing $U_N\le3N$.

Choose a fixed $\rho>0$ with $\nu+2\rho<1.7$.
Outside a set of probability tending to zero in the same
successive limits, $U_N\le3N$ and $U_j\ge(\nu+2\rho)j$ for
$N\le j\le d$. Through $m_*=\lfloor9d/10\rfloor$ this is
(19) with $I=N$. Beyond $m_*$ use
$U_j\ge1.8m_*+j-m_*\ge1.7j$ for large $d$.
Set
$$
       A_i'=U_i-(\nu+\rho)i,\qquad
       b_i'=\min_{i\le j\le d} A_j'.
$$
Then $b_N'\ge\rho N$, $b_0'\le0$. An increase from $b_i'$ to
$b_{i+1}'$ requires $b_i'=A_i'$ and is at most $g_{i+1}$.
By (32) applied with $\epsilon=\rho/2$, at least $\rho N/2$
of the total increase through $N$ occurs with $g_{i+1}\le M$.
This gives at least $\epsilon_1 k$ indices $1\le i<N$ with
$b_i'=A_i'$ for a suitable fixed $\epsilon_1>0$, allowing
for index zero.

For each such index, $\omega_{i+l}/\omega_i\le2^{-\rho l}$
for $1\le l\le d-i$, and $\omega_i\ge2^{-3N}\ge2^{-k}$.
Consequently
$$
           0\le\beta_d-\beta_i\le
                      \frac{\omega_i}{3(2^\rho-1)}.
$$
This is the asserted coverage with $B=\max(1,1/(3(2^\rho-1)))$.

### 7.3. Passing to the terminal law

The set of offsets covered at least $\epsilon_1 k$ times
is a finite union of closed intervals and points. By (31)
its length is $O_a(k^{-1/2})$. Its enlargement to a union
of mesh cells of size $2^{-k}$ still has length
$O_a(k^{-1/2})$. In fact take all cells meeting the set.
Each such cell meets at least $\epsilon_1 k$ of the unions
$U_{i,k}^*$. For each $i$, covering its union by all cells
that meet it increases length by at most a factor three,
since each component already has length at least $2^{-k}$.
Sum the resulting bounds before dividing by $\epsilon_1 k$.

By (15) and atomlessness, the image of the normalized measure
$\mu_a$ under $v\mapsto a(1-v)$ gives these cell unions mass
tending to one. Passing to a subsequence with summable lengths
and summable missed masses gives a Lebesgue-null set carrying
the entire measure. Thus $\mu_a$ is singular. The same argument
gives a carrier of finite Hausdorff measure for the gauge
$t\sqrt{\log(1/t)}$ by taking the liminf of these covers along
the subsequence.

Finally the map $v\mapsto-\log_2(av)$ is Lipschitz on
$[1/2,1]$ at each fixed $a$, and reduction modulo $L$ preserves
null sets. By (26) the countable mixture $\sigma_c$ is singular
and atomless. For each $a$ differentiate (20) as measures.
The derivative of $2^w$ supplies the first term in (30).
The downward cutoff at $w=-\log_2(av)$ contributes mass
$-1/(av)$ per unit of $\mu_a$. Periodize and sum over $a$
using (24), which gives absolute summability of the variations.
This proves (30).

## 8. Consequences for possible exceptional orbits

The estimates give tests on the limiting distributions that
would exclude escape or restrict the number of cycles. We do
not establish their hypotheses.

First, there is an **absolute** $c_*>0$ such that for every
$a\in\mathcal A$,
$$
       \mu_a\big([1-1/(16a),1]\big)\ge c_* .
 \tag{33}
$$
Use LC (3), (4) with $s=2d$, $Q=1$, target $a$. The selected
starts reach $a$ strictly from above and have $Z_s<1/16$.
Their counting constant is bounded away from zero independently
of $a$. Pass to the limit for each fixed $a$ in (15).
In particular the limiting frequency of minimum $a$ is at
least $c/a$. This lower bound is simultaneous in $a$, even
though the convergence to the limiting frequency has no
asserted uniform rate as $a$ grows.

### 8.1. A gap test for escape

If a positive orbit escapes to infinity, then for **either**
date and every open arc $I$ of the circle of length $L$ with
$$
                         |I|>\log_2(3/2)
$$
one has
$$
 \xi\{(a,v):a>Y,\ -\log_2(a v)\bmod L\in I\}\gg_{I,c} Y^{-1}
 \tag{34}
$$
for every sufficiently large $Y$. In particular if $\Phi_c(r)$
is proportional to $2^r$ on a lift of even one such arc, then
no orbit escapes. The same is true if the left side of (34)
is $o(1/Y)$ along an unbounded sequence.

Indeed consider the successive tail minima $a_i=m(T^i x)$ of
an escaping path. They are nondecreasing and tend to infinity.
After the first odd input they are all units modulo three.
At a strict increase, $T^i x=a_i$, and
$$
          a_i<a_{i+1}\le T(a_i)=(3a_i+1)/2 .
$$
Consequently the distinct values of $\log_2 a_i$ increase
without bound in steps at most $\log_2(3/2)+o(1)$.
Choose an arc strictly inside $I$ still longer than this
limiting step bound. In the increasing logarithm coordinate
use its negative and translates by $L$. For large $Y$ take
the next such interval starting strictly above $\log_2 Y$
and at most $L$ beyond it. The first logarithm at or above
its left endpoint lies in its closure. This gives an
$a_i\in\mathcal A$ with $Y<a_i\le2^{2L}Y$ and phase
$-\log_2 a_i$ a fixed positive distance inside $I$.
On the interval in (33), $-\log_2 v=O(1/a_i)$, so all that
mass enters $I$ for large $Y$. Equations (26), (33) prove
(34). The profile assertion follows from (30) on the arc.
The argument uses the singular measure in (30), since the
almost-everywhere derivative alone is the same whether or not
there is a gap.

### 8.2. The unperiodized two-clock profile

Put $K(w)=\sum_a K_a(w)$, with (20). This is the profile in
(25) before summing over $d$, when $f=\psi_a=1$ and the
minimum is unrestricted. The sum is locally finite as
$a\le 2^{1-w}$ on its support. Explicitly, for $t\ge0$,
$$
           2^t K(-t)=
              \sum_{a\in\mathcal A}\mu_a\{v:a v\le 2^t\}.
 \tag{35}
$$
For a direct observation from pairs of clocks, take $s=2d$,
$X=2^t(4/3)^d$ at fixed $t$. Then $z_j\to0$ for $j=cd$,
$D_0/d\to1$ and (25) gives
$$
 2^t K(-t)=\lim_{d\to\infty}\frac{\sqrt{\pi d}}{(4/3)^d}
 \#\{x\le 2^t(4/3)^d:
        \text{first global minimum at }2d,\ u_{2d}=d\}.
 \tag{36}
$$
This expression is unchanged if one uses the minimum through
$2d+l(d)$ shortcuts for any integer $l(d)\to\infty$. In fact,
at a strict record $a\ge16384$ at time $2d$, the high-segment
bound used for (14) gives $a<2^{t+1}$ on the displayed range
of starts. This only uses distinctness before that record.
The other candidates have $a<16384$. For fixed $t$ the set of
all candidate values is thus finite. Every one with $m(a)<a$
has a finite first descent, eventually captured by $l(d)$.
The time from which the finite and infinite tests agree has
no asserted effective bound.

The following implications and equivalences hold.

* If some orbit escapes, $2^tK(-t)\gg t$ for all large $t$.
  Indeed the increasing sequence above gives at least a constant
  times $t$ distinct unit minima $\le2^t$ for large $t$.
  Use (33), (35). Thus a zero lower limit of $2^tK(-t)/t$
  rules out escape.
* Boundedness of $2^tK(-t)$ for $t\ge0$, finiteness of
  $\int a\,d\xi(a,v)$, and the conjunction of absence of escape
  with finiteness of the number of cycles are equivalent.
  By monotone convergence (35) tends to the sum of the
  $\mu_a$ masses. By (26), (14) the first moment is comparable
  to that sum. By (33) the sum is finite exactly when
  $\mathcal A$ is finite. Escape would give infinitely many
  such minima. Each cycle has its own unit minimum, since a
  positive cycle contains an odd input and later states cannot
  be multiples of three. Conversely a nonescaping positive
  orbit has some bounded value recurring, so is eventually
  periodic. Finitely many cycles then bound every minimum by
  the largest of the cycle minima.
* Universal convergence is equivalent to
  $2^tK(-t)=K(0)$ for every $t\ge0$. Indeed at $t=0$ only
  $a=1$ contributes, and its whole mass already contributes.
  Every additional $a\in\mathcal A$ would add a positive
  amount at a large enough $t$. If any orbit fails to reach
  1, discard its initial halvings and its first odd step.
  All later states are units and their minimum then belongs
  to $\mathcal A\setminus\{1\}$.

The limitation of these criteria is real. The upper bound (24)
allows infinite support, and the derivative identity (30) does
not locate an empty arc of the required length.

## 9. Sources and status

The first-passage and natural-depth mixing inputs in FCL and
RC are from [T. Tao, *Almost all orbits of the Collatz map
attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12, using Propositions
1.11, 1.14 and 7.3 in [arXiv v7](https://arxiv.org/abs/1909.03562v7).
For a route to the pair and field estimates without the
first-passage input see [WC §5.2](window-comparison.md) and
the alternative proof of (32) above.
The deterministic bounds used in (14) and the synchronization
estimate used in (31) are linked in their proofs.

[D. Leen, *Brownian motion in Collatz orbits*](https://doi.org/10.5281/zenodo.23269488)
treats the Brownian descent and independence from the minimum,
and [*Gaussian but not locally Gaussian*](https://doi.org/10.5281/zenodo.23252397)
studies the clock histogram in the basin of 1.
[Leen's synthesis, Theorem B](https://doi.org/10.5281/zenodo.23652463)
gives the mixture of shifted profiles for the first minimum in
an $\ell^1$ approximation. These are research preprints.
The fixed-target estimate in IC already gives the scalar point
law on the basin at every central date, and the formula for
$a=1$ in (21) agrees with it by the change of coordinate
$v=1-B/4$ and $\mu_1([1/2,1])=h_{\rm IC}(4)/4$.
For the terminal covering method see the sources in §7.
The companion [All dates](all-dates.md), Theorem A and §§3–5,
gives the scalar estimate for arbitrary subsets of minima by
averaging over several cuts. It also treats a binary part of
the modulus and first entry into a fixed finite set. In (21)
our measure in $v$ is its first-entry measure for
$E=\{1,\ldots,a\}$ in the coordinate $v=1-B/a$, so the
profiles agree. Its §§14–15 separate the individual phase
laws and establish nonconstancy for positive mixtures.
Here (7) uses a single first failing record and gives a power
tail in its value. Formula (25) retains the odd count as well
as the minimum, path and occupation field. The proof of (30)
also identifies the singular derivative. For the local
distribution of individual bits and fluctuations about the
marked occupation measure see [Window comparison](window-comparison.md),
[Concentration of visits](visit-concentration.md) and
[Cut fluctuations](cut-fluctuations.md).
The companion proofs of FCL, LT, IC, RC and MM are research
arguments. We have used no numerical prediction of an orbit's
behavior.

The points addressed here include the tail (7) at the scale
of one date, the absolute error summed over minimum and odd
count at that date in (25), the joint path and marked occupation
fields on these slices, and the singular derivative and
conditional tests in §§7–8. This is a paper proof. No claim
of bibliographic priority, of formal verification of the
probabilistic arguments or of resolution of the Collatz
conjecture is made.
