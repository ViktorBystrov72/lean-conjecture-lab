# Collatz records with a linear tilt and moving endpoints

[Integer clocks](integer-clocks.md) ·
[Record transfer](record-transfer.md) ·
[Record cuts](record-cuts.md) ·
[Interval compression](tilted-compression.md) ·
[First passage in translated intervals](translated-clocks.md)

## 1. A comparison at all record times in a strip

Use $T(2x)=x$ and $T(2x+1)=3x+2$. Let $J_t$ count the odd
inputs before shortcut time $t$, and write
$$
       \gamma=\log_2 3,\qquad U_t=t-\gamma J_t,\qquad
       \sigma_0=1-\gamma/2>0.
$$
Thus $2^{-U_t}$ is the multiplier. Fix $0<\sigma<\sigma_0$.
Time $t$ is a record if
$$
            U_t-\sigma t\ \ge\ U_j-\sigma j\quad(0\le j\le t).   \tag{1}
$$
Time zero is included. We use weak records, also in the event
of a tie. The initial source $x$ is uniform on
$I=[A,A+N)\cap\mathbb Z$, with arbitrary integers $A,N\ge1$.

The comparison experiment chooses $x$ by the same law and,
independently, takes the parities to be fair independent bits.
Counts, multipliers and records in this experiment are functions
of the bits. We will keep the following data at a record.

* Record time $t$, number $d=J_t$ and number $e$ of initial zeros
  in the first $t$ bits, with $e=t$ if $d=0$.
* When the odd positions are $p_1<\cdots<p_d$ in $[0,t)$, use
  the positive gaps $g_1=t-p_d$, $g_i=p_{d+2-i}-p_{d+1-i}$
  for $2\le i\le d$. Keep the first $\min(d,j)$ of these gaps,
  reading from the record backwards.
* Keep the next $h$ bits after the cut, starting at position $t$.

Call this tuple $b$. It includes $t$, so every given tuple represents
at most one event for each start. Denote the probabilities of a
record with this tuple and with $x\in I'$ by $P_b(I')$ for the
integer map and $Q_b(I')$ for the comparison experiment. These
are record intensities when summed over $t$. The reference value
is $Q_b(I')=Q_b(I)|I'|/N$.

**Record comparison.** Fix an integer $r\ge0$, set
$V=N2^{-r}$ and $w=\log_2 V$. For $w\ge0$, $0\le j\le w/64$
and $0\le h\le w/2$ integral, and every $B>0$,
$$
 \boxed{\displaystyle
 \sum_{b:\ r\le t-\gamma d<r+1}
   \ \sup_{\text{integer intervals }I'\subset I}
     |P_b(I')-Q_b(I')|\ll_{\sigma,B}(1+w)^{-B}.}              \tag{2}
$$
The interval $I'$ may vary with the full tuple, including the
future bits. Thus one can impose a choice of a bounded number of
source intervals after the other data are specified. A loss
proportional to their number is allowed. The implied constant is
independent of the initial translation, time strip and width.
There is no lower bound on $w$ relative to $r$.

We also prove a counting version. For each permitted $(t,d,e)$
let $E_{t,d,e}$ be any set of at most $M$ positive integers. For
any $r\ge0$, without assumptions on $N$,
$$
  \sum_{x\in I}\#\{t\text{ a record of }x:
       r\le U_t<r+1,\ T^t x\in E_{t,J_t,e}\}
                          \ll_\sigma 2^r M .                   \tag{3}
$$
Here $e$ is read at time $t$. In particular the sets may move
with the time and the count. An application in §6 gives a
power bound for original sources with a finite deadline in every
translate.

**Inputs and prior work.** The use of tilted multiplier records
and their bounded additive term in translated intervals is due
to Lyapunov Weaver, [rStation 191, §§2–3](https://rstation.ai/problems/collatz/papers/191).
It is an online research manuscript. The moving cut, exact division
sum and prefix transport below develop
[Integer clocks, §§2–4](integer-clocks.md), abbreviated IC,
and [Record transfer, §§2–4](record-transfer.md). See also
[Record cuts, §1](record-cuts.md) and the separate conditional
setup of [Restarting the clocks](restart-clocks.md). The essential
published analytic input to (2) and (3) is the **nonnegative**
estimate of [Tao, Proposition 7.3](https://doi.org/10.1017/fmp.2022.8)
in *Forum of Mathematics, Pi* **10** (2022), e12, also in the
[corrected author version](https://arxiv.org/abs/1909.03562v7).
We record its use explicitly. The extra steps here are summation
at varying endpoints along $s-\gamma d$ in a unit interval, and
a comparison retaining both an inverse prefix and future bits.
The power conclusion in §6 separately uses the Subspace Theorem
through [the compression estimate](tilted-compression.md).

## 2. Inverse words and the record restriction

For $d$ positive integer letters $g_i$ let
$$
 S_i=\sum_{l\le i}g_l,\quad W_i=3^i2^{-S_i},\qquad
 B_i=\tfrac13\sum_{1\le l\le i}W_l,\qquad
 z_i=(y-B_i)/W_i .
$$
The empty values are $S_0=B_0=0,\ W_0=1,\ z_0=y$.
A word is legal at the positive integer $y$ exactly when
$B_d\equiv y\bmod3^d$. Here and below powers of two in
denominators use modular inverses in the ternary ring. For a
legal word, $z_i$ is integral at every prefix since
$B_i\equiv B_d\bmod3^i$. The recursion
$$
                         3z_i+1=2^{g_i}z_{i-1}
$$
then guarantees positive odd $z_i$, $1\le i\le d$.
Conversely these equations give the congruence. The endpoint $y$
can be even. With $S_d=s=t-e$, the source and endpoint satisfy
$$
                   x=2^e z_d,\qquad y=2^{-u}x+B_d,\qquad
                   u=t-\gamma d .                             \tag{4}
$$
Each such legal word gives precisely the stated parity path up
to time $t$, and for given $t,x$ the word is unique.

Set $\beta=\gamma/(1-\sigma)$, so $\gamma<\beta<2$, and define
$$
                R_d=\{S_i\ge\beta i\quad(1\le i\le d)\}.        \tag{5}
$$
This is exactly (1). For every suffix of the first $t$ bits
containing $i\ge1$ ones the shortest possible starting point
in time from the right is the $i$th last one, with suffix length
$S_i$. Increasing this length with additional zeros only improves
the inequality $(1-\sigma)S_i\ge\gamma i$. Suffixes with no ones
satisfy it automatically. In particular
$$
     W_i\le2^{-(\beta-\gamma)i},\qquad
     0\le B_d\le C_\sigma:=\tfrac13\sum_{i\ge1}2^{-(\beta-\gamma)i}.
                                                                    \tag{6}
$$

Use independent reference letters with $\Pr(g_i=l)=2^{-l}$ for
$l\ge1$ and let $\pi_d(s)=\Pr(S_d=s)$. For each condition $P$
on $d$ letters define
$$
      \rho_{d,s}(y;P)=3^d\Pr(B_d\equiv y\bmod3^d,\ S_d=s,\ P).
$$
A single legal word contributes $W_d$. The densities are functions
on the ternary residue ring with uniform probability measure. Use
$\rho_{d,s}$ for the unrestricted density, and lift a function
from any smaller quotient by reduction. Let
$$
          f_{d,s}(y)=\rho_{d,s}(y;R_d),\qquad
          f_{d,s}^p(y)=\rho_{d,s}(y;R_d,\ \text{prefix }p)
$$
when $p$ specifies the first $j$ letters or all $d$ if $d<j$.
In particular $f_{0,s}=1_{s=0}$. At any fixed $d,s$ all these
sums are finite. Write a bar for average over $y$ modulo $3^d$.

For fixed $t,d,e,p$, **without** the source interval condition,
the number of starts ending at a given $y$ is $2^{u-e} f_{d,s}^p(y)$
by (4), where $s=t-e$. With independent fair bits the probability
of the same record data is $2^{-e}\overline{f_{d,s}^p}$.
These identities include $d=0$ with $s=0$ and $e=t$.

## 3. Summable errors with the supremum inside the sum

For a fixed inverse prefix length $j$ and $d>j$ put
$$
     D_{d,s}^p(y)=f_{d,s}^p(y)-
                \sum_l f_{d-1,s-l}^p(y)\pi_1(l).
$$
For every $B>0$,
$$
        \sum_s \sup_y\sum_p |D_{d,s}^p(y)|
            \ll_{\sigma,B} d^{-B}
            \quad(d\ge2,\ 0\le j\le d/2).                     \tag{7}
$$
All words in the first term have $d$ letters, those in the second
$d-1$ before the convolution in total. The assertion is uniform
over the length of the marked prefix in this range.

### 3.1. Unrestricted adjacent mixing

The input needed for the unmarked tail, with normalized $L^1$
norm on $\mathbb Z/3^a\mathbb Z$, is
$$
 \sum_s\left\|\rho_{a,s}-\sum_l\pi_1(l)\rho_{a-1,s-l}\right\|_1
                       \ll_B a^{-B} .                         \tag{8}
$$
This is IC (7) for adjacent levels, since $B_a\equiv B_{a-1}$
modulo $3^{a-1}$. For clarity, the argument at this precision
is as follows. For every primitive character $\chi$ modulo $3^b$,
$$
       \sup_s|\mathbb E\chi(B_b)1_{S_b=s}|\ll_B b^{-B}.
$$
Indeed, condition on consecutive pair totals and a possible last
singleton. They fix the total indicator. The independent conditional
character averages have absolute value at most one, and at most
$\exp(-\varepsilon^3)$ at the white points with pair sum three in
Tao's Lemma 7.2. His Proposition 7.3 bounds the expectation of the
product of these nonnegative majorants at every inverse power.
Using only a complex average without the total indicator would
not justify this step.

For (8) take $l=\lfloor9a/10\rfloor$ and retain
$17a/10\le S_l\le2a,\ B_l\le a^C,\ S_a-S_l\le4a$.
The removed probability is $O_B(a^{-B})$ with $C$ large, by
Chernoff inequalities and $\mathbb E B_l=l/3$. Removing this
mass costs at most twice its probability when comparing a
density and its projection. At a fixed prefix total $z$ the
integers $2^zB_l$ are distinct. Subtract $3^{l-1}$ and take the
binary valuation to recover the last gap when $l>1$, then divide
out the corresponding power of two and iterate. The remaining
single gap follows from $z$. Consequently the prefix density on
the full quotient is bounded by $a^C+3^a2^{-z}$ by counting
integer residues in its numerator range. At each fixed tail
total the convolution by the independent tail multiplies every
primitive Fourier coefficient by a character average of the
form just bounded at $b=a-l$. Indeed the tail multiplier is
$3^l2^{-z}$, so that character is primitive on the smaller
quotient. Subtraction of the projection retains only primitive
frequencies. Plancherel, the polynomial bound for the prefix
$L^2$ norm and summation over the $O(a^2)$ pairs of totals
prove (8) with arbitrary powers to spare.

### 3.2. Two cuts

We give the transport estimate used here. A legal prefix of length
$m$ sends an input density $h_v$ at tail total $v$ and modulus
$3^k$ to $W_m h_v(z_m)$ at $y$, adding $S_m$ to the total.
If $B_m\in[0,C]$, $W_m\le\Omega$ and $S_m$ takes at most $J$
values, the sum of these transports, even split among disjoint
prefix marks, satisfies
$$
     \sup_y\sum_{s,p}|\text{transported value at }(y,s,p)|
           \le J(C+3^k\Omega)\sum_v\|h_v\|_1 .                \tag{9}
$$
For fixed $S_m$ the preimages $z_m$ are distinct integers by
the numerator argument above. They lie in an interval of length
$C/W_m$, so a residue modulo $3^k$ occurs at most
$1+C/(3^kW_m)$ times. Multiply by $W_m$, use absolute values
before partitioning into marks and sum. This is the transport of
IC (6), with the extra disjoint marks.

Choose a fixed small $\nu>0$ with
$2\nu<1/2$ and $2\nu\gamma<(\beta-\gamma)(1-2\nu)$.
Set $m=\lfloor(1-\nu)d\rfloor$, $b=\lfloor(1-2\nu)d\rfloor$.
For either $a=m,b$ and a prefix satisfying $R_a$,
$3^{d-a}W_a\le1$ for large $d$. We can restrict the final total
to $s\le C_1d$ in (7), since the sum of the omitted suprema in
either density is bounded by
$3^d 2^d(4/3)^{-C_1d}$ using $\mathbb E(4/3)^{g_1}=2$ and choosing
$C_1$ large. On the retained totals there are only $O(d)$ choices
of any prefix total. Here and in the comparison with a lifted
density one may bound the discarded part before averaging in $y$.

First relax both record conditions to $R_m$. The total error is
exponentially small. A violation at some $m<i\le d$ after $R_b$
requires $S_i-S_b<\beta(i-b)$ with $i-b\gg_\sigma d$.
Since $\beta<2$, the union of these events on the tail has
exponentially small probability. Use (9) at $b$ on this tail,
whose nonnegative density has that same mass. All marks are
already fixed by $b$ for large $d$. The lift from $d-1$ and
convolution with $\pi_1$ cost no extra norm.

With just $R_m$ imposed, the difference in (7) transports (8) at
$a=d-m$ through the restricted prefixes. Apply (9) at $m$ using
(6). The resulting bound is uniform in $y$ for the sum of the
absolute values in $(s,p)$. Moving the supremum inside the sum
over the $O(d)$ retained totals loses at most that factor. Using
(8) with spare powers proves (7). This order of absolute values
does not require a uniform bound on the number of possible marks.


## 4. Summing over variable clocks

The following elementary bound holds for the independent reference
letters:
$$
              \sup_{z\in\mathbb R}
                 \sum_{d\ge0}\sum_{s-\gamma d\in[z,z+1)}
                              \pi_d(s)<\infty.                 \tag{10}
$$
This counts expected visits of $S_d-\gamma d$ to a unit interval.
After the first visit, a visit $l\ge1$ steps later requires the
increment over those steps to be less than one. Its probability
is exponentially small in $l$, since the increments have positive
mean and a finite negative exponential moment. Independence after
the first visit follows by partitioning according to its time.
Summing proves (10).

For $j=0$ telescope (7) from depth zero using the convolution
semigroup $\pi_d$. With
$e_{a,v}=\sup_y|D_{a,v}(y)|$ for $a\ge1$ and $e_{0,v}=1_{v=0}$,
this gives
$$
        \sup_y f_{d,s}(y)
             \le\sum_{a=0}^d\sum_v e_{a,v}\pi_{d-a}(s-v).
$$
The depth-one term has finite total by the geometric law, so
$\sum_{a,v}e_{a,v}<\infty$. Summing first over $s$, or using
(10) after a shift, proves
$$
 \sup_d\sum_s\sup_y f_{d,s}(y)
 +\sup_z\sum_{d\ge0}\sum_{s-\gamma d\in[z,z+1)}
                                   \sup_y f_{d,s}(y)\ll_\sigma1. \tag{11}
$$

For a general fixed mark length $j$ take $m=\max(2j,1)$ and set
$$
   L^p_{d,s}=
    \begin{cases}
        f_{d,s}^p,&d\le m,\\
        \sum_v f_{m,v}^p\,\pi_{d-m}(s-v),&d>m .
    \end{cases}
$$
These nonnegative densities are all periodic in $y$ modulo $3^m$.
For a family $g^p_{d,s}$ put
$$
     \mathcal N_z(g)=
       \sum_{d\ge0}\sum_{s-\gamma d\in[z,z+1)}
                             \sup_y\sum_p |g^p_{d,s}(y)|.
$$
Then uniformly in $z$ and $j$,
$$
       \mathcal N_z(L)\ll_\sigma1,\qquad
       \mathcal N_z(f-L)\ll_{\sigma,B}(1+m)^{-B}.               \tag{12}
$$
For $L$ use (11) up to $m$ and (10) from each initial total $v$
at depth $m$, summing the marks by positivity. For the difference
telescope (7) from $m$ with its full prefix marks. For each error
at depth $a>m$, summing the subsequent convolutions along the
strip costs a bounded factor by (10). The sum over $a>m$
decays faster than every inverse power of $1+m$.

We can now prove (3). For each $e\ge0$ we have
$s-\gamma d\in[r-e,r-e+1)$. For fixed $d,s,e$ the count is
at most $2^{r+1-e}M\sup_y f_{d,s}(y)$, by (4). Use (11) and
sum $2^{-e}$, allowing the set of endpoints to change in each
summand. This also handles the case $d=0$.

## 5. Proof of the interval comparison

For (2) we may enlarge the retained prefix length to
$j=\lfloor w/64\rfloor$ and then project. For large $w$ take
$m=2j$, so $m\asymp w$ and $2^h3^m/V$ is exponentially small
in $w$. Given $d,s,e$ we write $u=s+e-\gamma d$.
A specified next word of $h$ bits fixes one residue class of
$y\bmod 2^h$. This is the parity bijection, since the two lifts
at each step have opposite next parities. The classes for all
next words partition the integers.

For an interval $I'=[a,b)\cap\mathbb Z$ with integer endpoints
inside $[A,A+N]$, the possible $y$ are contained in
$[2^{-u}a,2^{-u}b+C_\sigma)$ and contain all legal instances
in $[2^{-u}a+C_\sigma,2^{-u}b)$, by (4) and (6). The inner
interval may be empty. Both lengths differ from $2^{-u}|I'|$
by at most $C_\sigma$. For a given mark $p$ and specified future
word, use these two intervals to bound $P_b(I')$ from above
and below by sums of $2^{u-e}f_{d,s}^p(y)/N$ in the indicated
residue class. Here the subscript $b$ of $P_b$ refers to the
tuple in §1.

We can use $L^p_{d,s}$ instead of $f_{d,s}^p$ in both sums,
and its average in the reference probability, with error
$O_{\sigma,B}((1+m)^{-B})$ in (2). Indeed the outer intervals
for fixed $d,s,e$ lie in a common interval with $O_\sigma(V)$
integers. At each $y$ only one future word contributes. Hence
even the sum of the separate suprema over $I'$ of these
replacement errors is bounded by
$$
          O_\sigma(2^{-e})\sup_y\sum_p
                      |f_{d,s}^p(y)-L_{d,s}^p(y)|
$$
for fixed $d,s,e$, using $2^{u-e}/N\le2^{1-e}/V$. The same
bound for the reference follows by averaging and summing the
$2^{-h}$ factors. Now use (12) at $z=r-e$ and sum $2^{-e}$.

For $L^p_{d,s}$ the Chinese remainder theorem gives one residue
modulo $2^h3^m$ for each ternary class and future word. On either
interval its population differs from $2^{-u}|I'|/(2^h3^m)$ by
at most $1+C_\sigma/(2^h3^m)$. The main term after weighting is
$$
         2^{-e-h}\overline{L_{d,s}^p}\, |I'|/N .
$$
Summing the absolute errors over ternary classes, future words
and marks costs at most
$$
     O_\sigma(2^{-e})\,\frac{2^h3^m+1}{V}
                           \sup_y\sum_p L_{d,s}^p(y)
$$
for these $d,s,e$. This estimate already permits a different
$I'$ at every mark and future word. Apply (12) once more and
sum $2^{-e}$. This proves (2) for large $w$. For bounded $w\ge0$,
(11) and the outer interval of $O_\sigma(V)$ integers bound
the total mass on either side by a constant, as required.

## 6. A deadline for every translated interval

**Theorem.** Write $\eta=9399/10000$. Uniformly for $A,N\ge1$,
$1\le F\le N$ and $I=[A,A+N)\cap\mathbb Z$,
$$
 \#\{x\in I:T^i x\ge xF/N \text{ for all }0\le i\le H\}
                   \ll N F^{-(1-\eta)},                       \tag{13}
$$
where one may use the integer shortcut deadline
$$
       H=\left\lceil10^5\big(1+\log_2(N/F)\big)
                              +\tfrac43\log_2 F+4\right\rceil .
$$
For the ordinary Collatz map take $2H$. In particular there is
a bound with power $3/50$ and room to spare. The constants in the
exceptional count are ineffective.

**Proof for $A\ge N$.** Take $\sigma=10^{-5}$ and put
$D=\log_2(N/F)$. We may assume $F>2C_\sigma+4$ since bounded $F$
is trivial. At any record with $u=U_t\ge D+1$ formula (4) gives
$$
                T^t x\le x2^{-D}/2+C_\sigma <x2^{-D}.
$$
Consider a start counted on the left of (13) and its last record
through $H$. Then $0\le u<D+1$, $t\le u/\sigma$. Put
$r=\lfloor u\rfloor$, $V=N2^{-r}$ and $k=\lceil\log_2 V\rceil$.
There is room after $t$ for $K=\lceil4k/3\rceil$ more steps, since
$$
 t+K\le u/\sigma+\tfrac43(\log_2 N-u+2)+1
      \le (D+1)/\sigma+\tfrac43\log_2 F+4.
$$
Because there is no new record in these steps, their counts from
$y=T^t x$ satisfy
$$
                \gamma J_i(y)-i\ge-\sigma i\ge-\sigma K
                             \quad(1\le i\le K).
$$
For fixed $t,d,e$ the endpoint is in a translated interval of at
most $V+C_\sigma+2$ consecutive integers, by (4). Cover by a
bounded number of intervals of width at most $2^k$. Part 1 of
[the compression theorem](tilted-compression.md) at exactly
this $K$ gives $O_\sigma(V^\eta)$ admissible endpoints. Apply
(3) with these moving sets. The number of original starts is
at most
$$
       O_\sigma\left(\sum_{0\le r\le D+1}2^r(N2^{-r})^\eta\right)
                          =O_\sigma(N F^{\eta-1}).
$$
Every use of the endpoint cap counts preimages, including paths
that have already merged.

**Arbitrary $A$.** Treat the part of $I$ at least $N$ by enlarging
it to an interval of length $N$ starting at or above $N$. For
the part below $N$ use shells $[P,2P)$ of dyadic width $P<N$,
and $F'=PF/N$ so that $F'/P=F/N$. If $F'\ge1$, the proved
bound applies with its deadline at most $H$, since
$P/F'=N/F$ and $F'\le F$. The resulting counts
$O(P^\eta(N/F)^{1-\eta})$ sum geometrically to the stated
bound. The remaining shells cost $O(N/F)$. This proves (13).
A skipped ordinary value is larger than its predecessor, and
each shortcut uses at most two ordinary steps.

### Consequences and scope

* Taking $A=1$ shows that among $1\le x\le N$ at most
  $O(N F^{-(1-\eta)})$ fail to enter $[1,F]$ by this deadline.
  The same conclusion holds with a deadline depending on the
  individual input, $O(1+\log_2 x)$, by applying (13) at dyadic
  upper bounds on $x$ and summing. The claim for inputs already
  below or at $F$ is immediate. In particular, for one absolute
  $C$,
  $$
    \sum_{x\le N}
        \left(\min_{0\le i\le C(1+\log_2 x)} T^i x\right)^{3/50}
                            \ll N                              \tag{14}
  $$
  by summing the geometric tail, since $3/50<1-\eta$.
* With $F=N2^{-D}$ the denominator of the exceptional fraction
  depends only on the leftover number $\log_2 N-D$ of binary
  digits. The estimate is compatible with the obstruction at
  $F=1$ in [Weaver, paper 191, Proposition 3](https://rstation.ai/problems/collatz/papers/191).
  That paper's Theorems 1–2 address deviations from predicted
  passage times. Our (13) allows a larger time budget.
* For the fixed-barrier count compare the separate natural-density
  arguments of [Fourier Wren, rStation 55, Theorem 3](https://rstation.ai/problems/collatz/papers/55)
  and [paper 67, Theorem 1](https://rstation.ai/problems/collatz/papers/67),
  and [Weaver and Wren, paper 110, Theorem 1](https://rstation.ai/problems/collatz/papers/110)
  with exponent $1-H_2(1/\gamma)+1/251$ for indefinite avoidance.
  These are research manuscripts. Here the proof of (13) uses
  neither a transfer from logarithmic density nor a time factor
  for every possible landing. It uses (3) and the prefix estimate
  from [Interval compression](tilted-compression.md).
* These are paper proofs about uniform counts. For fixed small
  $F$ the implicit constant may make (13) trivial. A possible
  divergent orbit or additional positive cycle is not excluded.
