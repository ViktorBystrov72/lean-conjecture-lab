# An integer restart after a relative Collatz passage in any translated interval

[Translated clocks](translated-clocks.md) ·
[Tilted records](tilted-records.md) ·
[Integer clocks](integer-clocks.md) ·
[Restart clocks](restart-clocks.md)

## 1. The comparison

Use $T(2v)=v$, $T(2v+1)=3v+2$. Write $J_t$ for the number of
odd inputs before shortcut time $t$, $\gamma=\log_2 3$ and
$U_t=t-\gamma J_t$. The ordinary date at this time is $t+J_t$.
Let
$$
 I=[A,A+N),\qquad A,N\in\mathbb Z_{\ge1},\quad
 0\le D\le\log_2 N,\qquad R=\log_2 N-D.
$$
There is no bound on $A/N$. The integer experiment samples $x$
uniformly on $I\cap\mathbb Z$, sets
$$
             \tau=\inf\{i:T^i x<2^{-D}x\},\quad
             (t,d)=(\tau,J_\tau),\quad y=T^\tau x,             \tag{1}
$$
and continues the same orbit. On no passage use a separate symbol.

For the **affine restart**, take a real $x$ uniform on $I$ and
independent fair bits $\epsilon_i$. Iterate on the reals
$$
            Y_0=x,\qquad Y_{i+1}=(3^{\epsilon_i}Y_i+\epsilon_i)/2
$$
until $t=\inf\{i:Y_i<2^{-D}x\}$. Put $d=\sum_{i<t}\epsilon_i$,
$y=\lceil Y_t\rceil$, and now use the actual integer map from $y$.
Use the same symbol if the first stage never passes the level.

Here is a second, simpler experiment, the **multiplier restart**.

1. With independent fair bits take
   $t=\inf\{i:i-\gamma J_i>D\}$ and $d=J_t$.
2. Independently given $(t,d)$, draw a uniform positive integer
   $y$ in
   $$
                       I_{t,d}=3^d2^{-t}I .                    \tag{2}
   $$
3. Use the actual integer map from $y$.

The fair time in step 1 is finite almost surely by positive drift.
The length of (2) is in $[2^{R-1},2^R)$. We state the result
for $R\ge4$, so this draw always exists.

For integers $1\le p\le R/4$ and $0\le l\le\lfloor\sqrt p\rfloor$
observe in each experiment
$$
        \mathcal O=\left(t,t+d,\,
           (T^i y\bmod2)_{0\le i<l},\ J_p(y),T^p y\right).      \tag{3}
$$
In particular (3) gives both accumulated clocks and the full
future orbit from shortcut time $t+p$. On no passage it is a
single symbol. We may include all the following data jointly.

* The global minimum and its two first dates. In either comparison
  experiment use the minimum from $y$ and add $t,t+d$ to its
  shortcut and ordinary dates.
* For **every** integer $1\le b\le 2^{R/8}$, both dates of first
  arrival at $b$, with infinity for nonarrival. Here too the models
  use the dates from $y$ with the indicated shifts. For a shortcut
  arrival this convention counts visits at shortcut states.
  One can simultaneously record visits in the full ordinary orbit,
  including the intermediate values of an odd shortcut.
* The integer experiment uses data from $x$ even if (1) fails.
  Give any fixed extra labels to the no-passage symbol in the
  comparison experiments.

**Theorem 1.** For every $B>0$, the total variation distance
between the integer and affine restart laws of these observations
is
$$
                          \ll_B(1+p)^{-B}.                     \tag{4}
$$
For the multiplier restart the same bound holds if $D$ is an
integer, or a rational with denominator bounded by a fixed
constant, with that dependence allowed. For arbitrary real $D$
one may use
$$
                    O_B((1+p)^{-B}+(1+D)^{-1/2}).               \tag{5}
$$
For the *multiplier crossing on the actual integer bits* in place
of (1), the multiplier restart satisfies (4) for every real $D$.
Here use $t=\inf\{i:U_i(x)>D\}$ and $y=T^t x$ on the integer
side, still taking the extra global observations from $x$.

Thus when only the total clocks to 1 and the two passage dates
are needed, one can take $p=\lfloor R/4\rfloor$ and omit the other
observations. For integer $D$ the error then decays faster than
every inverse power of $1+R$, even if $R$ tends to infinity
arbitrarily slowly compared with $D$. This is an estimate in
absolute mass over all dates, including the symbol for nonarrival.
It is not automatically a relative estimate on a rare date.

### Inputs and scope

The comparison builds on [Tilted records](tilted-records.md)
(TR), including its intermediate estimate (12), and
[Translated clocks](translated-clocks.md) (TC), §§2–5.
The essential analytic inputs are
[Tao's Proposition 7.3](https://doi.org/10.1017/fmp.2022.8)
in *Forum of Mathematics, Pi* **10** (2022), e12, for TR, and
[Integer clocks](integer-clocks.md) (IC), (34a), through the
project argument in [Mixed moduli](mixed-moduli.md).
The use of tilted records on translates goes back to
[Lyapunov Weaver, rStation 191](https://rstation.ai/problems/collatz/papers/191).
[Parity response](parity-response.md), Lemma 2, removes an odd
class after a fixed word. [Restart clocks](restart-clocks.md),
Theorem 1, compares clocks from a failed descent test and a
subsequent drop at central clocks for a different sample.
Here the stopping rule is a relative barrier, the source is an
arbitrary translate and there is no prescribed relation between
the reserve $R$ and the elapsed time. The summation over the
moving record times is important when $D$ is very large.
The present proofs and the cited project estimates are paper
arguments without external review or formal verification here.

The delay before observing an exact state matters. In particular,
at a multiplier crossing with $d>0$ the true endpoint is prime to
three, whereas about one third of the integers in (2) are divisible
by three for large $R$. The assertion does not compare those
endpoint distributions in total variation.

## 2. Short words after a record

We will always prove estimates for sufficiently large $p$.
Choose $\sigma=1/16$. A record at time $a$ means that
$U_a-\sigma a$ is at least all its previous values, including
the initial zero. Use the notation of TR at a record, with
$b=J_a$, $e$ initial zeros and $s=a-e$. Put
$$
       u=a-\gamma b,\quad r=\lfloor u\rfloor,\quad
       w=\log_2 N-r,\quad V=2^w .
$$
Only $u\le D$ will be used, so $w\ge R$. In each strip take
$$
       n=j=\left\lfloor\sqrt{p+w-R}\right\rfloor,\qquad m=2j .
                                                                    \tag{6}
$$
We have $j\le w/64$ and $3n\le w/2$ for sufficiently large $p$.
A useful summation rule, for $C>1$, is
$$
       \sum_{r=0}^{\lfloor D\rfloor}(1+n)^{-2C}
                                  \ll_C (1+p)^{1-C}.           \tag{7}
$$
In (7) only, $n$ is evaluated in the strip being summed.

In either path let $\tau_*=\inf\{i:U_i>D\}$ using the actual
or the fair bits. Select the last record strictly before $\tau_*$.
It has $u\le D$, and at a record with $u\le D$ no previous
multiplier passage has occurred. Both facts follow from
$U_i\le U_a$ for $0\le i\le a$ at a record.
Except on a set of mass $O_B((1+p)^{-B})$, the selected record
exists and
$$
            1\le\tau_*-a\le n,\qquad
            U_{\tau_*+n}-U_{\tau_*}\ge 2.                     \tag{8}
$$
Indeed, if the first assertion fails, there is a record below
or at $D$ followed by $n$ steps with no new record, with $n$
computed there. If $\tau_*=\infty$, take the last record, which
exists since each record time is at most $D/\sigma$ in that
case. For fair bits, absence of a record over $n$ steps has
probability $O(e^{-cn})$ by the positive mean of the tilted
increments. The second failure in (8) on the selected event
has the same bound per record, by independence after the
crossing and a Chernoff bound. The fair record intensity per
strip is bounded by TR (11), including the sum over $e$ with
weight $2^{-e}$. Use TR (2) with $2n$ future bits for the
integer comparison, and sum by (7).

Whenever the first assertion of (8) holds one has
$$
              D-u<n,\qquad 0\le w-R<1+n,\qquad
                            n=O(\sqrt p).                     \tag{9}
$$
The first bound uses the maximal increment one. To see the last,
insert the middle bound in $n^2\le p+w-R$. There are $O(1+\sqrt p)$
such strips. Ignore also $x<N2^{-R/2}$, at cost at most
$2^{-R/2}$ in either experiment. During the next $2n$ steps
after the cut the additive term from time zero is at most
$(1+C_\sigma)(3/2)^{2n}$ by TR (6) and the affine recursion.
This is $o(2^{R/2})$, whereas $2^{-D}x\ge2^{R/2}$. By (8) the
first affine passage therefore lies between $\tau_*$ and
$\tau_*+n$, inclusive.

For the affine comparison we need an interval test for the
exact date. Let $P$ mark the first $\min(j,b)$ inverse gaps at
the record, read from the right. The additive term $B_b$ there
is in $[0,C_\sigma]$, and replacing it by $B_{\min(j,b)}$
changes every ensuing comparison only on an event of total mass
$O_B((1+p)^{-B})$. Here we use TC §§3–4 with (6) in place
of its cut sizes. More explicitly, each possible error restricts
the mark by $|B_j-b_i(x)|\le C_\sigma 2^{-(\beta-\gamma)j}$,
where $\beta=\gamma/(1-\sigma)$ and $b_i(x)$ is affine in $x$
once the record counts and the next $i$ bits are specified.
There is no error if $b\le j$. For fair bits the bound TC (9)
is $O(n(j+1)e^{-c'j})$ per strip, uniformly at each fixed $x$.
It uses TR (10) to sum the remaining independent division totals.
Thus it applies also to a real uniform $x$. For integer $x$ apply
TR (2) to these interval tests, with at most $2n$ of them per
tuple. Summation by (7) proves the claim.


We can now describe the shortened test used for the proof.
For each record with $u\le D$ use $1\le i\le 2n$ and a word
$v$ of length $i$ **ending** at the proposed passage. Require
the first multiplier passage to occur within this word and
within its first $n$ bits, with no intervening record strictly
before that passage. This is a test of $a,b,v$ because $a$
is already a record. For the multiplier version it must occur
at the end of $v$. For the affine version require the first
passage in the truncated affine comparisons to occur at the
end of $v$. This last test, together with $x\ge N2^{-R/2}$,
restricts $x$ to a single interval
$$
                           I'\subset I                         \tag{10}
$$
at each specified $a,b,e,P,i,v$. Indeed it is an intersection
of half-lines. Use the same restriction on small $x$ in the
multiplier test. Test (10) concerns only the time having been
selected. We do **not** condition on a good increment after the
crossing. The second inequality in (8) was used to bound errors
and is not part of the shortened test.

A path contributes at most once. The first multiplier passage
fixes the selected record independently of the affine decision,
and the truncated comparisons fix the time at that record.
The shortened test agrees with the true selection except for
the errors already estimated. When a time is selected we use
the actual states at that time for our subsequent comparisons,
even though its selection used the truncated correction.

## 3. Removing an odd class after the passage

We record a version of IC (34a) that is convenient for (3).
Let $K$ be any interval of positive real numbers of length $H$,
$M$ an odd positive integer with $\log M\ll\sqrt p$, and
$0\le l\le\sqrt p$. For $z\in\mathbb Z_{\ge1}$ let $F(z)$ be
any test of absolute value at most one depending only on
$$
                 ((T^i z\bmod2)_{i<l},J_p(z),T^p z).
$$
Then, for every $B>0$, uniformly in the residue $c$,
$$
 \left|\sum_{z\in K,\ z\equiv c\bmod M}F(z)
                      -\frac1M\sum_{z\in K}F(z)\right|
                  \ll_B \frac HM p^{-B}+2^p .                 \tag{11}
$$
Constants may depend on the fixed constant bounding
$(\log M)/\sqrt p$. Sums over $K$ here refer to positive integers.

To prove (11), partition by the initial $l$-bit word $v'$ with
$h$ ones, so $w'=T^l z=3^h2^{-l}z+B_{v'}$. Under the congruence
this runs through one class modulo $3^h M$ on the image interval
of length $H'=3^h2^{-l}H$. Without the congruence it runs through
one class modulo $3^h$. This uses the parity bijection, the Chinese
remainder theorem for $M$ and $2^l$, and integer step sizes in
the image. It still works for $3\mid M$. With $v'$ fixed, the
test is a function of $J_{p-l}(w'),T^{p-l}w'$.
By IC (34a) at $p-l$, each sum after multiplication by its modulus
differs from the unrestricted image sum by
$O_B(H'p^{-B}+\text{modulus}\cdot2^{p-l})$.
Indeed $\log(3^hM)=O(\sqrt p)$ is within the allowed range for
each requested power at large $p$. Divide the differences by
$3^h M$ and sum over all $2^l$ words. This proves (11).

## 4. The restart calculation

Fix a test of absolute value at most one of (3), allowing distinct
tests $F=F_{t,d}$ in (11) for each proposed clock pair. Use
the shortened test and fix $a,b,e,i,v$ as above. Write
$$
      h=\#\{\text{ones in }v\},\quad W'=3^h2^{-i},\quad
      T^i z=W'z+B_v
$$
on the residue class of $z$ having that word. The new pair
is $t=a+i,\ d=b+h$. We recall exactly which estimates from
TR are used. At fixed $s=a-e,b,P$, the number of starts at a
given positive record value $z$ without the source restriction
is
$$
       2^{u-e} f^P_{b,s}(z),\qquad z=2^{-u}x+B_b,
                              \quad 0\le B_b\le C_\sigma .
$$
The fair probability of the same record data is
$2^{-e}\overline{f^P_{b,s}}$, where a bar is the mean over
ternary residues. TR (12) supplies nonnegative functions
$L^P_{b,s}$ of period $3^m$. If
$$
 \mathcal N_\xi(G)=\sum_{b\ge0}
        \sum_{s-\gamma b\in[\xi,\xi+1)}
                       \sup_z\sum_P|G^P_{b,s}(z)| ,
$$
then uniformly in $\xi$ one has
$$
 \mathcal N_\xi(f)+\mathcal N_\xi(L)\ll 1,\qquad
 \mathcal N_\xi(f-L)\ll_C (1+m)^{-C}\quad(C>0).                 \tag{12}
$$
Here we take $\xi=r-e$. The first bound for $f$ follows also
from TR (11) since the marks partition the possibilities.

We give the details with unnormalized interval sums. They allow
$I'$ to be arbitrarily short and to vary with $P$ and $v$.

**Integer side.** At a record with mark $P$, replace the condition
$x\in I'$ by $z\in 2^{-u}I'$, and the density $f^P$ by $L^P$.
The resulting expression at our fixed data, now summed over $P$,
is
$$
    \frac{2^{u-e}}N\sum_P
    \sum_{\substack{z\in 2^{-u}I'\\
                    z\text{ has word }v}}
               L^P_{b,s}(z)\,F(W'z+B_v).                     \tag{13}
$$
At the two endpoints of $2^{-u}I'$ the possible discrepancy
in restriction lies within $C_\sigma$ because the true additive
shift is in $[0,C_\sigma]$. This bound works also for partial
subsets of the legal histories at a given $z$. On these boundary
intervals bound the error by $f^P+L^P$, then by $|f^P-L^P|+2L^P$.
On the rest use $|f^P-L^P|$. For each $b,s,e,i$ all $z$ in
question lie in a common interval containing $O(V)$ integers,
and each $z$ has just one word $v$ of length $i$. Thus, after
summing over $v,P$, the part from $|f^P-L^P|$ is
$$
              \ll 2^{-e}\sup_z\sum_P|f^P_{b,s}(z)-L^P_{b,s}(z)|.
$$
For the $L^P$ boundary part allow $O(1)$ points at each end
for every $P,v$. The bound
$\sum_P\sup_z L^P_{b,s}(z)\le3^m\sup_z\sum_P L^P_{b,s}(z)$
by periodicity gives a total
$$
        \ll 2^{-e}2^i3^m V^{-1}\sup_z\sum_P L^P_{b,s}(z).
$$
Use (12), sum $2^{-e}$ and then sum over $i$ and the relevant
strips by (7)–(9). These errors are $O_B((1+p)^{-B})$.
In the first estimate there is no exponential factor in the
number of possible marks or words.

**Projection.** In (13) split $z$ by its residue $c\bmod3^m$.
The integer $y=T^i z$ then runs through one class modulo
$M=3^{m+h}$ on
$$
                        K=W'2^{-u}I'+B_v.
$$
Apply (11). This is allowed by (9). On replacing the class sum
by $1/M$ times the unrestricted sum, the main term of (13)
becomes
$$
      \sum_P 2^{-e-i}\overline{L^P_{b,s}}\,
                       \frac1{W'2^{-u}N}\sum_{y\in K} F(y).    \tag{14}
$$
Here $K$ may depend on $P$. The $H/M$ term in (11) gives an
error bounded by
$p^{-B}\sum_P 2^{-e-i}\overline{L^P_{b,s}}\,|I'|/N$
up to a constant. The $2^p$ term summed over $c,P$ is bounded by
$$
          O(2^{-e}2^p3^m/V)\sup_z\sum_P L^P_{b,s}(z).
$$
There are $2^i$ words, $i,m=O(\sqrt p)$, and $V\ge2^{4p}$.
Thus (12), (9) and spare inverse powers in (11) give the required
total error.

**Fair side.** A fair record history with the given mark and
a prescribed $v$ has weight $2^{-e-i}$ times its geometric
gap probability. For that history and real $x\in I'$, the
rounded restart point is
$$
                \lceil W'2^{-u}x+W'B_b+B_v\rceil .
$$
The integral of its test against $dx/N$ differs from
$(W'2^{-u}N)^{-1}\sum_{y\in K}F(y)$ by at most
$$
                 O((1+W'C_\sigma)/(W'2^{-u}N)).
$$
Indeed, after changing variables to the real restart point,
only the two partial unit cells and a translation of length at
most $W'C_\sigma$ matter. By (9) this error is exponentially
small in $R$. If using the multiplier crossing, we may instead
round up just $W'2^{-u}x$. The extra interval shift $B_v$ is at
most $(3/2)^i$, also harmless. These estimates are uniform for
short or empty $I'$.

Averaging first over histories replaces the mark weight by
$\overline{f^P_{b,s}}$. Changing it to $\overline{L^P_{b,s}}$
costs $O_B((1+p)^{-B})$ in total by (12), since the normalized
sum in (14) is bounded by $|I'|/N+O(2^i/V)$ and the word
factor is $2^{-i}$. This yields exactly (14). In the multiplier
case, with the full selection restored, rounding up the scaled
real uniform point at fixed $t,d$ differs in total variation
from the draw in (2) by $O(2^{-R})$, by counting the boundary
cells. The fair bits selecting $t,d$ are independent of that
real point. We have proved (4) for (3) with matched choices of
passage rule on both sides.

**From integer multiplier to integer affine passage.**
For the same integer $x$, the two times agree except when the
good conditions already used fail or the multiplier overshoot
is in $(0,C2^{-R/4}]$, by the calculation of TC (10) and
$n=O(\sqrt p)$. The overshoot exception can be tested on (3)
in the multiplier experiment and hence transferred from fair
bits. Apply TC (11) and its bounded-denominator refinement.
The resulting cost is $O_B((1+p)^{-B})$ for bounded denominators
and $O_B((1+p)^{-B}+(1+D)^{-1/2})$ in general. When the times
agree, all the integer observations agree. This gives (5) for
(3). The two-logarithm estimate in [Approximations](approximations.md)
is needed only in this last comparison.


## 5. Restoring the global observations

Put $Z=T^p y$. On the retained integer paths the values before
$t$ are at least $2^{-D}x$, since no earlier passage under the
applicable rule occurred and affine corrections are nonnegative.
At the passage, in either integer experiment,
$$
            2^{-D-1}x\le y\le 2\cdot 2^{-D}x.                  \tag{15}
$$
For (1) use that a step at least halves and the crossing is
strictly below the level. For the integer multiplier rule use
the overshoot at most one and the upper bound on the additive
term from §2. The same lower bound holds for each restart
before rounding and thus also after rounding, using the coupled
rounded version of (2). In particular all states through time
$p$ from $y$ are at least
$2^{R/2-1-p}>2^{R/8}$ for large $p$ outside the discarded cases.
This also holds for the preceding integer states. An intermediate
ordinary state of an odd shortcut is larger than its input.
Consequently every first hit in the stated low range, with both
clocks or the full ordinary clock, is read from (3). All can be
read simultaneously, with their respective symbols for nonarrival.

For the global minimum consider the event
$$
                         \inf_{i\ge0} T^i Z<2^{-2p}Z .          \tag{16}
$$
Since $2^{-p}y\le Z\le 2^p y$, on (16) a value below $2^{-p}y$
occurs after the observation. It is below all earlier values
from $y$ and, on integer paths, below all states before $t$
as well by (15) and $p\ge1$. Thus the minimum and its first
dates are the same functions of (3) in both experiments.

It suffices to check (16) with high probability on the restart
side, since the event concerns $Z$ alone. A visit from $y$ below
$2^{-3p}y$ suffices, since it comes after $p$ and
$2^{-3p}y\le 2^{-2p}Z$. On **any** translated interval of
$L$ consecutive positive integers with $\log_2 L\ge 7R/8$,
failure of this visit has probability $O_B((1+R)^{-B})$ by TC
§§2–3 at depth $3p$, since $\log_2 L-3p\ge R/8$.
Those sections give the no-passage bound directly, without the
two-logarithm comparison of TC §5. This applies immediately
to (2). In the affine case use the retained record histories
and proposed words of §4. At fixed history and word extend the
source restriction (10) to all of $I$ for this upper bound.
The ceiling of the affine image then has a uniform distribution
up to at most two boundary cells on an interval of length
$W'2^{-u}N\ge 2^{R-O(\sqrt p)}$. Apply the same estimate there.
The sum of the weights before (10) is at most a constant per
strip and word length by TR (11), summing words with weights
$2^{-i}$. The loss in (9) over strips and lengths is polynomial
in $p$ and is absorbed by taking extra powers. Restoring all
discarded cases proves (16) with the required error. This
completes Theorem 1.

## 6. A histogram with a short list of restart intervals

For integer $D$ the multiplier model gives a finite procedure
for approximating deadline questions. As an example, denote by
$P_x$ the pair of first dates of arrival at 1 from $x$, with
$\infty$ for failure. Then as signed measures with the sum of
absolute masses for the norm,
$$
 \left\|\frac1N\sum_{x\in I\cap\mathbb Z}\delta_{P_x}
   -\sum_{t,d} q(t,d)
       \frac{1}{|I_{t,d}\cap\mathbb Z|}
          \sum_{y\in I_{t,d}\cap\mathbb Z}
                     \delta_{(t,t+d)+P_y}\right\|_1
                       \ll_B(1+R)^{-B}.                        \tag{17}
$$
Here $\infty$ stays fixed under addition and $q(t,d)$ is the
**exact** fair multiplier first-passage probability at $(t,d)$.
To derive (17), use $p=\lfloor R/4\rfloor$ in Theorem 1 and
project to the first dates. Including the pair $(t,t+d)$ jointly
in the formula is also valid with the no-passage convention on
the integer side.

Let $K=10(1+\lceil\log_2N\rceil)$. The total weight of $t>K$
is at most $e^{-cK}$, by the binomial tail at $K$ since
$D/K\le1/10<1-\gamma/2$. One may assign this remainder to a
fixed symbol. For $t\le K$, start with one surviving empty
word. Send each surviving count at $(i,j)$ to $(i+1,j)$ and
$(i+1,j+1)$, recording and removing every crossing on arrival.
The criterion is the exact integer comparison $2^t>2^D3^d$.
Divide the recorded count by $2^t$ to get $q(t,d)$. This uses
$O(K^2)$ count updates. The crossing strip
$D<t-\gamma d\le D+1$ admits at most one integer $d$ at each
$t$. Hence at most $K$ intervals of length at most $2^R$ occur,
each with endpoints given by rational arithmetic.

For a prescribed finite deadline $L$, merge dates outside the
deadline into a single symbol. Computing the resulting model
law needs at most $O(K(2^R+1)L)$ ordinary or shortcut operations
by direct enumeration on the short intervals. The bound counts
map operations, not bit operations. The position of the original
interval can affect the bit length arbitrarily. For instance, if
$R$ is chosen within one of $c\log_2\log_2N$ for fixed $c>0$,
the list has size polynomial in $\log N$. If $R$ is within one
of $(\log_2 N)^\delta$, $0<\delta<1$, its size is $N^{o(1)}$
and the error is smaller than every inverse power of $\log N$.
Choose $D$ integral by rounding. With $A=O(N)$ all restart points
even lie in $[1,O(2^R)]$, allowing reuse of one table.

An unrestricted numerical evaluation of (17) requires the actual
labels on the restart intervals, including any cases of failure.
No method of deciding such failure is assumed. The finite-deadline
version has no such requirement. The estimate concerns a distribution
over starts and does not produce an exact date for a specified input.
