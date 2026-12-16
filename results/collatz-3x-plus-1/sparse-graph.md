# Sparse state lists for exact Collatz first arrivals

A deterministic rule reduces the number of states in the
[parallel first-arrival test](balanced-clock.md). It uses a list
common to all starts of a given length. The number of possible
corrections at each retained pair is constant, and §1.2 gives
a rule with just **one** candidate value per retained pair.
Only a fraction
of order $1/L$ of the time and odd-count pairs near the expected
trajectory need to be retained, where $L$ is the jump limit.
There is a matching order lower bound for this model of a fixed list.

We use the path estimates and two populations of
[The jump needed by a parallel first-arrival certificate](jump-threshold.md),
abbreviated JT. The deterministic part below applies to any input
with the stated interval bounds. For the first choice of coefficients,
[CollatzSparseCrossing.lean](../../ConjectureLab/CollatzSparseCrossing.lean)
formalizes the single-candidate rule of §1.2, including its integer
form, soundness and coverage. The probability, list size and
complexity arguments are on paper.

## 1. An explicit list

Use the shortcut map $T(x)=x/2$ for even $x$ and
$T(x)=(3x+1)/2$ for odd $x$. Put
$$
 y_i=T^i x,\quad
 u_i=\#\{0\le j<i:y_j\text{ odd}\},\quad
 W_i=3^{u_i}2^{-i},\quad Z_i=y_i-W_i x .
$$
At time $i$ and odd count $a$ use an integer forecast $A(i,a)$.
The exact floor $A(i,a)=\lfloor x3^a2^{-i}\rfloor$ works.
The proof also allows any nonnegative forecast with $A(0,0)=x$
and $0\le x3^a2^{-i}-A(i,a)<5$, as in
[parallel recovery, §3](carry-graph.md).
A state $(i,a,c)$ represents $A(i,a)+c$. Use the following parameters.

* Take a horizon $B$, a width $w\ge0$ and a jump $L\ge128$.
  Set $D=\lfloor L/4\rfloor$.
* Keep $0\le a\le i\le B$ with $|2a-i|\le w$ only if
  $$
          mD-32\le 7i-12a\le mD+7
          \quad\text{for some integer }m.
          \tag{1}
  $$
* Keep $0\le c\le8$ for the exact floor or $0\le c\le13$ for
  the second forecast. Discard represented values zero.

For each state follow up to $L$ local shortcuts, stopping at the first
positive displacement to another listed state with the correct updated
odd count, or at 1, or at the horizon. A visit to 1 has priority also
in a tie and a current 1 is already terminal. Terminate with failure
if no continuation or visit is possible. Starting at $(0,0,0)$
and composing these links by pointer doubling gives the first
shortcut time $t$, odd count $u_t$ and ordinary time $t+u_t$, or
failure. Soundness for every input follows by induction because
the reached states store exact values, and odd shortcuts skip
only even values greater than 1. One may also require a specific
pair of clocks at termination.

**Deterministic guarantee.** Suppose the first visit to 1 occurs
by $B$, with $|2u_i-i|\le w$ up to that visit, and every available
interval of length $L$ up to it contains $r$ odd inputs satisfying
$$
                    2r-L\le L/12 .
                    \tag{2}
$$
Then the list succeeds. The number of states is
$$
                O((1+B/L)(1+w)).
                \tag{3}
$$

**Proof.** Consider the real-valued expression
$$
                F_i=7i-12u_i+8\log_2(1+Z_i).
                \tag{4}
$$
It is only used to prove coverage. The list itself uses (1),
with integer arithmetic. On an odd step
$1+Z_{i+1}=(3/2)(1+Z_i)$, so
$$
              F_{i+1}-F_i=-5+8\log_2(3/2)<0
$$
by $3^8<2^{13}$. On an even step,
$$
 F_{i+1}-F_i=-1+8\log_2\left(1+\frac1{1+Z_i}\right)\le7.
$$
An increase is possible only for $Z_i<15$, since
$\log(1+1/16)\le1/16<(\log 2)/8$.
Consequently every upward crossing
$F_{j-1}<mD\le F_j$ has $Z_j=Z_{j-1}/2<15/2$.
At that point (1) holds, since $8\log_2(1+Z_j)<32$ and the
overshoot is at most 7. The true correction for the exact floor
is $\lceil Z_j\rceil\le8$. For the second forecast it is
$y_j-A(j,u_j)<15/2+5<13$. Thus the crossed state is listed
unless it already gives the desired terminal visit.

At any reached state $s$ one has $Z_s\le13$, since the forecast
is from below. If at least $L$ steps remain, then (2) gives
$$
 F_{s+L}-F_s\ge 7L-12r-32
           =L-6(2r-L)-32\ge L/2-32\ge D .
$$
The next multiple strictly above $F_s$ is crossed by time $s+L$.
The link may end earlier at another listed state, to which the
same argument applies. If fewer steps remain the visit itself
is available. This proves the guarantee.

For the count, on the band one has
$7i-12a=i-6(2a-i)$. In particular the value is $O(B)$ in
absolute value, using $0\le a\le i\le B$. There are $O(1+B/L)$
possible $m$. For fixed $m$ the time lies within $6w+32$ of
$mD$. At each such time (1) permits only a bounded number of
odd counts, and each has a bounded number of corrections. This
proves (3), including when $L$ exceeds $w$.

### 1.1. Three corrections and a deterministic obstruction for two

For the exact floor, even $c\in\{0,1,2\}$ suffices with a
slightly stricter interval condition. Take $L\ge256$,
$D=\lfloor L/8\rfloor$, replace (1) by
$$
                 mD-16\le 7i-13a\le mD+7
$$
and require $2r-L\le L/26$. For the approximate forecast use
$0\le c\le7$. In the proof take
$$
                 F_i=7i-13u_i+10\log_2(1+Z_i).
$$
An odd step decreases it since $(3/2)^{10}<2^6$.
An even step changes it by
$-3+10\log_2(1+1/(1+Z_i))$, which is negative for $Z_i\ge4$
since $(6/5)^{10}<2^3$. At an upward crossing we thus have
$Z_{i+1}<2$ and $10\log_2(1+Z_{i+1})<16$.
From a reached state $Z_s\le7$ the gain over $L$ steps is at
least $(L-13(2r-L))/2-30\ge L/4-30\ge D$. This proves the
same guarantee and (3). One explicit choice in §3 below is
$L=2048\lceil\log_2(N+2)\rceil$, since the sign tail in this
case is bounded by $\exp(-L/1352)$.

For the exact floor, a cap of 1 cannot give this deterministic
guarantee, even with the entire list of pairs and on actual
convergent paths satisfying the two prescribed clocks. Start
with two odd bits and continue with alternating odd, even bits.
At time 2 the correction is $5/4$. An odd-even pair sends
$Z$ to $3Z/4+1/4$, so it remains strictly above 1 forever on
this continuation, including the intermediate odd update.
The discrepancy of every interval in the prefix is at most 3
in absolute value.

Here is a realization at the required clocks. Take any sufficiently
large fixed $A$ and let $L=\lceil A\log(d+2)\rceil$, $p=L+2$.
Prescribe the first $p$ bits just described. By the parity
bijection they select a single class modulo $2^p$. Use the
construction of [LC §4](local-clocks.md) with binary cut $p$,
target 1 and clocks $2d,d$. Its proof with any cut of size
$O_A(\log d)$ applies verbatim. The selected word has positive
count by LC (14)
with $h=u_p$ and a central total, as in LC (20)–(21). Its
discrepancy bound after the cut is
$C(\sqrt{l\log(d+2)}+\log(d+2))$ on intervals of length $l$,
with $C$ independent of $A$ by LC (13) and the fixed inverse
letter. Take $A$ large enough that the bound for $l\le L$ plus
3 is at most $L/26$ for large $d$. Then the whole path meets
the interval condition, including across the cut, and the band
may be taken unrestricted. But the first $p$ inputs already
force $L$ consecutive intermediate times with $Z_i>1$.
JT (3) proves failure. This is a deterministic obstruction,
without any assertion on the frequency of these examples.

### 1.2. A direct formula with one value per pair

There is a more economical version of both lists, also applicable
to §2 below. It needs **no loop over corrections** and no extra
jump length once $L$ is sufficiently large. Write
$$
 G(i,a)=Ri-Sa,\qquad F_i=G(i,u_i)+U\log_2(1+Z_i).
$$
The triples $(R,S,U)$ above are $(7,12,8)$ and $(7,13,10)$.
Both have $0<R<U$, and every upward crossing is on an even
step. Write $C$ for the lower width of the strip, respectively
32 or 16, so $mD-C\le G(i,a)\le mD+R$. Require $D>C+R$,
making $m$ unique at every retained pair. Keep just the positive
integer, if any, given by
$$
 \widehat y(i,a)=
 \left\lceil x3^a2^{-i}+2^{(mD-G(i,a))/U}-1\right\rceil .
 \tag{4a}
$$
At $(0,0)$ this gives $x$. Use the same links and the same band
as before, with equality to this single candidate as the test for
a represented state. The pair list is independent of the input
bits and the candidate is computed directly from those bits.

To verify (4a), suppose $F_{i-1}<mD\le F_i$, and put
$P=x3^{u_i}2^{-i}$ and $V=2^{(mD-G(i,u_i))/U}$.
The step is even, so $G(i-1,u_{i-1})=G(i,u_i)-R$
and $Z_{i-1}=2Z_i$. The two crossing inequalities give
$$
          V-1\le Z_i<2^{R/U-1}V-\tfrac12<V-\tfrac12 .
          \tag{4b}
$$
The integer $y_i=P+Z_i$ belongs to an interval of length less
than $1/2$ whose lower endpoint is $P+V-1$. This proves (4a)
at every crossing. It also permits **both** $P,V$ to be replaced
by dyadic lower approximations with total error less than $1/2$.
Indeed the new lower endpoint remains at most $y_i$ and its
distance to $y_i$ remains strictly less than 1.

An earlier link could end at a correct prediction without a
crossing. This is harmless. At any reached pair the ceiling in
(4a), also with the lower approximations, gives
$Z_i<V\le 2^{C/U}$. Thus $U\log_2(1+Z_i)\le C+U$.
Using $C+U$ in the gain estimate still gives an upward
crossing within $L$ steps. In §1 this uses $L/2-40\ge D$
for $L\ge160$, and in §1.1 uses $L/4-26\ge D$ for $L\ge256$.
Alternatively one can discard candidates outside the original
correction cap, since every genuine crossing satisfies that cap.
In particular the obstruction in §1.1 concerned a correction
bounded above by 1, while a single candidate here can use a
correction of 2.

For integer implementation, the exponent numerator $mD-G$ lies
in the fixed finite set $[-R,C]\cap\mathbb Z$. A table of
$\lfloor16V\rfloor$ uses only comparisons of integer powers after
raising to $U$ and clearing denominators. Take $\lfloor16P\rfloor$
as well. The resulting ceiling with denominator 16 is exact
at the crossings. For the shared low-bit forecasts of
[parallel recovery, §3](carry-graph.md), initialize the
forecast tree with $x2^{w+6}$ for integer $w$, using its floored
multiplications by $(3/4)^k$. At leaf $a$ this gives $P_a$ with
$0\le x2^{w+6}(3/4)^a-P_a<4$ by the geometric series for the
rounding errors. Then $P_a/2^{i-2a+w+6}$ approximates $P$ from
below within $1/16$, since the exponent is at least 6.
Rounding it down to a multiple of $1/16$ still leaves the
combined error with $V$ below $3/16$. Use the four fractional
bits and the low integer bits and high flag of that construction,
allowing a fixed number of extra low bits depending on the
strip constants to accommodate the bounded correction.
The tree may retain six additional bits.
Thus no transcendental computation is required.

**Integer test and formal statement.** For $(R,S,U)=(7,12,8)$
put $p=\lfloor16\cdot3^a x/2^i\rfloor$. Besides the band, the
following tests characterize a listed integer $y$ using the
two exact truncations just described. Require integers $e,q$
such that
$$
 \begin{gathered}
 25\le e\le64,\qquad D\mid e+7i-32-12a,\\
 0\le q\le256,\qquad q^8\le2^e<(q+1)^8,\qquad
 16y<p+q\le16(y+1).
 \end{gathered}
 \tag{4c}
$$
Indeed $e=32+mD-G$, $q=\lfloor16V\rfloor$ and
$(16V)^8=2^e$. The strict inequality on the left of the
last test implements the ceiling, also for an integral argument.

In the namespace $\texttt{ConjectureLab.Collatz.Balanced.Sparse}$,
$\texttt{integer_iff}$ proves (4c) and $\texttt{listed_unique}$
proves uniqueness at a pair. $\texttt{Links.sound}$ certifies
first arrival in both maps on every successful chain. For
$40\le D$, $4D\le L$ and the band and interval conditions
through the first visit, $\texttt{links_iff}$ proves equivalence
with first arrival at the specified clocks.
$\texttt{forecast_iff_links}$ specializes to the forecast of
[the original test](balanced-clock.md). In these proofs a link
has no earlier available state and no earlier hit of 1. Allowing
an unused entry for zero makes no difference on positive orbits.
These are theorems about the graph relation. They do not formalize
the Boolean circuits or asymptotic distribution of starts.

## 2. Moving the leading jump constant to its optimum

Let $q=\log_3 2$. For **every** fixed $1/2<\beta<q$ the same
conclusion holds, with constants depending on $\beta$, when
(2) is replaced by $r\le\beta L$. Here and below such statements
are for sufficiently large $L$. Choose positive integers $R,S,U$
with
$$
 R<U,\qquad S>R+U\log_2(3/2),\qquad R/S>\beta.
 \tag{5}
$$
These choices exist by rational approximation, since letting
$R/U$ approach 1 from below and $S/U$ approach $\log_2 3$
from above makes $R/S$ approach $q$.

Replace $F_i$ by $Ri-Su_i+U\log_2(1+Z_i)$. An odd step
strictly decreases it. On an even step its increase is at most
$R$, and positivity requires
$$
       U\log_2(1+1/(1+Z_i))>U-R .
$$
This forces $Z_i$ below a constant. Choose an integer cap $H$
large enough that the new state is representable for both forecasts
at every upward crossing. Let $C$ be an integer at least
$U\log_2(1+H)$, and use
$$
 D=\lfloor(R-S\beta)L/2\rfloor,\qquad
                mD-C\le Ri-Sa\le mD+R .
 \tag{6}
$$
One may choose rational $\beta$ when integer list generation is
desired. From any reached state the $L$-step gain is at least
$(R-S\beta)L-C\ge D$ for large $L$. The count follows in the
same way, since $Ri-Sa=(R-S/2)i-(S/2)(2a-i)$ and $R-S/2>0$.
The one-value rule (4a) applies as well. Its gain estimate uses
$(R-S\beta)L-C-U\ge D$ for sufficiently large $L$.
This proves the assertion.

## 3. Two populations and the probability of success

Take one of the following uniform distributions, with the specified
scale $N$ and horizon $B$.

* The full common-clock layer $\mathcal D_d(b)$ of JT, for any
  fixed $0<b\le1/4$. Here $N=d$, $B=2d$. The first visit is at
  those $2d$ shortcuts with $d$ odd inputs.
* All convergent $n$-bit integers $\mathcal C_n$ of JT §8.
  Here $N=n$, $B=5n$. No odd count or terminal time is given
  to the test.

Fix $\epsilon>0$, take $I=q\log(2q)+(1-q)\log(2(1-q))$,
and use
$$
 L\ge(1+\epsilon)\frac{\log N}{I},\qquad
                  w=K\sqrt B,\qquad K\ge1.
 \tag{7}
$$
For a suitable fixed rational $\beta$ in §2, the probability of
failure has limsup at most $C e^{-cK^2}$. Here and in the lower
bounds the constants may depend on the fixed population parameters.
The number of states for $L\le N$ is
$O_\epsilon((1+K)N^{3/2}/L)$.
On the first population the probability of success for fixed $K$
and $L=o(\sqrt N)$ converges to
$$
               \Pr(\sup_{t\in[0,1]}|\mathbb B(t)|\le K),
 \tag{8}
$$
where $\mathbb B$ is a standard Brownian bridge.
On the second population the corresponding limit is
$$
         \Pr\left(\sup_{t\in[0,1]}|\mathbb W(t)|
                   \le K\sqrt{5\lambda/2}\right),\qquad
                           \lambda=2-\log_2 3 ,
 \tag{8a}
$$
where $\mathbb W$ is standard Brownian motion. This second
limit uses [Exact dates, paths and local times](minimum-local-time.md)
(6) in addition to JT.

To prove these claims, choose $\beta$ such that
$I_\beta=\beta\log(2\beta)+(1-\beta)\log(2(1-\beta))>
I/(1+\epsilon)$. For $L=O(\log N)$ the needed interval condition
holds with probability tending to one by JT (21). If
$L/\log N\to\infty$, the discrepancy estimates
[FCL (3)](full-clock-law.md) and JT (20) give the same conclusion
since $L\gg\sqrt{L\log(eB/L)}$ with ratio tending to infinity
when $L\le B$. These two cases suffice by subsequences, with
$L>B$ automatic. The probability of leaving the band has limsup
$O(e^{-cK^2})$ by the same two bounds, and exceeding the second
horizon has probability $o(1)$ by JT (18). For (8), success puts
the path in the band at every visited state and within $L$ of
the band at every intermediate time. The other inclusion up to
$o(1)$ follows from the deterministic guarantee. Apply FCL (2)
and continuity of the bridge maximum as in JT §7.
For (8a) apply the same two inclusions up to the actual first
visit. Its shortcut time $s$ satisfies $s/n\to2/\lambda$ in
probability by JT (18). Thus $w/\sqrt s\to K\sqrt{5\lambda/2}$
and $L/\sqrt s\to0$. The motion limit on the convergent octave
gives (8a) since its absolute maximum has no atoms by the
reflection principle applied to each sign.

For an entirely explicit rule use §1 and
$L=512\lceil\log_2(N+2)\rceil$. The fair-bit cost for an
interval with $2r-L>L/12$ is at most $\exp(-L/288)$ by the
sign tail, or use $I_{13/24}\ge 1/288$ in JT (21).
The same probability conclusions hold. In either construction one
can take $K\to\infty$ arbitrarily slowly for success with probability
tending to one. Thus arbitrarily high fixed confidence uses
$O_K(N^{3/2}/\log N)$ states at a logarithmic jump.

For a fixed cap, reducing the leading coefficient in (7) below
$1/I$ makes the success probability tend to zero, even with all
the pairs. Indeed enlarge the cap to at least the absolute constant
in JT (1) if needed and use the exact floor list there. Every
visited intermediate state for a forecast from below with cap
$H$ has $Z_i\le H$, so the enlarged exact floor list has no
larger gaps along the path. JT (1) applies on both populations.
This proves optimality of the leading coefficient in this sense.
The argument does not identify a second-order term for the sparse
list.

## 4. A lower bound for every common list of pairs

Suppose the allowed pairs $(i,a)$ are fixed for a population
at scale $N$, independently of the particular input bits.
We require only that a successful path visits such pairs with
the **actual** time and odd count, with gaps at most $L$ between
time zero, visited pairs and the terminal visit. The path may be
chosen arbitrarily as a function of the input, as may the
correction rules. No uniformity or computational restriction
on the allowed pairs is needed.

There are constants $c_0,c_1,C_1>0$ such that, for $1\le L\le c_0 N$,
the following hold.

1. Any positive lower bound on the success probability requires
   $\gg N^{3/2}/L$ pairs, with constant depending on that bound.
2. For each fixed $A\ge1$, using at most $A N^{3/2}/L$ pairs
   forces a failure probability with liminf at least
   $c_1\exp(-C_1 A^2)$. In particular for success probability
   tending to one the ratio of the list size to $N^{3/2}/L$
   must tend to infinity.

The estimates are for a list of permitted pairs. They do not
lower-bound the size of arbitrary circuits or of lists depending
on the input.

### 4.1. Probability of an early parity word

For both populations there is an absolute $c_2>0$ such that
for $p\le c_2N$ each parity word of length $p$ has probability
at most $C2^{-p}$. For fixed $M\ge1$, a word with $u$ odd inputs
and $|2u-p|\le M\sqrt N$ has probability at least
$$
                   c e^{-C M^2}2^{-p}
                   \tag{9}
$$
for all sufficiently large $N$ depending on $M$. Constants $c,C$
are independent of $M$.

For the upper bounds use FCL (12) and (1) on the first population,
or fair initial bits and JT (18) on the second. For the lower
bounds write $x=a+2^p z$ in the unique class of that parity word,
$0\le a<2^p$. Let $v=T^p a$. Then
$$
 T^p x=v+3^u z,\qquad
              0\le Z_p=v-3^u2^{-p}a\le (3/2)^p.
 \tag{10}
$$
We use [LC (4)](local-clocks.md) at target 1 with a class
modulo $3^u$. The allowed odd modulus is exponential in the
remaining odd count by [Mixed moduli (12), (13)](mixed-moduli.md).
Thus one can fix $c_2$ small enough for all the uses below.
The exponential range can be chosen independently of each fixed
central-window parameter $M$. Indeed only the density error after
division by the central mass acquires an $M$-dependent constant.

On the first population put $X=(4/3)^d$, $d'=d-u$,
$t'=2d-p$ and $Y=X3^u2^{-p}$. Apply LC to count $y=T^p x$
with first-arrival clocks $d',t'$ and $y\equiv v\bmod3^u$.
Take the fixed initial inverse letter in LC large enough that
$y>(1-b/2)Y$. This only changes the positive constant, as in
FCL §5. Since $t'-2d'=2u-p$, LC yields at least
$$
                 c e^{-CM^2}\frac{Y}{3^u\sqrt d}
$$
such $y$, each below $Y$. Here the dependence on $M$ comes
from the explicit Gaussian in LC (4). Formula (10) gives the
integer $x=2^p3^{-u}(y-Z_p)$, which lies in $((1-b)X,X)$
since $(3/2)^p=o(Y)$ for small $c_2$. No earlier visit occurs
before $p$, because even $x2^{-p}$ exceeds 1. Divide by the full
count FCL (1) to obtain (9).

On the second population set $X=2^{n-1}$, $Y=X3^u2^{-p}$.
For $d'$ within $\sqrt n$ of $\log_{4/3}Y$, let
$t'=\lfloor\log_2(2Y3^{d'})\rfloor$,
$Y'=2^{t'}3^{-d'}$. As in JT §8.1, at least a fixed fraction of
these $d'$ have $Y'\ge4Y/3$, since if $Y'<4Y/3$ the next value
is $4Y'/3>4Y/3$. For each one, LC at clocks $d',t'$ supplies
$\gg Y/(3^u\sqrt n)$ possible $y\equiv v\bmod3^u$, all in
$(5Y/4,2Y)$. In this use $d'\asymp n$ and
$|t'-2d'|=O(\sqrt n)$ uniformly even without a restriction on $u$.
All corresponding $x$ given by (10) are in $[X,2X)$ and no
earlier visit is possible. Distinct $d'$ give disjoint choices.
Summing and dividing by $|\mathcal C_n|\le X$ gives a lower
bound $c2^{-p}$ for **every** such word.

### 4.2. Counting visits and a missed window

Use an interval of times inside $[c_2N/3,2c_2N/3]$ of length
comparable to $N$ and take $c_0>0$ sufficiently small.
The terminal time exceeds this range on both populations,
since an $n$-bit start needs at least $n-1$ shortcuts to reach 1.
Every successful path visits $\gg N/L$ pairs in that interval.
Each pair is visited with probability at most $C/\sqrt N$ by
§4.1 and the binomial maximum. The first lower bound follows
by summing expected visits.

Partition the interval into disjoint full windows of $L$ successive
times, omitting a possible remainder. If the whole list has at
most $A N^{3/2}/L$ pairs, some window $[i,i+L)$ contains at most
$C_3 A\sqrt N$ pairs. Fix the $L$ input bits starting at $i$.
Each listed pair in this window permits just one value of $u_i$,
because the count added since $i$ is now known. Hence at most
$C_3 A\sqrt N$ distinct values of $u_i$ can lead to a listed pair.

Under fair bits require that these $L$ bits have discrepancy at
most $2\sqrt N$ in absolute value. This has probability at least
$3/4$ by the variance bound. Independently consider the values
of $u_i$ with $|2u_i-i|\le(C_3 A+3)\sqrt N$. Even after removing
the permitted values at least $\sqrt N$ integers remain for large
$N$. Each has fair-bit probability at least
$c e^{-C A^2}/\sqrt N$ by Stirling's formula at fixed $A$ and
$i\asymp N$. Thus with probability $\gg e^{-C A^2}$ the
parities miss every pair in the window while having total
discrepancy at most $(C_3 A+5)\sqrt N$ up to $p=i+L$.
Apply (9) to this union of length-$p$ words. The resulting
probability is at least $c_1 e^{-C_1 A^2}$. Missing $L$ consecutive
intermediate times forces a gap greater than $L$. This proves
the second lower bound.

## 5. Consequences and limitations

At jump (7) the number of pairs needed for failure probability
at most a small **fixed** $\delta$ has order
$$
            \frac{N^{3/2}}{L}\sqrt{\log(1/\delta)}
$$
in the limit of large $N$, then small $\delta$. This follows by
choosing $K$ in §3 and using §4. The matching order is for the
specified list model. The estimate makes no claim uniform in
a tolerance shrinking with $N$.

For the explicit list a convenient integer choice is
$K=\lceil\log_2(\lceil\log_2(4N+4)\rceil)\rceil$ and
$w=K\lceil\sqrt B\rceil$. The success probability tends to one.
For $\mathcal C_n$ the graph takes the bits of $x$ alone and
computes the first-visit clocks or a failure symbol. For
$\mathcal D_d$ the value $d=\lceil\log_{4/3}x\rceil$ is obtained
as in [the original test](balanced-clock.md). The choice of
$L,w,D$ and membership of a pair in (1) are elementary integer
tests. Listing the retained rows, computing their short links in
parallel and doubling pointers still uses polynomial size and
polylogarithmic depth. The smaller number of rows does not by
itself give the same saving in gate count, because forecast
generation and table access have separate costs.

The argument uses the existing variable-length links and the
two forecasts cited above. Its additional mechanism is (4),
which forces every upward crossing of a fixed level to occur at
a bounded correction. The upper and lower probability estimates
use JT, FCL, LC and the mixed-modulus proof linked above. For
the published first-passage input see
[T. Tao, Forum of Mathematics, Pi 10 (2022), e12](https://doi.org/10.1017/fmp.2022.8).
Failure of a certificate says nothing about escape or cycles.
No priority claim is made.
