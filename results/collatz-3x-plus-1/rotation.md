# One rotation for the nine ternary prefixes

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Use the [consecutive visits](itinerary.md) for the shortcut $T(2x)=x$, $T(2x+1)=3x+2$. A visit to $c$ at depth $a$ means $c\le x/3^a<c+1$. The nine leading ternary words are written in decimal.

Among the [18 transitions](transitions.md), mark four with a bit 1,

$$
189\to243,\quad 95\to243,\quad 95\to183,\quad 95\to207.
$$

The others have bit 0. Count only strings with every state from the first visit through the last at least 8192. A bit describes **one transition between visits**. It gives no parity prescription for the individual shortcut inputs.

For every integer $n\ge1$, exactly **$n+1$ binary words** of length $n$ occur at arbitrarily high visits. They are the increments of

$$
W_j=\lfloor j\alpha+r\rfloor,\quad 0\le j\le n,\quad 0\le r<1,\qquad
\alpha=\frac{\log(3^{12}/2^{19})}{\log(2^{27}/3^{17})}.
$$

Each can occur on an orbit reaching 1. A given orbit contains all these words over all lengths if and only if it escapes. For each fixed length, an escaping orbit would eventually have the following properties.

* In every $N$ consecutive visit positions the number of occurrences of each such word, counted by its starting position, differs from $N$ times its frequency by at most $4n$. The frequency is given below.
* Each such word starts in every window of $4n(46n)^{15}$ consecutive visit positions. For $n\le2^{2043}$ it suffices to use any integer $N$ with $N^2\ge(4n)^2(46n)^3$. For example, $125\,000\,000$ positions suffice for all 101 words of length 100.
* There is also an estimate with a common starting time **for all lengths**. The elapsed number of shortcut steps over any $n$ successive transitions differs from $n\mu$ by less than $10.5$, where

$$
\mu=19+27\alpha=\frac{\log3}{27\log2-17\log3}\approx28.4873125.
$$

The first two assertions allow the beginning of the tail to depend on $n$ and the orbit. The bounds do not establish the existence or impossibility of such a tail.

## Gluing the intervals

Put $R=2^{27}/3^{17}$ and $Q=3^{12}/2^{19}$. Then $1<Q<R$. For a normalized value $u\in[c,c+1)$ use $Z=q_c u$ with the following data.

| $c$ | Reference position $i_c$ | $q_c$ |
| ---: | ---: | ---: |
| 243 | 4 | $1/243$ |
| 183 | 6 | $4/729$ |
| 207 | 9 | $32/6561$ |
| 351 | 13 | $512/177147$ |
| 891 | 18 | $16384/14348907$ |
| 669 | 20 | $65536/43046721$ |
| 335 | 21 | $131072/43046721$ |
| 189 | 25 | $2097152/387420489$ |
| 95 | 26 | $4194304/387420489$ |

The intervals $[q_c c,q_c(c+1))$ tile $[1,R)$ in the displayed order. For a row $(c,d,t,h)$ and its bit $b$ the table gives

$$
i_c+t=19+27b+i_d,\qquad
R^b q_d\frac{3^h}{2^t}=Q q_c.
\tag{1}
$$

In the [rational model](itinerary.md#counting-without-generating-paths), $u$ maps to $3^h u/2^t$. Thus the exchange in the $Z$ coordinate multiplies by $Q$, dividing by $R$ if the result reaches $R$. In logarithms to base $R$ this is rotation by $\alpha$. The angle is irrational. If $m\alpha=j$ for integers $m>0,j\ge0$, then $3^{12m+17j}=2^{19m+27j}$, impossible by parity.

[Table](../../ConjectureLab/CollatzReturnScales.lean) · [Conjugacy over the rationals](../../ConjectureLab/CollatzReturnCircle.lean) · [Angle](../../ConjectureLab/CollatzReturnAngle.lean)

## What changes on an integer trajectory

Start at a visit $x>0$ whose ordinary orbit misses 1. The [small descent and window tests](tally.md) ensure that all states stay at least 8192 and visits continue indefinitely. Write $x_j$ for the $j$-th visit starting with $x_0=x$, $t_j$ for the cumulative shortcut time, $s_j$ for the number of odd inputs before time $t_j$ and $W_j$ for the sum of the first $j$ bits. At each visit put $Z(x_j)=q_c x_j/3^a$ using its word and depth.

For true steps (1) picks up the positive factor

$$
G_j=\frac{2^{t_j}x_j}{3^{s_j}x}\ge1.
$$

Indeed on each transition the exponent in (1) is $h=s+a-a'$ with local odd count $s$ and initial and final depths $a,a'$. Multiplying and cancelling gives

$$
R^{W_j}Z(x_j)=Q^jZ(x)G_j,\qquad
i_{c_0}+t_j=19j+27W_j+i_{c_j}.
$$

Write $\phi(x)=\log_R Z(x)$ and $D_j=\log_R G_j$. Then

$$
W_j+\phi(x_j)=j\alpha+\phi(x)+D_j.
\tag{2}
$$

The [uniform gain estimate](../../ConjectureLab/CollatzPartnerRatio.lean) makes $D_j$ arbitrarily small on sufficiently late tails of an escaping orbit, **simultaneously** for all subsequent start times and all $j$. This uses the reciprocal sum bound for distinct states. For a fixed finite horizon the affine estimate alone gives small error at every sufficiently large start.

[Coordinates](../../ConjectureLab/CollatzReturnLocation.lean) · [One transition](../../ConjectureLab/CollatzReturnLift.lean) · [Cumulative identity](../../ConjectureLab/CollatzReturnClock.lean) · [Error bounds](../../ConjectureLab/CollatzReturnDrift.lean)

## Timing criterion

Set $d(x)=27\phi(x)-i_c$ at a visit with word $c$. Exact rational comparisons

$$
R^{10i_c}\le R^{91}(q_c c)^{270},\qquad
(q_c(c+1))^{270}\le R^{11+10i_c}
$$

give $-9.1\le d(x)\le1.1$. Thus

$$
t_j=j\mu+d(x)-d(x_j)+27D_j.
$$

Taking $D_j<1/90$ proves the stated uniform timing bound on an escaping tail. Conversely, from a visit missing 1, even an upper bound $t_j\le j\mu+C$ with fixed $C$ along an unbounded subsequence forces escape. It bounds $G_j$ on that subsequence. The nondecreasing [adjusted height](../../ConjectureLab/CollatzEscape.lean) at those times is at most $2xG_j$. Since $t_j\ge j$, this bounds the adjusted height at all times, excluding repetition.

[Position bounds](../../ConjectureLab/CollatzReturnBounds.lean) · [Criterion](../../ConjectureLab/CollatzReturnTest.lean)

## Which binary words occur?

In the rational model $D_j=0$ in (2), which gives the prefix counts in the opening formula. Define

$$
u_j=\lceil j\alpha\rceil,\qquad b_j=u_j-j\alpha,\qquad 0\le j\le n.
$$

These $n+1$ thresholds are distinct, with $b_0=0$. Each is attained in the rational model because $R^{b_j}=R^{u_j}/Q^j$ is rational. The identity

$$
\lfloor j\alpha+r\rfloor+1-u_j=\mathbf1_{b_j\le r}
$$

shows that the profile of prefix sums is constant from one threshold inclusive to the next exclusive, with 1 as the final right endpoint. The profiles at different thresholds differ, and taking differences recovers the bits.

Each rational list is realized by integer visits above any prescribed floor, in any starting progression, before reaching any prescribed positive target prime to three. Conversely every visit $x\ge2^{20}3^{48n+13}$ gives a valid list of $n+1$ visits from the catalogue, so its first $n$ bits have one of these profiles. These transfers use [the integer interval argument](itinerary.md#passing-between-the-model-and-integers). For the escape criterion, the forward implication uses `escape_iff_lists`. Its witness satisfies `Begins`, so the whole string stays at least 8192. For the converse even the weaker test in `escape_iff_patterns` suffices. That test only checks the initial visit and the formal profile computed by iterating the jump, which can also stop below 8192. A repeated orbit has a bounded number of starting states and hence a bounded number of profiles at each length, whereas $n+1$ grows without bound.

[Prefix counts](../../ConjectureLab/CollatzReturnModel.lean) · [Rational thresholds](../../ConjectureLab/CollatzReturnBorders.lean) · [Cardinality](../../ConjectureLab/CollatzReturnBinary.lean) · [Realization](../../ConjectureLab/CollatzReturnProfiles.lean) · [Detection](../../ConjectureLab/CollatzReturnDetection.lean)

## Frequencies and waiting times

Fix $n$. On an escaping orbit choose a sufficiently late tail so that every successive length-$n$ profile is admissible and $|W_N-N\alpha|\le2$ for every $N$ at every visit on this tail. These two properties define the condition called `Stable` in Lean. The second property follows from (2) with $D_N<1$.

Let $W_j(k)$ count ones in the $j$ bits starting at visit $k$. Exchanging two finite sums gives

$$
\sum_{k=0}^{N-1}W_j(k)=\sum_{a=0}^{j-1}W_N(a).
$$

Hence the left side differs from $Nj\alpha$ by at most $2j$. For consecutive thresholds $b_i<b_j$, the difference of the two indicators at $i,j$ selects exactly the profile of $b_i$. Its frequency is $\rho=b_j-b_i$, with count error at most $2i+2j\le4n$. At the final interval the second indicator is zero, so $\rho=1-b_i$ with error at most $2i$.

Each such length $\rho$ for $n>0$ has the form $|m\alpha-k|$ with $1\le m\le n$ and $0\le k\le n$. Write $p=19m+27k$ and $u=12m+17k$. Then

$$
\rho\log R=|p\log2-u\log3|,\qquad 0<p\le46n.
$$

Since $16\log R<1$, the [two-logarithm bounds](approximations.md) yield

$$
1<(46n)^{15}\rho,\qquad
1<(46n)^3\rho^2\quad\text{if }n\le2^{2043}.
$$

Either window bound in the opening section therefore guarantees $N\rho>4n$. This proves occurrence, including when the window starts at an arbitrary visit on the specified tail. These bounds concern the transition bits only. Counting them gives no estimate on how many individual inputs are odd within a transition.

[Sum exchange](../../ConjectureLab/CollatzReturnAverages.lean) · [Threshold indicators](../../ConjectureLab/CollatzReturnSlices.lean) · [Discrepancy](../../ConjectureLab/CollatzReturnFrequency.lean) · [Spacing](../../ConjectureLab/CollatzReturnSpacing.lean) · [Widths](../../ConjectureLab/CollatzReturnWidths.lean) · [Polynomial windows](../../ConjectureLab/CollatzReturnWindows.lean)
