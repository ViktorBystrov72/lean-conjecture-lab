# A Fourier formula for the first Collatz time with no clock parameter

16 December 2026 · Research manuscript · [Terminal separation](terminal-density.md) · [Integer clocks](integer-clocks.md) · [First-visit rounding](residue.md)

For a positive integer $x$ let $D(x)$ be the first time at 1 under the ordinary rule $2v\mapsto v,\ 2v+1\mapsto 6v+4$. Set $D(x)=\infty$ if there is no visit. The shortcut map is $T(2v)=v,\ T(2v+1)=3v+2$. Write $u_j$ for the number of odd inputs in the first $j$ shortcuts.

We give a real number $A(x)$ from arithmetic sums and a fixed Fourier multiplier on the circle. For $x>2$ prime to three the result is
$$
 \boxed{\displaystyle
   A(x)=
   \begin{cases}
       (4D(x)^2-1)^{-1}, &D(x)<\infty,\\
       0,&D(x)=\infty .
   \end{cases}
   \qquad D(x)=\frac12\sqrt{1+\frac1{A(x)}} .}                 \tag{1}
$$
Use $1/0=+\infty$. The input contains neither of the two unknown counts. No iterate of the given start is needed in the definition of $A$. There are two limits, with a specified order. We have no bound on the precision needed to recognize a positive answer or distinguish zero. In particular (1) does not give a terminating algorithm for every input.

For $x=1,2$ the answers are 0 and 1. For $3\mid x$ write $x=2^l v$ with $v$ odd. Then $z=(3v+1)/2\ge5$ is prime to three and $D(x)=l+2+D(z)$. This uses one valuation and one affine expression. The skipped values all exceed 1.

**Status.** The main input is the mutual singularity theorem [TD (6)](terminal-density.md) and its consequence TD (1), together with the local law [IC (1)](integer-clocks.md) and [first-entry subtraction, AD (2)](all-dates.md). These are paper arguments in this project, without external review or formal verification. The strict rounding bound used below has a [Lean proof](../../ConjectureLab/CollatzResidueCeiling.lean). Neither a solution of the conjecture nor a claim of priority is intended.

## 1. Definition using finite sums

Use $b=6$ and $\theta=\log_6 2$. Work on $\mathbb R/\mathbb Z$ with Fourier convention $e^{-2\pi i m s}$. For $a=x$ and $a=4$ form the same table for each positive $r$. For every subset
$$
        0\le i_1<\cdots<i_r<2r
$$
form the two integers
$$
       w=\sum_{j=1}^r3^{r-j}2^{i_j},\qquad q=a4^r-w.
$$
Keep the term exactly when $q>0$ and $3^r\mid q$. The two real coordinates to use are $y=q/4^r$ at root $x$ and $y=q/4^{r+1}$ at root 4. For any integer frequency $m$ set
$$
 \begin{aligned}
   L_x(m)&=\lim_{r\to\infty}\frac{3^r}{\binom{2r}r}
       \sum_{\text{kept at }x}
       \frac{\exp(-2\pi i m\log_b y)}{\max(y,1/2)},\\
   L_*(m)&=\lim_{r\to\infty}\frac{3^r}{4\binom{2r}r}
       \sum_{\text{kept at }4}
       \frac{\exp(-2\pi i m\log_b y)}{\max(y,1/2)} .
 \end{aligned}                                                   \tag{2}
$$
The second table is independent of $x$. All sums count subsets with multiplicity. Only the subset size goes to infinity here. It has no relation to a guessed stopping time or odd count of $x$.

Put $g(t)=1-\frac\pi2|\sin\pi t|$ and
$$
 \begin{aligned}
       P_N(s)&=\sum_{|m|<N}
          (1-|m|/N)\big(L_x(m)-g(m\theta)L_*(m)\big)e^{2\pi i m s},\\
       A(x)&=\frac{L_x(0)+L_*(0)-
                    \lim_{N\to\infty}\int_0^1|P_N(s)|\,ds}
                    {2L_x(0)} .
 \end{aligned}                                                   \tag{3}
$$
Take (2) first at each fixed frequency. Equations (2)–(3) use addition, products, divisibility, elementary functions, a one-dimensional integral and limits. The number of subsets in the displayed implementation is exponential in $r$.

## 2. Why these coefficients exist

In the real coordinate $y=a-B$, let $M_a$ be the finite measure of all visits to $a$ in TD and $\nu=\nu_{\{1\},1}$ the measure of first arrivals. Dilation with its mass factor is denoted by
$$
               \mathcal S_c\eta=c(y\mapsto cy)_*\eta,\qquad c>0 .
$$
The affine identity for the parity positions in (2) reads $3^r z+w=4^r a$. Every retained term gives precisely one positive starting integer $z=q/3^r$ with those parity positions. Indeed a length-$2r$ word determines a unique binary residue class for its starting value, and divisibility of $3^rz+w$ by $4^r$ selects that class. Conversely every path with those counts occurs. See [the position criterion](positions.md).

Thus IC (1), including its interval version, gives weak convergence of the weighted table in coordinate $q/4^r$ to $M_a$. At root 4 we have
$$
                        \nu=\mathcal S_{1/4}M_4 .              \tag{4}
$$
In fact every path to 4 followed by two halvings first reaches 1, since neither 1 nor 2 can lead to 4. Conversely every first entrance of length at least two has this ending. Applying the interval version at $(2r+2,r)$ uses the factor $\binom{2r}r/\binom{2r+2}r\to1/4$. This also explains both factors of four in (2).

By [the strict residue bound](residue.md), every such first arrival has $1/2<z3^r/2^{2r+2}\le1$. Hence $\nu$ is supported on $[1/2,1]$. For the other table $M_x$ has no atoms, in particular none at 0, even if $x$ is periodic. The bounded integrands of (2) are continuous off 0. Their limits are the Fourier coefficients of
$$
 \mu_x=(\pi_b)_*\frac{M_x(dy)}{\max(y,1/2)},\qquad
 \lambda=(\pi_b)_*\frac{\nu(dy)}{y},\qquad
 \pi_b(y)=\log_b y\bmod1.                                      \tag{5}
$$
The value assigned to $\pi_b(0)$ is immaterial. The cutoff keeps the first measure finite even in the periodic case. IC gives $L_x(0)>0$ for $3\nmid x$.

## 3. Projecting to the ordinary clock

Let $R$ translate measures by $+\theta$. We use two facts about projecting the positive half-line. First, for measures with finite $dy/y$ weighting, dilation $\mathcal S_c$ becomes translation by $\log_b c$, since the factor $c$ cancels. Second, if $\eta$ is singular to $\mathcal S_{c b^l}\zeta$ for every $l\in\mathbb Z$, the projection of $\eta$ is singular to the translate of the projection of $\zeta$ by $\log_b c$. To see this, choose a common full set for $\eta$ null for every one of these dilations. Its projection is Borel by splitting into the half-open intervals $[b^k,b^{k+1})$. The full inverse image of the projected set is a countable union of scaled copies. This proves the assertion, also after multiplying the measures by positive densities.

The basic identity is
$$
           2^j 3^{-d}=2^{j+d}6^{-d} .                            \tag{6}
$$
The following alternatives hold for every integer $n$, including negative integers.

* If $D(x)=\infty$, then $\mu_x\perp R^n\lambda$ for all $n$.
* If $D=D(x)<\infty$, then $R^D\lambda=\mu_x+\eta$ with $\eta\perp\mu_x$, and $\mu_x\perp R^n\lambda$ for all $n\ne D$.

**Proof.** In the first case take $c=2^n6^l=2^{n+l}3^l$ for any integer $l$. If $n+l\ge0$, a failure of singularity of $M_x$ and $\mathcal S_c M_1$ would imply $T^{n+l}x=1$ by TD (1). If $n+l<0$, apply TD (1) with the targets exchanged and the reciprocal dilation. This would imply $T^{-n-l}1=x$, impossible for $x>2$. Use $\nu\le M_1$ and the projection fact. This argument includes nontrivial cycles and their basins.

For a first arrival at shortcut time $j$ with $d$ odd inputs set $t=2^j3^{-d}$. Take $E=\{1,x\}$. The point $x$ has no positive return to itself, and the orbit of 1 misses $x$. Splitting a path of first arrival at 1 according to whether it passes through $x$, AD (2) gives
$$
           M_x=\nu_{E,x},\qquad
           \nu=\nu_{E,1}+\mathcal S_{1/t}M_x.                   \tag{7}
$$
In particular $M_x$ is supported on $[t/2,t]$ and $t\ge x$ by the residue bound. The cutoff in (5) is inactive. By (6), projecting (7) with weight $1/y$ gives precisely the stated decomposition at $D=j+d$. For the remainder, TD (6) with the two different endpoints of $E$ gives singularity under every required lift. At any $n\ne D$, TD (6) with the singleton $\{1\}$ gives $R^n\lambda\perp R^D\lambda$, since $2^{n-D}6^l$ cannot be one for any integer $l$. This finishes the proof. $\square$

## 4. Converting a time to a scalar

The absolutely convergent Fourier series
$$
       g(t)=\sum_{n\in\mathbb Z\setminus\{0\}}
                      \frac{e^{-2\pi i n t}}{4n^2-1}            \tag{8}
$$
follows by integrating $\sin(\pi t)\cos(2\pi n t)$ on $[0,1]$. The constant coefficient of $g$ is zero. The strictly positive coefficients in (8) sum to $g(0)=1$. Consequently $g(m\theta)L_*(m)$ are the coefficients of the positive measure
$$
       V=\sum_{n\ne0}\frac{R^n\lambda}{4n^2-1},\qquad
       \|V\|=\|\lambda\|.
$$
Here and below $\|\cdot\|$ is total variation **mass**, so a positive measure has norm equal to its mass. By §3 either $V\perp\mu_x$ or
$$
              V=\frac{\mu_x}{4D^2-1}+\eta',\qquad \eta'\perp\mu_x .
$$
Since $D>0$ in the second case, the common mass of $\mu_x,V$ is exactly the coefficient in (1) times $\|\mu_x\|$. For positive finite measures this common mass equals $(\|\mu_x\|+\|V\|-\|\mu_x-V\|)/2$.

Finally $P_N$ is convolution of $\mu_x-V$ with the Fejér kernel of mass one. The integral of its absolute value is bounded above by $\|\mu_x-V\|$. Weak convergence against continuous tests of supremum norm at most one gives the opposite lower limit by duality. Thus (3) is exactly the normalized common mass. This proves (1). $\square$

## 5. Reading the other clocks and recognizing a cycle

For relatively prime nonnegative integers $p,q$, not both zero, replace the base and angle in (2)–(3) by
$$
   b=2^q3^p,\qquad \theta=\log_b(2^u3^{-v}),\qquad pu+qv=1
$$
with any integers $u,v$ satisfying the last equation. This angle is well defined modulo one. In place of (6) use
$$
  (j,d)=(pj+qd)(u,v)+(jv-du)(q,-p).
$$
Indeed the first coordinate on the right is $(pu+qv)j$, the second $(pu+qv)d$. Thus the same argument reads $pj+qd$. A positive answer with $pj+qd=0$ has to be handled separately since (8) omits zero. It occurs for the odd count on powers of two. Alternatively use $1+g$ in (3) with $2L_*(0)$ in the numerator to give the zero index the distinct weight 1. In particular, base 2 and angle $-\log_2 3$ read just $d$, and base 3 and angle $\log_3 2$ read just $j$.

Here is another use of (3) with $b=6$. For each $a$ prime to three including 1 and 2, replace both coefficient tables by $L_a$, the first table in (2) at root $a$. The new scalar is positive **exactly when $a$ itself is periodic**. Indeed a common component of $\mu_a$ and $R^n\mu_a$ for $n\ne0$ requires a nonsingular lift by $2^n6^l$ for some $l$. Applying TD (1) in the appropriate direction gives a positive-length return. A zero shortcut difference would require both exponents zero, impossible here. Conversely a return of ordinary length $n$ gives $M_a\le\mathcal S_{2^n6^{-d}}M_a$. Weighting by a strictly positive bounded density preserves absolute continuity. Projecting shows $\mu_a\ll R^n\mu_a$, so the common mass is positive.

For an exact test of **boundedness** let $\mathcal P$ be the set of roots with positive self-comparison, and form the finite measure
$$
                B=\sum_{a\in\mathcal P}2^{-a}\mu_a/\|\mu_a\|.
$$
Compare $\mu_x$ with the measure given by multiplier $1+g$ applied to $B$, using the common mass as in §4. It is positive exactly when the orbit of $x$ is bounded. A positive answer requires overlap with some $R^n\mu_a$, $a\in\mathcal P$. The lift argument gives a visit from $x$ to $a$ or from $a$ to $x$, either of which suffices. Conversely a bounded positive orbit reaches a cycle. Every positive cycle has an odd step and afterwards avoids multiples of three. Thus a cycle point appears in the sum and its visit gives the required overlap. This test also involves limits and no effective stopping threshold.

## 6. Why an irrational rotation is compatible with the dynamics

Work in base 3 with $R$ the rotation by $\log_3 2$. For units $a,b$ and $n\ge0$ the same proof gives
$$
   \mu_a\ll R^n\mu_b\quad\text{if }T^na=b,\qquad
   \mu_a\perp R^n\mu_b\quad\text{otherwise}.                      \tag{9}
$$
Indeed the lifts are $2^n3^l$ as $l$ ranges over all integers. Exactly one $l$ works in the first case. Here the measures use the first table with the new base. At $n=0$ they are mutually singular at different roots. Choose disjoint Borel sets $E_a$ of full $\mu_a$-mass simultaneously, using countability. Let $f$ take the value $a$ on $E_a$ and any fixed unit elsewhere. Then
$$
                   f(s-n\log_3 2)=T^n a
          \quad(n\ge0),\qquad \mu_a\text{-almost every }s.       \tag{10}
$$
For the finite measure $\sum_{3\nmid a}2^{-a}\mu_a/\|\mu_a\|$, the negative rotation is nonsingular. In fact its image is equivalent to the original measure. One direction is (9). For the other use
$$
       M_b=\mathcal S_{1/2} M_{2b}
         +{\bf1}_{b\equiv2\bmod3}\mathcal S_{3/2} M_{(2b-1)/3}.
$$
This follows by splitting the inverse rays by their first step, or by taking the two ratios of binomial coefficients in IC (1). A multiple of three has zero measure. Both terms rotate by the same angle in base 3, and the cutoffs in (5) always have positive weights.

These measures are singular with respect to arc length. For example the rotation translates of $\lambda$ in §3 are pairwise singular in base 6, and the same holds in base 3. A nonzero absolutely continuous part would have a positive-length support with infinitely many disjoint translates modulo null sets. For a general unit root apply this argument to the measure of first visits to that root, then use its countable lap decomposition TD (7). Projection and the positive weights preserve the resulting singularity. In particular, equidistribution of an irrational rotation for continuous tests gives no inference about visits to the sets $E_a$ in (10).

## 7. Finite comparison and the precision issue

Convolution with the Fejér kernel can only increase common mass. For the limiting coefficients in (2), every finite $N$ in (3) therefore gives an upper bound on $A(x)$. The minimum of the first $N$ bounds decreases to the answer. One can also use nested dyadic partitions and sum the minima of the two interval masses. This gives decreasing upper bounds by refinement and the same limit by the total variation formula. Finite inverse layers substituted for the limiting coefficients have an additional error with no sign guarantee.

For example the [block certificate](../../ConjectureLab/CollatzQuarterExample.lean) gives $j=920$ and $d=534$ for $x=11964567888947214024703$. The implied value of (3) is $1/(4\cdot1454^2-1)$. This is a consequence of the proved clock and the paper argument, without a numerical evaluation of the two limits. The distinction matters when comparing this expression to the [finite grid algorithm](quarter-grid.md). The latter decides a given horizon with exact integers, including a negative answer through that horizon.

## 8. A quantitative obstruction for the Fejér formula

Let $A_N$ use the exact limiting coefficients (2) but only the displayed $N$ in (3). Even an oracle for each coefficient would leave a substantial cost in this particular approximation.

**Proposition.** On every successful unit input $x>2$ of ordinary time $D$, let $a=1/(4D^2-1)$. Then for every $N\ge1$
$$
                 A_N(x)\ge a+\frac{1-a}{8N}.                    \tag{11}
$$
Consequently $A_N\le 2a$ requires $N\ge (4D^2-2)/8$. Getting the upper bound strictly below the value at $D-1$ requires
$$
               N>\frac{(4D^2-2)(4(D-1)^2-1)}{8(8D-4)} .
$$
These are lower bounds for the unmodified truncation in (3).

**Proof.** Write $K_N(s)=\sin^2(\pi Ns)/(N\sin^2(\pi s))$ with the continuous extension at integers. For any two translates,
$$
 \begin{aligned}
 \int_0^1\min(K_N(s-u),K_N(s-v))\,ds
 &\ge \frac1N\int_0^1\sin^2(\pi N(s-u))\sin^2(\pi N(s-v))\,ds\\
 &=\frac{2+\cos(2\pi N(u-v))}{8N}\ge\frac1{8N}.
 \end{aligned}
$$
The minimum is jointly concave, so averaging this lower bound against two probability measures preserves it. The excess over $a\|\mu_x\|$ in the smoothed common mass is the common mass after smoothing $(1-a)\mu_x$ and $V-a\mu_x$. Both are positive and the latter has at least as much mass as the former by §3. Normalize and apply the translate estimate. This proves (11).

**A stronger obstruction for many inputs at once.** With the [nonlinear Fourier bound](terminal-fourier.md) (1) for $\log_6 y$ and amplitude $1/y$ on the support of $\nu$, there is a fixed $N_0$ such that
$$
 \#\{x>2:3\nmid x,\ D(x)\le B,\ A_N(x)<1\}\le 4BN^2
                         \qquad(N\ge N_0).                     \tag{12}
$$
Indeed $|\widehat V(N)|\le|\widehat\lambda(N)|\to0$. Dropping the denominator $\sin^2(\pi s)$ in the kernel gives
$$
 K_N*V\ge \frac{\|\lambda\|-|\widehat V(N)|}{2N}
                    \ge \frac{\|\lambda\|}{4N}.
$$
On the other hand $K_N*\mu_x\le N\|\mu_x\|$. Whenever $\|\mu_x\|\le \|\lambda\|/(4N^2)$ the two densities are ordered everywhere, and $A_N(x)=1$.

At a fixed $D$, all corresponding $\mu_x$ are dominated by $R^D\lambda$ and are pairwise singular. For the latter claim use TD (1) at lifts $6^l$. If $l>0$ the required odd count would be negative, if $l<0$ interchange the roots, and $l=0$ requires equal roots. Thus their masses sum to at most $\|\lambda\|$. This proves (12). For a bounded set of smaller $N$ the same argument gives $O(B)$ with a different constant since $K_N*V$ is strictly positive everywhere by atomlessness and has a positive minimum.

In particular for $B=C\log X$ and $N=o(\sqrt{X/\log X})$ the displayed truncation is identically 1 on all but $o(X)$ of the successful units of time at most $B$ up to $X$. In binary input length this is an exponential resolution obstruction. It applies even when an exact clock is accessible by short block computations. It does not give a lower bound for arbitrary ways of processing Fourier data.
Two variants clarify the dependency here. [Terminal separation (1)](terminal-separation.md)
gives the first-entry singularities used above directly, via IC and
early meetings. With the additional argument in [Terminal dilations,
§6 (19)–(20)](terminal-dilations.md), the entire circle of **real**
angles has exactly one rotation of $\lambda$ with positive common
mass with $\mu_x$ in the arrival case, and none otherwise. The
unique angle is $D\log_6 2\bmod1$. Only integer powers of $R$ are
needed in what follows.

## 9. Precision in one coefficient and an alternative formula

In (5) the total mass $L_*(0)=\|\lambda\|$ equals
$(1-\tfrac12\log_2 3)\ln(2)\,p$ by [AD (20)](all-dates.md), where
$p$ is the natural density of starts that reach 1.
[Record information, Theorem 1](record-information.md) shows that
one approximation of this single number to absolute error $c/X$,
for a suitable absolute $c>0$, suffices to recover the entire table
of first times for $x\le X$, including infinite times. The argument
has no bound for the time spent enumerating successful entries.
Computing this coefficient to arbitrary absolute precision is itself
Turing equivalent to deciding the success set. The finite sums (2)
supply no effective rate for it.

An independent [analytic construction on any open arc](arc-clock.md)
gives $x2^{-D(x)}$ with an explicit absolute error and uses a single
limit. Its power series has an effective modulus. This is compatible
with the obstruction here because the value zero in that construction
cannot be recognized from a small positive error allowance alone.
