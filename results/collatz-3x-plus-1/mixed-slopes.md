# Mixed moments and sums of inverse slopes

13 December 2026 · [Lean audit](Audit.lean) · [Reproduction](choices.md#reproduction)

Write $C_i(y)$ for the shortest time to reach $y$ under the shortcut map $T$ from any positive start with exactly $i$ odd inputs. At targets prime to three put

$$
 A_i(y)=3^i/2^{C_i(y)},\qquad
 H_n(y)=\sum_{i=0}^n A_i(y),\qquad H(y)=\lim_{n\to\infty}H_n(y).
$$

The empty path gives $A_0=1$. The [full series](inverse-mass.md) is finite at every such target. Extend these functions by zero at multiples of three. Use one full period $U_j=\{0\le y<3^j:3\nmid y\}$ and write $E_j f=3^{-j}\sum_{y\in U_j}f(y)$ for $j\ge1$. From the [individual moments](slope-moments.md), $\mu_i=E_i A_i$ decays exponentially and $S_i=E_i A_i^2$ decreases to $L\ge7/8000$ for $i\ge1$.

There is a finite constant $\kappa\ge7/3200$ such that

$$
 \frac{1}{mn}\sum_{b\le y<b+m} H_n(y)^2\longrightarrow\kappa
 \quad(n\to\infty)
 \tag{1}
$$

uniformly over integers $b\ge0$ and $m\ge3^n$. For every $a<\kappa$, all sufficiently large integers $m$ and all $b\ge0$ satisfy

$$
 \sum_{b\le y<b+m} H(y)^2>a\,m\lfloor\log_3 m\rfloor .
 \tag{2}
$$

In particular the mean square of the full series tends to infinity uniformly in the location of the interval. The proof gives only a lower bound for the full series. It leaves open the size of its tail, decay of $H(y)/(y+1)$, and the Collatz conjecture.

## Two depths at one target

For $i\ge1$ and $d\ge0$ define $P(i,d)=E_{i+d}(A_i A_{i+d})$. Then $P(i,0)=S_i$, and for $d>0$,

$$
 S_i\mu_d\le P(i,d)\le23(99/100)^{2d}.
 \tag{3}
$$

For the lower bound choose a shortest path to each $v\in U_i$, of length $c=C_i(v)$ and start $x$. Lifting the target to $v+3^i q$ lifts its start to $x+2^c q$. As $0\le q<3^d$ these starts run through all residues modulo $3^d$. At each start prime to three, prepend a shortest path with $d$ odd inputs. The product of the two slopes is a lower bound for $A_{i+d}$ at the lifted target. The other factor $A_i$ is unchanged by the lift. Averaging gives the left side of (3).

[Period averages](../../ConjectureLab/CollatzMixedPeriods.lean) · [Lifting a shortest path](../../ConjectureLab/CollatzMixedLower.lean)

For the upper bound, cut a shortest path to $y\in U_{d+i}$ after $d$ odd inputs. Call the intermediate value $z$ and the remaining time $t$. The prefix is shortest at $z$, since a cheaper prefix would shorten the whole path. The [digit split](../../ConjectureLab/CollatzArrival.lean) gives $z<3^d2^t$. Consequently

$$
 (t,x,r)=(t,z\bmod 2^t,z\bmod 3^d)
$$

determines $z$ by the Chinese remainder theorem and then determines $y$. Here $r\in U_d$, $x<2^t$ has $i$ odd inputs in $t$ steps, and $v=T^t(x)=y\bmod 3^i$. Set $w=3^i/2^t$ and $j=t-C_i(v)\ge0$. Then

$$
 A_{i+d}(y)=w A_d(r),\qquad A_i(y)=w\,2^j,\qquad
 \sqrt{A_i(y)}\,A_{i+d}(y)^{3/2}=w^2\sqrt{2^j}\, A_d(r)^{3/2}.
$$

We can sum this nonnegative expression over every allowed $t,x$ and every $r\in U_d$ independently. It suffices to take $t$ up to the [largest minimum time](frontier.md) at depth $i+d$.

[Cutting paths](../../ConjectureLab/CollatzMixedSuffix.lean) · [Encoding targets](../../ConjectureLab/CollatzMixedCodes.lean)

For fixed $t$ and $v$ group all the starts $x$ with this output and odd count $i$. Put $e=2^t v/3^i-x\ge0$. If $e\ge2^j$, bound $\sqrt{2^j}$ by $\sqrt e$. Otherwise there are at most $2^j$ such starts, since they are distinct integers in a half-open interval of length $2^j$. Their total contribution is at most $2^{3j/2}\le3^j$.

Give time $t$ weight $(3/4)3^i4^{-t}$. The [offset bound](slope-moments.md#bounding-the-loss-from-repeated-outputs) gives a total of at most 13 for the $\sqrt e$ terms. For each $v$ the terms $3^j$ starting at $t=C_i(v)$ give a geometric sum of $3\cdot3^i4^{-C_i(v)}$ after weighting. Summing over $v$ adds at most $3S_i\le3$. Replacing the time weight by $w^2/3^i$ multiplies the total by $4/3$, giving at most 22. Averaging the remaining factor over $r$ yields

$$
 E_{i+d}\big(\sqrt{A_i}\, A_{i+d}^{3/2}\big)
 \le 22 E_d(A_d^{3/2})\le22(24/25)^d .
$$

For $a,b,c>0$ split at $b=c^2a$ to get $cab\le c^3a^2+\sqrt a\, b^{3/2}$. Use $a=A_i$, $b=A_{i+d}$, $c=(99/100)^d$ and $(24/25)^d\le c^3$. This proves (3).

[Starts at one output](../../ConjectureLab/CollatzMixedFibers.lean) · [Time weights](../../ConjectureLab/CollatzMixedTime.lean) · [Fractional powers](../../ConjectureLab/CollatzMixedFraction.lean) · [Product estimate](../../ConjectureLab/CollatzMixedProducts.lean)

## A limit for every depth difference

For $1\le i\le j$ write $G_{i,j}=(A_i-A_j)^2$ and $D(i,j)=E_j G_{i,j}$. At $y$ prime to three, take the last step of a shortest path giving the larger of $A_{i+1}(y)$ and $A_{j+1}(y)$. Its predecessor can also be used for the other depth. The even predecessor has slope factor $1/2$, the odd one $3/2$. This gives

$$
 4G_{i+1,j+1}(y)\le G_{i+1,j+1}(2y)+9G_{i,j}(z),
 \qquad z=(2y-1)/3 ,
$$

with the last term taken as zero unless $z$ is a positive integer prime to three. Doubling permutes the residues in $U_{j+1}$. Valid $z$ reduce injectively into $U_j$, since $3z+1=2y$. Summing and dividing by $3^{j+1}$ gives $D(i+1,j+1)\le D(i,j)$.

As $i\to\infty$, $D(i,i+d)$ has a limit by monotonicity. Since $2P(i,d)=S_i+S_{i+d}-D(i,i+d)$, we get limits $c_d=\lim_i P(i,d)$. They satisfy $c_0=L$, $c_d\ge L\mu_d>0$ for $d>0$, and $\sum_d c_d<\infty$ by (3).

[Last step](../../ConjectureLab/CollatzMixedLast.lean) · [Contraction](../../ConjectureLab/CollatzMixedDistance.lean) · [Limits](../../ConjectureLab/CollatzMixedLimits.lean)

## From products to intervals

Let $V_n=E_{n+1}H_n^2$. For $n\ge1$ one can equivalently average over $3^n$ residues. We have $V_0=2/3$ and $V_1=149/48$ from the three values $0,7/4,5/2$ of $H_1$. The first moment $E_{n+1}H_n$ tends to $2/3+\sum_{i\ge1}\mu_i$. Expanding the square gives

$$
 V_{n+1}-V_n=S_{n+1}+2\mu_{n+1}
       +2\sum_{d=1}^n P(n+1-d,d)
 \longrightarrow \kappa=L+2\sum_{d\ge1}c_d .
$$

The geometric upper bound in (3) justifies passing to the limit in the sum. Cesàro averaging yields $V_n/n\to\kappa$. In particular $\kappa\ge L(1+2\mu_1)\ge7/3200$, using $\mu_1=3/4$.

[Partial sums](../../ConjectureLab/CollatzMixedPrefix.lean) · [Limit of increments](../../ConjectureLab/CollatzMixedDiagonal.lean) · [Linear growth](../../ConjectureLab/CollatzMixedGrowth.lean)

Each increment $H_j^2-H_{j-1}^2$ for $j\ge1$ is nonnegative and periodic with period $3^j$. Its mean $V_j-V_{j-1}$ is bounded independently of $j$. On an interval of length $m$, the error from replacing this increment by its mean is bounded by the mass of one period. Sum the resulting geometric bound and include $H_0^2$ to obtain a constant $K>0$ with

$$
 \left|\sum_{b\le y<b+m} H_n(y)^2-mV_n\right|\le K3^n
$$

for all nonnegative integers $n,b,m$. When $m\ge3^n$ and $n>0$ the normalized error is at most $K/n$, proving (1). Taking $n=\lfloor\log_3 m\rfloor$ and using $H_n\le H$ proves (2).

[Periods on intervals](../../ConjectureLab/CollatzMixedWindows.lean) · [Error bound](../../ConjectureLab/CollatzMixedError.lean) · [Uniform limit](../../ConjectureLab/CollatzMixedUniform.lean) · [Full series](../../ConjectureLab/CollatzMixedFull.lean)
