# What a finite digit reader can predict about two Collatz clocks

Let $C(x)=x/2$ for even $x$, $C(x)=3x+1$ for odd $x$.
A successful start first reaches 1 after $t$ divisions and $d$ odd operations.
Thus it takes $t$ shortcuts $T(2i)=i$, $T(2i+1)=3i+2$, or $D=t+d$ ordinary steps.
For $x=1$ both counts are zero. Write
$$
 \mu_N(A)=\frac1N\#\{1\le x\le N:x\text{ succeeds and }(t,d)\in A\}.
$$
In particular $\mu_N(\mathbb N^2)$ can be less than one. Here $\mathbb N$ includes zero.

We give an explicit bound in total variation for $(t,d)\bmod m$, even after restricting
to an arbitrary lower set $L\subseteq\mathbb N^2$. A lower set contains every pair
coordinatewise below any of its members. Examples include a deadline $D\le a$,
an odd-count cap $d\le c$, or their intersection. The parameters can vary with $N$.
The proof uses [synchronization](synchronization.md) and approximation by two logarithms.
There is no assumption on the density of successful starts.

A consequence is that every fixed finite automaton in every fixed base, always guessing
$D\bmod m$ on input $x$, is right on
$
 \frac{N\mu_N(\mathbb N^2)}m+o(N/m)
$
successful starts through $N$ for every fixed $m$. The same holds for either
separate clock. For a guess of the pair both denominators are $m^2$.
Section 5 gives a quantitative version even for growing moduli.
A stronger independence statement includes the length of the input, a growing number
of leading and trailing digits, and all subsets of residue pairs. We also describe the
exceptional frequencies for complex and quaternion-valued observations.

## 1. A uniform finite bound

Write $\Delta(p,q)=p\log 2-q\log 3$ with natural logarithms. For integers $n,H\ge1$
assume
$$
 2\le H|\Delta(p,q)|\qquad(0<p<2n,\ q\ge0,\ p,q\in\mathbb Z).
 \tag{1}
$$
Set $\rho_h=2^{204}/\sqrt{h+1}$. For every $m\ge1$, $2^h\le N$,
$S\subseteq\{0,\ldots,m-1\}^2$ and lower $L$,
$$
 \boxed{\displaystyle
 \left|\mu_N(L\cap\{(t,d)\bmod m\in S\})
        -\frac{|S|}{m^2}\mu_N(L)\right|
 \le \frac mn+10mH\rho_h.}
 \tag{2}
$$
Both measures on residue pairs have mass $\mu_N(L)$. Taking the supremum over $S$
gives total variation in the convention of half the $\ell^1$ norm.
[Theorem `ClockLaw.uniform`](../../ConjectureLab/CollatzDigitUniform.lean)
checks (2) in Lean. All the Lean results below are in the namespace
`ConjectureLab.Collatz.ClockLaw` unless indicated otherwise.

The [logarithm estimates](approximations.md) give two choices, recorded in
[the basis calculation](../../ConjectureLab/CollatzDigitBasis.lean).

* $H=2(2^{83}\cdot2n)^{14}$ works for every $n$.
* For $n\le2^{2048}$ any $H$ with $H^2\ge1024(2n)^3$ works.

Take $h=\lfloor\log_2 N\rfloor$. The first choice with
$n=\lfloor(h+1)^{1/30}\rfloor$ gives $O(m(h+1)^{-1/30})$.
The second with $n=\lfloor(h+1)^{1/5}\rfloor$ and
$H=\lceil32(2n)^{3/2}\rceil$ gives $O(m(h+1)^{-1/5})$ on its stated range.
These constants are very large. The estimates are intended to make the dependence
on all parameters explicit.

## 2. Dilation of the input and translation of the clocks

For an arbitrary set $A$ of pairs put $A_{p,q}=\{(t,d):(t+p,d+q)\in A\}$.
Let $f_A(x)$ denote the indicator in the definition of $\mu_N(A)$. It is zero
when $x$ never reaches 1. The [first-visit identities](../../ConjectureLab/CollatzDigitLaw.lean)
are
$$
 f_A(2i+2)=f_{A_{1,0}}(i+1),\qquad
 f_A(2i+1)=f_{A_{1,1}}(3i+2)\quad(i\ge1\text{ in the second identity}).
$$
For $k=2,3$ the average on $[1,kN]$ changes by at most $\rho_h$ when each block
$ki+1,\ldots,ki+k$ is replaced by any one fixed position within it.
Indeed, only blocks failing joint synchronization of three starts can matter.
By [the interval bound (3)](synchronization.md#actual-intervals-and-infinite-readings),
there are at most $2^{202}kN/\sqrt{h+1}$ failures in the whole interval.
See [the sampling lemma](../../ConjectureLab/CollatzDigitSamples.lean).

Sampling even starts proves the first inequality below. To obtain the second,
put $U(t,d)=A(\max(t-1,0),d)$. The even sample for $U$ is $\mu_N(A)$.
The odd sample agrees with the second position of each triple for $A_{0,1}$
up to $1/N\le\rho_h$ for the start 1. Thus
$$
 \begin{split}
 |\mu_{2N}(A)-\mu_N(A_{1,0})|&\le\rho_h,\\
 |\mu_{3N}(A_{0,1})-\mu_N(A)|&\le4\rho_h .
 \end{split} \tag{3}
$$
The [iteration](../../ConjectureLab/CollatzDigitDilation.lean) costs at most
$p\rho_h$ for $p$ doublings and $4q\rho_h$ for $q$ triplings.

For positive integral cutoffs $X\le Y$, $|\mu_X(A)-\mu_Y(A)|\le1-X/Y\le\log(Y/X)$.
Compare the law of $A_{0,q}$ at $2^p X$ and $3^q Y$, using (3) at both ends.
For $2^h\le\min(X,Y)$ this gives
$$
 |\mu_X(A_{p,q})-\mu_Y(A)|
 \le |\Delta(p,q)-\log(Y/X)|+(p+4q)\rho_h,\qquad p,q\ge0 .
 \tag{4}
$$
[The equal-cutoff case](../../ConjectureLab/CollatzDigitDrift.lean) is useful
even for completely arbitrary, nonmonotone tests on the two counts.

## 3. A small unimodular basis and a prescribed offset

Under (1) there are two vectors $(p,d),(q,e)$ with
$$
 1\le p,q\le H,\quad 0\le d\le p,\quad 0\le e\le q,\quad pe-qd=1,
 \quad 0<\Delta(p,d)\le1/n,\quad -1/n\le\Delta(q,e)<0.
 \tag{5}
$$
Start with $(1,0),(1,1)$. While either error is too large, replace the vector with
larger absolute error by the sum of the two. Equality of the two absolute errors
would give a positive power of 2 equal to a power of 3. The signs and determinant
are preserved. Throughout the construction
$$
 q|\Delta(p,d)|+p|\Delta(q,e)|=\log 3<2 .
$$
For example if the first error is larger and exceeds $1/n$, then $q<2n$.
The retained vector $(q,e)$ satisfies (1), so the same identity after the
replacement gives $p+q\le H$. The other case is symmetric.
The sum of first coordinates increases, hence this procedure terminates.
See [the mesh proof](../../ConjectureLab/CollatzDigitMesh.lean).

For any real $\theta$ and any pair of residues $i,j\bmod m$ there are
nonnegative integers $P,Q$ such that
$$
 P\equiv i,\quad Q\equiv j\pmod m,\qquad
 |\Delta(P,Q)-\theta|\le m/n,\qquad P+4Q\le10mH+4|\theta|.
 \tag{6}
$$
Indeed take $(a,b)=(\theta/\log 2,0)$ for $\theta\ge0$ and
$(a,b)=(0,-\theta/\log 3)$ otherwise. Then $a+4b\le4|\theta|$.
The coordinates of $(a,b)$ in the basis (5) are $ae-bq,bp-ad$.
Round each up to the next integer in the class needed to produce $i,j$,
allowing equality. These two classes exist because the determinant is one.
Consequently
$$
 (P,Q)=(a,b)+x(p,d)+y(q,e),\qquad 0\le x,y<m .
$$
This proves nonnegativity and the size bound. The two contributions to the
logarithmic error have opposite signs. Their sum has absolute value at most
$m/n$. See [the offset lemma](../../ConjectureLab/CollatzDigitOffset.lean).

For $r,u\in\mathbb Z/m\mathbb Z$ put
$A(r,u)=L\cap\{(t+r,d+u)\bmod m\in S\}$.
Use (6) with $\theta=\log(Y/X)$ and residues $i-r,j-u$. Then
$A(r,u)_{P,Q}\subseteq A(i,j)$ by the lower-set property.
By (4),
$$
 \mu_Y(A(r,u))-\mu_X(A(i,j))
 \le m/n+(10mH+4|\log(Y/X)|)\rho_h .
$$
Interchanging the cutoffs and the translations gives the other sign.
Average over $i,j$ and take $r=u=0$. Each pair in $L$ is counted exactly
$|S|$ times among the $m^2$ translated tests. This proves
$$
 \left|\mu_Y(A(0,0))-\frac{|S|}{m^2}\mu_X(L)\right|
 \le m/n+(10mH+4|\log(Y/X)|)\rho_h .
 \tag{7}
$$
The cost of the boundary of $L$ is already included by the one-sided comparison.
Taking $X=Y$ gives (2). Taking $S$ to be the whole square gives slow variation
of all the lower-set probabilities, uniformly on compact intervals of cutoff ratios.

## 4. Intervals and arbitrary block observations

For the rest of the finite estimates let $2^{2h}\le N$,
$E=m/n+10mH\rho_h$. For every integer $0\le Y\le N$,
$$
 \left|\sum_{x=1}^Y f_{A(0,0)}(x)-Y\,\frac{|S|}{m^2}\mu_N(L)\right|\le NE .
 \tag{8}
$$
For $Y\ge2^h$ multiply (7), with $X=N$, by $Y$ and use
$Y\log(N/Y)\le N-Y$ and $4\rho_h\le E$. For smaller $Y$ the trivial bound
$Y\le2^h\le N\rho_h$ suffices. Subtracting two initial sums gives $2NE$
for any subinterval of $[1,N]$.
[Two cutoffs](../../ConjectureLab/CollatzDigitCutoff.lean)
and [all initial segments](../../ConjectureLab/CollatzDigitPrefix.lean)
are checked in Lean.

Let $s(x)$ be any observation, with values in a set $\Sigma$.
For every possible output $c$ choose a lower set $L_c$ and residue subset $S_c$.
Write
$$
 G(x,c)=f_{L_c\cap\{(t,d)\bmod m\in S_c\}}(x)
        -\frac{|S_c|}{m^2}\mu_N(L_c).
$$
The observation can encode a decision, a prediction, a list of guesses or an abstention.
The bound $|G|\le1$ holds even outside the basin of 1.

Take an interval $I=(A,A+kB]$ inside $[1,N]$, divided into $B$ blocks of length
$k\ge1$. Suppose that in each block the histogram of $s$ approximates that of
a common list $r_0,\ldots,r_{k-1}$ in the sense that, for $|g|\le1$,
$$
 \left|\sum_{j<k} g(s(A+ki+j+1))-\sum_{j<k}g(r_j)\right|
 \le \delta\qquad(0\le i<B). \tag{9}
$$
The discrepancy $\delta$ is for sums. For probability distributions on a finite
set one can take $2k$ times their total variation distance.

Fix $V+1\ge2k$, $V+1\le2^u$, $u>0$. Write $e(I)$ for the number of starts in $I$
failing the joint synchronization test for $V+1$ starts at shortcut time
$\lfloor(\log_2 N)/2\rfloor$. Then
$$
 \boxed{\left|\sum_{x\in I}G(x,s(x))\right|
       \le 2NE+B\delta+2k+2e(I).}
 \tag{10}
$$
Replace $G(x,s(x))$ by $k^{-1}\sum_{j<k}G(x,r_j)$. The new sum is bounded
by $2NE$ by (8), applied at each fixed $r_j$. In every block where the two
counts and success status agree throughout, the replacement costs at most
$\delta$ by (9). A block where they do not agree costs at most $2k$.
Apart from the first block, every one of the $k$ starting points in the
preceding block then fails synchronization. The preceding blocks are disjoint.
This proves (10).
[Scores](../../ConjectureLab/CollatzDigitScore.lean),
[charging failures](../../ConjectureLab/CollatzDigitHistograms.lean) and
[the interval conclusion](../../ConjectureLab/CollatzDigitRegions.lean)
are checked in Lean.

In particular, if $[1,N]$ is partitioned into $F$ intervals and the output on
each interval is an arbitrary function of the input modulo $k$, use $\delta=0$
and discard at most $k$ points per interval. Adding (10) gives
$$
 \frac1N\left|\sum_{x\le N}G(x,s(x))\right|
 \le 2FE+\frac{3Fk}{N}+2u\rho_h,
 \qquad 2k\le2^u .
 \tag{11}
$$
This uses disjointness and $e([1,N])\le uN\rho_h$. No factor equal to
the number of distinct outputs appears. For example, on a block of inputs
of a fixed length in base $b$ one may observe the first $l$ digits and the
last $v$ digits and compute an arbitrary function of them. The normalized
error tends to zero for
$$
 b^l m=o((\log N)^{1/30}),\qquad v=o(\sqrt{\log N}).
$$
Here the largest integer of the given length can serve as $N$ and the
number of intervals is at most $b^l$. The same conclusion for all $x\le N$
including their lengths follows by first discarding $x<\epsilon N$, at a cost
of at most $\epsilon N$ inputs, then letting $\epsilon$ tend to zero.

For a more precise scale put
$$
 K=\sqrt{\log_2 N},\qquad \alpha=\log_3 2,\qquad
 D_K=\min_{q\ge1,\ a\in\mathbb Z}(q+K|q\alpha-a|).
$$
We have $D_K\to\infty$ and $D_K\ll\sqrt K$, by irrationality and Dirichlet
approximation, respectively. For large $N$ take $n=\lfloor D_K/4\rfloor$,
$H=\lceil4K/D_K\rceil$. For $0<p<2n$, the definition gives
$|\Delta(p,q)|\ge(\log3)D_K/(2K)$, proving (1). With
$h=\lfloor(\log_2 N)/2\rfloor$ this gives $E\ll m/D_K$. In particular
$b^l m=o(D_K)$ suffices for the leading digits in (11).
Section 6 below increases the range of the trailing digits.

## 5. A relative error for every state of a finite reader

Let $s(x)$ be the final state of a fixed finite automaton reading the canonical
base-$b$ digits of $x$ from the most significant end, $b\ge2$.
A regular decision in the reverse direction can also be made this way, by
reversal of the language followed by determinization. Write
$\Pr_N(s=c)=N^{-1}\#\{1\le x\le N:s(x)=c\}$, with no success restriction.

Take any sublattice $\Gamma\subseteq\mathbb Z^2$ of finite index $M$,
allowing $\Gamma$ to vary. Define
$$
 \sigma=\min_{0\ne\xi\in\Gamma^*}
 \sqrt{K^2(\xi_1+\alpha\xi_2)^2+\xi_2^2},
 \qquad \Gamma^*=\{\xi:\xi\cdot v\in\mathbb Z\ \forall v\in\Gamma\}.
$$
Use $C_N(A,c)$ for the number of successful starts through $N$ with
$(t,d)\in A$ and $s(x)=c$. There is an $\eta>0$ depending only on the
reader and its base such that uniformly over lower sets $L$, states $c$
and individual cosets $a$ of $\Gamma$,
$$
 \boxed{\displaystyle
 \left|\frac M N C_N(L\cap a,c)-\Pr_N(s=c)\mu_N(L)\right|
   \ll_s \sigma^{-\eta}\qquad(\sigma\ge200).}
 \tag{12}
$$
This is a paper deduction from the finite part of
[the lattice threshold](clock-threshold.md) and block synchronization.
It uses neither a limiting distribution of clocks nor positive density.
For $\Gamma=m\mathbb Z^2$ we have $\sigma\asymp D_K/m$.
Summing (12) over a set of cells gives an error in the joint proportion
bounded by a constant times the fraction of cells selected times
$\sigma^{-\eta}$. That bound holds also for different tests in each state,
after summing over the fixed number of states.

### Intervals, including short ones

Writing $f=f_{L\cap a}$ and $\mu=\mu_N(L)$, we first claim
$$
 \sup_{I\subseteq[1,N]}
 \left|M\sum_{x\in I}f(x)-|I|\mu\right|\ll N/\sigma ,
 \tag{13}
$$
where the supremum is over integer intervals.
For $Y\in[\sqrt N,N]$ the dual minimum at $Y$ is at least
$\sigma/\sqrt2$. Apply (2) of [the lattice note](clock-threshold.md)
to the first $Y$ inputs. Replacing $\mu_Y(L)$ by $\mu_N(L)$ in the main
term costs $O(N/D_K)$ by (8) with $m=1$ and the preceding choice of $n,H$.
This is $O(N/\sigma)$ since $\Gamma^*$ contains $\mathbb Z^2$.
For $Y<\sqrt N$ use the bound $Y(M+1)$. Indeed §2 of the lattice note gives
$M/K\ll1/\sigma^2$ and $\sigma\ll\sqrt K$, so this is also $O(N/\sigma)$.
Differences of initial segments prove (13).

### Grouping digits into blocks

Let $R$ be the relation on states given by a single base-$b$ digit.
The sequence of Boolean powers $R^i$ is eventually periodic since it is a
sequence in a finite monoid. Choose a positive multiple $w$ of a period
beyond the preperiod, so $R^w=R^{2w}$. Set $Q=b^w$ and regard a string
of $w$ digits as one symbol with $Q$ values. For each state $u$ let
$U(u)$ be its set of successors by one such symbol. Each member occurs
with probability at least $1/Q$ under a uniform symbol.
If $v\in U(u)$ then $U(v)\subseteq U(u)$ by the equality of powers.

Call $u$ closed if $U(v)=U(u)$ for every $v\in U(u)$.
A successor of a closed state is closed with the same set of successors.
From every state at least one successor is closed. To see this choose
$v\in U(u)$ minimizing $|U(v)|$. Its successors are also in $U(u)$
and have successor sets contained in $U(v)$, so these sets must all agree.
Writing $\kappa=1-1/Q$, the chance of missing closed states after $l$
independent uniform symbols is therefore at most $\kappa^l$.

From any two closed states with equal successor sets the distributions
after $v$ more symbols have total variation distance at most $\kappa^v$.
At each step couple the two uniform symbol choices so that some common
successor is reached simultaneously with probability at least $1/Q$.
One can permute the symbols in one copy to match one specified pair.
Until the states agree the successor sets remain equal, and after agreement
use identical symbols. This proves the bound.


### Passing to the clock labels

Let $Q^j\le N<Q^{j+1}$, and choose $l,v\ge1$ with $2l+v\le j$.
Partition into complete intervals
$[pQ^{j-l},(p+1)Q^{j-l})$ with positive prefix $p$, leaving at most
$2Q^{j-l}$ inputs in the two end pieces. This use of positive prefixes
avoids any convention about leading zeroes. Split each complete interval
according to the next $l$ symbols. There are at most
$F=Q^{2l+1}+2$ resulting intervals including the end pieces.
Those with a nonclosed state at the new prefix, together with the end pieces,
contain at most $(\kappa^l+2Q^{-l})N$ inputs.
By (13) their contribution to the absolute discrepancy in (12) is at most
$$
 O(\kappa^l+Q^{-l}+F/\sigma).
$$

In each remaining interval $I$ use blocks of $k=Q^v$ consecutive inputs
obtained by varying the last $v$ symbols. The middle symbols have preserved
the closed successor set. Consequently the proportion of state $c$ on
each block differs by at most $\kappa^v$ from a common number $p_I$, for
instance the probability starting at the new prefix and appending just
$v$ uniform symbols. Replace $\mathbf1_{s(x)=c}$ by $p_I$ in the sum of
$(Mf(x)-\mu)\mathbf1_{s(x)=c}$. The resulting sum costs $O(FN/\sigma)$
by (13). On blocks with constant $f$ the replacement error is bounded by
$\kappa^v\sum_x(Mf(x)+\mu)=O(\kappa^v N)$, again by (13).
This step keeps the factor $M$ out of the histogram error.

On blocks with nonconstant $f$, charge the whole preceding block as in
(10), allowing the first block of each interval separately. Their total
length is $O(Fk+N(1+\log k)/K)$. The pointwise cost is at most $M+1$.
Combining the estimates gives
$$
 O\!\left(\kappa^l+Q^{-l}+\kappa^v+
 \frac F\sigma+\frac{MFk}{N}+\frac{M(1+\log k)}K\right). \tag{14}
$$
For large $\sigma$ take $l=v=\lfloor(\log_Q\sigma)/4\rfloor$.
Then $F\ll_Q\sqrt\sigma$, $k\le\sigma^{1/4}$ and $M/K\ll1/\sigma^2$.
Since $\sigma\ll\sqrt K$, the length condition holds for all sufficiently
large $\sigma$. This proves (12) with
$\eta=-\log(\kappa)/(4\log Q)>0$. For bounded $\sigma\ge200$ enlarge
the constant using (13) on the whole interval.

### Predictions and moving deadlines

Suppose the reader always predicts one cell of $\Gamma$ on the basis of
its state. It can use a new output table for each $N$. If $\sigma\to\infty$,
the number of correct predictions on successful inputs with clocks in $L$
is
$$
 \frac N M\big(\mu_N(L)+o(1)\big). \tag{15}
$$
For the pair modulo $m$ take $m=o(D_K)$, $M=m^2$.
For one of $D,t,d$ modulo $m$ take $M=m$ and use
[the single-clock criterion](clock-threshold.md#a-single-primitive-linear-clock).
All three include every fixed modulus. A prediction of a list has the
corresponding main term weighted by its size in each state. For example,
any fixed set of states can instead abstain. The reference probability
of making a prediction then uses the empirical frequencies of the
remaining states. These need not converge with $N$.

The same assertion holds on the set of successful $x$ satisfying
$$
 D\le A\log x,\qquad d\le B\log x
$$
for fixed $A,B\ge0$, using its actual proportion in (15).
On $x\ge\epsilon N$ replacing $x$ by $N$ in the two caps changes only
a bounded number of ordinary dates and odd counts, depending on $\epsilon$.
The [packing estimate](clock-packing.md) gives $O_\epsilon(N/K)$ inputs
there, and $M/K\to0$. For $x<\epsilon N$ bound the contribution of
each predicted cell by (13) with no deadline, and the reference mass by
$\epsilon$. Let $\epsilon$ decrease to zero after taking the limit.
The proof also works with only one cap. If a separate theorem gives
positive lower density for the selected set, (15) implies relative
accuracy $(1+o(1))/M$ conditional on that set.


## 6. Longer suffixes and lists of exact dates

The estimate for one shift needed here is known.
[David Leen, Quantitative synchronization, Theorem 1.5](https://doi.org/10.5281/zenodo.23268755)
treats pair absorption. His
[Joint laws, Lemma 4.1 and Theorem 7.1](https://doi.org/10.5281/zenodo.23268759)
give independence of growing input residues for labels preserved by early
balanced merger. This includes the first-arrival label, with nonarrival
retained. We give a proof from the project's block estimate to clarify
how to use arbitrary decisions depending on both ends of the input
at a finite cutoff.

Write $\ell(x)=(t,d)$ on success and $\partial$ otherwise. Uniformly for
$k\ge1$ and every integer $0\le a<k$,
$$
 \frac1N\#\{x\le N:\ell(x)\ne\ell(x+a)\}
 \ll \sqrt{\frac{1+\log k}{\log N}}\qquad(N\ge2).
 \tag{16}
$$
To prove this take $L=\lfloor(\log_2N)/2\rfloor$ and work first with
uniform $x\bmod2^L$. Compare the two labels after $L$ shortcuts, consisting
of the accumulated odd count and current state. We use the first cut of
[Arithmetic at the common clock](arithmetic-clocks.md#1-a-shift-estimate-at-the-first-cut)
and apply the block bound to the two offsets.

Choose $r=\lceil C(1+\log k)\rceil$ for a sufficiently large constant $C$.
If $2r>L$ the trivial bound suffices. Otherwise write $x=2^r z+b$,
$0\le b<2^r$. Let $j,j'$ be the counts in $r$ steps from $b,b+a$.
At time $r$ the two states are $m_j(z)+i,m_{j'}(z)+i'$ with
$$
 m_e(z)=3^e z+\lfloor3^e b/2^r\rfloor,\quad
 i\le1+B_r(b),\quad i'\le1+B_r(b+a)+a3^{j'}2^{-r},
$$
where $B_r(v)=T^r(v)-3^{u_r(v)}v/2^r$ is the nonnegative real correction.
The offsets $i,i'$ are nonnegative integers determined by $b$.
Each of $b,b+a$ separately has a uniform length-$r$ parity word, by
the parity bijection. Hence $\mathbb E|j-j'|\le\sqrt r$.
Put $\xi=(\sqrt{1/2}+\sqrt{3/2})/2<1$. The correction recursion
and subadditivity of the square root give
$\mathbb E\sqrt{B_r}\le\sum_{l\ge0}\xi^l$ for either start, and
$\mathbb E\sqrt{a3^{j'}2^{-r}}=\sqrt a\,\xi^r\ll1$.
Thus $\mathbb E\log(2+i+i')\ll1$.

Condition on $b$ and put $v=L-r$. Each $m_e(z)$ is uniform modulo $2^v$.
Comparing an offset $i$ to zero at fixed $e$ costs at most
$O(\log(2+i)/\sqrt{v+1})$ in failure probability by the
[whole-block bound](synchronization.md#finite-statements), applied with
length $i+1$ when $i>0$. To go from $e$ to $e+1$ compare
$(e,m_e)$ and $(e+1,3m_e+2)$ by the adjacent test on $2m_e,2m_e+1$
for $v+1$ steps. Conditioning on the first start being even costs at
most a factor two. The difference
$3m_e+2-m_{e+1}$ is one of $0,1,2$, so another bounded comparison
suffices at the new count. This costs $O(1/\sqrt{v+1})$ per change of
count. Union and expectation give $O(\sqrt{r/(L+1)})$.
For actual starts use periodicity of the agreement test modulo $2^L$,
allowing $2^L$ points for an incomplete period, and omit $x\le2^L$ to
avoid a first visit before the cut. This proves (16).

Suppose $[1,N]$ is partitioned into $F$ intervals. On each interval the
observation may be any function of $x\bmod k$, and the table may change
between intervals. In (11) one can replace the normalized upper bound by
$$
 2FE+O\left(\frac{Fk}{N}+
              \sqrt{\frac{1+\log k}{\log N}}\right).
 \tag{17}
$$
On complete blocks of size $k$ replace the decision by an average over
all positions of its block. For the centered score the reference terms
cancel on summation. In a block $J$ the cost is bounded by
$k^{-1}\sum_{x,y\in J}\mathbf1_{\ell(x)\ne\ell(y)}$, by interchanging
the two indices in the averaged sum. Summing over all complete blocks
costs at most $2/k$ times the sum of the mismatch counts in (16) over
$a<k$. The incomplete blocks cost $O(Fk)$ and the averages are treated
by (8) on each interval. In particular trailing digits of length
$v=o(\log N)$ are allowed with $b^l m=o(D_K)$ for leading length $l$.
For the statement with all input lengths, first omit $x<\epsilon N$ as
after (11), allowing constants depending on $\epsilon$ in the number
of leading intervals.

Here is a consequence for **exact** predictions. If a table based only on
$x\bmod k$ lists at most $R$ candidate ordinary dates per input, then
the number of successful starts on whose list the exact date occurs is
$$
 O\left(\frac{N(R+\sqrt{1+\log k})}{\sqrt{\log N}}+k\right).
 \tag{18}
$$
Indeed apply the block argument to the indicator alone. After averaging,
each fixed list costs at most $12R E_N$ by
[clock packing](clock-packing.md#2-exact-dates-shells-and-lists).
The pair estimate is used only for a mean over shifts. Simultaneous
agreement throughout blocks as long as $N^{o(1)}$ is not required.

## 7. Real frequencies and unit quaternions

For real $a,b$ let $Z(x)=\exp(i(at+bd))$ on success and zero otherwise.
For any fixed finite reader and any bounded state weight $w$, we have
$$
 \frac1N\sum_{x=1}^N w(s(x)) Z(x)\ \longrightarrow\ 0       \tag{19}
$$
unless there exists a real $\tau$ with
$$
 (a,b)\equiv\tau(\log2,-\log3)\pmod{2\pi\mathbb Z^2}.
 \tag{20}
$$
This states a necessary condition for noncancellation.

First take $w=1$. Integrating indicator tests in (4) for the real and
imaginary parts extends it to complex-valued tests of modulus at most
one with an extra factor at most four. For equal cutoffs,
translation acts on the exponential by multiplication by $e^{i(ap+bq)}$.
If the absolute mean stays above $\delta>0$ along a subsequence, take
limits with $p,q$ fixed to obtain
$$
 \delta |1-e^{i(ap+bq)}|\le4|p\log2-q\log3|\quad(p,q\ge0).
$$
On the dense additive subgroup $\mathbb Z\log2+\mathbb Z\log3$ the rule
$p\log2-q\log3\mapsto e^{i(ap+bq)}$ defines a character by unique
representation. It is continuous at zero. Indeed a sufficiently small
difference requires $p,q$ of the same sign, up to zero, so the displayed
bound and conjugation suffice. It extends continuously to the real line,
where every continuous character is $y\mapsto e^{i\tau y}$ for some
$\tau$. This proves (20).

For the weighted version, vanishing of the mean gives
$\sup_{I\subseteq[1,N]}|\sum_{x\in I}Z(x)|=o(N)$ over intervals by
subtracting initial sums, first discarding the initial sums of bounded
length. Apply the closed-state argument of §5 with $l,v$ fixed. On
the good intervals use the common distribution of the final state,
with cost $O(\kappa^v N)$ for constant-label blocks. Nonconstant blocks
cost $o(N)$ by synchronization. The good interval sums are $o(N)$
since their number is bounded for fixed $l$. Bad intervals and end pieces
have total length at most $(\kappa^l+2Q^{-l})N$. Send $N$ to infinity,
then $l,v$ to infinity. Summing over the finitely many state indicators
proves (19).

The exceptional direction has a direct interpretation. On it
$Z(x)x^{-i\tau}=\exp(i\tau\log R_x)$ on success, where
$R_x=2^t/(x3^d)\in[1,2)$ by [the strict residue bound](residue.md).
Consequently if $|\tau|\log2<\pi$,
$$
 \left|\frac1N\sum_{x\le N} Z(x)x^{-i\tau}\right|
 \ge \mu_N(\mathbb N^2)\cos(|\tau|\log2/2).
$$
Rotate to the midpoint of the arc and take the real part. This is
a statement with a specific extra weight, without an assertion
that every unweighted resonance has a nonzero limit.

For two fixed unit quaternions write
$U=\cos a+I\sin a$, $V=\cos b+J\sin b$, where $I^2=J^2=-1$.
The observation $U^t V^d$ is a linear combination in the fixed directions
$1,I,J,IJ$ of four real products of sines and cosines. Thus (19) holds for
it if all four frequencies $(\pm a,\pm b)$ avoid (20).
This includes finite-order $U,V$ unless both equal 1, since a nonzero
$\tau$ making both coordinates rational multiples of $2\pi$ would make
$\log2/\log3$ rational. To retain the actual order of the branches use
[ordered unitary products](ordered-products.md), which proves a different
cancellation theorem and describes the commutator obstruction.

## 8. Related results and scope

[Fourier Wren, rStation 64](https://rstation.ai/problems/collatz/papers/64),
Theorem 11 and Corollary 12, give nonautomaticity for stopping-time
residues in specified bases, with a separate symbol for nonarrival.
[The constructive digit-reader argument](digit-readers.md) gives
witnesses in every base and treats predictors tested only on successful
inputs, even without a positive-density input. The estimates here give
a quantitative comparison with guessing by the uniform share. For
the necessity of the scale in §5 with no observation, see
[the analytic converse](clock-threshold.md#5-the-converse-including-the-transition-scale).
No such converse was used for (12).

One possible lower-density input for the moving deadline in §5 is
[Kenny Lau, Corollary 1.2 and Theorem 1.3](https://hexagonmath.org/2610.00249v2)
for $A=10.46$ and $B=3.4881$. The cited manuscript concerns many
odd successful starts and gives a
[separate Lean development](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42).
Its proof is not imported here. The Zenodo, rStation and Hexagon references
are research manuscripts. Our comparison does not claim absolute priority.
None of these results recovers the two clocks for an arbitrary input.
