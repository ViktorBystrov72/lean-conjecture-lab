# Counting consecutive starts in a Collatz fibre

Let $T$ be the shortcut map and let $u_k(x)$ count its odd inputs
through $k$ steps. For nonnegative integers define

$$
 P_L(k,d,y)=\#\{x\ge0:\ (T^k(x+i),u_k(x+i))=(y,d)
                              \text{ for }0\le i\le L\}.
$$

This counts left endpoints. Overlap is allowed. For target 4 every
start is positive and the ordinary first visit to 1 is at
$D=k+2+d$. Equivalently, the left endpoint has first-visit clock
$(k+2,d)$ and every member of the interval has the same ordinary
first-visit time. See [meetings and clocks](coalescence.md).

Fix the width $L+1$. Let $p=p_L$ be the least common odd count at a
meeting and $m=m_L$ the [number of minimal prefixes](coalescence.md#computing-the-minimum-odd-count).
Both are finite and computable, and $m>0$. Write $A(k,d,y)=P_0(k,d,y)$.

* If $d<p$ then $P_L=0$ at every time.
* At $d=p$ the count is periodic after a finite cut. The
  [offset equations](coalescence.md#a-formula-valid-even-before-the-cut)
  also cover shorter times.
* For $d=p+r$ with $r>0$ and $3\nmid y$, the count on each time
  residue modulo $J=2\cdot3^{d-1}$ is eventually a polynomial of
  degree **exactly $r$** in the number of turns. Its top coefficient
  in the binomial basis is $mJ^{r-1}$. In particular, at $d=p+1$
  one turn adds exactly $m$ windows.
* For any fixed integer $q\ge1$, uniformly in $3\nmid y$ and
  $1\le r\le k^{1-1/q}$,

$$
 \frac{2\cdot3^{p+r-1}P_L(k,p+r,y)}{\binom{k}{r}}
       =m+O_L(r/k).
$$

For neighbours $L=1$, $p=m=1$. Among sources with $d\ge2$ odd
inputs, the proportion whose next neighbour also belongs to the
fibre is asymptotic to $d/(k-d+1)$, uniformly for
$d\le k^{1-1/q}$ and unit targets. This is a statement about
counts at a specified time and weight. It gives no bound on the
time at which an arbitrary start will visit 1.

## A finite formula for every later time

Choose $h$ so that every prefix in $S=S(L,h,d)$ has already met.
The [deadline](coalescence.md#a-deadline-for-meeting) $H_d$ always
works. For $a\in S$ put $s_a=u_h(a)$ and $z_a=T^h a$. In this report
$s_a$ denotes a count, while the meeting times in the other report
are lengths. Write $C_n(z;k,r,y)$ for the number of members of the
[ordinary fibre](census.md) $(k,r,y)$ congruent to $z\bmod3^n$.
Then

$$
 P_L(h+k,d,y)=\sum_{a\in S} C_{s_a}(z_a;k,d-s_a,y).                 \tag{1}
$$

Indeed, $x=2^h b+a$ maps to $3^{s_a}b+z_a$ in $h$ steps.
Since $0\le z_a<3^{s_a}$, every eligible intermediate value gives
exactly one such $b$. Meeting guarantees the same remaining path
for all neighbours. Conversely no member of the window can have
exceeded its total odd count at time $h$.

[Lean formula](../../ConjectureLab/CollatzCoalescenceCount.lean) ·
[Affine classes](../../ConjectureLab/CollatzQueryPrefix.lean)

For $d\ge p$ set $J=2\cdot3^{\max(0,d-1)}$. For each $0\le b<d-p$
form the nonnegative integer

$$
 B_b=\sum_{\substack{a\in S\\ s_a+b<d}}
    C_{s_a+b}(0;J,d-s_a-b,y).
$$

The exact increment at every $k\ge0$ is

$$
 P_L(h+k+J,d,y)-P_L(h+k,d,y)=
       \sum_{b=0}^{d-p-1}B_b\binom{k}{b}.                       \tag{2}
$$

To see this, in each summand of (1) the difference
$3^{s_a}C_{s_a}-A$ is periodic with period $J$. Apply the
[full-period formula](census.md) for $A$. In the coefficient of
$\binom{k}{b}$ all $3^{s_a+b}$ source classes over the period
have equal counts, giving exactly the displayed cell.
For $r=d-p>0$ the index $b=r-1$ selects only the seeds of weight $p$.
These are precisely $S(L,h,p)$, because $S(L,h,d)$ is settled.
For a unit target the one-odd cell over a whole period has size one.
Thus $B_{r-1}=m$.

[Cell increment](../../ConjectureLab/CollatzCoalescenceStride.lean) ·
[Window increment and top coefficient](../../ConjectureLab/CollatzCoalescencePolynomial.lean)

Write $k=v+JQ$, $0\le v<J$. Start at $P_L(h+v,d,y)$, given by
(1), and add

$$
 \sum_{b<r} B_b\sum_{i=0}^b \binom Q{i+1} U_i(b),\qquad
 U_0(b)=\binom vb,\qquad
 U_{i+1}(b)=\sum_{a<b}U_i(a)\binom J{b-a}.
$$

This sums (2) over $Q$ turns using the binomial theorem.
The diagonal $U_b(b)=J^b$ gives the claimed coefficient.
All recurrence data used here have time at most $J$ after the cut.
The time argument $k$ can have arbitrarily many digits.

[Extrapolation and degree](../../ConjectureLab/CollatzCoalescenceNewton.lean)

## Why the leading term remains uniform

Use a cut $g$ for the minimum $p$, so $S(L,g,p)$ has $m$ members.
For $k\ge g$, $r>0$ the following integer bound holds for every $y$,

$$
 \left|3^p P_L(k,p+r,y)-m A(k,r,y)\right|
 \le E\,A(k,r-1,y),\quad
 E=m(3^p+g)+3^p(L+1)\binom g{p+1}.                              \tag{3}
$$

Here are the three estimates behind (3).

1. For $r>0$,
   $|3^n C_n(z;k,r,y)-A(k,r,y)|\le3^n A(k,r-1,y)$.
   At $r=1$ split $k$ into complete periods of length $2\cdot3^n$
   and a remainder. Each cell receives one source per complete
   period and at most one more. For $r>1$ the last-step recursion
   for both counts and the triangle inequality give the bound by
   induction on $k$. A target divisible by 3 has no positive-weight path.
2. In a fibre of weight $b+j$, at most $\binom gb A(k,j,y)$ starts
   have $b$ or more odd inputs in the first $g$ steps. Split at the
   first parity. Each branch maps injectively under $T$, and the
   required prefix count decreases by one on the odd branch.
   Pascal's identity gives the estimate since prepending a halving
   cannot reduce the fibre size. At $b=1$ the complementary starts
   use only halvings up front, giving
   $0\le A(k,r,y)-A(k-g,r,y)\le g A(k,r-1,y)$.
3. Each window omitted from the minimum prefix classes contains some
   $x+i$ that spends at least $p+1$ odd inputs in the prefix.
   Record one such index and $x+i$. The resulting pair determines
   $x$, giving at most $(L+1)\binom g{p+1}A(k,r-1,y)$ omissions.

[Cell error](../../ConjectureLab/CollatzCoalescenceCells.lean) ·
[Early odd inputs](../../ConjectureLab/CollatzCoalescenceHigh.lean) ·
[Missed windows](../../ConjectureLab/CollatzCoalescenceMissed.lean) ·
[Estimate (3)](../../ConjectureLab/CollatzCoalescenceEstimate.lean)

Apply the [uniform single-source bound](sparse-counts.md) at $r$
and, if positive, $r-1$. For
$k>3^{\binom{2q+6}{2}}$, $q\ge1$, $r^q\le k^{q-1}$, the error
in the normalized window count is at most $(12E+408m)r/k$.
Here $2\cdot3^{r-1}A(k,r-1,y)/\binom{k}{r}\le12r/k$, using
$A(k,0,y)=1$ for the boundary case. For the proportion within a
fibre, apply the same asymptotic to the denominator at $p+r$,
requiring $(p+r)^q\le k^{q-1}$. Multiplication by
$\binom{k}{p+r}/\binom{k}{r}$ then gives limit $m$.

[Scaling](../../ConjectureLab/CollatzCoalescenceScale.lean) ·
[Uniform error](../../ConjectureLab/CollatzCoalescenceSparse.lean) ·
[Limit](../../ConjectureLab/CollatzCoalescenceLimit.lean) ·
[Proportion](../../ConjectureLab/CollatzCoalescenceFraction.lean) ·
[Pair limit](../../ConjectureLab/CollatzCoalescenceExamples.lean)

## Reproduce the counts

Run in this directory.

~~~sh
python3 -B verify_coalescence.py 5
python3 -B verify_coalescence.py 5 19 3
python3 -B verify_coalescence.py 5 100 5
python3 -B verify_coalescence.py 5 1000000000000000000000000000000 4
python3 -B -m unittest test_coalescence
~~~

The first command gives one minimum prefix, $(t,a,p,z)=(8,98,3,11)$.
The next three counts are $1$, $29$ and
$18518518518518518518518518518$. The target defaults to 4.
Pass `--target` to count paths to another nonnegative integer.

The [program](verify_coalescence.py) stops each binary branch at its
first meeting. The leaves are disjoint, so it can use (1) with a
different cut for each leaf. At early times it simply stops at the
requested time. To evaluate all cells together, the backward recursion
at odd count $j$ tracks intermediate residues modulo $3^{d-j}$.
It uses one common number of full turns and adjusts the remaining
time for each leaf. The cost grows quickly with $d$. The
[tests](test_coalescence.py) compare with explicit inverse trees,
ordinary trajectories, the fixed-cut formula and an independent
forward recurrence. These checks cover finite inputs. The general
identities above are the Lean results.
