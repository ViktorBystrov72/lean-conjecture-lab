# Long rises, smaller starts and two clocks

For every prescribed duration, there are arbitrarily large starts that
reach 1 after a long initial rise, with **no quick visit from any
smaller start** during that rise. The starts can be chosen in either
residue class modulo nine allowed for a periodic least counterexample.
This is a theorem about all finite durations. It does not produce an
infinite trajectory missing 1.

The [conditions on a counterexample](near-returns.md) explain the
choice of residues. The [search near a minimum](four-window-search.md)
uses a different selection rule.

## How to read the clocks

Let $C$ halve even inputs and map an odd input $n$ to $3n+1$. Count
each operation as one ordinary step, starting at time zero. For $x>1$
define

$$
F_b(x)=\min\{t\ge0:\exists\,0<u<x,\ 0\le j\le b,\ C^t(x)=C^j(u)\}
$$

when the set is nonempty. Only the smaller start has a time limit.
A visit to $x$ itself counts. A descent below $x$ supplies a partner at
$j=0$, so $F_b$ is at most the first descent time whenever that exists.
A least counterexample would have no such meeting for **any** budget.

## An exhaustive search in a single progression

We tested every

$$
x=2^{48}q-1,\qquad 2^{23}<q\le2^{27}.
$$

These are exactly the starts congruent to $-1$ modulo $2^{48}$ in
$[2^{71},2^{75})$. All **125,829,120** reached 1. The range contains
many other residue classes that this experiment leaves untouched.
The table selects the least start in case of ties.

| Record in this sample | $x$ | $x\bmod9$ | $F_{32}$ | First descent | First 1 |
|---|---:|---:|---:|---:|---:|
| Latest meeting among residues 1 and 7 modulo 9 | 11964567888947214024703 | 7 | 1,113 | 1,115 | 1,454 |
| Latest meeting overall | 34109624066557050093567 | 3 | 1,116 | 1,117 | 1,745 |
| Latest descent | 37420834612511261065215 | 3 | 1 | 1,153 | 1,970 |
| Latest arrival at 1 | 26645914520182146990079 | 1 | 739 | 740 | 2,060 |

The third row shows why the two tests differ. The much smaller clock on
the original path is possible because
$C(37420834612511261065215)=C^{19}(35042464237047582378399)$.
This rules out the start as a least counterexample 1,152 steps before
its own first descent. A multiple of three cannot itself be periodic.

### A rise that looks promising

Set $x=11964567888947214024703$ and $u=8661228672257528382529$.
Here $x+1=42506684\cdot2^{48}$ and $x$ is 31 modulo 32 and 7 modulo 9.
It reaches its maximum of $2788738391203011071741146902936222436$
at ordinary time 446. The two paths join as follows.

| Time from $x$ | Value | Relation |
|---:|---:|---|
| 1,110 | 34644914689030113530117 | $4u+1$ |
| 1,111 | 103934744067090340590352 | $12u+4$ |
| 1,112 | 51967372033545170295176 | $6u+2$ |
| 1,113 | 25983686016772585147588 | $3u+1=C(u)$ |
| 1,114 | 12991843008386292573794 | still above $x$ |
| 1,115 | 6495921504193146286897 | first value below $x$ |

No smaller start visits any earlier point in at most 32 steps. This
last qualification matters when comparing the two clocks.

## Four infinite progressions

For each row use $i=0,1,2,\ldots$, add $A i$ to the start $x$, add
$D i$ to its smaller partner $u$, and add $W i$ to the first value
below the start. The first meeting time for budget 32 and the first
descent time stay **exactly** as in the sample table.

| Record | $A$ | $u$ | $D$ | $j$ | $W$ |
|---|---:|---:|---:|---:|---:|
| Meeting in the two residues | $2^{684}3^7$ | 8661228672257528382529 | $4\cdot3^{437}$ | 1 | $3^{438}$ |
| Overall meeting | $2^{685}3^9$ | 18519134374972291717767 | $2\cdot3^{440}$ | 1 | $3^{441}$ |
| Descent | $2^{707}3^8$ | 35042464237047582378399 | $2^{718}3$ | 19 | $3^{454}$ |
| Arrival | $2^{454}3^7$ | 10929497364041410908577 | $2\cdot3^{292}$ | 1 | $3^{293}$ |

In the first row write $X_i=x+Ai$ and $U_i=u+Di$. Then

$$
\begin{aligned}
 C^{1110}(X_i)&=4U_i+1,\\
 C^{1113}(X_i)&=C(U_i)=25983686016772585147588+4\cdot3^{438}i,\\
 C^{1115}(X_i)&=6495921504193146286897+3^{438}i<X_i .
\end{aligned}
$$

For every threshold $B$ there is a single $s\ge1115$ such that for
each positive $y$ coprime to three one can choose $X_i>B$ with
$C^s(X_i)=C^{s-1112}(U_i)=y$. The index may depend on $y$.
Choosing $y=1$ proves convergence of arbitrarily large members.
Proving convergence of **all** members above any fixed $B$ would
prove Collatz. This follows by taking every target 1 modulo 6 and
applying the [one-progression criterion](progressions.md).

The [standalone Lean proof](LongRun.lean) checks the first meetings
and descents for all four progressions. It proves the common target
time and the equivalence for the first progression. The reported peaks
and first arrivals at 1 refer only to the four base points.

## Arbitrarily long delays for both admissible residues

Let $a$ be 1 or 7. Suppose $x\ge a$, $2^{K+1}\mid x+1$, and
$3^v\mid x-a$. For every $u<x$, $0\le t\le2K$ and $j\ge0$,

$$
C^t(x)=C^j(u)\quad\Longrightarrow\quad j\ge t+2v+2.
$$

Here $x$ may be chosen arbitrarily large with $x\bmod32=31$ and
$x\bmod9=a$. There are such $x$ reaching 1 for **every** $K,v$.
For example, set $K=v=500000$. During the first million ordinary
steps a smaller visitor needs at least 1,000,002 extra steps to reach
the same point. Each pair of steps raises the value, although every
second operation is a division by two.

[Shortcut proof](../../ConjectureLab/CollatzRunUnits.lean) ·
[Ordinary clocks, targets and equivalence](../../ConjectureLab/CollatzRunLag.lean)

### Why these residues work

Use the shortcut $T$, which combines each odd operation with the next
halving. For $k\le K$ the first $k$ shortcut inputs are odd. Suppose a
smaller $m$ reaches $T^k(x)$ in $s+k$ shortcuts using $k+d$ odd inputs.
The [odd-run bounds](meetings.md) give $s>0$, $d>0$ and

$$
\left\lfloor x/3^d\right\rfloor=\left\lfloor m/2^s\right\rfloor.
$$

Assume $d\le v$. Write $x=3^dq+a$. The block identity gives
$m=2^sq+u$ with $u\ge0$, even if $a\ge3^d$. If the last $k$
shortcuts of the competing path have $h$ even inputs, its first $s$
shortcuts have $d+h$ odd inputs. At that cut the competing value lies
in $[3^hx,3^h(x+1))$ by the affine bounds. Subtracting the common
high part $3^{d+h}q$ gives

$$
3^ha\le T^s(u)<3^h(a+1).
$$

If $u\ge a$ then $m<x$ forces $2^s<3^d$. The inequality
$3^{d+h}u\le2^sT^s(u)$ now gives $u<a+1$. Thus always $u\le a$.

* For $a=1$ the starts 0 and 1 stay in $\{0,1,2\}$.
* For $a=7$ the starts from 0 through 7 stay, after the first shortcut,
  in $\{0,1,2,3,4,5,8,10,11,13,17,20,26\}$.

In either case the interval forces $h=0$ and $u=a$. A return to $a$
would give $3^da\le2^sa$, contradicting $2^s<3^d$. Hence $d>v$.

An ordinary path ending at an odd value has at least one halving per
odd input. For an intermediate even value, take one more step on both
paths to reach the next odd value. The difference of the two clocks
is unchanged. This proves the bound at every ordinary time in the
stated interval.

The Chinese remainder theorem combines the longer divisibilities
$2^{K+5}\mid x+1$ and $3^{v+2}\mid x-a$. Apply the [common inverse
time](progressions.md#an-exact-common-time) on a subprogression above
any chosen threshold. The same ordinary time then works for **every**
target prime to three, with a different start allowed for each target.
If a nontrivial cycle exists, all its entries are prime to three, so
such starts could enter it as well. The finite delay alone does not
decide the eventual behavior.

## How to reproduce the search

For the first 48 shortcuts,

$$
C^{2k}(x)=2^{48-k}3^kq-1,\qquad 0\le k\le48.
$$

[The C++ search](verify_long_runs.cpp) starts at time 96 and continues
to the first descent, then uses [accelerated tails](collatz_tail.hpp).
It completed 125,829,106 starts directly. Fourteen triggered the
conservative size guard. [The Python driver](verify_long_runs.py)
replayed all fourteen with arbitrary-precision integers and included
them in the record comparisons. It also independently checked the
record paths by ordinary steps and breadth-first inverse searches.

To search backward from $y$ consider $2y$, and also $(y-1)/3$ exactly
when $y\equiv4\pmod6$. At a multiple of three only doubling remains
possible. A branch also stops if its endpoint is above the maximum
reachable height from below $x$ in the remaining time. The bound uses
$2C^2(u)\le3u+2$. A descent earlier than an existing record cannot
improve the corresponding meeting record.

The Lean certificate uses affine intercepts and slopes for the entire
progression. It checks both inequalities when comparing two lines
and requires a common parity or a common residue at each split. The
height bound in this proof uses $C^j(u)+2\le b_j(u+2)$ with $b_0=1$,
$b_1=3$ and $b_{j+2}=\max(3,\lceil3b_j/2\rceil)$. Induction proves
the bound for all times through $j$. The extrema **over the finite
sample** rely on the external computation.

From this directory with Python 3 and a C++17 compiler supporting
unsigned 128-bit integers,

```sh
python3 -Bu verify_long_runs.py
python3 -B -m unittest discover -s . -p 'test_*.py'
```

From the repository root,

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/LongRun.lean
lake env leanchecker --fresh ConjectureLab
```
