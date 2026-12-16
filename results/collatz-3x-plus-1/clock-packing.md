# How adjacent changes bound Collatz dates and clock residues

Let $T(2i)=i$, $T(2i+1)=3i+2$. For a positive integer $x$ write
$\ell(x)=(t,d)$ if $x$ first reaches 1 in $t$ shortcuts, including $d$ odd inputs.
The ordinary first-arrival time is $D=t+d$. In particular $\ell(1)=(0,0)$.
Put $\ell(x)=\partial$ if the orbit misses 1. Define
$$
 E_N=\#\{1\le x\le N:\ell(x)\ne\ell(x+1)\},\qquad
 \mu_N(A)=\frac1N\#\{1\le x\le N:\ell(x)\in A\}
$$
for $A\subseteq\mathbb N^2$, where $0\in\mathbb N$.
The symbol $\partial$ belongs to no clock test. All proportions are divided
by the total number of inputs, even when the test includes only successful ones.

The main conclusions are two finite estimates.

* Any one ordinary date occurs at most $12 E_N$ times through $N$.
  This also holds for any one shortcut date and, more generally, for any
  antichain of clock pairs. Any one odd count occurs at most $24 E_N$ times.
  There is a version for input-dependent lists of guesses.
* For a lower set $L\subseteq\mathbb N^2$ and a single pair $r,u\bmod m$,
  $m^2$ times the mass of that cell in $L$ differs from $\mu_N(L)$ by at most
  $4m/n+144mH E_N/N$, under the simple logarithm condition in §4.
  Thus the error **per cell** is the displayed error divided by $m^2$.
  This improves the small-set control from the
  [absolute total variation estimate](clock-residues.md).

The [adjacent synchronization theorem](synchronization.md#actual-intervals-and-infinite-readings)
bounds $E_N$ by $2^{201} N/\sqrt{h+1}$ for $2^h\le N$.
These results give only upper bounds on the number of successful inputs with
particular labels. They do not imply that a given input reaches 1.
The general finite bounds (2), (5), (7) and (11) have Lean proofs.
The asymptotic substitutions and elementary applications are explained below.

## 1. An input-dependent bound

For $p\ge0$ put
$$
 q_p=\lfloor\log_3(2^p)\rfloor,\qquad
 z_p(y)=\left\lfloor y\,3^{q_p}/2^p\right\rfloor.
$$
Use the zero-based input index $y=x-1$. Allow an arbitrary test
$A_y\subseteq\mathbb N^2$ at each input. Suppose that for every $a,t,d\ge0$,
$$
 \#\{p\ge0:\ \exists y,\ a\le y<3(a+2),\
            (t+p,d+q_p)\in A_y\}\le R. \tag{1}
$$
Then
$$
 \boxed{\#\{0\le y<N:\ell(y+1)\in A_y\}\le12 R E_N.} \tag{2}
$$
This is [the packing theorem](../../ConjectureLab/CollatzDigitPacking.lean).
Here and below a fixed test is the special case $A_y=A$ for all $y$.
The proof of (2) is purely combinatorial. The factor $E_N$ is the actual
number of changes of first-arrival status or counts.

### Following a translation

Write $A[p]=\{(t,d):(t+p,d+q_p)\in A\}$. Fix a successful $y+1$
passing $A=A_y$. Start at $p=0$ and ask whether
$$
 \ell(z_p(y)+1)\in A[p]. \tag{3}
$$
This is true initially and cannot be true for all $p$.
Indeed $z_p(y)\le y<3(z_p(y)+1)$ by $3^{q_p}\le2^p<3^{q_p+1}$.
There are only $y+1$ possible source indices, and for each fixed one its
label can pass at most $R$ tests in (3), by (1).
Take a transition from true to false.

Set $z=z_p(y)$, $z'=z_{p+1}(y)$ and $i=\lfloor z/2\rfloor$.
The change in $q_p$ is either zero or one.

* If $q_{p+1}=q_p$, then $z'=i$.
  Since $T(2i+2)=i+1$, the even member of the pair $2i+1,2i+2$
  would pass $A[p]$ exactly when $i+1$ passes $A[p+1]$.
  Hence one endpoint of the pair passes $A[p]$ and the other fails.
* If $q_{p+1}=q_p+1$, then $\lfloor z'/3\rfloor=i$.
  If $i=0$ the old pair already has distinct labels, namely those of 1 and 2.
  Otherwise test $2i+1$. If it fails $A[p]$ the old pair again has different
  labels. If it passes, its successor $3i+2$ passes $A[p+1]$ because the
  shortcut uses one odd input. The new source $z'+1$ is one of
  $3i+1,3i+2,3i+3$ and fails. It is therefore adjacent to $3i+2$.

In every case we have found an edge $a+1,a+2$ with different labels,
an endpoint $w$ passing $A[l]$, and an index $l=p$ or $p+1$ such that
$z_l(y)\in\{a,a+1\}$. In particular $a\le y<N$.
The argument uses only the two floor identities for consecutive sources.
[Integer scales](../../ConjectureLab/CollatzDigitBand.lean) and
[the local exit step](../../ConjectureLab/CollatzDigitEdges.lean) contain
the precise statements, including the endpoint 1.

### Counting the charges

Fix the edge and the endpoint $w$. Its label is some $(t,d)$.
All charged inputs obey $a\le y<3(a+2)$, so (1) gives at most $R$ possible $l$.
For each $l$ the condition $a\le z_l(y)<a+2$ restricts $y$ to a half-open
interval of length $2\cdot2^l/3^{q_l}<6$, hence at most six integers.
The two endpoints together account for at most $12R$ inputs. Summing over
the edges proves (2).

## 2. Exact dates, shells and lists

The increments of $q_p$ are zero or one and $q_{p+2}\ge q_p+1$.
The following are direct applications of (1).

* If $A$ contains no two points $(t,d),(t',d')$ with $t<t'$ and $d\le d'$,
  then $R=1$. This includes all antichains for the coordinatewise order,
  all tests $t=t_0$ and all tests $t+d=D_0$.
* For $d=d_0$ one may take $R=2$.
* If $L$ is a lower set, meaning that decreasing either coordinate preserves
  membership, then
  $A=\{(t,d)\in L:(t+i,d+j)\notin L\}$ admits $R=\max(i,2j)$.
  Indeed a second occurrence at a distance at least $R$ would force the
  shifted first point into $L$.
* Suppose a proposed list $\mathcal D(x)$ of ordinary dates, possibly empty,
  is allowed at every $x$. If
  $\big|\bigcup_{B\le x\le6B}\mathcal D(x)\big|\le R$ for every integer $B\ge1$,
  the number of correct lists through $N$ is at most $12R E_N$.
  For (1) take $B=a+1$ and use strict increase of $p+q_p$.
  For example $|D-c\log x|\le w$ with fixed real $c$ and $w\ge0$
  has $R\le\lfloor |c|\log6+2w\rfloor+1$.

The [concentration lemmas](../../ConjectureLab/CollatzDigitConcentration.lean)
and [the list bound](../../ConjectureLab/CollatzDigitLists.lean)
verify the integer statements. The synchronization theorem at block length
two gives the stated estimate for $E_N$, since a change of label forces failure
of the joint test. In particular the proportion of all starts satisfying
$|D-c\log x|\le w_N$ is $o(1)$ whenever $w_N=o(\sqrt{\log N})$.
This conclusion is uniform for $c$ in a bounded interval. It also applies to
an estimator that oscillates by $o(\sqrt{\log N})$ on every factor-six
band of inputs through $N$, with the same order of tolerance.

A positive lower density of successful starts converts these estimates
into conditional statements. In that case, at least order $\sqrt{\log N}$
distinct ordinary dates are needed to cover any fixed positive fraction
of the successful starts through $N$. No lower density theorem is used in (2).

## 3. Keeping the mass that survives a finite translation

Let $P\ge0$, $Q=q_P$, and now use one fixed test $A$. Suppose
$$
 \#\{0\le p\le P:(t+p,d+q_p)\in A\}\le R\qquad(t,d\ge0). \tag{4}
$$
Denote the numerator of $\mu_N(A)$ by $C_N(A)$. Then
$$
 \boxed{3^Q C_N(A)\le2^P C_N(A[P])+12R E_N\,3^Q.} \tag{5}
$$
The coefficient of $C_N(A[P])$ matters when $A$ is small.
It comes from a rational change of scale.

Give every input $3^Q$ copies, indexed over all inputs by $0\le y<N3^Q$.
Use the source indices
$$
 z_p=\lfloor y/K_p\rfloor,\qquad K_p=2^p3^{Q-q_p},\qquad
 3^Q\le K_p<3^{Q+1}.
$$
They lie in $[0,N)$. The same two floor identities as in §1 hold because
$K_{p+1}=2K_p$ or $3K_{p+1}=2K_p$, respectively.
Follow every passing initial copy. If it fails at any position through $P$,
the local exit step charges it to a different-label edge. At fixed endpoint,
(4) leaves at most $R$ positions. A position allows at most $2K_p\le6\cdot3^Q$
copies. Every remaining copy ends in a passing cell at $p=P$, where $K_P=2^P$.
This proves (5) exactly, including incomplete last blocks.
[The integer copies](../../ConjectureLab/CollatzDigitCopies.lean) and
[the transfer inequality](../../ConjectureLab/CollatzDigitTransfer.lean)
give the Lean proof.

## 4. A relative error per residue pair

Put $\Delta(p,q)=p\log2-q\log3$. Assume
$$
 m,n,H\ge1,\qquad 4m\le n,\qquad
 2\le H|\Delta(p,q)|\quad(0<p<2n,\ q\ge0,\ p,q\in\mathbb Z). \tag{6}
$$
For the lower set $L$ put $A(r,u)=L\cap\{t\equiv r,\ d\equiv u\pmod m\}$.
For every $0\le r,u<m$,
$$
 \boxed{\displaystyle
  |m^2\mu_N(A(r,u))-\mu_N(L)|
   \le\frac{4m}{n}+144mH\,\frac{E_N}N
   \le\frac{4m}{n}+\frac{144mH\cdot2^{201}}{\sqrt{h+1}}
 }\qquad(2^h\le N). \tag{7}
$$
See [the final theorems](../../ConjectureLab/CollatzDigitRelative.lean)
`relative_edges` and `relative`.
Summing the single-cell estimate over any subset $S$ of residue pairs gives
$$
 \left|\mu_N(L\cap\{(t,d)\bmod m\in S\})-\frac{|S|}{m^2}\mu_N(L)\right|
 \le\frac{\min(|S|,m^2-|S|)}{m^2}
 \left(\frac{4m}{n}+144mH\,\frac{E_N}N\right).
 \tag{8}
$$
The minimum comes from also applying (7) to the complement.

### Choosing the route

We recall the [small-basis lemma](clock-residues.md#3-a-small-unimodular-basis-and-a-prescribed-offset).
Under (6) there is an integer basis $(p,d),(q,e)$ of determinant one, with
$1\le p,q\le H$, $0\le d\le p$, $0\le e\le q$,
$0<\Delta(p,d)\le1/n$ and $-1/n\le\Delta(q,e)<0$.
Write $Z=\max(p,q)$. The determinant identity
$q|\Delta(p,d)|+p|\Delta(q,e)|=\log3$ shows $2Z\ge n\log3$, in particular $Z\ge m$.

Given any prescribed pair of residues modulo $m$, express
$(m/(n\log2),0)$ in this basis. Round both coefficients up, allowing equality,
in the classes giving the prescribed residues. This is possible by unimodularity.
The resulting vector $(P,Q)$ has
$$
 (P,Q)=(m/(n\log2),0)+x(p,d)+y(q,e),\qquad 0\le x,y<m .
$$
The opposite signs of the two errors give
$$
 0\le\Delta(P,Q)\le2m/n\le1/2,\qquad 0\le P\le2mZ .
$$
For the last bound use $m/(n\log2)<1$ and integrality of $P$.
Thus $Q=q_P$. Also
$$
 2^P/3^Q\le1+4m/n,
$$
because $e^v\le1/(1-v)\le1+2v$ on $0\le v\le1/2$.

### How often can a fixed endpoint pass the test?

Write $(Z,a)$ for the longer row of the basis, $(W,b)$ for its companion,
so $Zb-Wa=\pm1$. To pass $A(r,u)[l]$ for a fixed endpoint label,
both $l$ and $q_l$ must belong to fixed residue classes modulo $m$.
For $0\le l\le P$ put
$$
 J_l=Z+la-Zq_l .
$$
It satisfies $0\le J_l\le3Z$. Indeed
$$
 (J_l-Z)\log3=Z\Delta(l,q_l)-l\Delta(Z,a),
$$
with $0\le\Delta(l,q_l)<\log3$ and $l|\Delta(Z,a)|\le2mZ/n\le Z$.

All the $J_l$ in question lie in a single class modulo $m$.
If $J_l=J_{l'}$, the difference $(l-l',q_l-q_{l'})$ is an integer
multiple of $(Z,a)$. Its coefficient is a multiple of $m$ since the
companion row completes an integer basis and the difference vanishes
modulo $m$. Consequently $l\equiv l'\pmod{Zm}$. There are at most
three such indices from 0 through $2mZ$. This proves (4) with
$$
 R=3(\lfloor 3Z/m\rfloor+1),\qquad Rm\le12Z\le12H .
 \tag{9}
$$
See [the determinant argument](../../ConjectureLab/CollatzDigitDeterminant.lean)
and [the choice with prescribed residues](../../ConjectureLab/CollatzDigitOccupancy.lean).

### Averaging the comparison

For two cells $A=A(r,u)$ and $B=A(i,j)$ choose the route with
$(P,Q)\equiv(r-i,u-j)\pmod m$. The lower-set assumption gives $A[P]\subseteq B$.
By (5) and (9),
$$
 \mu_N(A)\le(1+4m/n)\mu_N(B)+144H E_N/(mN). \tag{10}
$$
This is [the comparison of two cells](../../ConjectureLab/CollatzDigitCells.lean).
Average over the second cell and multiply by $m^2$ for the upper side of (7).
For the lower side average the reverse inequality. If $m^2\mu_N(A)\le1$,
the extra term $(4m/n)m^2\mu_N(A)$ is at most $4m/n$.
If $m^2\mu_N(A)>1$, the lower side already follows from $\mu_N(L)\le1$.

## 5. Size of the modulus and scope

The [logarithm certificates](approximations.md) permit
$H=2(2^{83}\cdot 2n)^{14}$ for every $n$, or
$H=\lceil32(2n)^{3/2}\rceil$ for $n\le2^{2048}$.
The first choice with $n=\lfloor(h+1)^{1/30}\rfloor$ gives an error
$O(m(h+1)^{-1/30})$ in (7). In particular it is $o(1)$ if
$m=o((\log N)^{1/30})$ and $h=\lfloor\log_2 N\rfloor$.
The second choice with $n=\lfloor(h+1)^{1/5}\rfloor$ gives
$O(m(h+1)^{-1/5})$ within its finite range. In each case use $4m\le n$.
The constants in these asymptotic substitutions are large.
More generally a bound $|\Delta(p,q)|\ge c p^{-\nu}$ allows the exponent
$1/(2\nu+2)$ by setting $H=\lceil 2(2n)^\nu/c\rceil$.

The normalization in (7) concerns the uniform share of all inputs.
If $\mu_N(L)$ is bounded below by a positive constant it implies a genuinely
relative error after conditioning on success in $L$ as well.
It has no such implication for an arbitrarily small $\mu_N(L)$.

## 6. Arbitrary horizons and large moduli

For any finite $P$ under (4) the following bound also holds,
$$
 \mu_N(A)\le \frac{3R}{P+1}+12R E_N/N. \tag{11}
$$
Indeed apply (5) at every horizon $0\le p\le P$ with $2^p/3^{q_p}<3$,
then average. Each successful input occurs in at most $R$ of the tests
$A[p]$. See [the finite visit count](../../ConjectureLab/CollatzDigitVisits.lean).

For example any one class of $t+d\bmod m$ has
$R\le1+\lfloor2P/m\rfloor$ because $p+q_p$ is strictly increasing in
$[0,2P]$. The same bound works for $t\bmod m$. For $d\bmod m$ use
$R\le2(1+\lfloor P/m\rfloor)$. Taking $P=\lfloor\sqrt{\log_2 N}\rfloor$
shows that the mass of one class for each of the three clocks is
$$
 O\!\left(\frac1m+\frac1{\sqrt{\log N}}\right)
$$
for all $m\ge1$, including $m$ much larger than the range of (7).
For sharp control of arbitrary simultaneous linear congruences see
[the lattice threshold](clock-threshold.md).

## 7. Comparison with other results

Said Duran's [first-visit synchronization manuscript](https://doi.org/10.5281/zenodo.23003524)
and David Leen's [quantitative analysis](https://doi.org/10.5281/zenodo.23268755)
address merging of neighbors. The proofs above use this project's
[explicit synchronization bounds](synchronization.md). The relevant
fact is equality of both clocks, including the possibility of no visit.
[Leen's unit-scale histogram](https://doi.org/10.5281/zenodo.23252397),
[Integer clocks](integer-clocks.md) and [All dates](all-dates.md) address
local distributions by analytic methods. In particular the latter
manuscripts provide much more detailed central profiles than an upper
bound alone. Our argument ties an arbitrary antichain and variable lists
to the observed number of adjacent changes, and gives explicit control
of individual residue cells. The statements being compared here are
research manuscripts. This comparison does not establish absolute priority.
