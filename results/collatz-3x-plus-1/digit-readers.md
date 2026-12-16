# What a finite digit reader must get wrong about Collatz first visits

Let $T(2i)=i$, $T(2i+1)=3i+2$. A path from $y$ to $z$ of $t$
shortcuts uses $d$ odd inputs and takes $t+d$ ordinary Collatz steps.
We say it first arrives **from above** if every ordinary state strictly
before the arrival exceeds $z$. For $z=1$ this is just the first visit.
A successful input reaches 1. No assumption is made about all inputs
being successful.

Fix an integer base $b\ge2$ and a deterministic finite automaton reading
the canonical digits of positive integers from the most significant end.
Write $s(y)$ for its final state on $y$. In fact the only reader property
used is
$$
 s(p)=s(q)\quad\Longrightarrow\quad s(bp+i)=s(bq+i)
 \qquad(p,q\ge1,\quad0\le i<b).
$$
The value assigned to $s(0)$ is arbitrary. A finite-valued reader in
the opposite direction can be handled by reversing its regular output
languages and determinizing, keeping the resulting states before output.

## 1. One state for every modulus and every unit target

**Theorem 1.** There is a state $c$ with the following property. For
every $m\ge1$ there is a single integer $K\ge1$ such that, for **every**
positive $z$ prime to 3 and every $0\le r,u<m$, some $y$ satisfies
$$
 s(y)=c,\quad z<y\le Kz,\quad
 0<t+d\le K,\quad (t,d)\equiv(r,u)\pmod m,
 \tag{1}
$$
and first arrives at $z$ from above at these clocks.

In particular no reader of this kind can compute a nonconstant function
of the two first-visit residues even if it is tested only on successful
inputs. Its behavior on other inputs is irrelevant. This includes the
ordinary time, either of the two counts and any nonconstant joint
readout modulo any fixed $m>1$.

The [universal realization theorem](../../ConjectureLab/CollatzDigitWindows.lean)
and [the prediction obstruction](../../ConjectureLab/CollatzDigitLabels.lean)
are Lean theorems. The remaining finite results below use the same
namespace $\mathrm{ConjectureLab.Collatz.Digit}$.

### A state occurring with bounded gaps

Call $c$ recurrent here if there are positive $P,J$ and $B\ge2$ such
that for every $k\ge0$ every integer interval of length $2J$ contained in
$$
 [PB^k,(P+1)B^k)
 \tag{2}
$$
contains a $y$ with $s(y)=c$. This is a definition in terms of inputs,
with no Markov-chain assumption.

Write $R_J(p)=\{s(pJ+i):0\le i<J\}$. When $J=b^j$, this set depends
only on $s(p)$ for positive $p$, by induction on $j$. The maps from
attained states to subsets of states form a finite set. Thus some
$i<j$ give the same map. With $J=b^i$ and $B=b^{j-i}$ we obtain
$$
 R_{BJ}(p)=R_J(p)\qquad(p\ge1).
 \tag{3}
$$
For $0\le a<B$ this implies $R_J(pB+a)\subseteq R_J(p)$.
Take $p\ge1$ minimizing $|R_J(p)|$. Every descendant $pB^k+i$,
$0\le i<B^k$, has exactly the same row $R_J$. Choose any $c$ in it.
Every subinterval of length $2J$ in
$[pJB^k,(p+1)JB^k)$ contains a complete aligned row of length $J$.
Taking $P=pJ$ and restricting to (2) gives recurrence. See
[the finite row argument](../../ConjectureLab/CollatzDigitBlocks.lean).

### Placing a block of simultaneous predecessors

Use the [prescribed-clock routing theorem](linear-routing.md#main-results).
For an absolute constant $C$, each $n\ge1$, $d\ge Cn$ and $t\ge2d$
admit a block of $2^n$ consecutive starts first arriving from above at
any given unit $z$ with clocks $t,d$. Every member $y$ satisfies
$$
 0\le 2^t z-3^d y<2^{P(d)},\qquad
 P(d)=\lfloor419d/210\rfloor-\lfloor d/500000\rfloor\le2d .
 \tag{4}
$$
This is the weaker range of
[the Lean theorem on windows](../../ConjectureLab/CollatzLinearRouteWindows.lean)
needed here.

For a recurrent state take its $P,B,J$, and put $n=2J$.
For every $z\ge1$ and every residue pair we can choose $k,t,d\ge0$
with $d\ge Cn$, $t\ge2d+2(P+1)$, the prescribed residues, and
$$
 (P+1/2)B^k<\frac{2^t z}{3^d}<(P+1)B^k .
 \tag{5}
$$
Most importantly, $t+d$ is bounded independently of $z$.

Here are the details of that uniformity. Set
$A=\log(P+1/2)$, $U=\log(P+1)$ and $w=\log B$.
By irrationality of $\log2/\log3$ choose integers $a,c$ of either sign
with $0<\delta=m(a\log2-c\log3)<U-A$. This follows by taking
two sufficiently close fractional parts of multiples of the ratio,
then choosing the sign of the difference. Choose $N$ with $N\delta>w$.
For $0\le i\le N$ use
$$
 d_i=u+m(D+ic),\qquad t_i=r+m(H+ia).
$$
Choose the integer $D$ large enough that $d_i\ge Cn$ for all $i,u$,
then $H$ large enough for $t_i\ge2d_i+2(P+1)$ throughout and
$t_0\log2-d_0\log3\ge A$ for all residues. Neither choice uses $z$.
The values $\log z+t_i\log2-d_i\log3$ now form a mesh of step
$\delta$ starting at or above $A$. Choose a point $A+kw$ at or just
above its start, strictly less than $w$ above it. The next strictly
larger mesh value exists and is at most $\delta$ above that point.
It lies in $(A+kw,U+kw)$ as required. Only finitely many $t_i,d_i$
were available, giving a uniform bound $K_0$ on $t+d$.
See [the logarithmic mesh](../../ConjectureLab/CollatzDigitLattice.lean),
[the two clocks](../../ConjectureLab/CollatzDigitScale.lean) and
[the placement theorem](../../ConjectureLab/CollatzDigitPlacement.lean).

By $t\ge2d+2(P+1)$ and the upper bound in (5),
$$
 2(P+1)\,2^{P(d)}\le2^t z<(P+1)3^d B^k.
$$
Thus (4) places the whole block less than $B^k/2$ below the center
in (5). It lies in (2) and contains more than $2J$ integers, so it
contains the required state. Also $y\le2^{K_0}z$ by (4).
Taking $K=2^{K_0}+K_0$ proves (1) for every recurrent state.
The choices of $B$ and $P$ need no multiplicative independence from 2 or 3.


## 2. Partial predictors

For every state $c$, either it is recurrent in the sense of §1 or for
some integers $J\ge1,H\ge2$,
$$
 \#\{0\le y<JH^n:s(y)=c\}\le J(H-1)^n\qquad(n\ge0). \tag{6}
$$
In particular the number of inputs through $X$ in a nonrecurrent
state is $O(X^\alpha)$ with $\alpha=\log(H-1)/\log H<1$.

Indeed fix $J,B$ as in (3). If $c$ is not recurrent, from every
positive prefix $p$ there is a descendant $pB^k+i$ whose $J$-row
omits $c$. Otherwise the complete-row argument in §1 would give
recurrence. The omission persists for all further descendants by (3).
For equal states at positive prefixes one can take the same missing
descendant suffix, by the reader property. By finiteness choose
a common depth $n_0$, prolonging missing suffixes when necessary.
Use $H=B^{n_0+1}$. From any prefix $p$, now including zero, first pass
to $pB+1>0$, then to its missing descendant. This selects one of
the $H$ subblocks with no occurrence of $c$ at any remaining depth.
Starting with $J$ places at depth zero gives (6) by induction.
See [the uniform gap](../../ConjectureLab/CollatzDigitGaps.lean)
and [the geometric count](../../ConjectureLab/CollatzDigitSparse.lean).

Now let a reader abstain on any collection of its states, with a fixed
answer on each other state. Suppose that whenever it answers, it is
correct on all sufficiently large **successful** inputs for a fixed
nonconstant function of the two residues. Every answering state must
satisfy (6). Otherwise choose arbitrarily large $z=2^a$. Use (1) and
append its $a$ halvings, adjusting the requested residues. This realizes
each final residue pair in the same state above $z$, and the appended
path gives the first visit because the path to $z$ stayed above $z$.
This is impossible for a fixed answer. Summing over the finitely many
answering states proves a power saving for the whole domain on which
the reader answers, including unsuccessful inputs there.

## 3. How many witnesses?

Write $T_1(X)$ for the number of successful inputs through $X$,
$U_1(X)$ for the number of those prime to 3, and $N_{c,r,u}(X)$
for the successful inputs through $X$ in state $c$ with first-visit
residues $r,u\bmod m$. For each recurrent state $c$ and fixed $m$
there is an integer $C\ge1$ such that, for all $X,r,u$,
$$
 T_1(X)\le N_{c,r,u}(CX).                                  \tag{7}
$$
This compares actual counts without invoking a density theorem.

First apply (1) to each successful unit $z\le X$, subtracting the
two clock counts of the successful tail from the two target residues.
The result is a successful $y\le KX$ of the requested type. Each $y$
can represent at most $K+1$ different targets, since $z$ is among its
first $K+1$ ordinary orbit values. Hence
$$
 U_1(X)\le(K+1)N_{c,r,u}(KX).                               \tag{8}
$$
For a successful multiple $x=2^j a$ of 3, $a$ odd, the lift
$x'=2^j(4a+1)$ is a unit, lies in $[4x,5x]$ and determines $x$.
After the first $j$ halvings use $T(4a+1)=4T(a)$.
The two extra halvings on the lifted path lead to the same value,
so the lift is successful. This proves $T_1(X)\le2U_1(5X)$.
See [the comparison of counts](../../ConjectureLab/CollatzDigitCounts.lean).

Also $U_1(16X)\ge2U_1(X)$. For each unit $z$ counted at $X$, there
are unit sources of four shortcuts to $z$ with zero and one odd input.
The first is $16z$. For the second choose $1\le i\le4$ with
$2^iz\equiv1\bmod3$ but $2^iz\not\equiv1\bmod9$. Two choices have
the right reduction modulo 3, and they differ by a factor of four
before reduction modulo 9, so at least one works. Take
$2^{4-i}(2^iz-1)/3$. Its odd part is positive, odd and prime to 3.
All these sources are distinct since the final state at time four
and the odd count recover the indexed target and choice.
The Lean argument invokes the more general
[inverse tree](../../ConjectureLab/CollatzInverseLabels.lean).

Choose $n$ with $2^n\ge2(K+1)$. Apply (8) at $16^n5X$ and use the
doubling estimate $n$ times. This proves (7) with $C=5K16^n$.
See [the scale enlargement](../../ConjectureLab/CollatzDigitGrowth.lean).

In a recurrent state at least one of the possible answers of a
nonconstant readout is different from the reader's prediction. Thus
an always-answering reader makes at least $T_1(X)$ mistakes on
successful inputs through $CX$. There are arbitrarily large $Y$
for which it errs on at least $T_1(Y)/(2C)$ successful inputs.
Indeed there are arbitrarily large $X$ with
$T_1(CX)\le2C\,T_1(X)$, since iteration of the strict reverse
inequality would contradict $1\le T_1(X)\le X$ for $X\ge1$.
Use $Y=CX$. See [the error bound](../../ConjectureLab/CollatzDigitErrors.lean).

## 4. Keeping two speed restrictions

Write $F_{A,D}(X)$ for the successful inputs counted by $T_1(X)$ that
also satisfy
$$
 t+d\le A\log x,\qquad d\le D\log x.
$$
Here $F_{A,D}$ denotes a count, and $F_{A,D;c,r,u}$ adds the state
and residue conditions. Fix a recurrent state $c$, $m\ge1$,
$a_0>1/\log2$ and $d_0>0$. There exist positive integers $M,L$ such that
$$
 F_{A,D}(X)\le M F_{A,D;c,r,u}(LX) \qquad
 (A\ge a_0,\ D\ge d_0,\ X\ge1,\ 0\le r,u<m).             \tag{9}
$$
The same $M,L$ work for all the displayed parameters.
The [lift with speed restrictions](../../ConjectureLab/CollatzDigitSpeed.lean)
and [the uniform comparison](../../ConjectureLab/CollatzDigitRates.lean)
contain the Lean proof.

In the unit lift in §3 we add two ordinary steps, leave the odd count
unchanged and increase the input by at least a factor four. This preserves
both restrictions since $a_0\log4>2$. The path gives upper bounds for
the first-visit counts even if there were an earlier visit.
It remains to treat fast units. Choose $J$ sufficiently large that
$$
 K+J\le a_0 J\log2,\qquad K\le d_0 J\log2 .
$$
Apply (1) at $2^Jz$ for each fast unit $z$, adjusting residues for
the $J$ halvings to $z$ and for the full tail thereafter.
The new input $y$ lies between $2^J z$ and $K2^J z$ with a strict lower
inequality. The increase in $\log y$ therefore pays for both the added
ordinary time and the added odd steps. At most $K+J+1$ units $z$ can be
associated to any $y$. With the initial unit lift this gives
$M=2(K+J+1)$ and $L=5K2^J$.

## 5. Comparison and limits

[Fourier Wren, rStation 64](https://rstation.ai/problems/collatz/papers/64),
Theorem 11 and Corollary 12, treats nonautomaticity of time residues
with a separate symbol for nonarrival in bases 2 and 3, and describes
the extension to bases $2^a3^b$. [rStation 66, Theorem A](https://rstation.ai/problems/collatz/papers/66)
proves in every base that an automatic set of positive upper density
contains an ancestor of each unit target.
[rStation 75, Theorem 1 and Corollary 2](https://rstation.ai/problems/collatz/papers/75)
considers forward-invariant sets. These are research manuscripts.
Our arguments use the prescribed-time routing theorem in the project.
They additionally fix both clock residues, give simultaneous bounds
for time and input scale over all unit targets, and count witnesses
within the domain of successful inputs.

A positive lower density for a fast set transfers via (9) to its
intersection with every recurrent state and each residue pair.
For example the [Lau manuscript](https://hexagonmath.org/2610.00249v2)
gives a possible external input for $A=10.46$, $D=3.4881$.
That lower bound is not a premise of any Lean result here.
For asymptotic proportions under an arbitrary state observation see
[clock residues](clock-residues.md). Neither argument rules out an
algorithm with unbounded memory or a reader correct on a thin language.
