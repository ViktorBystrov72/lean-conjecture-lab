# How long neighbours can stay apart

Use the shortcut map $T(2n)=n$, $T(2n+1)=3n+2$. Write $u_t(x)$
for the number of odd inputs during the first $t$ shortcuts. Two
starts **meet** at time $t$ when both $T^t$ and $u_t$ agree.
This condition persists under further shortcuts.

Let $H^*(d)$ be the least $t$ such that any two positive neighbours
with at most $d$ odd inputs each through time $t$ have met by then.
The earlier [quadratic deadline](coalescence.md#a-deadline-for-meeting)
$H_d$ gives $H^*(d)\le H_d\le(d+1)^2$.

**Lower bound, unconditional.** For each fixed integer $M\ge1$ and all
sufficiently large $d$,

$$
 H^*(d)>\frac{M}{M+1}\,d\lfloor\log_2 d\rfloor.
$$

Even neighbours with a common first visit to 1 can stay apart this
long. Fix $M$, then take $d$ sufficiently large. For **every**
sufficiently large ordinary time $D$ depending on $d$, there are
positive neighbours $x,x+1$ with exactly $d$ odd inputs each and
first visit at $D$. Put

$$
 N=\left\lfloor\frac{M\,d\lfloor\log_2 d\rfloor}{M+1}\right\rfloor.
$$

Their shortcut states at indices $0,\ldots,N$ form two disjoint
sets. Their ordinary states at indices $0,\ldots,N-1$ also form
two disjoint sets. The starts may depend on $D$.

**Upper bound with an explicit hypothesis in Lean.** The rational case
of the subspace theorem gives $H^*(d)=o(d^2)$. The
[proof and prediction test](gap-bound.md) describe the external input.
The lower bound, including the conclusion about first visits, uses
no such hypothesis. The universal Collatz conjecture remains open.

[Least time](../../ConjectureLab/CollatzGapThreshold.lean) ·
[Ordinary layers](../../ConjectureLab/CollatzGapArrivals.lean) ·
[Disjoint states](../../ConjectureLab/CollatzGapDisjoint.lean) ·
[Ordinary steps](../../ConjectureLab/CollatzGapOrdinary.lean)

## A freely chosen difference

For every $m\ge1$, some adjacent positive integers reach states
$z,z+m$ at the same shortcut time with the same odd count $a$.
One can take $a\le126k$ whenever $m\le 2^k$.

To see this, use the affine rule for a lift by $2^t q$ after $t$
shortcuts. It keeps the odd count $a$ and increases the endpoint
by $3^a q$. As $3^a$ is odd, the left endpoint can be put in any
desired binary residue class. If the counts agree, the difference
is unchanged.

The certificate uses a transition from distance $n$ to $m$. It gives
a pair of inputs $r,r+n$ whose images after $s$ shortcuts differ by
$m$, each using $b$ odd inputs. The same pair of parity words works
for every $j\ge0$ with

$$
 n'=n+2^s j,\qquad m'=m+3^b j.
$$

Indeed, lift the right input alone by $2^s j$. To append the transition
to an existing prefix of distance $n'$, put its left endpoint in the
class $r\bmod 2^s$ and at least $r$. Both outputs then have the same
additional translation.

Start with the progression $2+\mathbb N$. At a node $m+3^b\mathbb N$
either split the progression into its three children, or give a
transition with

$$
 b\le9,\quad n>0,\quad 20n\le19m,\quad 20\cdot2^s\le19\cdot3^b.
$$

The 327 leaves cover every $m\ge2$. Lean checks the two trajectories
at each leaf by kernel reduction, then proves the statement for the
entire progression. The generator finds candidates using the offsets
$V,U$ of the left and right words and
$3^b n=2^s m+V-U$. Its search method is irrelevant to the checker.

Each backwards reduction costs at most nine odd inputs and shrinks the
distance by a factor at most $19/20$. Since $2\cdot19^{14}\le20^{14}$,
at most $14k$ reductions suffice. Reverse the reductions starting from
the adjacent inputs at time zero.

[Positive neighbours](../../ConjectureLab/CollatzGapPair.lean) ·
[Transitions](../../ConjectureLab/CollatzGapMove.lean) ·
[Partition](../../ConjectureLab/CollatzGapCover.lean) ·
[Certificate](../../ConjectureLab/CollatzGapCertificate.lean) ·
[Induction](../../ConjectureLab/CollatzGapRealize.lean)

## A difference that repeats

Suppose the left and right states are $z,w$, with respective odd
counts $a+h,a$. Track the positive difference $g=3^h w-z$.
Lifting the starts changes the two states by $3^{a+h}q,3^a q$,
so it preserves $g$. We can always choose the next parity of $z$.
The difference fixes that of $w$.

| Inputs | New imbalance | New difference |
|---|---:|---:|
| Both even | $h$ | $g/2$ |
| Left odd, right even | $h+1$ | $(3g-1)/2$ |
| Both odd | $h$ | $(3g+3^h-1)/2$ |

Fix $L\ge2$ and put $Q=2^L-3$. Choose $1\le h\le2^L$ with
$3^h\equiv1\bmod Q$. Euler's theorem supplies $h=\varphi(Q)$,
and the program takes the smallest positive exponent. Set

$$
 g=(3^h-1)/Q.
$$

It is positive, even and prime to three. One simultaneous odd step
changes it to $2^{L-1}g$. Then $L-1$ simultaneous halvings restore
$g$. Each repeat adds $L$ shortcuts and just one odd input per path.

Here is how to reach the initial pair $(h,g)$. For each positive
$g$ prime to three one can choose $1\le e\le4$ with
$3b=2^e g+1$, $3\nmid b$. First choose $e=1$ or $2$ to ensure
divisibility by three. If $3\mid b$, add two to $e$ and replace
$b$ by $4b-1$. From the state $(h-1,b)$ use one left odd step,
then $e-1$ simultaneous halvings. This gives $(h,g)$.

The inequality $3(b+1)\le16(g+1)$ bounds the size during the
backwards construction. After $h$ reductions the initial balanced
distance is at most $2^{4h}$ because $g+1\le3^h$. The previous section
therefore costs at most $504h$ odd inputs per path. Preparing the
imbalance costs $h$ more on the left. After $j$ repeats we still
have unequal counts and have made at least $Lj$ shortcuts. Thus

$$
 505\cdot2^L+j\le d \quad\Longrightarrow\quad H^*(d)>Lj. \tag{1}
$$

Only the difference repeats. Each new lift can change the two starts.
For a fixed positive state $v$ and $L\ge3$, $j$ repeats of the word
consisting of one odd input followed by $L-1$ even inputs require

$$
 2^{Lj}\mid Qv-1,\qquad 2^{Lj}<Qv.
$$

Indeed each block takes $v$ to $(3v+1)/2^L$, multiplying $Qv-1$
by $3/2^L$. Thus a fixed positive start cannot realize arbitrarily
many such blocks. For $L=2$, $v=1$ follows the familiar cycle.

[Transitions](../../ConjectureLab/CollatzGapTransitions.lean) ·
[Imbalance](../../ConjectureLab/CollatzGapImbalance.lean) ·
[Repetition](../../ConjectureLab/CollatzGapRepeat.lean) ·
[Bound (1)](../../ConjectureLab/CollatzGapLong.lean) ·
[Fixed starts](../../ConjectureLab/CollatzGapFixed.lean)

## Prescribing the first visit

Let $i$ be the time at the end of the repeated prefix. Since
$0<g<3^h$, the [affine fusion argument](fusion.md) can restore both
labels in at most $10h+6$ more shortcuts. Indeed, its distance bound
$2\cdot3^h$ is below $2^{2h+2}$ and its count correction takes at most
$7h/2$ steps. The prefix can be extended to length $s=i+10h+6$
with common odd count $p\le515h+6+j$. Reducing the new left start
modulo $2^s$ preserves the meeting at $s$ and the unequal counts at $i$.

If $517\cdot2^L+j\le d$, then $p<d$. Apply the
[common clock construction](layers.md) with $d-p-1$ extra odd
inputs after the selection step. It supplies a pair in this class
for each ordinary first-visit time

$$
 D\ge \max\{s+d+1,\ s+p+3+2\cdot3^p+7(d-p-1)\}.
$$

Both shortcut times equal $D-d$. If their shortcut paths intersected
at two different indices through $i$, they would have different
first-visit times. If they intersected at the same index, all future
states would agree and the common final odd count would force equal
counts at $i$. Both possibilities contradict the construction.
For an ordinary state $v$ use $v$ when odd and $v/2$ when even.
This is a shortcut state by index at most one greater than the ordinary
index, which proves the ordinary version.

Finally take $k=\lfloor\log_2 d\rfloor$, fix $C$ with
$2^C\ge 2(M+1)\cdot517$, and put $L=k-C$, $j=d-517\cdot2^L$.
For large $d$ each relative loss, $C/k$ and $517\cdot2^L/d$, is
at most $1/(2(M+1))$. Hence $Lj\ge Mkd/(M+1)$.

[Extension](../../ConjectureLab/CollatzGapComplete.lean) ·
[Choice of parameters](../../ConjectureLab/CollatzGapLogarithm.lean)

## Reproduction

Run from this directory.

~~~sh
python3 verify_gap.py certificate
python3 verify_gap.py distance 37
python3 verify_gap.py repeat 4 2 --short
python3 verify_late.py 4 2 --short --time 220 --expand
python3 -B -m unittest test_gap
~~~

For $L=4$ a shorter seed is $x=1575$ at $t=11$ with endpoints
$187,7$ and counts $5,2$. It has $h=3$ and $g=2$. Two repeats
give a class with low bits $161319$ at time 19. The program finishes
the prefix at time 28 with low bits $267023911$, common state 6527
and count 8. For $D=220$, $d=9$ the resulting left start is

~~~text
167200585004440993969920152675644008024986045049547461916199
~~~

The [executable construction](verify_late.py) can also evaluate
examples outside the sufficient range for $D$. After the prefix it
selects the unique least nonnegative odd position $j'$ solving
$2^{j'}\equiv2^{k'}v-3z\bmod 3^{p+1}$, where $z$ is the common state,
$v$ begins a fixed suffix to 4 and $k'$ is the available intermediate
length. This works when $j'<k'$. In the example $k'=181$, $j'=55$,
$v=4$. Direct iteration gives 211 shortcuts with nine odd inputs
on both paths. The program uses the symbolic form by default because
the number of bits required for the start can be exponential in $p$.
