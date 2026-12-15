# First visits from leading ternary digits

15 December 2026 · [Integer checks](verify_trits.py) · [Lean audit](Audit.lean) · [Endpoint readings](rounding.md)

**Partial results.** For $x>0$ put $v_i=T^i(x)$, where $T(2z)=z$ and $T(2z+1)=3z+2$. Observe only the first digit of each $v_i$ written in base three, starting at index zero. Write $h(y)=\lfloor\log_3 y\rfloor$. Let $S_t$ count leading twos and $u_t$ count odd inputs among $v_0,\ldots,v_{t-1}$.

* Two leading twos four shortcuts apart recognize a visit to the final part of the orbit. The earliest such pair gives the exact first visit time from the digits and $h(x)$, with three small exceptions handled separately.
* A high count of twos without that pair certifies a cycle avoiding 1. A finite trace can also leave the answer open.
* A hypothetical counterexample has the same first **12,078** observations and any prescribed finite number of initial parities as some starts reaching 1 at **each sufficiently late ordinary time**. The threshold can depend on the observations and the number of parities.

This does not establish that a counterexample exists or that every positive orbit visits 1.

## Two observations and a clock

Write $P(y)=3^{h(y)}$ and $b(y)=\mathbf1_{y\ge2P(y)}$. Direct comparison with the neighbouring powers of three gives

$$
 h(Ty)+1=h(y)+b(y)+(y\bmod 2),\qquad
 h(v_t)+t=h(x)+S_t+u_t. \tag{1}
$$

A leading two is followed by a one. Two leading ones force a two next. Thus two twos four steps apart force the word `21212`. Suppose $x$ and $y=T^2x$ both start with two. Splitting on the parities of the two inputs gives $4y<9P(y)$ and $8P(x)\le3x+2$. Applying the latter bound to the next pair in `21212` gives $8P(y)\le3y+2$. The inequalities imply $P(y)=1$ and $y=2$. The two-step preimages of 2 are 2 and 8, and both pass. Consequently

$$
 b(x)=b(T^4x)=1 \quad\Longleftrightarrow\quad x\in\{2,8\}.
$$

An orbit visits 1 if and only if this pair occurs somewhere. The ordinary first times of $1,2,4$ are $0,1,2$. For every other start that visits 1, the last three shortcuts are $8,4,2,1$. Thus the **first** pair starts at $v_s=8$. By (1) the shortcut time $t$, odd count $d$ and ordinary time $D$ of the first visit are

$$
 t=s+3,\qquad d=s+1-S_s-h(x),\qquad D=2s+4-S_s-h(x).
$$

| $x$ | $h(x)$ | $s$ | $S_s$ | $t$ | $d$ | $D$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 1 | 0 | 0 | 3 | 0 | 3 |
| 27 | 3 | 67 | 24 | 70 | 41 | 111 |
| 993 | 6 | 58 | 21 | 61 | 32 | 93 |
| 1723519 | 13 | 346 | 127 | 349 | 207 | 556 |

This is a decoder. Reading through $s+4$ requires one more shortcut than the first visit itself.

[Rank](../../ConjectureLab/CollatzTritStep.lean) · [Pairs](../../ConjectureLab/CollatzTritMarker.lean) · [Clock](../../ConjectureLab/CollatzTritArrival.lean) · [Two observations](../../ConjectureLab/CollatzTritTwo.lean)

## A cycle certificate

With natural logarithms define
$$
 G_t=t\log2+(S_t-t)\log3,\qquad
 E_t=\log\frac{2^t v_t}{x3^{u_t}},\qquad
 \phi(y)=\log y-h(y)\log3 .
$$
Then (1) gives $G_t=E_t+\phi(x)-\phi(v_t)$ with $0\le\phi<\log3$. The error $E_t$ is nonnegative. A simple segment whose inputs all exceed 1 satisfies $2E_t<\log3$ by the [endpoint estimate](rounding.md). Every such segment therefore satisfies
$$
 2^{2t}3^{2S_t}<3^{2t+3}. \tag{2}
$$

An escaping orbit satisfies (2) for all $t$. Conversely a repeated positive orbit has a lap of length $p>0$ with $d$ odd inputs and $3^d<2^p$. Each full lap adds $p\log2-d\log3>0$ to $G$, so (2) eventually fails.

A positive orbit enters a cycle avoiding 1 **if and only if** some $t$ violates (2) and there is no pair starting at any $i\le t$. This uses observations through $t+4$. Indeed a visit to 1 at $j<t$ would give a pair starting at $j+1$. Hence the failure forces two equal inputs strictly before $t$. The repeated part avoids 1. In the other direction a cycle avoiding 1 never has the pair and its repeated laps force the violation. This is a finite witness when found. No positive witness is known here.

[Drift](../../ConjectureLab/CollatzTritDrift.lean) · [Finite certificate and escape](../../ConjectureLab/CollatzTritCycle.lean)

## Which words allow arbitrarily late arrivals?

Fix a realized word of $N\ge1$ observations. Call it extendible if arbitrarily large positive starts have this word. In Lean `Broad n x` refers to the observations at indices $0,\ldots,n$ with $N=n+1$.

At any fixed leading position $b\ge N$ define
$$
 W_i=3^{b-i+S_i}2^i,\qquad 0\le i\le N.
$$

The complete interval of starts with that word and that position is
$$
 [\max_i W_i,\ 3\min_i W_i)\cap\mathbb Z. \tag{3}
$$

Indeed whenever $2^i\le y$, the leading digit at time $i$ is the leading digit of $\lfloor y/2^i\rfloor$. The binary and ternary truncations agree by $\lfloor T^i y/3^{u_i(y)}\rfloor=\lfloor y/2^i\rfloor$. On $[W_i,3W_i)$ the boundary between the two digits is $2W_i$. The next weight is $2W_i$ for a two and $2W_i/3$ for a one. Intersecting the successive intervals gives exactly (3). Its endpoints scale by three as $b$ increases.

It suffices to have **one** realization $y\ge 2^{N-1}$. Appending any number of arbitrary lower ternary digits to $y$ preserves the observations, by the same truncation identity. Hence failure of extendibility forces every realization below $2^{N-1}$. Each realized four-digit word is extendible. Of the seven realized five-digit words only `21212` fails. The other six are realized by $16,18,24,27,32,36$. Thus span four, including both end observations, is minimal for a positive arrival certificate from the observation string alone **if a nonterminating orbit exists**, as the construction below shows.

Since $\log W_i=b\log3+G_i$, the interval is nonempty exactly when the range of $G_i$ has width less than $\log3$. On every subword the drift is strictly greater than $-\log3$. Consequently failure is equivalent to a subword of length $t$ with $G_t\ge\log3$, measuring drift from that subword's start. The first nonextendible prefix has length 54 for 27 and length 333 for 1723519. In both cases the shortest subword witnessing failure within that prefix has length 46 and ends at its right edge.

[Truncation](../../ConjectureLab/CollatzTritPrefix.lean) · [Short words](../../ConjectureLab/CollatzTritSharp.lean) · [Exact interval](../../ConjectureLab/CollatzTritInterval.lean) · [Subwords](../../ConjectureLab/CollatzTritSpacing.lean)

## Prescribing a time and a residue

Fix $M>0$, any residue $R$, and a width $L+1$. For an extendible word there is a constant $C$ such that for every $m\ge0$ and every $D\ge C+9m$ there are at least $2^m$ disjoint intervals of this width. Their left endpoints are $R\bmod M$. Every member of every interval has the word and the same first-visit clock $(t,d)$ with $t+d=D$. For $M=2^k$ and $R=x$, the left endpoints share the first $k$ shortcut parities of $x$, and the [same comparison](../../ConjectureLab/CollatzTritHorizon.lean) holds after adding any $i\le L$ to both.

Conversely, realizations at every sufficiently late first-visit time imply extendibility, since a bounded set of starts allows only finitely many first times. Thus (3) also decides this question. Furthermore there exists $J$ such that for every $D\ge J$ we can place at least $2^{-J}$ times the size of the whole first-visit layer as disjoint intervals with these observations and residue. Here only $D$ needs to be common to the different intervals.

### Construction

Choose an integer $z\ge2^{N-1}$ realizing the word. We prescribe the ternary head $z$ by requiring $\lfloor x/3^b\rfloor=z$. First work with paths to any $y$ prime to three and let $D'$ be their ordinary time. For the first visit use $y=4$ and $D'=D-2$. All paths to 4 give first visits two shortcuts later.

Take a [synchronized prefix](fusion.md) of $s$ shortcuts and $p$ odd inputs for width $L+M$, and put $k=2\cdot3^p$. A [bounded head selection](../../ConjectureLab/CollatzTritPlacement.lean) gives a constant $K$ such that for any $y>0$ and $n\ge K$ there are $i\le K$ and $a$ with
$$
 \lfloor 2^{n-i}y/3^a\rfloor=3z+1 .
$$
This follows by applying the bounded leading-word result to $2^ny$, whose first $i$ shortcuts are halvings.

Set $n=D'-(p+1+m)$ and take the indicated $i$. Use
$$
 j=m+i,\quad d=p+1+j,\quad u=s+k+6j,\quad t=n-i.
$$
If $D'\ge s+k+3(p+1)+9K+3z+2+9m$, then $t+d=D'$ and $t\ge u+2d+3z+2$. Put $Y=2^{t-u}y$. The [inverse construction](layers.md) gives $2^j$ disjoint intervals all reaching $Y$ in $u$ shortcuts with $d$ odd inputs. Each member $x$ satisfies
$$
 |2^uY-3^dx|<2^u3^d\le3^a .
$$
The strict bound is the truncation identity. For the second, use $(3z+2)3^a>2^ty$ and $2^{3z+2}\ge3z+2$. The extra central digit in $3z+1$ now ensures $\lfloor x/3^{a-d+1}\rfloor=z$ for every member. Finish with $t-u$ halvings. Sliding each left endpoint by at most $M-1$ gives the required residue while retaining width $L+1$.

For the proportion, use this construction once at a fixed ordinary time $C'$ for each target prime to three in layer $A+9$. The resulting intervals cannot intersect for different targets since one ordinary input has just one output at time $C'$. There are at least as many such targets as members of layer $A$, and layer $A+9+C'$ has at most $2^{9+C'}$ times as many members as layer $A$. Take $J=9+C'$.

If any positive start misses 1, a later target prime to three also misses 1. Routing to that target gives arbitrarily distant intervals of every prescribed width, word and residue **all** of whose members miss 1. For any fixed such choice, Collatz is equivalent to having at least one member visiting 1 in every sufficiently distant matching interval. This reduction leaves the universal assertion open.

[Routing](../../ConjectureLab/CollatzTritRouting.lean) · [Layer proportion](../../ConjectureLab/CollatzTritLayers.lean) · [Word clocks](../../ConjectureLab/CollatzTritWords.lean) · [Reduction](../../ConjectureLab/CollatzTritReduction.lean)

## How long a word must be extendible?

For a failed subword of length $t>0$, put $d=t+1-S_t$ and $g=t\log2-d\log3$. Then $0<g<E_t$ by the drift formula and distinctness of the powers of two and three. For every input $v$ its error increment $e$ satisfies
$$
 e\le 1/(3v),\qquad 4e\le 2/v-1/T(v).
$$
The even case is immediate. In the odd case use $e=\log(1+1/(3v))\le 1/(3v)$.

If the minimum input of the full word is $m$, then $3mg<t$. The [two-logarithm bounds](approximations.md) give $3m<16N^{16}$, and for $N<2^{2049}$ also $(3m)^2<256N^5$. In particular on an escaping orbit, for each fixed $N$, every sufficiently late word of length $N$ is extendible. The converse holds because repeated laps yield unbounded drift starting at every return to the same state.

### A sharper finite range

Set $H=3145728$. If all inputs are at least $H$, any two in a block of 19 have ratio at least $41/39$ when ordered by size. For a time difference $1\le r<19$ and any odd count $j$, $|r\log2-j\log3|\ge0.052$. The correction is at most $18/(3H)$ and $\log z\le z-1$ bounds the log of a ratio $z<41/39$ by less than $2/39$. The reciprocals therefore sum to at most $\sum_{j=0}^{18}(39/41)^j/H<38/(3H)$. Summing over full blocks and at most 18 remaining terms, then telescoping the second inequality for $e$, gives
$$
 4H E_t\le 2t/3+7 .
$$
For $t<12079$ any positive $g$ satisfies the reverse strict inequality $4H g>2t/3+7$. Indeed the determinant of $(11025,6956)$ and $(1054,665)$ is one. Their logarithmic gaps are at least $585/10^6$ and strictly negative, respectively. Write
$$
 (t,d)=A(11025,6956)-B(1054,665).
$$
Positivity forces $A\ge1$ and $t<11025+1054$ forces $B\ge0$. Now $t\le11025A$ and $g\ge585A/10^6$, as required.

Hence every word of at most **12,078** observations on such a segment is extendible. Any failure at length $N\le12078$ forces a visit to 1 by shortcut $N-1+9169$ by [finite descent](rounding.md). This also excludes positive cycles avoiding 1 of fewer than 12,079 shortcuts, since on a lap the positive gap equals $E_t$.

For a segment with every input at least $2^{69}$, the same argument with $3\cdot 2^{69} E_t\le t$ and the adjacent pairs $(10439860591,6586818670)$, $(103768467013,65470613321)$ gives **114,208,327,603** observations. The first gap is at least $10^{-11}$ and the second is negative, certified by a 96-bit enclosure for $\log_2 3$. Applying this larger result to every orbit missing 1 requires the explicit hypothesis that all positive starts below $2^{69}$ reach 1. This is within [Barina's computational range](README.md#how-far-the-computation-reaches). The external verification is not part of the Lean proof.

[One-step error](../../ConjectureLab/CollatzTritError.lean) · [Power bounds](../../ConjectureLab/CollatzTritFloor.lean) · [Separation](../../ConjectureLab/CollatzTritSeparation.lean) · [Packing](../../ConjectureLab/CollatzTritPacking.lean) · [Gap](../../ConjectureLab/CollatzTritBound.lean) · [Horizon](../../ConjectureLab/CollatzTritHorizon.lean) · [Higher floor](../../ConjectureLab/CollatzTritLarge.lean)

## Reproduction

```sh
cd results/collatz-3x-plus-1
python3 -B verify_trits.py --budget 350 8 27 993 1723519
python3 -B verify_trits.py --word 12121
python3 -B verify_trits.py --word 21212
python3 -B verify_trits.py --arrange 16 205 3 4 3 1
python3 -B -m unittest test_trits
```

For `12121` the interval at position 5 is $[432,486)$. For `21212` it is empty. The last construction requests head $16=121_3$, time 205, width 3, four intervals and left endpoints congruent to 1 modulo 3. Every member has the first five observations `12121` and clock $(199,6)$. The tests replay all twelve ordinary trajectories. The finite construction routine searches a limited set of synchronized prefixes. Failure to find an interval there does not prove impossibility.
