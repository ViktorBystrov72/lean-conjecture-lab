# Reading the first visit from shortcut endpoints

For a positive integer $x$ let $T$ halve even inputs and send odd inputs to
$(3x+1)/2$. Write $u_s(x)$ for the number of odd inputs among the first
$s$ steps. A first visit to 1 at shortcut time $t$ with $d=u_t(x)$ has
ordinary time $D=t+d$. These are the two entries of `Clock` and the
time in `Arrival` respectively.

The [terminal residue bound](residue.md) gives

$$
s_x(j)=\lceil\log_2(x3^j)\rceil,\qquad t=s_x(d),\qquad
D=\lceil\log_2(x6^d)\rceil.
$$

Below we give two ways of finding $d$ from endpoints alone. Both use
finite orbit evaluations. Neither supplies a universal upper bound on
the first visit. The [inverse count](census.md) answers a different
question, how many starts have a given pair $(t,d)$.

## Testing a guess

Evaluate $T^{s_x(j)}(4x)$. The result has the following interpretation
even if reaching 1 is in doubt.

| Endpoint | Meaning |
| --- | --- |
| $4$ | The first visit exists and $d=j$. |
| $1$ or $2$ | The first visit exists and $d<j$. |
| Anything else | Every first visit would have $d>j$. |

The two extra halvings from $4x$ keep the last $4,2,1$ visible at times
$t,t+1,t+2$. The time of the 4 is unique, all later endpoints are at
most 2, and $s_x$ is strictly increasing. If $x$ never visits 1, neither
does $4x$, so none of these small endpoints can occur. For example the
first four tests at $x=3$ return $3,8,4,1$.
[Marker proofs](../../ConjectureLab/CollatzQueryMarker.lean)

An alternative uses $y=T^{s_x(j)}(x)$ and changes the guess by

$$
J_x(j)=j+\left\lfloor\log_3\left\lfloor 3y/2\right\rfloor\right\rfloor .
$$

Start at $j=0$. If the orbit has clock $(t,d)$ and $j\le d$, then

$$
J_x(j)\le u_{s_x(j)}(x)\le\min(d,J_x(j)+1).
$$

Indeed, with $s=s_x(j)$ and $u=u_s(x)$ the affine lower bound gives
$3^u<2y3^j$, and the residue estimate before the first visit gives
$2^s y<2x3^u$. The resulting upper bound on $y$ gives the left inequality
after rounding. The same sandwich without the $d$ bound holds on
escaping orbits. The increment vanishes precisely at $y=1$. Thus the
iteration stays below or at $d$, and reaches it in at most $d$ updates
when a visit exists. If the orbit never visits 1, every endpoint is at
least 16384 by the finite small-start proof and every increment is at
least 9. A finite run of large increments does not establish nonarrival.
[Bounds](../../ConjectureLab/CollatzQuerySandwich.lean) ·
[Iteration](../../ConjectureLab/CollatzQueryIteration.lean)

## Restarting at the endpoint

Put $w(x)=\lceil\log_2 x\rceil$ and $G(x)=T^{w(x)}(x)$. A block begins
at $x$ and ends at $y=G(x)$. Its odd count $a$ is recoverable exactly,

$$
3^a<2y,\qquad y\le3^a,\qquad 3\nmid y,\qquad
a=\lfloor\log_3(2y)\rfloor .
$$

The strict lower bound follows from $2^{w(x)}<2x$ and the affine
formula. If $x<2^{w(x)}$, the usual binary block bound gives $y<3^a$.
A power of two gives $y=1$ with $a=0$. For $a>0$ the last odd step
and subsequent halvings ensure $3\nmid y$. This argument uses no
assumption on the continuation.

Conversely, a path of length $k$ and odd count $a$ to such a $y$
has $w(x)=k$ except when $k\ge1$, $x=2^{k-1}$ and $y=2$. In that case
the last step was $1\to2$. The displayed bands are exactly the image
of $G^n$ on positive starts for every $n\ge1$. For a point in a band,
the inverse construction gives a source prime to 3. Using $G(2z)=G(z)$,
one can take arbitrarily large such sources in the bands themselves.
[Block bounds](../../ConjectureLab/CollatzQueryBlock.lean) ·
[Exact range](../../ConjectureLab/CollatzQueryRange.lean)

Write $x_i=G^i(x)$ and $a_i=\lfloor\log_3(2x_{i+1})\rfloor$.
The elapsed shortcut time and accumulated odd count after $n$ blocks are

$$
t_n=\sum_{i<n}w(x_i),\qquad d_n=\sum_{i<n}a_i .
$$

A block cannot skip the first visit since reaching 1 from any current
state takes at least its width in shortcuts. At $x_n=1$ the first
clock is $(t_n,d_n)$, including the case of additional zero-length
blocks at 1. A repeated endpoint away from 1 certifies a nontrivial
positive cycle. An injective infinite sequence of endpoints is
equivalent to escape.
[Clock and repetition](../../ConjectureLab/CollatzQueryClock.lean)

## An ordinary time budget

Given an ordinary deadline $B$, reject if $x>2^B$. Otherwise set

$$
L=\left\lfloor\log_6\left\lfloor2^B/x\right\rfloor\right\rfloor,\quad
b=\lfloor\log_3(L+1)\rfloor,\quad
N=1+\left\lfloor\frac{2L+3^b-1}{2(b+1)}\right\rfloor .
$$

There is a visit by $B$ **if and only if** $x_N=1$ and $d_N\le L$.
One may stop as soon as the endpoint is 1 or the count exceeds $L$.

To see why, suppose a first visit exists and $x_n\ne1$. Then
$x_2,\ldots,x_{n+1}$ are distinct. For $r\ge0$, each $a_i\le r+1$
with $i<n$ gives $x_{i+1}\le3^{r+1}$. Removing powers of two preserves
its successor. There are only $3^r$ odd units modulo 3 in that range,
one per triple $3q,3q+1,3q+2$. Thus at most $3^r$ labels can be this
small. All labels are positive. Summing the lower bounds on the
counts above levels $0,\ldots,b$ gives

$$
2n(b+1)+1\le 2d_n+3^b.
$$

This is impossible for $n=N$ if $d_n\le d\le L$. Conversely a visit
at the sampled endpoint supplies the first clock and $x6^{d_N}\le2^B$.
[Counting small labels](../../ConjectureLab/CollatzQueryPacking.lean) ·
[Summation](../../ConjectureLab/CollatzQueryBudget.lean) ·
[Deadline theorem](../../ConjectureLab/CollatzQueryDeadline.lean)

The bound $N\le 1+3L/(2(b+1))$ counts endpoint observations. Computing
the endpoints still costs work. With early stopping the total number
of shortcuts is at most $w(x)+2L$, since $w(x_{i+1})\le2a_i$.

| $x$ | $B$ | $L$ | $N$ | Blocks to 1 | $t$ | $d$ | $D$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 27 | 111 | 41 | 14 | 9 | 70 | 41 | 111 |
| 1723519 | 556 | 207 | 50 | 20 | 349 | 207 | 556 |

For 27 the successive endpoints are $71,137,395,566,3644,650,53,8,1$.
The [Lean examples](../../ConjectureLab/CollatzQueryExamples.lean)
check both rows. To reproduce the calculations from the repository root,

```sh
python3 results/collatz-3x-plus-1/verify_queries.py 27 111
python3 results/collatz-3x-plus-1/verify_queries.py 1723519 556
python3 -B -m unittest discover -s results/collatz-3x-plus-1 -p test_queries.py
```

The script reports failure only through the specified deadline.
See the [library verification commands](choices.md#reproduction) for
the proof audit.
