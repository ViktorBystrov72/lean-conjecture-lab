# The first pair to merge in any six consecutive Collatz starts

For each $x\ge8$, there is a **unique unordered pair** in $x,\ldots,x+5$
that first agrees in both position and odd count. The date, the two starts,
the accumulated counts and the common value all have closed formulas.
Only the common value in one case needs a power of three.

Use $T(2a)=a,\ T(2a+1)=3a+2$. A label at date $t$ consists of
$T^t y$ and the number of odd inputs before that date. Equality is
permanent. At a merger of count $a$, exactly $t+a$ ordinary operations
have been applied to each start. The common value exceeds two. Hence
neither start has already reached one. Their first-visit clocks agree
if they ever reach one, and neither succeeds if either fails. This
gives no convergence criterion for the other four starts.

[Formula and examples](verify_six_clock.py) · [Tests](test_six_clock.py) ·
[Proof of the date](../../ConjectureLab/CollatzSixClock.lean) ·
[Uniqueness](../../ConjectureLab/CollatzSixUnique.lean) ·
[Longer intervals](six-neighbours.md)

## Direct evaluation

In the table $v_2(w)$ counts the trailing binary zeroes of $w>0$.
All rows are disjoint. The column $V$ gives the common value.

| Condition | Auxiliary data | Pair | $t$ | $a$ | $V$ |
|---|---|---|---:|---:|---:|
| $x\bmod8\le4$ | $k=\lfloor x/8\rfloor$ | $8k+4,8k+5$ | 3 | 1 | $3k+2$ |
| $x\bmod16\in\{5,6,7\}$ | $z=\lceil x/8\rceil$ | $8z,8z+2$ | 4 | 1 | $(3z+1)/2$ |
| $x\bmod16\in\{14,15\}$ | $z=\lceil x/8\rceil$ | $8z+2,8z+3$ | 4 | 2 | $(9z+4)/2$ |
| $x\bmod16=13$, $z$ odd | formula below | $x,x+1$ | $n+2$ | $n-1$ | $(3z+1)/2$ |
| $x\bmod16=13$, $z$ even | formula below | $x+1,x+2$ | $n+2$ | $n$ | $(9z+4)/2$ |

In the last two rows put
$$
 n=v_2(x+3),\qquad c=(x+3)/2^n,\qquad z=(3^{n-2}c-1)/2 .
$$
Even there, the choice of pair needs only $c\bmod4$ and $n\bmod2$,
since $3^{n-2}\equiv(-1)^n\bmod4$.

The ordinary step count in the table is for the indicated pair.
The time minimized over the six starts is **shortcut time with both
coordinates equal**. A first equality of positions alone, or a
comparison at equal ordinary time with different odd counts, is a
different question.

## Why there is just one pair

The [six-neighbour argument, §2](six-neighbours.md) proves the date.
Here is a short way to verify uniqueness as well. At depth $s$,
the input $2^s k+i$ has the count $a$ of $i$ and the position
$3^a k+T^s i$. At $s=2,3,4$ one has $0\le T^s i<3^a$ for $0\le i<2^s$
by the [affine bound](../../ConjectureLab/CollatzMeetings.lean).
Thus equal labels force equal quotient blocks. There are no duplicate
labels at depth two. At depth three the only one is $4,5$ in each
octet. At depth four the equal pairs in a block of sixteen are
$$
 (2,3),\quad(4,5),\quad(8,10),\quad(12,13).
$$
For the second and third rows of the table just one of these pairs
is in the six starts. Substitution gives $a,V$ in each case.

For $x+3=2^n c$, $n\ge4$, encode a label $(a,Y)$ at date $n+1$ by
$(a,b)$ with $b=2Y+1-3^a c$. From left to right the first four
codes are
$$
 (n-2,0),\quad(n-1,0),\quad(n,0),\quad(1,2).
$$
For $n=2m$ the remaining two are $(m,2),(m+1,8)$, and for
$n=2m+1$ they are $(m+2,8),(m,2)$.
[The code calculation](../../ConjectureLab/CollatzSixCode.lean)
uses the odd run on the left and the alternating $1,2$ cycle on
the right. As $m\ge2$, all six codes differ. This excludes every
earlier merger.

At a first merger the two preceding parities must differ. Within
each branch $T$ is injective. If $Y$ is the odd predecessor and
$Y'$ the even one, then $Y'=3Y+1$ and $a'=a+1$. Thus $b'=3b$.
Among $0,2,8$ this forces $b=b'=0$. Only consecutive counts in
the first three codes are possible. Their positions are
$z,3z+1,9z+4$. If $z$ is odd the first two merge. If $z$ is even
the last two merge. In either case their common input to the
remaining trajectory exceeds two. This proves the last two rows.

## Sharp consequences

For $t\ge5$, **all six labels still differ at date $t$** exactly when
$$
                        2^{t-1}\mid x+3 .
$$
In particular the first merger may be arbitrarily late. For seven
consecutive starts a merger always occurs by date four, since the
two overlapping six-start windows cannot both have their left
endpoint congruent to 13 modulo 16. The bound four is attained
at $x=13$, whose seven inputs miss the aligned pair at date three.
More generally, for every length at least seven the date is three
if the interval contains a pair $8k+4,8k+5$, and four otherwise.
Every interval of length at least nine has such a pair.

The lower threshold and distance are also tight. The ordinary
first times at $7,\ldots,12$ are $16,3,19,6,14,9$. At $23,\ldots,28$
they are $15,10,23,10,111,18$. Thus distance one would fail already
at 23. The finite exclusions and the waiting condition are in
[SixThreshold](../../ConjectureLab/CollatzSixThreshold.lean).
The Lean results prove the existence, date, uniqueness, clock
transfer and bounds. The table is a direct evaluation of the proof.
The Python implementation is tested separately.

## Examples

```sh
python3 verify_six_clock.py 13
python3 verify_six_clock.py 11964567888947214024701
python3 verify_six_clock.py 11964567888947214024703 --date-only
python3 -m unittest test_six_clock
```

For 13 the pair $14,15$ reaches 20 after six shortcuts, including
four odd inputs. With $X=11964567888947214024703$, the window starting
at $X-2$ gives the pair $X-2,X-1$ at date 52, count 49 and value
$635738810563613903446644225923$. The window starting at $X$ gives
$X+3,X+4$ at date four. In fact none of the six overlapping windows
containing $X$ selects $X$ itself. The [first-visit certificate for
$X$](quarter-grid.md) uses a separate calculation.
