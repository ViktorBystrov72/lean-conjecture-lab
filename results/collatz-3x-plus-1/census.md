# Counting exact first visits with a single period of data

Use the [shortcut map and clocks](queries.md). Let $A(k,d,y)$ count
the nonnegative $x$ for which $T^k x=y$ and $u_k(x)=d$. For $y>0$
these starts are positive. In particular

$$
A(k,d,4)=\#\{x:\text{the first clock of }x\text{ is }(k+2,d)\}.
$$

Every path to 4 ends two shortcuts before the first visit to 1, since a
path that has reached 1 stays in $\{1,2\}$. Conversely the last two
inputs of a first visit taking at least two shortcuts are 4 and 2.
The ordinary time is $k+2+d$. The shorter clocks belong to 1 and 2.

The same counts describe the inverse of a [binary block](queries.md#restarting-at-the-endpoint)
when $3^d<2y$, $y\le3^d$ and $3\nmid y$. Remove $x=2^{k-1}$ in the
case $k\ge1$, $d=1$, $y=2$.

## The recurrence and its mean

There is one source $2^k y$ when $d=0$. For $d>0$ there are no sources
at $k=0$ or when $3\mid y$. Splitting by the last input gives

$$
A(k+1,d,y)=A(k,d,2y)+[y\equiv2\bmod 3]\,A(k,d-1,(2y-1)/3).
$$

Here and below the second term is taken only on its indicated domain.
Increasing $y$ by $3^d q$ translates the entire set of sources by
$2^k q$. This follows from the binary lift of a parity word, together
with the bound $x<2^k$ for $y<3^d$. The reduced targets partition the
$k$-bit starts with $d$ odd inputs. For $d>0$ the total over the
$H_d=2\cdot3^{d-1}$ units modulo $3^d$ is $\binom{k}{d}$.
[Recurrence](../../ConjectureLab/CollatzQueryFibre.lean) ·
[Translation and mean](../../ConjectureLab/CollatzQueryMean.lean)

For $d\ge1$ and $3\nmid y$ the following pointwise bounds hold, with
negative upper indices replaced by zero.

$$
\binom{k-(3d-2)}{d}\le H_d A(k,d,y)\le\binom{k+(3d-2)}{d}.
$$

For $d=1$ the allowed odd positions have one parity. For higher
degrees the proof tracks a phase on units modulo 9. Its values on
$1,2,4,5,7,8$ are $2,3,1,1,0,2$. Doubling increases the phase by one
unless the odd parent is available and prime to 3. In that case the
phase decreases by two. In the recursion from $k+1$ to $k$ this makes
the shifted index (time plus phase) stay fixed or drop by three.
In the latter case the normalized odd branch has multiplier three,
and three applications of Pascal's identity give the two bounds.
[Phase rules](../../ConjectureLab/CollatzQueryPhase.lean) ·
[Binomial bounds](../../ConjectureLab/CollatzQueryBinomial.lean)

The mean need not be an upper bound. At $k=10,d=5,y=4$ the ratio to
the mean is $9/7$, whereas at $k=15$ with the same $d,y$ it is below
one. See [uniform relative error](sparse-counts.md) for growing $d$.

## A periodic error from the first step onward

Let $C_n(a;k,d,y)$ be the same count restricted to $x\equiv a\bmod 3^n$.
Define

$$
h_{n,d}=2\cdot3^{\max(0,n+d-1)},\qquad
\Delta_n=3^n C_n-A .
$$

For every choice of the other parameters, $\Delta_n$ is periodic in
$k$ with period $h_{n,d}$, starting at $k=0$. We do not claim this is
always the least period. If $r=k\bmod h_{n,d}$ then

$$
3^n C_n(a;k,d,y)=A(k,d,y)-A(r,d,y)+3^n C_n(a;r,d,y).
$$

In particular $r<d$ gives **exact equality** of all $3^n$ source
counts. For example at $k=162,d=3,y=4$, the 38268 starts split into
nine classes of 4252 each.

Here is the cancellation behind the period. Weight sources by

$$
f(x)=3[x\equiv a\bmod 3^{n+1}]-[x\equiv a\bmod 3^n].
$$

Let $W_d(k,y)$ be the sum of these weights over the sources. At
degree zero it is $f(2^k y)$ with period $2\cdot3^n$. If $W_d$ has
period $h=2\cdot3^{n+d}$, subtraction of the two last-step recursions
cancels the lower-degree term and gives

$$
W_{d+1}(k+h,y)-W_{d+1}(k,y)=W_{d+1}(h,2^k y).
$$

For a unit target the three successive differences sum to zero.
Indeed $2^h=1+3^{n+d+1}q$ with $3\nmid q$. Multiplying the target
successively by $1,2^h,2^{2h}$ and lifting the paths at degree $d+1$
preserves the first $n$ ternary digits of each source and traverses
all three choices for the next digit. The weights sum to zero.
For a nonunit all three sums vanish. Thus $W_{d+1}$ has period $3h$.
Finally $\Delta_{n+1}-\Delta_n=3^n W_d$ and $\Delta_0=0$.
[Weights](../../ConjectureLab/CollatzQueryWave.lean) ·
[Three turns](../../ConjectureLab/CollatzQueryThreeTurns.lean) ·
[Period induction](../../ConjectureLab/CollatzQueryPeriod.lean) ·
[Source classes](../../ConjectureLab/CollatzQueryCells.lean)

## Exact evaluation at large times

Fix $d>0$ and a positive multiple $h$ of $H_d$. Split a path of
length $k+h$ at time $k$ and let $b$ count the odd inputs up to the
split. For $b=d$ the remaining steps are even, and $2^h y\equiv y\bmod 3^d$.
For $b<d$ the $h$-step suffix runs over equally many sources in every
class modulo $3^b$, since $h_{b,d-b}=H_d$. Summing the prefix counts
over those classes gives $\binom{k}{b}$. Consequently

$$
A(k+h,d,y)-A(k,d,y)=\sum_{b<d}\frac{A(h,d-b,y)}{3^b}\binom{k}{b}.
$$

All the displayed quotients are integers. For $k=r+hq$, $0\le r<h$,
build the triangular table

$$
M_{0,b}=\binom rb,\qquad
M_{i+1,b}=\sum_{a<b}M_{i,a}\binom{h}{b-a}.
$$

Vandermonde's identity gives the successive differences of
$\binom{r+hj}{b}$ in $j$ at zero, namely $M_{i,b}$, zero for $i>b$.
Summing these polynomials yields the direct formula

$$
A(k,d,y)=A(r,d,y)+
\sum_{b<d}\frac{A(h,d-b,y)}{3^b}
\sum_{i=0}^b\binom{q}{i+1}M_{i,b}.
$$

Taking $h=H_d$ requires recurrence data only through one period.
The script uses integer arithmetic with rows indexed by target residues.
Its cost is exponential in the number of ternary digits $d+n$.
This is useful when $k$ is large at fixed $d,n$. It does not bound
the unknown odd count of an individual start.
[Path split](../../ConjectureLab/CollatzQueryConvolution.lean) ·
[Stride](../../ConjectureLab/CollatzQueryStride.lean) ·
[Newton table](../../ConjectureLab/CollatzQueryNewton.lean) ·
[Evaluation](../../ConjectureLab/CollatzQueryFormula.lean)

## Prescribing low binary digits as well

For $0\le a<2^s$ put $p=u_s(a)$ and $z=T^s a$. In the class
$x\equiv 2^s b+a\bmod 2^s3^n$, the number of paths with labels
$(s+k,p+d)$ to $y$ is exactly

$$
C_{p+n}(3^p b+z;k,d,y).
$$

Indeed $T^s(2^s v+a)=3^p v+z$ with $z<3^p$. The congruence thus
parametrizes these intermediate values bijectively. If $d=1$ and
$3\nmid y$, the count lies between $\lfloor k/(2\cdot3^{p+n})\rfloor$
and that integer plus one. At $k=2\cdot3^{p+n}$ the count is exactly
one. Taking $y=4$, **every** ordinary time $D\ge s+p+3+2\cdot3^{p+n}$
occurs as a first visit in this class. The [interval construction](layers.md)
uses this fact simultaneously for consecutive starts.
[Binary prefix](../../ConjectureLab/CollatzQueryPrefix.lean) ·
[One odd input](../../ConjectureLab/CollatzQueryOneOdd.lean) ·
[Prescribed class](../../ConjectureLab/CollatzQueryPrescribed.lean)

## Reproduction

```sh
python3 results/collatz-3x-plus-1/verify_census.py 162 3 --digits 2 --residue 7
python3 results/collatz-3x-plus-1/verify_census.py 1000000000000000000000000000000 3
python3 -B -m unittest discover -s results/collatz-3x-plus-1 -p test_census.py
```

The tests compare with forward paths, inverse trees and an independent
interpolation using several periods. See the
[library verification commands](choices.md#reproduction) for Lean.
