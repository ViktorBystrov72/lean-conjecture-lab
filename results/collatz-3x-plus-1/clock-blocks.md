# Consecutive starts with one exact Collatz clock and local certificates

Use $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. Write $u_L(x)$
for the number of odd inputs in the first $L$ applications of $T$.
Each odd input contributes one extra step in ordinary Collatz time.
Write $R=4/3$. All unmarked logarithms are natural.

## Result

Fix any $A>0$ and put $W=\lfloor d^A\rfloor$. For every sufficiently
large integer $d$ there are
$$
 \gg R^d/\sqrt d
 \tag{1}
$$
different integers $x$ such that **every** member $z$ of
$[x,x+W)\cap\mathbb Z$ satisfies the following conditions.

* $(15/16)R^d<z<R^d$, so $\lceil\log_R z\rceil=d$.
* Its first arrival at 1 is at exactly $2d$ shortcuts with $d$ odd
  inputs, hence at $3d$ ordinary steps.
* Every interval of $\ell$ shortcuts up to that arrival, with $r$
  odd inputs, satisfies
  $$
    |2r-\ell|\le C_A\big(\sqrt{\ell\log(d+2)}+\log(d+2)\big).
    \tag{2}
  $$
  Thus the [parallel test](balanced-clock.md) with jump bound
  $\lceil C'_A\log(d+2)\rceil$ certifies the time.

We count left endpoints. The blocks can overlap. Greedy packing gives
$\gg R^d/(W\sqrt d)$ disjoint blocks. There cannot be a common
coprimality condition for every member of a long block. Any class
modulo three may be prescribed for the left endpoint.

The polynomial scale of $W$ is necessary when the constant in (2)
is fixed. A block of length $2^h$ contains an integer congruent to
$-1\bmod 2^h$. Its first $h$ inputs are odd, as follows from
$T(v)+1=3(v+1)/2$ on odd inputs. In the range of (1),
$h\le d\log_2 R<2d$. Applying (2) at $\ell=r=h$ gives
$h=O_{C_A}(\log(d+2))$. The one-sided contraction condition in
the parallel test likewise fails on an initial all-odd interval of
length equal to the jump bound. This last observation concerns the
sufficient condition, not necessity for the test itself.

## 1. Selecting at a longer binary prefix

We use the construction and notation in [Exact Collatz clocks with
control of every subinterval](local-clocks.md), cited below as LC,
and [Mixed moduli](mixed-moduli.md), cited as MM. In particular
$y$ is any positive integer prime to three, $|t-2d|\le C_0\sqrt d$,
and $v,y'$ are given by LC (18). Choose
$$
 L=\left\lfloor\frac{d}{\log^2(d+2)}\right\rfloor,\qquad
 D=\frac{\sqrt d}{\log^{1/4}(d+2)} .
$$

For $0\le r<2^L$, put $u=u_L(r)$ and retain the class only if
$|2u-L|\le D$. In this class use exactly the construction of LC §4
with this larger $L$. More explicitly, put
$$
 n=d-u-1,\qquad s=t-L-v .
$$
Use the selected length-$n$ reverse words of total $s$ at $y'$
whose inverse endpoint $z$ is integral and congruent to $T^L(r)$
modulo $3^u$. Put $x=r+2^L(z-T^L(r))/3^u$. Let $\mathcal U_{d,t}(y)$
be the union of these starts over the retained classes. This family
has no local restrictions on the first $L$ steps beyond their total
odd count. For a positive start its membership is determined by
$$
  (u_L(x),T^L(x)).
  \tag{3}
$$
Indeed the total cutoff and $n,s$ are determined by the label. The
second coordinate must be the endpoint of a selected word, and the
extra congruence at that endpoint holds automatically by LC (19).

For large $d$ the initial steps and the omission of the ordinary
intermediate states preserve first arrival from strictly above at
$t,d$ and the bound
$$
 0<y-3^d2^{-t}x<1/16.
 \tag{4}
$$
To verify the estimates that change in LC §4, the multiplier from
layer $L$ to the end is at most
$\exp(-d\log R+O(\sqrt d+L))$, while $T^L(r)$ and the initial
affine correction are at most $\exp(O(L))$. Since $L=o(d)$, the
start is positive, its initial correction contributes $o(1)$ to (4),
and $x/2^L>y$ uniformly. The word part is unchanged. In particular,
the discrepancy bound (2) holds on every subinterval after layer $L$
with an absolute constant.

Define
$$
 N_{d,t}(y)=c(y)\frac{2^t}{3^d\sqrt d}
        \exp\left(-\frac{(t-2d)^2}{4d}\right)
$$
with the same $c(y)$ as in LC (4). For **every** retained $r$,
$$
 |\mathcal U_{d,t}(y)\cap(r\bmod2^L)|
     =(1+o(1))2^{-L}N_{d,t}(y).
 \tag{5}
$$
For every union $\mathcal V$ of these intersections, every odd
$Q\le\exp(\kappa d)$ and every $a\bmod Q$,
$$
 |\mathcal V\cap(a\bmod Q)|
 =\frac{|\mathcal V|}{Q}(1+O(d^{-4})).
 \tag{6}
$$
Here and in (5) the bounds are uniform, with $C_0$ fixed. Take the
absolute constant $\kappa>0$ small enough in advance.

For clarity, the estimates still hold although $L$ now grows faster
than $\log d$. Write $Q=3^b M$ with $(M,6)=1$. In each full binary
class use MM (13) twice, at $h=u$ with no extra coprime modulus and
at $h=u+b$ with factor $M$. We have $u\le L=o(d)$, $n/d\to1$ and
$$
 s-2n=t-2d+2u-L+2-v=t-2d+o(\sqrt d).
$$
Thus $h+\log M\le c_4 n$ in that estimate after reducing $\kappa$,
and the required clock window holds with a slightly larger fixed
constant. In both cases the coarser function $G^{n,s}_{m_*}$ is
evaluated above $y'\bmod3^n$, so its value is common and bounded
below. The ratio of the counts gives (6). For $Q=1$ the count is
$(g(y')+o(1))\pi_n(s)2^s/3^{n+u}$, where $n+u=d-1$ and $s=t-L-v$.
The central estimate LC (6) gives (5). In particular the larger $L$
does not change the leading constant. For this argument to work,
the restriction $|2u-L|=o(\sqrt d)$ is useful.

## 2. Most left endpoints work

For a uniform class modulo $2^L$, the first $L$ input parities are
independent fair bits. Each already specified segment of $j$ parities
determines one class modulo $2^j$. Its two lifts give opposite next
parities by the odd coefficient $3^{u_j}$ in LC (19). This proves the
assertion inductively. It applies separately to every $x+i$, since
translation permutes classes, with no independence between translates
assumed. The removed total-count classes have probability
$$
 \le 2\exp(-D^2/(2L))=O_B(d^{-B})
$$
for every fixed $B>0$ by the exponential moment bound for fair signs.
We will also use this simple estimate on each interval. For a sum of
$\ell$ independent fair signs, the exponential moment is
$(\cosh v)^\ell\le\exp(\ell v^2/2)$, so the two-sided tail at $w$
is at most $2\exp(-w^2/(2\ell))$.

Call a low class good if it is retained and meets two conditions.

1. All $W$ translates from $x$ through $x+W-1$ have the same label (3).
2. Each translate satisfies (2) on all intervals inside its first
   $L$ shortcuts.

For the first condition use the repository's [synchronization
estimate](synchronization.md), specifically
[Synchronization.sharp_order](../../ConjectureLab/CollatzSyncRate.lean).
The proportion failing is at most
$$
 2^{198}\lceil\log_2 W\rceil/\sqrt{L+1}=o(1).
$$
This includes blocks that cross the boundary of a binary period.
For the second condition, the sign bound and a union over at most
$W L^2$ choices give $O_B(d^{-B})$ for any chosen fixed $B$ after
increasing $C_A$. This is the sole dependence of the interval constant
on the exponent of the width.

The same $1-o(1)$ success probability holds after specifying any
$b_0\le H\log_2(d+2)$ low bits of the left endpoint, for fixed $H$.
For the synchronization bound use
[Synchronization.prefix_rate](../../ConjectureLab/CollatzSyncPrefix.lean)
with $n=\max(1,2b_0,b_0+\lceil\log_2 W\rceil)$. For the sign
bounds, conditioning can cost at most $2^{b_0}$, absorbed by choosing
$B>H+2$ in advance. The interval constant then also depends on $H$.

Let $\mathcal B_{d,t}(y)$ be the subfamily of $\mathcal U_{d,t}(y)$
with good low classes. Its left endpoints in each class
$a\bmod 2^{b_0}Q$ have cardinality
$$
 (1+o(1))\frac{N_{d,t}(y)}{2^{b_0}Q},
 \qquad Q\le\exp(\kappa d)\text{ odd}.
 \tag{7}
$$
Indeed sum (5) over the good classes matching the required low bits,
then use (6) and the Chinese remainder theorem. Every member of the
block belongs to $\mathcal U_{d,t}(y)$ by (3), so has the same clocks
and satisfies (4). Intervals crossing layer $L$ are controlled by
adding the two bounds on the two sides and using
$\sqrt a+\sqrt b\le\sqrt{2(a+b)}$. This proves (2) with an adjusted
constant. Take $y=1,t=2d$ to obtain (1).

## 3. An unconditional consequence for large prime factors

Take $X=R^d$, $y=1$, $t=2d$, $W=d^2$. Among the starts with the
clocks and certificates of (1) there are
$$
 \gg X/d^{3/2}
 \tag{8}
$$
distinct squarefree numbers with at most two prime factors, all
exceeding $X^{1/8}$. Each is either prime or the product of two
distinct large primes.

We use [K. Matomäki, *Almost primes in almost all very short
intervals*, Journal of the London Mathematical Society 106 (2022),
1061–1097](https://doi.org/10.1112/jlms.12592),
[Theorem 1.1](https://arxiv.org/abs/2012.11565v3). For
$2\le h\le X^{1/100}$, outside a set of real $b\in(X/2,X]$ of
measure $O(X/h)$, the interval $(b-h\log X,b]$ contains at least
$c h$ integers with at most two prime factors counted with multiplicity,
all exceeding $X^{1/8}$. Put $h=W/\log X\asymp d$. The hypotheses
hold for large $d$. The exceptional measure is $o(X/\sqrt d)$.
For $b\in[x+W-1,x+W)$ the integer points counted in this interval
are exactly the block $x,\ldots,x+W-1$. The intervals of $b$ for
distinct integer $x$ are disjoint. At the boundary $X$ one may
discard at most one such block. Thus $\gg X/\sqrt d$ of the left
endpoints in (1) give at least $c h$ eligible integers each. Divide
by $W$ to allow for overlaps. At most $\sqrt X$ squares have to be
removed. This proves (8).

The use of an exceptional-set estimate is essential. An unspecified
exceptional set of size $o(X)$ could contain the entire family of
left endpoints. A separate result for exactly two prime factors of
different sizes is given in [Arithmetic at the common clock](arithmetic-clocks.md).

## 4. A conditional prime consequence

Assume the ordinary Riemann hypothesis. Then (8) holds with prime
starts alone. In this paragraph take $W=d^4$. Under that hypothesis
the Selberg integral satisfies
$$
 \int_{X/2}^{X} |\psi(a+W)-\psi(a)-W|^2\,da
 \ll XW(\log X)^2,
$$
where $\psi$ is the summatory von Mangoldt function. See
[D. A. Goldston and C. Y. Yıldırım, *Primes in short segments of
arithmetic progressions*, Canadian Journal of Mathematics 50 (1998),
563–580](https://doi.org/10.4153/CJM-1998-031-9), (1.1)–(1.4) at
modulus one. Thus the exceptional set where the increment is below
$W/2$ has measure $O(X(\log X)^2/W)=o(X/\sqrt d)$. For the integer
block starting at $x$, take $a\in[x-1,x)$. Each nonexceptional block
contains $\gg W/\log X$ prime powers since each weight is at most
$\log X$. The same overlap bound gives $\gg X/d^{3/2}$ distinct
prime powers. Higher powers number $O(\sqrt X\log X)$, proving the
conditional assertion. The preceding sections are independent of RH.

For comparisons, [rStation 209](https://rstation.ai/problems/collatz/papers/209)
studies prime ancestors at fixed depth with a varying target, and
[rStation 233](https://rstation.ai/problems/collatz/papers/233)
uses the conditional Selberg integral for prime multiples with a
deadline. Both are research manuscripts. The complete-block
construction here retains the two exact first-arrival clocks and
the local condition (2) before applying a short-interval estimate.

The counting and transfer arguments in this note are paper proofs.
The cited synchronization estimates are the Lean results used as
inputs. No conclusion about every Collatz start follows.
