# A short list of first-visit queries for long pairs of odd runs

Use $T(2u)=u$ and $T(2u+1)=3u+2$. Write $1^a0^c1^b$ for the first three complete runs of inputs of an odd start $x$, with $a,c,b\ge1$. As in the [exact two-run test](sparse-two-run-exact.md), the parity word continues through a possible visit to 1. First-visit times themselves stop at the first occurrence of 1. A shortcut at an odd value costs two ordinary Collatz steps.

For integers $n,k\ge0$ let
$$
 \mathcal E_{n,k}=\{x:0<x<2^n,\ x\text{ odd},\ a+b>n+k\}.
$$
Define
$$
 j(x)=\nu_3(x+1),\qquad \rho(x)+1=(2/3)^{j(x)}(x+1),\qquad
 \mathcal R_{n,k}=\{x\in\mathcal E_{n,k}:3\nmid x+1\}.
$$
For an odd $x$ the integer $\rho(x)$ is positive and odd.

**Theorem.** For any integer $r\ge0$ such that $k+1+2n\le(k+1)2^r$,
$$
\begin{aligned}
 |\mathcal E_{n,k}| &\le n^2,\\
 \rho(\mathcal E_{n,k}) &=\mathcal R_{n,k},\qquad
 |\mathcal R_{n,k}|\le 2n(r+1),\\
 |\{x\in\mathcal E_{n,k}:2(x+1)\ge 2^n\}| &\le 4n(r+1).
\end{aligned}                                                    \tag{1}
$$
In particular $r=\lceil\log_2(1+2n/(k+1))\rceil$ is sufficient. For every $x\in\mathcal E_{n,k}$ and every $D\ge0$,
$$
 \boxed{\ x\text{ first reaches 1 at ordinary time }D\
  \Longleftrightarrow\
  \rho(x)\text{ first reaches 1 at ordinary time }D+2j(x).\ }    \tag{2}
$$
For a fixed bound on the number of odd runs, the [bounded decoder](sparse-run-search.md) fails on one input if and only if it fails on the other. On success the difference in times is exactly the same as in (2).

Thus the first-visit queries on the entire set reduce to at most $2n(r+1)$ representatives. The representative set itself can be computed by finite arithmetic without iterating any trajectory. A general first-visit algorithm still needs the answers for those representatives. The reduction makes no assertion of general convergence.

## 1. Input count and a separation identity

Put $Y=T^{a+c}x$. The [pair identity](sparse-two-run-exact.md#1-recognizing-actual-starts) gives
$$
 2^a(2^cY+1)=3^a(x+1),\qquad 2^a\mid x+1,\qquad 2^b\mid Y+1.
$$
In particular $a\le n$. If $x$ belongs to $\mathcal E_{n,k}$, then
$$
 2^{n+k+1+c}\le 2^{a+c}(Y+1)
   =3^a(x+1)+2^{a+c}-2^a
   < 3^a2^n+2^{n+c}.
$$
Since $k\ge0$, this implies $2^{k+c}<3^a$ and hence $k+c<2a$. We also have
$$
              3^a(x+1)+2^{a+c}\equiv 2^a
                       \pmod {2^{n+k+1+c}}.                     \tag{3}
$$
For fixed $(a,c)$ there is at most one $x$ in the required range because 3 is a unit and the modulus exceeds $2^n$. The triangle $1\le a\le n$, $1\le c<2a$ has exactly $\sum_{a=1}^n(2a-1)=n^2$ cells. The [score formula](sparse-two-run-exact.md#2-an-exact-formula-at-one-precision) filters these cells exactly.

Suppose $x,y\in\mathcal E_{n,k}$ have first odd lengths $a,a+h$ with $h\ge0$, and the same intervening even length $c$. Multiplying (3) for $x$ by $2^h$, subtracting the congruence for $y$ and cancelling $3^a$ gives
$$
                2^h(x+1)\equiv3^h(y+1)\pmod {2^{n+k+1+c}} .
$$
If $3^h<2^{k+1+c}$, both sides lie strictly below the modulus. Thus
$$
              2^h(x+1)=3^h(y+1),\qquad T^h y=x.                \tag{4}
$$
For the second assertion use $2^h\mid y+1$ and the formula for an all-odd word. The two walks agree at the sources of their second odd runs.

In fact all intermediate first lengths occur. Write $y+1=2^h q$ so $x+1=3^h q$. For $0\le i\le h$ put $z_i+1=2^i3^{h-i}q$. Then $y\le z_i\le x$. Multiplication of the pair identity for $x$ by $2^i$ shows that $z_i$ starts with $a+i$ odd inputs followed by $c$ even ones and reaches $Y$. Its second odd run is unchanged, so $z_i\in\mathcal E_{n,k}$. In particular consecutive first lengths in this interval describe a single chain with the same suffix.

## 2. Removing powers of 3 and transferring the clock

More generally the equality in (4) alone, with both starts odd, implies a common suffix after the first pair. This assertion does not require the size restriction on $h$ used to prove (4). When $h>0$, $3\mid x+1$ rules out $x=1$, and $2^{h+1}\mid y+1$ rules out $y=1$. The $h$ odd steps from $y$ to $x$ form a strictly increasing segment above 1. They add $2h$ ordinary steps and extend the first odd run, leaving its end and the subsequent even steps unchanged. For $h=0$ the starts coincide.

Taking $h=j(x)$ in the equality gives $y=\rho(x)$. As $x+1$ is even, $(x+1)/3^{j(x)}$ is even. We have $0<\rho(x)\le x$ and $3\nmid\rho(x)+1$. The first odd length increases by $j(x)$, so $\rho(x)$ still belongs to $\mathcal E_{n,k}$. Every element of $\mathcal R_{n,k}$ is fixed. This proves the equality of sets in (1), as well as (2).

The same proof applies to a bound on the number of odd runs before the first visit. More explicitly, let $F_i(x)$ be the ordinary first-visit time if the visit uses at most $i$ odd runs, and a failure symbol otherwise. For every $i$ the exact rule is
$$
             F_i(x)=\operatorname{map}(D\mapsto D-2j(x),F_i(\rho(x))) .
$$
The map preserves failure. In the opposite direction the two accumulators of the shortcut decoder both increase by $j(x)$. The Lean proof verifies these statements for the actual arithmetic evaluator, including budget zero. An unrestricted first-visit time exists exactly when a finite budget succeeds.

For a representative $y$ with full lengths $a,c,b$, all its preimages in $\mathcal E_{n,k}$ are given by
$$
 x_i+1=(3/2)^i(y+1),\qquad
 0\le i<a,\qquad a-i+b>n+k,\qquad x_i<2^n .                      \tag{5}
$$
Indeed $i<a$ preserves oddness and $x_i$ is reached after $i$ odd shortcuts from $y$. Since $3\nmid y+1$, we have $\nu_3(x_i+1)=i$. Conversely, if $\rho(x)=y$, then $x$ has this form with $i=j(x)$ and $a-i$ is its positive first odd length. The allowed indices in (5) form an initial interval. Whenever the time of $y$ is known, all the corresponding times are an arithmetic progression of common difference $-2$.

## 3. Counting representatives

For a fixed $c$ divide $a=1,\ldots,n$ into classes by
$$
       \left\lfloor a/w_c\right\rfloor,\qquad
       w_c=\left\lfloor (k+c)/2\right\rfloor+1 .
$$
If two first lengths in the same class differ by $h$, then $2h\le k+c$ and $3^h\le2^{2h}<2^{k+1+c}$. Thus (4) applies. When $h>0$ it implies $3\mid x+1$ for the start with the shorter first odd run. For $h=0$ the inputs coincide. This proves at most one representative per class. Since $c<2a\le2n$,
$$
 |\mathcal R_{n,k}|
  \le\sum_{c=1}^{2n}\left(1+\left\lfloor n/w_c\right\rfloor\right)
  \le2n+\sum_{c=1}^{2n}\left\lfloor\frac{2n}{k+c}\right\rfloor .  \tag{6}
$$
Partition the denominators into intervals
$[2^i(k+1),2^{i+1}(k+1))$ for $0\le i<r$. They cover every denominator since $k+1+2n\le(k+1)2^r$. An interval with lower endpoint $u$ contains at most $u$ integers, each contributing at most $\lfloor2n/u\rfloor$. Hence the sum is at most $2nr$.

Two starts with the same representative have their values plus one in ratio $(3/2)^h$, where $h$ is the absolute difference of their offsets. If both are in $[2^{n-1},2^n]$ after adding one, then $(3/2)^h\le2$. This forces $h\le1$. Consequently the representative and the parity of the offset together determine a start in that band. This proves the last inequality of (1).

## 4. Producing the list

The [comparison algorithm](sparse-two-run-exact.md#3-linear-work-per-fixed-first-length) at $L=1$ tests the threshold $n+k$ and returns the indices of all successful cells. To filter representatives, keep the residues of the low prefixes of $U$ modulo 3. In the notation of that algorithm the candidate plus one is $A+\delta_c S-T_c$. For $c<n$ use
$$
                 T_c=2^c(U\bmod 2^{n-c}),
$$
and for $c\ge n$ use $T_c=0$. All residues modulo 3 now cost constant work per cell on the same word RAM. A successful cell with nonzero residue is exactly a representative. Distinct successful cells give distinct starts by the uniqueness of the initial complete runs. Testing the divisibility condition needs no full reconstruction of each rejected candidate.

The table therefore streams the representative indices and lengths in $O(n^2)$ word operations with $O(n)$ working words. To write all the representatives in full, store the bits of the current $U$ also packed into words. Each subtraction and shift for an output then takes $O(1+n/\log(n+2))$ words. By (1) the full output still takes $O(n^2)$ word operations for $n\ge1$. These bounds concern construction of the list. They exclude subsequent evaluations of $F_i$.

## 5. Lean entry points

The modules after [WindowWitness](../../ConjectureLab/CollatzSparseWindowWitness.lean) are [WindowChains](../../ConjectureLab/CollatzSparseWindowChains.lean), [WindowClock](../../ConjectureLab/CollatzSparseWindowClock.lean), [WindowList](../../ConjectureLab/CollatzSparseWindowList.lean) and [WindowCount](../../ConjectureLab/CollatzSparseWindowCount.lean). The predicate `Excess n k x a c` has an existential length $b$ with $a+b>n+k$ and $2^b\mid Y+1$. Extending the last odd run preserves the inequality, so this is equivalent to the stated condition on the full length.

~~~lean
import ConjectureLab.CollatzSparseWindowCount
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns

#check Excess.near
#check Excess.between
#check Excess.rep_arrival
#check Excess.lookup
#check catalog_bound
#check upperHalf_size

#print axioms optimum_eq
#print axioms witness
#print axioms Excess.near
#print axioms Excess.between
#print axioms Excess.lookup
#print axioms Excess.rep_arrival
#print axioms catalog_image
#print axioms starts_bound
#print axioms catalog_bound
#print axioms upperHalf_size
~~~

The [combined audit](Audit.lean) includes the checks for six modules starting with [WindowMatch](../../ConjectureLab/CollatzSparseWindowMatch.lean). In Lean 4.36.0 all 66 dependency reports used only subsets of `propext`, `Classical.choice` and `Quot.sound`. All eight signature checks succeeded. The formal claims include (1), (2), (4), interpolation and the bounded decoder identities. Formula (5) and the cost analysis are consequences explained in the text. There is no interval theorem or external computation among the hypotheses.

For the general context of the parity-vector encoding see D. J. Bernstein and J. C. Lagarias, [*The $3x+1$ conjugacy map*](https://doi.org/10.4153/CJM-1996-060-X), *Canadian Journal of Mathematics* **48** (1996), 1154–1169. The argument here only needs the displayed congruences and the arithmetic decoder.
