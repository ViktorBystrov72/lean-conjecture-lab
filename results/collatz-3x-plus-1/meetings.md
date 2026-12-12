# Competing paths along a rising Collatz trajectory

12 December 2026 · [Lean audit and concrete examples](Audit.lean) · [Original problem](README.md)

**The Collatz conjecture remains open in this work.** We study when the orbit of a smaller positive integer can meet a prescribed initial segment. We give an exact test over a divisibility class, sharp examples, a bound uniform in the segment length, and a sparsity theorem for fast meetings. A related finite test characterizes the absence of escaping orbits. Its universal quantifier is still open.

## Which times are possible?

Use the shortcut map $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. Write $a_t(x)$ for the number of odd inputs in the first $t$ steps. All times below count shortcut steps.

Fix positive integers $v,k$. The condition $2^k\mid n+1$ gives $k$ consecutive odd inputs. We ask whether **there exist** positive integers $m<n$ such that

$$
3^v\mid n,\qquad 2^k\mid n+1,\qquad T^{k+L}(m)=T^k(n).
$$

Call this statement $A(v,k,L)$, or `RunArrival v k L` in Lean. Earlier meetings are allowed. Divisibility by $3^v$ allows more factors of three. The starts may change with $v,k,L$.

| $v$ | Position $k$ | Exact minimum extra time $L$ | Competing time $k+L$ | Auxiliary path |
| ---: | ---: | ---: | ---: | --- |
| 1 | 1 | 9 | 10 | $1\to1$ in 4 steps |
| 36 | 1 | 79 | 80 | $71\to1$ in 65 steps |
| 36 | every $k\ge2$ | 74 | $k+74$ | $31\to5$ in 63 steps at $k=2$ |
| 40 | every $k\ge1$ | 82 | $k+82$ | $27\to1$ in 70 steps at $k=1$ |

Every larger difference is also possible. At $v=36$ moving the target from step 1 to step 2 saves five **extra** steps and four steps of the competing path. For example,

$$
T^{76}(139974325972545681162239)
=T^2(197027876902653073144611)
=443312723030969414575376.
$$

Every feasible triple $(v,k,L)$ occurs on a whole arithmetic progression of exponents $N$ with $n=2^N-1$, beyond any chosen lower bound on $N$. In the first row, $N=20+486t$ works for all $t\ge0$. The first pair is $(n,m)=(1048575,736447)$.

[Sharp bounds](../../ConjectureLab/CollatzRunBounds.lean) · [First image](../../ConjectureLab/CollatzArrivalBounds.lean) · [Mersenne lifting](../../ConjectureLab/CollatzMersenne.lean)

## The cut and its converse

A smaller competitor to a $k$-step odd run needs strictly more than $k$ steps and strictly more than $k+v$ odd decisions. If it takes $k+L$ steps and $k+d$ odd decisions, the two starts satisfy

$$
\left\lfloor n/3^d\right\rfloor=\left\lfloor m/2^L\right\rfloor.
$$

Consequently no fixed bounds on the two prefix lengths suffice to certify every start by smaller meetings. For any two bounds a full infinite progression escapes them. [Proofs](../../ConjectureLab/CollatzMeetings.lean)

The following criterion removes both unbounded original starts. The statement $A(v,k,L)$ is equivalent to the existence of nonnegative integers $p,j,u,h,R$ satisfying

$$
L=j+p,\qquad u<2^p,\qquad a_p(u)=v+h,\qquad T^p(u)=R,\qquad
R+1<3^h,\qquad 2^L<3^{v+j}
$$

together with a terminal condition. Set $b=2^k-1$ and $x=3^h b+R$. Require

$$
a_k(x)+h=k,\qquad T^k(x)=T^k(b).
$$

All parameters in the test have finite ranges. In particular $p,j\le L$, $h\le k$, and $R<3^h$. The last $k$ steps of the competitor have exactly $h$ even inputs.

**Necessity.** Write $n=3^v q$ and $X=T^L(m)$. Comparing the two final segments shows that $3^h n\le X<3^h(n+1)$. Equality $X+1=3^h(n+1)$ would force a completely odd tail, hence $X=n$. A positive multiple of three has only even predecessors, so a smaller $m$ cannot reach $n$. This gives $X=3^h n+R$ with the strict gap above. The terminal check depends only on $n\bmod 2^k$.

Cut the first $L$ steps just before their last $v+h$ odd decisions. If $z=T^j(m)$ is the cut state, splitting its digits gives $z=2^p q+u$ and $T^p(u)=R$. The split uses the identity

$$
T^p(2^p q+u)=3^{a_p(u)}q+T^p(u)
$$

and the bound $T^p(u)<3^{a_p(u)}$ for $u<2^p$. Finally $2^j(z+1)\le3^j(m+1)\le3^{v+j}q$ yields the strict time inequality.

**Sufficiency.** Choose $q$ large enough that $q>2^j(u+1)$ and $q>3^j$, with $2^k\mid3^v q+1$ and $3^j\mid 2^p q+u+1$. Put

$$
n=3^v q,\qquad m=2^j\frac{2^p q+u+1}{3^j}-1.
$$

The first $j$ decisions at $m$ are odd. The next $p$ steps land at $3^h n+R$, and the terminal check supplies the last $k$ steps. The time inequality ensures $0<m<n$. For the Mersenne construction, lift powers of four through powers of three using $4^{3^i}=1+3^{i+1}(1+3z_i)$ for a nonnegative integer $z_i$. This supplies exponents of period $2\cdot3^{v+j-1}$, with no minimal-period claim.

At $k=1$ the auxiliary path ends at 1 with $v+1$ odd decisions. Taking $u=1$, $p=2(v+1)$ and $j=v+4$ always works, giving a competing time of $3v+7$ at the first image.

[Digit split and first-image criterion](../../ConjectureLab/CollatzArrival.lean) · [General criterion and its Mersenne form](../../ConjectureLab/CollatzRunArrival.lean)

## How sparse are unusually fast meetings?

For $B\ge1$ let $E(B)$ consist of positive exponents $v$ for which **some** $k,L$ satisfy $A(v,k,L)$ and $2^L\le B3^v$. The set $E(B)$ has **zero upper Banach density**. For every $q\ge1$, every sufficiently long interval of exponents has at most a fraction $1/q$ of its members in $E(B)$. The threshold for the interval length is uniform in its location.

More precisely, for nonnegative $D,J$ with $3^J\le2^J B$, and an interval $I=[A,A+N)$ of integers, Lean proves

$$
\#(E(B2^J)\cap I)\le
 B\left(\left\lfloor\frac{2N+B}{D+1}\right\rfloor+48 B^3 8^D\right).
$$

This counts divisibility **exponents**. It makes no density assertion for the starting integers $n$. It is unconditional, including if an escaping orbit exists.

Here are the steps behind the estimate.

1. The affine envelope at fixed odd count gives $3^h-2^h\le R<3^h-1$. The first inequality follows by placing the even steps first to maximize the offset. For any fixed $u,p$, this interval determines at most one $h$, hence at most one $v$. Also $3^v(u+1)<2^p$.
2. The cap $2^L\le B2^J3^v$ implies $\lambda=2^p/3^v\le B$. For $j\ge J$ just cancel $2^j$. For $j<J$ use $2^L<3^{v+j}$ and $(3/2)^j\le B$. In particular $u<B$.
3. For fixed $u$ write $S_p=2^p/3^{a_p(u)}$ and $Z_p=S_p(2T^p(u)+1)$. The increment $Z_{p+1}-Z_p=S_{p+1}/2$ is strictly positive at either parity. At a cut, $0<2\lambda-Z_p\le2S_p2^h$. Cubing and using $8^h\le9^h$ gives $(2\lambda-Z_p)^3\le 8B^2 S_p$.
4. For two cut times $p<r\le p+D$ from the same $u$, their ratios differ by at least $2^{-D}$. Indeed, after clearing denominators the relevant powers of two and three are distinct integers. Using $S_p\le3(Z_r-Z_p)$ and $S_r\le2(Z_r-Z_p)$, the error estimate gives $24 B^2 8^D(Z_r-Z_p)\ge1$.
5. Fix $b$ with $2^b\le3^A<2^{b+1}$. Every cut time lies between $b$ and $b+2N+B$. The integer
   $$
   \left\lfloor\frac{p-b}{D+1}\right\rfloor+
   \left\lfloor24 B^2 8^D Z_p\right\rfloor
   $$
   strictly increases at successive cut times for this $u$. For nearby times the second term increases. For larger gaps the first increases. The displayed counting bound follows by summing the available ranks over $u<B$.

[Terminal interval](../../ConjectureLab/CollatzTailWidth.lean) · [Separation](../../ConjectureLab/CollatzRunSpacing.lean) · [Counting and zero density](../../ConjectureLab/CollatzRunSparsity.lean)

## A criterion for escape

Consider the related nondecreasing correction

$$
F_t(x)=\frac{2^t(T^t(x)+1)}{3^{a_t(x)}}.
$$

An odd input leaves $F$ unchanged. An even input $y$ multiplies it by $1+1/(y+1)$. For every positive integer $x$, its orbit escapes to infinity **if and only if** $F_t(x)$ is bounded in $t$.

* A repeated state gives a cycle. Its slope over one lap is strictly below 1, so $F$ grows geometrically along repeated laps.
* On an injective orbit, advancing by the same number of steps preserves distinctness. For any finite set of times with states at least $32^d$, the sum of $1/(T^i(x)+1)$ over those times is at most $1300(243/256)^d$. In particular $F_t(x)\le(x+1)e^{1300}$. The constants favor a short proof.

For the reciprocal bound, the parity weight $2^{a_k}$ has sum $3^k$ over each complete binary block of width $2^k$. On the shell $[32^d,32^{d+1})$ take $k=5d$. States with at most $3d$ odd steps have distinct images below $32\cdot3^{3d}$. Each remaining state contributes at least $2^{3d}$ to the parity weight. This gives at most $64(243/8)^d$ visits to the shell. Summing the geometric bound proves the claim.

Define the finite integer test $C(B,t)$ by

$$
B3^{a_t(u)}\le2^t(T^t(u)+1)\qquad (0\le u<B).
$$

Since $F_t(u)\ge u+1$, the test bounds $F_t$ below by $B$ for every start. Monotonicity and the finite range give the equivalence

$$
\text{No positive orbit escapes}\quad\Longleftrightarrow\quad
\forall B\in\mathbb N\;\exists t\in\mathbb N\quad C(B,t).
$$

A single verified test has consequences for infinitely many divisibility classes. If $C(B,t)$ holds, $2^t\le B3^v$ and $3^j\le B2^j$ for all $j<J$, then $A(v,k,L)$ implies $2^L>B2^J3^v$. In particular $C(256,80)$ and $J=14$ give the unconditional bound

$$
v\ge46,\quad A(v,k,L)\quad\Longrightarrow\quad 2^L>2^{22}3^v.
$$

If no positive orbit escapes, $E(B)$ is finite for every $B$. The unconditional density theorem above still allows an infinite sparse set. Its converse is not asserted.

[Finite compression](../../ConjectureLab/CollatzCompression.lean) · [Equivalences and bound](../../ConjectureLab/CollatzEscape.lean)

## Limits and related work

Producing a smaller visitor for **each** original start at some point of its trajectory would prove Collatz by strong induction. The lifting constructions select original starts and can leave others uncovered. For example, the first image of 3 is 5, which neither 1 nor 2 visits. The escape criterion also leaves open the possibility of additional positive cycles.

Affine parity words, inverse trees, preimage minima and orbit compression all have precedents. See [Garcia and Tal](https://doi.org/10.4064/aa-90-3-245-250), [Leen](https://doi.org/10.5281/zenodo.23252397) and the research manuscripts on [inverse minima](https://rstation.ai/problems/collatz/papers/1), [competing peaks](https://rstation.ai/problems/collatz/papers/177), [first meetings](https://rstation.ai/problems/collatz/papers/178), [interval compression](https://rstation.ai/problems/collatz/papers/28) and [ternary harmonic moments](https://rstation.ai/problems/collatz/papers/176). The compression argument here only needs a weak power saving. The specific quantities studied here are the exact extra time over a divisibility class and the distribution of exponents admitting a bounded ratio. No external result or computational verification range is assumed in the Lean proofs. No priority claim is intended.

## Reproduction

Use the repository's pinned toolchain and dependencies. From the repository root run

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
lake env leanchecker --fresh ConjectureLab.CollatzEscape
lake env leanchecker --fresh ConjectureLab.CollatzRunSparsity
~~~

The audit checks concrete pairs by kernel reduction and prints the axiom dependencies of the general theorems.
