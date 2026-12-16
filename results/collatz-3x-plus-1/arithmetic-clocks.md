# Arithmetic at the common Collatz clock

Let $R=4/3$ and $X=R^d$. Consider the selected family
$\mathcal B=\mathcal B_{d,2d}(1)$ of
[Consecutive starts with one exact Collatz clock](clock-blocks.md)
for any fixed exponent $A>0$. Require no congruence on its left
endpoints. Its size is asymptotic to $c(1)X/\sqrt d$. Every
$x\in\mathcal B$ has $\lceil\log_R x\rceil=d$ and first reaches 1
in $2d$ shortcuts with $d$ odd inputs, hence $3d$ ordinary steps.
The same holds for all $x+i$, $0\le i<\lfloor d^A\rfloor$, and all
these paths satisfy the two-sided local estimate in that note.

Write $\Omega(n)$ for the total number of prime factors counted
with multiplicity. For each fixed integer $k\ge2$,
$$
 \#\{x\in\mathcal B:\Omega(x)=k\}
 \ \sim\ |\mathcal B|\frac{(\log\log X)^{k-1}}{(k-1)!\log X}.
 \tag{1}
$$
The same main term holds if in addition $x$ must be squarefree and
prime to six. In particular there are
$$
 \gg R^d\log d\,/d^{3/2}
$$
different such products of **two distinct primes** at the prescribed
clocks. Formula (1) applies to a particular family of left endpoints.
The denominator $|\mathcal B|$ includes starts of both parities
and all three classes modulo three.

Assuming the ordinary Riemann hypothesis, (1) also holds for $k=1$.
The argument for $k\ge2$ is unconditional. These are paper proofs.

## 1. A shift estimate at the first cut

Put $L=\lfloor d/\log^2(d+2)\rfloor$ and
$\mathcal U=\mathcal U_{d,2d}(1)$ as in the block note.
Recall its two properties. Membership of a positive integer is determined
by $(u_L(x),T^L x)$, and the counted starts are equidistributed over
the retained binary classes, each having size
$(1+o(1))2^{-L}c(1)X/\sqrt d$. Only $o(2^L)$ classes were removed.
In particular any set of $o(2^L)$ classes contains $o(|\mathcal U|)$
such starts.

For a positive shift $a$ let $F_a$ be the event that the two labels
at $x,x+a$ at time $L$ differ. For a uniform low class $x\bmod2^L$
we have
$$
 \sup_{1\le a\le H}\Pr(F_a)=o(1)
 \quad\text{whenever}\quad \log(2+H)=o(L).
 \tag{2}
$$
The same holds for the negative shifts by translation. We give a
short proof from the repository's adjacent-pair bound. It uses
the comparison rows of [Synchronization](synchronization.md).
The uniform estimate for pairs in the manuscripts of
[D. Leen](https://doi.org/10.5281/zenodo.23268755) is stronger
than required here.

Choose $s=\lceil C(\log(2+H)+\log(L+2))\rceil=o(L)$ with a sufficiently
large fixed $C$. Write $x=2^s z+b$, $0\le b<2^s$.
Conditional on $b$, the variable $z$ is uniform modulo $2^{L-s}$.
Set $k=u_s(b)$, $k'=u_s(b+a)$ and
$$
 m_j(z)=3^j z+\lfloor 3^j b/2^s\rfloor.
$$
At time $s$ the two labels have states
$m_k(z)+i$, $m_{k'}(z)+i'$, with nonnegative integer offsets
independent of $z$. By the affine identity,
$$
 i\le1+Z_s(b),\qquad
 i'\le1+Z_s(b+a)+a\,3^{k'}2^{-s},
 \quad Z_s(v)=T^s(v)-3^{u_s(v)}2^{-s}v .
$$
Both $b$ and $b+a$ have uniform $s$-step parity sequences separately.
Thus $\mathbb E|k-k'|\le\sqrt s$ by the binomial variance. For the
square root moment put
$\rho=(\sqrt{1/2}+\sqrt{3/2})/2<1$. The update of $Z$ and
$\sqrt{v+w}\le\sqrt v+\sqrt w$ give
$\mathbb E\sqrt{Z_s}\le\sum_{j\ge0}\rho^j$ for either sequence.
Also $\mathbb E\sqrt{a\,3^{k'}2^{-s}}=\sqrt a\,\rho^s=O(1)$
by the choice of $C$. Therefore, except on a set of $b$ of probability
$O(L^{-1/8})$, both offsets are at most $L^{1/4}$.

With $v=L-s$ steps left, compare labels
$(j+u_v(m),T^v m)$ along the row at $m=m_j(z)$. Moving a bounded
integer distance or an offset $i$ at fixed $j$ takes one adjacent
comparison per unit. Each costs $O((v+1)^{-1/2})$ in conditional
failure probability by
[Synchronization.sharp_order](../../ConjectureLab/CollatzSyncRate.lean)
at block length two, since $3^j$ is odd and permutes the free bits.
To move from $j$ to $j+1$, compare $(j,m)$ with $(j+1,3m+2)$
after the remaining $v$ steps. This is the adjacent test at
$2m,2m+1$ with $v+1$ steps and the common count offset $j$.
It costs at most twice the unrestricted failure bound because the
first start ranges uniformly over even classes. The identity
$3m_j(z)\le m_{j+1}(z)\le3m_j(z)+2$ leaves at most two further
adjacent comparisons. Equality can be used in either direction.

The two original labels are therefore compared using at most
$i+i'+3|k-k'|$ tests. Averaging the union bound over $b$, excluding
the large offsets, gives
$$
 \Pr(F_a)\ll L^{-1/8}
       +\frac{L^{1/4}+\sqrt s}{\sqrt{L-s+1}}=o(1).
$$
This proves (2). An individual comparison for each shift suffices
here. Simultaneous agreement for every shift in a window of length
$\exp(o(L))$ is not asserted.

## 2. Uniform upper bounds for arithmetic exceptions

For every union $\mathcal V$ of full binary classes within $\mathcal U$
and every odd $q\le e^{\kappa d}$, the block note gives
$$
 \#\{x\in\mathcal V:q\mid x+a\}
    =\frac{|\mathcal V|}{q}(1+O(d^{-4}))
 \tag{3}
$$
uniformly in the integer $a$. Empty sets can be ignored.
Put
$$
 D_k(X)=\frac{(\log\log X)^{k-1}}{(k-1)!\log X}.
$$
For fixed $k\ge1$, uniformly for all $|a|\le X/4$,
$$
 \#\{x\in\mathcal V:\Omega(x+a)=k\}\ll_k|\mathcal V|D_k(X).
 \tag{4}
$$
For fixed $0<\alpha<\beta<1$ let $\mathcal E$ be the set in
[Products of primes in short intervals](factor-windows.md)
with $r=k-1$, when $k\ge2$. Then
$$
 \#\{x\in\mathcal V:\Omega(x+a)=k,\ x+a\notin\mathcal E\}
 \ \ll_k\ |\mathcal V|D_k(X)
 \big(1-\beta+\alpha+o(1)\big).
 \tag{5}
$$
The constant in (5) is independent of $\alpha,\beta$.
The convergence in $o(1)$ is needed only at fixed exponents.

Here is a sieve proof. Take $Z=X^\tau$ for sufficiently small
fixed $\tau>0$ depending on $k$. For any odd $v\le Z^{k-1}$ the
number of $x\in\mathcal V$ with $v\mid x+a$ and $(x+a)/v$ free
of odd prime divisors up to $Z$ is
$$
 \ll_k \frac{|\mathcal V|}{v\log X}.
 \tag{6}
$$
Use the upper weights $\prod_j U_j$ from
[Mixed moduli, §3](mixed-moduli.md) on $(x+a)/v$, with $z=Z$.
Recall that group $j$ contains the odd primes in
$(Z^{2^{-j-1}},Z^{2^{-j}}]$, $k_j=k_0+j$, and
$U_j=\sum_{i=0}^{2k_j}(-1)^i\binom{\nu_j}{i}$ for the number
$\nu_j$ of distinct divisors from the group. These weights are
nonnegative and majorize the desired indicator. The expansion has
coefficients of modulus at most one on squarefree $q\le Z^{4k_0+6}$.
Use (3) at modulus $vq$ with
$Z^{k-1+4k_0+6}\le e^{\kappa d}$. The divisibility condition is
exactly $vq\mid x+a$ even when $v$ and $q$ share a prime.
The aggregate error is $O(|\mathcal V|d^{-3}/v)$.

In the independent model with prime probabilities $1/p$, the
mean of $U_j$ is bounded above by
$V_j+4^{2k_j+1}/(2k_j+1)!$, where
$V_j=\prod_{p\text{ in group }j}(1-1/p)\ge e^{-8}$, by the
Bonferroni bounds of that proof. The product of these means is
$O(\prod_j V_j)$ by convergence of the relative errors.
Finally $\prod_j V_j\ll1/\log Z$ because the reciprocal Euler
product over odd primes up to $Z$ contains the sum of reciprocals
of all odd integers up to $Z$. These estimates give (6).

If $\Omega(x+a)=k$, let $v$ be the full part made up of odd primes
up to $Z$, with multiplicities. At least one prime factor exceeds $Z$,
since $x+a>X/2$ and $Z^k<X/2$. Thus $j=\Omega(v)\le k-1$.
For given $j$, the sum of $1/v$ is at most
$(\sum_{2<p\le Z}1/p)^j=O_k((\log\log X)^j)$. This proves (4)
by (6). For (5) the terms $j<k-1$ are lower order. At $j=k-1$
the remaining factor is a single prime above $Z$. Repeated primes
in $v$ contribute a lower-order sum by $\sum_p p^{-2}<\infty$.
Otherwise failure of the desired restriction requires a prime
in $v$ outside $(P_-,P_+]$. The sum of its possible reciprocals is
$$
 (1-\beta+\alpha)\log\log X+O_k(1)
$$
by Mertens' estimate, since $P_+<Z$ for large $X$. This gives (5),
even including the possibility of an even $x+a$ in the earlier
$j<k-1$ terms.

## 3. Transfer and the main term

Take $k\ge2$ and fix $0<\alpha<\beta<\gamma<1$.
Let $H=\lfloor\exp((\log X)^\gamma)\rfloor$. Then $\log H=o(L)$.
For any mark $0\le f(n)\le\mathbf1_{\Omega(n)=k}$ and $1\le a\le H$,
$$
 \left|\sum_{x\in\mathcal U}f(x+a)-\sum_{x\in\mathcal U}f(x)\right|
       =o(|\mathcal U|D_k(X))
 \tag{7}
$$
uniformly. In fact the terms that can differ are bounded by
$$
 \sum_{x\in\mathcal U\cap F_a} f(x+a)
      +\sum_{x\in\mathcal U\cap F_{-a}} f(x).
$$
This follows from the label criterion for membership, since the
translated integers are positive on the relevant range. Each of the
two exceptional sets is a union of binary classes within $\mathcal U$,
and has size $o(|\mathcal U|)$ by (2) and the class counts.
Use (4) for each. The sieve factor is needed here because a bound
only by the number of exceptional starts could exceed the main term.

Take $f=\mathbf1_{\mathcal E}$ in (7), and average over $a$.
For fixed $\epsilon>0$ the window mean at each $x\in[X/2,X]$
outside $O_{\epsilon}(X(\log X)^{-4})$ exceptions is
$$
 (1+O(\epsilon)+o(1))(\beta-\alpha)^{k-1}D_k(X)
$$
by [the short-interval estimate](factor-windows.md), equation (1).
The exceptional points contribute $o(|\mathcal U|D_k(X))$ even
with the trivial bound one. Let $\epsilon\to0$. Consequently
$$
 \#(\mathcal U\cap\mathcal E)
  \sim |\mathcal U|(\beta-\alpha)^{k-1}D_k(X).
 \tag{8}
$$
The difference between this count and the count for all
$\Omega(x)=k$ is bounded above by (5) at $a=0$. Let $\alpha$
decrease to zero and $\beta$ increase to one, taking $\gamma$
between $\beta$ and one each time. The family $\mathcal U$ is
independent of these choices. This proves (1) for $\mathcal U$ and
also for its squarefree members prime to six, since $\mathcal E$
already has those properties for large $X$.

Finally $\mathcal U\setminus\mathcal B$ is a union of binary classes
of size $o(|\mathcal U|)$ by §2 of the block note. Equation (4)
at $a=0$ proves that its contribution is negligible on the scale
of (1), completing the proof.

## 4. Conditional case of one prime

For $k=1$ the sieve bound (4) and the shift estimate (7) still apply.
Under ordinary RH take $H=d^6$ and use the Selberg integral in
[the block note, §4](clock-blocks.md). For every fixed $\epsilon>0$,
all but $O_\epsilon(X(\log X)^2/H)$ integer left endpoints in
$[X/2,X]$ have
$$
 |\psi(x+H)-\psi(x)-H|\le\epsilon H.
$$
The passage to integers is exact up to two boundary cells as $H$
is integral. The exceptional set has size $o(|\mathcal U|/\log X)$.
The total contribution from higher prime powers to the sum of
window averages of the von Mangoldt function is at most
$O(\sqrt X\log^2 X)$ since each such power belongs to at most $H$
windows. On this range the prime weight is uniformly
$(1+o(1))\log X$. Average (7) with the prime indicator, let
$\epsilon\to0$ and remove $\mathcal U\setminus\mathcal B$ by (4)
to prove the conditional case.

## Scope

The pair comparison and averaging idea has precedents in the research
manuscripts [rStation 209](https://rstation.ai/problems/collatz/papers/209)
and [233](https://rstation.ai/problems/collatz/papers/233). In particular
the latter uses ordinary RH for a prime sampling formula. Our
arithmetic conclusion at $k\ge2$ uses an unconditional window bound.
The relative scale in (1) requires both the clock-conditioned class
counts and a sieve on the failed binary classes. This note makes no
assertion about all first arrivals sharing the same clocks, or
about convergence for a general integer.
