# First visits from maximal periodic prefixes

Let $T(2n)=n$ and $T(2n+1)=3n+2$. Use the parities of the inputs to $T$. A **block** is a positive integer power $w^a$ of a binary word $w$ with $1\le |w|\le L$. A **periodic piece** can also end with a partial copy of its pattern. More precisely it is any nonempty prefix of $w^\infty$ for some such $w$. All indices in words start at zero.

## Statement

For fixed positive $K,L$ there is an unconditional algorithm to decide whether the first visit to 1 from $x\ge1$ exists **and** its input word has a cover by at most $K$ blocks. In the affirmative case the algorithm returns the exact shortcut time $t$, the odd count $d$ and the ordinary time $t+d$. A negative answer only rules out a first visit with this cover.

The algorithm uses at most $K$ transitions between states. Each transition chooses a maximal periodic prefix by valuations of linear forms, then computes its endpoint by powering. The test for an exact cover uses a finite search depending only on $K,L$ and integer arithmetic on the compressed lengths. It does not scan through the individual copies of a pattern. We count transitions separately from the bit cost of arithmetic.

This procedure does not use a height conjecture. Its starting point is the classical encoding of parities by binary residues, studied by D. J. Bernstein and J. C. Lagarias in [*The 3x+1 Conjugacy Map*](https://doi.org/10.4153/CJM-1996-060-X), Canadian Journal of Mathematics 48 (1996), 1154–1169. We give the finite argument here. See also the [finite-prefix equivalence](../../ConjectureLab/CollatzCylinders.lean) and [periodic fragments](../../ConjectureLab/CollatzSparsePieces.lean).

## Finding the full periodic prefix

For a binary word $w$ of length $p\ge1$ with $j$ ones, compose the affine branches $z\mapsto(3^e z+e)/2$ for its bits $e$, whether or not they are the actual parities. The result on input $y$ is $(3^j y+c_w)/2^p$. The offset is given by $c_{\varnothing}=0$ and

$$
c_{we}=3^e c_w+e\,2^p .
$$

Set

$$
A_w=3^j-2^p,\qquad D_w(y)=A_w y+c_w,\qquad
\ell_w(y)=\nu_2 D_w(y),\quad \nu_2(0)=+\infty .
$$

**Prefix formula.** The number of consecutive matching bits between the itinerary of $y$ and $w^\infty$ is exactly $\ell_w(y)$.

One can work throughout with rational numbers having odd denominator. Their parity is defined by reduction modulo 2. A formal composition of $p$ branches on such an input gives an odd-denominator output if and only if each prescribed bit is correct. For the reverse implication, start with divisibility of the full numerator by $2^p$ in the ring of odd-denominator rationals. Modulo 2 the first numerator $3^e y+e$ must vanish, since later multipliers are odd and all subsequent offsets are even in the cleared expression. Hence $e$ equals the input parity. Cancel the first factor of 2 and repeat.

The fixed point $z=-c_w/A_w$ has odd denominator. Its formal output after $w$ is $z$ again, so it follows $w^\infty$. Two odd-denominator inputs of the same parity have output difference equal to their input difference times $1/2$ or $3/2$. At each matching step the valuation of their difference drops by exactly one, and valuation zero means different parities. Thus the matching length is $\nu_2(y-z)=\nu_2 D_w(y)$. Equal inputs give the infinite case.

A table of all words of lengths at most $L$ suffices to maximize $\ell_w(y)$. Equivalently, for each $p$ take the unique word $w$ of length $p$ satisfying $2^p\mid D_w(y)$. This word is indexed by $y\bmod 2^p$, since $A_w$ is odd and divisibility is equivalent to the first $p$ bits being correct. Other words of length $p$ have matching length less than $p$. A single table for $y\bmod 2^L$ supplies the true prefixes for all $p\le L$. At least $L$ bits match for the true length-$L$ word.

For each finite maximum $\ell$, choose any maximizing $w$ and write $\ell=np+r$ with $0\le r<p$. For $u$ the length-$r$ prefix of $w$, let $j_r$ be its number of ones. With $y'=T^{np}y$ and $z'=T^\ell y$, the formulas are

$$
y'=\frac{3^{nj}\big(D_w(y)/2^{np}\big)-c_w}{A_w},
\qquad z'=\frac{3^{j_r}y'+c_u}{2^r},
\qquad d_{\rm piece}=nj+j_r . \tag{1}
$$

Indeed a full copy gives $2^p D_w(T^p y)=3^jD_w(y)$. Iterate this identity and use the formula for $u$. Every division in (1) is exact, including division by the signed odd integer $A_w$. For an infinite maximum, $T^p y=y$ for the selected pattern. If $y>2$, a periodic orbit through $y$ cannot visit 1, since from then on the orbit stays in $\{1,2\}$.

## Detecting the first visit inside a transition

Handle $x=1$ by the empty word and $x=2$ by one zero. At every subsequent transition the initial state is $y>2$. If the finite transition ends at $z'>2$, no earlier state can have been 1 or 2. Keep the whole piece, add its odd count, and continue with $z'$.

If $z'\in\{1,2\}$, append its parity to the matched word of length $\ell$. Let $i$ be the last starting position of the pair $00$ in this word of length $\ell+1$. Then the first visit from $y$ is at shortcut time $i+2$. Indeed, on the first entry to $\{1,2\}$ from outside, the only possible edge is $4\to2$, followed by $2\to1$. This gives $00$ and the parities alternate from state 2 onwards. If entry occurs at the endpoint $z'=2$, the first visit is one step beyond this transition.

Only the suffix beginning at $\max(0,\ell-p-1)$ needs inspection. If $i+1+p<\ell$, periodicity would give a later $00$ at $i+p$, entirely within the matched word. Thus $i\ge\ell-p-1$. This argument also covers a pair that uses the appended bit. The odd count up to the visit is the number of ones in the first $i$ bits, since the next two are both zero. Use the quotient and remainder on division by $p$ to count them. The finite first-visit word is obtained by stopping at length $i+2$, adding the appended zero if necessary.

## The number of transitions

Every nonempty contiguous part of a periodic piece is a periodic piece. One may rotate the pattern to start at the required phase. Consequently, on a finite word the strategy of repeatedly taking its longest periodic prefix minimizes the number of pieces. To prove this, take any cover by $k\ge1$ pieces. The longest periodic prefix consumes at least its first piece. The remaining suffix is covered by at most $k-1$ pieces, by cutting the one straddling the new start if needed. Induction proves optimality.

On a nonterminal transition the prefix selected from the infinite itinerary is still the longest periodic prefix of the remaining first-visit word, if that visit occurs. A terminal transition may extend beyond the visit. Truncation then gives one periodic piece. If the first visit is one step beyond the transition, the last zero is one additional piece. Therefore the minimum number $g$ of periodic pieces of the finite first-visit word, when found, is the number of transitions taken plus one precisely in this last case. For $x=1,2$ use $g=0,1$ respectively.

Every block is a periodic piece. Conversely a periodic piece splits into whole copies of its pattern and at most one nonempty fragment, itself a block. Thus the least number $k$ of blocks satisfies

$$
g\le k\le 2g.
$$

In particular, after $K$ nonterminal transitions, any eventual first-visit word requires more than $K$ blocks. Under a promise of a cover by at most $K$ blocks, transition (1) and the terminal rule already give the exact clocks with no further search.

## Testing the exact block budget

For a decision with no promise, finding the clocks need not certify that $k\le K$. If $g>K$, reject. If $2g\le K$, accept. The following finite procedure also settles the intermediate case.

Represent the known word by pieces on intervals $[a_h,a_{h+1})$ with fixed starting phases and known lengths. There are at most $K$ such pieces after the test on $g$. For each $m\le K$ and every list of candidate patterns $w_1,\ldots,w_m$ with lengths $p_j\le L$, seek cuts

$$
0=c_0<c_1<\cdots<c_m=t,\qquad p_j\mid c_j-c_{j-1}.
$$

The case of the empty word is handled separately. Put $M=\operatorname{lcm}(1,\ldots,L)$. Enumerate residues of all $c_j$ modulo $M$, rejecting failures of the divisibility conditions, and all weak orders of the two lists of cuts, allowing coincidences between lists. Respect the known endpoints, their known order and residues, and the strict order within each list. Merge equal cuts and reject inconsistent equalities.

On each interval between successive distinct combined cuts, the active known pattern and candidate pattern are now fixed. Their phases at the left endpoint follow from the residues of that endpoint and the two starting cuts. Compare at most $M$ letters from these phases. If a first disagreement occurs at offset $b$ starting at zero, the interval has to have length at most $b$. If none occurs there is no upper constraint, since both periods divide $M$. In every case the length is at least one.

For each combined cut write $d=\rho_d+M n_d$ using its chosen residue $0\le\rho_d<M$. Each length constraint on $e-d$ becomes an integer interval, possibly empty or unbounded above, for $n_e-n_d$. Starting at zero, propagate the possible interval for $n_d$ by adding the interval of allowed differences. At a known cut intersect with its prescribed singleton. This is exact because sums of integer intervals are integer intervals, and each new constraint links consecutive cuts only. Nonempty possibilities at the end give a genuine cover. Conversely any cover occurs in one of the enumerated choices. Trying $m$ in increasing order also recovers the minimum whenever it is at most $K$.

## Arithmetic size and limits

For each word $0\le c_w\le3^p-2^p$ by the offset recursion. When $D_w(y)\ne0$,

$$
2^{\ell_w(y)}\le |D_w(y)|\le3^L(y+1).
$$

After $s$ steps the current state satisfies $y\le2^s x$. For $b=\log_2(x+1)+L\log_2 3$, each finite transition has length at most $s+b$. Thus $s+b$ grows by a factor at most two per transition. Even if the last zero is appended, the inspected length is at most $(2^K-1)b+1$. For fixed $K,L$, the states, intermediate powers and linear forms in (1) have $O_{K,L}(\log(x+1))$ bits. The powers can be obtained by repeated squaring. These bounds make no claim of a practical speedup for large $K,L$.

The algorithm detects first visits with a specified bound on the complexity of their parity words. There is no bound here on the required number of pieces for arbitrary $x$. A visit found beyond the block budget is still an exact visit, even though the conjunction in the decision problem is false.

## Scope of the formalization

[CollatzPeriodicJumps.lean](../../ConjectureLab/CollatzPeriodicJumps.lean) gives a declarative specification and proofs in the `ConjectureLab.Collatz.PeriodicJumps` namespace.

* `residual_iff` gives the exact prefix test by divisibility, including the case of an incomplete first copy. `fixed_iff` identifies a return, and `table_endpoint` proves the cleared identities behind (1) and the odd count.
* `jump_or_return`, `Jump.table_upper` and `Jump.unique` characterize the maximal finite transition and the periodic alternative. `terminal_clock` gives the two first-visit clocks from the terminal suffix.
* `Greedy.optimal` and `Greedy.compare_blocks` give the comparison of covering numbers. `Taken.exhausted` rules out a sufficiently small cover after nonterminal transitions.
* For $x>2$, `Found.sound` and `Found.unique` prove correctness and uniqueness of successful certificates, including the number of transitions. `Found.greedy` relates them to the greedy cover. `promised_first_visit` gives a certificate using at most $k$ transitions from `Sparse.Blocks l k x t` and `Delays.Clock x t d` when $l>0$.

The interval search for the exact block budget and the analysis of bit sizes are proved above in prose. The Lean file does not implement a running search algorithm. No height inequality enters the certificates or the algorithm. The separate [height estimates for these words](effective-sparse-blocks.md) concern bounds uniform in the initial state.
