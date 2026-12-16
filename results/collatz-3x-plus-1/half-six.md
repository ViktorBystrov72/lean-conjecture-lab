# A jump larger than 17 percent of the odd period at six half-turn mismatches

Suppose a positive integer Collatz cycle stays at or above $H=2^{71}$
and has $q=137528045312$ odd operations and $p=217976794617$ halvings.
These counts follow at ordinary period $355504839929$ from
[High.long_counts](../../ConjectureLab/CollatzHeightPeriods.lean).
Write $n=q/2=68764022656$ and
$$
 2^{e_i}X_{i+1}=3X_i+1,\qquad i\bmod q,
$$
with all $X_i$ odd. Define
$$
 s=\#\{i:e_i\ne e_{i+n}\},\qquad
 \Delta=\max_i |e_i-e_{i+n}|.
$$

**Theorem.** If $s=6$, then
$$
                  \boxed{\ \Delta>0.34n=17q/100\ }.
$$
There is exactly one reversal of the order of the two starting
inputs among the three pairs of blocks between mismatches.

Together with [the half-turn bound](half-turn.md), this gives
$s\ge8$ whenever $\max e_i\le1+17q/100$. The bound on the largest
exponent is an additional hypothesis for this corollary. The theorem
leaves open both the existence of the cycle and the six-mismatch case.

The proof first locates the low inputs under the provisional bound
$\Delta\le0.34n$. It then uses two positive integer expressions.
In each, the common power of 3 comes from two lengths of agreement.
The common power of 2 appears after cancelling a product of inputs.
The two resulting size constraints cover complementary ranges.

## 1. Opposite blocks

Use normalized logarithms $L(x)=(\log_2 x)/n$ and set
$$
 \alpha=\log_2 3=1+\beta,\qquad \tau=p-q\alpha.
$$
We use $0.5849<\beta<0.585$ and $0<\tau<1$, as in
[the half-turn proof, §1](half-turn.md).
The positive corrections $\log_2(1+1/(3X_i))$ sum to $\tau$.
The total correction to $L$ over any segment of length at most $q$
is at most $\tau/n$.

Assume $s=6$. Cut the word immediately after each mismatch. There
are three pairs of opposite blocks, indexed cyclically by $i=1,2,3$.
In each pair all exponents except the terminal one agree. Denote the
length by $na_i$, the smaller of the two exponent sums by
$A_i=n(a_i+E_i)$, and the two starting inputs by $x_i<y_i$.
The smaller input need not be on the side of the smaller exponent sum.
We have $E_i\ge0$ and $\sum a_i=1$. Write $l_i=L(x_i)$ and
$$
 d_i=\frac{p/2-\text{sum of the next }n\text{ exponents from }x_i}{n}.
$$
Then
$$
 |L(y_i)-l_i-d_i|\le\tau/(2n),\qquad d_i>0.                      \tag{1}
$$
Indeed $n\alpha=(p-\tau)/2$, and $nd_i$ is a half-integer.
The order persists up to the last input in each pair.

Call the transition after pair $i$ a reversal if the smaller side
leads to $y_{i+1}$. Write $P_i$ for the exponent sum on the larger
side minus that on the smaller side. Sliding a half-lap by one block
gives
$$
 P_i/n=
 \begin{cases}
 d_i-d_{i+1} & \text{without a reversal},\\
 d_i+d_{i+1} & \text{at a reversal}.
 \end{cases}                                                     \tag{2}
$$
There are either one or three reversals, since following three
blocks sends a start to its opposite. We have
$$
 M=\frac1{2n}\sum_i |P_i|=\beta+\tau/(2n)-\sum_i E_i,
 \qquad d_i\le M,\qquad \Delta=\max_i|P_i|.                      \tag{3}
$$
For the middle inequality, track the signed half-lap imbalance
starting at $x_i$. In three blocks it changes from $d_i$ to $-d_i$
with total variation $2M$.

Expanding the recurrence and subtracting within each pair cancels
the identical additive terms, including the final added 1. The
difference of the two starting inputs divided by $2^{A_i}$ is
therefore a positive odd integer
$$
 h_i=(y_i-x_i)/2^{A_i},\qquad L(y_i)\ge a_i+E_i.                  \tag{4}
$$
In fact the two final powers of 2 differ and the outputs are odd.

For $na_i>1002$, take the last offset $k_i$ of an input at most
$2^{1000}$ on the smaller side, when it exists, and put
$w_i=\max(0,\beta k_i-1002)/n$. Put $w_i=0$ in all other cases.
Call $i$ active when $w_i>0$. The proof of
[the projection estimate (4), §2](shift-orders.md) applies unchanged
to two copies and three projected blocks. It uses only $r\le8,D\le12$.
In particular
$$
 W=\sum_i w_i>\beta\cdot9830000000/n>W_0=0.0836.                 \tag{5}
$$
For clarity, both sides at offset $k$ in a pair differ by a
nonzero multiple of $2^{na_i-k}3^k$ by the common prefix and suffix.
Only the smaller side on a long block can contain low inputs.
The sum of reciprocal weights over the selected prefixes is bounded
by the [43-position estimate](score.md) with at most 42 missing
terms per prefix, as in the cited projection estimate.

On each active pair, the excess of the common prefix of length $k_i$
over its length is at most $nE_i$. The low input there gives
$$
 E_i\ge l_i+w_i+2/n,\qquad a_i+w_i\le d_i.                       \tag{6}
$$
The latter follows by comparing (1) and (4). Starting at $x_i$,
a segment of whole blocks of total length at most $q$ ends with log
less than $\beta$ times its normalized length minus $w_i$.
Indeed its first block contributes at least $E_i$ in excess, with $2/n$
more than needed to absorb all corrections.

## 2. The only case that could have three small jumps

If an active $i$ ends in a reversal, the larger input of the next
pair has log below $\beta a_i-w_i$. The larger input of the pair
after that has log below $\beta(a_i+a_{i+1})-w_i$. For the latter
bound either of the two intervening starts is at most the larger,
and the slack in (6) covers the extra correction. By (4),
$$
  1\le\alpha^2 a_i-(1+\alpha)w_i.                               \tag{7}
$$
With three reversals $M=d_1+d_2+d_3$. If at least two pairs are
active, (6)–(7) imply $M\ge2/\alpha^2>\beta+\tau/(2n)$, a contradiction.
With just one active pair, $a_i\le M-W\le\beta-2W$ by (3), (6),
and $\alpha^2(\beta-2W)-(1+\alpha)W<1$, again impossible.
This proves the assertion about reversals without any bound on $\Delta$.

Number the pairs so that only the transition $3\to1$ reverses
the order. Use
$$
 (a,b,c)=(a_1,a_2,a_3),\qquad(d,m,e)=(d_1,d_2,d_3),
 \qquad Q=d+e,\qquad t=\Delta/n.
$$
In particular $d+e\le t,\ |m-d|\le t,\ |m-e|\le t$.
For the rest of the proof assume $t\le0.34$.

* If 3 is active, then $t\ge e\ge c\ge1/\alpha^2>0.34$.
* If 1 and 2 are both active, (3), (6) give
  $a+b\le d+M-W\le d+\beta-2W-l_1$.
  Also $l_1+d\ge\alpha c-e-1/n$ by (1), (4) and the transition
  from $x_3$ to $y_1$ with exponent sum $A_3$.
  Therefore $c\ge1-t-\beta+2W$ and
  $1+\beta c\le2t+\beta-2W+1/n$. Combining these gives
  $(2+\beta)t\ge\alpha(1-\beta+2W)-1/n$, impossible at $t\le0.34$.
* If only 1 is active, then
  $a\le d-W,\ b\le\beta a-W+d,\ c\le\beta(a+b)-W+e$.
  The second inequality uses the larger start of pair 1 to bound
  the larger start of pair 2. The third follows from the smaller
  path through the first two pairs and (1) at pair 3.
  Hence $1+(1+\alpha+\alpha^2)W\le\alpha(1+\alpha)d+e
  \le\alpha(1+\alpha)t$, also impossible.

Thus only pair 2 is active. Using the path from $x_2$ through $x_3$
to $y_1$ gives
$$
 b\le m-W,\qquad c\le\beta b-W+e,\qquad a\le\beta(b+c)-W.          \tag{8}
$$
The first inequality is (6). For the second one use (1) at pair 3
and the slack in (6). In particular
$$
 1+(1+\alpha+\alpha^2)W\le\alpha^2m+\alpha e,\qquad
 e\le 2t-m\le0.68-m.                                              \tag{9}
$$
The latter inequality uses $m-d\le t$ and $d+e\le t$.
Since $\alpha^2-\alpha<0.928$ and
$1+(1+\alpha+\alpha^2)W-0.68\alpha>0.348$, it follows that
$m>0.375>t$. Thus
$$
 r=m-d>0,\qquad f=m-e>0,\qquad M=m,\qquad
 m\le\beta-W<0.502.                                              \tag{10}
$$
Here we used (2), (3), (6). The smaller sides have exponent sums
$A_1+nr,A_2,A_3$ and the larger sides $A_1,A_2+nf,A_3+nQ$.

## 3. How much of the separation is left?

Put $u=l_2$ and
$$
 z_i=l_i+d_i-a_i-E_i .
$$
By (1) and (4), $z_i\ge-1/n$. We have
$$
 u\le\beta-W-m,\qquad l_3\le\beta b-W,\qquad
 l_1\le\beta(b+c)-W-d+1/n.                                      \tag{11}
$$
The first inequality follows from (3), (6), (10).
The other two follow along the smaller path from $x_2$.
On the path $x_1\to x_2$ the normalized correction $\xi$ satisfies
$0\le\xi\le1/n$ and
$$
              m+u-\alpha a=z_1+\xi.                            \tag{12}
$$
The analogous identity
at pair 2 is $m+l_3-\alpha b=z_2+\xi'$ with
$0\le\xi'\le1/n$.

By (6), (11), (12) and the definitions of $z_i$,
$$
 \alpha a\le\beta-W-z_1,\qquad
 b\le m-W-z_2,\qquad c\le\beta b-W+e-z_3 .
$$
Summing the length bounds and using (9) gives
$$
\begin{aligned}
 z_1+\alpha^2z_2+\alpha z_3
 &\le \alpha^2m+\alpha e-1-(1+\alpha+\alpha^2)W\\
 &\le(\alpha^2-\alpha)m+0.68\alpha-1-(1+\alpha+\alpha^2)W .
\end{aligned}                                                    \tag{13}
$$
Since each $z_i\ge-1/n$, we can use the separate bounds
$$
 z_1<0.928m-0.348,\qquad
 z_2<(0.928m-0.348)/\alpha^2<0.048.                              \tag{14}
$$
For the rounding in both inequalities it suffices that
$0.68\cdot1.585-1-(1+1.5849+1.5849^2)\cdot0.0836+6/n<-0.348$.

## 4. Two divisibilities

By the exact subtraction in (4),
$$
\begin{aligned}
 3^{na}h_1&=y_2-2^{nr}x_2,\\
 3^{nb}h_2&=2^{nf}y_3-x_3,\\
 3^{nc}h_3&=2^{nQ}x_1-y_1 .
\end{aligned}                                                    \tag{15}
$$
All three right sides are positive. Multiply the first two equations
by $x_3,x_2$ and add. This gives
$$
 D_{12}=3^{na}x_3h_1+3^{nb}x_2h_2
       =2^{A_2}x_3h_2-2^{nr}x_2x_3+2^{nf}x_2y_3 .                  \tag{16}
$$
Thus $D_{12}>0$ is a multiple of
$3^{n\min(a,b)}2^{n\min(A_2/n,r,f)}$. The right side before
cancellation is less than $x_3y_2+2^{nf}x_2y_3$, whose normalized
log is at most $l_3+u+m+2/n$ by (1) and $f+e=m$.
Using (12) and the corresponding identity at pair 2 gives
$$
 \min(A_2/n,r,f)\le\max(l_3+z_1,u+z_2)+3/n.                    \tag{17}
$$

**Case $m\ge0.412$.** Both $r$ and $f$ are at least $2m-0.68$
since $d,e\le0.68-m$. Also
$A_2/n=u+m-z_2>m-0.048>2m-0.68$ by (10), (14).
On the other hand (8), (11), (14) give
$$
 l_3+z_1<1.513m-0.480,\qquad u+z_2<0.550-m.
$$
Both bounds plus $3/n$ are below $2m-0.68$ for $m\ge0.412$,
contradicting (17).

**Case $0.375<m<0.412$.** Multiply the first and third equations
of (15) by $x_1,x_2$ and add. Now
$$
 D_{13}=3^{na}x_1h_1+3^{nc}x_2h_3
       =2^{A_2}x_1h_2+(2^{nQ}-2^{nr})x_1x_2-2^{A_1}x_2h_1 .       \tag{18}
$$
This positive integer is a multiple of
$3^{n\min(a,c)}2^{n\min(A_1/n,A_2/n,r,Q)}$.
We have $a<0.317$ by (8), $b<0.329$ and $c>a$.
The upper bound $D_{13}<x_1y_2+2^{nQ}x_1x_2$ has normalized
log at most $l_1+u+m+2/n$ since $Q\le t<m$. By (12),
$$
 \min(A_1/n,A_2/n,r,Q)\le l_1+z_1+3/n.                         \tag{19}
$$
We check all four entries of this minimum.

* Since $d\ge m-0.34$, (14) gives
  $A_1/n-l_1-z_1=d-2z_1>0.356-0.856m>0.003$.
* $A_2/n>m-0.048>0.327$.
* From (9), $e>0.899-1.585m$. Both $Q=d+e$ and $r=m-d$
  are at least $m-0.34+e$, so both exceed $0.559-0.585m>0.317$.

Finally, by (8)–(9),
$$
 a\ge1-\alpha b+W-e\ge1+(1+\alpha)W-0.68-\beta m>0.294 .
$$
Therefore (11), (14) give
$$
 l_1+z_1
 <0.502-0.5849\cdot0.294+0.34-m+0.928m-0.348+1/n<0.296 .
$$
Thus each of the four entries exceeds the right side of (19).
This contradiction proves the theorem.

## Sources

* The [half-turn paper proof](half-turn.md) and its
  [Lean counterpart](half-turn-lean.md) give the bound $s\ge6$.
  The 43-position estimate supporting (5) is from
  [the reciprocal bounds](score.md).
* The [Armstrong notebook on large letters and rotation distance](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/largest-letter-rho-reduction.md)
  gives a general large-letter consequence from small rotation
  distance. The [half-period approximation notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md)
  studies two pairs of blocks. Both are AI-assisted research notes.
* Published background on the period and the verification floor
  includes [C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
  Journal of Integer Sequences 26 (2023), Corollary 29, the
  [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
  and [D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0),
  Journal of Supercomputing 81 (2025).
