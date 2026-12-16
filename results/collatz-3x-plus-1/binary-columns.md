# Eleven and thirteen mismatches for shifts of orders seven and eight

Suppose a positive Collatz cycle of ordinary length $355504839929$
stays at or above $H=2^{71}$. By the
[count reduction](../../ConjectureLab/CollatzHeightPeriods.lean)
its odd inputs satisfy
$$
 2^{e_j}X_{j+1}=3X_j+1,\qquad q=137528045312,\qquad
 \sum_{j\bmod q}e_j=p=217976794617 .
$$
Write $n=\gcd(h,q)$, $r=q/n$ and $s(h)=\#\{j:e_j\ne e_{j+h}\}$.

**Theorem.** For every shift of either order,
$$
            r=7\ \Longrightarrow\ s(h)\ge11,\qquad
            r=8\ \Longrightarrow\ s(h)\ge13.
$$
No assumption is made about orbits outside the cycle. The result
restricts the exponent word and leaves existence at this period open.

A column consists of the $r$ exponents at one residue modulo $n$.
At equality in the older bounds $10,12$, each nonconstant column
would have just two changes when read in steps of $h$. We compare
this ordering to the chronological ordering in steps of $n$.
After locating the small inputs, the first two chronological copies
must differ in every nonconstant column except one. The last step
uses divisibility by powers of both $2$ and $3$ across that column.

## 1. Blocks and their weights

Let $D$ be the number of nonconstant columns. Each costs at least two
changes. By [the shift bounds, §§2–4](shift-orders.md), $D\ge5$ for
$r=7$ and $D\ge6$ for $r=8$. Assume the theorem false. We must have
$(r,D)=(7,5)$ or $(8,6)$ and $s(h)=2D$. In each nonconstant column
two distinct values occur, each on a single cyclic interval in the
ordering by $h$.

Cut the projection modulo $n$ after every nonconstant column. Index
the resulting $D$ blocks cyclically by $i$. Put
$$
 L(x)=\frac{\log_2 x}{n},\qquad
 \alpha=\log_2 3=1+\beta,\qquad \tau=p-q\alpha.
$$
We use $0.5849<\beta<0.585$ and $0<\tau<1$. The positive corrections
to the homogeneous log increment sum to $\tau/n$ over the whole
cycle. Write $na_i$ for the length of block $i$ and $nA_i=n(a_i+E_i)$
for its minimum exponent sum over the $r$ copies. Thus $\sum a_i=1$
and $E_i\ge0$. Copies agree except possibly at the last exponent,
called the terminal. The minimal copy means the copy with the least
starting input, which need not have the least terminal.

Recall three consequences of affine expansion.

* If two strings of $l$ steps agree except possibly at the last
  exponent, with sums $u,v$, inputs $x,y$ and outputs $x',y'$, then
  $3^l(y-x)=2^v y'-2^u x'$. In particular $2^{\min(u,v)}\mid y-x$.
  Starts are distinct because $\gcd(p,q)=1$. A nonminimal copy of $i$
  therefore starts with log at least $A_i$.
* If two terminals at $i$ agree, the two starts differ by a multiple
  of $2^{n(A_i+A_{i+1})}$, since the next prefix also agrees.
  If the next terminals agree too, include $A_{i+2}$ as well.
* Copies with the same terminal at $i$ have outputs differing by a
  multiple of $3^{na_i}$, since their exponent sums agree.

Use the active blocks of [the shift bounds, §2](shift-orders.md)
with weights divided by $n$. For $na_i>1002$ let $k_i$ be the last
offset of an input at most $2^{1000}$ in the minimal copy, if one
exists. Set $w_i=\max(0,\beta k_i-1002)/n$ in that case and zero
otherwise. A block is active when $w_i>0$. We have $w_i\le\beta a_i$.
The estimate (4) in that note uses only $D\le12,r\le8$, so
$$
 W=\sum_i w_i>\frac{\beta\cdot9830000000}{n}.
$$
Write
$$
 t_i=a_i+w_i,\quad R_i=\beta a_i-w_i=\beta t_i-\alpha w_i,\quad
 P=\sum_i t_i=1+W,\quad C=\sum_i R_i=\beta-W,\quad
 F=\beta-\sum_i E_i .
$$
All $R_i$ are nonnegative. If $i$ is active and the log of its
minimal start is $H_i$, the common prefix ending at the last small
input gives
$$
 E_i\ge H_i+w_i+2/n,\qquad H_i+F\le C-2/n.                    \tag{1}
$$
Indeed the prefix excess over its length is at most $nE_i$ and
its homogeneous log increment is $\beta k_i$ minus that excess
in unnormalized units. In particular $A_i\ge t_i$ for every block.

A projected lap consists of $n$ successive steps. Its homogeneous
increase in $L$ is at most $F$. Thus the next copy of an active
block after its minimal copy has log at most $C$, giving
$t_i\le C$ for active $i$. More generally, from a minimal active
start the log after any nonempty string of whole blocks of length
at most $q$ is at most the sum of the corresponding $R_i$.
Indeed $E_i-w_i$ on the initial block absorbs both the starting
log and the entire correction.
Consequently, if a block $J$ immediately follows an active $I$, its
first two starts after the minimal $I$ have logs at most $R_I$ and
$R_I+C$, respectively. At least one is nonminimal, so
$$
                          t_J\le C+R_I.                     \tag{2}
$$

Let $ng_i>0$ be the difference of the two terminals at $i$ and let
$k'_i$ be the number of larger terminals there. Summing all exponent
sums gives
$$
 \sum_i k'_i g_i=rF+\tau/n,\qquad 1\le k'_i\le r-1,\qquad
              0<F<\sum_i g_i.                               \tag{3}
$$
Positivity follows because $n\sum k'_i g_i$ is a positive integer
and $\tau<1$. In particular $C>0$.

We will use the margin $K=P-(D-1)C$ and the number
$M=\max(0,\beta(D-2)C-\alpha W)$. The needed numerical bounds are
$$
\begin{array}{c|ccc}
 r&W&C&K\\ \hline
 7&>0.292&<0.293&>0.120\\
 8&>0.334&<0.251&>0.079
\end{array}
$$
and, in both rows,
$$
 M<0.060<K,\quad \alpha W/\beta-(D-3)C>0.150,\quad
 (2\beta-1)C<K,\quad 3C/4<(1+\alpha)K.                        \tag{4}
$$
These follow by the displayed bounds for $\beta,W,C$.

## 2. Placing the minimal active copies

Let $m$ count active blocks. Since $\alpha W/\beta\le\sum_{\rm active}t_i
\le m C$, (4) gives $m\ge D-2$. Any two distinct active blocks
have $t_i+t_j>C$.

* For $m=D$, the sum is at least $P-(D-2)C=C+K$.
* For $m=D-2$, each active $t_i$ exceeds $0.150$ by (4). Also
  $\sum_{\rm active}R_i\le M$.
* For $m=D-1$, if a pair had sum at most $C$, then
  $\sum_{\rm active}t_i\le(D-2)C$ and $\sum_{\rm active}R_i\le M$.
  The inactive block would have weight at least $C+K$, in conflict
  with (2).

Follow a minimal active start to the start of the next active block.
If that start is nonminimal, its $t$ is at most the sum of $R_i$
on the intervening arc, including the starting block and excluding
the target. Two such failures are impossible, since these arcs are
disjoint and two distinct active weights sum to more than $C$.
There must be one failure, since otherwise a minimal start would
recur after one projected lap. Begin the numbering at the minimal
copy of the target of the unique failure. Then all active copies
numbered $0$ in this
lap are minimal. Number subsequent laps $1,\ldots,r-1$.

For every active $i$ we claim
$$
                             t_i+t_{i+1}>C.                 \tag{5}
$$
Only an inactive successor needs consideration. With just one inactive
block the left side is at least $C+K$. If two inactive blocks are
separated, the other has weight at most $C+M$ by (2), giving a lower
bound $C+K-M$. If they are adjacent, write the order as $I,T,U$,
where $I$ is active and $T,U$ are inactive. If $t_I+t_T\le C$, then
$t_U\ge C+K$. The first two starts of $U$ after minimal $I$
instead give
$$
 t_U\le C+R_I+\beta t_T\le C+\beta C-\alpha w_I\le C+M.
$$
For the last inequality use $\alpha w_j\le\beta C$ for the other
$D-3$ active blocks. This proves (5).

Write $i_j$ for the terminal of block $i$ in lap $j$. By (5),
$i_0\ne i_1$ at every active block, because their starting logs
are at most $C$ by (1). They cannot differ at **all** blocks.
If they did, the normalized excess over the minimum sums in the first
two laps would be at least $\sum_i g_i$. At the initial active block $J$,
the log of start $2$ would then be bounded by
$$
              H_J+2F-\sum_i g_i+\tau/n<C.
$$
This start would need a third terminal by (5), which is impossible.

## 3. The only possible equality

If the two inactive blocks are separated, let one be preceded by $I$
and the other by $J$. The first two starting logs at the block after
$I$ are at most $C+R_I$. Its weight plus that of its successor is
at least $C+K-R_J>C+R_I$ by (2), (4). Thus its two terminals differ,
and the same holds at the other inactive block. This is impossible.

For adjacent inactive $T,U$ after $I$, the first two starts of $T$
have logs at most $C+R_I<C+K\le t_T+t_U$. Thus only $U$ can have
$U_0=U_1$. The unique failure in §2 must occur across $T,U$,
since any active block followed immediately by another has
$R_i\le M<0.150<t_{i+1}$.

If there is just one inactive block $U$, it must have $U_0=U_1$.
Write $T$ for its active predecessor and $B$ for its active successor.
The equality requires
$$
                     C+R_T\ge t_U+t_B\ge C+K .              \tag{6}
$$
If the unique failure occurred elsewhere with target $J$, then
$t_J\le\beta C$ because its predecessor is active. Since $J\ne B$,
the sum $t_U+t_B$ would be at least $C+K+(C-t_J)$, contradicting
$R_T\le\beta C$ and (4).

Thus in every remaining case the numbering starts at $B$, directly
after $U$. In cyclic order we have
$$
                B,\ B',\ \ldots,\ T,\ U ,
$$
where $B,B'$ are active and only $T$ could also be inactive.
Every block except $U$ has different terminals in laps $0,1$.
Set $G=\sum_{i\ne U}g_i$. The argument after (5) shows that
$U_0=U_1$ must be the smaller value and $G<F$. Indeed if the
first two laps had normalized excess at least $F$, (1) would give starting log
less than $C$ at copy $2$ of $B$.

For later use,
$$
 t_T+t_U+t_B\ge 2C+K,\qquad
 \alpha t_U+t_B+t_{B'}>2C.                                  \tag{7}
$$
In the first sum every omitted block is active. In the second
the only omitted inactive block could be $T$, of weight at most
$C+M$ by (2), so even $t_U+t_B+t_{B'}\ge2C+K-M$.

## 4. Two orderings of the columns

Write $b_j$ for the starting input of $B$ in lap $j$. The starts
$b_0,b_1,b_2$ have logs at most $2C$ by (1).
So do the starts of $T$ in these laps if $T$ is active.
If $T$ is inactive their logs are at most $2C+M$, by the bound
on the sum of active $R_i$.

We must have $U_2\ne U_0$. Otherwise $T_2$ agrees with one of
$T_0,T_1$, so the corresponding starts agree through both terminals
$T,U$ and have a difference divisible by
$2^{n(A_T+A_U+A_B)}$, contradicting (7). The normalized excess in
the first three laps is now at least $\sum g_i>F$. In particular
$L(b_3)<2C$.

Among $j,k\in\{0,1,2,3\}$ with $j\ne k$, we cannot have both
$U_{j-1}=U_{k-1}$ and $B_j=B_k$ (indices modulo $r$). Otherwise
$b_j-b_k$ is a nonzero multiple of
$$
                   3^{na_U}2^{n(A_B+A_{B'})}.
$$
Since $U$ is inactive, $a_U=t_U$, and (7) rules this out.
Apply the observation to $j,k=1,2$ and use $B_0\ne B_1$.
Then $B_2=B_0$, so $U_{r-1}\ne U_1$ by comparing $0,2$.
Now $U_{r-1}=U_2$ are both larger terminals, forcing $B_3\ne B_0$.
Hence
$$
 B_0=B_2\ne B_1=B_3,\qquad
 U_0=U_1<U_2=U_{r-1}.                                        \tag{8}
$$

Replacing $h$ by $-h$ preserves the count. Let $u=h/n$ after
this choice, $1\le u\le r/2$. For $u=1$ the alternating pattern
in $B$ already costs at least four changes. For $r=7,u=3$ the
ordering $0,3,6,2,5,1,4$ contains the same alternation at $0,3,2,1$.
There remain two possibilities.

| $r,u$ | Order in steps of $u$ | Possible indices of the larger terminal in $U$ |
|---|---|---|
| $7,2$ | $0,2,4,6,1,3,5$ | exactly $2,4,6$ |
| $8,3$ | $0,3,6,1,4,7,2,5$ | a subset of $4,7,2,5$ containing $7,2$ |

Here (8) and the single-interval condition give the last column.
Thus $U_3=U_0$ and $k'_U\le4$. By (3) and $G<F$,
$$
 k'_U g_U\ge rF+\tau/n-(r-1)G,\qquad
                G+g_U>(1+1/k'_U)F\ge5F/4.
$$
The first three laps give
$$
                L(b_3)\le H_B+3F-G-g_U+\tau/n<7C/4 .
$$
If $T$ is inactive, going from $b_3$ to the start of $T$ adds
at most $M+\tau/n$, giving a log below $2C+K$.
If $T$ is active, (6) gives $R_T\ge K$ and $t_U\ge K$.
Thus going from $b_3$ to $T$ adds at most
$C-R_T-\beta t_U+\tau/n\le C-\alpha K+\tau/n$.
By (4) the resulting log is again less than $2C+K$,
with room for $\tau/n$ by the displayed numerical margins.

But $T_3$ must agree with one of $T_0,T_1$, and $U_3=U_0=U_1$.
Agreement in both terminals contradicts the first inequality
of (7). This completes the proof.

## Background

The input estimate is the [43-position reciprocal bound](score.md),
used through [the projection argument](shift-orders.md).
For an earlier use of common terminal prefixes and the ordering of
chronological copies see [the quarter-turn argument](quarter-turn.md).
The [Armstrong research notebook on rotation distance](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/largest-letter-rho-reduction.md)
is an AI-assisted research source. Published context includes
[C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf),
Journal of Integer Sequences 26 (2023), Corollary 29, the
[corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
and [D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0),
Journal of Supercomputing 81 (2025).
