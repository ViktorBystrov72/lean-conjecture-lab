# Every order of shift in the odd-step exponent word

Suppose an ordinary positive Collatz cycle of length $355504839929$
stays at or above $H=2^{71}$. By the
[count reduction](../../ConjectureLab/CollatzHeightPeriods.lean)
the odd inputs $X_i$ and exponents $e_i$ satisfy, cyclically,
$$
 2^{e_i}X_{i+1}=3X_i+1,\quad e_i\ge1,\quad
 q=137528045312,\quad \sum_{i\bmod q}e_i=p=217976794617.
$$
The $X_i$ are distinct since $\gcd(p,q)=1$. Let $0<h<q$ and write
$$
 n=\gcd(h,q),\qquad r=q/n,\qquad s=\#\{i:e_i\ne e_{i+h}\}.
$$
Thus $r$ is the order of the shift. The following table includes
the previously separate [half-turn](half-turn.md) and
[factor bounds](aperiodicity.md) to cover **every nonidentity shift**.

| Order or additional condition | At least this many mismatches | Argument |
|---|---:|---|
| $2$ | 6 | [Half-turn](half-turn.md) |
| $4$ | 6 | §§2–4 |
| $7$ | 10 | §§2–4 |
| $8$ | 12 | §§2–4 |
| $r\ge14$ | 89,406 | §1 |
| $r\ge16$ | 13,496,934 | §1 |
| $r\ge28$ | 57,162,187 | [Factor bounds, §2](aperiodicity.md) |
| $n\le1792$ | 149,836,038 | [Factor bounds, §2](aperiodicity.md) |

Only $2,4,7,8$ divide $q$ strictly between 1 and 14. We make no
assumption about convergence of other starting values. The table
does not decide existence of the cycle.

Set $\alpha=\log_2 3$, $\beta=\alpha-1$, $\tau=p-q\alpha$,
$d=2121888820$, $c=2784/4300$ and $L_0=8800000000$.
We use $0.5849<\beta<0.585$, $0<\tau<1$ and
$$
 3d<\sum_{i\bmod q}\frac H{X_i},\qquad
 \sum_{i\in U}\frac1{43}\sum_{j=0}^{42}\frac H{X_{i+j}}
          <c\max(|U|,L_0)                                  \tag{1}
$$
for any set $U$ of positions. These are [the reciprocal estimates](score.md)
(1), (5), with $R=H,\ M=4/3$ and the last row of the table.
Pad a small set to $L_0$ positions with arbitrary other starts. The
base-two log correction at step $i$ is $\log_2(1+1/(3X_i))$. These
corrections are positive and sum to $\tau$ over a lap.

## 1. Keeping one occurrence and bounding later ranks

Fix $t\ge1$ with $t+42<q$. Let $P$ be the number of distinct length
$t+42$ cyclic factors of the exponent word. Then
$$
                       P\le n+(t+42)s.                      \tag{2}
$$
Indeed the translate by $h$ has $n$ cycles on the positions. Deleting
the edges with different factors costs at most $t+42$ edges per letter
mismatch, and the factor is constant on each remaining component.

Order the occurrences of each factor by increasing starting input,
with ranks starting at zero. The order persists up to and including
the output of the factor. At each offset $j=t,\ldots,t+42$ the difference
of any two such inputs is divisible by $2\cdot3^j$. This follows by
subtracting the first $j$ recurrences and using oddness of both inputs.
At rank $a\ge1$ the reciprocal weight averaged over those offsets is
at most $z_t/a$, where
$$
                 z_t=\frac H{86}\sum_{j=t}^{t+42}3^{-j}.
$$
For rank zero use (1) with $U$ the $P$ representative starts shifted
forward by $t$. For multiplicity $m$ the sum over all other ranks is
at most $z_t\mathcal H_{m-1}$, with $\mathcal H_l=\sum_{a=1}^l1/a$.
Comparing the inserted or removed summands with $1/14$ gives
$\mathcal H_{m-1}\le\mathcal H_{13}+(m-14)/14$.
All occurrences together cover each input 43 times, so
$$
 3d<c\max(P,L_0)+z_t\big((\mathcal H_{13}-1)P+q/14\big).
$$
For each row below
$$
           P_*(t)=\frac{3d-z_t q/14}{c+z_t(\mathcal H_{13}-1)}>L_0,
$$
hence $P>P_*(t)$. Apply (2) with the indicated upper bound $n_0$ on $n$.

| $n_0$ | $t$ | $\lfloor(P_*(t)-n_0)/(t+42)\rfloor+1$ |
|---|---:|---:|
| $q/14$ | 53 | 89,406 |
| $q/16$ | 49 | 13,496,934 |

## 2. Cutting the projection into blocks

For the three remaining orders $r=4,7,8$, view the word as $n$ columns
indexed modulo $n$, each containing $r$ copies. The shift visits the
whole column cyclically. Let $D$ count the nonconstant columns.
We have $D>0$ since otherwise $r\mid p$. Each nonconstant column costs
at least two mismatches, so $s\ge2D$. Suppose, respectively,
$$
                    D\le2,\quad D\le4,\quad D\le5.             \tag{3}
$$
Cut the projection immediately after each nonconstant column. Its $D$
cyclic blocks have lengths $a_i$ summing to $n$. The $r$ copies of block
$i$ agree except possibly at the last exponent. Let $a_i+E_i$ be the
minimum of their exponent sums. Thus $E_i\ge0$.

In any two copies with starts $x,y$, outputs $x',y'$ and sums $u,v$,
the expanded additive terms coincide, including the last added 1. Hence
$$
                       3^{a_i}(y-x)=2^v y'-2^u x'.
$$
The starts differ by a nonzero multiple of $2^{a_i+E_i}$. The same
argument applied to the remaining segment at offset $k<a_i$ gives a
multiple of $2^{a_i-k}$, and subtraction along the common prefix gives
divisibility by $3^k$. Thus input differences there have magnitude at
least $2^{a_i-k}3^k\ge 2^{a_i}$. The order of the copies is unchanged
up to their last inputs. Call the copy with least starting input minimal.

Call an input low if $X\le2^{1000}$. In a block of length $a_i>1002$
only the minimal copy can contain low inputs. If any occur there, denote
their last zero-based offset by $k_i$ and put
$$
        w_i=\max(0,\beta k_i-1002).
$$
Otherwise, including on short blocks, put $w_i=0$. Call $i$ active when
$w_i>0$. At a last low input the homogeneous log increment over the common
prefix is $\beta k_i$ minus the excess of its exponent sum over $k_i$.
The correction is nonnegative and the initial log is positive. Thus
$E_i\ge w_i$. Also $w_i\le\beta a_i$.

Write $K$ for the sum of the selected prefix lengths $k_i+1$, including
those on long blocks where $w_i=0$. All inputs above the low threshold
together have reciprocal weight less than one, since $qH<2^{1000}$.
Short blocks cost at most $12\cdot8\cdot1002$ even with the loose bound
$D\le12$. Apply (1) to the union of the selected prefixes as window
starts. At most the first 42 terms of each prefix are undercounted in
the average and each costs at most one. Consequently
$$
 3d<1+12\cdot8\cdot1002+42\cdot12+c\max(K,L_0).
$$
In particular $K>9831000000$ and
$$
            W=\sum_i w_i\ge\beta(K-12)-12\cdot1002
                        >\beta\cdot9830000000.             \tag{4}
$$

## 3. Two opportunities to see a large copy

For active $i$ let $j$ run from $i$ up to but excluding its next
occurrence in the projection. Sums below follow this cyclic order.
With $\Delta=\sum_{l=i}^{j-1}a_l$ we claim
$$
 a_j\le\beta(n+\Delta)-W-\sum_{l=i}^j w_l .                    \tag{5}
$$
Start at the last low input of the minimal copy of $i$. If $j=i$,
the next start of $i$ is $n-k_i$ steps ahead and is nonminimal.
Its log is at least $a_i+E_i$ by the start separation. An upper bound
is $1000+\beta(n-k_i)-\sum_{l\ne i}w_l+\tau<\beta n-W$.
This proves (5) at $j=i$.

For $j\ne i$ consider the two starts of $j$ at distances
$\Delta-k_i$ and $n+\Delta-k_i$. At least one is nonminimal and has
log at least $a_j+w_j$. The first log is bounded above by
$$
 1000+\beta(\Delta-k_i)-\sum_{i<l<j}w_l+\tau
          <\beta\Delta-\sum_{l=i}^{j-1}w_l .
$$
For the second log add $\beta n-W$ to the right side. Indeed the
additional projected lap traverses every block once, and the positive
correction over the **whole** segment is still at most $\tau$, since
the segment has length less than $2n\le q$. The added amount is
nonnegative by $w_l\le\beta a_l$. Comparing the common upper bound
to the nonminimal log proves (5).

## 4. Summing from the active blocks

Divide $a_i,w_i,W$ by $n$ for the rest of the proof, so $\sum a_i=1$.
Put $C=\beta-W$, $v=\beta/(1+\beta)$, and let $m\ge1$ count the
active blocks. At such a block, (5) gives $a_i\le C-w_i$ and thus
$w_i\le vC$. Split the circle into groups beginning with an active
block and ending just before the next active block.

If the group starting at $i$ has $g_i$ blocks, its total length is at
most $(C-w_i)S_{g_i}$, where $S_k=1+\alpha+\cdots+\alpha^{k-1}$.
In fact, after a partial sum $b$ of lengths in this group, (5) bounds
the next length by $C-w_i+\beta b$. Iterate from zero. Also
$\sum_i(S_{g_i}-1)\le S_{D-m+1}-1$ because transferring an extra
place from a smaller group of size at least two to a larger one
can only increase the sum. Put $S=S_{D-m+1}$. Each active $w_i$
is at least $\max(0,W-(m-1)vC)$. We have proved
$$
 \begin{split}
 W&\le mvC,\\
 1&\le mC-W+(S-1)\big(C-\max(0,W-(m-1)vC)\big).
 \end{split}                                               \tag{6}
$$

For a rational check replace $D$ by its upper bound from (3),
$W$ by $W_0=0.5849\cdot9830000000/n$, $C$ by $0.585-W_0$,
$v$ by $0.585/1.585$ and $\alpha$ by $1.585$.
These decrease the lower bound for $W$ and increase the upper bounds
on the right. The coefficient of $S-1$ is nonnegative in every
feasible case because each $C-w_i$ bounds a positive length.
For each $1\le m\le D$ at least one inequality fails under these
relaxations. This contradicts (3) and proves the three rows.

[The short verifier](verify_shift_orders.py) checks §§1–4 with integers
and fractions. Run [the reciprocal verifier](verify_reciprocal_score.py)
separately for (1). The order-two argument has its own proof and
arithmetic check. The present extension is a paper proof.
