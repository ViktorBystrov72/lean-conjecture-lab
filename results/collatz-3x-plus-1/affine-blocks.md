# A height bound from the common affine terms of two Collatz trajectories

Consider two rows of positive odd integers satisfying
$$
  2^{e_i}x_{i+1}=3x_i+1,\qquad 2^{f_i}y_{i+1}=3y_i+1,
  \qquad e_i,f_i\ge1\quad(0\le i<n).
$$
Assume $x_i\ne y_i$ for $i<n$. Write
$$
 \begin{gathered}
 \alpha=\log_2 3,\qquad \beta=\alpha-1,\qquad
 \gamma=1-\beta,\qquad C_s=\frac{\gamma}{1-\beta^{s+1}},\\
 H=\log_2(x_0y_0),\qquad
 E=\sum_{i=0}^{n-1}(\max(e_i,f_i)-1),\qquad
 s=\#\{0\le i<n:e_i\ne f_i\}.
 \end{gathered}
$$
The endpoint values need not be distinct. Different rows may share
values at different times.

**Theorem 1.** For fixed $S\ge1$ and $s\le S$, even with repeated
inputs within either row,
$$
       \frac Hn\ \ge\
       \min\left\{C_{S-1},\,C_S\left(1+\frac En\right)\right\}
       -o(1) \qquad (n\to\infty).                              \tag{1}
$$
For $s=0$ there is the elementary bound $H\ge n+E$.

If $H/n\to C_S$ with $s\le S$, then eventually $s=S$. Cut after each
mismatch and include the final piece, possibly empty. In time order
the lengths divided by $n$ converge to
$$
                C_S,\ \beta C_S,\ \ldots,\ \beta^S C_S.        \tag{2}
$$
In addition,
$$
 E=o(n),\qquad \log_2\min(x_0,y_0)=o(n),\qquad
 \log_2 z_t=\log_2 z_0+\beta t+o(n)
       \quad (z=x,y,\ 0\le t\le n),                            \tag{3}
$$
uniformly in $t$. These are necessary conditions. We do not assert
that the constant $C_S$ is attained.

The [two-row bound](two-row-finiteness.md) gives $C_S$ without the
term involving $E$. To see the new contribution, we record the
common affine term of each piece just once. A family of powers of
two makes the changes in scale between the rows compatible with
fixed rational linear forms. No copies indexed by powers of three
are needed.

## 1. A bound for separated cuts

Use a partition $0=b_1<b_2<\cdots<b_{r+1}=n$ with
$\ell_i=b_{i+1}-b_i$. The letters in each block agree except
possibly at the last step. That step is a mismatch for $i<r$.
We allow either possibility at the last step of block $r$, so
that we can apply the estimate to prefixes. Let $P_z(t)$ be the
sum of the first $t$ exponents of row $z$ and write
$$
 \begin{aligned}
 A_i^z&=P_z(b_{i+1})-P_z(b_i),\\
 A_i^-&=\min(A_i^x,A_i^y),\qquad A_i^+=\max(A_i^x,A_i^y),\\
 L_i&=\sum_{k=0}^{\ell_i-1}
          3^{\ell_i-1-k}\,2^{P_x(b_i+k)-P_x(b_i)} .
 \end{aligned}
$$
The same $L_i$ results from row $y$, since the last exponent is
absent from the sum. The first and last summands show that $L_i$
is prime to 6. Iterating the recurrence gives
$$
 2^{A_i^z}z_{b_{i+1}}=3^{\ell_i}z_{b_i}+L_i,\qquad
 v_2(y_{b_i}-x_{b_i})\ge A_i^- .                              \tag{4}
$$

Define
$$
 H_*=\log_2\left(\min(x_0,y_0)
               \frac{|y_0-x_0|}{3^{v_3(y_0-x_0)}}\right)\le H,
 \qquad
 T_i=\alpha\ell_i+A_i^--\ell_i-\log_2 L_i .
$$
Since the first $k$ letters of block $i$ have total at most
$k+A_i^--\ell_i$ for $0\le k<\ell_i$,
$$
 L_i\le 2^{A_i^--\ell_i}(3^{\ell_i}-2^{\ell_i}).
$$
In particular $T_i\ge0$. In fact $T_i$ is at least the smaller
of the two last exponents minus one, by subtracting this excess
from the preceding upper bound on the prefix total.

**Proposition 2.** Fix $r$. Suppose $H=O(n)$ and
$\liminf\ell_i/n>0$ for every $i$. Then
$$
 \begin{aligned}
 H_* &\ge \sum_{i=1}^r A_i^-
              +\sum_{i<r}(A_i^+-\log_2 L_i)-o(n)\\
     &= n-\beta b_r+\sum_{i<r}(A_i^+-\ell_i+T_i)
                              +(A_r^--\ell_r)-o(n).           \tag{5}
 \end{aligned}
$$
This proposition requires no distinctness within a row. When $r=1$,
(4) gives $H_*\ge A_1^-+\log_2\min(x_0,y_0)$ directly. For $r>1$,
if the final step is a match, (5) gives $H_*\ge n-\beta b_r+E-o(n)$.

## 2. Separating the two initial coordinates

We use the rational $p$-adic Subspace Theorem in
[Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4) and the
following consequence proved in [§2 of the two-row bound](two-row-finiteness.md).
If finitely many integer exponents $u_j\ge0$ are $O(n)$, with
$|u_j-u_k|\to\infty$ for every $j\ne k$, then for any fixed
integer coefficients $a_j$ not all zero,
$$
        \sum_j a_j2^{u_j}\ne0\quad\text{eventually},\qquad
        v_3\left(\sum_j a_j2^{u_j}\right)=o(n).                \tag{6}
$$

Suppose (5) fails by at least $\delta n$ on a sequence, for
some fixed $\delta>0$. Take $r>1$ and pass to a subsequence
on which the same row has the smaller start. For the proof, shift
both starts by $t=\lfloor\eta n\rfloor$ positions inside the first
block, with $\eta>0$ sufficiently small and fixed. Put
$P=P_x(t)=P_y(t)$ and denote the shifted data by primes. We have
$$
  y_t-x_t=3^t2^{-P}(y_0-x_0),\qquad
  v_3(y_t-x_t)\ge t,\qquad 3\nmid x_ty_t.
$$
The smaller value keeps its row. Since $3z+1\le4z$,
$$
                H_*'\le H_*+2t-2P.
$$
Write $R$ for the first right side of (5) without its error.
The first two exponent totals $A_1^-,A_1^+$ both drop by $P$,
and $L_1\ge 2^P L_1'$. Thus $R'\ge R-2P$, so
$R'-H_*'\ge \delta n-2t$. Choose $2\eta<\delta/2$ with the
shortened first block still of length bounded below by a positive
multiple of $n$.

In §§3–5 use the shifted data without primes, with $N=n-t$ steps
and $b_1=0$, $b_{r+1}=N$. All input logs and all sums of exponents
are $O(n)$, by $3z+1\le4z$, the original bound $H=O(n)$ and
positivity of the integer values. We now have
$$
          R-H_*\ge\delta n/2,\qquad v_3(y_0-x_0)\ge t,
                              \qquad 3\nmid x_0y_0.            \tag{7}
$$

## 3. Normalized differences at the cuts

Put $p_i^z=P_z(b_i)$ and $d_i=p_i^y-p_i^x$. Thus $d_1=0$ and
$d_{i+1}-d_i=A_i^y-A_i^x\ne0$ for $i<r$. Use the $r+1$ integers
$$
 X=3^N x_0,\qquad Y=3^N y_0,\qquad
 V_i=3^{N-b_{i+1}}2^{p_i^x}L_i\quad(1\le i<r).
$$
By (4) the values at the cuts satisfy
$$
 \begin{aligned}
 X_j&=3^{N-b_j}2^{p_j^x} x_{b_j}=X+\sum_{i<j}V_i,\\
 Y_j&=3^{N-b_j}2^{p_j^y} y_{b_j}=Y+\sum_{i<j}2^{d_i}V_i.
 \end{aligned}
$$
Consequently
$$
 \begin{aligned}
 F_j&=Y_j-2^{d_j}X_j
       =Y-2^{d_j}X+\sum_{i<j}(2^{d_i}-2^{d_j})V_i,\\
 v_2(F_j)&\ge p_j^y+A_j^- .                                    \tag{8}
 \end{aligned}
$$
All $F_j$ are nonzero by the hypothesis at equal times. At 2 the
replacement of $Y$ by $F_1=Y-X$ gains at least $A_1^-$ in valuation.
For $j\ge2$ let $m_j=\min(d_{j-1},d_j)$. Replacing $V_{j-1}$ by
$2^{-m_j}F_j$ gains at least
$$
       p_j^y+A_j^- -m_j-p_{j-1}^x=A_{j-1}^++A_j^- .            \tag{9}
$$
Indeed $p_j^y-p_{j-1}^x=d_{j-1}+A_{j-1}^y=d_j+A_{j-1}^x$.
We next realize these replacements with fixed rational forms.

## 4. Copies indexed by exponents of two

Pass to a subsequence on which the signs of all $d_j-d_{j-1}$
are fixed. As in [§4 of the two-row bound](two-row-finiteness.md),
pass to a further subsequence on which every integral combination
of the $d_i$ is either eventually constant or tends to infinity in
absolute value. This is a diagonal choice over a countable family.
Modulo eventually constant sequences the generated group is
finitely generated and torsion-free. Lift a basis to integer
sequences $g_1,\ldots,g_l$ in the group generated by the $d_i$.
Every exponent $a$ in the finite list
$$
     -m_j,\quad d_j-m_j,\quad d_i-m_j
             \quad (2\le j\le r,\ 1\le i<j)
$$
can be written on a common tail as $a=c(a)+w(a)\cdot g$ for fixed
$c(a)\in\mathbb Z$, $w(a)\in\mathbb Z^l$ and $g=(g_1,\ldots,g_l)$.
Use these expressions consistently for equal sequences.
For a fixed large integer $M$ put
$$
 \mathcal B=\{-M,\ldots,M\}^l,\qquad
 u_v=M\sum_{\nu=1}^l|g_\nu|+v\cdot g\quad(v\in\mathcal B).
$$
For $l=0$ take a singleton with $u_v=0$. The exponents are
nonnegative, $O_M(n)$ and satisfy the separation condition in (6).

Form the integer vector $W$ whose entries are all
$2^{u_v}Z$, with $Z=X,Y,V_1,\ldots,V_{r-1}$ and $v\in\mathcal B$.
At 2 keep each copy of $X$ and replace each copy of $Y$ by the
corresponding copy of $Y-X$. For $j\ge2$ replace $2^{u_v}V_{j-1}$
by $2^{u_v-m_j}F_j$ whenever all translates $v+w(a)$ needed for
this expression are in the box. This is a fixed rational form,
since for every term
$$
                    2^{u_v+a}Z=2^{c(a)}\,2^{u_{v+w(a)}}Z .
$$
Keep the original coordinate wherever a translate is missing.
For each $j$ this happens for a proportion $O(1/M)$ of the copies.

To check independence, order the blocks of coordinates as
$X,Y,V_1,\ldots,V_{r-1}$. By (8) the matrix is block lower
triangular. In the diagonal block for $V_{j-1}$ the coefficient
before passing to copies is
$$
       2^{d_{j-1}-m_j}-2^{d_j-m_j}
                   =\pm(1-2^{|d_j-d_{j-1}|}).
$$
If $|d_j-d_{j-1}|$ is constant, the corresponding diagonal entries
are nonzero. Otherwise its vector $w$ is nonzero. Each changed
row in this diagonal block has coefficient $\pm1$ at its own
index and one other entry at $v+w$. Ordering the indices by
$v\cdot w$ makes this block triangular with nonzero diagonal,
including all unchanged rows. This proves independence at 2.

## 5. The product and the exceptional subspaces

At infinity take copies of the smaller of $X,Y$ and of $Y-X$,
together with the copies of all $V_i$. At 3 take $X,Y-X$ and
the $V_i$, again in all copies. These systems are fixed and
independent. Use $|p|_p=p^{-1}$. With the coordinate forms at 2,
the product over the three places would be
$$
               \left(2^{H_*}\prod_{i<r}L_i\right)^{|\mathcal B|},
$$
because the original inputs in (7) and every $L_i$ are prime
to 6. The factors from the powers of 2 and 3 in the coordinates
cancel. By (8)–(9) the actual product $\Pi$ satisfies
$$
 \begin{aligned}
 \frac{\log_2\Pi}{|\mathcal B|}
 &\le H_*+\sum_{i<r}\log_2 L_i
        -A_1^- -\sum_{j=2}^r(A_{j-1}^++A_j^-)+O(n/M)\\
 &= H_*-R+O(n/M).
 \end{aligned}
$$
The constant is independent of $M$, since the lower bounds for
the gains omitted at boundary indices are $O(n)$. Fix $M$ large
enough to make this at most $-\delta n/4$ by (7). As
$\|W\|_\infty\le2^{O_M(n)}$, we have
$\Pi\le\|W\|_\infty^{-\epsilon}$ for some fixed $\epsilon>0$.
The Subspace Theorem gives a fixed nontrivial integer linear
relation on the coordinates along an infinite subsequence.

Regroup the relation using $X,Y-X,V_1,\ldots,V_{r-1}$. Each
coefficient is a fixed integer combination of the powers $2^{u_v}$.
At least one coefficient list is nonzero by invertibility. Delete
zero lists. By (6) all remaining coefficients are eventually
nonzero with 3-adic orders $o(n)$. The orders of the underlying
integers are respectively
$$
                 N,\qquad N+v_3(y_0-x_0),\qquad N-b_{i+1}.
$$
They differ pairwise by at least a fixed positive multiple of $n$,
by (7) and the lower bounds on the lengths. There is a unique
summand of least 3-adic order, a contradiction. This proves (5).

## 6. Prefixes and cuts of vanishing relative length

First suppose $s=S$ and all $r=S+1$ lengths in Theorem 1 are
bounded below by a fixed positive fraction of $n$. Assume $H=O(n)$.
Apply (5) to the prefix ending at $b_{i+1}$ for each $1\le i\le r$.
Define
$$
 \begin{aligned}
 G_1&=A_1^--\ell_1+\log_2\min(x_0,y_0),\\
 G_i&= A_i^--\ell_i+\sum_{k<i}(A_k^+-\ell_k+T_k)
                                  \qquad(2\le i\le r).
 \end{aligned}
$$
All $G_i$ are nonnegative. The one-block bound and (5) give
$b_{i+1}\le H_*+\beta b_i-G_i+o(n)$. Iterating from $b_1=0$,
$$
             H_*\ge C_S\left(n+\sum_{i=1}^r\beta^{r-i}G_i\right)
                         -o(n).                               \tag{10}
$$
Here $G_r\ge E$ since the last block has no mismatch. This proves
the second alternative in (1) under the separation assumption.

For the general assertion we can restrict to sequences with
$H=O(n)$, pass to a fixed $s\le S$, and take limits of all block
lengths divided by $n$. Suppose exactly $m$ of those limits are
positive. The proof of the [two-row bound, §§3–6](two-row-finiteness.md)
gives
$$
                       \liminf H/n\ge C_{m-1}.                \tag{11}
$$
Indeed the matching runs of positive limiting length are precisely
the $m$ intervals left after deleting the terminal mismatches and
the runs of vanishing relative length. Their limiting endpoints
$B_i,F_i$ satisfy $B_1=0$, $B_{i+1}=F_i$, $F_m=1$. If along
a subsequence $H/n\le\kappa<C_{m-1}$, then some
$F_i-\beta B_i>\kappa$, since otherwise iteration gives
$1\le\kappa/C_{m-1}$. This is exactly the strict inequality (5a)
of that proof. For its use here one growth estimate needs to be
checked when inputs repeat. For all $a<b$ the recurrence gives
$$
        z_b+1\le(3/2)^{b-a}(z_a+1),\qquad
        \log_2 z_b-\log_2 z_a\le\beta(b-a)+1.
$$
This supplies the upper bound in (5) and (13) of the cited proof.
Also $P_z(n)\le\log_2 z_0+2n$ by $3z+1\le4z$. Its estimate (12)
only sums at most $n$ terms, each bounded using the minimum on the
edge. These bounds suffice throughout its choice of points and
subspace argument. No mismatch is being changed to a match.

If $m\le S$ then (11) gives the first alternative in (1). Otherwise
$m=S+1$ and (10) applies. Subsequence extraction proves (1) uniformly
for fixed $S$. When $s=0$ use (4) on the whole interval.

Finally, $C_{S-1}>C_S$ rules out $m\le S$ along any subsequence
approaching $C_S$. In (10) all $G_i/n$ must tend to zero. The
limiting inequalities $B_{i+1}\le C_S+\beta B_i$ must all be
equalities, since any strict inequality would give $B_{r+1}<1$.
This proves (2) and the first two assertions of (3). On every
prefix the total excess above one in either row is between 0
and $E$. Thus $\log_2 z_0+\beta t-E\le\log_2 z_t$ by the
recurrence, while the upper bound just proved differs from
$\log_2 z_0+\beta t$ by at most one. This gives (3).

The argument uses H. P. Schlickewei's $p$-adic Subspace Theorem,
*J. Reine Angew. Math.* **288** (1976), 86–105, in the rational
form cited in §2. It gives no computable threshold here. This is
a research manuscript pending independent review and formal
verification.
