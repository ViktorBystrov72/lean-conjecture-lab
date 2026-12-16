# Extra divisions in two adjacent Collatz segments

Let $z_0,\ldots,z_{2n}$ be positive odd integers with
$$
             2^{a_i}z_{i+1}=3z_i+1,\qquad a_i\ge1.
$$
Set $x_t=z_t$, $y_t=z_{n+t}$ for $0\le t\le n$ and
$e_i=a_i$, $f_i=a_{n+i}$ for $0\le i<n$. We assume
$x_i\ne y_i$ at equal times $0\le i<n$. Put
$$
 \begin{gathered}
 \alpha=\log_2 3,\quad \beta=\alpha-1,\quad \gamma=1-\beta,\quad
 H_x=\log_2 x_0,\quad E=\sum_{i<n}(\max(e_i,f_i)-1),\\
                     v=v_3(y_0-x_0).
 \end{gathered}
$$
Here and below $P(t)=\sum_{0\le j<t}a_j$. The
[adjacent segment bound](rotation-finiteness.md) gives
$H_x\ge\gamma n-o(n)$ for boundedly many mismatches and distinct
inputs. We first give a refinement for separated mismatches.
Section 4 gives a bound that also covers clusters.

**Theorem 1.** Fix the number $r-1$ of mismatches. Cut after each
of them into $r$ blocks $[b_i,b_{i+1})$ of lengths $\ell_i$, with
$b_1=0$ and $b_{r+1}=n$. Assume $\liminf \ell_i/n>0$ for all $i$.
Then
$$
                 H_x\ge\gamma n+\min(E,\beta\ell_r)-o(n).
                                                                  \tag{1}
$$
No distinctness within a row is needed. In particular, a sequence
approaching $H_x/n=\gamma$ has $E=o(n)$ and
$$
       \log_2 z_t=\gamma n+\beta t+o(n)\qquad(0\le t\le2n)       \tag{2}
$$
uniformly. In this case $v=o(n)$ as well.

Here is the more detailed estimate. On a sequence with $H_x=O(n)$
pass to limits $\rho=\lim v/n$, $B_i=\lim b_i/n$.
If no $B_j$ for $2\le j\le r$ satisfies
$\rho+B_j\in\mathbb Z$, then
$$
                      H_x\ge\gamma n+\alpha v+E-o(n).           \tag{3}
$$
The proof accounts for the end of the first segment by a real
linear form. The possible coincidences of 3-adic orders in that
construction explain the condition in (3).

## 1. Estimates for prefixes

Use the notation $A_j^z,A_j^\pm,L_j,T_j$ of
[Common affine terms, §1](affine-blocks.md). Thus $A_j^x,A_j^y$
are the two exponent sums on block $j$, $A_j^-,A_j^+$ their
minimum and maximum, and
$$
       2^{A_j^w}w_{b_{j+1}}=3^{\ell_j}w_{b_j}+L_j
             \quad(w=x,y),\qquad
       T_j=A_j^-+\beta\ell_j-\log_2 L_j\ge0.
$$
For $0\le a<b\le2n$ use the real additive term
$$
 D(a,b)=z_b-3^{b-a}2^{P(a)-P(b)}z_a
       =\sum_{j=a}^{b-1}3^{b-1-j}2^{P(j)-P(b)} .
$$
Each exponent is at least one, so $0<D(a,b)\le(3/2)^{b-a}-1$.
Define
$$
 \begin{aligned}
 U_i&=\beta(n-b_i)-\log_2\max(1,D(b_i,n))\ge0,\\
 W_i&=A_i^--\ell_i+\sum_{j<i}(A_j^+-\ell_j+T_j),\\
 R_i&=\sum_{j\le i}A_j^-+\sum_{j<i}(A_j^+-\log_2 L_j)
             =b_{i+1}-\beta b_i+W_i.
 \end{aligned}
$$
In particular $U_r=\min(\beta\ell_r,T_r)$, and
$W_r=E+\sum_{j<r}T_j$.

**Proposition 2.** Under the assumptions of Theorem 1 with
$H_x=O(n)$ and the stated limits, choose $1\le i\le r$ with
$\rho+B_j\notin\mathbb Z$ for $2\le j\le i$. Then
$$
          H_x\ge b_{i+1}-\beta n+\alpha v+W_i+U_i-o(n).        \tag{4}
$$

We first deduce Theorem 1. We may restrict to $H_x=O(n)$ to
prove (1), as the extra term there is bounded by $\beta n$.
For (3) take $i=r$. If $0\le\rho<1$ and there is a coincidence,
take $j$ with $B_j=1-\rho$ and put $i=j-1$. In this case
(4) gives
$$
      H_x\ge\gamma n+\beta\rho n+W_i+U_i-o(n)
                       \ge\gamma n+\beta\ell_r-o(n).
$$
If $\rho\ge1$, then $x_n\le 2^{\beta n}(x_0+1)$ by the bound on
$D(0,n)$. Hence $3^v\le|x_n-x_0|\le2^{\beta n}(x_0+1)$,
so $H_x\ge\alpha v-\beta n-1\ge n-o(n)$.
These cases give (1) by subsequences. Equality in the limit
forces $\rho=0$ and $E=o(n)$ by the same estimates.
For $0\le t\le2n$ we have
$$
   H_x+\beta t-2E\le \log_2 z_t
                       \le \log_2(x_0+1)+\beta t,
$$
which proves (2).

## 2. The shift of the starting time

To prove (4), suppose it fails by $\delta n$ for a fixed $\delta>0$.
Choose $t=\lfloor\eta n\rfloor$ in the first block, with
$0<\eta<\min(B_2,\delta/4)$ and
$\eta+\rho\notin\mathbb Z$. The rows agree in their first $t$
letters. With $P_0=P(t)$ and $p=P(n)$, the $n$ steps from
$x_t$ to $y_t$ have exponent sum $p$, and
$$
 \log_2 x_t\le H_x+2t-P_0,\qquad
       v_3(y_t-x_t)=v+t,\qquad 3\nmid x_ty_t .
$$
Truncate the two rows at $b_{i+1}$ and start at $t$. Write $c_1=t$,
$c_j=b_j$ for $2\le j\le i+1$, and $N=b_{i+1}-t$.
For the shortened prefix the quantity $R_i'$ of §1 satisfies
$$
                             R_i'\ge R_i-P_0 .                 \tag{5}
$$
Indeed the two first-block exponent sums both decrease by $P_0$,
and when $i>1$ the first affine term satisfies
$L_1\ge2^{P_0}L_1'$. For $i=1$ just the smaller total enters $R_i$.

The real additive term needed at the join satisfies
$$
 \begin{aligned}
 D(c_i,n+t)&\le D(b_i,n+t)
            =3^t2^{-P_0}D(b_i,n)+D(n,n+t)\\
           &\le2^{\beta t}\big(D(b_i,n)+1\big),\\
 \log_2 D(c_i,n+t)&\le \beta t+1+\beta(n-b_i)-U_i .           \tag{6}
 \end{aligned}
$$
The first inequality also covers $i=1$. In particular
$$
 \log_2 x_t+\log_2 D(c_i,n+t)-\alpha(v+t)-R_i'
 \le H_x+\beta(n-b_i)-U_i-\alpha v-R_i+t+1
 \le -\delta n/2                                               \tag{7}
$$
for all large $n$. Here $2+\beta-\alpha=1$.

## 3. The linear form at the join

Use the integer coordinates from [Common affine terms, §§3–4](affine-blocks.md)
on the shifted prefix. In the current indexing they are
$$
 \begin{aligned}
  X&=3^N x_t,\qquad Y=3^N y_t,\\
  V_j&=3^{b_{i+1}-c_{j+1}}2^{P(c_j)-P_0} L'_j
                                   \quad (1\le j<i),\\
  X_i&=X+\sum_{j<i}V_j
              =3^{b_{i+1}-c_i}2^{P(c_i)-P_0}x_{c_i}.
 \end{aligned}
$$
Here $X_i$ denotes a linear form on the displayed coordinates.
The key identity is
$$
                     Y-3^n2^{-p} X_i=3^N D(c_i,n+t).          \tag{8}
$$
It follows from $P(n+t)=p+P_0$.

For clarity we specify the copies and the forms used in the
Subspace Theorem. Adjoin $p$ to the list of differences of prefix
totals used to generate the powers of two in
[Common affine terms, §4](affine-blocks.md). After subsequence
selection, each required shift $a$ has the form
$a=c(a)+w(a)\cdot g$ for fixed integer coefficients. In particular
this holds for $a=-p$. The exponents
$u_s=M\sum |g_j|+s\cdot g$ for $s$ in the integer box
$\mathcal B=[-M,M]^l\cap\mathbb Z^l$ are $O_M(n)$, nonnegative
and pairwise separated by differences tending to infinity in
absolute value. Take the coordinates
$$
           3^{kn}2^{u_s}Z,\qquad Z=X,Y,V_1,\ldots,V_{i-1},
                 \qquad 0\le k<K,\quad s\in\mathcal B .
$$

At 2 use exactly the systems of [Common affine terms, §§3–4](affine-blocks.md)
in each layer $k$. The replacements by differences give the
valuation gain $\sum_{j\le i}(A_j^-)' +\sum_{j<i}(A_j^+)'$
up to $O(n/M)$ per copy on average. At 3 replace $Y$ by $Y-X$
in every copy, keeping the other coordinates. The gain is $v+t$.

At infinity keep the $X,V_j$ coordinates and replace the copy of
$Y$ by the corresponding multiple of (8) whenever
$k+1<K$ and $s+w(-p)\in\mathcal B$. This uses the copies of
$X,V_j$ at $(k+1,s+w(-p))$ with the fixed coefficient $-2^{c(-p)}$.
Keep the coordinate $Y$ elsewhere. The real forms are independent
since no replacement uses any other copy of $Y$. Independence at
the finite places follows from the cited triangular construction
and the elementary change at 3.

As in [Common affine terms, §5](affine-blocks.md), the powers
of 2 and 3 multiplying the coordinates cancel in the product
over the three places. With all translations available the log
of the product per copy is bounded by the left side of (7).
The real replacement saves $\log_2(y_t/D(c_i,n+t))=O(n)$, since
$P(2n)=O(n)$ and the final summand of $D$ is at least $2^{-P(2n)}$.
Only a proportion $O(1/M+1/K)$ misses some translation. Hence the
average log is at most $-\delta n/2+O(n/M+n/K)$.
Fix $M,K$ large enough to make this at most $-\delta n/4$.

The sup norm of the vector is $2^{O_{M,K}(n)}$. By
[Schlickewei's Subspace Theorem, as stated by Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4),
a nontrivial fixed integer relation holds on an infinite subsequence.
Group by $k$ and by $X,Y-X,V_j$. Each nonzero coefficient list
gives a sum of powers of two of 3-adic order $o(n)$ by
[the two-row bound, §2](two-row-finiteness.md). Up to $o(n)$ the
orders in layer $k$ are
$$
              kn+b_{i+1}-t,\quad kn+b_{i+1}+v,\quad
                           kn+b_{i+1}-b_{j+1}\quad(j<i).
$$
After dividing by $n$ their limits within a layer are distinct
modulo 1 by the choice of $\eta$ and the hypothesis on $B_j$.
The full list over all layers has distinct limits. A unique term
of least order cannot sum to zero. This proves (4).

## 4. A bound allowing clusters of mismatches

We now assume only a bounded mismatch count, $H_x=O(n)$ and the
equal-time distinctness from the introduction. The construction
below also proves the basic adjacent bound without distinctness
within each row.

Take a subsequence with fixed numbers of mismatches and nonempty
matching runs $[b_i,f_i)$, and limiting endpoints
$B_i=\lim b_i/n$, $F_i=\lim f_i/n$. This notation is local to
§§4–6. Discard runs with $B_i=F_i$. The remaining intervals
$[B_i,F_i]$ cover $[0,1]$. On them use
$$
  s_i=b_i-v_3(y_{b_i}-x_{b_i}),\qquad
  v_3(y_t-x_t)=t-s_i\quad(b_i\le t<f_i).
$$
After a further subsequence take limits $\sigma_i=\lim s_i/n$.
These exist since the input logs are $O(n)$ and the differences
are nonzero. Put
$$
                \rho_*=-\min_i\sigma_i\ge0.
$$
This uses $B_1=0$ and $\sigma_i\le B_i$. If the first run starts
at 0 and has positive limiting length, then $\rho_*\ge\rho$.

**Theorem 3.** On this subsequence,
$$
                       H_x/n\ge\gamma+\beta\rho_*-o(1).       \tag{9}
$$
For arbitrary sequences with bounded mismatch count,
$$
 \frac{H_x}{n}\longrightarrow\gamma
   \quad\Longrightarrow\quad
 \sum_{i<n}\big(\min(e_i,f_i)-1\big)=o(n).                     \tag{10}
$$
In particular $\log_2 x_0\ge\gamma n-o(n)$ in full generality.
We give a local description of the remaining excess in §6.

Select a run with $\sigma_i=-\rho_*$. Starting there, take
successive runs up to the first with $F_i\ge1-\rho_*$, including
the starting run alone if it already satisfies this condition.
Write $F$ for the last endpoint. These intervals $[\sigma_i,F_i]$
cover $[-\rho_*,F]$. All chosen $\sigma_i$ lie in
$[-\rho_*,1-\rho_*)$, since each later run starts before the
threshold. For each equal $\sigma_i$ keep only the last occurrence.
Coverage is unchanged. Number the survivors $1,\ldots,m$ in
time order. Then
$$
      \sum_{i=1}^m(F_i-\sigma_i)\ge F+\rho_*,
                  \qquad F=F_m\ge1-\rho_*.                    \tag{11}
$$
Their $\sigma_i$ are pairwise distinct modulo 1.

Choose any fixed $\tau_i\in(B_i,F_i)$ avoiding the residues of
all the selected $\sigma_j$ modulo 1. Set
$$
  t_i=\lfloor n\tau_i\rfloor,\quad h_i=\min(f_i+1,n),\quad
  \lambda_i=h_i-t_i,\quad
  M_i=\min\big(P(h_i)-P(t_i),P(n+h_i)-P(n+t_i)\big).
$$
In particular $M_i\ge\lambda_i$ and $\liminf\lambda_i/n>0$.
The common prefix of the two edges starting at $t_i$ has the
same affine term up to $h_i$, including the possible mismatch
in its last letter. Hence
$$
                  v_2(y_{t_i}-x_{t_i})\ge M_i.                \tag{12}
$$

For $i<m$ write $\Delta_i=t_{i+1}-t_i$ and set
$$
 \begin{aligned}
 A_{i,x}&=P(t_{i+1})-P(t_i),&
 D_{i,x}&=D(t_i,t_{i+1}),\\
 A_{i,y}&=P(n+t_{i+1})-P(n+t_i),&
 D_{i,y}&=D(n+t_i,n+t_{i+1}).
 \end{aligned}
$$
Let $w$ denote the row of smaller $A_{i,w}$ and $w'$ the other
row, resolving ties in favor of $x$. Pass to a subsequence with
these choices fixed. Define the nonnegative numbers
$$
 \begin{aligned}
 K_i&=\beta\Delta_i-\log_2 D_{i,w}\quad(i<m),\\
 K_m&=\beta(n+t_1-t_m)-\log_2 D(t_m,n+t_1).
 \end{aligned}
$$
We will prove
$$
 H_x\ge \alpha\sum_{i=1}^m(h_i-s_i)-\beta(n+h_m)
               +\sum_{i=1}^m(M_i-\lambda_i+K_i)-o(n).         \tag{13}
$$
By (11), the first two terms divided by $n$ have limit at least
$F-\beta+\alpha\rho_*\ge\gamma+\beta\rho_*$. This proves (9)
once (13) is established.

## 5. Cancelling the shared part of two real remainders

For $i<m$ split each real remainder after its first $\lambda_i$
steps. The terms contributed by those initial steps are
$3^{\Delta_i-\lambda_i}2^{-A_{i,z}}L$ in row $z$, for the same
positive integer $L$ in the two rows. They cancel in
$$
          D_{i,w'}-2^{A_{i,w}-A_{i,w'}}D_{i,w}.
$$
What remains is a difference of two nonnegative real additive
terms of length $\Delta_i-\lambda_i$, one multiplied by a
factor at most 1. Thus
$$
    |D_{i,w'}-2^{A_{i,w}-A_{i,w'}}D_{i,w}|
                        \le 2^{\beta(\Delta_i-\lambda_i)} .   \tag{14}
$$
The other remainder $D_{i,w}$ costs $\beta\Delta_i-K_i$ in
base-two log. The cancellation in (14) is why one can choose
points anywhere in the interiors in §4.

We give the details realizing these estimates by fixed forms.
Take copies of
$$
             3^{kn-t_i}2^{u_s}x_{t_i},\qquad
             3^{kn-t_i}2^{u_s}y_{t_i}
              \qquad (1\le k\le K,\ s\in\mathcal B)
$$
as in [the adjacent construction, §§4–6](rotation-finiteness.md).
Use the box of §3 with generators the $A_{i,z}$ and
$P(n+t_1)-P(t_m)$, of size $O(n)$. At 3 and at 2 take the first
coordinate of each pair and the difference. This gains
$t_i-s_i$ at 3 and at least $M_i$ at 2, since $t_i>0$ ensures
the inputs are prime to 6.

At infinity retain the copy of $x_{t_1}$ with its displayed scale.
For the remaining times in order
$t_2,\ldots,t_m,n+t_1,\ldots,n+t_m$, subtract the homogeneous
predecessor term whenever the required translation is present.
Thus at $t_{i+1}$ in row $z$ the result is the scaled $D_{i,z}$,
using the preceding copy at $s+w(-A_{i,z})$ with coefficient
$-2^{c(-A_{i,z})}$. Here $w(a)$ denotes the translation vector
of §3. At the join the predecessor of the copy of $y_{t_1}$ is
a copy of $x_{t_m}$ with layer $k+1$ and translation for
$P(t_m)-P(n+t_1)$. This gives the scaled $D(t_m,n+t_1)$.
Keep coordinate forms when the predecessor is unavailable.
The system so far is triangular in time.

For each $i<m$ next subtract the appropriate multiple of the
unchanged remainder row for $w$ from the remainder row for $w'$
to implement (14). More explicitly the row to subtract has
the same $k$, index $s+w(a)$ and multiplier $2^{c(a)}$, where
$a=A_{i,w}-A_{i,w'}$. Perform this operation only when both
remainder rows exist. The pivot rows for these subtractions
are never changed in this second step, so independence is
preserved. All coefficients are fixed rational numbers.

After cancellation of the displayed scales across the three
places, the log cost at infinity for an index with all needed
translations is at most
$$
 \begin{aligned}
 &\log_2 x_{t_1}+\beta(n+t_1-t_m)-K_m
       +\sum_{i<m}(2\beta\Delta_i-K_i-\beta\lambda_i)\\
 &\hspace{15mm}\le H_x+1+\beta(n+t_m)
                -\beta\sum_{i<m}\lambda_i-\sum_i K_i .
 \end{aligned}                                                 \tag{15}
$$
Here $x_{t_1}\le2^{\beta t_1}(x_0+1)$. A zero form value gives
zero product and causes no difficulty. For any missing translation
the log cost is still bounded above by $O(n)$, by (14), the input
bounds and $P(2n)=O(n)$. The $K_i$ are also $O(n)$ by the final
summands in the corresponding real additive terms.

The gains at the finite places sum to at least
$\sum_i(\alpha(t_i-s_i)+M_i)$ in base-two logs. Subtracting them
from (15), and using $\alpha=1+\beta$, gives the difference
between $H_x+1$ and the main right side of (13). If (13) failed
by a positive multiple of $n$, the fraction $O(1/K+1/M)$ of
boundary indices could be absorbed by fixing $K,M$ large enough.
The Subspace Theorem would give a fixed relation as in §3.
Grouping by layer, time and the two terms $x_{t_i},y_{t_i}-x_{t_i}$
gives orders $kn-t_i+o(n)$ and $kn-s_i+o(n)$ for the nonzero
coefficient lists. The chosen residues separate all limiting
orders, a contradiction. This proves (13).

## 6. Where extra divisions could remain at equality

Suppose $H_x/n\to\gamma$. On every extracted subsequence as in
§4 we must have $\rho_*=0$, $F=1$ and
$$
                  M_i-\lambda_i=o(n),\qquad K_i=o(n)
                        \quad(1\le i\le m).
$$
On each edge of length $\Delta_i$ with $i<m$, at least one row
has total excess above one of size $o(n)$, namely row $w$.
The same holds on the entire interval $[t_m,n+t_1)$ of the
original trajectory.

To see this, consider any of these intervals $[a,b)$ in the
chosen row, with length $d=b-a$. The condition on $K_i$ gives
$\log_2 D(a,b)=\beta d-o(n)$. But the summand at $a+j$ in
$D(a,b)$ has log
$$
        \beta d-\alpha-\beta j
                 -\sum_{l=a+j}^{b-1}(a_l-1).
$$
There are at most $2n$ summands, so some $j=o(n)$ has suffix
excess $o(n)$. The first $j$ steps precede the possible mismatch
at the end of the initial part of length $\lambda_i$, since
$\liminf\lambda_i/n>0$. Their excess is at most
$M_i-\lambda_i=o(n)$. This proves the edge assertions.
The edges cover the two rows in paired time, with the final
edge covering the suffix in the first row and the prefix in the
second. Taking the smaller exponent at each time proves (10)
by subsequence extraction.

## 7. A uniform coefficient for the common excess

For a fixed upper bound $S$ on the mismatch count, write
$$
           E_-=\sum_{i<n}(\min(e_i,f_i)-1),\qquad
           R=1+\alpha/\beta.
$$

**Theorem 4.** Without any separation hypothesis,
$$
        H_x\ge\gamma n+
          \min\left(\frac{E_-}{R^S},\frac{\alpha n}{R^{S+1}-1}\right)
          -o(n).                                               \tag{16}
$$
In particular, (10) has a uniform linear estimate up to the
displayed cutoff.

We first give a quantitative version of the observation in §6.
Let $E_i'$ be the excess on the row chosen for $K_i$, using
$[t_m,n+t_1)$ for $i=m$. Then
$$
    K_i+M_i-\lambda_i
       \ge \min(E_i',\beta\lambda_i)-O(\log n),
            \qquad \sum_i E_i'\ge E_-.                        \tag{17}
$$
Indeed consider the summand at $a+j$ of §6. If $j<\lambda_i$,
then the first $j$ letters have excess at most $M_i-\lambda_i$.
If $j\ge\lambda_i$, the summand already loses at least
$\beta\lambda_i$ in its log relative to $\beta d$. Summing at
most $2n$ terms proves the first assertion. The second follows
from the covering of the two rows in paired time.

On a subsequence with $H_x=O(n)$ write $L_1\le\cdots\le L_p$
for the positive limiting lengths of the matching runs, now
ordered by size. We have $p\le S+1$, $\sum_j L_j=1$. Write
$d_j=L_1+\cdots+L_j$, $d_0=0$. Pass to limits
$h=\lim H_x/n-\gamma$, $e=\lim E_-/n$. For any $1\le j\le p$,
omit the first $j-1$ runs in this ordering. Project the remaining
intervals $[\sigma_i,F_i]$ of §4 to the circle of circumference
one. For each common residue of $\sigma_i$ retain a single
interval of largest length. Their images still cover length at
least $1-d_{j-1}$, since before this last selection they covered
the original remaining runs. Thus their total length is at least
$1-d_{j-1}$.

Order the retained intervals by time. The proof of (13) uses
only the separation of the chosen residues, not (11). Choose
each $\tau_i$ arbitrarily close to $B_i$ from above, avoiding
the finitely many forbidden residues. In (17) use
$\sum_i\min(E_i',\beta\lambda_i)\ge
\min(E_-,\beta\min_i\lambda_i)$. Since $h_m\le n$, (13)
and (17) give, upon taking limits and then letting
$\tau_i\downarrow B_i$,
$$
                     \min(e,\beta L_j)\le h+\alpha d_{j-1}.
                                                                  \tag{18}
$$
In particular $h\ge0$. Until the first $j$ with
$e\le h+\alpha d_{j-1}$, the numbers
$h+\alpha d_j$ grow by at most a factor $R$ at each step, by
(18). If there is such a $j$, then $e\le R^{p-1}h$.
Otherwise $h+\alpha d_p\le R^p h$ gives
$h\ge\alpha/(R^p-1)$. This proves (16) by subsequence extraction.
The restriction $H_x=O(n)$ causes no loss because of the cutoff.

The estimates here are asymptotic. They do not give a computable
threshold or exclude any specified period. The only external
Diophantine input is H. P. Schlickewei's $p$-adic Subspace Theorem,
*J. Reine Angew. Math.* **288** (1976), 86–105, in the formulation
cited in §3. This is a paper proof pending independent review.
