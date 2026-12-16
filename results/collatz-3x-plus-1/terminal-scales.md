# Terminal comparisons and exceptional scales of Collatz rotations

Consider a primitive positive integer Collatz cycle on its odd inputs,
$$
          2^{e_i}X_{i+1}=3X_i+1,\qquad e_i\ge1,\qquad i\bmod q ,
$$
of least odd period $q>1$. For $0<h<q$ put
$$
       s(h)=\#\{i\bmod q:e_i\ne e_{i+h}\},\qquad
       g=\gcd(h,q),\qquad R=q/g,\qquad s_{\min}=\min_{0<h<q}s(h).
$$
Write $\log=\log_2$, $\alpha=\log 3$, $\beta=\alpha-1$. The index
of a positive integer $n$ is $\lfloor\log n\rfloor$. Define
$$
  z_*=\frac{24}{\alpha}-15,\qquad
  E_*=2-z_*\log(4/3),\qquad C_*=\frac{2}{E_*}>1 .              \tag{1}
$$
Indeed $0<z_*<1$ by $3/2<\alpha<8/5$.

**Theorem 1.** For every integer $S\ge0$, the number of distinct
indices of $q$ for which even one such cycle satisfies
$s_{\min}\le S$ is effectively at most
$$
                    2^{\,2^{S/C_*+O(\log(S+2))}}.              \tag{2}
$$
Consequently, for each $0<c<C_*$, outside a set of indices of
natural density zero, every such cycle satisfies
$$
                         s_{\min}>c\log\log\log q .           \tag{3}
$$
Among the indices $0,\ldots,J$, at most $2^{o(\log J)}$ violate
(3). The count concerns the possible scales and does not locate
the last exception for a fixed mismatch budget.

The local statement also allows lengths unrelated to a rotation.
For any integer $1\le g\le q/2$ define
$$
      T_v(g)=\#\{0\le i<g:e_{v+i}\ne e_{v+g+i}\}.
$$
This compares two adjacent blocks beginning at $X_v$.

**Theorem 2.** Fix $0<\nu<1$, $0<\delta<1$ and $0<c<1/E_*$. Outside
a set of indices of natural density zero, simultaneously for every
cycle, every integer $1\le g\le q/2$ and every $v$,
$$
   \log(q/g)\le(\log q)^\nu,\quad \log X_v\le q^{1-\delta}
         \quad\Longrightarrow\quad T_v(g)>c\log\log\log q .   \tag{4}
$$
The number of exceptions up to index $J$ is at most $J^{\nu+o(1)}$.
In particular, for any fixed $0<a<2$ and the same $\delta,c$,
outside a set of indices of natural density zero,
$$
 \begin{gathered}
  s(h)\le a\,\frac{\log\log q}{\log\log\log q},\qquad
        \log X_v\le q^{1-\delta}\\
  \Longrightarrow\qquad
  T_v(\gcd(h,q))>c\log\log\log q .                           \tag{5}
 \end{gathered}
$$
All asymptotic statements with iterated logarithms are restricted
to sufficiently large $q$. Finitely many initial indices have no
bearing on the density statements.

## 1. The two inputs

The first input is the [effective order bound](effective-rotation-order.md),
equation (1). For $s(h)\le S$ it gives
$$
 \begin{gathered}
  \log R\le A(S),\qquad r=S+1,\qquad N_0=2^{20}r,\\
  A(S)=4(S+16)\left(1+2^{256N_0}(2r+1)^{\lfloor S/2\rfloor}\right),\\
  \log A(S)\le (S/2)\log(S+2)+O(S+1).
 \end{gathered}                                                 \tag{6}
$$
The size of $A(S)$ matters because each index of $g$ can give
at most $1+A(S)$ distinct indices of $q$.

The second input counts lengths of adjacent comparisons. We state
the precise version used here and derive it from
[adjacent comparisons](adjacent-scales.md), §1, with the width
interpolation of [the variable-width method](rotation-scales.md),
§§2 and 8.

**Lemma.** For $s\ge0$ integral put
$$
 \begin{gathered}
 r=s+1,\quad z=z_*(1-1/(s+2)),\quad p=1/4+z/12,\quad
 E=2-z\log(4/3),\\
 \Delta=(1-p)\alpha-2\beta=\frac{\alpha z_*}{12(s+2)},\qquad
 \epsilon_s=\Delta/8,\qquad K=\lceil16/\Delta\rceil,\\
 B=\lceil 2\cdot2^{Er}\rceil,\qquad N=2^{20}K^2r^2 B,\qquad
 D(s)=2^{128N(r^2+\lceil\log N\rceil)} .
 \end{gathered}                                                  \tag{7}
$$
Among all positive odd trajectories satisfying the recurrence
with distinct inputs $X_0,\ldots,X_{2n-1}$, possibly repeated
endpoint $X_{2n}$, and
$$
          \log X_0\le\epsilon_s n,\qquad
          \#\{0\le i<n:e_i\ne e_{n+i}\}\le s ,
$$
at most $D(s)$ distinct indices of $n$ occur. In particular
$$
       \epsilon_s^{-1}=O(s+2),\qquad
       \log\log D(s)=E_*s+O(\log(s+2)).                       \tag{8}
$$

**Proof.** In the adjacent comparison proof use (7) here and
$$
        A_*=2^{12Nr},\quad n_0=A_*^2,\quad
                    \omega=1/(2^{24}Kr^2).
$$
Count the $24Nr$ indices of $n<n_0$ separately. For $n\ge n_0$
the position selection in (5)–(6) there gives $m\le r$ matching
runs with selected times $1\le t_1<\cdots<t_m<n$ and
$$
 g_i=v_3(X_{n+t_i}-X_{t_i})=t_i-\sigma_i,\qquad
           \sum_i g_i\ge (1-51r^2\omega)n .
$$
The $2m$ residues $t_i,\sigma_i$ are pairwise separated modulo $n$
by at least $\omega n$. The selection uses only $n\ge n_0$,
$\omega\ge1/N^2$ and $51r^2\omega<1$ for these choices. In
particular the final $\lfloor16r\omega n\rfloor$ positions of
a retained run outnumber the at most $2r(2\omega n+2)$ forbidden
integers at each step.

Give the $\lfloor zm\rfloor$ smallest $g_i$ width $b_i=3$ and
the others width $b_i=4$. The sum of these smallest terms is at
most $z$ times the total. Hence
$$
          \sum_i g_i/b_i\le p\sum_i g_i,\qquad
          \prod_i b_i\le(4/3)2^{Em}\le B .
$$
In §3 of [the two-row argument](two-row-scales.md), use
$d_i=P_{n+t_i}-P_{t_i}>0$, where $P_j=\sum_{u<j}e_u$. In its
boxes $V,V^+$ take respectively $0\le k_i<b_i$ and
$0\le k_i\le b_i$. All coefficient differences still have
supremum norm at most four, so the separation into classes of
diameter at most $a$ and distance greater than $2^{5N}a$ is
unchanged. The bound used there is $r\,r!4^r\le 2^N$.
For each $i$ the boundary argument uses $b_i$ translates of
each bad class in direction $-d_i$. Indeed every
representation in $V$ of any member of a bad class has digit
$b_i-1$ in that direction. Otherwise adding $d_i$ supplies a
partner. Subtracting $j d_i$ for $0\le j<b_i$ yields distinct
classes since a bad class requires $d_i>a$. Two such lists from
different bad classes cannot intersect. An intersection with
unequal $j$ would give a member of a bad class with a smaller digit.
Thus at least a fraction $1-1/b_i$ of the representatives have a
partner, and there are at most $B$ representatives in all.

Use (7)–(8) of the adjacent comparison proof with $K$ as in (7)
here. The dimension is at most $2rKB\le N$. Its product estimate
(9), with the new layer and boundary fractions, becomes
$$
 \frac{\log\Pi}{nK|U|}
 \le \epsilon_s+2\beta+\frac{12r\log(n+1)}n
          -(1-1/K)(1-p)\alpha(1-51r^2\omega)<-\Delta/2 .
$$
Here $U$ is the set of representatives. The starting height costs
at most $\Delta/8$, the lost layer costs at most $2/K\le\Delta/8$,
and $12r\log(n+1)/n+102r^2\omega<\Delta/8$.

Both interval counts of §§1 and 5 in the two-row proof apply
without further losses. In detail, the number of available
coefficient vectors is at most $9^r\le N^2$ since $2^E\ge3$.
We still have $\omega\ge1/N^2$, $12r+4+2(K+1)<N$, and
$\Delta\ge16/K$. These give the individual and product bounds
(6) of that proof. In the exceptional equation, group level $j$
of the first row with level $j+1$ of the second, as in (10) of
the adjacent comparison proof, including the two unpaired boundary
levels. The powers of two for a pair still belong to $P_{t_i}+V^+$.
Thus the separated classes and the separated base orders
$jn-t_i,jn-\sigma_i$ give the second interval count exactly as
there. Together with the small indices the total is at most $D(s)$.
Finally $K=O(s+2)$ and $E=E_*+O(1/(s+2))$, proving (8).

## 2. Comparing at the final divisor

The orbits of addition by $h$ modulo $q$ are the residue classes
modulo $g$. Each nonconstant class of letters contributes at
least two changes to $s(h)$, since the class is traversed
cyclically. Every mismatch in $T_v(g)$ belongs to one of those
classes, and the $g$ positions used in the comparison represent
each class once. For **every** start $v$,
$$
                          2T_v(g)\le s(h).                    \tag{9}
$$
Equivalently the last pair of the subtractive Euclidean algorithm
is $(g,g)$, with two copies of the same comparison. Counting the
nonconstant classes avoids any condition on the intermediate
quotients of the algorithm.

Start at a minimum. By the [two-logarithm inequality](approximations.md)
and the cycle product, $\log X_v\le18+16\log q\le50\sqrt q$.
For $s(h)\le S$ put $s=\lfloor S/2\rfloor$ and
$$
                     q_0=(50\cdot 2^{A(S)}/\epsilon_s)^2 .
$$
If $q\ge q_0$, then
$$
     \log X_v\le\epsilon_s q\,2^{-A(S)}\le\epsilon_s g.
$$
Since $R\ge2$, the first $2g$ inputs from $v$ are distinct.
By (9) and the lemma, $g$ uses at most $D(s)$ indices. A fixed
index of $g$ contributes at most $A(S)+1$ indices of $q$ by (6).
Thus an explicit upper bound in Theorem 1 is
$$
            1+\lceil\log q_0\rceil+(A(S)+1)D(\lfloor S/2\rfloor).
                                                               \tag{10}
$$
Now $\log q_0=O(A(S)+\log(S+2))$ and
$\log A(S)=O((S+1)\log(S+2))$. Taking two logarithms in (10)
gives (2) by (8). For (3), a violating scale up to $J$ uses a
budget at most $S=\lceil c\log\log(J+1)\rceil$ for large $J$.
Inserting this in (2) gives at most
$$
     2^{(\log(J+1))^{c/C_*}(1+\log\log(J+1))^{O(1)}}=2^{o(\log J)}
$$
indices, as claimed.

## 3. Uniformity in the starting position

Under the hypotheses in (4),
$g\ge q\,2^{-(\log q)^\nu}\ge q^{1-\delta/2}$
for all sufficiently large $q$. Put
$s_q=\lceil c\log\log\log q\rceil$. Then
$q^{1-\delta}\le\epsilon_{s_q}g$ by (8), with an effective threshold
depending only on $\nu,\delta,c$. This comparison uses the local
budget at $q$, before any grouping by scale.

If (4) fails up to index $J$ beyond that threshold, the lemma
applies with budget $s_q\le s_J^*=\lceil c\log\log(J+1)\rceil$.
Taking the union over these possible budgets gives at most
$$
        \sum_{s=0}^{s_J^*}D(s)
        \le 2^{(\log(J+1))^{cE_*}(1+\log\log(J+1))^{O(1)}}
        =J^{o(1)}
$$
indices of $g$. A fixed index of $g$ yields at most
$2+(J+1)^\nu$ indices of $q$. This proves (4).

For (5), use (6) with the actual $s(h)$ to obtain
$$
       \log\log R\le (a/2+o(1))\log\log q
$$
under its mismatch hypothesis. Choose $a/2<\nu<1$ and apply (4).
This also covers bounded $s(h)$.

## Sources and scope

* [Effective rotation order](effective-rotation-order.md) bounds
  the order at each individual shift. [Adjacent comparisons](adjacent-scales.md)
  and [lengths of two trajectories](two-row-scales.md) give the
  uniform interval estimates. The interpolation in (7) is from
  [variable widths](rotation-scales.md).
* The published input is J.-H. Evertse and R. G. Ferretti,
  [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4),
  Annals of Mathematics **177** (2013), 513–590, Theorem 2.3,
  Lemma 15.3 and Proposition 17.5.
* The [minimum estimate](approximations.md) is used in Theorem 1,
  as well as in the order estimate. The implication (4) for
  arbitrary adjacent lengths uses only the local lemma.
* The [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md)
  asks for an effective bound at every sufficiently large period.
  The results here permit exceptional periods of unknown size.
  This paper proof is pending independent review and formal verification.
