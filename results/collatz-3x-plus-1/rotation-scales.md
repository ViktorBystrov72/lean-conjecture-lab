# Effective bounds on the number of scales with small rotation distance

Write the odd-only Collatz recurrence as
$$
     2^{e_j}x_{j+1}=3x_j+1,\qquad e_j\ge1 ,
$$
with positive odd integers $x_j$. Put $\gamma=\log_2 3$ and $\rho=\gamma-1$.
A dyadic scale of a positive integer $d$ is the integer $\lfloor\log_2 d\rfloor$.

The [two-segment finiteness argument](rotation-finiteness.md) concerns adjacent stretches of an exponent word that agree except at a bounded number of letters. We give an effective bound on the **number** of exceptional dyadic scales. The bound does not locate the last exception. We use the interval theorem of Evertse and Ferretti, including their description of the exceptional subspace for general systems of forms. We use no conjectural height inequality.

## 1. Statements

**Theorem 1.** Fix $0<\delta\le 2-\gamma$. Consider all $d$ for which some trajectory with distinct inputs $x_0,\ldots,x_{2d-1}$ satisfies
$$
 \log_2 x_0\le (2-\gamma-\delta)d,\qquad
 \#\{0\le j<d:e_j\ne e_{d+j}\}\le S .                            \tag{1}
$$
The number of dyadic scales of all these $d$ is at most
$$
                 2^{\,2^{O_\delta(S+1)}} .
$$
The constants are effective. An explicit formula is given in §7. The endpoint $x_{2d}$ may repeat an input.

For a primitive positive integer cycle of least odd period $q>1$, put
$$
 s_{\min}=\min_{0<h<q}\#\{j\bmod q:e_j\ne e_{j+h}\}.
$$
Define
$$
     \vartheta_*=\frac{24}{\gamma}-15,\qquad
     E_* = 2-\vartheta_* \log_2(4/3).
$$
Here $0<\vartheta_*<1$ and $E_*<2$, since $3/2<\gamma<8/5$.

**Theorem 2.** For every fixed $0\le\vartheta<\vartheta_*$, put $E(\vartheta)=2-\vartheta\log_2(4/3)$. The number of dyadic scales of $q$ admitting a primitive positive integer cycle with $s_{\min}\le S$ is effectively bounded by
$$
                   2^{\,2^{E(\vartheta)S+O_\vartheta(\log(S+2))}} .       \tag{2}
$$
In particular, for every $c<1/E_*$, outside a set of dyadic scales of natural density zero, **every** such cycle satisfies
$$
               s_{\min}>c\,\log_2\log_2\log_2 q .                  \tag{3}
$$
For $0<c<1/E_*$ the exceptional scales among $0,\ldots,J$ number at most $2^{o(\log_2 J)}$ with an effective estimate given in §8. The density concerns the scale indices, with no assertion of existence of cycles on any of them.

For each fixed $S$ the results imply ordinary finiteness of the cycles, since each bounded period has only finitely many exponent words and each exponent word at most one positive fixed point. The effective information in (2) permits exceptional periods of unknown magnitude. It does not give the pointwise estimate (3) on every sufficiently large scale with an effective threshold.

The main changes relative to the qualitative two-segment argument are as follows.

* Use the real linear forms **backwards** from each selected time to its successor. A segment of $h$ odd steps with exponent total $A$ has cost at most $A-h$ in this direction. This order also gives the appropriate greedy basis on every subspace.
* Put the accumulated exponent at each selected time into its coordinate. The real forms then have coefficients $1,-1$. Only the comparisons at 3 need a finite set of shifted powers of 2. Their losses are charged to disjoint lengths, so constant relative overlap suffices.
* The integrated dimensions of intersections of two spans of linear forms control the weight of every subspace. Any exceptional subspace capable of containing the point must lose rank inside a single group of differences. A separation argument using the explicit height bound for that subspace rules this out.

## 2. A version with variable widths

Let $s=S+1$. Suppose that for an integer $d$ as in the trajectory hypothesis, there are at most $S$ mismatches. Split the positions in $[0,d-1)$ into the maximal nonempty matching intervals $[b_i,t_i)$ and the individual mismatches. **The last position $d-1$ is omitted** so all times used below are strictly before the final endpoint. Write $g_i=t_i-b_i$, with $t_i$ increasing. Then
$$
      m=\#\{i\}\le s,\qquad \sum_{i=1}^m g_i\ge d-s .
$$
When $d>s$ at least one interval remains. Let $0\le\theta<1$ and $0<\eta\le1$. We allow the starting condition
$$
                  H_0:=\log_2 x_0\le[\gamma(1-\theta)-2\rho-\eta]d .       \tag{4}
$$
Suppose positive integers $L_i\le L$, with $L\ge2$, can be chosen so that
$$
          \sum_i g_i/L_i\le\theta\sum_i g_i,\qquad
          \prod_i L_i\le M_* ,                                      \tag{5}
$$
for a given positive integer $M_*$. The formula of §7 holds uniformly under these assumptions. For Theorem 1 take $L_i=L=\lceil 2\gamma/\delta\rceil$, $\theta=1/L$, $\eta=\delta/2$ and $M_*=L^s$. Then (1) implies (4).

In the rest of the proof take
$$
 d\ge d_0=\max\{(32/\eta)^2,\ 32s/\eta\},\qquad
 K=\lceil32/\eta\rceil,\qquad N_*=2s K M_* .
$$

### 2.1. The trajectory estimates

Write $H_t=\log_2 x_t$, $P_t=\sum_{j<t}e_j$. For $0\le t\le2d$,
$$
     H_t+P_t-t=H_0+\rho t+\sum_{j<t}\log_2(1+1/(3x_j)).
$$
By distinctness of the inputs the last sum is at most $(1+\log(2d))/(3\log 2)\le2\sqrt d$, with natural logarithms denoted by $\log$. The crude bounds $H_t\le3d$ and $P_t\le5d$ also follow immediately from $3x+1\le4x$, $e_j\ge1$ and (4). In particular $H_t\le2d$ for $t\le d$.

For $t<t+h\le2d$ put $A=P_{t+h}-P_t$. Expanding the recurrence gives
$$
 0<\frac{2^A}{3^h}x_{t+h}-x_t
    =\sum_{a=0}^{h-1}\frac{2^{P_{t+a}-P_t}}{3^{a+1}}
    \ <\ 2^{A-h},                                                \tag{6}
$$
because $P_{t+a}-P_t\le A-h+a$ and $\sum_{a\ge0}2^a/3^{a+1}=1$.

At a matching interval the difference between the two tracks is multiplied at each step by 3 divided by the same power of 2. Thus
$$
     3^{g_i}\mid x_{d+t_i}-x_{t_i}\ne0.                           \tag{7}
$$

## 3. Many separated shifts with weighted overlap

Put $D_i=P_{d+t_i}-P_{t_i}$. These positive integers are at most $5d$. Define
$$
   A_0=2^{8N_*},\qquad C=s\,s!\,(L+1)^s,\qquad
   G_*=C(A_0 C)^s .
$$

**Lemma 3.** There are an integer $1\le G\le G_*$ and a nonempty set $\mathcal U$ of $M\le M_*$ nonnegative integers with the following properties.

* Every $u\in\mathcal U$ has the form $\boldsymbol a_u\cdot\boldsymbol D$ with $0\le a_{u,i}<L_i$. Distinct members differ by more than $A_0G$.
* For each $i$ there is a partial matching of one copy of $\mathcal U$ to another, with $M_i$ edges $(u,u')$, such that
  $$
        |D_i+u'-u|\le 2G,\qquad
        \sum_i g_i M_i\ge(1-\theta)M\sum_i g_i .                  \tag{8}
  $$

**Proof.** Consider integer vectors $\boldsymbol a\in[-L,L]^m$. For $j=0,\ldots,m+1$ span over $\mathbb Q$ those vectors satisfying $|\boldsymbol a\cdot\boldsymbol D|\le(A_0 C)^j$. Two consecutive spans must agree, say at $j$ and $j+1$. Each vector at the latter threshold is a linear combination of a basis from the former threshold with each coefficient of absolute value at most $m!L^m$. Indeed restrict to an invertible minor on the independent columns and use Cramer's rule with nonzero integral denominator. This also handles the zero span separately. With $G=C(A_0 C)^j$, every such scalar product has absolute value at most $G$ or greater than $A_0G$.

Give the box of integer vectors $0\le a_i<L_i$ the uniform measure and take the values $\boldsymbol a\cdot\boldsymbol D$. Group values at distance at most $G$. This is an equivalence relation since distance at most $2G$ implies distance at most $G$ by the gap just proved. Each class has diameter at most $G$ and distinct classes have distance greater than $A_0G$. Let $\mu_U$ be the mass of a class $U$, including multiplicities in the box.

For a fixed $i$ join a class $U$ to a class $U'$ if a box point in $U$ can be decreased by $e_i$ to a box point in $U'$, where here $e_i$ denotes the $i$th coordinate vector. This is a partial matching. Two values in one class differ by at most $G$, so their translates by $-D_i$ are in the same class, and the same argument works for the inverse. The sum over its edges of $\min(\mu_U,\mu_{U'})$ is at least $1-1/L_i$, by counting box points with $a_i\ge1$.

For a real $z>0$ keep the classes with $\mu_U\ge z$ and restrict all matchings to them. The integral over $z$ of the number of classes is one. For each $i$ the integral of its surviving edge count is the sum of the minima just considered. Weighting by $g_i$ and using (5), there is a nonempty level at which the weighted edge count is at least $(1-\theta)\sum_i g_i$ times the number of classes. Select one representative value of each surviving class and one box point giving it. Moving to these representatives changes a translation by at most $2G$. This proves (8). $\square$


## 4. The interval theorem used here

We state the part of [Evertse and Ferretti, Theorem 2.3, (2.19)–(2.25) and Proposition 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=9) that we use. Let $N\ge2$. At the places $v=\infty,2,3$ take $N$ independent rational linear forms $L_{jv}$ in $N$ variables, with determinant of absolute value one at the corresponding place. At all other places use the coordinates. Let $R\ge N$ bound the total number of distinct forms. Suppose $0<\lambda\le1$ and choose weights $c_{jv}$ summing to zero at each place, vanishing outside the three places, with $\sum_v\max_j c_{jv}\le1$. For $Q\ge1$ set
$$
 H_Q(z)=\prod_v\max_j\big(|L_{jv}(z)|_v Q^{-c_{jv}}\big)
$$
with $|p|_p=p^{-1}$. For a rational subspace $V$, put
$$
 w(V)=\sum_v\min_{I_v}\sum_{j\in I_v}c_{jv},
$$
where $I_v$ ranges over bases of $V^*$ obtained by restriction of the indicated forms. The zero space has weight zero. The exceptional subspace $T$ of that theorem is proper and rational, and satisfies $w(T)\ge0$ by comparison with the zero space in (2.21).

Let $H_2$ be Euclidean projective height, measured on a rational vector by the Euclidean length of its primitive integer representative and on a subspace by its Plücker vector. By [Proposition 17.5, p. 579](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=67),
$$
             H_2(T)\le \big(\max_{j,v} H_2(L_{jv})\big)^{4^N}.    \tag{9}
$$
Write $H_{\mathcal L}$ for the product over places of the largest absolute value there of an $N$-row determinant drawn from the entire list of forms. If a rational $z\notin T$ satisfies $H_Q(z)\le Q^{-\lambda}$, then
$$
    Q<\max\{H_{\mathcal L}^{1/R},N^{1/\lambda}\}
      \quad\text{or}\quad Q\in\bigcup_a[Q_a,Q_a^\omega),
$$
with
$$
  \#\{a\}\le 10^5 4^N N^{10}\lambda^{-2}\log(3R/\lambda),
  \qquad\omega=\lambda^{-1}\log(3R).                             \tag{10}
$$
All this is for a fixed list of forms and weights. The interval endpoints need not be known. The product of the local determinants in the cited theorem is one in our applications.

## 5. Coordinates and local forms

Use the times
$$
       T_1,\ldots,T_{2m}=t_1,\ldots,t_m,\ d+t_1,\ldots,d+t_m
$$
in increasing order. For each $j$ write $T_j=r_jd+t_{i(j)}$, with $r_j=0$ or 1. Use the $N=2mKM$ coordinates
$$
          Z_{kju}=3^{kd-t_{i(j)}}2^{P_{T_j}+u}x_{T_j},
          \qquad 1\le k\le K,\quad u\in\mathcal U.               \tag{11}
$$
They are positive integers. For the two coordinates with the same $k,i$ on the two segments, use the variable names $X_{kiu}$ and $Y_{kiu}$ respectively. Define normalized exponents
$$
     R_{ki}=\gamma(kd-t_i)/d,\qquad
     E_{ki}=\gamma(kd-b_i)/d,\qquad U_{ju}=(P_{T_j}+u)/d .
$$
For each $j<2m$ put $h_j=T_{j+1}-T_j$, $A_j=P_{T_{j+1}}-P_{T_j}$ and $k'=k+r_j-r_{j+1}$.

* At infinity use $Z_{kju}-Z_{k',j+1,u}$ whenever $j<2m$ and $k'\ge1$. Otherwise use the coordinate form. Denote the normalized cost by $a_{kj}=(A_j-h_j)/d$ for a difference and $a_{kj}=H_{T_j}/d$ for a coordinate. All costs are nonnegative. By (6) the normalized logarithm of the real absolute value is bounded by $R_{k,i(j)}+U_{ju}+a_{kj}$. Indeed the successor has its 3-exponent lower by $h_j$ and its 2-exponent higher by $A_j$.
* At 2 use coordinates. Their normalized logarithms are $-U_{ju}$.
* At 3 use coordinates except that, for each edge $(u,u')$ of the matching for $i$, use
  $$
         Y_{kiu'}-2^{D_i+u'-u}X_{kiu}                             \tag{12}
  $$
  in place of $Y_{kiu'}$. The normalized logarithm is at most $-E_{ki}$ for these differences by (7), and at most $-R_{ki}$ otherwise.

Here a normalized logarithm is $\log_2|\cdot|_v/d$. Each system is triangular in a suitable order with diagonal one. At infinity the order by increasing $kd-t_{i(j)}$ puts the successor earlier.

For a layer $k>1$ there are no missing successors except for $j=2m$. Hence
$$
 d\sum_j a_{kj}
   = H_{T_{2m}}+P_{T_{2m}}-T_{2m}-(P_{t_1}-t_1)
   \le H_0+2\rho d+2\sqrt d .
$$
Layer $k=1$ loses one further successor at $j=m$, adding at most $2d$ to the upper bound. The relative loss averaged over the layers is at most $2/K$.

### 5.1. Discretizing the bounds

Let $\epsilon=\eta/(64s)$. Round $R_{ki},E_{ki},U_{ju}$ down and $a_{kj}$ up to multiples of $\epsilon$, with hats for the results. Use the following raw weights $p_{jv}$, where the row label $j$ here includes the other indices of (11):
$$
 \begin{aligned}
 p_\infty&=\widehat R_{ki}+\widehat U_{ju}+\widehat a_{kj}+2\epsilon,\\
 p_2&=-\widehat U_{ju},\\
 p_3&=-\widehat E_{ki}\ \text{for (12)},\qquad
       -\widehat R_{ki}\ \text{otherwise}.
 \end{aligned}                                                    \tag{13}
$$
These are upper bounds on the respective normalized logarithms. For the total $P=\sum_{j,v}p_{jv}$ we have
$$
 \begin{aligned}
 \frac{P}{KM}
  &\le \frac{H_0}{d}+2\rho+\frac{2}{\sqrt d}+\frac{2}{K}
      -\gamma(1-\theta)\frac{d-s}{d}+7m\epsilon\\
  &\le -\eta/2.                                                   \tag{14}
 \end{aligned}
$$
Indeed each of the $2m$ times costs at most $3\epsilon$ extra and each matched difference loses at most $\epsilon$ of its gain. The gain before rounding follows from (8). The terms $2/\sqrt d,2/K,2s/d$ are each at most $\eta/16$. Now use (4).

Put
$$
  B=64(1+sL+K),\qquad
  \lambda=\frac{\eta}{8sB},\qquad Q=2^{Bd},\qquad
  c_{jv}=(p_{jv}-\bar p_v)/B ,
$$
where $\bar p_v$ is the mean over all $N$ rows at $v$. Take zero weights outside the three places. The sum of the three ranges of the raw weights is below $B$, since $E_{ki},R_{ki}\le2K$, $U_{ju}\le5(1+sL)$, $a_{kj}\le5$. Thus the normalization in §4 holds. By integrality outside the three places and (14),
$$
                  H_Q(Z)\le 2^{dP/N}\le Q^{-\lambda}.            \tag{15}
$$

## 6. Excluding the exceptional subspace

This is the step that allows a uniform count of scales. The argument works on a subspace without assuming independence of coordinates from different groups.

Let $V$ be a proper rational subspace of dimension $r$. Suppose that for each fixed $k,i$ the $M_i$ forms (12) remain independent on $V$. We prove $w(V)<0$.

At infinity order coordinate projections by increasing $kd-t_i$, and greedily take on $V$ an independent basis $I$. Replacing its coordinate projections by the real forms with the same labels keeps a basis. Indeed every extra term is from a strictly earlier projection and is a linear combination of earlier selected projections. At 2 take the coordinate projections with the same labels $I$. The $\widehat U$ contributions cancel. The selected sum of $\widehat R$ is the **minimum** for a coordinate basis, because rounding is monotone.

At 3 take a basis with **maximum** sum of the weights $\widehat E$ for differences and $\widehat R$ for the other forms. Write $J$ for its labels and $B_j'$ for these nonnegative weights. We claim
$$
    \sum_{j\in J} B_j'-\sum_{j\in I}\widehat R_j
        \ge \sum_{k,i}M_i(\widehat E_{ki}-\widehat R_{ki}).       \tag{16}
$$
For a real threshold $z$ let $U_z$ be the span on $V$ of coordinate projections with $\widehat R\le z$. Let $W_z$ be the span on $V$ of the forms at 3 with $B_j'>z$. Their sum is $V^*$. For each group $(k,i)$, either all its coordinate projections are included in $U_z$, or its entire basis at 3 is included in $W_z$. The two extremal basis sums on the left of (16) therefore differ by
$$
  \int_0^\infty\big(\dim W_z-(r-\dim U_z)\big)\,dz
   =\int_0^\infty \dim(W_z\cap U_z)\,dz .
$$
This follows by greedy selection in decreasing and increasing weights respectively and integrating the counts of selected labels above $z$. On $[\widehat R_{ki},\widehat E_{ki})$ the intersection contains all $M_i$ indicated differences of that group. These intervals have disjoint interiors, since this held before monotone rounding for the matching intervals in all $K$ layers. This proves (16).

The remaining raw costs $\widehat a+2\epsilon$ are nonnegative and their selected sum is at most their full sum. Thus the raw sum on the three selected bases is at most $P$ itself. Centering now gives
$$
               w(V)\le (1-r/N)P/B<0 .                             \tag{17}
$$

In particular the exceptional subspace $T$ of §4 must lose rank in the differences of some single group, since $w(T)\ge0$. Suppose that $Z\in T$. The individual forms have Euclidean projective heights at most $2^{2G+1}$ by (8). Thus
$$
               H_2(T)\le 2^{(2G+1)4^N}.
$$
A rational space $T$ of positive dimension has an integer basis over $\mathbb Q$ with entries bounded in absolute value by $H_2(T)$. Indeed take a nonzero coordinate of its primitive Plücker vector and use Cramer's rule in these pivot columns, clearing the common pivot denominator. The resulting entries are signed Plücker coordinates or zero. The zero space cannot contain $Z$.

Evaluate the dependent group of differences on this basis and multiply by $2^{2G}$. The resulting rows are integral with entries of absolute value at most $2^{4G+1}H_2(T)$. Taking a maximal independent set of rows and one more, and solving on an invertible minor, gives a nonzero integer relation among the forms on $T$ with coefficients of absolute value at most
$$
             N!\left(2^{4G+1}H_2(T)\right)^N< 2^{A_0 G}.        \tag{18}
$$
A zero row already gives such a relation. The strict inequality follows from $N\le N_*$, $N\ge2$, $G\ge1$ and $A_0=2^{8N_*}$.

On (11) all differences (12) in this group have the same nonzero factor
$$
         3^{kd-t_i}2^{P_{d+t_i}}\big(x_{d+t_i}-x_{t_i}\big)
$$
and the remaining factors are distinct powers $2^{u'}$. Their exponents differ by more than $A_0 G$. By (18) the terms with nonzero coefficients in the purported relation have distinct 2-adic orders, so their sum cannot vanish. Hence $Z\notin T$.


## 7. Counting all systems and scales

An explicit bound for the number of dyadic scales of $d$ under (4)–(5) is
$$
 \begin{aligned}
 \mathcal F&=s M_*\, L^{sM_*}(M_*+1)^{sM_*}
                       (4G_*+1)^s (3+2B/\epsilon)^{3N_*},\\
 X_*&=4G_*+2+\lambda^{-1}\log_2 N_*,\qquad R_*=3N_*,\\
 m_*&=10^5 4^{N_*}N_*^{10}\lambda^{-2}\log(3R_*/\lambda),\qquad
 \omega_*=\lambda^{-1}\log(3R_*),\\
 \mathcal D&=2+\log_2 d_0+
       \mathcal F\left(2+\log_2 X_*+
                              m_*(2+\log_2\omega_*)\right).      \tag{19}
 \end{aligned}
$$
All symbols on the right are explicit in $s,L,M_*,\eta$.

Indeed list the members of $\mathcal U$ in increasing order. There are at most $s M_*$ choices for $m,M$. The representative box points $\boldsymbol a_u$ and the partial matchings in §3 contribute at most $L^{sM_*}(M_*+1)^{sM_*}$ choices. Once fixed, every exponent in (12) is a specified integral linear combination of $D_1,\ldots,D_m$. Their list is determined by the values on a basis of at most $m$ of these linear combinations over $\mathbb Q$. The basis may be chosen by a fixed ordering of the rows. Each value has absolute value at most $2G_*$, so there are at most $(4G_*+1)^s$ possibilities for the entire list. This avoids charging the large coefficient bound separately for every edge.

The real forms and the coordinate forms now require no choices. Each raw weight belongs to the grid of step $\epsilon$ in $[-B,B]$, giving the remaining factor in $\mathcal F$. In particular the number of systems is bounded independently of $d$.

Use $R=R_*$ in (10). By the row length estimate at infinity, the largest determinant there is at most $2^{(2G+1)N}$. At 2 it is at most $2^{2GN}$ and at other finite places at most one. This gives $\log_2 H_{\mathcal L}\le(4G+1)N$. The initial range in the interval theorem therefore has $d<X_*$. Every other interval for $Q=2^{Bd}$ produces an interval of multiplicative ratio $\omega_*$ for $d$, meeting at most $2+\log_2\omega_*$ dyadic scales. Adding the small $d$ range proves (19).

For fixed $L,\eta$ and $M_*$ at most exponential in $s$, we have
$$
 \log_2 G_* = O_{L,\eta}(s N_*+s^2\log(s+1)),\qquad
 \log_2\mathcal D\le (s+1)^{O_{L,\eta}(1)} M_* .                \tag{20}
$$
These estimates follow directly from the definitions, in particular the exponent $s$ on $4G_*+1$ in (19). With the choices following (5) they prove Theorem 1.

## 8. Passing from adjacent segments to cycles

Choose $0\le\vartheta<\vartheta_*$. Use
$$
 \theta=\frac14+\frac{\vartheta}{12},\qquad
 \eta=\frac{\gamma(1-\theta)-2\rho}{2}>0,\qquad
 L=4,\qquad M_*=\left\lceil(4/3)\,2^{E(\vartheta)s}\right\rceil .
$$
Give the $\lfloor\vartheta m\rfloor$ shortest matching intervals width 3 and the others width 4. The sum of the lengths of the former is at most $\vartheta\sum_i g_i$, which proves (5). Indeed the product of widths is
$4^m(3/4)^{\lfloor\vartheta m\rfloor}\le (4/3)2^{E(\vartheta)m}$.
Condition (4) now asks for $H_0\le\eta d$.

For clarity, here are effective details of the reduction from a cycle. Start it at its minimum $x_0$. Put $p=\sum_{j\bmod q}e_j\le2q$, by $3x+1\le4x$. By the [two-logarithm estimate](approximations.md),
$$
 \frac{1}{16p^{15}}\le p\log 2-q\log 3
     =\sum_{j\bmod q}\log(1+1/(3x_j))\le\frac{q}{3x_0}.
$$
Hence $x_0\le2^{18}q^{16}$. Along the lap, using distinctness to bound the sum of corrections as in §2.1, we obtain
$$
             H_u\le 40(1+\log_2 q)+u\qquad (u\ge0).
$$
For $u\ge q$ one may reduce modulo $q$.

For a shift with at most $S$ mismatches take $d=\min(h,q-h)$. Its mismatch count is unchanged. Compare at distance $d$ for a full lap, cutting at the start and just after each mismatch. There are at most $s$ pieces. On a piece of length $a$ starting at offset $u$ all letters agree except possibly the last. The additive terms in the two expanded numerators coincide, since they do not involve the final exponent. The two exponent totals are at least $a$. Subtraction and coprimality with 3 therefore give
$$
     2^a\mid x_u-x_{u+d}\ne0,\qquad
     a\le 40(1+\log_2q)+u+d .
$$
Iterating the upper bound for $u+a$ from $u=0$ yields
$$
 q\le(2^s-1)\big(d+40(1+\log_2q)\big).
$$
In particular if
$$
                     q\ge q_0=(256\cdot2^s/\eta)^2 ,
$$
then $d\ge q/2^{s+1}$ and $H_0\le\eta d$, using $1+\log_2q\le3\sqrt q$. The first $2d$ inputs are distinct and the two adjacent segments have at most $S$ mismatches. Each dyadic scale of $d$ gives at most $s+2$ scales of $q$. The bound for cycles is therefore at most
$$
                 2+\log_2 q_0+(s+2)\mathcal D.                   \tag{21}
$$
By (20) this gives (2).

Finally let $0<c<1/E_*$ and take $\vartheta<\vartheta_*$ with $cE(\vartheta)<1$. For $q<2^{J+1}$ violating (3), it suffices in (2) to take $S=\lceil c\log_2\log_2(J+1)\rceil$ when $J$ is large. The number of such dyadic scales up to $J$ is bounded by
$$
   2^{\,(\log_2(J+1))^{cE(\vartheta)}
                   (1+\log_2\log_2(J+1))^{O_\vartheta(1)}}
          =2^{o(\log_2 J)} .
$$
This proves (3), with tiny periods where the logarithms are undefined omitted. $\square$

## Sources and limitations

* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590. The proof uses Theorem 2.3, equations (2.19)–(2.25), and the height bound of Proposition 17.5. The relevant exponent in (9) is $4^N$.
* The [qualitative rotation theorem](rotation-finiteness.md) gives the adjacent-segment formulation and the reduction starting at the minimum of a cycle. The proof here is independent of the qualitative finiteness assertion.
* The cycle reduction uses [Two logarithms with a uniform constant](approximations.md) and its [Lean certificate](../../ConjectureLab/LogTwoThreeCertificate.lean). The argument in §§2–7 does not require a bound for logarithmic forms.
* The [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md) poses the question of growth of the least mismatch count. It is an AI-assisted research source. The present argument is a research manuscript and has not been refereed.

No general first-arrival bound, convergence theorem or exclusion of all nontrivial cycles follows here. For an effective pointwise estimate when the lag is small compared with the odd period see [the short-lag argument](odd-lag-growth.md).
