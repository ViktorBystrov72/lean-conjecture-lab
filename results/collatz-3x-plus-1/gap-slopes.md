# Rigidity of the lengths in simultaneous divisibility conditions

This note uses [the identity transition argument](gap-diagonal.md), abbreviated GD, and [the sparse obstruction](gap-obstruction.md), abbreviated GO. We retain all their hypotheses on the positive integer shortcut $3x+1$ paths. The estimates below are unconditional and effective. The additional arithmetic input is Yu's estimate for a 2-adic logarithmic form.

In GD, one transition of length $L$ with $k$ odd inputs in each row gives a partition into labels. Each label has an adjusted length $\ell=L+p'-p$, where $p,p'$ are its two binary exponents at the cuts. We prove that **for each label the ratio $\ell/k$ is constant** across the identity transitions of the same type with bounded numbers of odd steps. This includes transitions not sharing an endpoint.

**Theorem 1.** For any rational $0<\delta\le1$ and rational $\epsilon>0$, in GD, Theorem 1 one can also require
$$
                    \log_2 D_0\le\epsilon\sqrt M .               \tag{1}
$$
The constants $M_0,C,c$ can now depend effectively on both $\delta,\epsilon$. More precisely, for any prescribed positive rational $\alpha$, one can arrange
$$
  k\max_{i,j}|\Delta_i-\Delta_j|\le\alpha M                      \tag{2}
$$
in GD (2). The quantity $k$ remains bounded in terms of $\delta,\alpha$. Here $D_0$ is the **product** of the pairwise gcds in GD (4).

The dependence on $\epsilon$ in the bound on $k$ matters. In particular we obtain no assertion about exact divisibility for several distinct length classes. All logarithms are binary except $\ln$, and $\gamma=\log 3$.

## 1. A separation lemma

We need a uniform effective assertion on sparse signed expansions. Fix integers $q,H\ge1$.

**Lemma 2.** For all sufficiently large integers $h$ depending effectively only on $q,H$, if
$$
                3^h V=U ,
$$
and each of $U,V$ is a sum of at most $q$ terms $c2^p$ with integer $p\ge0$ and integer $0<|c|\le H$, then $U=V=0$. Positions may repeat and signs are arbitrary.

*Proof.* Suppose the totals are nonzero. Partition the relation into minimal zero sums. At least one part contains terms of both kinds, since the terms of either kind do not sum to zero. In that part each kind has a nonzero total by minimality. Divide out the smallest power of two appearing as an explicit position. Order all the positions with multiplicities as
$$
                 0=r_1\le\cdots\le r_m,\qquad m\le2q .
$$
Every proper nonempty prefix has nonzero sum $3^h A+B$, a multiple of $2^{r_{j+1}}$ for the prefix through index $j$, and $|A|,|B|\le2qH\,2^{r_j}$.

If $AB=0$, then $r_{j+1}\le r_j+\log(2qH)$. Otherwise apply Yu's estimate at two to $-3^h A/B\ne1$, with bases $3,-A/B$ and exponents $h,1$. Its rational form gives
$$
        r_{j+1}\le\nu_2(B)+\nu_2(1+3^h A/B)
                   \ll (1+\log(2qH)+r_j)\ln(3h).
$$
For this specialization see [Bugeaud, Theorem 2.3](https://arxiv.org/pdf/1609.07926#page=4) or [the weighted form, (8)](sparse-input-runs.md#11-the-logarithmic-estimates). When the orders of $A,B$ differ the direct bound by the smaller order suffices. The constants are effective. Iteration gives
$$
                   r_m\ll_{q,H}(\ln(3h))^{2q}.
$$
At the whole part the nonzero sum of one kind is $3^h$ times a nonzero integer, and the other kind has modulus at most $2qH\,2^{r_m}$. This gives $\gamma h\le \log(2qH)+r_m$, impossible beyond an effective threshold. $\square$

## 2. Fixed ratios of length to odd count

Take the cuts and types of GD, §2. Fix a type with prescribed count difference $h\ge\beta M/3$, coefficients $A_l$ and representations $g_i=\sum_l A_l2^{p_{il}}$ with $0\le p_{il}\le\theta M$. Take any identity transition of this type from $i$ to $i'$ with at most $K$ odd inputs in total across the two rows, for a fixed $K$. For a label $l$ denote by $k$ the number of odd inputs per row, $L=i'-i$ and
$$
      \ell=L+p_{i'l}-p_{il},\qquad Q=2^\ell-3^k .
$$
As given by GD (10), after dividing by $2^{p_{il}}$,
$$
                  A_l=3^h V/Q-U/Q .                             \tag{3}
$$
Here $V$ and $U$ are the nonempty event sums for this individual label with every position reduced by $p_{il}$. All those positions are nonnegative, since $p_{il}\le\theta M$ and the event positions are at least $\beta M$. They are at most $L-\beta M$. Both $U$ and $V$ are positive and at most $3^K2^{L-\beta M}$. Also $20M\le L\le3(K+1)M$.

**Lemma 3.** Once $M$ is sufficiently large in terms of $\delta,K$, among all these transitions the values
$$
                 V/Q,\qquad U/Q,\qquad \ell/k                   \tag{4}
$$
are each constant for the given type and label. The threshold is effective and uniform in the rational coefficients of the type.

*Proof.* For two transitions use primes to denote the second set of data. Equation (3) gives
$$
             3^h(VQ'-V'Q)=UQ'-U'Q .
$$
Each parenthesis has at most $4K$ binary terms with integer coefficients of modulus at most $3^{2K}$. Lemma 2 proves both are zero, since $h\ge\beta M/3$. This proves the first two equalities in (4).

The reduced denominator of $V/Q$ is at least $Q/V$, which is at least $2^{(\beta-\theta)M-1-\gamma K}\ge2^{\beta M/2}$ for sufficiently large $M$. This denominator divides both $Q$ and $Q'$. We show that $k'\ell-k\ell'$ must vanish. Otherwise put $d=|k'\ell-k\ell'|=O_K(M)$. The common divisor $G=\gcd(Q,Q')$ is prime to six and divides $2^d-1$, since modulo $G$ the two powers $2^{k'\ell}$ and $2^{k\ell'}$ both equal $3^{kk'}$. The short comparison in GD, §3, with $2^\ell\equiv3^k\bmod G$, gives
$$
                    \log G\le2\sqrt{\gamma k d}+\gamma k+1
                                  \ll_K\sqrt M .
$$
This contradicts the lower bound on the reduced denominator. Hence $\ell/k=\ell'/k'$. $\square$

Write $\mu_l$ for the common ratio $\ell/k$ when identity transitions exist. For any two labels $l,m$ on such a transition, with $a_i$ the leading row odd count at cut $i$, we obtain
$$
 (p_{i'l}-p_{i'm})-(p_{il}-p_{im})=(\mu_l-\mu_m)(a_{i'}-a_i).
                                                                    \tag{5}
$$
Consequently on every connected component of the undirected graph of these transitions, $p_{il}-p_{im}-(\mu_l-\mu_m)a_i$ is constant.

## 3. A large component and an edge with few odd inputs

Follow the descent of GD, Section 2.3. We describe a change in the size of each batch. Write $R_*$ for the fixed monochromatic triangle threshold in that section. Suppose there are at least $d_0 M$ cuts in at most $B_0$ types. Choose one most frequent type. Set
$$
      k_0=\left\lceil 32 B_0 R_*^2/d_0\right\rceil .
$$
Choose the integer batch size $R$ sufficiently large to satisfy
$$
 R\ge 4R_*^2,\qquad
         \frac{4\theta k_0^2 R_*}{R}\le\alpha .                 \tag{6}
$$
Importantly $k_0$ has been chosen before $R$. Now take $K=\lceil8B_0R/d_0\rceil$. As in GD, at least $d_0 M/(2B_0R)$ disjoint batches of size $R$ have at most $K$ odd inputs between their ends for sufficiently large $M$.

Inspect every pair in such a batch, choosing one partition for each pair. If a pair gives an ordinary refinement, take it. If a monochromatic triangle with a nonidentity permutation exists, take the refinement at its middle vertex by GD (9). If every retained batch allows a refinement, pass to the resulting cuts and continue the descent with the updated bounds of GD, §2.3, using $R$ in place of the batch size $R_*$. There are still at most $2s$ stages. Hence some batch has no such refinement, for which the type is fixed and all pairs give permutations.

In this batch put an undirected edge at every identity permutation. Any subset of $R_*$ vertices contains an edge, because it has a monochromatic triangle and none have nonidentity color. In particular the number of connected components is less than $R_*$ by choosing one vertex from each component. Choose a component of size $m\ge R/R_*$. Along an edge $a_{i'}-a_i=k$ increases by at least one in chronological order. In fact the counts $a_i$ strictly increase even between any two distinct vertices of the batch. The type is fixed, so each row has the same increment, and a simultaneous halving interval cannot extend for $20M$ steps by GO (9). Thus the first and last vertices of this component differ in $a_i$ by at least $m-1$, regardless of the path between them in the graph.

Apply Lemma 3 to this type and $K$. Since $0\le p_{il}\le\theta M$, (5) gives for all labels $l,m'$,
$$
         |\mu_l-\mu_{m'}|
              \le\frac{2\theta M}{m-1}
              \le\frac{4\theta R_* M}{R}.                       \tag{7}
$$

We still need an edge in this component with $k$ bounded independently of $R$. Divide the chronologically ordered vertices of the component into successive disjoint groups of $R_*$ vertices. At least $\lfloor m/R_*\rfloor\ge R/(2R_*^2)$ groups occur. The total increase of $a_i$ across their disjoint intervals is at most $K$. One group has increase at most $2KR_*^2/R\le k_0$ by the definition of $K$. There is an identity edge inside that group. Use this edge in GD, Theorem 1. Its individual offsets are $\Delta_l=k\mu_l-L$. Thus (7) and (6) give
$$
              k\,\max_{l,m'}|\Delta_l-\Delta_{m'}|
                \le k_0^2\frac{4\theta R_* M}{R}\le\alpha M .
$$
Grouping equal offsets preserves this inequality. This proves (2).

Choose $\alpha>0$ so small that $\binom{s}{2}2\sqrt{\gamma\alpha}\le\epsilon/2$. The bound GD (5) now gives (1) after enlarging $M_0$ to absorb the remaining bounded terms. All the batch sizes, updated densities and counts of types at the successive stages are fixed in terms of $\delta,\alpha$. Lemma 3 can be applied with the largest $K$ so obtained. This proves Theorem 1. $\square$

## Sources and scope

* [GD, Simultaneous sparse divisibility conditions for a long delay](gap-diagonal.md), especially Sections 2–3.
* [GO, A sparse divisibility obstruction to long delays before a Collatz meeting](gap-obstruction.md), especially Sections 2–4.
* [The weighted logarithmic estimate at two](sparse-input-runs.md#11-the-logarithmic-estimates), following [Y. Bugeaud, Theorem 2.3](https://arxiv.org/pdf/1609.07926#page=4) and [K. Yu, $p$-adic logarithmic forms and group varieties III](https://doi.org/10.1515/forum.2007.009).

This argument bounds the trajectories of the binary exponents within one fixed type along identity edges. The chosen component may occupy a short part of the whole orbit. No assertion that its vertices account for a fixed fraction of all times is used.
