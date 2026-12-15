# A component in the opposite label must leave the switch

Use the assumptions of [the band replacement](SWITCH_BARRIERS.md)
and assume also a free low point in row $j$ relative to $S_0$.
Continue to use $F$ for the label full in row $i$ and $P$ for
the label full in row $j$. Put
$$
 \theta=\sigma\nu_j,\quad
 \nu_1=-1,\quad \nu_2=1,\qquad
 t=\sigma s_j,\quad z=k_i/t,\quad W'=-\theta k_j/t .
$$
The ratios are used only at $t>0$. Locally on $S_0$ this excludes
just the limiting switch $p$. In this note use
$U_l=\sigma Z_l+(1-\sigma)/2$ in either material chart.

**Theorem.** There are numbers $a<b<\min D_i$ such that in a
punctured neighborhood of $p$ the following hold.

1. No point of $S_0$ has $a\le z\le b$. The side $z<a$ has
   only label $P$ and contains points arbitrarily near $p$.
2. The component of $p$ in $P$ contains a nondegenerate continuum
   through $p$ entirely on this side except for $p$. One can
   require the continuum to lie on the selected trace $S'$.
   Its row $j$ is full and its $t$ values contain $[0,t_0]$
   for some $t_0>0$.
3. Row $i$ has a pair of actual opposite contacts with the same
   projection $(Y_i,U_i)$. This projection is unique among such
   pairs and its height is at most one. If the height is less
   than one then at every interior coefficient of $D_i$ there
   is a uniform strict first-order transverse improvement on
   $O_i\times(I_i\cap\{Y_i\ge1\})$.

A continuum means a nonempty compact connected set. No path
connectedness of either label is required for the theorem.

## Interchanging the two rows in the cut

By [the two-test argument](SWITCH_FIBERS.md) we have
$$
       \min D_j>0,\qquad d_*=\theta W_*\in D_i,\quad W_*>0.     \tag{1}
$$
Apply the horizontal replacement on $S'$ with the roles of the
labels reversed, cutting $P$ at $t=r$ and keeping $F$. The free
low point for this comparison is the one in row $j$. Use for
$J'$ the closed interval spanned by the limits of $W'$ on $P$
in $S_0$, so
$$
                     J'\subset -\theta D_j .                  \tag{2}
$$
In this order we have **no** selection assertion about components
of $P$. We detail where the argument stops and what replaces it.

The graph construction and volume comparison in
[the horizontal cut](SWITCH_FIBERS.md#intervals-at-a-fixed-tilt)
use no selection beyond compact connectedness of the marked trace.
Hence at every small $r$ there is a failed join at tolerance
$\eta r$ for some fixed $\eta>0$. Pass to a sequence and take
the one or two limiting triples as in
[the interval calculation](SWITCH_FIBERS.md#at-most-two-triples),
now in row $i$. Write $o$ for their common outer limit,
$b_l$ for the limiting threshold points and $m_l$ for the end
points in this row. With $\alpha=1-Y_i(o)>0$, put
$$
 A_l=(U_i(o)-U_i(b_l))/\alpha,\quad
 L_l=U_i(b_l)-U_i(m_l),\quad
 \beta_l=X_i(m_l),\qquad D=-\min_{J'}(\bar L W')/\bar\beta .
$$
The bars use the limiting weights, with $\bar\beta>0$.
Every $A_l$ is at most $\min D_i$ by the full test. At the
actual left endpoints $q_n\in S'\cap(P\setminus F)$ of the
joins we have
$$
          t_n\to0,\qquad z_n\to z_0<\min_l A_l.                \tag{3}
$$
The strict margin comes from the transverse excess at the
intervening coordinate and the nonnegative material offsets.
All $A_l\le D$ is impossible. The moving triples then separate
the old component **within the band**, without using any switch
outside it, by [the moving test](SWITCH_FIBERS.md#when-the-two-tests-separate).

If all $A_l>D$, the fixed limiting triples exclude every compact
subinterval of $(D,\min_l A_l)$ on $P$ near $p$. At these ratios
all their transverse tests fail to first order and the averaged
height excess has positive first derivative, uniformly by (2)
and the definition of $D$ using $J'$. The left endpoints have
$z_0\le D$ by the same fixed tests. Choose $[a,b]$ strictly
inside this interval.

Otherwise there are two tests with $L_1L_2<0$, $\bar L=0$,
$D=0$ and $A_-\le0<A_+$. Since $\min D_i\ge A_+>0$, (1)
forces $\theta=1$. Thus $J'$ is strictly negative. Also
$U_i(b_+)<U_i(b_-)$, so for the witness $m$ of the negative
$L_l$ we have $U_i(b_+)-U_i(m)<0$. Use the fixed triple
$o,b_+,m$. At $z=0$ the transverse excess per unit $t$ tends to
$\alpha A_+>0$ and the first-order height excess
$$
             zX_i(m)+W'(U_i(b_+)-U_i(m))
$$
is uniformly positive for $W'\in J'$. This excludes a closed
interval about zero on $P$ near $p$. By (3) we can take its
endpoints $z_0<a<0<b<\min D_i$.

In either case all limiting $z$ on $F$ belong to $D_i$, since
$\sigma s_i/t\to1$. Shrink the neighborhood once more to have
$z>b$ on $F$. This proves the first assertion.

## A continuum on the separated side

Choose a small closed chart ball centered at $p$, avoiding the
marks, with the separation valid in it except at $p$. Let
$C_n$ be the component of $q_n$ in the intersection of $S'$
with this ball. Each $C_n$ meets the sphere by boundary
bumping. A component missing the sphere would have a relatively
clopen neighborhood in this compact intersection missing the
sphere, hence a proper clopen neighborhood in $S'$.

If some $C_n$ contains $p$, collapse to $p$ the part on $z>b$,
keeping the side $z<a$ fixed. This map is continuous on $C_n$,
including at $p$, by the missing interval. Its image is the
desired continuum. Otherwise $C_n$ is wholly on $z<a$ for all
large $n$. A subsequential Hausdorff limit contains $p$, meets
the sphere and lies on $z<a$ except at $p$ by the same missing
interval. Either construction gives the second assertion by
connectedness of the $t$ image.

In particular the separated side cannot be omitted entirely
from a marked subcontinuum containing $p$ **if** it is the only
possible side supplied by this test. More generally the proof
can be repeated on any such subcontinuum using its own failed
joins and the same limits (1) and interval $J'$.

## The common contact in row i

The interval $D_i$ is nontrivial by
[the band theorem](SWITCH_BARRIERS.md). The two strict height
signs on the high contacts and the opposite-color switches at
$p$ give the [convex hull chord](TRANSFER_LIFT.md) in row $i$.
The proof there uses only the finiteness of the large components
and the two colors constant on components, so it applies to
the connected-set colors used here. In particular the convex
hull of
$$
 \{(Y_i(o')-Y_i(b'),U_i(o')-U_i(b')):o'\in O_i,\ b'\in I_i\}
$$
contains zero. At any interior $d\in D_i$ all these differences
have nonpositive pairing with $(d,1)$. Any pair giving equality
must have zero difference, by varying $d$ on both sides. A convex
combination giving zero therefore uses actual matching pairs.
All their projections have the same pairing for every $d\in D_i$,
since each simultaneously attains the outer maximum and inner
minimum. Two distinct coefficients give uniqueness.

For every strictly high $b'\in I_i$, (3) and the partial test
at $q_n$ give
$$
 U_i(b')+z_0(Y_i(b')-1)
       \ge U_i(o)+z_0(Y_i(o)-1)> U_i(b_l)
$$
for each of the threshold points above. Increasing $z_0$ to
$d\in D_i$ preserves the strict lower bound, whereas the full
test against $b_l$ bounds the outer maximum at $d$ by
$U_i(b_l)$. A matching pair cannot be strictly high. If its
height is below one, no pair with inner height at least one
can give equality at an interior coefficient. Compactness gives
the uniform improvement.

## Scope

The continuum supplies a continuous range of full rows in the
sense of a connected projection. Its partial rows are separated
from every switch in the punctured ball. Thus even equality of
a full row with that of a nearby switch would not by itself
connect the two rotations in this ball.
