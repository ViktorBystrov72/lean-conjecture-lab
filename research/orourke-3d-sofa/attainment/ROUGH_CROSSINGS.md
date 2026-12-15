# Arbitrary crossings with a Lipschitz frame

We finish the [theorem for measurable speeds](MEASURABLE_SPEEDS.md).
Keep the charts, bounds and shortened interval of that proof.
Take $G$ of positive length with (7) there. Write $I$ for any
closed subinterval in the patch and $F$ for a compact connected
set of allowed normals in $x\in I$, $0<h\le U$ crossing from
one end to the other. We prove
$$
 |I|\le 100 |I\setminus G|+ C U^{1/4}(1+|\log U|)^{13/2}         \tag{1}
$$
uniformly at small $U$. This contradicts the crossings with
$U\downarrow0$ over a fixed interval about a density point
of $G$.

## The oblique side cost

Use the [three low points construction](SMOOTH_CROSSINGS.md#finding-a-side-from-three-low-points)
at scale $R\le U$. Its hypotheses and conclusion are purely
in $(t,s)$ coordinates. Assume $|I|>300U$, since otherwise
(1) is immediate with a larger $C$. On a side with $s=s_0$
constant we have an allowed endpoint $(t_0,s_0)$,
$r=t_0-s_0\le R$, and an allowed point for each first
parameter $t'\in[s_0-R^{3/2},t_0]$ with
$$
                   r-(t_0-t')/2\le h'\le 100R.
$$
The other case is obtained by reflection. The side joins
the diagonal to the endpoint. Use
$$
 \widehat X=\min(X,\max(\Phi-Y,\Phi/2)),\qquad
 \widehat Y=\min(Y,\max(\Phi-X,\Phi/2)).
$$
The same expressions work at $\Phi<0$, when both equal
$\Phi/2$. They sum to at most $\Phi$ and leave the supports
unchanged at all allowed normals. We show that the cost of
the whole side is still at most $C R^{23/4}$.

Here are details accounting for the possible negative $\Phi$.
Let $z,z'$ be a point lost in one plane and an old maximizer
in the opposite plane, ordered so that $z\in H$, $z'\in-H$.
Use the notation of the [oblique cost estimate](SMOOTH_CROSSINGS.md#an-oblique-side-of-the-replacement),
$$
 \begin{aligned}
 w&=z-P(t),& B_1&=-w\cdot U(t),& p&=w\cdot T(t),\\
 w'&=z'-Q(s),& B_2&=w'\cdot T(s),&
 \delta&=t_0-t,\qquad l=R^{3/2}.
 \end{aligned}
$$
At a loss $0<h<r$ and $m\cdot(z+z')>1$ since the assigned
excess for the lost point is at least $\Phi$ minus the true
opposite excess. The two pairings of $m$ with $w,w'$ are
at least $-C h^4$ by (6) of the local geometry. Thus by the
containing balls and (3) there,
$$
   B_i\ge-C h^3,\qquad |w|^2\le C h\max(B_1,0)+C h^4,\quad
               |w'|^2\le C h\max(B_2,0)+C h^4 .                \tag{2}
$$
In particular $|w|+|w'|\le C R$.

The allowed test at $t'=t$ has height at least $h+\delta/2$.
The endpoint at fixed $s$ has height $h+\delta$. At both
tests the true excesses are bounded by $C R^3$.
Subtracting the old lower bounds after normalization as
in (3) of the local geometry yields
$$
       \delta \max(B_i,0)\le C R^3,\qquad X,Y\le C R^3 .          \tag{3}
$$
For the second assertion use true maximizers at $m$, which
have nonnegative transverse coordinate by (8) there.
At $t'=t-l$ the allowed point has $s-s'\ge(\delta+l)/2$.
By the quadratic curve bound at this test,
$m'\cdot w\le C(R^3+l^2)$. Subtract $m\cdot w\ge-C h^4$
and integrate $M_t,M_s$ along coordinate lines, using
their positive leading coefficients and $O(R)$ errors in
the frame at $t$. The resulting inequality is
$$
       -a_* l p + b_*(s-s')B_1\le C R^3,\qquad
                         0<c\le a_*,b_*\le C .
$$
Thus $p\ge c'\max(B_1,0)-C'l$, including $B_1<0$ by
(2) and $s-s'\le C R$.

Testing the same pair $z,z'$ at $M(t_0,s_0)$ gives
$p+B_2\le C(\delta+R^2)$. Indeed the change paired with
$m$ is at least $-C\delta^2$, and $P(t)+Q(s)-m=O(R^2)$.
Its pairing with $w+w'$ is $\delta$ times a positive bounded
coefficient times $p+B_2$ up to $O(\delta R^2)$, since
only $t$ changes. Therefore
$$
          |p|+|B_1|+|B_2|\le C(\delta+l),\qquad |B_2|\le C l,
                                                                    \tag{4}
$$
using (3) for $\delta\ge l$ in the last estimate.

In material coordinates on the first side,
$$
           p=\int_t^\tau a(u)\,du+O(R^2),\qquad B=B_1+O(R^2),
$$
by the Lipschitz frame and (2). At each $\tau,B$ the thickness
in depth of all losses is at most $C R^3$. In fact the true
old support bound at each tested normal is valid for every
old point on this fiber. The assigned bound increases the
required depth by at most $C R^3$ by (3), (6) of the local
geometry and the uniform positive normal component. The
lowest old depth on the fiber thus gives a common reference
for the whole union. There is no need to assume $B\ge0$.

For $\delta\le l$ the $\tau,B$ ranges on the first side
have lengths at most $C l$ by (4). In a dyadic range
$J<\delta\le2J$ with $l\le J\le R$, they have lengths
$O(J)$ and $O(R^3/J)$ by (2)–(4). This costs a total of
at most $C R^6(1+|\log R|)$. On the reflected side $s=s_0$
is fixed and $|w'|\le C R^{5/4}$ by (2), (4). The $\tau$
range there is $O(R^{5/4})$ and the transverse range is
$O(l)$ by the same approximation to $B_2$. The thickness
bound is unchanged. Hence this side costs at most
$C R^{5/4+3/2+3}$, proving the stated combined estimate.

## Gains on intervals with high density

Take two centers at scale $R$ separated by more than $50R$.
Use the network of $F$ with two sides and erase the relative
component over the bottom segment exactly as in
[the separation argument](SMOOTH_CROSSINGS.md#the-region-removed-between-two-sides).
All its topological hypotheses hold. In particular $h<0$
is forbidden, and the side assignments agree with the true
planes at every intersection with $F$. The old free angle
may be kept throughout. All changes are in a patch chosen
short enough for the strict gate margin on this network.

Consider any interval $J$ of length $20R$ between the two
centers at distance at least $K R$ from them, where $K$ is
a large fixed constant. Suppose $J$ contains no center at
scale $R/2$ and
$$
                         |J\setminus G|\le |J|/100 .             \tag{5}
$$
By [the three subintervals test](SMOOTH_CROSSINGS.md#gains-where-no-center-is-available)
there is a closed interval of length $R$ inside $J$ above
which $F$ has no point of height at most $R/2$. All tests
over it below that height have been erased, including the
diagonal there. In its middle half at most $R/5$ of length
is outside $G$. Subdivide this middle half into $n_0$ equal
intervals with a sufficiently large **fixed** $n_0$. At
least one interval of length $L=R/(2n_0)$ has at least
half its length in $G$. The [density lemma](DENSITY_SET.md)
supplies $x$ in that interval and a height $h$ with
$$
       c R/(1+|\log R|)\le h\le R/(2n_0),\qquad
                          \max(X,Y)\ge\zeta h^3 .                \tag{6}
$$

For clarity, we verify the gain with possibly negative side
assignments and the varying height in (6). Suppose $X$ gives
the witness. A maximizing point has material parameters
$$
 B_*\ge c h^2,\quad 0\le D_*\le C h B_*,\quad
                         |\tau_*-x|\le C h
$$
by [the material estimates](MEASURABLE_SPEEDS.md#material-estimates).
For $h'\ge D_0 h$ with $D_0$ a sufficiently large fixed
constant we have
$$
               X(t',s')+(t'-\tau_*)^2\ge c h'h^2 .              \tag{7}
$$
Indeed if $|t'-\tau_*|\ge\sqrt{h'}h$ this holds directly.
Otherwise the component of $m'$ along $-U(\tau_*)$ is at
least $c h'$ by (3) of the local geometry and
$\sqrt{h'}h=o(h')$. The true test on the witness and (2)
of the local geometry give
$$
       X(t',s')+C(t'-\tau_*)^2\ge c h' B_*-C h B_*
                                   \ge c' h' B_* .
$$
Choose $D_0$ before $n_0$. By the Lipschitz bound for
$\sqrt{X+(t'-\tau)^2}$, (7) with a smaller constant holds
on $|\tau-\tau_*|\le c_6 h^{3/2}$. There take
$$
       \epsilon h^2\le B\le2\epsilon h^2,\qquad
                 \epsilon^2 h^3\le -D\le2\epsilon^2 h^3 .
$$
As in (6) of the density lemma, (7) guarantees (10) of the
local geometry for the high true tests. A lower true test
violating that sufficient bound would have
$|t'-\tau|\le C h^{3/2}$, hence $|x'-x|\le C' h$ with
$C'$ depending on $D_0$. By choosing $n_0$ large this test
lies inside the erased rectangle. A new side plane at any
height $h'\le R$ has assigned excess at least $-C(h')^4$.
For this plane a failure would require
$$
        |t'-\tau|\le C\big(\sqrt{h'B}+B+\sqrt{|D|}+(h')^2\big),
$$
hence $|x'-x|\le C''R$, excluded by the choice of $K$
since both sides are within $20R$ of their centers. Fixed
and distant tests are harmless by (9) of the local geometry.
The reflected argument applies to $Y$.

The volume gained inside the two material charts from this
one interval is thus at least $c h^{13/2}$, all of it beyond
the old diagonal. Its material parameter lies strictly inside
$J$ by the same choice of $n_0$. Thus intervals with disjoint
interiors give disjoint gains.

## Summation

Use the [nested center intervals](SMOOTH_CROSSINGS.md#a-nested-choice-of-endpoints)
$I_R$ for $R=2^{-j} U$. The initial end margins have total
length at most $24U$. At each scale the difference
$I_R\setminus I_{R/2}$ has at most two intervals without
centers at scale $R/2$. If the endpoint separation is small,
charge $O(KR)$ of length directly. Otherwise apply the
comparison with the two endpoint centers at scale $R$.
After removing $K R$ margins partition the two remaining
intervals into pieces of length $20R$ with disjoint interiors
and remainders of total length $O(R)$. One can discard the
first and last piece of each group to keep the closed pieces
away from endpoints.

If $n$ pieces satisfy (5), the losses and disjoint gains give
$$
      c n\left(\frac R{1+|\log R|}\right)^{13/2}
                                  \le C R^{23/4}.
$$
Their total length is at most $C'R^{1/4}(1+|\log R|)^{13/2}$.
The length of all pieces failing (5) is at most 100 times
the length outside $G$ in this difference of nested intervals.
These differences are disjoint up to endpoints and the
process terminates for each $F$ since its minimum height
is positive. Summing the geometric series with the indicated
logarithmic factor proves (1). This proves the theorem.

The proof still requires a Lipschitz frame and positive
essential lower bounds on the two speeds on an open interval.
It gives no exclusion for a general Lipschitz parameterization
of the two contacts without these conditions.
