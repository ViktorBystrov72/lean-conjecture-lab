# Closing the area estimate by choosing an outer height

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md).
For each row and each sign suppose we have the bound
$$
      \text{area on the free outer graph with }aT\le\sigma t\le bT
                       \ \le\ C T r\,\omega(Cr)                 \tag{1}
$$
under the gap condition of [the ordered pressure estimate](ORDERED_PRESSURE.md).
As there, area means base area at differentiability points and
$\omega$ is the same for both rows. Use $t$ for the slope of
the row under consideration in its own chart. The constants
may depend on $0<a<b<B_0$ and the sign.

**Claim.** This is impossible. In particular, when the slopes
$\kappa_1,\kappa_2$ are nonzero, the two singletons are excluded
without inward directions if the end assumptions of the ordered
pressure estimate hold on both signs in both orders of the
rows. To apply the estimate in the second order use the proper
reversal $(x,y,z)\mapsto(1-z,H-y,1-x)$. It preserves $\omega$
and only changes the sign convention of the transverse slope.

For example, under these assumptions about the two singletons,
suppose both bottom and top miss the corresponding corner
$x=0$ and $z=1$, respectively. Then in at least one order and
on at least one sign, either the selected top height coefficient
$\Lambda$ vanishes or a selected top point has $x_m=u$.

## The scale with large relative height

If $\omega(s)/s$ stays bounded, (1) already contradicts
[the negative tilt test](NEGATIVE_TILTS.md). Otherwise take
$s\downarrow0$ with $\omega(s)/s$ arbitrarily large and with
this ratio at least half its supremum between $s$ and a fixed
small upper cutoff. Such a sequence exists by taking approximate
maxima on intervals whose left ends approach zero. Write
$$
                  m=\omega(s)-s,\qquad K=m/s\to\infty .
$$
Then $m\to0$ and, for all small $u$ in the domain,
$$
                    \omega(u)\le C(m+Ku).                        \tag{2}
$$
Indeed for $u\le s$ use monotonicity and for $u\ge s$ the
choice of the ratio. One row has a material point
$$
       1-X_*\le s^2,\qquad |q_*|\le Cs,\qquad
                       Y_*-Y_0=\epsilon m                         \tag{3}
$$
for some sign $\epsilon$, using the centered support bounds at
both $s$ and $-s$. Take a subsequence with fixed row and sign.

In this row set $l=\epsilon(Y-Y_0)$ and write the outer graph
as $X=1-f(q,l)$ where
$$
 f(q,l)=\max_R (tq+D l-A),\qquad D=\epsilon d,\qquad
                A\ge0,\quad |D|\le C t^2.                        \tag{4}
$$
Use the fixed free box and the graph facts in the
[negative tilt proof](NEGATIVE_TILTS.md). The inequalities
$t q_*+D m-A\le s^2$ hold for all its planes by (3).
If an active plane with an inner endpoint has $A/t^2$
sufficiently small and $t\ne0$, then $|D|\ge c_0t^2$.

## The last crossing for the planes we need

Consider any such planes of sign $D>0$ with
$$
          0<T=|t|\le C_1/K,\qquad A\le C_2 m T^2 .               \tag{5}
$$
The constants $C_1,C_2$ are arbitrary and fixed.
For $\sigma=\operatorname{sign}t$ let $r$ be the last crossing
of $\Phi(\sigma r)=\gamma r^2/4$ below $T$. This exists by the
[upper limit on each sign](OSCILLATING_SUPPORT.md#reaching-the-upper-coefficient),
since $\Phi(t)=A+o(T^2)=o(T^2)$. Monotonicity gives $r/T\to0$.
We claim, uniformly in (5),
$$
                               r\le C m T.                      \tag{6}
$$

Otherwise along a subsequence $A=o(Tr)$. Apply the
[forced patch argument](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
starting with (4) there, using the signed horizontal coordinate
$\sigma q$. It gives area at least $c r^2/T$ at signed slopes
between $T/2$ and a fixed multiple of $T$. The intercept ratios
on the patch tend uniformly to zero. The
[extension beyond the largest slope](NO_ISOLATED_PAIR.md#closing-the-estimate)
therefore lets us apply (1) to this patch with lower endpoint $r$.
This yields
$$
                  r\le C T^2\omega(Cr)
                       \le C'(T^2m+T^2 K r).
$$
Since $T^2K\le C_1^2/K\to0$, absorption gives $r\le C''T^2m$,
contrary to $r/(mT)\to\infty$. This proves (6).

It follows that in a dyadic range $S/2\le |t|\le S$ the
area charged by planes as in (5) is at most
$$
                                C m^2 S^2.                       \tag{7}
$$
Indeed use each sign separately and take the supremum $S_*$ of
the occupied absolute slopes. The centered support ratio at $S_*$
tends uniformly to zero by (5), the intercept estimate and
continuity. By (6) the gap holds from $C m S_*$ to $S_*$
and extends a fixed fraction beyond by the $O(S_*)$ bound on
the centered support slopes there. Apply (1) at scale $S_*$
with lower gap endpoint $C m S_*$. By (2),
$\omega(C' m S_*)\le C''m$ since $K S_*\le C_1$.
This proves (7) with constants independent of the occupied range.

## Exposing a strip on the selected side

Put $g(l)=f(0,l)$ and $p(l)=\sqrt{g'_+(l)}$ for $l>0$ small.
By uniqueness of the contact, $g(l)>0=g(0)$. The function $p$
is positive and nondecreasing, tends to zero at zero by freeness,
and $g(l)\le lp(l)^2$. For almost every $l\in(0,m/2)$
take a plane active at $(0,l)$ with an inner endpoint. Then
$D=p(l)^2>0$, $A\le lD$ and $|t|\asymp p(l)$ by (4) and
the lower tilt bound. Testing at (3) gives
$$
       (m-l)p(l)^2\le s^2+C s p(l),\qquad p(l)\le C s/m.
$$
This bound holds also at $m/2$ by the same reasoning up to
$3m/4$ and monotonicity. The contact endpoint fact used here
holds at every graph point by compactness of the support of
the common contact law. Differentiability is only needed for
the one-dimensional convex function $g$ at $l$.

Count differentiability points with $0<l<m/2$ and
$$
 |q|\le\eta l p(l),\qquad
              f(q,l)\ge g(l)+c p(l)|q| .                        \tag{8}
$$
Here $c>0$ is sufficiently small and $\eta>0$ sufficiently small
in terms of $c$. Almost every height contributes at least one
whole half of the strip up to a null set, by the realizing plane
at zero. At a counted point take an active plane with an inner
endpoint. As in [the strip estimate](NEGATIVE_TILTS.md#a-strip-below-the-singleton),
$$
      |q|\le C l |t|,\quad 0<T=|t|,\quad A\le C l T^2,
                               \quad D\ge c_0 T^2 .
$$
In fact $c p(l)|q|\le |t|\,|q|+C l t^2$, so the strip width
or this inequality gives the first bound. For $q=0$ use
positivity of $g$ to exclude $t=0$. The lower bound on
$|D|$ follows and $D<0$ would give
$f(q,l)\le q^2/(4c_0 l)$, contradicting (8) for $q\ne0$
and positivity at $q=0$.

Now $|q|\le Cs$ by the bound on $p$. Subtract the equality
in (4) from the upper bound at (3). We obtain
$$
         c_0(m-l)T^2\le s^2+T(|q_*|+|q|)\le s^2+C T s .
$$
Thus $T\le C/K$ for **all** counted points. They satisfy (5)
with fixed constants, so (7) applies.

## Integration

Let $m/4\le L\le m/2$, $P=p(L)$ and $\lambda=P^{1/3}$.
At counted points below $(1-\lambda)L$, testing also at
$(0,L)$ gives
$$
       c_0\lambda L T^2\le g(L)+T|q|\le LP^2+\eta LPT.
$$
Thus $T\le C P/\lambda$. Sum (7) over the dyadic ranges up to
this bound. Use the width in (8) on the remaining height interval.
For $I(L)=\int_0^L l p(l)\,dl$ we get
$$
      0<I(L)\le C m^2\big((P/\lambda)^2+\lambda P\big)
                            \le C' m^2 p(L)^{4/3}.
$$
Since $I'(L)=L p(L)$ almost everywhere, this gives
$(I^{1/4})'(L)\ge c m^{-1/2}$ almost everywhere on
$[m/4,m/2]$. Integration yields $I(m/2)\ge c' m^2$.
But $I(m/2)\le m^2 p(m/2)/8=o(m^2)$, a contradiction.

The proof uses both rows in selecting (3), and either sign of
$D$ can arise before the height reflection. An estimate on
negative tilts alone with the factor $\omega(Cr)$ would not
justify this particular selection.
