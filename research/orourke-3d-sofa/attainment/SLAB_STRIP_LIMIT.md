# Two infinite tails of projected area in a strip

Use the setting of [the bypass theorem](SLAB_BYPASS.md) with finite
limits $C,D$ on the whole slope plane. In particular, after
magnification about two free singleton contacts,
$$
 \begin{split}
  M_C=M_D=\mu,\qquad
  \operatorname{supp}\mu\subset W\subset\{C+D\le w\},\qquad
  w(x,t)=(x^2+t^2)/2,\\
  C+D=w\ \text{on }\operatorname{supp}\mu,\qquad
  \overline{\xi}_C(q)+\overline{\xi}_D(q)=q
                          \quad\text{for }\mu\text{-almost every }q .
 \end{split}                                                     \tag{1}
$$
Here $q=(x,t)$, $\xi=(X,Y)$, and the bars are the conditional
means of projected area at $q$. The set $W$ consists of all finite
limits of subsequences of used slopes. No saturation is required.

**Theorem.** If the support of $\mu$ lies in a fixed strip
$|x|\le K$, it cannot be unbounded in both directions of $t$.
There is no restriction on the location of the other used slopes.

We prove this by contradiction, assuming both infinite tails.
The proof has two scales. First take the magnification limit for
each fixed finite change. Only then send the size of the change
in the limit plane to infinity. The cases include nonzero drift
of the material intervals and many separate pieces of the trace.

## A comparison for finite changes

Here are the two kinds of change used below.

1. In a bounded open rectangle discard the old tests, inserting
   its entire boundary with the following constants on side
   $i=C,D$, where $u_i$ denotes the corresponding support:
   $$
                     u_i-(C+D-w)/2 .
   $$
   Include all old tests outside the open rectangle.
2. When $W$ itself lies in a fixed strip, shift $x$ by $V(t)$
   at all used slopes, adding $F(t)+V(t)^2/4$ to the first
   constant and $-F(t)+xV(t)+V(t)^2/4$ to the second.
   Both functions are smooth with compact support. In this
   prescription use $V$ only for the horizontal shift.

Let $R_i(\xi)$ be the infimum of the new constants minus the
new slopes paired with $\xi$. For unchanged tests one may use
all old true supports on the retained slope region. For change 2
one may take the infimum over a closed strip containing $W$ in
its interior with the indicated changes throughout that strip.
Write $\mathcal D_i=\operatorname{int}\operatorname{dom} u_i^*$.
In either case
$$
          \sum_i\int_{\mathcal D_i} (R_i+u_i^*)\,d\xi \le 0.       \tag{2}
$$

Indeed, use the [boundary replacement](SLAB_BYPASS.md#reconnecting-the-trace)
in case 1. At finite index use the actual $C_j,D_j,w_j$ to
divide the slack equally, of either sign. At a used boundary
slope the new bounds can only be looser, and keep the original
ones as well. For change 2 apply the shift in the given strip
and leave the other labels unchanged. For large indices there
are no used slopes near the strip edges over the compact range
of change. Give the second constant the exact increment
$w_j(q+(V,0))-w_j(q)-F-V^2/4$, which converges to the indicated
one. Both operations have compact connected graphs over the old
trace, using the free angles and the old marks as before.

For either fixed change the losses lie in bounded boxes of
scaled coordinates. This follows by comparison with the four
unit offsets of an offending slope, as in the
[finite variation proof](SLAB_LINE.md#a-finite-variation-in-the-line-limit).
On each interior fiber every bounded height strictly below
$R_i$ passes the new tests eventually. Indeed each bounded
sequence of new planes limits to one covered by the infimum.
For the second change this uses that all other surviving labels
escape to infinity. The uniform coercivity and the opposite
normal check in that proof apply without modification. The old
roof converges to $-u_i^*$ there. The same attachment, exhaustion
and bounded loss argument proves (2). Taking the infimum over
extra planes can only lower the credited volume. In particular
(2) needs no convergence of the sets of distant labels beyond
the stated property of $W$.

## Material strips

The area laws sample ordinary area on the two open convex sets
$\mathcal D_i$ with slopes $\nabla u_i^*$, up to null sets.
In particular these sets are nonempty. For almost every
material sample $|\partial_X u_i^*|\le K$. Hence on each
horizontal interval in the domain the conjugate is $K$-Lipschitz
in $X$, by integration and continuity on the open set. Write the
interval as $l_i(Y)<X<r_i(Y)$ for $Y$ in an open interval $J_i$.
Its two ends are finite. For instance testing the conjugate
at $(\pm(K+1),0)$ rules out an infinite interval by the
Lipschitz bound. The functions $l_i,-r_i$ are convex. Their
affine minorants give a uniform estimate
$$
                       |X|\le C_0(1+|Y|)
$$
on both domains. On finite height ranges the area is finite,
even at finite endpoints of $J_i$.

Both $J_i$ extend to $+\infty$. At least one must by (1) and
the upper tail of $\mu$. Its positive concave width on that
tail is nondecreasing, so the area there is infinite. These
samples have $t\to+\infty$ as $Y\to+\infty$, by testing the
support inequality at any fixed $(0,T)$ and using the bound
on $X$ and $|x|\le K$. More explicitly for a fixed sample
$(q_0,\xi_0)$, monotonicity gives
$(Y-Y_0)(t-t_0)\ge-2K|X-X_0|$ and hence a uniform lower
bound on $t$ for large positive $Y$. Bounded $t$ is impossible
there by the local boundedness of subgradients in the slope
strip. Likewise, heights tending to $-\infty$ have $t\to-\infty$.
Thus the upper slope tail has infinite mass, which forces the
other height interval unbounded above as well. Reversing signs
gives $J_C=J_D=\mathbb R$.

Every positive concave width on the whole line is constant,
and both endpoints are then affine. Write
$$
  X=m_i Y+\eta,\qquad l_i^0<\eta<r_i^0,\qquad
  L_i=r_i^0-l_i^0>0,\quad H_i=(r_i^0+l_i^0)/2 .
$$
Put $c_i(t)=u_i(0,t)$. Conjugating back from the open domain
and using the horizontal Lipschitz bound yields
$$
 \begin{aligned}
 c_i^*(Y) \le u_i^*(m_iY+\eta,Y)&\le c_i^*(Y)+K L_i,\\
 c_i(t+m_i x)+\max(l_i^0 x,r_i^0 x)-K L_i
           \le u_i(x,t)&\le c_i(t+m_i x)+\max(l_i^0 x,r_i^0 x).
 \end{aligned}                                                   \tag{3}
$$
Indeed the infimum of the conjugate over the open section at
fixed $Y$ is a finite convex function of $Y$ on the line with
conjugate $c_i$. As usual values on the open domain suffice by
taking segments to interior points.

## Counting by height

Let $P(t)$ be the signed cumulative mass of the $t$ projection
of $\mu$ relative to zero, so that
$P(b)-P(a)=\mu\{a<t\le b\}$ for $a<b$ and $P(0)=0$.
All constants below may depend on the limiting pair.

There are constants $d_0,C_1>0$ such that two samples on the
same side satisfy
$$
        t'-t\ge d_0 \quad\Longrightarrow\quad Y'\ge Y-C_1 .      \tag{4}
$$
Indeed apply monotonicity, writing the pairing as
$(Y'-Y)(t'-t+m_i(x'-x))+(\eta'-\eta)(x'-x)$.
Choose $d_0>2K\max|m_i|+1$. The implication also holds against
a subgradient of $u_i$ at $(0,t)$, with $\eta$ in the closed
interval. Every $Y\in\partial c_i(t)$ occurs in such a
subgradient by the subgradient rule for restriction to a line.

For each of these samples or subgradients we have
$$
       P(t-d_0-1)-C_2\le L_iY\le P(t+d_0+1)+C_2 .                \tag{5}
$$
Here is a counting justification that avoids subtracting infinite
masses. The sets of samples with $t\le0$ and with $Y\le0$
have finite symmetric difference by the two tail properties.
The integral of the indicator of $Y'\le Y$ minus that of
$t'\le0$ therefore equals $L_iY$ plus a fixed constant.
By (4) all samples below $t-d_0-1$ lie below $Y+C_1$ in height.
All samples strictly below $Y-C_1$ lie below $t+d_0+1$ in
slope. Comparing the signed indicator integrals proves (5).

We have $P(t)=O(1+|t|)$. In fact samples with $0<t\le T$
have $Y$ bounded below uniformly. Their total height on the two
sides is at most $T P(T)$ by (1). On either side the integral
is bounded below by
$P(T)^2/(2L_i)-C_3P(T)$, by filling the lowest heights first.
This proves the assertion for $T>0$ and use reflection for the
other tail. Thus (5) gives $Y=O(1+|t|)$ and by integration
$$
             L_i c_i(t)=\int_0^t P(s)\,ds+O(1+|t|).             \tag{6}
$$
Indeed translating the endpoints of this integral by a fixed
amount costs at most $O(1+|t|)$. In particular $c_i$ has at
most quadratic growth.

## Parallel strips

If $m_C=m_D$, then both are zero, since the first component of
(1) would otherwise grow like $m_C t$. In this case (3) and
(1) imply
$$
         c_C(t)+c_D(t)=t^2/2+O(1)
               \quad(t\in\operatorname{proj}_t\operatorname{supp}\mu).
$$
At each such $t$, (6) implies
$c_i(t)=a_i t^2/2+O(1+|t|)$ for both sides, where
$$
                  a_i=\frac{L_i^{-1}}{L_C^{-1}+L_D^{-1}} .
$$
There is a constant $D_0$ such that every large $R$ has
projected support points $t_+\in[R,D_0R]$ and
$t_-\in[-D_0R,-R]$. In fact the projection is closed by the
strip bound. At the first $t_+\ge R$ the integral in (6) is
$O(Rt_+)$ by the linear bound on $P$ and constancy in the
gap. This bounds $t_+/R$, and the negative side is identical.

Use change 1 in the rectangle
$|x|<R^3,\ t_-<t<t_+$. On the vertical sides both supports
together are $O(R^3)$ by (3), so there is slack. On either
horizontal side the excess over $w$ is at most
$$
                         C_4(1+|x|)-x^2/2 .
$$
Thus the positive excess is bounded, confined to bounded $x$.
The total loss in the two integrals of (2) is $O(R)$.
To see this, on a losing fiber a new bound must lie below the
old roof. Its slope is on a horizontal side with bounded $x$,
and the original gap there is bounded. Test the old inequality
also at $t\pm R$ with the same $x$ and use (3) and the quadratic
growth to get $|Y|=O(R)$. The horizontal material coordinate
is bounded and the loss in height is bounded.

On a fixed compact rectangle of positive area inside either
material domain the new roof is at least $c_0 R^2$ for some
$c_0>0$. Indeed for $t\ge t_+$ or $t\le t_-$ use
$$
    u_i(x,t)-xX-tY\ge c_i(t)-tY-KL_i
$$
and propagate the quadratic lower bounds at the two end levels
outward by convexity from zero. For $|x|\ge R^3$ test the
support at $(X\pm\epsilon,Y)$ with fixed small $\epsilon$
of the appropriate sign to get a lower bound
$\epsilon R^3-O(1)$. The boundary changes lose at most a
constant. Thus (2) is contradicted as $R$ increases.

## Different directions of the strips

Suppose $m_C\ne m_D$. We first prove a uniform bound on the
mass of every unit interval of $t$. At almost every label the
two conditional samples lie on parallel lines through their
respective means. Here is a direct proof in the limit problem.
Take a limiting unit secant $\tau$ of the area support at the
label, possible by absence of atoms. Pair an arbitrary member
of one subgradient with the opposite mean. Testing at the other
end of the secant using (1) shows that its displacement from its
own mean has nonpositive pairing with $\tau$. The mean of that
pairing is zero, proving the assertion for both conditional
samples.

Write $n=(n_X,n_Y)$ for a unit direction of those lines.
At least one of $|n_X-m_i n_Y|$ is bounded below by a positive
constant independent of the label, by compactness of the circle.
On that side the samples have distance $O(1)$ from their mean
by the strip width. Also at each good label
$$
   \overline Y_C+\overline Y_D=t,\qquad
             m_C\overline Y_C+m_D\overline Y_D=O(1)
$$
since $|x|\le K$. Thus on any one unit interval of $t$ each
of the two means stays in its own height interval of uniformly
bounded length. At every good label at least one of the two
conditional probabilities gives mass one to the corresponding
interval enlarged by a fixed amount. Integrate the sum of these
probabilities. Both enlarged bands have uniformly bounded area,
proving the unit mass bound without choosing the lines measurably.

Equation (5) now gives $L_iY=P(t)+O(1)$ on both sides.
Consequently $t=(L_C^{-1}+L_D^{-1})P(t)+O(1)$ at almost every
label. This bound extends to the projected support by the unit
mass bound. Its complementary intervals have uniformly bounded
length, by applying it at both ends and bounding any endpoint
mass by the unit bound. Thus the same estimate holds on the
entire line. With $a_i$ as above and $\lambda=a_C L_C=a_D L_D$
we have
$$
 \begin{gathered}
        P(t)=\lambda t+O(1),\qquad
        Y=a_i t+O(1),\qquad a_C m_C+a_D m_D=0,\\
        c_i(t)=a_i t^2/2+E_i(t),\qquad E_i\ \text{Lipschitz}.
 \end{gathered}                                                   \tag{7}
$$
The height bound applies both to samples and to the subgradients
of $c_i$, proving the last statement. The relation between the
$m_i$ follows from the means along either infinite tail.

Put $\gamma=a_C m_C^2+a_D m_D^2$. For bounded $x$, (3) gives
$u_i(x,t)=c_i(t)+a_i m_i tx+O(1)$ uniformly in $t$.
At the support points, (1) and (7) therefore give
$E_C(t)+E_D(t)=O(1)$. By the bounded gaps and Lipschitz bounds
this holds for all $t$. For arbitrary $x$ use (3) once again:
$$
 \begin{split}
 u_C+u_D-w={}&(\gamma-1)x^2/2+(H_C+H_D)x
                    +(L_C+L_D)|x|/2\\
    &+E_C(t+m_C x)-E_C(t+m_D x)+O(1).
 \end{split}                                                     \tag{8}
$$
All error bounds here and below are uniform on the whole plane.

## The case of a negative quadratic coefficient

If $\gamma<1$, (8) implies that positive excess is bounded
and confined to bounded $x$. Moreover $w-C-D\ge c_5 x^2$
for sufficiently large $|x|$ and some $c_5>0$. Use change 1
in the square $|x|,|t|<R$. The total loss is now $O(1)$.
As before only horizontal sides with bounded $x$ can cost
anything. At such slopes the old gap satisfies
$$
          u_i(x,t)-q\cdot\xi+u_i^*(\xi)
             \ \ge\ \frac{(s-Y/a_i)^2 a_i}{2}
                         - C_6 |s-Y/a_i|-C_6,\quad s=t+m_i x .
$$
This follows from (3) by testing $c_i^*$ at $Y/a_i$ and using
the Lipschitz bound in (7). Hence the losing heights are in
bounded windows about $\pm a_i R$. The strip width is constant
and the decrement bounded, proving the loss estimate.

On a fixed compact rectangle of positive area in either open
domain, coercivity gives a lower bound $c_7 R-O(1)$ at all
exterior slopes, uniformly in the rectangle. The bounded
decrement does not affect divergence of this bound to infinity.
This contradicts (2).

## Cancellation at the critical coefficient

If $\gamma>1$, (8) immediately confines $W$ to a bounded strip.
We prove the same for $\gamma=1$. Write $d=m_C-m_D\ne0$.
Under this equality $a_C m_C d=1$ by (7). At a sample put
$$
                      e_i=Y-a_i(t+m_i x) .
$$
These errors are bounded by (7). Their two conditional means
sum to zero. The first component of (1), with $\gamma=1$,
then says
$$
         d\,\overline e_C+\overline\eta_C+\overline\eta_D=0.      \tag{9}
$$

Integrate on $r<t\le s$, for arbitrary $r<s$. On side $i$
one may replace the integration region by the material band
$a_i r<Y\le a_i s$, at a cost $O(1)$ for any uniformly bounded
integrand. This follows from (7), since the symmetric difference
lies in fixed-width bands about the two endpoints. Thus each
$\eta_i$ contributes $\lambda H_i(s-r)+O(1)$. For $e_i$, use
the conjugate in coordinates $(\eta,Y)$, of area Jacobian one.
Almost everywhere
$$
 e_i=-a_i\,\partial_Y
      \left[u_i^*(m_iY+\eta,Y)-Y^2/(2a_i)\right].
$$
On the whole strip the bracket equals
$-E_i(Y/a_i)+O(1)$. In fact (3) reduces this to $c_i^*$.
Completing the square in its supremum, the gain over testing
at $Y/a_i$ is at most $\operatorname{Lip}(E_i)^2/(2a_i)$.
Integrate first in $Y$ using local absolute continuity, then
over the full open $\eta$ interval. This gives
$$
          \int_{\{r<t\le s\}}\overline e_i\,d\mu
                   =\lambda(E_i(s)-E_i(r))+O(1).
$$
It follows from (9), including reversed intervals by negation,
that
$$
       d(E_C(s)-E_C(r))=-(H_C+H_D)(s-r)+O(1).                  \tag{10}
$$
Substitute $s=t+m_C x$, $r=t+m_D x$ in (8). The center terms
cancel, leaving
$$
                      C+D-w=(L_C+L_D)|x|/2+O(1).
$$
Thus $W$ is contained in a fixed strip in this case as well.

## A displacement at large scale

It remains to contradict (2) when (7) holds and $W$ is in a
fixed strip. Take smooth compactly supported functions $v,f$
and a small fixed real number $\epsilon\ne0$. For change 2 use
$$
       V(t)=\epsilon R\,v(t/R),\qquad
       F(t)=\epsilon R^2 f(t/R).
$$
Take the infimum in (2) over an entire fixed strip with $W$
in its interior. Put $Y=R y$, $X=m_i R y+\eta$, and divide
the roofs by $R^2$. As $R\to\infty$, the change in the roof
in these units tends to
$$
 \begin{split}
 B_i(y)={}&\min_{\sigma\in\mathbb R}
        \left[\frac{a_i\sigma^2}{2}-\sigma y
         +\epsilon(f_i(\sigma)-m_i y v(\sigma))
         +\epsilon^2 v(\sigma)^2/4\right]+\frac{y^2}{2a_i},\\
          & f_C=f,\qquad f_D=-f .
 \end{split}                                                     \tag{11}
$$
Indeed set $t=R\sigma$. On bounded $y,\sigma$ ranges, (3) and
(7) give uniform convergence, including for the old conjugate,
by the completed square estimate above. Both $x$ and $\eta$ are
bounded in this calculation. The term $xV(t)$ on the second
side tends to zero after division. Quadratic growth in $\sigma$
makes the minimization local uniformly on bounded $y$ ranges.
For $|y|$ sufficiently large the change is exactly zero. The
old minimizing slope of almost every material sample has
$|x|\le K$ and $t=Y/a_i+O(1)$ by (7), and is unchanged there.
Every shifted slope has $|\sigma|$ bounded, and can improve
neither that old minimum nor the limiting one for large $|y|$,
by the quadratic bound for the old conjugate and at most linear
growth in $|y|$ of the new terms. The cutoff can be independent
of $R\ge1$ and $|\epsilon|\le1$. We may enlarge the chosen
strip to contain $[-K,K]$ in its interior.

Divide (2) by $R^3$ using $dX\,dY=R\,d\eta\,dy$ and pass to
the limit to get $\sum_i L_i\int B_i(y)\,dy\le0$. Now expand
(11) at $\epsilon=0$, writing $y=a_i s$. Uniformly on the
bounded range needed,
$$
 \begin{aligned}
 B_i(a_i s)
   ={}&\epsilon(f_i(s)-m_i a_i s v(s))\\
      &+\epsilon^2\left(\frac{v(s)^2}{4}
           -\frac{(f_i'(s)-m_i a_i s v'(s))^2}{2a_i}\right)
               +O(|\epsilon|^3).
 \end{aligned}
$$
For example the minimizing $\sigma$ equals
$s-\epsilon(f_i'(s)-m_i a_i s v'(s))/a_i+O(\epsilon^2)$
by its derivative equation, with the second derivative bounded
below by $a_i/2$ for small $\epsilon$ on this range.

Choose nonzero $v$ of integral zero and take the compactly
supported primitive with $f'(s)=m_C a_C s v'(s)$, possible
by integration by parts. Both squares vanish by (7). Since
$a_i L_i=\lambda>0$, the sum of the two integrals has zero
linear coefficient and quadratic coefficient
$\lambda\int v^2/2>0$. This contradicts (2), finishing the proof.

The result allows arbitrary growth of the **unused** slope set
and does not require any one of the finite-scale traces to
follow a single graph. It does require finite limiting convex
supports and a bound on the transverse spread of the support
of their common area measure. The argument with two tails does
not exclude a measure escaping in only one direction.

## A free end when all used slopes stay in a strip

**Corollary.** If $W$ lies in a strip and the local family is
[saturated](SLAB_BYPASS.md#filling-allowed-neighborhoods), then
$\mu=0$. Even without saturation, if $W$ is in a strip and
bounded at one end, then $\mu=0$.

Assume otherwise. Use $|x|\le K$ for the strip, enlarging $K$
if necessary. If the area support is compact, both conjugate
domains are bounded. Indeed an unbounded open convex domain
contains triangles with arbitrarily large area by using a
fixed interior disk, whereas here the total mass is finite.
Thus both supports have at most linear growth. A large circle
lies in $\Omega$ and the [bypass theorem](SLAB_BYPASS.md)
excludes the area in it.

By the theorem above we may suppose that the area support is
unbounded above in $t$ and bounded below. The material interval
argument through (3) still applies, with the following changes.
Each height interval is $(b_i,\infty)$ with $b_i$ finite.
Indeed an infinite negative tail would have infinite area
mapped to arbitrarily negative $t$. Each positive width $L_i(Y)$
is concave and nondecreasing, with $|X|\le C_0(1+|Y|)$ throughout
the two domains. No constant width is claimed.

It follows that $W$ is bounded below. This is immediate if
boundedness at one end is assumed, since it contains the positive
area tail. In the saturated case, for $|x|\le K+2$ and $t$
sufficiently negative, both supports are bounded above by
$O(1+|t|)$. In fact the conjugates are bounded below by
$-u_i(0,0)$, and use $Y>b_i$ and the bound on $X$ in the
conjugation. Thus $C+D<w$ uniformly on horizontal segments
across the widened strip there, with room for a small closed
neighborhood. Any point of $W$ there would put the whole
segment in $W$, by convergence and local saturation, using
overlapping closed disks if necessary. This is impossible.

Every sufficiently large level $t$ is met by $W$. To see this,
start with a point in $W$ below that level and consider a
closed rectangle surrounding it whose sides and bottom miss
$W$, with top at the level. Along a subsequence there are used
points in the interior. As in the [rim argument](SLAB_LINE.md#the-projected-areas),
each such point is connected to the boundary over the rectangle.
Taking a limit gives the assertion.

For $|x|\le K+1$ and large $t$,
$$
           u_i(x,t)=O(t^2),\qquad
           |X|+|Y|=O(t)\quad ((X,Y)\in\partial u_i(x,t)).        \tag{12}
$$
Indeed a used limiting slope $(x',t+D)$ exists with $|x'|\le K$.
At that slope the width bound and an affine lower bound for
the opposite support give an upper bound $O(t^2)$. With fixed
$D>(2K+1)C_0+1$, compare in the conjugation using the bound
on $X$ and the finite lower bound for $Y$. This proves the
first assertion, including the affine lower estimate. Test
also at $t\pm t/2$ to bound $Y$, and hence $X$ by closure.

Take arbitrarily large $R$ occurring as a level of the area
support. At that level $C+D=w$ somewhere in the strip. Thus
by (12) the excess above $w$ on $|x|\le K+1$ is $O(R)$, and
on at least one side $i$ we have $c_i(R)\ge R^2/5$ for large
$R$. Discard the tests inside the rectangle
$|x|<K+1,\ -R<t<R$. Replace them by just its **top** edge.
On this edge use the true opposite support and on side $i$
subtract the positive excess. Keep old labels on the boundary
and outside. This is legitimate as in (2). For fixed $R$ all
sufficiently late used boundary slopes are on the top and all
bounded limits of unchanged slopes have $t\ge R$, $|x|\le K$.
Use precisely those restrictions when bounding the new roof from
below. The opposite side loses nothing.

Here are explicit orders in the limiting volume comparison.
On any losing fiber the original gap at a top slope is $O(R)$,
so testing also at $R\pm R/2$ bounds $|Y|$ by $C_8R$ using
(12). The integral loss is at most
$$
                    C_9 R^2 L_i(C_8 R) .
$$
On the other hand at all remaining or inserted slopes on side
$i$ we have
$$
             u_i(x,t)-xX-tY\ \ge\
                   c_i(t)-C_{10}t-(K+1)|X|-tY\quad (t\ge R)
$$
by (12). The bound $c_i(R)\ge R^2/5$ propagates to
$c_i(t)\ge Rt/6$ for $t\ge R$ by convexity and the value at
zero. Hence on **every** open material section
$R/40\le Y\le R/20$ the changed roof is at least $R^2/20$
for large $R$, including the top decrement. The old roof is
bounded above by $u_i(0,0)$. This gives gain at least
$c_{11}R^3 L_i(R/40)$. Concavity and nonnegativity imply
$L_i(C_8 R)\le C_{12} L_i(R/40)$ by comparison from a fixed
interior height, with $C_8$ enlarged to one if necessary.
This contradicts the volume comparison.

The result applies also when a sequence of separate angular
pieces is trapped in a strip of bounded **rescaled** width
and the saturation hypothesis comes from the marked component.
It does not follow from trapping only one of the pieces.

## Direct check of the finite gain in (11)

There is a second way to finish the displacement argument after
(11). With the same primitive and $y=a_i s$, subtract the linear
term $\epsilon(f_i(s)-m_i a_i s v(s))$ before minimizing.
For a trial $\sigma$ the difference equals
$$
  \frac{a_i}{2}(\sigma-s)^2+
   \epsilon a_i m_i\int_s^\sigma (r-s)v'(r)\,dr
              +\frac{\epsilon^2}{4}v(\sigma)^2 .
$$
For either order of the endpoints the middle term has absolute
value at most
$|\epsilon m_i|\|v'\|_\infty a_i(\sigma-s)^2/2$.
Take $|\epsilon|$ small enough that this is at most
$a_i(\sigma-s)^2/4$ on both sides. Thus the difference is
nonnegative and its attained minimum is strictly positive when
$v(s)\ne0$. The linear terms cancel exactly under $dy=a_i\,ds$
with weights $L_i$. This proves strict gain for fixed $\epsilon$
in the limiting displacement model without differentiating
a minimizing slope.

[SlabStripLimit.lean](SlabStripLimit.lean) checks the scalar
ordering, counting and critical-coefficient calculations and the
strict gain and cancellation in this second argument. The area
laws and the two limiting operations remain written proofs.
