# Comparing the height scales at the two outer points

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md) and
$\kappa_1\kappa_2\ne0$. No direction at a threshold is assumed.
In each row let $1-f_i(q,l)$ be the free outer graph, with
$l=Y_i-Y_{0i}$. For $\epsilon=\pm1$ put
$$
 g_{i,\epsilon}(l)=f_i(0,\epsilon l),\qquad
 p_{i,\epsilon}(l)=\sqrt{g'_{i,\epsilon,+}(l)}\quad(l>0),\qquad
 L_{i,\epsilon}(P)=\sup\{l>0:p_{i,\epsilon}(l)\le P\}.
$$
The definitions are on small fixed intervals. For $P>0$ sufficiently
small the suprema are positive, inside the intervals and tend to
zero with $P$. Indeed $g$ is convex and positive off zero, and
its right derivative tends to zero there by freeness. Write
$$
 L_i(P)=\max_\epsilon L_{i,\epsilon}(P),\qquad
 \epsilon_*=-\operatorname{sign}(\kappa_1\kappa_2).
$$

For either choice of first row use the chart and $\Lambda_\sigma$
of [the signed change of graph](OUTER_FLUX.md), using the
[proper reversal](END_CORRECTION.md#statement) before computing
these data in the other order. The product of the two line
coefficients keeps its sign. Let $j$ be the other row.

**Theorem.** There are fixed constants $C,K>0$ such that for
both rows and all small $P>0$,
$$
                  L_{i,\epsilon_*}(P)\le C P L_j(KP^2).         \tag{1}
$$
If both $\Lambda_\sigma$ are nonzero in this order, (1) holds for
**both** height signs. Furthermore, in each order in which one
$\Lambda_\sigma$ is zero, the following conclusions hold.

* Exactly one is zero. Its slope sign is
  $\sigma=\operatorname{sign}\kappa_2$ in that order.
* For the other sign there is a selected top maximizer with
  $\epsilon_*(x_m-u)\ge0$, where $u=\alpha_2+\kappa_2$.

In particular, for each small $P$, a row realizing the largest of
the four heights must have the specified alignment, and the height
sign realizing that maximum is $-\epsilon_*$. These conclusions
still allow very different rates of growth on the two sides of
each graph.

## An estimate with one height sign

We give the proof for row one. In this proof set
$$
 \omega_j(s)=s+\max\{|Y_j-Y_{0j}|: b\in B,\ 1-X_j\le s^2\}.
$$
In the [opposite support estimate](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support)
and the [cubic costs of two joins](PARTIAL_PLANES.md#a-cut-at-each-end-with-a-cubic-cost),
one can use just this function. Indeed the only projected loss
used to bound the starting derivative of the low profile is on
the second outer graph. All remaining estimates use only that
$\omega_j(s)\ge s$, that it is nondecreasing and that it tends
to zero. The same replacement therefore works in the
[signed comparison](OUTER_FLUX.md).

Take a gap
$$
               \Phi_1(\sigma s)\le\gamma_1 s^2/4
                        \quad(r\le s\le B_0 T),\qquad
               r/T\to0,\quad T\to0.
$$
Fix $0<a<b<B_0$ and $c_0>0$. On a small fixed outer box take
differentiability points with
$$
                 aT\le\sigma t\le bT,\qquad
                 \epsilon d\ge c_0 t^2.                         \tag{2}
$$
Here $(t,d)=\nabla f_1$. Set $R=T r\omega_j(C_*r)$ for a fixed
sufficiently large $C_*$. The area of (2) is at most $C R$
if $\Lambda_\sigma\ne0$, by the signed comparison.

Call the height change favorable for $(\sigma,\epsilon)$ if
$$
        \epsilon(x_m-u)<0\qquad
        \text{for every selected top maximizer }m.               \tag{3}
$$
In this case there is the following stronger estimate. In a
rectangle of horizontal length $w_q$ and vertical length $w_l$,
the area of (2) is at most
$$
               C R^{3/2}\big(\sqrt{w_l/T}+\sqrt{w_q}/T\big).      \tag{4}
$$
In particular it is $o(R)$ on the fixed box. If the threshold
is missing the same estimate holds, since no upper height
obstruction is then possible.

To prove it, first make the two cuts as above. On the enlarged
target band only $D$ is needed and the first row is full on
$B$. Interpolate the first row and its wall position towards
the centered completion, keeping the entire second row fixed.
Use weight one near the target band when
$\epsilon d\ge c_0 a^2 T^2/2$, zero for $\epsilon d\le0$ and
outside a slightly larger band, and a continuous cutoff in
between. Here $d$ refers to the post-cut data. There is room
to use $\sigma v/T$ for the band cutoff since $t=v+O(T^2)$.
There are no losses from the first row by
[the interpolation inequality](SIGNED_CUTS.md#setting-the-two-levels).
Nor can an upper height test fail at a point of $B$ which
needed it. A putative failure must limit to the threshold
and a selected top witness, since the change is $O(T^2)$.
At fixed $v,a_{\rm row}$, where $a_{\rm row}$ is the original
third row coefficient, the derivative of top minus gate
height in $c$ tends to $u-x_m$. The change in $c$ is a
nonpositive multiple of $d$. Thus (3) gives strict improvement
for every nonzero change on such a sequence. Use the new
height extrema of $B$. The joins and all marks remain fixed.

Consequently in the first box the final function $g$ satisfies
$g\le f_1$ and $\int(f_1-g)\le C R^3$. This uses precisely
[the attachment and loss comparison](PARTIAL_PLANES.md#separation-of-the-slopes).
Where both functions are differentiable, at a point of (2)
their horizontal derivatives differ by at least $cT$ or their
vertical derivatives differ by at least $c T^2$. Indeed every
final plane of sufficiently close horizontal slope comes from
inside the enlarged band, because centering changes this slope
by $O(T^3)$. Its vertical slope multiplied by $\epsilon$ is
at most $c_0 a^2 T^2/2$, by the cutoff. Now apply the
[one-dimensional estimate](PARTIAL_PLANES.md#passing-from-volume-back-to-area)
on each line of the rectangle, with $h=T$ horizontally and
$h=T^2$ vertically. Integrate and use Cauchy–Schwarz on the
other coordinate, retaining its length. This gives (4).

If $\Lambda_\sigma=0$ then
$$
               x_m-u=(\kappa_2/\kappa_1)(1-z_m)
$$
at every selected point. The right factor $1-z_m$ is strictly
positive, since a top point at $z=1$ has $x_m=\alpha_2$ by
the contact line, different from $u$. Hence (3) holds for
$\epsilon=\epsilon_*$.

## Comparing opposite heights at a prescribed slope

There is an elementary bound for the second row,
$$
                 \omega_j(s)\le C(L_j(P)+s/P).                  \tag{5}
$$
It holds for all small $s,P>0$ independently. To prove it take
a point in the defining maximum and choose its height sign.
Its $|q_j|$ is at most $Cs$ by the two centered tests at
$\pm s$. Write $l_*$ for the absolute height displacement.
Choose a differentiability height $l$ of the corresponding $g$
between $L_j(P)$ and $2L_j(P)$. Take a realizing plane there.
Its vertical slope with the chosen sign is $D=p(l)^2>P^2$,
and its intercept $A$ is at most $lD$. Its horizontal slope
has magnitude at most $C\sqrt D$. For this last conclusion use
a realizing plane with an inner endpoint as in
[the graph facts](NEGATIVE_TILTS.md). Indeed $D\le C t^2$ and
$A\le C l t^2$ give $D\ge c t^2$. Testing it at the point gives
$$
             D(l_*-l)\le s^2+C s\sqrt D .
$$
When $s<P$ this gives (5) directly, and otherwise boundedness
of the heights suffices.

Call a height sign admissible for this calculation if on each
slope sign either $\Lambda_\sigma\ne0$ or (3) holds.
The sign $\epsilon_*$ is always admissible. Fix such a sign,
put $L=L_{1,\epsilon}(P)$ and reflect the height
coordinate so this is the positive side. Write $D=\epsilon d$.

Take a realizing plane with an inner endpoint at any graph point,
subject to
$$
          0<T=|t|\le C_1 P,\qquad D>0,\qquad A\le C_2 L T^2.    \tag{6}
$$
Take the last crossing $r$ of $\Phi_1(\sigma r)=\gamma_1 r^2/4$
below $T$, $\sigma=\operatorname{sign}t$. It exists, with
$r/T\to0$, by the [support oscillation](OSCILLATING_SUPPORT.md)
and $A=\Phi_1(t)+o(T^2)$. We have
$$
                   r\le C T(L+T\omega_j(C_*r)).                \tag{7}
$$
Indeed, along a sequence with $r/(TL)\to\infty$ one has
$A=o(Tr)$. The [forced rectangle](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
gives area at least $c r^2/T$ on a rectangle with horizontal
length $O(r)$ and vertical length $O(r/T)$. There all active
tilts have the same sign as the original tilt, since the
witness has the opposite height sign. The horizontal slopes
have sign $\sigma$ and size comparable to $T$, and the ratios
of intercept to squared slope tend uniformly to zero.
Apply (2) with a sufficiently small fixed $c_0$, extending
the gap beyond the largest slope as in
[the closing estimate](NO_ISOLATED_PAIR.md#closing-the-estimate).
By the bound $C R$,
$$
            r\le C T^2\omega_j(C_*r).
$$
This proves (7) by contradiction. If (3) holds, (4) gives instead
$$
             c r^2/T\le C (Tr\omega_j(C_*r))^{3/2}\sqrt r/T ,
$$
which is impossible. On that sign we therefore have the sharper
bound $r\le C T L$.

Let $r_*$ be the supremum of the last crossings of all the
planes in (6), taking $C_1,C_2$ large enough for the application
below. The set is nonempty by the short interval construction
below. Put $N=\omega_j(C_*r_*)$. In particular
$0<r_*\le C P(L+P N)$. For a dyadic range $S/2\le T\le S$
in (6), $S\le C_3P$, the area charged to these planes is at most
$$
                    C S^2(L+S N)N.                             \tag{8}
$$
To see this, use each slope sign separately at the supremum
of its occupied slopes. The ratio of the centered support to
$S^2$ there tends uniformly to zero by continuity and the
intercept estimate. By monotonicity the ratio stays small down
to $S/2$, so all occupied slopes on that sign have the same
last crossing $r$. It satisfies $r/S\to0$ and
$r\le C S(L+S N)$ by (7). The gap from $r$ extends a fixed
fraction of $S$ beyond the supremum. This is the
[dyadic supremum argument](OUTER_HEIGHTS.md#the-last-crossing-for-the-planes-we-need).
All constants are uniform, since any contrary sequence of
nonempty ranges admits the same estimates. Apply $C R$ with
$R=S r\omega_j(C_*r)\le S r N$. Under (3) we may instead apply
(4) with $R\le C S^2 L$ on this sign.

## Short intervals of the height variable

Write $p=p_{1,\epsilon}$. Split $(0,L)$ by the dyadic ranges
$S/2<p(l)\le S$, $S=P, P/2,\ldots$. Each range is an interval
up to endpoints. Let $(a',b')$ be one such interval of
positive length $w=b'-a'$. At almost every height in its
middle half, a realizing plane at zero with an inner endpoint
has $D=p(l)^2$ and $|t|\ge c S$. It follows that
$$
       f_1(q,\epsilon l)\ge g_{1,\epsilon}(l)+cS|q|,
                    \qquad |q|\le\eta S w                      \tag{9}
$$
on at least one entire horizontal half interval. Count the
differentiability points satisfying this inequality. The
resulting area is at least $c' S w^2$. Here $\eta>0$ is
fixed and small.

At such points with $q\ne0$, convexity in $q$ gives
$T=|t|\ge c S$ for every active plane. Choose one with an
inner endpoint. Since $A\le T|q|+C l T^2\le C' L T^2$,
we have $|D|\ge c_0 T^2$. Negative $D$ would give
$f_1\le q^2/(4c_0 l)$, impossible by (9) for small $\eta$
since $l\ge w/4$. Testing the same plane at zero at the
upper endpoint $b'$ yields
$$
     c_0(b'-l)T^2\le g_{1,\epsilon}(b')-g_{1,\epsilon}(l)+T|q|
                        \le S^2(b'-l)+\eta S w T .
$$
Thus $T\le C S$, since $b'-l\ge w/4$. This step uses the
increment of the convex function, including when $w\ll L$.

Only a bounded number of ranges in (8) are needed. Hence
$$
             w\le C\sqrt{S(L+S N)N}.
$$
Sum the geometric series in $\sqrt S$ and square to obtain
$$
             L^2\le C P(L+P N)N.
$$
Thus $L\le C' P N$ by considering $L\le P N$ and $L>P N$
separately. Returning to (7) gives $r_*\le C''P^2 N$. Now
apply (5) at the smaller slope $K P^2$ to obtain
$$
 N\le C_4 L_j(K P^2)+C_5 N/K .
$$
All constants preceding this step are independent of $K$.
Fix $K>2C_5$ and absorb. This proves (1) for every admissible
height sign. In particular the weaker estimate with $L_j(P)$
also holds by monotonicity.

If (3) holds on **both** slope signs for a single height sign,
use (4) with $R\le C S^2 L$ on the rectangle of (9), of height
at most $L$ and width at most $C S L$. It gives instead
$$
                  c S w^2\le C S^{5/2}L^2 .
$$
Summing $w\le C S^{3/4} L$ over the same dyadic ranges gives
$L\le C P^{3/4}L$, impossible.

In particular both $\Lambda_\sigma$ cannot vanish. If one
vanishes, (3) for $\epsilon_*$ must fail on the other sign.
Take a maximizing top point on that other sign with
$\epsilon_*(x_m-u)\ge0$. Then
$\operatorname{sign}(\kappa_2)(G(m)-G(k))<0$ by the two
terms $\kappa_1(x_m-u)$ and $\kappa_2(z_m-1)$, since the two
differences cannot both vanish. The sign with zero maximum
must therefore be $\operatorname{sign}\kappa_2$. Finally (1)
cannot hold for any row and sign realizing the largest height,
since that height is positive and $CP<1$. This proves the
last assertion.
