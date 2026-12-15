# Finding support excess near a set of positive length

Work on the shortened patch with (1) of
[the measurable speed argument](MEASURABLE_SPEEDS.md).
Take a compact set $G$ of positive length with (7) there.
In particular $\Phi\ge\lambda h^3$ when
$\operatorname{dist}(x,G)\le 2h$ at small positive heights.
Parameters have room in the larger chart on both sides.
We use $|\cdot|$ for length on the base.

**Lemma.** Fix $0<\beta<1$. There are constants
$\gamma_0,\zeta>0$ such that for every sufficiently short
closed interval $J$ of length $L$ with $|G\cap J|\ge\beta L$,
some $x\in J$ and $h$ satisfy
$$
        \frac{\gamma_0 L}{1+|\log L|}\le h\le L,\qquad
                       \max(X,Y)\ge\zeta h^3 .                   \tag{1}
$$
This is an estimate for support excess, even when the point
obtained happens to be allowed. We only use the cubic lower
bound for $\Phi$ close to $G$.

## Outward sloping sides

Fix $0<\zeta<\lambda/4$ and $0<\sigma<1/4$. Set
$$
       \rho=\frac{\gamma L}{1+|\log L|},\qquad
       d(x)=\rho+\tfrac12\operatorname{dist}(x,G).
$$
We will take $\gamma>0$ small and $\gamma_0=\sigma\gamma$.
Suppose (1) fails. Then both excesses are less than
$\zeta h^3$ throughout $J$ at $\sigma\rho\le h\le L$.
In particular the graph of $d$ over $J$ is strictly allowed,
since $\rho\le d\le \rho+L/2$ there.

Let $G_0$ be the part of $G\cap J$ at distance at least
$4\rho$ from the ends of $J$. Take any $a<b$ in $G_0$.
Draw the two straight sides
$$
                        x=a-h,\qquad x=b+h
$$
from height zero until they meet the graph of $d$. Each
meets it exactly once at a height in $[\rho,2\rho]$ by
the Lipschitz bound. Keep the portion of this graph between
the two meetings and impose both true old support planes on it.
On each side, for both support planes, impose the excess
$\zeta h^3$ over the corresponding curve support. Keep the
true planes on the sides as well, equivalently taking the
minimum of the two bounds. At a meeting the true planes are
unchanged. The new pairs have total width at most one since
$\operatorname{dist}(x,G)\le h$ on the sides. They can only
cut old material at $0<h<\sigma\rho$.

Remove all old moving tests in the relative open region
in $h\ge0$ bounded by these sides and the upper graph, including
the open diagonal segment. This is legitimate since $h<0$
is forbidden. Explicitly the region has $a-h<x<b+h$,
$h<d(x)$, with $x$ between the two upper meeting abscissas.
Use the connected network of the three new pieces as in
[the open strip comparison](OPEN_BOTTOM.md#removing-the-diagonal).
For each affected source pose take all its normals with the
old sign and free angle. Since $L\to0$ all changes are local.
Every omitted plane is close to a new one, all added planes
are close to old diagonal supports and all used boundary
normals are included. The strict planar gate and the
[material component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
apply. We will compare the resulting losses and gains for
arbitrary choices of the two endpoints in $G_0$.

## A scale on each material curve

Take the infimum over a fixed compact normal chart containing
the patch in its interior, with enough room for all the tests
below. Define
$$
 k_P(\tau)=\min\left(\rho,\,
       \inf_{h'\ge\rho}
       \sqrt{\frac{X(t',s')+(t'-\tau)^2}{h'}}\right).            \tag{2}
$$
For $k_Q$ use $Y$ and $s'-\tau$. Include every direction in
this range in the chart, irrespective of allowedness. The
infima are attained by compactness and the functions are
$1/\sqrt\rho$-Lipschitz, as is each term under the infimum.
The scale can be zero. We work on $J$ and use material
coordinates $(\tau,B,D)$ of (9) of
[the local geometry](MEASURABLE_SPEEDS.md#containing-balls-and-distant-tests).

Here is an estimate covering both the losses and the existence
of positive scales. For $v\in G_0$ consider $0<h<\sigma\rho$
and $|x-v|\le h$. Suppose an old upper point $z$ has excess
$m\cdot(z-P(t))\ge\zeta h^3$ at this normal. Then
$$
 \begin{aligned}
 c h^2\le B&\le C k_P(\tau)^2,&
 0\le D&\le C h B,\\
 |\tau-v|&\le C h\le C' k_P(\tau),&
                    \tau&\in J .                               \tag{3}
 \end{aligned}
$$
The [material estimates](MEASURABLE_SPEEDS.md#material-estimates)
already give $B\ge c h^2$, $0\le D\le C hB$,
$|\tau-t|\le C\sqrt{hB}$ and $B=O(h)$.
Test the same point at $(t,t-\rho)$. Its abscissa is in $J$ and
the actual excess bound there is $\zeta\rho^3$ by assumption.
After division by the $N(t)$ components of the two normals,
(3) of the local geometry gives
$$
             c(\rho-h) B_1\le C\zeta\rho^3,\qquad
                 B_1=-U(t)\cdot(z-P(t)) .
$$
Since $B\le(1+Ch)B_1$, we have $B\le C\rho^2$ and
$|\tau-t|=O(\rho^{3/2})$. This in particular proves $\tau\in J$.

If $k_P(\tau)<\rho$, take a minimizing test in (2).
It has $|t'-\tau|\le\sqrt{h'}\rho=o(h')$ uniformly as
$\rho\to0$. Also $|t-\tau|=o(h')$ and
$h'-h\ge(1-\sigma)h'$. In the frame at $\tau$ divide
the two normals by their $N(\tau)$ components. Their $-U(\tau)$
coefficients differ by at least $c h'$, the new one larger.
Indeed first replace their first parameters by $\tau$ keeping
the heights unchanged, use (3) of the local geometry and
then restore the parameters at cost $o(h')$ by Lipschitz
continuity. Take the chart for the infimum slightly inside
the chart for this estimate. The old positive excess gives
a nonnegative pairing with $z-P(\tau)$ by the curve maximum.
At the new test (2) of the local geometry bounds this pairing
above by $C(X(t',s')+(t'-\tau)^2)$. Subtracting gives
$$
                c h' B\le C h' k_P(\tau)^2 ,
$$
since the displacement has no $T(\tau)$ component.
This proves (3). The reflected result follows with $k_Q$.

For a large fixed constant $A$, set
$$
 \begin{aligned}
 F(\tau)&=k_P(\tau)^5+k_Q(\tau)^5,\\
 E(v)&=\sum_{i=P,Q}
        \int_{\{\tau\in J:\ |\tau-v|\le A k_i(\tau)\}}
                                     k_i(\tau)^5\,d\tau .
 \end{aligned}                                                   \tag{4}
$$
The whole volume lost at the side from $v$ is at most $C E(v)$.
Indeed a lost point satisfies (3) in one of the charts, so
the transverse and depth ranges have lengths $O(k_i^2)$
and $O(k_i^3)$ at a given $\tau$. This bounds the union over
all heights of that side. Also, for **every** $v\in G_0$,
$$
          m(v)=\max_{\substack{i=P,Q,\ \tau\in J\\
                            |\tau-v|\le A k_i(\tau)}} k_i(\tau)>0 .
                                                                    \tag{5}
$$
Take a forbidden point on the vertical over $v$ at arbitrarily
small height. Since $\Phi\ge\lambda h^3$, one actual support
has excess at least $\zeta h^3$, and (3) gives (5). This
function is upper semicontinuous by compactness of the
maximization and the closed constraint.

## The gain between the sides

On the $P$ side take $a<\tau<b$, $k=k_P(\tau)>0$, with
$\min(\tau-a,b-\tau)>A k$. Use all points with
$$
          \epsilon k^2\le B\le2\epsilon k^2,\qquad
     \epsilon^2 k^3\le d_*=-D\le 2\epsilon^2 k^3 .              \tag{6}
$$
They lie beyond the old diagonal support. Distant and fixed
tests hold by the wedge estimate. To verify the other tests
use (10) of [the material estimates](MEASURABLE_SPEEDS.md#material-estimates)
with $d_*$ as the added height and $q=t'-\tau$.

* For true tests with $h'\ge\rho$, absorb $CB|q|$ into
  $c_5q^2/2+C'B^2$. By (2),
  $X+q^2\ge h' k^2$. The remaining terms are bounded by
  $C(Bh'+B^2+d_*)\le C'\epsilon h'k^2$, which suffices
  for a small fixed $\epsilon$.
* For true tests with $0\le h'<\rho$ still present we have
  $x'\le a-h'$ or $x'\ge b+h'$. Hence $|q|\ge A k+h'/2$.
  Even with zero excess failure would require
  $|q|\le C(\sqrt{h'B}+B+\sqrt{d_*})$, impossible at
  small $\rho$.
* The same distance bound holds on both sloping sides
  for their **whole** heights. The assigned excesses there
  are nonnegative, so the same argument applies.

The reflected chart has $q=s'-\tau$ and the same lower bound
on $|q|$. This is the reason for making the sides diverge.
The two physical boxes are disjoint and both coordinate maps
are bi-Lipschitz. Thus the gain per unit parameter on each
side is at least $c k_i^5$ outside the endpoint regions of
(4). The full comparison, adding those regions to the
right-hand side, gives
$$
                    \int_a^b F\le C(E(a)+E(b))
                         \qquad (a,b\in G_0,\ a<b).              \tag{7}
$$
All constants in (2)–(7) are independent of $\gamma,L$ for
$\rho\le L/4$ sufficiently small.

## Trimming by measure on a level

For $M=2^{-j}\rho$, $j=0,1,\ldots$, consider
$$
                  S=\{v\in G_0:M/2<m(v)\le M\}.
$$
We claim $|S|\le C M(1+|\log\rho|)$. For $v\in S$,
$E(v)\le 4A M^6$. Thus any two members as endpoints
enclose an interval of integral of $F$ at most $C_0 M^6$.
Start with such endpoints enclosing all but at most $2M$
of the measure of $S$, unless $|S|\le2M$ already.

Given an interval with endpoints in $S$, set aside from each
end a portion of $S$ of measure $(D_0+2A+2)M$, with a large
fixed $D_0$. If there is insufficient measure for two such
portions, stop. These portions can be taken in order by
continuity of cumulative length. In each take a subset of
measure $D_0 M$ at distance at least $A M$ from the corresponding
old end, leaving at least $A M$ of the portion toward the
middle. The two subsets have distance at least $A M$ from
both old ends. The integral of $E$ over either subset is at
most
$$
                        2A M\int_{\rm old} F
$$
by Fubini, since all contributing $k_i$ are at most $M$
and the integration stays in the old interval. Select a point
of $S$ in each subset at or below this average per unit
measure. By (7) the new integral is at most half the old
one for $D_0$ large enough. At most $2(D_0+2A+2)M$ of
measure has been discarded.

If the current interval contains a point $v\in S$ at distance
at least $(A+1)M$ from its ends, then some $k_i>M/2$ within
$AM$ of $v$ by (5). On a subinterval of length
$\sqrt\rho M/4$ there we have $k_i\ge M/4$ by the Lipschitz
bound in (2). The integral is therefore at least
$c\sqrt\rho M^6$. After $C_1(1+|\log\rho|)$ halvings this
is impossible. The possible remaining measure is at most
$2(A+1)M$, or the stopping bound above. This proves the
claim. Notice that the number of steps is independent of
how small $M/\rho$ is.

Sum over $j$ and use (5). Including the original end margins
gives
$$
                  \beta L\le 8\rho+C\rho(1+|\log\rho|).
$$
For each fixed sufficiently small $\gamma$ this fails as
$L\downarrow0$, since
$\rho(1+|\log\rho|)/L\to\gamma$. This proves (1).
