# One free end of a straight vertex arc suffices

Use the [endpoint cut hypotheses](ENDPOINT_CUT.md), including their
angular condition (1), at **one** end only. We use the angular
condition in the form
$$
   (s,t)\in W,\quad s>0\quad\Longrightarrow\quad t\le-\eta s
$$
near zero. Here $W$ consists of the actual used slopes of the
isolated moving slab. No condition on the other end of the horizontal
normal interval is imposed.

**Theorem.** There is no separated approach in this setting.

The basic [cut](ENDPOINT_CUT.md) recovers the upper support
estimate at some abscissa at each small tilt. We improve that
estimate by a fixed fraction. To do so we use the
[area near the endpoint](ENDPOINT_AREA.md) on a smaller scale
than the top of the cut. It matters here that an inserted test
is only needed at heights that occur among the removed labels.

## The last used direction at a given height

Use $d$ as in the area argument, shrinking it if needed for
uniform gate freedom as in the basic cut. For each sufficiently
small $h>0$ consider
$$
              S_h=\{s\in[-d,0]:(s,h)\in W\}.
$$
If nonempty put $p=\max S_h$. Write $E(s,t)=D(s,t)-w_0(s)$.
This quantity is nonnegative over the arc and nondecreasing in
$t\ge0$ by convexity and the horizontal contacts.

We will show that $S_h$ is nonempty and
$$
                        E(p,h)\ge c h^2                         \tag{1}
$$
for some fixed $c>0$ at all sufficiently small $h$.

Suppose to the contrary that along $h\downarrow0$ we have either
empty sets throughout or nonempty sets with $E(p,h)=o(h^2)$.
In the empty case set $p=-d$. In both cases
$$
                          |p|\ge a_1 h                          \tag{2}
$$
for a fixed $a_1>0$ after discarding finitely many terms.
Indeed the only issue is a subsequence with $p=o(h)$ in the
nonempty case. Use (3) of the area theorem at scale $u=\delta h$
with $\delta>0$ small and fixed. At one of the good labels
$(s,t)$ obtained there we have
$$
 |s|\le K u,\quad 0<t\le u,\qquad A\ge\alpha u/4,\qquad
 |A'-\chi(s)|\le 2u
$$
in the notation of that proof. By the mean equations
$\chi(s)-A'\ge\alpha u/5$ eventually. The lower section
inequality (5) there gives $B'\ge c_0 u$ with $c_0>0$ fixed.
Testing that same reflected mean at $(p,h)$ gives
$$
 \begin{aligned}
 E(p,h)&\ge w_0(s)-w_0(p)+(p-s)A'+(h-t)B'\\
       &\ge -\tfrac12(p-s)^2-2u|p-s|+c_0 u(h-u).
 \end{aligned}
$$
This is a fixed positive multiple of $h^2$ for $\delta$ small
enough and $p=o(h)$, a contradiction. This proves (2).

## Replacing the labels

Remove the moving tests in the open rectangle
$(p,d)\times(0,h)$. By the angular condition and the choice of
$p$, its only used boundary slopes are on its left and bottom.
Keep the bottom. Over the compact set of times
$$
 \mathcal T=\{t\in[0,h]:\text{some }(s,t)\in W,\ p\le s\le0\}
$$
insert at $(p,t)$ the upper and reflected constants
$$
                   \widehat C=\min(C,w-D),\qquad D.             \tag{3}
$$
No upper constant at a used label is reduced. All the new
pairs permit unit width.

Here $\mathcal T$ can be disconnected. For a source rotation
over the closed rectangle replace its normal by $(p,t)$,
keeping its free angle and the chosen sign. At a source
rotation over the bottom use the entire segment from $(p,0)$
to its own slope at the original angle. At other rotations
outside the rectangle use the identity. These fibers are
connected and their graph is compact. At the left edge the
old normal is unchanged, at the bottom the segment includes
both limits, and there are no other used boundary slopes to
check. Thus the new trace is compact and connected. The
uniform strict planar gate, the marks and the other label are
protected as in the [basic cut](ENDPOINT_CUT.md#cutting-at-an-interior-horizontal-slope).
Although the rotation changes need not tend uniformly to zero,
the families of moving half-spaces converge to the old family.
The bottom is retained and all changes are at vanishing
distance from it, including the plane constants by continuity.
The [material component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
therefore applies.

## Cost of the replacement

In the empty case $p=-d$ and the
[estimate for the fixed side](ENDPOINT_CUT.md#loss-on-the-new-side)
gives loss $O_d(h^5)$. The estimate does not use any forbidden
height assumption, just the fixed side, the interior opposite
support bound and the estimate on the upper sector.

In the nonempty case let $\epsilon=E(p,h)/h^2\to0$. If an old
point of the upper hull violates (3) at $t\in\mathcal T$, then
$t<h$, and comparison with the actual used slope $(p,h)$ gives
$$
      (h-t)Y < w(p,h)-D(p,h)-w(p,t)+D(p,t)\le h(h-t).
$$
Moreover
$$
     z+pX+tY>w(p,t)-D(p,t)\ge-\epsilon h^2,
     \qquad z+pX\le0,\quad z\le0,\quad z-(a/2)X\le0 .
$$
For a lower bound on $Y$ one can use the sharper
$E(p,t)\le(t/h)E(p,h)$ by convexity. Thus for $t>0$
$$
       -\epsilon h<Y\le h,\qquad
       -C_1 h^2\le X\le C_1 h^2/|p|,\qquad -C_1h^2\le z\le0 .
                                                                    \tag{4}
$$
There is no violation at zero. To get the lower bound on $X$
use $p+a/2\ge a/4$ and the last bracketing inequality.
For the depth bound use the lower bound on $X$.

If $|p|/h\to\infty$, (4) already bounds the entire loss by
$o(h^4)$. Otherwise pass to a subsequence with $|p|\le C_2 h$.
We have uniformly for $t\in\mathcal T$
$$
                    0\le C(p,t)-\widehat C(p,t)=o(h^2).         \tag{5}
$$
Indeed if positive, take a maximizing point in (4) and an
actual label $(s,t)$ with $s\in[p,0]$. Then
$$
 \begin{aligned}
 C(p,t)&\le w(s,t)-w_0(s)+(p-s)X\\
       &\le w(p,t)-w_0(p)+O(h^3).
 \end{aligned}
$$
Here the difference of the two increments of $w$ is $O(h^4)$,
by rationalizing their numerators, and $(p-s)X\le O(h^3)$.
Use $0\le E(p,t)\le\epsilon h^2$ to get (5). At fixed $X,Y$
the thickness lost to all the inserted upper planes is at most
the supremum in (5), since the top of the old section satisfies
every true support inequality. By (2) and (4) the base area
is $O(h^2)$, so this loss too is $o(h^4)$. The inserted
reflected inequalities never remove old material.

## Gain in the open rectangle

Choose a fixed small $\delta>0$, this time with
$K\delta<a_1/4$, $\delta<1/4$. Use the set of regular upper
samples in (3) of the [area theorem](ENDPOINT_AREA.md) at
scale $\delta h$. They have projected area at least $c_3 h^2$,
lie in a square of side $O(h)$ and have
$$
    X,Y\ge c_4 h,\qquad p/4\le s\le0,\qquad c_4 h\le t<h/4      \tag{6}
$$
with fixed positive constants. Their planes are removed.
The heights of these samples are at least $-C_3 h^2$ by the
support equality and $C\ge0$.

A subset of area at least $c_3 h^2/2$ has neighbors from the
original set at distance at least $c_5 h$ to the left on its
horizontal line, and both above and below on its vertical line.
Indeed on every fiber remove the portions at horizontal distance
less than $2c_5 h$ from the left extremity, or vertical distance
less than $2c_5 h$ from either extremity as appropriate. Fubini
bounds the discarded area by $C_4 c_5 h^2$. One may start with
a compact subset with almost all the area by inner regularity,
so the extreme coordinates of the nonempty fibers are measurable.
Choose $c_5>0$ sufficiently small.

At any such sample every retained moving plane with
positive vertical component, expressed as $(u,v,1)$, has vertical
gap at least $c_6 h^2$. To see the estimate, let the neighbor
on the left have coordinates $(X',Y,z')$ and first slope $s'$.
At any test with $u\le p$, comparison of the two points using
the neighbor's support gives
$$
   C(u,v)-(z+uX+vY)
      \ge z'+uX'-(z+uX)
      \ge (s'-u)(X-X')\ge 3|p|c_5 h/4.                         \tag{7}
$$
Similarly the neighbor above gives gap at least
$3h c_5 h/4$ when $v\ge h$ and the neighbor below gives gap at
least $c_4 c_5 h^2$ when $v\le0$. These cases cover all retained
slopes in a fixed neighborhood of zero.

At the inserted tests with $u=p$ and $|p|=O(h)$, use (7) and
(5). If $|p|/h\to\infty$, use $X\ge c_4h$, $Y=O(h)$, $z\le0$,
and $\widehat C\ge-O(h^2)$ instead, both in the empty and
nonempty cases. In each case the new tests have at least
$c_7 h^2$ gap for some $c_7>0$.

The fixed tests are strict at $P$. Planes with nonpositive $z$
component cannot worsen. For **all** retained moving planes with
positive $z$ component we can use (7) and its vertical versions,
since the true support function is defined at every finite chart
slope. The only cases left by these inequalities have $p<u$ and
$0<v<h$.

For the remaining case $u\ge d$ and $0<v<h$ there is a
uniform strict margin in **unit normal** coordinates at $P$
for all small $h$. Otherwise by compactness a limiting
support at $P$ would have $m_X>0$ and $m_Y=0$, forbidden by
the endpoint hypothesis. This works also if $u\to+\infty$.
Every retained slope with $p<u<d$ and $0<v<h$ would be in
the removed open rectangle and so cannot occur. The chart
is centered within the chosen cap, which can be ensured by
choosing $d$ small. This completes the check also for distant
planes.

We can therefore raise each of these samples along a segment of
length $c_8 h^2$ for a fixed $c_8>0$. The open segments are
outside the old body by their original upper supports. They
attach to surviving samples in the retained component by
the [material argument](MOVING_SLABS.md#local-changes-preserve-the-material-component).
Their volume is at least $c_9 h^4$, contradicting the loss
estimate. This proves (1) and the asserted nonemptiness.

## From strict improvement to an allowed interval

By the [interior estimate](STRAIGHT_VERTEX.md) and (1),
$p=p(h)\to0$. At the actual slope $(p,h)$ we have
$$
                   C(p,h)\le(1/2-c)h^2 .
$$
Decrease $c$ if necessary so $0<c<1/2$. Fix a horizontal parameter
$s_0<0$ very close to zero with $s_0>-d$. Choose $L>1$
sufficiently close to one and $s_0$ sufficiently close to zero that
$$
       L(1/2-c)<1/(2w_0(s_0)),\qquad (s_0+d)/d>1/L .
$$
For any small $r>0$ use $h=Lr$. Interpolation with $(-d,0)$
gives $C(s_0,\lambda h)\le\lambda C(p,h)$ with
$\lambda=(s_0+d)/(p+d)\in[1/L,1]$ for small $r$.
Interpolating again with $(s_0,0)$ yields
$$
                      C(s_0,r)\le L(1/2-c)r^2 .
$$
Since $D(s_0,r)=w_0(s_0)+O_{s_0}(r^{8/3})$, all sufficiently
small positive tilts at $s_0$ are strictly allowed. This
vertical interval meets the approaching continua, a contradiction.

The argument does not treat a limiting arc cut off by other
active walls or unrestricted exterior directions at the endpoint.
