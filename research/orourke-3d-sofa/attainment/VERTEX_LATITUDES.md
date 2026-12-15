# First variation of a section and angular separation at a fixed vertex

Use the [straight vertex setting](STRAIGHT_VERTEX.md) on an open
interval $I$ with $|s|<1/2$. Take compact inner intervals, enlarging
them slightly inside $I$ as needed. The vertex is zero. Use the
coordinates
$$
 w=\sqrt{1+s^2+t^2},\quad w_0=\sqrt{1+s^2},\quad
 N_s=(s,0,1)/w_0,\quad m=(s,t,1)/w .
$$
Thus $m=\cos v\, N_s+\sin v\,e_Y$ with longitude
$\theta=\arctan s$ and latitude $v=\arctan(t/w_0)$.
Write $C,D$ for the supports of $H,-H$, the convex hull of the
material and its reflection. Each $N_s$ is in $-H$, so $D\ge w_0$.
Use the [common projected area measure](MOVING_SLABS.md) $\mu$ on
the moving slopes. Directions of width at most one are called allowed.

On the reflected side write
$$
 F(X,t)=\max_{(X,Y,z)\in-H}(z+tY),\quad F_0(X)=\sqrt{1-X^2},\quad
 E(X,t)=F(X,t)-F_0(X),\qquad X_0(s)=s/w_0(s).
$$
Use $X$ in the interval traced by $X_0$. Here $E(X,0)=0$, $E\ge0$,
and $E$ is convex in $t$. The upper and reflected faces of a slope
will mean the faces of $H,-H$ respectively, in both cases maximizing
$z+sX+tY$.

**Theorem.** The following hold without an assumption on the ends of
the horizontal normal interval at the vertex.

1. At almost every $X$ there is no positive jump in $F_t(X,t)$ at
   a sufficiently small $t>0$ where $E(X,t)=0$. In particular such a
   section cannot start increasing by a jump after a flat interval.
2. There is one set of slopes of full $\mu$ measure such that for almost
   every $X$, all its slopes $(s,t)$ with $t>0$ sufficiently small and
   with $X$ on the reflected face satisfy the following estimates.
   Write $L=1+|\log t|$. On that entire face
   $$
      |X'-X_0(s)|\le Kt^2L,\qquad 0\le Y'\le Kt^3 L^2.
                                                                  \tag{1}
   $$
   With bars for the two conditional means in material space,
   $$
      |\overline X_D-X_0(s)|\le K t^3 L^3,\qquad
      |\overline P_C-(m-N_s)|\le Kt^3L^3 .                       \tag{2}
   $$
   At **every** allowed direction $(s',t')$ over the inner interval,
   $$
        |s'-s|\le K\big(|t'-t|/t+t L^3\big).                     \tag{3}
   $$
   At the same latitude the bound takes the form
   $$
          |\theta'-\theta|\le Kt L^3 .                            \tag{4}
   $$
   The constants may depend on the intervals. The smallness threshold
   in part 2 can depend on $X$. This is a statement about the
   projected coordinate of the **material**, even if the projected
   measure of slopes is singular.

The first assertion concerns only the start of increase. The second
does not imply that every latitude receives contact area. It permits
separated approaches at different scales.

## Comparisons at a moving plane

For the slopes considered here the two faces are near their selected
points. For the reflected face this follows from the singleton
property on the arc. For the upper face test slopes on the arc on
both sides and use the allowed approach, as in
[the estimate at the vertex](VERTEX_ENERGY.md#the-graph-at-positive-heights).
Thus the strict fixed tests and local identification of the hull with
material apply after restriction. Keep a set of full $\mu$ measure
with unit width, the common mean identities, samples on the
corresponding faces, and both projected faces of dimension at most one.
These are consequences of [paired area](MOVING_SLABS.md). In
particular $\mu$ is nonatomic. We may take the conditional means
to be three-dimensional, since the last coordinate on a face is
affine in the first two. We have
$$
            \overline P_C+\overline P_D=m .                      \tag{5}
$$
Indeed the first two coordinates add to $\nabla w$, and the dot
product with $(s,t,1)$ is $w$.

Put $G=w-w_0$, $d=D-w_0$ and
$\Delta=\overline X_D-X_0(s)$. At any such slope,
$$
 C=G-d,\qquad
 (\overline X_C,\overline Y_C)=
              \nabla G-(\Delta,\overline Y_D).
$$
Take $t>0$ small. All reflected samples have $Y'\ge0$ by comparison
with $N_s$ and the support at $(s,0)$. For $p=s'-s$, $q=t'-t$
we have
$$
 G(s',t')\le G(s,t)+G_s p+G_t q-c t^2p^2+K q^2 .              \tag{6}
$$
In fact $G/t^2=1/(w+w_0)$ has strictly negative second $s$
derivative uniformly at small $t$ since its limit is
$1/(2w_0)$, with second derivative $(2s^2-1)/(2w_0^5)$.
First use this concavity at fixed $t$, then $|G_{st}|\le Kt$
there and $G_{tt}\le1$ for the change of $t$. Absorb the mixed
term by half the strict quadratic gain, decreasing $c$.
At an allowed slope $C(s',t')\le G(s',t')$. Compare with the
upper supporting point in (5) to obtain
$$
               c t^2p^2-\Delta p-\overline Y_D q
                         \le d+K q^2.                           \tag{7}
$$

## No jump at first increase

Consider a projected reflected sample with $t>0$, $Y>0$ and
$E(X,t)=0$. Then
$$
 w_0(s)\le D(s,t)=sX+F_0(X)\le w_0(s).
$$
Consequently $X=X_0(s)$ and $d=0$. The reflected face contains
both this sample and $N_s$, so it is vertical in projection.
In particular $\Delta=0$. At almost every sample in the event,
$\overline Y_D>0$ since all sampled $Y$ are nonnegative and this
one is positive. Formally, the conditional law at a label with
zero mean gives zero probability to $Y>0$.

By (7) the label is a strict local minimum of $t$ on the allowed
set. Indeed for $q\le0$ and $|q|$ sufficiently small the two
nonnegative terms $c t^2p^2+\overline Y_D |q|$ cannot be at most
$K q^2$ unless $p=q=0$. In a second countable space strict local
minima are countable, by choosing a basic neighborhood on which
each is the unique minimum. This contradicts a positive area of
the event, by nonatomicity.

To pass to sections, a positive jump at a first increase supplies
all $Y$ strictly between zero and the right derivative, with
$z+tY=F(X,t)$. Each is a top point over $(X,Y)$ by the section
support. Any supergradient of $F(\cdot,t)$ at $X$ gives a
supporting slope, and any supporting slope of the top graph there
has second coordinate $t$ at regular points. These are material
samples up to a null set, by the
[section argument](STRAIGHT_VERTEX.md#a-section-of-the-reflected-hull).
The jump event is measurable, for example using the first positive
value threshold of the continuous $E$ and right difference
quotients at that threshold. Fubini proves part 1.

## Localizing the reflected excess

Let $h=2^{-n}$, $h\le t\le2h$. The
[section estimate](STRAIGHT_VERTEX.md#a-section-of-the-reflected-hull)
on a slightly larger inner interval gives
$$
              \int E(X,4h)\,dX\le K h^4 .                       \tag{8}
$$
Extend this nonnegative function by zero outside that interval.
Discard the set of $X$ where a centered interval average exceeds
$h^4 n^2$. Its length is $O(n^{-2})$ by the maximal inequality.
Equivalently, cover any compact subset by finitely many such
intervals, select disjoint ones in order of decreasing radius and
triple the selected intervals. Their total enlarged length has
the asserted bound by (8).

Suppose the face of $(s,t)$ on the reflected side projects to an
interval containing a retained $X$. For any first coordinate $Z$
on that face,
$$
        E(Z,4h)\ge E(Z,t)\ge d+c|Z-X_0(s)|^2 .                 \tag{9}
$$
The last inequality follows from $F(Z,t)=D(s,t)-sZ$ and strict
concavity of $F_0$. All these projections stay in the interior
of the enlarged interval, uniformly by the singleton limit.
Let $M$ be the maximum of $E(Z,4h)$ over the projected face.
If $M>0$, at a maximizing $Z$ there is an interval of length
$c_1\sqrt M$ on which $E(\cdot,4h)\ge M/4$. This follows by
interpolating $F$ from $Z$ to a point $2c_1\sqrt M$ away, using
$E\ge0$ there and the bounded second derivative of $F_0$.
There is room since $M\to0$ uniformly. By (9) this whole interval
lies within $K_1\sqrt M$ of the retained $X$. Its centered average
bound gives $M\le K h^4 n^2$, also true at zero.
Since $(4h-t)Y'\le E(Z,4h)$ on the face, we have proved (1) on
this scale, and $0\le d\le K h^4 n^2$.

## A second summable exceptional set

Call a label good on this scale if it is among the full-measure
labels fixed above and its reflected face contains some retained
first coordinate. For any two such labels with $|q|\le h^2 n$,
(7) implies
$$
               c h^2p^2-\Delta p\le K h^4n^2.                  \tag{10}
$$
Partition $[h,2h]$ into at most $2/(hn)$ intervals of length
at most $h^2 n$ for large $n$. In any one interval consider all
good labels with $\Delta>h^3 n^3$. Their $s$ coordinates have
diameter at most $Kh/n$. In (10) take the label with larger
$s$ first, so $p\le0$. This works for any pair, without an
attained rightmost value. The same estimate holds separately
for $\Delta<-h^3 n^3$ by taking the smaller $s$ first.

All first coordinates on the corresponding reflected faces thus
lie in at most two intervals per height bin, of length
$O(h/n+h^2 n)$ each by (1) and the Lipschitz bound for $X_0$.
Discard those intervals too. The total discarded length on this
scale, including the previous step, is
$$
                    O(n^{-2}+h).
$$
This construction can use open enlargements of the same order.
By summability, almost every $X$ survives all sufficiently late
scales. At those scales every full-measure label over $X$ has
$|\Delta|\le h^3 n^3$. This proves the first bound in (2).
The other follows from (1), (5) and
$$
     (\overline P_D-N_s)_z=d-s\Delta-t\overline Y_D.
$$
Insert the bounds in (7) and absorb the terms linear in $p,q$
by the quadratic terms, retaining half the term in $p^2$.
This proves (3).

## Comparing equal latitudes

For the allowed unit normal $m'$ of the same latitude use the
material support test on $\overline P_C+N_{s'}$ and (5).
Since $m\cdot(\overline P_D-N_s)=d/w$, (2) gives
$$
 m'\cdot(m-N_s+N_{s'})\le 1+K(t^4 L^2+t^3 L^3 |\theta'-\theta|).
$$
The left side is exactly
$$
                1+\cos v(1-\cos v)(1-\cos(\theta'-\theta)).
$$
The excess is bounded below by $c t^2 |\theta'-\theta|^2$
on the stated intervals. This proves (4).
