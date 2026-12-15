# A rectangular replacement at a pair of moving contacts

Use the [isolated slab hypotheses](MOVING_SLABS.md#the-local-assumptions)
and a pair of contacts as in [the quadratic limit](QUADRATIC_LIMIT.md).
Work at any base with the expansions (1) there. The same argument
works uniformly over compact sets of bases with uniform expansions,
strict fixed tests at the contacts and a uniform neighborhood for the
isolated slab hypotheses.

Write $N=P+Q$ for the unit normal and take the two unit coordinate
directions $T,U$ of the expansions. For $q=(x,y)$ write $l=xT+yU$.
In this note use the rescaled functions
$$
 \begin{aligned}
 C(q)&=r^{-2}\big[h_H(N+rl)-(N+rl)\cdot P\big],\\
 D(q)&=r^{-2}\big[h_{-H}(N+rl)-(N+rl)\cdot Q\big],\\
 w(q)&=r^{-2}\big[\sqrt{1+r^2|q|^2}-1\big].
 \end{aligned}
$$
Here $H$ is the convex hull of the material. For all sufficiently
small $r>0$, take $0<\epsilon\le 1/1000$ such that on $[-2,2]^2$
$$
 |C-x^2/2|\le\epsilon,\qquad |D-y^2/2|\le\epsilon,\qquad
 |w-(x^2+y^2)/2|\le\epsilon .                                    \tag{1}
$$

**Theorem.** In the square $J=[-1/4,1/4]^2$ the two projected
area measures in the original material units are each at most
$$
                         K r^2\epsilon^{5/4}.                    \tag{2}
$$
The constant is absolute. For instance use horizontal coordinates
in $T,U$ units of $r$, and let $L(X)$ be the length of the set of
second coordinates $Y$ at first coordinate $X$ sampled on the
first side with label in $J$. Then
$$
                   \int L(X)^2\,dX\le K\epsilon^{5/2}.            \tag{3}
$$
On the second side interchange the coordinates. These are
bounds at a fixed scale. They require neither a sign on the
width error nor a direction of turn. The first variation is
not needed once (1) is available.

## Which planes to put on the boundary

Delete the moving tests with labels inside the open unit square
$(-1,1)^2$. Keep all other tests. Insert the whole boundary of
the square. On the two vertical sides $x=\pm1$ take the pair of
constants
$$
                 \min(C,w-D),\qquad D,
$$
and on the horizontal sides $y=\pm1$ use
$$
                 C,\qquad\min(D,w-C).
$$
Both pairs can be imposed at the corners. They coincide with
the true supports at every allowed slope. Rescaling back, each
sum permits the full unit width. The connected boundary includes
all the old boundary labels. Use the [disk replacement](MOVING_SLABS.md#the-disk-replacement)
with this square in place of a disk, preserving the free angle
and the sign. Every point of the original trace over the closed
square can use the entire boundary, giving a compact connected
graph over the source. This retains the marks and has a uniform
strict planar margin at the changes. The planes converge to
those of the original system as $r\to0$.

Both limiting faces are singletons by the expansions. Every old
loss occurs near one of the two contacts by compactness. The
[material component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
keeps all surviving old points and any attached additions below in
one component of the new mask. All fixed tests are strict in the
two boxes used for those additions. In measuring areas at slopes
of the small square we can use the regular graphs of the two
hulls, as in the [area identification](QUADRATIC_LIMIT.md#area-and-first-moments-in-the-limit).
They are material there. In particular at almost every projected
sample there is a unique supporting slope.

## The loss on four sides

Write points in the first box as
$$
                     P+r(XT+YU)+r^2 zN.
$$
The old upper bound at any slope is $z+xX+yY\le C(x,y)$, also
for unused slopes by the definition of the support. A loss at
$x=\pm1$ entails
$$
                   z+xX+yY\ge x^2/2-3\epsilon
$$
by (1). Compare at $x\pm\sqrt\epsilon$ with the same $y$,
and at $y\pm1$ with the same $x$. The results are
$$
                   |X-x|\le 5\sqrt\epsilon,\quad |Y|\le4\epsilon.
                                                                    \tag{4}
$$
At fixed $X,Y$ the thickness lost to **all** the first-side
planes is at most $3\epsilon$. Indeed the violation below
the true support is at most this much at each plane, and the
top of the same old vertical section satisfies all true support
bounds. Thus the loss for both vertical sides is at most
$480 r^4\epsilon^{5/2}$. The reflected computation for the
horizontal sides is identical. In particular the total is at
most $960 r^4\epsilon^{5/2}$.

## What a section of surviving samples gains

Use first-side projected samples with slopes $q\in J$. By the
same comparisons as (4), using increments of length $1/4$
for the first coordinate, we have
$$
       |X|\le 1/4+1/8+8\epsilon,\qquad |Y|\le4\epsilon.
$$
In fact $|X|\le 1/4+2\sqrt\epsilon<1/3$ by using increments
$2\sqrt\epsilon$ and the *equality* at the sample. Also $z\le0$
by the base support. Thus on either vertical side the reduced
upper bound still has gap at least $1/10$ at the sample.

At fixed $X$ denote the set of sampled second coordinates by
$E_X$, with infimum $b$ and supremum $a$ on a nonempty fiber.
For any two such samples $Y\le Y'$ write $z,z'$ for the two
top heights and let $(x',y')\in J$ be the slope of the latter.
It follows that
$$
 z+y'Y\le z'+y'Y',\qquad z'+Y'\le C(x,1)-xX
$$
for **every** $|x|\le1$. Hence the gap at $Y$ for the plane at
$(x,1)$ is at least $3(Y'-Y)/4$. Use a supremum and repeat the
argument with reversed signs on the lower horizontal side.
All four sides therefore allow the sample to increase its $z$
coordinate by
$$
                       d(Y)=\tfrac34\min(a-Y,Y-b).              \tag{5}
$$
Indeed $a-b\le8\epsilon$, so the vertical sides have room.

This also respects all remaining moving planes. For a true
support sharing the upper chart, its gap at the initial point
is convex as a function of the slope. It vanishes at the
sample label. Along the ray from that label to a retained slope
outside the square it is at least its boundary value upon
exiting the square, hence at least $d(Y)$. A moving half-space
with outward normal having nonpositive $N$ component can only
improve during the increase. This argument applies to either
physical side of any retained slab. Opposite bounds of newly
inserted slabs are strict in the first box, by the unit limiting
separation. All fixed tests have slack there.

Every open added segment is outside the old material by the
support at the sample. The bases survive the changes. These
additions and their closure can be used with the connected
surviving component. To avoid any issue with selecting measurable
fibers one may use compact subsets of the projected sample set
on which the top height is continuous. The extreme fiber
coordinates of each such compact set are measurable by compactness,
and taking increasing compact subsets recovers the projected area
up to a null set by regularity and Lusin's theorem.

For length $L$ on a fiber, the part at distance less than $s$
from either extremity has length at most $2s$. Thus integrating
(5) gives at least $3L^2/16$ even for disconnected fibers.
Maximality now gives
$$
      \frac3{16} r^4 \int L(X)^2\,dX \le 960 r^4\epsilon^{5/2}.
$$
This proves (3), and Cauchy–Schwarz proves (2) since the range
of $X$ has length less than one. Reflection proves the second
estimate.

The [Lean file](RectangleCut.lean) checks the two loss localizations,
the gap on the vertical sides, the one-sided section comparison
and the propagation of the gap outside the square. The volume
comparison and its hypotheses are written arguments. In particular
(2) still permits measure at arbitrarily small positive distances
from the limiting arc.
