# Changing the material at an endpoint with a single foreign tie

Use the hypotheses, two copies and ordered faces of
[the contact mass theorem](EDGE_MASS.md). In particular $B$ is a
relaxed maximizer, $B'$ is an inclusion-minimal compact connected
subset of full volume, and all the support constants are those of
$B$. Use $Y=Y_j$ and the signed coordinate $U$ there. At a point
of either threshold line measure the transverse coordinate $X$
**into** the tube from the point. Thus $X=X_j$ on the inner
side and $X=1-X_j$ on the outer side, in both cases using
$X=0$ at the chosen point. A form on displacements is identified
with its normal. At a foreign tied gate use the two inward forms
$f,g$, so on the body $f\ge0$ or $g\ge0$ with origin at the point.

**Theorem.** One can still obtain positive comparison mass at a
pair of threshold points
$$
      o=(1,1,z),\qquad b=(0,1,w),\qquad z>w
$$
in the original $(X_j,Y,U)$ coordinates, with all conclusions of
[the contact mass theorem](EDGE_MASS.md), and with the following
additional alternative at $o$. In the reverse order
$Y(o')\le1\le Y(b')$ on the whole faces, when the other order
fails, the alternative holds simultaneously at $b$.

* There are at least two distinct unordered pairs of inward
  forms of foreign ties at the point.
* There is a foreign tie $f,g$ and a third active inward normal
  $n$ such that
  $$
              A f+C g+n=-D X,\qquad A,C,D>0.                   \tag{1}
  $$
  Here $n$ can be taken from an actual locally compulsory wall
  at the point. The partial height at the distinguished switch
  is excluded. A locally compulsory wall holds on the body near
  the point. Its inequality need not hold on the entire body.

For the second alternative one needs to consider only the case of
a single pair of tied forms. Distinct normalized poses can give
the same pair. The normal in (1) need not carry contact mass.
When the threshold intervals overlap, the exclusion in
[the supporting half-space test](PINCHED_GATE.md) forces this
third wall to be conditional on the whole body.

The argument changes the material near a point where translating
a neighborhood in a fixed direction need not work. The change
compresses each section toward a suitable point in the plane
of that section. In particular it gives a continuous image even
where the set of material directions near the endpoint is unknown.

## A section of the compulsory inequalities

Fix an eligible endpoint $a\in B'$ with a point on the opposite
threshold line. At the outer endpoint use the original active
walls. At the inner endpoint in the reverse case use the walls
of the two copies in the contact mass theorem, omitting the
partial height of row $j$ at $p$ **at this endpoint**. Full
row $j$ is always available at $p$. The row $i$ height cannot
be tight here by [the box length](BOX_LOSS.md). In the reverse
case, along the punctured full copy $C_F$ near $p$ the inner
point $a$ fails the height test strictly. In fact
$$
                   x>0,\qquad u=o(x),\qquad v=O(u)
$$
by [the reverse order estimate](ORDERED_EDGES.md#the-reverse-ordering).
Against a fixed old end point $m$ the height excess at $a$ is
$xX_j(m)+o(x)>0$. Every end point has $X_j(m)>0$ by this order.
Thus the omitted height is not an extra limit of compulsory
height walls at the fixed point from these sources.

Suppose there is just one unordered pair $f,g$ of foreign ties.
Let $\mathcal M$ consist of the other compulsory inward normals
at $a$ and $X$ itself. Include unconditional walls and the
active inner walls with strictly failing companion. These are
actual inequalities in a neighborhood of $a$ on $B$, with
possibly different neighborhoods. At a different switch a gate
tied at $a$ can just be counted among the foreign ties.
Additional full transverse bounds at junctions of the copies
are unconditional. Include the marks. Apart from $f,g$ every
limit in $\overline{\mathcal M}$ is an actual such normal,
by compactness and the preceding observation. If using a
restriction of the trace one may include all the original
walls at $a$ through the other rotations, provided the same
observation holds for any additional sources approaching $p$.
In what follows we use the two copies only.

Suppose that $-X$ is a nonnegative combination of the active
normals excluding the omitted height, and there is no (1).
By [the pair exclusion](PAIR_PROJECTION.md) and conic reduction
a representation uses three independent normals. They cannot
all be in $\mathcal M$. Otherwise all their inequalities are
equalities on $B$ near $a$ by $X\ge0$, isolating $a$. Thus,
interchanging the tied forms if necessary, we have
$$
                 -X=\lambda f+\lambda_1 n_1+\lambda_2 n_2,
       \qquad \lambda,\lambda_1,\lambda_2>0,\quad n_i\in\mathcal M.
                                                                    \tag{2}
$$
Indeed a representation using both tied forms already gives
(1) unless the other term is also a tied form, impossible by
independence. We use this argument for a representation by
actual normals, in particular for any pressure certificate.

For displacements $h$ from $a$ put $s(h)=-f(h)$. There is a
constant $K$ with
$$
         |h|\le K s(h),\qquad g(h)\ge0
            \quad(a+h\in B\text{ near }a).                     \tag{3}
$$
In fact $\lambda s=X+\lambda_1 n_1+\lambda_2 n_2$ on these
displacements, with all three terms nonnegative. Independence
bounds the norm by a multiple of $s$. Away from the origin
$f<0$, forcing $g\ge0$.

Consider the compact convex section
$$
       L=\{d:s(d)=1,\ n(d)\ge0 \ (n\in\overline{\mathcal M})\},
                 \qquad G=\max_{d\in L} g(d).
$$
Boundedness follows as for (3). Every limit of $h/s(h)$ for
nonzero material displacements tending to zero belongs to $L$.
For this, take each fixed compulsory wall before passing to
the closure. Such limits exist by connectedness, so $G\ge0$
and $f$ cannot be in $\overline{\mathcal M}$.

**Section lemma.** For every $\eta>0$ there is a $d\in L$ with
$$
                   X(d)>0,\qquad G-g(d)\le\eta X(d).           \tag{4}
$$
If a maximizer has positive $X$, use it. Otherwise let $d_0$
be a maximizer at $X=0$. If $X,f,g$ are dependent, $X,f$ are
independent by $s(d_0)=1$ and we have $g=Gs+\alpha X$.
Here $\alpha<0$ would contradict the pair exclusion, since
$g+G f=\alpha X$. For $\alpha\ge0$ it suffices that $L$
contains a point of positive $X$.

To see that it does, all $n\in\overline{\mathcal M}$ with
$n(d_0)=0$ lie in the plane annihilating $d_0$. Their cone
cannot contain $-X$ by the pair exclusion, since two terms
suffice in a plane. Thus there is a displacement $v$ with
$X(v)=1$ and $n(v)>0$ for all these active normals, as follows.
They include $X$. A positive dependence involving $X$ would
give $-X$ in the cone. One not involving $X$ either contains
an opposite pair, excluded by [the two cubes test](TWO_CUBES.md),
or spans the plane as a cone and again contains $-X$.
Strict separation of the compact convex hull from zero now
gives $v$. Subtract $s(v)d_0$ to preserve the section. For
sufficiently small positive steps the new point is in $L$,
by strictness and compactness. This finishes the dependent case.

In the independent case write each normal active at $d_0$ as
$$
                       n=\alpha X+\gamma(g-Gs).
$$
The preceding strict displacement can be chosen with
$s(v)=0,\ X(v)=1$, giving $\alpha+\gamma g(v)>0$ for all
these normals. If $\gamma<0$ we must have $\alpha\ge0$.
Otherwise $n+(-\gamma)(g+G f)=\alpha X$ gives (1) for
$G>0$ and a prohibited pair for $G=0$. Indeed $n$ could only
be a nonactual compulsory normal if it were $g$, which has
$\gamma=1$ in this case. For $\gamma=0$ we have $\alpha>0$.
Hence if $g(v)\le-\eta$ we can change just $g(v)$ to
$-\eta/2$, retaining strictness. For $\gamma>0$ this increases
the pairing and for $\gamma<0$ it makes it strictly positive.
A sufficiently small step along this new $v$ proves (4).

## The local changes

Work on the copies $C_F,C_P$ used for the contact mass theorem.
Call an endpoint eligible if it belongs to $B'$, lies at height
one on the outer face, or on the inner face in the reverse case
specified in the theorem, and has both an opposite threshold
point and an actual outward certificate from the indicated walls.
Eligibility always requires all these conditions. There are at most
four eligible points by [extremality](WIDE_GATE.md). In the absence
of a foreign tie a certificate is impossible by (2) and the
isolation argument preceding it, using conic reduction and
[the pair exclusion](PAIR_PROJECTION.md). Here and below a
certificate for eligibility can use any actual active normals of
the copies except the omitted height. It need not be supported by
a probability law.

Change the material at **all** eligible points at which neither
alternative of the theorem holds. At each of these points we have
(2)–(4). Fix a tolerance $\tau>0$, take $0<\eta<\tau/8$, and
choose $d$ by (4) separately at each point. Constants are allowed
to depend on this finite list and on $\tau$. Use disjoint small
closed balls about the points, away from both ends and a fixed
closed free disk of positive area as in
[the angular balance argument](EDGE_MASS.md#angular-balance-on-the-full-copy).
Take (3) valid throughout each ball on $B$. Write
$$
             R=\frac{2\theta r}{X(d)},\qquad
             R_s=R\chi(s),
$$
where $\theta\ge0$ is fixed and $r\downarrow0$. A Lipschitz
cutoff $0\le\chi\le1$ is one up to $\delta$ and zero from
$2\delta$ onwards. The small positive $\delta$ will be fixed
before taking $r$ small.

For $a+h\in B'$ in a ball send $a+h$ to $a+\widehat h$ with
$$
        \widehat h=(1-R_s/s)_+h+R_s d\quad (s=s(h)>0),
                  \qquad \widehat 0=R d.                       \tag{5}
$$
Use the identity outside the balls. For $R<\delta$ this is
constant on $s\le R$ in the ball. The resulting map is continuous
on $B'$ by (3), also when $\theta=0$. By taking $2K\delta$
well below the radius of each ball we keep the image of the
moving part strictly inside it. The norm of each displacement
is at most $R(K+|d|)$.

For any compact subset of $B'$ the loss of volume per ball is at
most
$$
       \pi K^2\left(\int_0^R s^2\,ds+
                           \int_R^{2\delta}2R s\,ds\right)
                   \le \tau\theta r+o(r)                       \tag{6}
$$
on decreasing $\delta$ if necessary. Indeed $s$ is a unit
coordinate. Above $R$ the level is preserved and the map in
a level plane is a homothety of ratio $1-R_s/s$ about $s d$.
The starting section has area at most $\pi K^2s^2$ and
$1-(1-R_s/s)^2\le2R/s$. Sections counted in the lower bound
on the new volume cannot overlap one another or the unchanged
material outside the ball. There is no injectivity requirement
on the part discarded from this lower bound.

## Uniform control of old walls

We give estimates before changing the rotations or applying a
smooth field. For unilateral walls use the support constants of
$B$. A gate at a material point is the disjunction of two inward
affine inequalities with these constants, one unit inside the
two supporting planes. Full widths can use both old supporting
planes. Include the outer supporting planes of every gate.
An error here means a deficit in an inward inequality, in unit
normalization. In a comparison of two points the errors of its
two endpoints add.

First consider the ordinary constraints at a changed point $a$.
For an outer point these include all clauses. At an inner point
in the reverse case, set aside just the partial gate of row $j$
on $C_F$ in a sufficiently small open chart about $p$, retaining
its outer supports. The closed complement of this family and
the full tests give compact index sets. The chart can be chosen
as small as necessary after $d$ and before $\delta$.

For all the ordinary constraints a changed material point
passes the old unilateral bounds and at least one branch of
each gate up to an error of $\tau\theta r$. This holds uniformly
for small enough $\delta$ and then all sufficiently small $r$.
Here are the details, which also apply to varying offsets of
nearby gates.

* It suffices to consider a violation along $\delta\to0$ with
  $R<\delta$, passing to limits of the clauses. The original
  points and their images converge to $a$. A strictly satisfied
  limiting inequality suffices. For a one-sided active wall, or
  an active branch whose companion strictly fails in the limit,
  the nearby inequality holds both at $a$ and at $a+h$ for all
  large indices. Its limiting normal $n$ has $n(d)\ge0$.
  Formula (5) uses a convex combination of the two old points
  plus $R_s d$. Thus it costs at most $o(1)R$ in this inequality.
  The same proof applies to the two end marks.
* Otherwise the limiting gate has both inner branches tight at
  $a$. It has forms $f,g$ in some order, since the distinguished
  partial tie is absent from these ordinary constraints. For
  $s\ge R>0$ compare (5) with the old material point at $h$.
  We have
  $$
    f(\widehat h-h)=0,\qquad
    g(\widehat h-h)=R_s(g(d)-g(h/s))
                        \ge -R_s(\eta X(d)+o(1)).               \tag{7}
  $$
  Indeed $\limsup g(h/s)\le G$ by the compact section argument.
  For $s<R$ compare **instead** with an old material point at
  displacement $h_*$ on the level $s=R$ in the ball. Such a
  point exists for small $R$ by connectedness of $B'$. For
  example, truncate $s$ at a small positive constant and extend
  it by this constant off the ball, using (3) at its rim. Its
  image contains an interval starting at zero. Then (7) holds
  with $h_*$ in place of $h$ and $R_s=R$. In both comparisons
  the two displacements differ by $O(R)$. Replacing the forms
  by those of the nearby gate costs only $o(1)R$. Its offsets
  cancel because the **same** nearby gate is tested at the two
  points. At the comparison point one branch holds against all
  of $B$. The error for that branch at the new point is at most
  $(2\eta+o(1))\theta r$.

When $\theta=0$ nothing moves. For $\theta>0$ the preceding
estimates are uniform in $0<R<\delta$ once $\delta$ is small.
They use no smoothness or lower area estimate for the sections
of $B'$.

There is a stronger estimate for the row $j$ transverse test near
$p$. At an outer point the inward form $n_q$ of its outer support
tends to $X$. It satisfies $n_q(d)>X(d)/2$ in a small chart.
The convex combination in (5) respects the old support exactly,
so we gain at least $\chi(s)\theta r$ in this support. At a
changed inner point the inward form of the transverse inner
wall also tends to $X$. In a full test the same gain holds
against the old minimum. In the partial test the inward
transverse bound holds at the center $a$ itself, by full width
at $p$ and the strict failure of height there at nearby
punctured sources proved above. Thus the same gain holds
whenever the old point $a+h$ passed the transverse bound
against $B$. These estimates apply at both ends of a comparison
and add when both ends change. A point in a changed outer ball
is strictly inside the transverse inner bound near $p$.

## The exceptional partial test

Only use the following cut when changing an inner point. In that
case we are in the reverse order with the selected $C_F$. Write
$$
     E=B\cap\{Y=0\},\qquad X_*=\max_{m\in E} X_j(m).
$$
Choose $D$ greater than the bound on the displacement in (5)
divided by $\theta r$ at any point. Choose a Lipschitz function
$0\le\psi\le1$ equal to one on a neighborhood of $X_*$ and
supported in an interval of length $l$ with $2Dl<\tau$.
On $C_F$ in a sufficiently small **closed** chart about $p$
impose, before (5), the joint cuts
$$
 J_q(m)\ \ge\ \min_B J_q+D\theta r\,\psi(X_j(m))
                           \qquad(m\in B'),                    \tag{8}
$$
where $J_q$ increases from the low end. Use a smaller open
chart in the exception to the ordinary constraints. Shrink
both charts within the range of the transverse gain. The
supporting points of $J_q$ for its minimum are separated from
the moving balls for all these sources. For every punctured
source in the closed chart all such minimizers have $X_j$ in
the interior of the plateau of $\psi$. Indeed, as $q\to p$
on this copy,
$$
      J_q=Y-xX_j+o(x),\qquad x>0,                               \tag{9}
$$
up to a constant uniformly on $B$. Comparison with a point
of $E$ at $X_*$ proves the assertion by compactness, using
$Y\ge0$. These choices of chart sizes can all be made before
fixing the cutoffs in (5).

The survivors are compact and connected and keep the free disk.
This is the [variable end cut](END_VARIATION.md#an-end-cut-with-variable-depth)
on a fixed sufficiently small chart. To recall why it applies,
the inward field near $E\cap B'$ can be fixed first. Its
uniform positive axial component there dominates the tilt
error for small charts and the Lipschitz cost of (8) for
small $r$. All possible losses are in this neighborhood on
choosing the chart small and then $r$ small. Flowing along
the fixed short segments of that proof takes $B'$ to a
connected subset of the survivors and keeps each survivor
inside until then. The axial derivative of every $J_q$ is at
least $1/2$. All losses on any one axial line lie within
$2D\theta r$ of its lowest original material height, and
are confined to the projection strip of width $l$. Thus the
loss is at most $\tau\theta r$. The cut is disjoint from all
moving balls.

We state the test needed when rotations and material will
subsequently change by $O(r)$, with any fixed bound. Consider
a sequence of violations of a partial gate of row $j$ on $C_F$
in the small chart. Choose preimages of the violating point
and of both deformed outer extremizers among the survivors,
passing to limits. The special estimates below use the
preimages **before** (5).

* If $q\to p$ and $x/r$ stays bounded, use the full transverse
  test at $p$. This includes $q=p$. The initial transverse
  difference is at most one, with the gains at $p$ just proved
  for (5). Its limit has to be one. The angular contribution
  from $p$ to the original $q$, after division by $r$, tends
  on a subsequence to
  $$
                (\lim x/r)(Y(o')-Y(b'))\le0
  $$
  by the reverse order and $u=o(x),\ v=O(u)$. The primes here
  denote limiting points of the two faces. Replacing the
  arguments of this angular term by their images in (5)
  makes an $o(r)$ difference before division. Use the full
  test at $p$ also for the subsequent first variation.
* Otherwise, passing to a subsequence, either $q\to p$ with
  $x/r\to\infty$ or the limit is a punctured source. If the
  original transverse test held against $B$, use it, with
  its gain at every changed endpoint. If it failed, the
  height test held against $B$. At the preimage $m_r$ of
  the violating height witness this implies
  $$
                   J_q(m_r)\le\min_B J_q+O(r).
  $$
  Indeed the height difference increased by at most $O(r)$
  and now exceeds one. The limit is an old end extremizer
  for the limiting source. In the punctured case it is in
  the plateau specified above. In the case $q\to p$, (9)
  and $r=o(x)$ give $X_j(m_r)\to X_*$ exactly as for the
  true minimizers. This is also the required restriction on
  a height witness at $p$ on this copy. Thus in either case
  $\psi(X_j(m_r))=1$ eventually, and $m_r$ is unchanged in
  (5). The extra margin $D\theta r$ from (8) covers the
  entire height cost of (5) at the tested point.

If no inner point changes, the ordinary estimates apply to
the moving points alone. At unmoved inner points select the
old satisfied branch as usual. For the reverse order use the
same two cases at $p$ to ensure the restriction on the height
witness. In the second case there is then no cost at an inner
point and the minimizing witness is away from the moving balls.
In the other order there is no restriction on the witness.

## A common law with a bound on the changed endpoints

On the compact retained contact data of the two copies define
a continuous nonnegative function $H$ as follows. Give a reward
only for a transverse comparison of row $j$. Multiply a rotation
cutoff supported inside the chart of transverse gains, equal to
one at $p$, by the sum of two material cutoffs at the respective
endpoints. Each is between zero and one, equal to one at the
changed centers of its own side and supported in their open
cores $s<\delta$ inside the moving balls. Take the rotation
support inside the smaller chart if a cut is used. Use the
same formula on both copies and on partial and full transverse
tests, ordering a full test in the sense of $X_j$. The labels
of the tests are retained. Write $H(k)$ also for its weighted
average in a packet $k$.

We claim that for every $C^1$ field $Z$ and every $\theta\ge0$
there is a packet on one copy for which
$$
 F_Z(k)-c_Z+\theta(20\tau-H(k))\ge0,\qquad
 c_Z=\frac1{3V}\int_B\operatorname{div} Z .                     \tag{10}
$$
For $\theta=0$ this was proved in the contact mass argument.
Otherwise failure, by [strict separation](PRESSURE.md#a-local-alternative-for-every-volume-variation)
and a partition of unity on the disjoint union, would give
continuous angular fields $L$ on each copy with
$$
 n\cdot(Z(a_1)-Z(b_1))+((a_1-b_1)\times n)\cdot L-\theta H
                                      < c_Z-20\tau\theta        \tag{11}
$$
at every retained contact $(a_1,b_1,n)$. Here $n$ points to
the outer side. The four-term reduction still works by using
the scalar work minus the reward as the last coordinate.

Cut as necessary, apply (5), then apply
$$
              t\longmapsto t+r(Z(t)-ct),\qquad
                       c=c_Z-5\tau\theta .
$$
Change the rotations by the right exponentials of $rL$ and
join the two images over every intersection by the exponential
of the linearly interpolated fields, using label $P$ there.

For clarity consider a hypothetical sequence of violations.
Select the preimages and limiting contacts as in the
[restricted variation](END_PRESSURE.md#restricting-the-endpoints-while-keeping-the-old-supports).
For ordinary clauses use the branch provided by the old-wall
estimates after (5), and for exceptional tests use the preceding
case split. Before the smooth changes the selected difference,
including the two endpoint errors, is bounded by
$$
                 1+2\tau\theta r-\theta r H_{\rm lim}+o(r),    \tag{12}
$$
where $H_{\rm lim}$ is evaluated at the limiting comparison.
Indeed where a cutoff is positive in the limit, the corresponding
preimages are eventually in the gain region with $\chi=1$.
For a partial transverse comparison in this region use the old
transverse branch whenever it holds. If it fails at an unmoved
inner point use height. At a moved inner point this choice is
covered by (8) or by the full test at $p$. A moved outer witness
has the gain independently of the choice at the inner point
when the transverse branch is used. For a gate outside the
reward region (7) may change the choice of branch, but the
estimate against the old support still holds.

In a violation the limiting difference is one, with a true
outer extremizer of $B$. In fact the selected branch holds
against the old support in the limit, and the limiting witness
achieves the unit difference. A companion weakly fails there
since it fails in the deformed test against its own witness.
Both endpoints of the selected branch are in $B'$, and one can
use an arbitrary original extremizer for the companion. In the
bounded $x/r$ case the full test at $p$ needs no companion.
The uniform smooth expansion uses precisely these limiting
endpoints since (5) moves them by $O(r)$. Adding its coefficient
to (12), the upper limit of the excess divided by $r$ is less
than
$$
                2\tau\theta+c_Z-20\tau\theta-c<0
$$
by (11). At an interpolation the full row $j$ test has the same
reward in both copies. A failure of the row $i$ gate can be
tested by its original full transverse bound at the switch,
with (12) and zero reward. A limiting tight pair with height
weakly failing is retained in both copies, as a full comparison
and as a partial one. In both rows (11) therefore applies by
linearity in the angular field along the interpolation.

The resulting marked trace is connected by the same connected
fibers argument as for the two copies. The material is compact
and connected. Its volume before the smooth change is at least
$V-5\tau\theta r-o(r)$ by (6) and (8). The integral of
$\operatorname{div}Z-3c$ over this material tends to its integral
over $B$. Indeed the new material lies in a shrinking neighborhood
of the compact set $B$ and its volume tends to $V$, so the
symmetric difference tends to zero in measure. The smooth map
is injective on a containing ball for small $r$. Its determinant
therefore gives a further gain of
$15V\tau\theta r+o(r)$. Since $V>1$, this contradicts relaxed
maximality and proves (10).

The functions on the left of (10) form a convex cone in $C(K)$
on the compact packet space, disjoint from the open cone of
strictly negative functions. Separate as in the
[common law proof](FORCES.md#a-common-probability-on-balanced-packets).
The separating functional is nonnegative on our cone and can
be normalized to a probability. Both signs of $Z$ with
$\theta=0$ give the original vector identity, and $Z=0$ gives
$$
                        \int H\,d\lambda\le20\tau               \tag{13}
$$
for the induced law on contacts. Forgetting the copies leaves
ordinary contacts with endpoints in $B'$, so the end estimate
still applies.

The [angular balance argument](EDGE_MASS.md#angular-balance-on-the-full-copy)
now bounds the integral of $z-w$ at $p$ on $C_F$ from below by
a fixed positive number independent of $\tau$. Use the same
free disk and direction throughout. Almost every contributing
pair has both heights one, and almost every pair on its positive
part has actual certificates and foreign ties at both endpoints
by [disintegration](EDGE_MASS.md#from-mass-to-actual-certificates).
At $p$ each changed endpoint contributes one to $H$, and
$z-w\le1$. Taking $20\tau$ smaller than the fixed lower bound
leaves positive mass on pairs with $z>w$ and no changed
endpoint. By extremality there are only finitely many such pairs.
A positive atom among them has the required alternatives. This
proves the theorem.

## Checks

[EdgeClamp.lean](EdgeClamp.lean) checks scalar implications in
(2)–(7), (11)–(12) and the residual mass step. The independent
[exact samples](edge_clamp_check.py) use three polyhedral cones
and a cone with a curved section for which a maximizer in (4)
has zero transverse coordinate. Run `python3 -B edge_clamp_check.py`
in this directory. The script tests 23,328 shifted clauses and
1,374 nondegenerate section triangles. The estimates in the
proof apply to arbitrary compact sections.
