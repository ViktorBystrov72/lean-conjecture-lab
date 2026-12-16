# A common supremum from clear length 16/3

Write $V(M)$ for the volume supremum in the [closed unit corridor](../SOURCES.md#the-question-and-the-corridor),
with compact connected bodies, continuous rigid motions and free
endpoint orientations. Write $V$ for the [exact series](REMOTE_GRID.md)
originally proved to give $V(M)$ for $M\ge6$. In the **relaxed** problem
a compact connected set of legal poses meeting both end conditions
suffices. A connected set here need not contain a path joining the marks.

**Theorem.** Put $D_0=16/3$ and $v_0=481/250=1.924$.

* If $M>\sqrt{41}/2$, every passing body has squared diameter at
  most $33$. For $\sqrt{33}-2\le N\le M$, every body passing at $M$
  passes at $N$. In particular $V(4)\ge V$. Above and including
  $M=\sqrt{33}$ even the classes of passing bodies are constant.
  The [sharp example](REMOTE_DIAMETER.md) attains diameter $\sqrt{33}$
  at every $M\ge\sqrt{33}-2$ with a single body of positive volume.
* At any $M\ge D_0$, a passing body of volume at least $v_0$ has
  diameter **strictly less** than $D_0$. The two assertions hold
  separately for ordinary and relaxed passages.
* Consequently the set of attainable volumes is independent of $M$
  for $M\ge D_0$, separately in either problem. In the relaxed problem
  this set is $[0,V]$. In the ordinary problem it contains $[0,V)$
  and has supremum $V$. The same bodies of volume at least $v_0$
  pass at every such gap. Thus ordinary attainment at any one of
  these gaps is equivalent to ordinary attainment at all of them.

For the last implication, the [double screw](../variational/DOUBLE_SCREW.md#separation-and-the-connected-volume)
already gives $16535597123/8589934592>v_0$ from the cubes alone.
Use the transfer lemma below in both directions on bodies of volume
at least $v_0$. Every smaller nonnegative volume occurs at six by the
[volume interval theorem](../../../ConjectureLab/Orourke/RemoteHomothety.lean)
and transfers down to $\sqrt{33}-2$ or up to any longer gap.
Thus the [section bound](REMOTE_EXPOSURE.md) and the series give
$$
  V(M)=6-\sum_{i\ge0}\frac{8A_{2^i}-A_{2^{i+1}}}{8^{i+1}}
       \ \le\ \frac{219}{100}\qquad(M\ge16/3).
$$
We do not determine the least possible gap for stabilization or settle
ordinary attainment. For $M\ge\sqrt{33}$ the Lean proof below needs no
numerical estimate. The improvement to $16/3$ uses an integer cover.

The earlier [axial exclusions](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/upper/AXIAL_CHORD.md)
gave stabilization from $5.67$ for ordinary volumes. The
[marked chord argument](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/upper/CHORD_YAW.md)
gave the diameter bound at four. Here the crossing of each **tested
point** supplies a family of forbidden balls around a diameter,
including for passages that may use both outer arms at once.
The greatest inclination of a containing slab enters twice.
A small inclination enlarges the balls, while a large one excludes
additional material at the two outer walls. We count the two losses
on disjoint sets.

## From distant turns to a shorter corridor

This direction has no volume threshold. The
[compression argument](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/ORIENTATIONS.md#which-supremum-can-be-larger)
already gave the comparison at the gap four used in the
[companion notebook](../SOURCES.md#the-question-and-the-corridor).

**Compression lemma.** For $0<N\le M$, let $l,h$ be the minimum and
maximum heights at each pose of a passage in $K_M$. If $h-l\le N+2$
at every pose, subtract $b=\max(0,h-N-2)$ from every height.
Then $0\le b\le M-N$ and all new heights are in $[0,N+2]$.
A point with $x<0$ stays below or at one, and a point with $z>1$
stays above or at $N+1$. The displacement is zero at entry and the
whole body ends within the new exit. The map on poses is continuous
by compactness, so it also sends a connected set of poses to a
connected set. Apply the diameter bound proved below to get the
asserted monotonicity.

**Transfer lemma.** Let $M,N>0$. Suppose a nonempty compact body
has a passage through $K_M$ with height span at most $D$
at every pose, with $D<M$ and **$D\le N+2$**. Then the same body
passes through $K_N$ using the same rotations.

Keep $x,z$ fixed and replace every height $y$ by
$$
 y'=y-l+\theta\big(N+2-(h-l)\big),\qquad
 \theta=\max\{0,\min\{1,(l-1)/(M-D)\}\}.
$$
These translations are continuous in the pose. The room
$N+2-(h-l)$ is nonnegative, so $0\le y'\le N+2$.
If $x<0$, then $y\le1$, hence $\theta=0$ and $y'\le1$.
If $z>1$, then $y\ge M+1$, hence $l\ge M+1-D$, $\theta=1$ and
$y'=N+2-(h-y)\ge N+1$. These implications verify both inner gates.
At entry $\theta=0$ and at exit $\theta=1$, with the same bounds
on the respective whole arms. Backtracking is allowed.

Thus **every** passing body at $M>\sqrt{33}$ passes at each
$N\ge\sqrt{33}-2$. This includes all the [finite lower witnesses](REMOTE_GRID.md)
for the exact series. It gives no converse at four. At the endpoint
$M=\sqrt{33}$ the denominator in the transfer formula can vanish.
The [switch argument](#at-the-diameter-endpoint) handles this equality.

For completeness the supremum is finite at each positive gap. Consider
a chord of squared length greater than $(N+2)^2+50$. The absolute
$x$ displacement exceeds the absolute $z$ displacement at entry,
and their order reverses at exit. When equal they must both exceed
five since the height difference is at most $N+2$. By connectedness
there is material at the mean entrance station of the two ends, within
$\sqrt2$ of the midpoint in the entrance square. But the midpoint at
the selected pose has $x<1-5/2$ and $z>5/2$ because of the outer
walls. Our material point would have both $x<0$ and $z>1$. This
is impossible, giving a uniform diameter bound and hence a volume bound.

[RemoteTransfer.lean](RemoteTransfer.lean) and
[RemoteCompression.lean](RemoteCompression.lean) use the physical
rotation matrices and translations. They prove the two pose maps,
the diameter bound and monotonicity, as well as the ordinary and
relaxed conclusions for $M>\sqrt{33}$. For the stronger result,
the theorem `all_volumes` takes the lower bound and the relaxed
large-volume diameter exclusion as inputs.

## At the diameter endpoint

The class equivalence at $M=\sqrt{33}$ has a
[written predecessor](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/upper/SEPARATION.md#the-endpoint-of-the-class-equivalence).
Here is a proof using just the square tube at a possible switch.
It applies to arbitrary compact connected bodies. The ordinary and
relaxed conclusions have separate Lean proofs.

**A closed cover.** Suppose $N\ge M>0$ and the diameter is at most $M$.
At every legal pose at least one of the following holds:
$$
  A:\quad z_p\le1\quad(p\in B),\qquad
  C:\quad x_p\ge0\quad(p\in B).
$$
Indeed a point with $z>1$ would have height at least $M+1$ and $x\ge0$,
whereas a point with $x<0$ would have height at most one. They would
be more than $M$ apart. Keep poses in $A$ fixed, and add $N-M$ to
every height for poses in $C$. These two rules give legal poses at $N$
and preserve the respective marks. At a **switch**, meaning a pose in
$A\cap C$, every intermediate displacement works too.

For a compact connected trace $K$ of poses take the union
$$
 ((K\cap A)\times\{0\})\ \cup\ ((K\cap C)\times\{N-M\})\
 \cup\ ((K\cap A\cap C)\times[0,N-M]).
$$
It is compact and connected. In a separation the two compact pieces
would project onto disjoint closed sets covering $K$, since every fiber
is an interval. Applying the indicated translations is continuous on
this union. This proves the relaxed transfer **including equality**
without a restriction on switch rotations.
[RemoteClosedTransfer.lean](RemoteClosedTransfer.lean) also proves the
ordinary supremum at $M\ge\sqrt{33}$ by the relaxed upper bound and
the lower witnesses from six.

**Rigidity in the square.** For an ordinary passage with diameter
strictly less than $M$ the continuous transfer formula suffices.
The only remaining case for $M\ge\sqrt{33}$ has a diameter pair $p,q$
with $|p-q|^2=M^2=33$. At any switch put $t=y_q-y_p$. Connectedness
gives a material point $r$ at height $(y_p+y_q)/2$. In the unit square
$$
  |p-r|^2,\ |q-r|^2\le t^2/4+2\le41/4<M^2.
$$
The [corner inequality](#a-point-crossing-the-first-corner) below with
both parameters three and squared slab width one gives
$$
  33-17/3\le (4/3)(|p-r|^2+|q-r|^2).
$$
Equality is forced throughout. Thus $t^2=33$, the chord is parallel
to the tube, and $r$ is above the opposite vertex of the square from
the two ends. Keep this **one material point** for all switches.
At any other switch the same argument with the new middle station
forces the chord to be axial. Since $|p-r|^2=|q-r|^2=41/4$, the
original $r$ is again at the mean station and has both transverse
differences from $p$ of absolute value one. The two nonparallel
material vectors $q-p,r-p$ have only eight possible pairs of images.
In particular the rotation is locally constant among switches.

**Returning to paths.** Two poses with the same rotation can be joined
at the target length by [slides](REMOTE_INTERIOR.md#an-interval-and-two-kinds-of-arcs).
Declare two times related if the target poses over the corresponding
rotations can be joined. All legal choices over each rotation are
equivalent by the slides. This relation holds along any interval
entirely in one of the two closed sets, by following the appropriate
translation rule.

Near each time $s$ all switches, if present, have the rotation at $s$.
For a nearby time $t$ use the closed interval between $s$ and $t$.
If there is a switch, take the last one in the direction of $t$.
It is related to $s$ and the remaining interval lies in one closed
set. If there is no switch, the whole interval lies in one closed
set. Each equivalence class is therefore open. Connectedness of time
gives a single class, hence a continuous passage, even with infinitely
many visits to the switching set.

[RemoteSwitchPath.lean](RemoteSwitchPath.lean) proves the path argument
and [RemoteRigidTube.lean](RemoteRigidTube.lean) checks the rigidity,
the transfer of **every** passing body from $M\ge\sqrt{33}$ to
$N\ge\sqrt{33}-2$, and the equivalence of ordinary attainment with
attainment at six. None of these results uses the integer cover.

## A point crossing the first corner

Let $M>0$ and let $P,R,b$ be material points. Use $X,Y,Z$ for world
coordinates. On the compact connected set of poses joining the arms,
the closed sets $X_b\ge0$ and $Y_b\le1$ cover and each has a mark.
At some pose both inequalities hold. If $|P-b|,|R-b|<M$, both ends
have $Y<M+1$ at this pose, hence belong to the full $Z$ slab.
Write $u=P-b$ and $w=R-b$. We have $|u_Z-w_Z|\le1$. After possibly
interchanging the two **coordinate axes** $X,Y$ in the displacements,
$$
 (|u_Y|\le1\ \text{or}\ u_Yw_Y\ge0),\qquad
 (|w_X|\le1\ \text{or}\ u_Xw_X\ge0).                          \tag{1}
$$
Indeed if $X_P\ge0$ and $Y_R\le1$ we interchange axes and get both
unit bounds. Otherwise keep them in place. If $Y_P>1$, then $X_P\ge0$
so $Y_R>1$ as well. Both $Y$ displacements are then positive.
If $X_R<0$, then $Y_R\le1$ so $X_P<0$ as well. Both $X$ displacements
are then negative. This proves (1) without a choice of chord direction.
The order of $P,R$ stays fixed.

## A family of excluded balls

Let $D=|P-R|$, $l,k>0$ with $lk>1$, $N=2lk+l+k$, $\eta=l(k+1)/N$.
Let $H'$ be any upper bound on $(u_Z-w_Z)^2$ at this pose. Then
$$
 \frac{|u|^2}{l}+\frac{|w|^2}{k}+2u\cdot w
 \ \ge\ (1/k-l)+(1/l-k)-\frac{(lk-1)H'}{N}.
$$
In $X$ complete the square $(u_X+lw_X)^2/l$ when $|w_X|\le1$.
A nonnegative product already gives the required negative lower
bound. In $Y$ interchange the roles of the two ends and multipliers.
In $Z$ use
$$
 \frac{u_Z^2}{l}+\frac{w_Z^2}{k}+2u_Zw_Z
 =\frac{(k(l+1)u_Z+l(k+1)w_Z)^2}{lkN}
  -\frac{lk-1}{N}(u_Z-w_Z)^2 .
$$
Adding $D^2=|u-w|^2$ and taking the weighted mean of the two squared
distances gives
$$
 \left|b-((1-\eta)P+\eta R)\right|^2\ge
 \mathcal B(D^2,H'):=\frac{lk-1}{N}
       \left(\frac{(D^2-H')lk}{N}-l-k\right).                    \tag{2}
$$
The pose in (1) can depend on $b$. The distances in (2) are invariant.
At $H'=1$ the formula agrees with the earlier
[chord profile](../../../research/orourke-3d-sofa/attainment/CHORD_PROFILE.md#balls-away-from-the-midpoint)
for two material ends. In its notation use $t=\eta$ and
$\tau=lk(lk-1)/N^2$ as the free parameter. Then
$\eta^2-\tau=l/N$ and $(1-\eta)^2-\tau=k/N$.
Here (2) requires no prior decomposition of the passage into turns.

**A short diameter proof.** Let $M>\sqrt{41}/2$. If some pair has
squared distance greater than $33$, we can choose a pair with
$33<D^2\le(4M^2+25)/2$ by connectedness and continuity of squared
distance from a fixed end. In the entrance square tube there is a
material point $b$ at the mean station of $P,R$. Then
$$
 |P-b|^2,|R-b|^2\le D^2/4+2<M^2,\qquad
 2|P-b|^2+2|R-b|^2-D^2\le8 .
$$
The last inequality follows since the left side is four times the
squared distance to the midpoint. Insert $l=k=3$, $H'=1$ into (1)
and the ensuing weighted inequality. It gives
$D^2-17/3\le4(|P-b|^2+|R-b|^2)/3$, forcing $D^2\le33$.

**A common slab for central stations.** Now assume $M\ge D_0$, a
passing body $B$ of volume at least $v_0$ and a diameter $D\ge D_0$.
Take diameter ends $P,R$. Use entrance coordinates $(s,v)$, with
$s$ the station and $v\in Q=[-1/2,1/2]^2$ the two transverse coordinates.
Write $P=(0,v_P)$ and $R=(S,v_R)$ after ordering the ends and choosing
the station origin. Then
$$
 S\ge s_0=\sqrt{D_0^2-2}>5,\qquad S-D\le s\le D\quad\text{on }B.
$$
Any point $b$ at station $tS$, $0.19\le t\le0.81$, is at distance
strictly less than $D_0$ from **every** material point. Indeed the
station distance is at most $D-0.19S\le\sqrt{33}-0.19s_0<s_0$ and
the transverse distance is at most $\sqrt2$. At its visit to the
corner, the whole body therefore lies in a common unit $Z$ slab.

**A common nearby corner.** At $t=1/2$ use $H'=1$ and
$l=k=\sqrt{(D^2-1)/2}-1$. Then $\eta=1/2$ and the excluded open disk
in the station plane has radius $\sqrt{D^2-1}/2-\sqrt2$.
There is material on this plane by connectedness. Let $V_c$ be a nearest
vertex of $Q$ to the transverse midpoint, with coordinate distances
$x,y\in[0,1/2]$. The farthest corner gives
$$
 1+(1-x-y)^2\ge (1-x)^2+(1-y)^2
 \ge (\sqrt{D^2-1}/2-\sqrt2)^2>1+0.67^2.
$$
In particular
$$
 E:=\|v_P-V_c\|_1+\|v_R-V_c\|_1=2(x+y)<0.66,\qquad
 |v_R-v_P|\le E,\qquad S\ge s_*:=\sqrt{D_0^2-E^2}.               \tag{3}
$$

**One inclination for all the disks.** Let $q$ be the greatest
absolute station component of a unit normal of any closed unit slab
containing $B$. The entrance provides such slabs and the maximum
exists by continuity of width. The two ends give
$qS\le1+E$, so $q<0.32$. At the crossing used in (1) the $Z$ slab
contains the entire body. We can therefore take
$$
 H=\min(1,E+qD_0)^2,\qquad H'=\Delta_Z^2
 \le\min(1,E+qD)^2\le H D^2/D_0^2.
$$
For a closed station bin $[t_0,t_1]\subset[0.19,1/2]$, choose
$t_0\le\eta\le1/2$. If
$$
 r^2+D_0^2\max_{i=0,1}(t_i-\eta)^2<\mathcal B(D_0^2,H),          \tag{4}
$$
every station $tS$ in that bin omits the closed disk of radius $r$
centered at **$v_\eta=(1-\eta)v_P+\eta v_R$**. Indeed the right
side in (2) is at least $D^2/D_0^2$ times that in (4), while the
station offset has square $(t-\eta)^2S^2\le(t-\eta)^2D^2$.
Interchanging $l,k$ gives the reflected bin with center $v_{1-\eta}$.

## Measuring the missing volume

The [integer checker](poses/remote_separation.py) uses the bins
$[i/n,(i+1)/n]\subset[0.19,1/2]$. It proposes rational $l,k$,
then checks positivity, $lk>1$, the range of $\eta$ and (4) explicitly.
It rounds the two radii **strictly** down at $H=0,1$ and interpolates
their **squares** linearly. Thus (4) holds for every $H\in[0,1]$ by
affinity. Failed bins contribute zero. The choice of the two multipliers
does not need to be optimal.

We call the union of all these disks in the entrance tube, including
the reflected bins, the cavity. The shared bin faces have zero volume.
For the wall comparison we require the following extra check in every
retained bin, for all $u\ge0$:
$$
 D_0t_0-r\sqrt{1+u^2}\ \ge\
 F(H)+0.4(t_0-0.34)_+-3u^2/8,\qquad F(H)=0.718+0.055H.          \tag{5}
$$
For a single rational $0<x\le3/4$ per bin we use
$r\sqrt{1+u^2}\le(r^2+x^2)/(2x)+3u^2/8$. The checker verifies the
resulting affine inequality at both endpoints in $H$.

**Area at fixed center.** For a center in $Q$ the disk intersection
area is concave in the squared radius. In polar coordinates about
the center it is the integral of $\min(r^2,\rho(\theta)^2)/2$, where
$\rho$ is the distance to the square boundary along that ray. This
allows interpolation of lower area bounds from $H=0,1$.

**Area at fixed radius.** Use coordinates in $[0,1]^2$ measured
inwards from $V_c$. The area is concave in each center coordinate
separately. For a fixed ordinate, a nonempty horizontal disk slice
with half width $w$ contributes $\min(X,w)+\min(1-X,w)$ at center
abscissa $X$. In particular a corner minimizes the area.

Choose a rational $A$ rounding $(1-\eta)0.66$ upwards. Both centers
of a reflected pair have offsets $X,Y\ge0$ with $X+Y\le A$ by (3).
Let $a,b,c'$ be lower area bounds at $(0,0),(A,0),(A,A)$ respectively.
The other side vertex also has lower bound $b$. With $x=X/A,y=Y/A$,
separate concavity gives
$$
 \begin{aligned}
 \text{area}&\ge a+(b-a)(x+y)+(a-2b+c')xy\\
             &\ge a+g(X+Y),\\
 g&=\frac1A\max\big(0,\min(b-a,(2b+c'-3a)/4)\big).
 \end{aligned}
$$
Use $4xy\le (x+y)^2\le x+y$, and the corner minimum when the slope
would be negative. The code rounds $g$ down. To obtain $a,b,c'$, split
at the center into four rectangles. For a rectangle of side lengths
$U,V'$ integrate $\min(V',\sqrt{r^2-z^2})$ up to $\min(U,r)$.
Chords of this concave height lie below it. The mesh is nonuniform
with integer abscissas, and every sampled height is rounded down.

The offsets of the two centers sum to $E$ in the two coordinates
combined. Thus the two slices together have area at least $2a+gE$.
Summing these bounds with factor $D_0/n$ at the two values of $H$
gives constant terms at least $2.1902$ and $2.0474$, and coefficients
of $E$ at least $0.448$ at both ends. Interpolate as above, and use
the actual bin width $S/n$ to obtain the cavity volume bound
$$
            W=\frac{s_*}{D_0}\big(2.1902-0.1428H+0.448 E\big).
                                                                       \tag{6}
$$

## The two outer walls at a marked pose

Let $w$ be the transported unit station vector and $H_{\rm top}$
the maximum height in a pose. We claim that at some pose the entire
body lies in a unit $Z$ slab and $w_X=w_Y>0$.

First consider any pose in the full $Z$ slab with
$H_{\rm top}=M+1$. It has $|w_Y|>|w_X|$. Indeed, if the minimum height is
above one, both the $X$ and $Z$ widths are at most one and
$|w_X|,|w_Z|\le q<0.32$. Otherwise there is a height difference of
at least $M$. If $|w_Y|\le |w_X|$, we have $|w_Y|\le1/\sqrt2$
and the difference is at most
$$
 \sqrt{33}|w_Y|+\sqrt2\sqrt{1-w_Y^2}\le\sqrt{33/2}+1<M .
$$
Here the station and transverse differences are at most $\sqrt{33}$
and $\sqrt2$, and the displayed expression is increasing up to $1/\sqrt2$.

A negative diagonal $w_X=-w_Y$ is impossible in the full $Z$ slab.
On a station line oriented with $X$ increasing and $Y$ decreasing,
the two alternatives $X\ge0$ and $Y\le1$ both select terminal
intervals within the outer bounds $X\le1$, $Y\ge0$. Their union
has length at most $\sqrt2/\sqrt{1-q^2}<v_0$, a contradiction
after integrating over $Q$.

On the connected set of poses consider the continuous function
$$
     f=\max\{H_{\rm top}-(M+1),\, |w_Y|-w_X\}.
$$
The closed sets $\{f\le0,\ \max_B Z\le1\}$ and $\{f\ge0\}$ cover,
since $f<0$ forces the full $Z$ slab. Each contains its respective
end mark. At a common pose $f=0$, the first term is strictly negative
by the height test. Thus $w_X=|w_Y|$, and the negative diagonal has
been excluded. This proves the claim in both models of passage.
Reflect the $Z$ coordinate within its slab if necessary and write
at that mark
$$
         w=(\kappa/\sqrt2,\kappa/\sqrt2,p),\qquad
         0\le p\le q,\qquad\kappa=\sqrt{1-p^2}.
$$
Use the [marked coordinates](REMOTE_LAYERS.md#the-two-end-intervals-and-any-containing-slab),
writing $c=\sqrt2$. For orthogonal unit vectors $h,\nu$ in the transverse
plane and some constants $T_0,d,b$,
$$
 \begin{aligned}
 T&=\kappa s-p\nu\cdot v+T_0,\quad a=d+h\cdot v,\\
 F_-&=T+a=cY,\qquad F_+=a-T=c(1-X),\\
 |\nu\cdot v+pT-b|&\le\kappa/2.                                  \tag{7}
 \end{aligned}
$$
Use the symmetries of $Q$ to arrange $h_1\ge h_2\ge0$. Set
$L=h_1+h_2$, $j=h_1-h_2$, so $0\le j\le1$ and $L=\sqrt{2-j^2}$.
Since either arm alone would limit the volume to $c/\kappa<v_0$,
connectedness gives material in their common corner, where $a\le c$.
In particular $2d\le2c+L$. The outer inequalities at $P,R$ give
$$
  \kappa S\le 2d+h\cdot(v_P+v_R)+p\nu\cdot(v_R-v_P).             \tag{8}
$$
This implies $2d>L$ since $\kappa s_*>2L+pE$. The whole region
between the outer walls over $Q$ therefore has volume $2d/\kappa$.

When $E\le1/4$ we also use $V_c=(1/2,1/2)$ in these coordinates.
Indeed any other corner gives
$h\cdot(v_P+v_R)\le h_1-(1-E)h_2$ by (3). Then (8) would imply
$$
 \kappa s_*\le 2c+2h_1+Eh_2+pE
 \le 2c+\sqrt{4+E^2}+pE ,
$$
excluded even at $E=1/4,p=0.32$. Thus in this case
$|\nu\cdot v_\eta|\le j/2+E$ and likewise for $v_{1-\eta}$.

## Keeping the wall losses disjoint from the cavity

For a disk of center $v_\eta$ in a left bin put $\delta=v-v_\eta$.
For a reflected disk use its reflected center. For each sign in (7)
and any $\lambda\ge0$,
$$
 F_\pm\ \ge\ \kappa s_*t_0-0.53E
             -r\sqrt{1+(p+\lambda)^2}+\lambda|\nu\cdot\delta| .
$$
For the nearer wall compare with its value at $P$ on the left
or $R$ on the right. The shift in the center costs at most
$\sqrt{1+p^2}\eta E\le0.53E$. For the farther wall the cost is at
most $1.06(1-\eta)E$ but the station fraction improves by
$1-t_1-t_0\ge1/2-\eta$, and $\kappa S\ge1.06E$.
The remaining displacement costs at most
$|h\cdot\delta|+p|\nu\cdot\delta|$. Add and subtract
$\lambda|\nu\cdot\delta|$ and use Cauchy–Schwarz.

Now $0\le D_0-\kappa s_*\le0.4$. Using (5) with $u=p+\lambda$,
we can pay the part of $(D_0-\kappa s_*)t_0$ above fraction $0.34$
with the positive term in (5). Define
$$
 \begin{aligned}
 D_* &= F(H)-3p^2/8-0.34(D_0-\kappa s_*)-0.53E,\\
 G_\pm(v)&=(\nu\pm p h)\cdot v,\qquad
 \alpha=E+j/2+p(L/2+3/4).
 \end{aligned}
$$
Taking $\lambda=0$ gives $F_\pm\ge D_*>0$ on the cavity. If
$E\le1/4$ then
$|\nu\cdot\delta|\ge |G_\pm(v)|-pL/2-j/2-E$.
Maximizing the quadratic in $\lambda\ge0$ gives, on the same cavity,
$$
     F_\pm\ge D_*+\tfrac23\big(|G_\pm(v)|-\alpha\big)_+^2.       \tag{9}
$$

In particular the entire cavity is between the two outer walls.
By (6) the trial volume now forces $2d\ge\kappa(v_0+W)$.
For a wall depth $f=F_\pm$, the volume element is $df\,dv/\kappa$.
We can count violations of slab tests at each end up to $D_*$.
For $E\le1/4$ we also count them where $|G_\pm|\ge u$, up to
the depth in (9) with $u\le0.72$ in place of $|G_\pm|$.
The two ends are disjoint since the sum of their permitted depths
is below $2d-L\le2a$. The explicit comparisons use $D_*\le0.773$,
$W\ge2.0474s_*/D_0$ and $E\le0.66$ for the base layers,
$E\le1/4$ for the deeper ones. Faces at equality have zero volume.

## Slab losses in a pair of layers

We need two elementary area estimates on $Q$. Write $T_G(x)$ for
the area where a linear form $G$ exceeds $x$ and $g>0$ for the
Euclidean norm of its coefficient vector. Negative tails have the
same areas by symmetry. Boundary lines have measure zero.

**A bound independent of direction.** For $c_0=207/250$,
$$
             T_G(x)\ge\min\{1,c_0(1/2-x/g)_+\}.                \tag{10}
$$
Normalize $g=1$ and let $a\ge b\ge0$ be the absolute coefficients,
$U=a+b$. Then $1\le U\le\sqrt2$ and $c_0(1+U)\le2$.
For $b>0$ and $(a-b)/2\le x\le1/2$ the corner triangle has area
$(U-2x)^2/(8ab)$. With $t=1-2x$,
$$
         (U-1+t)^2\ge4(U-1)t\ge4c_0 abt
$$
because $2ab=U^2-1$. On $[0,(a-b)/2]$ the area is linear, so the
two endpoint tests suffice. The axial case $b=0$ follows directly.
For $x\ge1/2$ the bound is zero. The same trapezoid density is
nonincreasing from the center outwards, giving
$T_G(-z)\ge1/2+z/U$ for $0\le z\le U/2$. This linear function
dominates $c_0(1/2+z)$ at both ends. For larger $z$ the area is one.

In a pair of tests $|G_i(v)-b_i|\le A$ use only the larger tail
at each end, with threshold $A-|b_i|$. Suppose
$g_i\le g_{\max}$, $(g_1+g_2)/2\ge g_{\min}$ and
$|b_1|+|b_2|\ge 2s$. The sum of the two failure areas is at least
$$
 \min\{1,\ c_0(g_{\min}-2A+2s)_+/g_{\max}\}.                    \tag{11}
$$
If one lower bound in (10) is one this is immediate. Otherwise
bound both denominators by $g_{\max}$ and sum positive parts.

At depth $f$ the two marked slab tests from (7) have forms
$G_\pm$ with offsets $b\mp p(d-f)$ and $A=\kappa/2$.
They give the first row below. For the second row take a slab with
maximal inclination $q$. With $\mu=\sqrt{1-q^2}$, $\gamma=q/\kappa$,
that slab has test $|qs+\mu n\cdot v-b'|\le1/2$ for a unit $n$.
Substitute (7). At the two ends the forms have coefficients
$\mu n+\gamma p\nu\pm\gamma h$ and the offsets have a common
constant plus or minus $\gamma(d-f)$. The triangle inequality bounds
their norms above and the norm of their mean below.

| Source of (11) | $g_{\min}$ | $g_{\max}$ | $2A$ | $s$ |
| --- | --- | --- | --- | --- |
| Marked slab | $\sqrt{1+p^2}$ | $\sqrt{1+p^2}$ | $\kappa$ | $p(d-f)$ |
| Most inclined slab | $\mu-\gamma p$ | $1+\gamma\sqrt{1+p^2}$ | $1$ | $\gamma(d-f)$ |

**A bound using the marked direction.** Each marked form has
coefficient sum in absolute value at least $\ell=L-pj>0$.
Indeed for $\nu=(-h_2,h_1)$ this follows by taking the signed
sum with signs $(-,+)$, and negating $\nu$ only exchanges the two
norms. Write
$$
 P(x)=\tfrac12\big(1-2\max(0,x)/\ell\big)_+^2,\qquad
 J(s)=P(A-s)+P(A+s),\qquad A=\kappa/2 .
$$
For $x\ge0$, shrink the positive half square toward a maximizing
vertex by factor $(1-2x/\ell)_+$. This gives $T_{G_\pm}(x)\ge P(x)$.
For $x<0$ use the positive half itself.
On $[0,A]$, $J$ is nondecreasing and convex by the even convex
sum of the two squared positive parts on $[-A,A]$.

If the absolute offset is $s\le A$, both tails give failure area
at least $J(s)$. Otherwise one tail gives at least $1/2\ge J(0)$,
using $2\kappa>\sqrt2$. Thus for any $0\le b_0\le p(d-f)$ the two
failure areas sum to at least
$$
                 \min\{1/2+2P(A),\,2J(b_0)\}.                  \tag{12}
$$
If both offsets have magnitude at most $A$, use convexity and
their average magnitude at least $p(d-f)$. If either is larger,
the first entry of the minimum suffices.

At each base depth take the **maximum** of (12) and the two
instances of (11). In a deeper layer labelled by $u$, count
only marked violations with $|G_\pm|\ge u$ on their own side.
An offset of magnitude at most $A-u$ gives both tails, with sum
at least $2P(A)$. A larger magnitude gives one tail of area at least
$P(u)$. The combined bound for these layers is therefore
$$
                          2\min\{2P(A),P(u)\}.                  \tag{13}
$$

## Integer cover and reproduction

Let $\mathcal L$ be the integrated lower bound on the sum of
failure areas with respect to wall depth. The disjointness in
(9) and the volume element in (7) give
$$
 |B|\le (2d-\mathcal L)/\kappa-W
      \le(2\sqrt2+L-\mathcal L)/\kappa-W.                       \tag{14}
$$
One can also improve the input bound $d\ge\kappa(v_0+W)/2$ by
adding $\mathcal L/2$ and repeat the computation once.

The function `cap` checks a closed box of $(E,p,q,j)$ in
$[0,0.66]\times[0,0.32]^2\times[0,1]$. It intersects the pitch
ranges with $p\le q$ and skips impossible boxes using $qs_*\le1+E$
or $2d\le2\sqrt2+L$. All lengths, areas and slopes are represented
at scale $3\,000\,000$ unless a product scale is retained. Square
roots are rounded by integer square roots, adding one unit for
upper bounds. Divisions use floors for lower bounds and ceilings
for upper bounds. More explicitly,

* Compute $s_*,\kappa,W,d$ from below, using the upper endpoint
  of $H$ in (6). In (5) and the depth use its lower endpoint.
  Replace $D_*$ by the common rounded-down depth for the box. Form
  the $m$ base layers with integer endpoints at the floors of
  the equal subdivisions of this depth.
* At the right edge of a base layer use a lower bound for $d-f$.
  In (11) decrease the numerator and increase the denominator.
  In (12) first decrease $b_0$ using the lower pitch and the lower
  $d-f$. Only then increase $A$ and decrease $\ell$ in each tail.
  The resulting bounds are valid throughout the layer.
* When the upper endpoint of $E$ is at most $1/4$, increase $\alpha$
  to its upper bound. Use equally spaced thresholds up to $0.72$,
  rounded down. For each threshold $u$ take the layer from the
  previous endpoint to the common depth plus the rounded-down
  $2(u-\alpha)_+^2/3$. Use (13) at $u$. The implementation defines
  the layers using these conservative endpoints before multiplying
  by widths. For all other boxes omit these layers.
* Sum the products of widths and areas without intermediate rounding.
  Round (14) upwards. If necessary repeat with the larger lower bound
  on $d$. A bound strictly below $v_0$ ends that branch. Otherwise
  bisect one coordinate, retaining the shared face in both children.
  A box too narrow to split is an error, never a successful leaf.

From the repository root, with Python 3.9 or later and no external
packages, run

```sh
p=results/orourke-3d-sofa/upper/poses/remote_separation.py
python3 "$p"
python3 "$p" --alternate
```

The runs change the two quadratures, the box splitting weights and
the rounding direction of the midpoint. They share formulas and
integer primitives. The following bounds are in units of $1/3000000$.

| Station bins | Chords per quadrant | Used pairs | Base at 0 | Base at 1 | Gain at 0 | Gain at 1 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8000 | 48 | 2408 | 6570808 | 6142365 | 1346339 | 1483074 |
| 11500 | 64 | 3462 | 6571673 | 6143240 | 1346146 | 1482866 |

| Base layers | Extra thresholds | Nodes | Accepted leaves | Largest bound |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 50 | 12481 | 6241 | 5771992 |
| 19 | 71 | 11785 | 5893 | 5771999 |

Both maxima are strictly below $5772000$. These are stopping
thresholds in a cover. They do not estimate the optimality of the
constants. Thus no body of volume at least $v_0$ can have the
assumed diameter, proving the second assertion of the theorem.

[RemoteSeparation.lean](RemoteSeparation.lean) checks the weighted
inequalities, the changes of scale in (2)–(4), the profile and depth
comparisons in (5) and (9), the corner interpolation, the two parts
of (10), the paired estimate (11) and the convex comparisons in (12).
[RemoteCompression.lean](RemoteCompression.lean) proves the pointwise
ball obstruction in the physical model, including the crossing at
a specified material point. It also checks the closed-cover argument
for the marked diagonal given the height and negative diagonal tests,
and the volume conclusions given the cut and lower bound.
[RemoteTransfer.lean](RemoteTransfer.lean) checks the physical
transfer as described above. Run all three as part of the
[upper verification](REMOTE_EXPOSURE.md#what-is-checked).

The [tests](poses/test_remote_separation.py) check the distance
identity, disk radii, area and slope rounding, tail bounds and
integrated estimates against separate calculations. The geometric
bounds on the pitch and the marked orientation, the slicing and
area arguments are written proofs. Lean does not certify the
execution of the integer cover or construction of the lower witness.
