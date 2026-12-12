# One limiting body for all strict reductions in scale

Let $V$ be the [integer series](REMOTE_GRID.md) for the volume supremum
of the two distant turns. In this note $M\ge6$. A **passage** is an
ordinary continuous rigid motion. A **relaxed passage** is a compact
connected set of legal poses containing an entrance and an exit pose.
Both allow arbitrary end orientations in the physical corridor.

**Theorem.** There exists one compact connected $B\subset[0,6]\times[0,1]^2$
with the following properties, simultaneously at every such length.

* Its volume is exactly $V$ and it has a relaxed passage.
* For every $0\le r<1$, the body $rB$ has volume $r^3V$ and has an
  ordinary passage, including a final slide entirely past the last corner.
* The relaxed volumes form $[0,V]$. The ordinary volumes contain $[0,V)$
  and are contained in $[0,V]$.

Thus one can approach $V$ by changing only the scale of a single shape.
At $r=1$ the argument supplies a continuum of poses. The existence of
an ordinary passage for **any** body of volume $V$ is still open.

The main formal statements are `homothetic_family`, `volume_interval`,
`single_shape`, `relaxed_maximum` and `relaxed_interval`. See the
[Lean guide](REMOTE_LEAN.md#the-limit-and-the-relaxed-maximum) for the
precise scopes and reproduction commands.

## A tree of finite selections

Take the dyadic grids $n=2^i$, $i=0,1,\ldots$. Retain an accepted selection
$S$ at level $n$ if
$$
                 |S|+72n^2\ \ge\ A_n. \tag{1}
$$
Join a finer selection to a coarser one exactly when the coarser set is
the image of the finer one by integer division by two in every coordinate.
Require all the levels back to $n=1$. Write $C_n$ for the union of the
selected closed cubes of side $1/n$, before any scaling.

These are integer tests independent of $V$. To see why there is an
infinite branch, take a maximizing selection at any final level and
project it up to all its ancestors. By the [refinement argument](REMOTE_GRID.md#refinement-the-series-and-equality),
each projection is accepted. Every projection contains the original
union geometrically, so
$$
 V\le |C_n|=|S|/n^3\le A_n/n^3\le V+72/n .
$$
Here $|S|$ counts sites and $|C_n|$ measures volume. These inequalities
imply (1) for every ancestor. Hence there are arbitrarily long branches
in a finitely branching tree. At each level choose a successor
that still permits arbitrarily long continuations.

Conversely take **any** infinite branch satisfying (1). Then
$$
 V-72/n\ \le\ |C_n|\ \le\ V+72/n,\qquad C_{2n}\subseteq C_n.
$$
Consequently $|C_n|\downarrow V$ and, in particular, every $|C_n|\ge V$.
The intersection
$$
                         B=\bigcap_{i\ge0} C_{2^i} \tag{2}
$$
is a nonempty compact connected set by nested compactness. Continuity of
Lebesgue measure from above gives $|B|=V$. Every selected cube has a
selected descendant at each later level. Intersecting those nested
unions with the given cube shows that it meets $B$, even if the surviving
part is just a boundary point. In particular $B\subseteq C_n$ and every
point of $C_n$ has maximum-coordinate distance at most $1/n$ from $B$.

[RemoteNested.lean](../../../ConjectureLab/Orourke/RemoteNested.lean) constructs a branch by working
directly with the stronger threshold $|C_n|\ge V$. Projections preserve
this threshold. Its compact product proof requires no surjectivity of
the parent maps. The integer description (1) gives the same infinite
branches. Ordering each finite level lexicographically and choosing the
first child with arbitrarily deep descendants specifies one $B$. This
does not supply an algorithm for deciding infinite extendibility. The
separate sequence obtained by finite maximization at each level remains
computable and needs no such decision.

### Which bodies does the tree describe?

The tree gives **all normalized relaxed maximizers**. For the converse,
take a volume-$V$ body in the box with a relaxed passage starting at the
identity. At each level take every cube meeting it. Such a selection
passes by the rotation criterion below. Its raw volume is at least $V$,
so (1) holds. A point on a grid face, edge or vertex belongs to some
child of **each** parent containing it. Thus the selected parents are
exactly the images of the selected children. Their outer unions recover
the given compact body in (2), since the maximum-coordinate error at
each level is at most $1/n$.

[RemoteMaxima.lean](../../../ConjectureLab/Orourke/RemoteMaxima.lean) proves both directions. The
predicates `nearBest`, `childOf` and `adjacent` have executable
decision procedures. `maximizers_iff` identifies their infinite
branches with the full class of maximizers in the fixed entrance
coordinates. `normalized_physical_code` includes every free-frame
relaxed maximizer after an initial rotation and translation. Finally
`attainment_iff` reduces ordinary attainment at any $M\ge6$ to
existence of a branch whose exact phase space admits a path to an
exit. Different branches may describe the same body.

## Moving a smaller copy through a corridor of unchanged length

An ordinary passage of a compact connected body $E$ has
$\operatorname{diam}E\le\sqrt{33}$ by the [support chord bound](REMOTE_NORMALIZATION.md).
In each pose write $a$ for the minimum placed $y$ coordinate and put
$$
 \theta=\max\left(0,\min\left(1,\frac{a-1}{M-\sqrt{33}}\right)\right).
$$
The minimum varies continuously. At a pose $p\mapsto Rp+b$ send $sp$ to
$$
                R(sp)+sb+(0,(1-s)(M+2)\theta,0),
                  \qquad 0\le s\le1 . \tag{3}
$$
In world coordinates this changes $(x,y,z)$ to
$(sx,sy+(1-s)(M+2)\theta,sz)$. The four outer inequalities still hold.
If any point has $y\le1$, the shift is zero. If any point has $y\ge M+1$,
the diameter bound forces $\theta=1$, so that the new $y$ coordinate of
that point is at least $M+2-s\ge M+1$. These two implications preserve
both reentrant clauses as well as the end conditions. If desired,
translate the body one unit farther in the positive $z$ direction at
the end. This proves (3) even for motions that return to either elbow.

Given $r<1$, $r\ge0$, take a dyadic $n\ge4r/(1-r)$. The finite walk at
this level yields a passage for $E=\sigma C_n$, where $\sigma=n/(n+4)$.
Use (3) with $s=r/\sigma\le1$. The moving set $sE=rC_n$ contains $rB$,
so restricting the motion gives the required passage. The scale law for
Lebesgue measure gives $|rB|=r^3V$. At scale zero the body is a point.
Continuity of the cubic on $[0,1]$ now realizes every volume below $V$.
[RemoteHomothety.lean](../../../ConjectureLab/Orourke/RemoteHomothety.lean) verifies the motion, the
change of volume and the interval result. For a particular $r$, the
motion only needs the selected cubes and a walk at a single level.

## Where the path question enters

Fix a nonempty compact connected $E$ in the entrance box. Use signed
quaternions $q$ on the boundary of $[-1,1]^4$ to represent rotations.
Write $L_w,U_w$ for the lower and upper [wall tests](REMOTE_NORMALIZATION.md#two-tests-on-rotations)
at width $w$. They are closed conditions given by ordered pairs and
triples of points of $E$. Define a compact set $\Gamma_w(E)$ of $(q,t)$
by
$$
 0\le t\le1,\qquad
 (t=1\ \lor\ L_w(q)),\qquad (t=0\ \lor\ U_w(q)).
$$
The entrance is $e=((1,0,0,0),0)$. An exit requires $t=1$ and $y$ width
at most $w$. At intermediate $t$ both tests must hold. This is precisely
the requirement that both transverse widths fit. It records the whole
transfer between elbows.

At the representative length seven the following statements are
equivalent, with the initial orientation fixed to the identity.

1. Some compact connected subset of $\Gamma_1(E)$ contains $e$ and
   meets the exit set.
2. For every dyadic $n$ the selection of **all** material cubes meeting
   $E$ passes the finite test for $A_n$.
3. Every $rE$, $0<r<1$, has an ordinary passage. Equivalently the
   passages may be required at every length $M\ge6$.

To prove 1 implies 2, project the connected set to quaternions and
apply the closed-cover argument for the [finite graph](REMOTE_GRID.md).
Over the entrance the lower test holds, over the exit the upper and
terminal tests hold, and every rotation carries at least one label.
For 2 implies 3, decode at a sufficiently large dyadic level, then
apply (3) and take the subset $rE$.

For 3 implies 1, use $w_j=1+2^{-j}$ and a passage of $E/w_j$. The
rotation and the parameter $\theta$ from (3) record a path in
$\Gamma_{w_j}(E)$. Indeed if the $z$ slab fails some point is already
at the upper elbow, forcing $\theta=1$. If the $x$ slab fails some point
is at the lower elbow, forcing $\theta=0$. The remaining inequalities
follow directly from the wall tests after multiplying by $w_j$.
Retain the connected component of $e$ in $\Gamma_{w_j}(E)$. These
components are nested compact connected sets. Each meets its closed
exit set. The component intersections with the corresponding exit sets
are also nested nonempty compact sets. Their intersection supplies a
terminal point of the limiting component intersection. Closedness in
$w$ gives 1. This argument does not take a uniform limit of paths.

[RemoteTrace.lean](../../../ConjectureLab/Orourke/RemoteTrace.lean) checks these implications.
In contrast, an ordinary passage of $E$ itself is equivalent to a
**path** in $\Gamma_1(E)$ from $e$ to an exit. For the reverse implication
use the continuous map that places $p$ with rotated coordinates $(x,y,z)$ at
$$
 (1+x-x_+,\ y-y_-+t(9-y_++y_-),\ z-z_-), \tag{4}
$$
where the extrema are over the rotated body. On $t=0,1$ these are
the two support placements. When $0<t<1$, both transverse widths
fit and the height varies between the two legal placements. Append
the entrance and exit slides. The very same map and slides applied to a
compact connected set give a relaxed passage. The bound $\sqrt{33}$
passes to $E$ from its strict contractions. Thus one can move the second
elbow to any $M\ge6$ by the [length map](../../../ConjectureLab/Orourke/RemoteLength.lean).
[RemoteContinuum.lean](../../../ConjectureLab/Orourke/RemoteContinuum.lean) proves the path criterion
and constructs the physical continuum for (2).

## Arbitrary relaxed passages in the physical corridor

It remains to justify the upper bound for an arbitrary compact connected
set of **physical** poses. Its initial rotation and its body are free.
Neither the box restriction nor the existence of a quaternion path can
be assumed.

### A connected lift

Rotate the material coordinates into the initial frame. Take the full
inverse image $A$ of the physical pose continuum $T$ under the map
$\pi(q,b)=(R(q),b)$ on the signed quaternion boundary times translation
space. This inverse image is compact, since the possible translations
are in the projection of $T$. The map is onto, and the two points of
each fiber are exchanged by $J(q,b)=(-q,b)$.

The connected component of any lift $a$ of the entrance meets the fiber
of the exit. Otherwise compact Hausdorff separation of a component from
a disjoint compact set gives a clopen partition $A=U\sqcup W$, with $a$
in $U$ and the exit fiber in $W$. One way to obtain the partition is to
intersect the clopen neighborhoods of $a$, whose intersection is its
component, and use compactness of the fiber to take a finite intersection.
Now
$$
                  \pi(U),\qquad \pi(W\cap J^{-1}(W))
$$
are disjoint compact sets covering $T$. They are both nonempty, a
contradiction. [RemoteCompactLift.lean](../../../ConjectureLab/Orourke/RemoteCompactLift.lean) checks
this argument using [clopen separation](../../../ConjectureLab/Orourke/RemoteLabelPaths.lean). It
works even when $T$ is nowhere locally connected.

### A diameter bound before normalization

Choose $p,r$ on opposite support planes for the entrance coordinate,
with $r_x\ge p_x$ at entry. Use current world coordinates, write
$d=r-p$ and denote the highest point's $y$ coordinate by $H$. If
$|d|^2>33$, the initial $d_x$ exceeds five. The continuous scalar
$$
                    \max(|d_y|-d_x,\ H-13/2)
$$
is negative at entry and positive at exit. It vanishes somewhere on
the connected lift. At that placement $H\le13/2<M+1$, so the $z$ width
is at most one. Thus $|d_y|\le d_x$ and $d_x>4$. In particular $p_x<0$
and $p_y\le1$.

If $|d_y|=d_x$, the negative sign is impossible since $r_y\ge0$.
Then $r_y>1$ and connectedness of the material supplies a corner point
$b$ with $0\le b_x\le1$, $b_y\le1$. The
[diagonal chord inequality](REMOTE_NORMALIZATION.md#a-short-diameter-argument-for-the-distant-case)
gives $d_x\le4$, a contradiction. If $H=13/2$, choose a highest point
$a$ and again a corner point $b$. Both have $x$ in $[0,1]$. The two
linear forms $y\pm x$ in the same chord argument give $a_y-b_y\le5$,
contradicting $a_y-b_y\ge11/2$.

Consequently the squared support distance is at most 33 and the squared
diameter is at most 35 by the two transverse unit widths at entry.
Translating the material minima to zero fits the body into the entrance
box. Apply the phase formula with $\sqrt{35}$ in place of $\sqrt{33}$,
using $\sqrt{35}<6$. Paired coordinate differences remove both translations.
The same wall argument as above gives a compact connected trace in
$\Gamma_1$ for the translated body. This also recovers the stronger
diameter bound $\sqrt{33}$ by the strict contractions. Volume is unchanged
by these two changes of material frame.

[RemoteRelaxed.lean](../../../ConjectureLab/Orourke/RemoteRelaxed.lean) formalizes these steps. Its
`relaxed_eq` identifies the free physical relaxed volumes with those of
the normalized trace formulation. The latter have maximum $V$ by the
grid bound and (2). Every ordinary path has a compact connected image.
This finishes the interval claim and isolates the remaining question
of [ordinary attainment](REMOTE_ATTAINMENT.md).
