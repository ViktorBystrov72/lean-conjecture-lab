# Stabilization of the corridor problem for clear middle length six

Let $M$ denote the length **between** the two corner cubes in $K_M$. For any $M,M'\ge6$ the same compact connected bodies pass through $K_M$ and $K_{M'}$. Thus their optimal volume suprema are equal, whether or not an optimizer exists. The proof preserves the whole orientation path and applies to weak or strong traversal. It gives no equality between the $M=4$ and $M\ge6$ suprema.

The [marked-chord argument](CHORD_YAW.md#a-diameter-bound-from-the-corner-contact) strengthens the uniform diameter bound to $\sqrt{33}$ for $M\ge4$. The class equivalence holds for all lengths at least $\sqrt{33}$, including the endpoint by the finite-switch argument below.

The [volume obstruction for diameter at least $5.74$](CORNER_COUPLING.md#a-volume-obstruction-at-diameter-28750) gives the same volume supremum at every $M\ge5.74$. The constructive lower bound exceeds $15/8$, so the length transfer can be applied to every member of a maximizing sequence with diameters below $5.74$.

O’Rourke proposed taking the turns far enough apart and suggested $L>6$. His unlabelled picture and prose do not specify a coordinate convention for $L$. Our theorem uses the clear separation $M$, as in Tang’s definition. Tang bounds the diameter of **convex** traversing bodies by 3, through a bound on contained straight segments. Tomar proves an upper volume estimate uniform over $M>2+\sqrt2$. In the sources reviewed for this study we found no theorem asserting equality of all the feasible classes for large $M$. [O’Rourke's question](https://mathoverflow.net/q/246914) · [Tang, structural results](https://arxiv.org/abs/2610.14050) · [Tomar, corridor definition and critical orientation](https://hexagonmath.org/pdf/2611.00477v1)

## A diameter bound independent of volume

Every compact connected body passing through $K_M$ with $M>2+\sqrt2$ has diameter strictly less than 6. This includes bodies of zero volume. Use the first time that the maximum height reaches $3+\sqrt2$, the entrance tube $T$, and its axis direction $w$, as in [the critical-pose proof](README.md). By that proof, either at some earlier or equal time the body lies in the lower L-shaped corridor with $|w_y|=1/\sqrt2$, or at the crossing it lies entirely in $Y$ with $|w_y|<1/\sqrt2$. This dichotomy uses the tilt estimate in the first-crossing argument, before the alternative of small volume is discarded.

If two unit-square tubes make an acute axis angle of at least $\pi/4$ (including a right angle), their intersection has diameter at most $\sqrt2/\sin(\pi/8)<4$. In fact, for any pair of distinct points of the intersection, orient each tube axis to make an angle at most $\pi/2$ with the chord. At least one of those angles is $\ge\pi/8$ by the spherical triangle inequality. The chord's orthogonal projection to the corresponding cross-section has length at most $\sqrt2$, giving the claim. Here $\sin^2(\pi/8)=(2-\sqrt2)/4>1/8$.

This disposes of the small-tilt case just described. In the critical pose $|w_y|=1/\sqrt2$, each of $X$ and $Y$ makes an angle of at least $\pi/4$ with $T$. If the body is contained in either one, the same diameter estimate applies. Otherwise its closed pieces in $X$ and $Y$ have a common point $q\in[0,1]^3$ by connectedness.

At this last pose orient the tube so $w_y=1/\sqrt2$, and put $u=w_x/w_y$, $v=w_z/w_y$, $a=|u|$, $c=|v|$. Then $a^2+c^2=1$. Any linear form with coefficient vector orthogonal to $w$ oscillates by at most $\sqrt2$ times the vector norm on $T$, by the cross-section diameter. Apply this to the following forms.

- The form $x-u y$ has norm $\sqrt{1+a^2}$. For a point $p$ of the body in $X$, $|p_y-q_y|\le1$, so $p_x\ge q_x-a-\sqrt{2+2a^2}\ge-a-\sqrt{2+2a^2}$. Points in $Y$ have $x\ge0$, and the whole lower elbow has $x\le1$. Hence the horizontal $x$ span is at most $1+a+\sqrt{2+2a^2}$.
- The form $y-u x-v z$ has norm $\sqrt2$ and vanishes on $w$, since $w_x^2+w_z^2=w_y^2$. For $p$ in $Y$, the differences in $x,z$ from $q$ have absolute value at most one. Thus $p_y\le q_y+a+c+2\le3+a+c$. Points in $X$ have $y\le1$, and the lower elbow lies in $y\ge0$. The $y$ span is at most $3+a+c$.
- The $z$ span is at most one throughout the lower elbow.

For $a\le19/20$, the $x$ span is less than $391/100$ and the $y$ span is at most $3+\sqrt2<883/200$. Hence the squared diameter is less than $(391/100)^2+(883/200)^2+1<36$. For $a>19/20$ we have $c<313/1000$, the $x$ span is at most four, and the $y$ span is less than $4313/1000$. This gives squared diameter less than $4^2+(4313/1000)^2+1<36$. Diameter is invariant under rigid motions, completing the proof.

## Transferring every pose

More generally, let a compact body of diameter $D$ have a passage $g_t$ through $K_M$. If both $M>D$ and $M'>D$ then it has a passage through $K_{M'}$ with the same rotations. Write $a_t=\min\{p_y:p\in g_t B\}$; the whole body lies between heights $a_t$ and $a_t+D$. Set
$$
b_t=(M'-M)\,\min\!\left(1,\max\!\left(0,\frac{a_t-1}{M-D}\right)\right),\qquad
g'_t(p)=g_t(p)+b_t e_y .
$$
The minimum defining $a_t$ is continuous by compactness and uniform continuity of the rigid poses on the body. Clamping and translation preserve continuity, including at both breakpoints.

1. If $a_t\le1$, the body has height at most $1+D<1+\min(M,M')$. It occupies only the common part below the upper turn, and $b_t=0$.
2. If $1<a_t<1+M-D$, the whole body is in the clear straight section, with $x,z\in[0,1]$. Its new minimum height is $1+(a_t-1)(M'-D)/(M-D)$, strictly between $1$ and $1+M'-D$. Its maximum is at most $D$ higher, so it stays in the new straight section.
3. If $a_t\ge1+M-D$, all points have $y>1$ and $b_t=M'-M$. The new minimum is at least $1+M'-D>1$. A point in the middle arm translates to a point in the new middle arm up to its upper end, and a point in the exit arm translates into the new exit arm. Both upper-corner cubes correspond under this same translation.

The translation is zero at an entrance placement and equals $M'-M$ at an exit placement. The condition $z\ge1$ for a strong terminal placement is preserved. There is no monotonic-height assumption and no need to select rotations in the straight arm. In fact this gives a homeomorphism of the two feasible pose spaces for the fixed body. The minimum height transforms by a strictly increasing continuous piecewise-affine function: its slopes are 1, $(M'-D)/(M-D)$, and 1, and it sends the two breakpoints to $1$ and $1+M'-D$. Interchanging $M$ and $M'$ gives the inverse height function and the opposite translation at the corresponding pose. This proves passage equivalence for any such body. In particular every traversing body at $M\ge6$ satisfies $D<6$ by the diameter lemma, so this transfer proves stabilization. The argument extends to bounded connected sets by transferring a passage of their compact closures and restricting it to the original set.

For a specified body of diameter below 4 this transfer also gives equivalence of its passages at $M=4$ and at every larger separation. The general six-unit bound alone does not establish the analogous statement for all bodies at $M=4$.

The diameter estimate from the three coordinate spans and the transfer inequalities inside the interpolation region are checked in [Separation.lean](Separation.lean). Run `lake env lean results/orourke-3d-sofa/upper/Separation.lean` from the repository root. The passage and connectedness arguments are given above.

## The endpoint of the class equivalence

Put $D_*=\sqrt{33}$ and suppose a body of diameter exactly $D_*$ has an ordinary passage at $M=D_*$. Bodies of smaller diameter are handled by the transfer formula. Choose a diameter pair $p,q$ and a corner point $b$ at the first [marked chord diagonal](CHORD_YAW.md#a-diameter-bound-from-the-corner-contact). Let $f$ on the chord have the same longitudinal coordinate as $b$ in the transported entrance tube. Equality in the diameter comparison gives $H=4$ and absolute vertical chord component one. All the inequalities in
$$
 H-2\le (f_y-f_x)-(b_y-b_x)\le\sqrt2|b-f|\le2
$$
are then equalities. As a result $p_y=0$, $p_x=-3$, $(b_x,b_y)=(0,1)$ and $b-f=(1,-1,0)$ in that local pose. The transverse coordinates of $b$ and $f$ are opposite vertices of the entrance square, since their separation in that square is $\sqrt2$. The point $f$ is a strict convex combination of $p$ and $q$, so both endpoints share its square vertex. The chord is parallel to the transported tube axis. Finally $f_y=2$ and $q_y-p_y=4$, giving $f=(p+q)/2$. Thus the body contains the diameter endpoints and a point exactly $\sqrt2$ from their midpoint along a perpendicular direction.

By the [three-point square-tube test](CORNER_COUPLING.md#restriction-at-any-square-tube-pose), any unit-square tube containing the body is parallel to this chord. Its two side normals both have absolute dot product $1/\sqrt2$ with the unit direction from the chord midpoint to $b$. This follows from their unit width and the Pythagorean sum of their squared projections on that transverse direction. Therefore only finitely many material rotations can place the body within both world slabs $0\le x,z\le1$. Such a rotation sends the chord direction to $e_y$ or $-e_y$ and the transverse marked direction to one of the four horizontal square diagonals. The two images determine the rotation.

Normalize the passage by pushing the rightmost $x$ to one and the smallest $z$ to zero, as in the [translation criterion](../extremal/ORIENTATIONS.md#removing-the-translations). This keeps a continuous path. At every pose the body lies wholly in at least one of the two unit slabs. A strict protrusion into both wings would give two points of height difference at least $D_*$ and positive transverse separation, violating the diameter bound. At a rotation that satisfies both unit width conditions the normalized pose lies in both slabs. Thus the rotation path moves between the two closed width sets through the finite set of overlap rotations just described.

There is a finite sequence of segments of this rotation path joining the two ends, each segment in one of the two slab width sets. Follow the original path until its first overlap rotation. Skip to the last visit to that same rotation, and then follow to the next overlap rotation, or to the exit. Repeat. An overlap rotation already used cannot reappear after its last visit. Distinct overlap rotations are separated by positive distance, hence every next hit exists when the remaining path has another visit. Between successive retained overlap rotations there is only one slab, by connectedness of the parameter interval and the closed cover. The entrance and exit segments are covered by their respective slabs. The diameter is greater than $\sqrt3$, so neither original endpoint lies in both.

For $M'\ge D_*$ retain the normalized poses of each lower-slab segment. For an upper-slab segment add $(M'-D_*)e_y$. The outer height bounds and the corresponding reentrant clause hold in the new corridor on both types of segments. Consecutive segments at a repeated overlap rotation can have different translations. Their normalized $x,z$ translations agree since they depend only on the rotation. Both placements have all material in the square tube with heights in $[0,M'+2]$, so a straight translation along $y$ joins them with rotation fixed. The finitely many pieces and the axial end segments give an ordinary continuous passage. The reverse inclusion of the classes is the [length-compression lemma](../extremal/ORIENTATIONS.md#which-supremum-can-be-larger). This proves class stabilization at the endpoint for arbitrary compact connected bodies and continuous passages.
