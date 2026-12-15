# An obstruction at two threshold points involves other gates

Use the hypotheses and notation of
[the profile theorem](THRESHOLD_PROFILES.md). Use the original
normalized walls on $S_0$ with their original positions, including
the full walls and both redundant partial gates at $p$, and the
marked tests. Write each wall as an affine inequality with a unit
normal pointing inwards. At a material point a branch is active
when it is tight and, if paired, its companion is weakly failing.
The set of active normals has closed graph on $B$, by compactness of
the families. All components below are in the frame $(X,Y,U)$ of
the partial row $j$.

**Theorem.** There are at least two distinct lower contacts
$b<U_O$ with $\omega_b>\alpha_b$ at each of which the convex hull
of the active inward normals contains a vector
$$
                           (-A,B_1,0),\qquad A,B_1>0 .             \tag{1}
$$
At most four normals suffice. Neither of the two primary normals
$(1,0,0),(0,-1,0)$ is needed in the certificate. At each point the
certificate must include a paired branch of a different rotation.

In fact for every material point $m$ with $Y(m)<1$, one of the
paired branches in the certificate fails strictly at $m$ and
its companion holds. Unless one of the foreign paired branches
in the certificate is tied at $b$, all sufficiently near material
points $z$ satisfy
$$
                          Y(z)-1\ge (A/B_1)X(z).                \tag{2}
$$
In particular, if lower material with $Y<1$ approaches this
contact then a foreign tie is necessary.

## What it takes to move material

Fix a lower contact $b$, regarded as a point $(0,1,b)$.
If (1) fails, then for every $\tau>0$ there is a finite vector
$v$ with
$$
 v_X\ge0,\qquad v_Y\le0,\qquad v_X-v_Y=1,\qquad
                        n\cdot v>-\tau                           \tag{3}
$$
for every active inward normal $n$ there. Indeed the compact
convex hull misses the closed convex quadrant
$\{(-a,b',0):a,b'\ge\tau\}$. Strict separation with the higher
values on the hull gives $v_X\ge0$, $v_Y\le0$, since otherwise
the supremum on the quadrant would be infinite. If
$v_X-v_Y>0$, normalize by that difference and use that the
supremum is now $-\tau$. If both components vanish the separation
gives a strict positive margin on the hull. Adding a sufficiently
small positive $X$ component and normalizing works as well.
By closedness (3) holds for active normals on a relative open
neighborhood in $B$. We allow the vector and the neighborhood
to depend on $\tau$.

Suppose there is at most one lower contact with both oscillation
and (1). Choose that contact for $L$ in
[the cut](THRESHOLD_PROFILES.md#choosing-one-comparison-depth)
if present, and any lower contact otherwise. Use the same
$r=R/(H_0-L)$, the same boundary and endpoint pairs, and the
same $J$ as in that proof. None of these depend on changes of
material. Retain the tests with their old outer positions.
For the new joins use the original outer supports of the original
body at the new rotation, including the height supports.
For the new partial gate use these supports against each inner
point of the modified body. Thus in the linearized tests use
$o',m'\in B$ as before, while the inner point is from the
modified body. An error in the outer support inequalities is
counted separately. The [disk](SWITCH_SECTION.md#the-material-to-be-gained)
will be left fixed during this step and enlarged at the end.

## A displacement of a thin set

The ratios on all joins are bounded and the changes of linear
forms from their values at $p$ are bounded by a fixed multiple
of $R$. Choose $C_0>1$ large enough that an inner point failing
both alternatives of any new partial gate must have
$$
                       X\le C_0R,\qquad Y\ge1-C_0R .             \tag{4}
$$
This applies also to the linearized tests and to all sufficiently
small changes of the material remaining in a fixed bounded set.
The [uniform profile bound](THRESHOLD_PROFILES.md#uniform-bounds-and-the-end-plane)
gives $Y-1\le C_1 R$ on the original material for $X\le C_0R$
and $U\le U_O+c/4$. Fix $D>2C_0+C_1+1$.

Fix $\tau>0$. Inside a neighborhood of the lower threshold line
disjoint from the disk and its thickening, let $G$ be the union
of the open patches on which a vector as in (3) works. Take the
patches within $U<U_O+c/4$. They cover every lower contact where
(1) fails. Exhaust $G$ by nested compact subsets $K_n$ whose
relative interiors cover $G$. For each $n$ use a finite cover of
$K_n$ by such patches and continuous nonnegative weights
subordinate to them, of total at most one and total one on
$K_n$. They exist by a partition of unity with the complement
of $K_n$. Let $v_n$ be the weighted sum of the corresponding
vectors. Thus (3) holds with $0\le(v_n)_X-(v_n)_Y\le1$ and
with equality to one on $K_n$. Outside the patches use zero.

Use a continuous cutoff $\chi_R$ equal to one for
$0\le X\le C_0R$ and $-C_0R\le Y-1\le C_1R$ and supported on
a box twice as wide in both these coordinates. Take the image
of $B$ by the map
$$
                   z\longmapsto z'=z+DR\chi_R(z)v_n(z).          \tag{5}
$$
It is compact and connected. The volume lost is $O(R^2)$ since
every point outside the support of the cutoff is retained.
Neither injectivity nor a uniform derivative bound is needed.
For each fixed $n$ the displacement is $O_n(R)$. Every image
point has $X(z')\ge X(z)$ and $Y(z')\le Y(z)$. If $z\in K_n$
its image cannot satisfy (4). Otherwise the old point would be
in the box of cutoff one and
$$
      DR=X(z')-X(z)+Y(z)-Y(z')\le(2C_0+C_1)R .
$$

At the retained old tests each unconditional or originally
satisfied required wall has error at most $D\tau R+o_n(R)$,
where for a disjunction at least one alternative suffices.
Indeed along a contrary sequence take limits of the wall,
preimage and cutoff. A branch initially satisfied and failing
beyond the error is active at the limiting point if its companion
also fails there or is tight. This contradicts (3) and continuity
of $v_n$. For new full transverse widths and joins on which
both widths are prescribed use the old estimates on $B$ and
the same argument at $p$, where the full walls are unconditional.
The old errors on the radial segments and in the new full row
are $o(R)$. The outer and height support bounds used on partial
joins are unconditional at $p$ as well. No added point can
change any of these bounds by more than $D\tau R+o_n(R)$.
After taking actual extrema, at most twice the sum of the
wall and gate tolerances suffices for normalized difference tests.
For the disk addition the same strictness and the same linear
gain as in the [component comparison](SWITCH_BARRIERS.md#volume-comparison)
apply with the prescribed positions.

## Applying the two tests after the change

The disk gain is a fixed positive constant times $R$ and the
loss in (5) is $O(R^2)$. Choose $\epsilon>0$ sufficiently small
and then $\tau>0$ sufficiently small that even after scaling
to remove a common error $4(\epsilon+D\tau)R$ the net gain
would be positive for all sufficiently small $R$. Fix the
neighborhood for the record (7) of the
[profile proof](THRESHOLD_PROFILES.md#choosing-one-comparison-depth)
at this $\epsilon$. Take $R\downarrow0$ along its record sequence
with $n\to\infty$ sufficiently slowly that all the $o_n(R)$
estimates used here are $o(R)$ and $R\|v_n\|_\infty\to0$.
For example first fix $n$, then use a sufficiently late record
for all the estimates at this $n$. At new joins the two linearized
excesses of any moving image point are no greater than those
of its preimage up to $o(R)$, uniformly. Indeed the zero order
terms improve, and the coefficient changes from replacing the
point have cost $O(R^2\|v_n\|_\infty)$.

It follows that an empty fiber at tolerance $\epsilon R$ is
necessary, exactly as in the profile proof. For this application
the fibers test the new partial gate on the compact image (5).
Their graph is still closed with interval fibers. At projected
old endpoints the old partial gate on the original body was
satisfied, so the preceding comparison gives $o(R)$ error in
the new linearized tests there. At the common full endpoint
the original transverse excesses were $o(R)$ and the same
comparison applies.

At an empty fiber choose one or two failing triples with a
common outer witness as before. In the straight part use the
failure at $\max J$. Each selected moving image point satisfies
(4), since the two tests fail at a common tilt. Its preimage
therefore lies outside $K_n$. Every limiting preimage giving
a lower contact lies outside $G$, since the interiors of the
$K_n$ exhaust $G$. In particular each such lower contact either
is $L$ or satisfies $\omega_b=\alpha_b$ under our supposition.

Here are the details that allow use of the old comparison with
these triples.

* For a positive transverse margin on the image, the preimage
  has at least this margin up to $o(R)$. The same holds for
  the averaged height failure, independently of the trial tilt.
  The inner limits coincide. A strictly high limit is excluded
  by the old endpoint and full-direction interpolation, and
  the common height failure again gives the threshold and end
  limits.
* On the curved part with an upper and a lower limit, or with
  only lower limits, the comparison at fixed $q_H$ uses a point
  on the **old** component and (6) of the profile proof.
  Formula (7) or (8) of that proof applies to each relevant
  lower preimage. These estimates give the same upper limit
  $\epsilon/4$ for the averaged height excess divided by $R$.
  For two upper limits use the same quadrant separation on
  the old component with preimage triples. The weights cancel
  the tilt slope of the images, hence that of the preimages
  up to $o(1)$, sufficient for error $o(R)$. Thus even the
  tolerance $\epsilon R/3$ suffices on this part.
* On the straight part the transverse excess of the **image**
  at the intervening ratio implies a transverse failure at
  the straight left endpoint by the full direction test. This
  gives the needed height comparison there on the image, also
  for an artificial corner. It implies $\beta>0$ as before.
  When $b\ne L$ apply (5) and (8) of the profile proof to the
  preimage. When $b=L$ use the single separating test on the
  preimage. The actual left endpoint still fails transversely
  for that preimage, including when it is a curved endpoint,
  by the unchanged depth $R$. At the actual right endpoint
  the preimage height average is too large, or the original
  component contains a switch. Thus the same separation works.
  For ratios above $d$ the actual right endpoint works directly
  by comparison with the preimage.

These arguments exclude the required failure. The resulting
contradiction proves the assertion about two contacts.

## Which normals must occur

Carathéodory's theorem in dimension three gives at most four
terms in (1). Removing a term equal to either primary normal
and renormalizing preserves the two strict signs and zero
last component. In the remaining combination, any material
point with $Y<1$ makes the average pairing with its displacement
from the contact strictly negative. Some inequality in the
combination therefore fails there. It cannot be unconditional.
At $p$ any transverse inequality is imposed in full. The other
row's partial height inequality has inward normal $(0,1,0)$
and cannot be active at the contact by the
[opposite normals theorem](TWO_CUBES.md), since $(0,-1,0)$ is
active there. Thus the failing branch comes from another pose.
If no such paired branch in the finite combination is tied,
each has a strictly failing companion in a neighborhood of the
contact. All the remaining inequalities must then hold there
on the material. Their weighted sum gives (2).
