# Removing a confined threshold contact by a planar cap

Work under the hypotheses of [the profile theorem](THRESHOLD_PROFILES.md).
Use the actual compact material $B$ with the original normalized
wall positions on $S_0$. A foreign tie at $b=(0,1,b_U)$ means
that an inner gate at a rotation other than $p$ has both branches
tight at $b$. As before identify the threshold point with $b_U$
when using it as a scalar.

**Theorem.** There are at least two distinct lower threshold
contacts with oscillating profile $\omega_b>\alpha_b$ and the
[normal certificate](THRESHOLD_NORMALS.md) for which at least one
of the following holds.

* There is a foreign tie at the contact.
* An active foreign gate branch has inward unit normal
  $(-a,c,0)$ in the coordinates $(X,Y,U)$, with $a,c>0$.
  The companion fails strictly there.

The second possibility requires a **single** planar branch, even
though the normal certificate is initially a convex combination.
A local connectivity argument is needed for this strengthening.

## The geometry of a contact with neither alternative

Take a lower contact $b$ with the normal certificate and no
foreign tie. The certificate and the
[uniform profile bound](THRESHOLD_PROFILES.md#uniform-bounds-and-the-end-plane)
give, near $b$ on $B$,
$$
                    c_1 X\le Y-1\le c_2 X,\qquad c_1>0.         \tag{1}
$$
For the lower bound every inequality of the reduced certificate
is compulsory in this neighborhood. The height branch of the
opposite row at $p$ is strictly slack by [the length test](SHORT_TUBE.md).
The two primary normals have already been removed.

If the certificate uses only normals perpendicular to the $U$
axis, one has negative $X$ component. At an oscillating contact
there are material points approaching it with $Y>1$, hence $X>0$
by (1). The branch with negative $X$ component must then have
positive $Y$ component. It cannot be unconditional since $B$
has points of height zero. At $p$ the only active partial branch
with negative $X$ component would have to be a transverse wall
on the other face, which is slack. This proves the second
alternative in this case.

Otherwise some certificate normals have positive and some negative
$U$ component since their average has zero last component.
Each gives a compulsory inequality through $b$. Applying (1) to
one of each sign gives
$$
                        |U-b_U|\le c_3 X                         \tag{2}
$$
near $b$. In particular $b$ is isolated on the threshold line
and is the only point of $B$ on $X=0$ in a small closed ball
about it. In what follows we show that contacts satisfying (1),
(2) without a foreign tie can be discarded in the necessity proof.

## The cap

Fix such a ball of radius $\rho$ and write $s=DR$ where $R$
is the small comparison parameter from
[the displacement proof](THRESHOLD_NORMALS.md#a-displacement-of-a-thin-set).
Choose $D$ larger than the constant $C_0$ there. Remove from
$B$ the part in the open ball with $X<s$. The frontier in $B$
lies on the section
$$
              Z_s=B\cap\overline B_\rho(b)\cap\{X=s\}.
$$
Indeed (1) and (2) give distance at most $C s$ from $b$ when
$X\le s$ in the ball, so the sphere contributes no frontier
for small $s$. Replace the removed part by the compact planar
convex hull of $Z_s$. The section is nonempty by connectedness
and the presence of material outside the ball. The resulting
set is connected. In a compact separation of it one side would
miss the whole cap. Restoring the closure of the removed part
on the other side would then separate $B$. The lost volume is
$O(s^3)$ by confinement. The argument works for finitely many
disjoint balls.

Every original test holds on these caps with excess $o(R)$ at
the original wall positions. Linear unconditional inequalities
hold exactly. If a paired test were violated by at least
$\epsilon R$ in both branches along a sequence, take a limiting
gate. Neither limiting branch is strictly satisfied at $b$.
If one branch fails strictly there, the other is compulsory on
the whole section for all large indices, so it holds also on
the hull. Otherwise the limiting gate is tied at $b$. By the
no-foreign-tie assumption it is the primary gate at $p$.
Its transverse linear form varies by $o(R)$ across the section
and its convex hull, since $X=s$ there, the diameter is $O(R)$
and the two other coefficients tend to zero. A transverse
failure by $\epsilon R$ on the cap forces failure on the whole
old section. Its height branch then holds on the entire section
and on the hull. This proves the assertion.

On all newly inserted rotations the caps cause no new gate loss.
The changed partial gate in row $j$ has its transverse test
satisfied on $X=s>C_0R$ by the same uniform bound used to
choose $C_0$, increasing $D$ if necessary. The full transverse
tests, the other low alternative when used and the outer and
height supports follow from the old estimates on the section.
In detail, a full or support inequality is affine on the whole
hull, and the test in row $i$ at a radial join using $P$ has
its transverse branch valid to $o(R)$ on all original material.
There is no requirement that the entire cap belong to the
original body.

## Combining the two localized changes

Suppose at most one oscillating lower contact has the certificate
and at least one of the two alternatives. Select it for $L$ in
[the record sequence](THRESHOLD_PROFILES.md#choosing-one-comparison-depth)
if present, choosing an arbitrary lower contact otherwise.
Every other oscillating lower contact either lacks the certificate
or admits the cap just described. The latter contacts form an
at most countable set of isolated points of the threshold set.
Choose their closed balls pairwise disjoint by taking radii less
than one third of the distances to the remaining threshold set,
and reduce them for (1), (2) and to avoid the free disk.

Use the same fixed tolerance and small $\tau$ as for
[the displacement](THRESHOLD_NORMALS.md#a-displacement-of-a-thin-set).
Form the open displacement set $G$ as in that proof, then
enumerate just the cap centers outside $G$. For those in
$G$ use the displacement, omitting their caps.

For each fixed $n$, use the first $n$ of these caps (or all if
fewer) and the displacement covering the $n$th compact set
in the exhaustion of $G$, with continuous weights supported on
a compact subset of $G$. The supports stay away from these
finitely many centers. This is sufficient because only $O_n(R)$
neighborhoods of the centers are changed. Apply the displacement
after capping, using the identity on the caps, continuously for
sufficiently small $R$. The result is compact and connected.
The volume lost is $O_n(R^2)$, the sum of the thin box loss
and the finitely many smaller losses. Take $n\to\infty$ slowly
on the record sequence, making these losses $o(R)$ and keeping
the test errors from the caps $o(R)$.

The [empty fiber proof](THRESHOLD_NORMALS.md#applying-the-two-tests-after-the-change)
now works on the modified material with the same original outer
and end witnesses. For clarity, a failing inner point cannot
come from a cap since the new transverse test there is strict.
Nor can its limiting preimage be one of the enumerated centers.
If so, eventually it lies in that ball, where the displacement
never decreases $X$ and points with $X<DR$ have been removed.
A preimage tending to a contact in $G$ is already excluded by
the exhaustion argument. Thus every lower limit is covered by
the record estimate at $L$ or the ordinary upper rate at a
nonoscillating contact. The same comparisons exclude the failed
join, contradicting maximality. This proves the theorem.
