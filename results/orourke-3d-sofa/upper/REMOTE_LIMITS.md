# Ordinary and relaxed volume at every positive gap

Fix the [closed unit corridor](../SOURCES.md#the-question-and-the-corridor)
with clear length $M>0$. A body is a nonempty compact connected set,
with Lebesgue volume. Write

* $V(M)$ for the ordinary supremum over continuous rigid motions,
* $W(M)$ for the supremum when a compact connected set of legal
  poses meeting both end conditions suffices,
* $O(M)$ for the supremum over ordinary passages with every placed
  point in the interior of the corridor.

The initial and final orientations are free in all three problems.
The open problem retains the same weak endpoint tests. We denote the
corresponding volume sets by $\mathcal V_M,\mathcal W_M,\mathcal O_M$.
The constant $V$ without argument is the [distant series](REMOTE_GRID.md).

These limits describe the [common boundary](REMOTE_FRONTIER.md)
of the three regions of achievable volumes. The [finite enclosures](REMOTE_ENCLOSURES.md)
approximate both limits and give a computable inverse even at a jump.

## The two limits

For **every** $M>0$,
$$
 \boxed{0<O(M)=V(M+)\ \le\ V(M)\ \le\ V(M-)=W(M)<\infty.}           \tag{1}
$$
The relaxed supremum is a maximum. The open problem has exactly
$\mathcal O_M=[0,O(M))$. In particular every volume strictly below
$O(M)$ has a genuine continuous passage with positive clearance.
At most countably many lengths have $O(M)\ne W(M)$.

The [exact volume theorem](REMOTE_VOLUME_SETS.md) also gives
$\mathcal W_M=[0,W(M)]$. The ordinary set contains $[0,V(M))$
and can only add its right endpoint. At each rational gap the
[time tables](REMOTE_TIMED.md) give an ordinary passage criterion
even inside a possible jump interval.

The [earlier relaxation theorem](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/RELAXATION.md)
treated the left limit for $M>2+\sqrt2$. The proof below uses no
lower threshold other than positivity. It uses a bounded family of
actual placements and the [interior rotation criterion](REMOTE_INTERIOR.md).

### Bounding the witnesses

For any $0<m\le U$, an ordinary passage has diameter squared at
most $(m+2)^2+50$ by the [elementary chord bound](REMOTE_SEPARATION.md#from-distant-turns-to-a-shorter-corridor).
Use $D=U+9$, so the diameter is at most $D$. Translate material
coordinates to put one point at zero, adjusting every pose accordingly.
Every rotated coordinate of any material point is then between $-D$
and $D$. The translation $b$ is itself the position of the anchor,
so $b_x\le1$, $0\le b_y\le U+2$ and $b_z\ge0$.

Replace $b_x$ by $\max(b_x,-D)$ and $b_z$ by $\min(b_z,D+1)$.
If the first coordinate changes, all new abscissas are still at most
zero. If the last changes, all new $z$ coordinates are still at least
one. The two coordinates move toward the inside of the corridor
without violating an outer wall or either endpoint test. This
continuous clipping puts all translations and the body in
$[-D-1,D+1]^3$. The argument also works for compact connected traces.

### Taking the limit

With that fixed box, record a pair $(m,v)$ whenever there is a compact
connected body of volume **at least** $v$ in the box, a compact
connected set of legal poses with translations in the box, and two
marked poses in that set witnessing the endpoint tests.

The set of records is closed. Both ambient spaces for the compact
sets are compact metric spaces, since the rotations form a compact
group. In the hyperspace of compact subsets with the Vietoris
topology, the sets contained in an open set and the sets meeting
an open set are open conditions. In particular:

* A separation of a nonempty compact limit into two disjoint compact
  pieces gives disjoint open neighborhoods of the pieces, hence
  separates every sufficiently close compact set. Nonemptiness also
  persists here.
* A closed test required for every point of a moving compact set
  stays closed. A failure persists on an open rectangle meeting
  every nearby compact set. Apply this first to the moving body,
  then to the moving set of poses. Membership of the two marks and
  the endpoint conditions are closed as well.
* If the limiting volume is below $v$, outer regularity gives an
  open neighborhood of the limit body with volume strictly between
  its volume and $v$, or simply strictly below $v$. Every sufficiently
  close body lies in that neighborhood. Thus the lower requirement
  on volume survives taking limits, even though volumes need not
  converge.

Projecting out the two compact sets and the marks preserves
closedness by compactness of their parameter spaces. In particular,
$(m,V(m))$ is a record for each $0<m\le U$, by approximation with
ordinary passages. Taking the image of a continuous motion supplies
the required compact connected trace.

The [scaling estimate](REMOTE_MARGINS.md#the-open-corridor-gives-the-right-limit)
makes $V(m)/(m+2)^3$ nonincreasing and $V(m)/(m+1)^3$ strictly
decreasing. The bounds above give finite one-sided limits. Take
$U=M$ and let $m\uparrow M$. Closedness supplies a relaxed body of
volume at least $V(M-)$.

### Turning a relaxed trace into a motion at a shorter gap

Conversely, suppose $B$ has a relaxed trace at $M$. For **each**
$0<m<M$ set
$$
 w=\frac{m+1}{M+1},\qquad e=\frac{1-w}{2}>0 .
$$
The [erosion identity](REMOTE_MARGINS.md#the-cost-of-a-prescribed-margin)
puts $(e,e,e)+w K_M$ inside $K_m$ with extra translation allowance
$[-e,e]^3$. Hence the scaled body $wB$ has an interior placement
at every rotation of the trace. For any one such placement a small
change of rotation still works with the same translation by compactness
of the body. All trace rotations therefore lie in the interior of
the feasible rotation set in $SO(3)$.

The trace projects to a connected set of rotations. At the two
marks, slide back by one in $x$ at entry and forward by one in $z$
at exit to meet the arm tests. The interior criterion now joins
those poses continuously, allowing changes to the rotation route.
Thus $w^3|B|\le V(m)$. Letting $m\uparrow M$ proves the reverse bound
and shows that the limiting witness is a maximizer. This reasoning
does not lift a prescribed arc, and it does not assert an ordinary
passage at the original length.

### The open interval

The positive-margin union in [the right-limit proof](REMOTE_MARGINS.md#the-open-corridor-gives-the-right-limit)
gives $O(M)=V(M+)>0$ and rules out its attainment. The countability
claim follows from monotonicity of the normalized function, since a
strict gap in (1) is a discontinuity of that function.

To obtain every smaller volume we use the following fact. If a
neighborhood $U$ of a compact connected set $B$ contains the closed
sup-norm balls of radius $a>0$ about all its points, it contains a
compact connected set of each volume $0\le v\le|B|$. Start with
one point of $B$. Given a compact connected set $K$ already reached
and a center $x\in K\cap B$, attach the closed ball about $x$ as its
radius increases from zero to $a$. The union remains connected and
the volume varies continuously. Its change between radii $s,t$ with
$s\le t$ is at most $(2t)^3-(2s)^3$.

Suppose a positive target $v$ is skipped. Then each attachment starting
below $v$ ends below it. Any two points of $B$ can be joined by a
finite chain in $B$ with steps less than $a$, since the classes under
this relation are relatively open. We can therefore reach all centers
of any finite cover of $B$ by such balls and attach all of them,
still below $v$. A finite subcover contradicts $v\le|B|$.

Given any $v<O(M)$ with $v\ge0$, start with a larger volume and an
$e$-protected passage for some $e>0$. Use $a=e/4$. Under any rotation
the coordinate error of an attached point is at most
$\sqrt3\,e/4<e/2$. The resulting body still has a protected passage
with margin $e/2$, hence an open passage of the desired volume.
The construction may replace the original set. It does not require
smaller connected subsets of the original body.

## Verification

The [upper verifier](verify_exposure.py) includes the following files.

| Result | Lean source |
| --- | --- |
| Closed records, compact witnesses and upper semicontinuity of volume | [RemoteCompactFamily](RemoteCompactFamily.lean) |
| Centering and the uniform box for ordinary passages | [RemoteClamp](RemoteClamp.lean) |
| Conversion at each smaller positive length | [RemoteRelaxScale](RemoteRelaxScale.lean) |
| Left limit, relaxed maximum, (1) and exceptional lengths | [RemoteLeftLimit](RemoteLeftLimit.lean) |
| Right limit and nonattainment | [RemoteRightLimit](RemoteRightLimit.lean) |
| Replacement in a neighborhood and the full open interval | [RemoteGrow](RemoteGrow.lean) |

No finite cover computation enters these theorems. At four the
[bound from two half turns](NEARBY.md) gives
$V\le O(4)\le V(4)\le W(4)\le 23/10$. Equality of the three values at
four and equality with $V$ remain separate open questions.
