# The threshold calculation with weak outer witnesses

At a switch of unit widths of a relaxed maximizer use
$X,y=Y-1,U$ of either row. The two transverse coordinates can
be reversed independently. The terms outer and inner in this
note refer to $X=1$ and $X=0$ in these coordinates, even after
a reversal. Let $(0,0,w)$ be a material point and suppose
there are material points at $X=1$ with $y\le0$ and $y\ge0$.
**A single point at $X=1,y=0$ can serve both purposes.**

**Theorem.** No active foreign branch at $(0,0,w)$ has inward
normal $(-a,b,0)$ with $a,b>0$. Furthermore, if the threshold
line $X=y=0$ contains material with both smaller and larger $U$
than $w$, the convex hull of the active inward unit normals there
cannot contain
$$
            (-A,B,0),\qquad A,B\ge0,\qquad A+B>0 .                \tag{1}
$$
Use the original normalized walls, including redundant partial
gates at the switch, as in
[the displacement argument](THRESHOLD_NORMALS.md).
Neither assertion needs the separating slope of
[the first application](PAIRED_GATE.md). The first needs
no other material point on the threshold line.

## Geometric hypotheses and reduction

To prove the second assertion, test (1) on $(1,-1,1/2-w)$.
An unconditional normal has zero $U$ component by the two
neighbors of $w$. Its $X$ component is nonnegative by
interpolation between the two outer witnesses. If its $y$
component is positive, comparison to any point at $y=-1$
gives $n_y\le n_X X\le n_X$. Thus no unconditional normal
pairs negatively. At the switch the transverse walls hold in
full. The height branch of this row, if active, has normal
$(0,-1,0)$. The other height branch cannot be tight since the
total height exceeds $2.1$. A foreign branch pairing negatively
is required.

Apply the [single displacement](THRESHOLD_GATE.md#a-single-displacement).
For a nonpositive axial coefficient its pairing estimate uses
only the unit support and the bounding tube. For a positive
axial coefficient and zero $U$ coefficient, the roof test for a
nonnegative $X$ coefficient uses only the tube and compulsory
poses. The negative $X$ case is the first assertion.

With nonzero $U$ coefficient, the reflection, the sign of the
companion and the bound on its offset use the two neighbors
of $w$. The entire [first finite cover](THRESHOLD_GATE.md)
applies. Its two outer witnesses use just the weak height signs.
In particular the intervals for the two calls to `witness`
at $X=1$ overlap at zero. This leaves the parameters
$R,S,d,e,w$ in that reduction and the inequalities of
[the second calculation](PAIRED_GATE.md), with the change
to the low witness below.

## The planar case

For the first assertion use the [planar estimate](PLANAR_GATE.md).
Its inequality (4) follows from the end at $y=-1$.
This gives $a>.145$ and the negative sign of the companion.
The [backward estimate](BACKWARD_GATE.md) through $a>.8$ uses
no separating slope and no matching pair.

Use the notation of that estimate temporarily. Thus
$0<a,b,s,d_0<1$, $a^2+b^2=s^2+d_0^2=1$ and the companion is
$-s(bX+ay)+d_0U$ after any required reversal. Its inner bound
is at least $d_0w$. Now put
$$
  R=a/b,\qquad S=1/R,\qquad d=0,\qquad e=d_0/(sa).
$$
These are the parameters of the second calculation. The $y$
coordinate at the first outer support is $\sqrt{1+R^2}+RX$.
Consequently $4/3<R<4.745$. At the second support one has
$-y-SX+e(U-w)\ge\sqrt{1+S^2+e^2}$, so $S^2\le2e$ and
$e>1/64$. The slab implies $ad_0 V\le1$, so $d_0<.65$ and
$s>.75$, giving $e<9/8$. The remaining slab bounds agree with
(1) of the second calculation, since
$$
          K=\frac{Re}{R+S}=ad_0/s,
      \quad c=\frac{e}{R+S}=bd_0/s,\quad H=1/s .
$$
Thus both cases fit the second calculation, including the
possible interval $1\le e\le9/8$ at $d=0$. The code permits
$d=0$ and the divisions by $d$ are guarded.

## The changed witness

Use an outer point $o$ with $y\le0$ regardless of the final orientation
of $U$. The first inner alternative there would imply
$y\ge R-dw\ge1.3$. Consequently
$$
   X=1,\qquad z\le U\le1,\qquad
   -1\le y\le -\max(0,S-e(1-w)).                               \tag{2}
$$
Here $z$ is the positive part of the lower slab bound. For
$z>0$ the inequality $U\ge z$ follows from the second branch
as in [the eight witnesses](PAIRED_GATE.md#eight-witnesses),
also when $d=0$. The high witness still satisfies $y\ge R-dw$
when $e(1-w)<S$. The other six witnesses and the compulsory
oblique pose are unchanged. In a box the upper bound for $U$
in (2) is simply one. The lower bound for the depth $-y$ is
the maximum of zero and $S_- - e_+(1-w_-)$ rounded down.

## Replay

Use the [first cover](THRESHOLD_GATE.md#replay), the planar
and backward rational checks, and the two calls below from
this directory. The first includes $0\le d\le7$, $1/64\le e\le1$.
The second uses $d=0$, $1\le e\le9/8$.

```sh
clang++ -O3 -std=c++20 -pthread -DWIDE_LOW -fsanitize=undefined \
  -fno-sanitize-recover=all paired_gate_check.cpp -o /tmp/wide_gate
/tmp/wide_gate 4
clang++ -O3 -std=c++20 -pthread -DWIDE_LOW -DWIDE_PLANAR \
  -fsanitize=undefined -fno-sanitize-recover=all \
  paired_gate_check.cpp -o /tmp/wide_planar
/tmp/wide_planar 1
```

The main cover closed all 128 parts with 7,388,844,496 boxes
and maximum depth 62. A second run with the sanitizer enabled
and three worker threads agreed with the optimized run on the
box count and maximum depth in every part. Each part appeared
once. The SHA-256 of the 128 progress lines and the summary,
sorted together with `LC_ALL=C sort`, was
`d7ff101910ed2e0ea40f56f77863a24e382f659e58894e26682634c3f4444041`.
The extra planar range closed with 234,990 boxes and maximum
depth 22 with the sanitizer.
