# A height test for an isolated outer contact

Use the rotation labels and material charts of
[the varying-axis argument](TILTED_ROWS.md). Here $p$ is an unmarked
switch of the connected trace $S$ of a relaxed maximizer $B$.
Normalize the extreme coordinates at $p$ to
$0\le x,z\le1$, $0\le y\le H$, with both transverse widths one.
In each of the two rows suppose the contacts satisfy
$Z=\alpha_i+\kappa_iY$ on **both** transverse faces, with both
strict height signs among the differences of outer and strictly
high inner contacts. In particular we have (4) of that argument,
including $|d_i|\le C s_i^2$ on the entire local trace.
The case analyzed below is the first row. The other follows by
the proper reversal $(x,y,z)\mapsto(1-z,H-y,1-x)$, reversing
the transverse chart sign as needed.

Suppose the following hold.

* The whole face $x=1$ of $B$ consists of one point $o$, which is
  free in the sense of [the face test](SWITCH_FACES.md). Write
  $Y_0=y(o)$. By strict straddling, $1<Y_0<H$.
* There is a free strictly low inner contact in this row.
* Full first-row poses of $S$ approach $p$ from both signs of
  the parameter $t$. These need not be switches.

There is **no** requirement about inward directions at the other
contacts in this statement. The line and two-sign conditions can
also be obtained under the hypotheses of the face test.

Define
$$
 T=\{x(b):b\in B,\ y(b)=H\},\qquad
 L=\{x(b):b\in B,\ y(b)=0\}.
$$
Then all the following are necessary.

1. $B$ meets $z=1,\ y=H-1$. Every such point has the same
   $x$ coordinate $u=\alpha_2+\kappa_2$.
2. $\min T\le u$.
3. If $u>\max T$, then $B$ meets **both** $x=0,\ y=0$ and
   $x=0,\ y=1$.

For example, if $x$ is constant on the top contact set and all
bottom contacts have $x>0$, the opposite threshold must project
exactly onto that top value. This is a statement about the actual
outer and inner contacts, including contacts of zero area.

## A centered width estimate without a global inward hypothesis

Write $s=t$, $q=z-\alpha_1-\kappa_1 y$, $d=c+\kappa_1 s$,
$\gamma=(1+\kappa_1^2)/2$. Use the functions
$$
 \Phi(s)=\max_B(x-1+s q),\qquad
 \Psi(s)=\max_B(-x-s q),\qquad
 A_R=h_R(Y_0)=\max_B\big(x-1+s q+d(y-Y_0)\big).
$$
We claim
$$
 0\le\Psi(s)=o(s^2),\quad
 0\le\Phi(s)\le C s^2,\quad
 A_R=\Phi(s)+o(s^2) .                                             \tag{1}
$$
All statements at zero are two-sided. The first two apply to every
small real $s$. The last applies to all nearby rotations on $S$.
Both signs contain full poses tending to $p$, so boundary bumping
as in [the interval argument](TILTED_ROWS.md#statement-and-coordinates)
supplies every sufficiently small slope of either sign on $S$.
All maximizers defining $\Phi(s)$ and $A_R$ approach $o$ by
compactness and uniqueness. The tilt term $d(y-Y_0)$ at these
maximizers is therefore $o(s^2)$. This proves the last two
estimates using $A_R=O(s^2)$ and the witness $o$.

Here are details for the first estimate. We can use the proof of
[the zero-length outer estimate](ONE_ROW.md) on each sign
independently. We explain why its use of inward directions and
good heights can be localized in this setting. A free low inner
point gives a nontrivial interval of free low contacts by moving
toward a high inner witness on the common line. Indeed nearby
full planes hold on the segment by convexity. They are strict
away from $p$ on its short initial part by strictness at the
first point, and nearby partial tests have strict height.
The other tests are strict by compactness away from $p$.
The short segment attaches to the free point and has feasible
inward half-neighborhoods. Maximality and closedness put the
segment in $B$. Use one compact interval $K$ in its relative
interior, of positive length.

For definiteness use $s>0$. Let $b_Y$ be the low convex envelope
of the full data $P_R(Y)$ as in
[the envelope argument](TILTED_ROWS.md#convex-envelopes-at-a-height).
It is nonnegative on the indicated segment of heights and has zero
initial value and right derivative there. Expand only the inner
endpoint, moving the outer wall inwards by $\delta f(s)$ in
unnormalized coordinates, with $0\le f\le1$ continuous and
compactly supported in $(0,r)$ on the local trace. The contacts
counted as gains on $K$ are free at zero. All possible losses
as $r,\delta\to0$ approach $o$. The gain boxes require only the
inward $x$ direction near $K$, and the loss box only the opposite
direction near $o$. Indeed on each of these compact free pieces
all tests outside a small rotation neighborhood have uniform
slack. Inside it, the only relevant inequalities are respectively
the full inner planes and the outer planes. Their inward slopes
are uniformly positive in the indicated directions. Thus the
[local material argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
uses a field supported just near $o$ for retaining the surviving
material, and the disjoint inner boxes for attachment of gains.
We do not need an inward field at the other inner points, where
only an expansion is made.

For fixed $r$ and $f$, limiting loss points as $\delta\downarrow0$
satisfy $x+s q=1+h_R(y)$ for some $s$ in the support. Comparison
to $x\le1$ and to the plane at $2r$ yields $|q|\le Cr$ and
$|x-1|\le Cr^2$. Their heights therefore lie in an interval about
$Y_0$ of length tending to zero with $r$, uniformly in $f$, by
uniqueness. Each line at fixed $y,q$ loses at most $\delta$ in
length. The area of the projections of the limiting loss points
bounds the limsup of the loss divided by $\delta$, by compactness
and outer regularity. It is $o(r)$. The first variation on $K$
and exhaustion by cutoffs now give
$$
  \int_K b_Y''((0,r))\,dY=o(r),\qquad
  \int_K b_Y(r)\,dY=o(r^2).
$$
This uses the projection of $d(-q)$ to the minimizing slope,
as in [the translation tests](TILTED_ROWS.md#translation-tests).
Concavity in $Y$ and nonnegativity on the longer segment give
$\sup_{[0,H]} b_Y(r)\le o(r^2)$ by (6) there. Interpolation of
the original full planes gives $-x-rq\le b_y(r)$ throughout $B$.
This proves (1), using a low witness for the lower bound and
reversing $s,q$ on the other side.

## A change with no loss of material

At a nearby pose keep the third row fixed. Use the local rotation
coefficients $(c,s,a,v)$ with $v=s+ac$ as in
[the row charts](TILTED_ROWS.md#statement-and-coordinates).
Complete this third row by
$$
             s_*=\frac{v}{1-\kappa_1 a},\qquad c_*=-\kappa_1 s_* .
$$
For interpolation weight $0\le\theta\le1$ take the straight segment
from $(c,s)$ to $(c_*,s_*)$, which preserves orthogonality to the
third row. Use normalized rows and their cross product as before.
Then $d_\theta=(1-\theta)d$,
$c_*-c=-d/(1-\kappa_1 a)$ and $s_*=s+O(|s|^3)$.

Use this change only where $A_R\le\gamma s^2/8$. At the completed
end prescribe the **constant** position $h_*=\gamma s_*^2/2$.
On $B$ both exact plane inequalities
$$
 x+s_*q\le1+h_*,\qquad
 -x-s_*q\le F_*-h_*,\qquad F_*=\sqrt{1+s_*^2+c_*^2}-1
$$
have margin at least $\gamma s^2/5$ for small $|s|>0$.
Indeed $F_*=\gamma s_*^2+O(s_*^4)$, (1) bounds the two supports,
and $\Phi$ is Lipschitz. At an intermediate pose prescribe
$$
 h_\theta(Y)=(1-\theta)\big(A_R-d(Y-Y_0)\big)+\theta h_*.
$$
Its slope in $Y$ is exactly $-d_\theta$. The outer plane holds
on $B$, and the inner plane holds at every point where it held
before, with positive margin for $\theta>0$. For the inner plane
the loss from interpolating $F=\sqrt{1+c^2+s^2}-1$ is at most
$\theta(1-\theta)|(c,s)-(c_*,s_*)|^2/2=O(\theta s^4)$, by the
Hessian bound. This is absorbed by the margin at the completed
end. In particular every originally full first row stays full.

The partial tests involve heights as well. Let $Y_\theta$ denote
the middle coordinate form of the interpolated frame, ignoring
additive constants. With $a,v$ fixed, $c$ is the independent
parameter and $s=v-ac$. At zero the derivative of the middle
row with respect to $c$ is $-e_x$. Thus uniformly on bounded
material sets
$$
   \partial_c (Y(b)-Y(b'))=x(b')-x(b)+o(1)                       \tag{2}
$$
as the frame tends to $p$, with the arguments on the left in the
moving frame. In checking the new height inequalities we always
use the actual height extrema of $B$ in that frame.

We distinguish two favorable changes.

* **Increasing $c$** is used on $d<0$. The first row is already
  full on $B$ with the chosen old outer position. Indeed any
  omitted inner inequality at a partial pose is at
  $y\le 1+O(|s|)$, and there
  $P_R(y)=F_R-A_R+d(y-Y_0)\ge\gamma s^2/2$ since $Y_0>1$.
  Apply (1). For the second row the transverse forms stay fixed.
  Its partial condition uses $Y(b')-Y(b)\le1$ for every upper
  witness $b'$ when $b$ violates its transverse inner plane.
  The only possible limiting obstruction has $b$ on
  $z=1,\ y=H-1$ and $y(b')=H$. If this threshold is empty
  or $u<\min T$, the condition remains true throughout the
  change. In the nonempty case the derivative in (2) for this
  difference tends to $u-x(b')<0$.
* **Decreasing $c$** is used on $d>0$. For the second row the
  same check works when $u>\max T$. For the first row any newly
  failed inner plane was already failed. Its height test uses
  $Y(b)-Y(b')\le1$ for every lower witness $b'$. The only
  possible limiting obstruction has $b$ on $x=0,\ y=1$ and
  $y(b')=0$. If the first threshold is empty or $\min L>0$,
  there is no failure. In the nonempty case the derivative in
  (2) tends to $x(b')>0$ and $c$ is decreasing.

For precision, a contrary sequence in either case has a material
pair satisfying the old height inequality and violating the
new one, since the transverse violation persists back to the
old pose. The old and new forms converge to the same form at
$p$, so the limiting difference is one. The transverse violation
and the full widths at $p$ put the first point at the specified
transverse face. The old height bound relative to the actual
extreme puts it at the indicated threshold and the other point
at the extreme. The derivative sign on the whole shrinking
segment contradicts the change of height. This proves uniform
validity for all sufficiently close poses in the stated cases.

## Extending the outer line

Suppose either favorable change is possible. Put $\epsilon=-1$
for the first case ($d<0$) or $\epsilon=1$ for the second
($d>0$). Make the change only on $\epsilon d>0$ and only when
$A_R<\gamma s^2/8$. Choose a continuous interpolation weight
on the punctured local trace with these support restrictions,
equal to one if $\epsilon d>0$, $A_R\le\gamma s^2/16$,
$A_R/|d|\le\eta$ and $R$ is sufficiently close to $p$.
Here $\eta>0$ is any fixed small number. For instance multiply
cutoffs in the rotation distance, $A_R/s^2$ and $A_R/|d|$,
tapering the last one to zero at $2\eta$. Set the weight to
zero at $d=0$. This is continuous off $p$ since $A_R>0$ there
by freeness. The new frames and positions are continuous also
at $p$, since the changes tend to zero. Near $p$ neither mark
is involved.

On the line $x=1,\ q=0$, the original outer inequality reads
$d(y-Y_0)\le A_R$. On the short segment
$y=Y_0+\epsilon l$, $0\le l\le l_0$, it still holds for
$\epsilon d\le0$. For the unfavorable old inequality with
$\epsilon d>0$, either the weight is one, or in the inner
rotation neighborhood $A_R/|d|$ is bounded below by
$\min(\eta,\gamma/(16C))$ since $|d|\le Cs^2$. Thus the
new affine position is nonnegative on the segment after choosing
$l_0$ sufficiently small. On any remaining compact annulus
away from $p$, the old position at $Y_0$ is strictly positive
and so is every interpolated one. All other tests are strict
at $o$ for the unchanged compact family away from $p$, and
uniformly strict near $p$ except for this one outer plane.
The latter assertion uses $0<Y_0<H$, $0<z(o)<1$ and the
other end of the first row being a unit away. Shrinking
the changing neighborhood first and $l_0$ afterwards preserves
all those inequalities. Retain the height bounds at the
extrema of $B$, so adjoining material there does not disturb
any previously checked gate.

This segment and a small box of positive volume on its inward
side attach to $B$ and are feasible for the changed trace.
More explicitly, at a point in the segment other than $o$,
a small displacement in $-e_x$ gives strict slack on all
nearby first-row outer planes and preserves the other tests.
The segment and the displacement can be included, followed
by a closed ball in the strict region. Choose the displacement
and ball small enough to miss $B$ there, by uniqueness of $o$
on $x=1$ and closedness. The new compact connected material
still has diameter below $M$. The connected rotation trace
with its original labels on the source gives a relaxed passage
by the usual support placements and switch intervals.
The volume gain contradicts maximality.

Hence the first favorable change is impossible, proving 1 and 2.
The second is impossible as well, proving 3. No finite number
of changes of label was assumed. The argument leaves the case
of non-strict height derivative signs open, in particular when
the other threshold projects into the interval of top contacts.
