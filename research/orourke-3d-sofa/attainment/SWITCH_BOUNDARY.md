# Exact limiting contacts on both transfer boundaries

Use the two labels $A,D$, their intersection $K$, the connected compact
trace $S$, and the reachability colors in
[the local geometry argument](LOCAL_GEOMETRY.md#second-alternative-transfers-between-regular-labels).
Assume both labels are regular in the sense used there, and that no
finite chain of paths in the labels joins the two marks.

## A stronger choice of switches

There is a point $p\in S\cap K$ such that each of
$$
   E_X=(S\cap D)\cap\overline{S\setminus D},
   \qquad E_Z=(S\cap A)\cap\overline{S\setminus A}
$$
has points of the color opposite to $p$ in **every** neighborhood
of $p$. Thus one can use switches on the actual boundary with the
respective single-label region, not just nearby rotations in that
region. Both sets are closed subsets of $S\cap K$.

Indeed the [finite joining lemma](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#compact-labels-and-a-finite-joining-lemma)
gives a limit $p$ of opposite-color switches $q_j$ in $S\cap K$.
The components of $q_j$ in both labels shrink to diameter zero.
Otherwise one closed component would recur on a subsequence and
contain $p$, impossible since the color is constant on the component.

Neither label contains all of $S$, since its components are path
connected. The component of $q_j$ in $S\cap D$ meets $E_X$ by
boundary bumping. More explicitly, a component missing the closed
set $\overline{S\setminus D}$ would have a relatively clopen
neighborhood in $S\cap D$ missing that closed set. This neighborhood
would then be a nonempty proper clopen subset of $S$. The points
thereby obtained on $E_X$ have the same color as $q_j$ and converge
to $p$. Interchange the labels for $E_Z$.

## Two directions with specified exposed pairs

Use the notation $X,Z,X_*,Z_*$ and extreme heights $y_-,y_+$ at $p$
from [the face comparison](LOCAL_GEOMETRY.md#a-common-angular-velocity).
Write
$$
  L_X(d)=b d_z-c d_y,\qquad L_Z(d)=a d_y-b d_x
$$
for an angular direction $(a,b,c)$ in the frame at $p$.
There is a unit direction $u_X=(a,b,c)$ such that
$$
 \max_X L_X=0,\qquad \max_Z L_Z\le0,\qquad
 L_X(r-s)=0\quad\text{for some }r-s\in X,\quad y_s\le y_-+1. \tag{1}
$$
There is also a unit direction $u_Z$, possibly different, such that
$$
 \max_X L_X\le0,\qquad \max_Z L_Z=0,\qquad
 L_Z(r-s)=0\quad\text{for some }r-s\in Z,\quad y_r\ge y_+-1. \tag{2}
$$

For (1) take the switches $p_j\in E_X$ above. At each switch the $x$
width equals one by continuity, since in $S\setminus D$ it is greater
than one. Also at least one $x$ minimizer has height at most one above
the minimum. Indeed every $x$ minimizer in $S\setminus D$ satisfies
that bound by the lower gate, and one can take a limit of minimizers.
Use that minimizer and any $x$ maximizer at $p_j$. Pass to limits of
the points and of the unit angular directions from $p$ to $p_j$.
Every fixed full-width pair at $p$ has nonpositive derivative toward
the switches. The selected pair has nonnegative limiting derivative,
because it ends exactly at one and started at most one. Thus the
limiting pair gives equality and satisfies the height restriction.
The other boundary gives (2) by the same reasoning with a high
$z$ maximizer.

For $u_X$ with $b=0$ and $c\ne0$ one gets a common height **exactly**
$y_-+1$ at touching extreme heights of the two $x$ faces, for either
sign of $c$. For $c>0$ the order is $y_r\ge y_s$ on $X$.
The restricted overlap in [the transfer balances](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#contacts-on-opposite-faces)
already forces $\min y(X^+)=\max y(X^-)\ge y_-+1$.
The equality pair of (1) has low $s$, proving the opposite bound.
For $c<0$ use $\max y(X^+)=\min y(X^-)$ and the same two comparisons.
For $u_Z$ with $b=0$ and $a\ne0$ the corresponding common height
is exactly $y_+-1$ for either sign. These assertions concern the
separately selected directions. They do not combine the two
equalities into one direction.

## Restricted pairs strictly beyond the edge

The strict height versions
$$
 X_{>}=\{r-s\in X:y_s>y_-+1\},\qquad
 Z_{<}=\{r-s\in Z:y_r<y_+-1\}
$$
are understood as images of the indicated pairs. For each row the
closed convex hull of its strict differences cannot have the row
unit vector in its interior relative to the row plane $d_i=1$.

For example take rotations in $S\setminus D$ approaching $p$.
Write the new $x$ row in the old world frame as $n_j\to e_x$.
It is different from $e_x$ since the $x$ width exceeds one.
The unit displacement $(n_j-e_x)/|n_j-e_x|$ has a subsequential
limit $t$ of length one perpendicular to $e_x$. For every fixed
pair in $X_{>}$ the companion remains strictly above one, so
$n_j\cdot(r-s)\le1$. Hence $t\cdot d\le0$ for every $d\in X_{>}$.
The limiting linear functional cuts the row plane through $e_x$.
Interchanging the rows and using $S\setminus A$ proves the other
claim. This argument remains valid when the full angular displacement
to the single-label poses is of a larger order than the row displacement.

## Verification and limitation

[SwitchBoundary.lean](SwitchBoundary.lean) proves the common limit
on both boundaries in an arbitrary metric space. The subsequent
width and height arguments concern the specific geometry of the
sofa. The conditions are necessary for accumulating transfers.
A common limit point of the boundaries alone is compatible with a
single ordinary transfer.

```sh
d=research/orourke-3d-sofa/attainment
lake build ConjectureLab.Orourke.RemoteLabelPaths
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/SwitchBoundary.olean "$d/SwitchBoundary.lean"
tmp=$(mktemp -d)
lake env leanexport SwitchBoundary -- OrourkeSofa.SwitchBoundary.both_boundaries > "$tmp/switch.ndjson"
bin=$(lean --print-prefix)/bin
"$bin/leanchecker" --from-export "$tmp/switch.ndjson"
"$bin/lean4lean" --import "$tmp/switch.ndjson"
```
