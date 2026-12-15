# A local completion of one row rules out a transfer obstruction

Use the closed lower and upper labels $A,D$,
$K=A\cap D$, and the connected compact trace $S$ of the
[rotation tests](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
Suppose both labels are regular in the sense of
[the local analysis](LOCAL_GEOMETRY.md#why-the-lemma-applies-to-a-label).
Color rotations by whether a finite chain of paths in the two
labels reaches them from the entrance mark. The color is constant
on each connected component of either label. If there is no chain
to the exit mark then some $p\in S\cap K$ is approached by switches
in $S\cap K$ of the opposite color.

At this same $p$, use world coordinates and the following sets
of ordered differences:
$$
  X=\{r-s:x_r-x_s=1\},\qquad Z=\{r-s:z_r-z_s=1\},\qquad
  X_>=\{r-s\in X:y_s>y_-+1\},\qquad
  Z_<=\{r-s\in Z:y_r<y_+-1\}.
$$
The subscripts $>, <$ indicate the actual endpoint restriction
before taking differences. Both widths at $p$ are one by the
[transfer contacts](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#contacts-on-opposite-faces).
Say that a set $Y$ straddles height zero strictly if some of its
differences have positive $y$ coordinate and some negative.

**Theorem.** At this limiting switch the following implications hold.

* If $X,Z$ both straddle strictly, then
  $e_x\in\operatorname{conv}X$ **and** $e_z\in\operatorname{conv}Z$.
* If $X_>$ straddles strictly, then $e_x\in\operatorname{conv}X$.
  If $Z_<$ straddles strictly, then $e_z\in\operatorname{conv}Z$.
* If $X$ straddles strictly but $e_x\notin\operatorname{conv}X$,
  there are opposite-color switches arbitrarily close to $p$
  whose $x$ row is **exactly** its row at $p$. These switches
  need not be on $S$. The corresponding conclusion holds for $Z$
  and its row.

In the first conclusion the two height ranges on each pair of
opposite faces of the convex hull must do more than overlap. Their
projections onto the plane perpendicular to the common normal must
intersect. In particular the hull has two perpendicular unit chords
in the two row directions, which need not meet each other. These
are requirements for a failure of finite passage when the label
components are regular. No assumption on the volume is used.

## A topological lemma

Suppose two compact labels $A,D$ in a metric space have only finitely
many components of diameter at least any given positive number.
Use any two colors constant on components of each label.
Let $p$ be a switch of $S$ approached by switches in $S$ of the
opposite color. There cannot be a continuous map
$$
            f:A\cap O\longrightarrow D
$$
on a neighborhood $O$ of $p$ such that every switch in $A\cap D\cap O$
belongs to the same **component of $D$** as its image. The map
need not fix the switch itself, or preserve any colors off the
switches.

Here and below an opposite-color point approaching $p$ in a label
has its entire component shrinking to $p$. Otherwise a subsequence
would stay in one of finitely many large components, a closed set
containing $p$. Shrink $O$ to an open ball. Take an opposite-color
switch $q$ of $S$ so near $p$ that its component $H$ in $D$ lies
in $O$ and every component of $A$ meeting $H$ is contained in $O$.
For this last assertion first choose a smaller neighborhood where
every $A$ component of the other color lies in $O$, and then take
$H$ inside it.

In a compact metric space two compact sets meeting no common
component admit disjoint clopen parts covering the space and
containing the two sets separately. This follows because the
component of a point is the intersection of its clopen neighborhoods,
using compactness twice. Thus split $A$ into compact pieces $U,V$
with $H\cap A\subset U\subset O$ and $H\cap V=\varnothing$.
Next split $D$ into compact pieces $J,L$ with $q\in J$ and
$J$ missing $V$ and $p$. This is possible since $H$ misses
$V$ and $p$. At points of $U\cap D$, membership in $J$ is equivalent
to membership of the image in $J$. The two compact sets
$$
     J\cup(U\cap f^{-1}J),\qquad L\cup V\cup(U\cap f^{-1}L)
$$
therefore cover $A\cup D$ disjointly. They separate $q,p$ in $S$,
which is impossible.

We will also use two extensions of this argument.

1. A closed correspondence on $A\cap O$ with nonempty fibers lying
   in single components of $D$ is enough, if at each switch the
   fiber is in that switch's component of $D$. Over compact $U$,
   project the portions of its graph in $U\times J$ and $U\times L$.
   The two projections are disjoint compact sets covering $U$.
2. Suppose the map is defined only on a relatively closed part
   $E$ of $A\cap O$ containing every switch there, and the image
   of its relative boundary has the color of $p$. In choosing $J$
   exclude also the image of this boundary intersected in the
   domain with $U$. The excluded compact set misses $H$. Now
   $U\cap E\cap f^{-1}J$ is clopen in $U$. Indeed it is compact,
   relatively open in $U\cap E$, and misses the boundary of $E$
   in $A\cap O$. Use its complement in $U$ in the second part of
   the separation. Again there is a contradiction.

## Row coordinates and a strict completion

We prove the assertions involving $X$ first. Pull nearby rotations
back to the frame at $p$. Write their unit rows as
$$
 n_x=\frac{(1,c,u)}{\sqrt{1+c^2+u^2}},\qquad
 n_z=\frac{(-v,a,1)}{\sqrt{1+a^2+v^2}} .
$$
Orthogonality is exactly $v=u+ac$; the remaining row is $n_z\times n_x$.
In this chart $p$ has all four parameters zero. The full $x$ width
condition is
$$
        d_x+c d_y+u d_z\le\sqrt{1+c^2+u^2}                       \tag{1}
$$
for every material difference in the frame at $p$. In particular
for $d\in X$ this gives $c d_y+u d_z\le(c^2+u^2)/2$.
The full $z$ condition gives $a d_y-v d_x\le(a^2+v^2)/2$
for $d\in Z$.

Assume $X$ straddles strictly and $e_x\notin\operatorname{conv}X$.
Strict separation in the plane of the $x$ face gives numbers
$k\in\mathbb R$, $\sigma\in\{-1,1\}$ with
$$
              k d_y+\sigma d_z<0\qquad(d\in X).                 \tag{2}
$$
Indeed the coefficient of $d_z$ cannot vanish by strict straddling.
The inequalities are uniform by compactness.

Near $p$ the full $x$ test implies $|c|\le C|u|$, by using two
fixed differences of opposite height signs in (1) and absorbing
$c^2/2$. Also $\sigma u>0$ unless $c=u=0$. Otherwise divide (1)
on $X$ by $|u|$ along a contrary sequence and take a limit, giving
$k' d_y-\sigma d_z\le0$ for a bounded limiting coefficient $k'$.
Adding (2) would give a strict common height sign. Since
$v=u+ac$, after shrinking the chart we have
$$
       |c|\le 2C|v|,\qquad \sigma v>0\quad\text{or}\quad c=u=v=0
                                                                    \tag{3}
$$
at every nearby switch.

Given an allowed $z$ row with $\sigma v>0$, keep it fixed and set
$$
                  c_0=k|v|,\qquad u_0=v-a c_0 .                 \tag{4}
$$
The new $x$ width is at most $1-\eta |v|$ for a fixed $\eta>0$
and all sufficiently small rows of this kind. In fact the first
order change for $d\in X$ is $|v|(k d_y+\sigma d_z-a k d_z)$
in the unnormalized row. The same strictly negative bound after
division by $|v|$ holds on a fixed neighborhood of $X$ among the
compact set of differences. On its complement there is a uniform
initial gap. Normalization preserves the bound, after decreasing
$\eta$ if necessary. Thus (4) completes the given row to a switch.
For $v=0$ use $c_0=u_0=0$.

Every switch sufficiently near $p$ is joined to its completion
inside $K$. Interpolate linearly from $(c,u)$ to $(c_0,u_0)$,
holding $a,v$ fixed. Orthogonality persists. The function
$w(c,u)=\sqrt{1+c^2+u^2}$ has Hessian bounded above by the identity.
Its deficit below the linear interpolation is at most
$\theta(1-\theta)|(c,u)-(c_0,u_0)|^2/2$ at interpolation weight
$\theta$ on the completion. This is $O(\theta |v|^2)$ by (3).
The left side of (1) is linear along the segment and has a margin
of at least $\eta|v|$ at the far end. Hence (1) holds all along
the segment. When $v=0$ no interpolation is needed by (3).
This check is important since merely interpolating two allowed
normalized rows can lose width.

## Applying the completion

If $Z$ also straddles strictly, the full $z$ test gives
$|a|\le C'|v|$ near $p$. On $A$ the full $z$ test always holds.
Use (4) on $A$ for $\sigma v\ge0$ and send the remaining portion
of $A$ to $p$. The result is continuous since $v=0$ on this label
forces $a=0$, and its image lies in $K\subset D$. On switches it
preserves components by the interpolation argument. This contradicts
the topological lemma.

If $X_>$ straddles strictly, two fixed witnesses in $X_>$ with
strict height signs have their companion gate differences strictly
above one, even in a neighborhood of $p$. On $A$ this forces (1)
for those witnesses. The proof of $|c|\le C|u|$ therefore works
on $A$ and so does the sign argument. For that argument only
the two chosen witnesses are needed since (2) holds on both.
Thus $\sigma v\ge0$ on $A$, and the completion works continuously
on all of it near $p$, without any assumption on $Z$.

Finally assume just the strict straddling of $X$ and the failure of
$e_x\in\operatorname{conv}X$. Use (4) on the relatively closed part
$E$ of the local $A$ with $\sigma v\ge0$. It contains all switches
there by (3). On its boundary $v=0$, so the image consists of
switches with $n_x=e_x$ exactly. If a neighborhood of $p$ contained
only switches of its own color among those with $n_x=e_x$, we could
shrink the chart so that the images of the boundary all had that
color. Extension 2 of the topological lemma rules this out.

Use the proper reversal of the two turns,
$(x,y,z)\mapsto(-z,-y,-x)$ followed by translation, for all the
corresponding $Z$ assertions. The ordered differences and the signs
at the inner ends are reversed as required. This proves the theorem.

### Consequences for the exceptional one-axis sequence

In the last case of the theorem take a sequence of opposite-color
switches with $n_x=e_x$ and $n_z=(0,a_j,1)/\sqrt{1+a_j^2}$.
After passing to a subsequence the $a_j$ are nonzero of fixed sign.
For every $d\in Z$, (1) in the other row gives
$\operatorname{sign}(a_j)d_y\le0$ in the limit. The
[restricted overlap](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#contacts-on-opposite-faces)
therefore forces an equality of extreme heights. In particular at
least one of the two full height overlaps is non-strict. Along
the shorter axial arc from $p$ to each of these switches there must
be a failure of the upper label. Otherwise the entire arc joins
the two colors. Since $x$ is fixed, this failure involves a
strictly protruding $z$ point whose distance below the maximum
height also exceeds one. In particular the set of allowed values
of the single slope $a$ on this axis for the upper label has
infinitely many distinct components approaching zero.

Even when both height overlaps are strict, the conclusion about
convex hulls permits aligned contacts. Thus this result narrows
the transfer alternative without ruling it out. It does not
exclude the [single-label obstruction](EDGE_BALANCE.md).

## Formal scope

[TransferLift.lean](TransferLift.lean) proves the topological lemma
for an ordinary continuous map in arbitrary metric spaces. The two
extensions, the row completion, and its application to the corridor
are written proofs. Build [SwitchBoundary.lean](SwitchBoundary.lean)
first.

```sh
d=research/orourke-3d-sofa/attainment
lake build ConjectureLab.Orourke.RemoteLabelPaths
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/SwitchBoundary.olean "$d/SwitchBoundary.lean"
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/TransferLift.olean "$d/TransferLift.lean"
tmp=$(mktemp -d)
lake env leanexport TransferLift -- OrourkeSofa.SwitchBoundary.no_transfer_lift > "$tmp/lift.ndjson"
bin=$(lean --print-prefix)/bin
"$bin/leanchecker" --from-export "$tmp/lift.ndjson"
"$bin/lean4lean" --import "$tmp/lift.ndjson"
```
