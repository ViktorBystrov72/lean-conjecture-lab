# A spatial passage from one mirrored half

The corridor has the proper rigid symmetry

$$
T(x,y,z)=(1-z,M+2-y,1-x).
$$

This involution exchanges the entrance and exit arms and preserves the middle square tube. Its linear part is a half-turn about the direction $(1,0,-1)$. Use material coordinates equal to world coordinates at the intended joining pose.

Let $g:[0,1]\to SE(3)$ be any continuous half-passage with $g(1)$ equal to the identity. Suppose a compact connected body $B$ is invariant under $T$, starts in the entrance at $g(0)$, and fits $K_M$ at every pose of $g$. A full passage of $B$ is given by $g$ followed by

$$
h(t)=T\circ g(1-t)\circ T,
\qquad 0\le t\le1.
$$

The joining pose is the identity on both halves. At every pose of the second half, $h(t)B=T(g(1-t)B)\subset K_M$. Its endpoint is in the exit since $T$ exchanges the two arms. This argument applies to arbitrary spatial rotations and translations on the first half.

For a prescribed half-path put $A=\bigcap_t g(t)^{-1}K_M$ with the entrance restriction at $t=0$ and a compact material block. The largest candidate mask for this construction is $A\cap T(A)$. A connected component containing a point and its image under $T$ is invariant under $T$, since $T$ maps components to components. This includes a component meeting the fixed line and also allows components containing paired points away from the line.

For a rational clear length and a lattice preserved by $T$, pair each material cell with its image before testing the first half. A whole-interval wall certificate for both cells gives containment on the reflected half as well. A connected invariant union of those certified cells supplies a volume lower bound. This reduces the continuous certification of a candidate to one half of the actual spatial motion. [Existing interval motion certificate](../Motion.lean)

## A chord restriction at the joining pose

If a $T$-invariant body protrudes in the lower exterior wing at the joining pose, it protrudes in the upper wing as well. For any lower-wing point $p$, the pair $p,Tp$ has axial separation at least $M$. Its midpoint is on the fixed line $y=(M+2)/2$, $x+z=1$, and is excluded by the universal chord lemma. In particular a passing body that uses both wings in this construction must have a nonconvex section in every plane perpendicular to the symmetry axis that contains a lower-wing point. Its paired point has the same coordinate along the symmetry axis, so convexity of that plane's section would include the excluded midpoint. [Chord exclusion](../upper/AXIAL_CHORD.md#the-exact-axial-interval-from-1)

## A first numerical test

One pilot used an incoming orientation that turns the longitudinal axis in the first bending plane and simultaneously unwinds a variable twist about that axis. Its translations were piecewise affine perturbations of a simple yaw-dependent corridor-centered path, with the final pose fixed. The sampled mask was intersected with its $T$ image before estimating the volume. Optimizing this finite family gave about $1.05$ on the coarse sampling and $0.93$ on the denser sampling of the selected candidate, with no sampled exterior-wing volume at the joining pose. The family in this test falls below the existing lower witness. These are exploratory mask volumes. A promising half-path would still require a connected whole-interval certificate as above.
