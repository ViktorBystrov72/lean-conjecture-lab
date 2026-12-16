# A uniform length budget after shortening the corridor

For $4\le M\le6$ and $0<\varepsilon\le1/2$, let $m=M-\varepsilon$. Every compact connected body $B$ with a relaxed passage in $K_M$ has an ordinary passage of the copy
$$
sB,\qquad s=1-\frac{\varepsilon}{M+1},
$$
in $K_m$. The motion has length at most $2+26\delta(N+1)$ in the metric of rotation angle plus the sum of the three absolute translation differences, where
$$
a=(1-s)/2,\qquad \delta=a/48,\qquad n=\lceil8/\delta\rceil,
\qquad N=4(2n+1)^3(8n+1).
$$
In particular the length bound is $O(\varepsilon^{-3})$ uniformly over all relaxed passing bodies and their traces in this range of $M$. The body itself can be used after scaling. A geometric chain gives its entire rigid motion without a regularity assumption on the trace or a semialgebraic approximation to the body.

## Chain of rotations and residual translations

Anchor the material origin at a point of $B$. The [relaxed diameter bound](RELAXATION.md#compactness-and-attainment-for-the-relaxed-problem) puts $B$ in the ball of radius six about the origin. Normalize its original pose continuum by setting the maximum $x$ coordinate of the placed body to one and the minimum $z$ coordinate to zero. The remaining translation $t$ is in $[0,M+2]$ because the material origin belongs to $B$. Write $H$ for the compact connected image of the normalized trace in
$$
X=SO(3)\times[0,M+2],\qquad
d((R,t),(Q,u))=\operatorname{dist}_{\rm ang}(R,Q)+|t-u|.
$$
The angular distance is the principal angle of the relative rotation. A shortest rotation arc and a linear interpolation of the residual translation, run together at constant speeds, give a shortest segment of this product metric.

Cover $X$ by fewer than $N+1$ open balls of radius $\delta$. For each rotation, take a unit quaternion representative and choose the sign so one of its largest absolute components is positive. Divide by that component and regard the result as an input vector with a fixed coordinate one and three coordinates in $[-1,1]$. Normalizing such vectors back to the unit sphere is $1$-Lipschitz within that chart. The differential of normalization has operator norm at most one on the segment of input vectors, where the fixed coordinate is one. Round the three unfixed coordinates to the nearest multiples of $1/n$. The two unit quaternions then differ by at most $\sqrt3/(2n)$. The rotation angle distance is at most $\pi$ times their Euclidean difference, from the unit quaternion angle formula and $\arcsin r\le\pi r/2$ on $[0,1]$. This gives at most $4(2n+1)^3$ centers and angular errors below $4/n$. Include the residual translation grid from zero to $\lfloor n(M+2)\rfloor/n$. That grid has at most $8n+1$ points and error less than $1/n$ in the last coordinate. Thus the total error is less than $5/n<\delta$.

Keep the balls that meet $H$. Join two centers in a finite graph when their open balls meet at a point of $H$. A separation of the graph would give a separation of $H$ by the unions of the corresponding open sets. Hence a simple graph path with at most $N-1$ edges connects the centers for the marked entry and exit orientations and residual translations. Each edge has length at most $2\delta$. Add the two segments of length at most $\delta$ connecting the exact marked points to their centers. Interpolate along the shortest product segments described above. Every point of this curve has distance less than $3\delta$ from some point of $H$. Its product length is at most $2\delta(N+1)$.

## Feasibility at every parameter

For each point $(R,t)$ of this curve use rotation $R$ and translation
$$
b'_x=s(1-x_+(R))+a,\qquad b'_y=st+a,\qquad b'_z=-s z_-(R)+a,
$$
where $x_+,z_-$ refer to the unscaled oriented body $RB$. Apply this rigid pose to $sB$. At a reference point in $H$ this is the [strict embedding](RELAXATION.md#gaining-clearance-by-shortening-the-corridor) into $K_m$: the four outer walls have margin at least $a$, and at least one alternative in each of the two reentrant clauses has margin at least $a$ at every body point.

For two parameter points at product distance $r$, the world position of any fixed point of $sB$ changes by at most $12r$ in the maximum norm. In coordinates $x,z$ this uses $s|p|\operatorname{dist}_{\rm ang}(R,Q)$ for the point and the same bound with $|p|$ replaced by six for the extremum defining the translation. In coordinate $y$ the change is at most $s(6\operatorname{dist}_{\rm ang}(R,Q)+|t-u|)$. Therefore along the whole interpolated curve the coordinate error from some reference pose is less than $36\delta=3a/4$. The same individual wall alternatives as at that reference point still hold. This applies also in the two-wing case.

At the marked first pose the scaled body has $y,z\in[a,1-a]$ and $x\le1-a$. An axial translation of length one to the left makes it a full entry pose, and the intervening segment stays in the lower elbow. At the marked last pose the body has $x\in[a,1-a]$, $y\in[m+1+a,m+2-a]$ and $z\ge a$. A translation of length one upwards gives a strong exit pose. These add at most two to the pose length. The pose map from $X$ has Lipschitz constant at most $13$ in the stated pose metric, since the two support corrections change by at most $6s$ times the angular distance each, and the middle translation changes by $s|t-u|$. This proves the bound. Since $N\le972n^4$ and $n\le9/\delta$, the claimed uniform order follows. The volume of the passing copy is $s^3|B|$.

## Consequence for a maximizing sequence at length four

Suppose $m_j\uparrow4$ and $B_j$ are ordinary passing bodies with $|B_j|\to W(4)$, the relaxed maximum at four. If along some subsequence their normalized curves $(R_j,t_j)$ have lengths bounded by one finite constant, then an ordinary body attains $W(4)$ at length four. Indeed, normalize the material origins and take Hausdorff limits in the fixed radius-six ball. Parametrize the curves on $[0,1]$ proportionally to arclength, supplying a common Lipschitz constant. Arzelà–Ascoli in the compact parameter space gives a uniformly convergent subsequence of these curves. The formulas for $x_+,z_-$ pass to the limit by Hausdorff convergence of the bodies and uniform convergence of the rotations. The wall clauses pass to the limit since they are closed, including the normalized terminal slab tests. The limiting body is compact and connected, and its volume is at least $W(4)$ by upper semicontinuity. Axial slides at the marked ends make it an ordinary passage at four.

Thus if $W(4)>V^*(K_4)$, or if the two suprema coincide but the ordinary supremum is unattained, the normalized lengths in **every** such sequence tend to infinity. The uniform bound above gives one rate available after shortening, while the exact proof would need to control the length at vanishing slack or establish a different limiting argument. Mere control of the rotational length cannot be used as a general local argument, as shown by the [explicit pose-lift example](POSE_LIFT.md#no-continuous-local-lift-and-arbitrarily-long-finite-lifts).
