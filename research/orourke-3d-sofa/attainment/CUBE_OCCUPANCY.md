# How much of two adjacent cubes can be occupied?

Let $B$ be compact and connected with a connected marked rotation
trace as in [Two cubes](TWO_CUBES.md). Let $Q_+,Q_-$ be unit cubes
with one common axis direction $n$. Their intervals along that
axis are $[0,1]$ and $[-1,0]$ with a suitable choice of origin.
The two transverse squares may be translated and rotated independently.

**Proposition.**
$$
                    |B\cap(Q_+\cup Q_-)|\le 1.914 .
$$
The occupied pieces need not be connected. This matters for applying
the bound after discarding some material. The entrance tube, the
wall placements and the connectedness argument below all use $B$.

We use the square projection estimates and the excluded-length
inequality (3) of [Two cubes](TWO_CUBES.md). Here we also estimate
the loss in the cube with the smaller radial offset. All terminating
decimals are rational. The [scalar check](cube_occupancy_check.py)
verifies the constants.
[CubeOccupancy.lean](CubeOccupancy.lean) independently checks the
center comparison, the two loss budgets, the center height estimate,
the sloping tail inequality and the last two cases. The projection
laws, the integral bounds and the existence of the diagonal are
geometric inputs to these scalar lemmas.

## Information from the slabs

Suppose the proposition fails. Write $\delta_i=|Q_i\setminus B|$.
Then $\delta_++\delta_-<.086$. Write $C_i$ for the centers and
$d=C_+-C_-$, so $n\cdot d=1$. A compatible slab is any unit slab
containing $B$.

In either cube let $a$ be the largest absolute component of a unit
projection direction in its own frame, and $q=\sqrt{1-a^2}$.
The centered projection law is $aU_0+qZ$ for an independent uniform
$U_0$ on $[-1/2,1/2]$ and a unit projection $Z$ of a centered
uniform unit square. Its density in the square calculation satisfies
$$
             f_Z(z)\ge \min(1,\sqrt2-2|z|)\quad (|z|\le .304).
$$
Indeed the sloping expression $(h-|z|)/(2h^2-1/2)$ in that
calculation decreases up to $h=1/\sqrt2$, since
$2(h-|z|)^2+1/2-2|z|^2>0$. The plateau has density at least one.

Every supporting half-space containing $B$ contains both centers
at inward distance greater than $.38$. The probability above $.38$
in the centered cube projection is
$a^{-1}\mathbb E(qZ+a/2-.38)_+$ since $q/\sqrt2<.38+a/2$.
For $a\ge .92$ Jensen gives $(a/2-.38)/a>.086$. Otherwise
restricting to $Z>0$ gives the lower bound
$(.235q+a/2-.38)/(2a)>.086$ by (1) of the earlier note and
concavity of $.235\sqrt{1-a^2}+.328a$ on $[1/\sqrt3,.92]$.
Thus each center's distance $\tau_i$ from a compatible midplane
is less than $.12$. Applying Jensen to the nearer wall, now at
distance $1/2-\tau_i$, gives the additional bound
$$
                  \tau_i\le a_i\delta_i+(1-a_i)/2 .                 \tag{1}
$$

For any compatible slab, with $q_i$ computed in each cube frame,
$$
\begin{array}{c|ccc}
       q_i\ge    & .24 & .07 & .025\\ \hline
       \delta_i> & .043 & .015 & .005
\end{array}                                                         \tag{2}
$$
The centered slab maximizes the mass by symmetry and unimodality
of the convolution. For $q>0$ its loss is at least
$$
    (q/a)\mathbb E(|Z|-t)_+
       \ge (q/a)(.235-t+.88t^2),\qquad
    t=q/[2(1+a)]\le .26 .
$$
The first expression is exact, by integration in $U_0$. The inequality
uses $f_Z\ge .88$ on $[-.26,.26]$. For each column $(q_0,\delta_0)$,
$t(.235-t+.88t^2)-\delta_0(1/4-t^2)$ is concave and positive at
both ends of $[q_0/4,.26]$. Use $a/q=1/(4t)-t$.

In particular, for every compatible normal $m$,
$$
           |m\cdot n|<.24\quad\text{or}\quad
           |m\cdot n|>\sqrt{1-.24^2}>.97 .
$$
Otherwise both cubes would lose more than $.043$. Only in the
large alternative do we use $a_i>.97$ for **both** cubes.

## Finding the diagonal

Take the connected lower component from the entrance mark to the
overlap, as in the boundary bumping argument of [Two cubes](TWO_CUBES.md).
At entry the $y,z$ directions are compatible normals, and at the
overlap so are $x,z$. At each end the corresponding components
of $d$ have magnitudes below $.24$. Since $|d|\ge1$, the component
contains a pose with $|d_x|=|d_y|=\rho$. At every such pose
$\rho\ge\sqrt{(1-.24^2)/2}>.68$.

Use the normalized walls $x\le1$, $y\ge0$ and the gate
$x\ge0$ or $y\le1$. If the left center were higher, its coordinates
would satisfy $x<.62-\rho<0$, $y>.38+\rho>1$. The excluded
quarter of the inscribed ball has volume $\pi/24>.086$.
Consequently these diagonals all have equal signs. The left center
$C_1$ has $x<.62-\rho$ and the right center $C_2$ has $y>.38+\rho$.
Half-balls show there is material on each of $x<0$ and $y>1$.
Connectedness of $B$ supplies a point $z$ in the central square
in projection to the $x,y$ plane.

If $\rho>2$, project along the transported entrance tube axis.
The two centers differ transversely by at most $.24\sqrt2$ and
the projection of $z$ lies within $.62\sqrt2$ of both projected
centers. Orient the axis toward $C_2$ from $C_1$ in axial projection.
Both its $x,y$ components are positive. The axial coordinate of $z$
lies between those of the centers, since otherwise one of
$z_x-(C_1)_x,(C_2)_y-z_y$ would exceed $.62\sqrt2$ using just
the transverse displacement. The point at this coordinate on
the segment of centers lies within $.62\sqrt2$ of $z$ by convexity.
The form $y-x$ is constant and greater than $\rho-.24$ on
the segment and at most one at $z$. Hence
$$
             \rho\le1+.24+2\cdot .62=2.48,\qquad
             |d|^2\le 2(2.48)^2+.24^2<3.52^2 .
$$

In the large alternative (1) gives
$|m\cdot d|<.086+.03=.116$. Since $d-n\perp n$, this gives
$|m\cdot n|<.116+.24\sqrt{3.52^2-1}<.97$, a contradiction.
Thus every compatible normal satisfies $|m\cdot n|<.24$.

Name the cubes so that $d_x>0$ at entry. Then $d_x+d_y>0$
throughout the component by the exclusion of the opposite diagonal,
so $d_y>0$ at the overlap. Since $d\cdot n=1$ and the two small
components of each vector have magnitudes below $.24$ at the
respective ends, $n_x>0$ at entry and $n_y>0$ at the overlap.
These components dominate the other two there. Connectedness
gives a lower pose with $n_x=n_y$. Relabel to make both positive.

## Loss in the first cube

Use the diagonal coordinates from the earlier proof,
$$
 \begin{gathered}
 p=n_z,\quad \lambda=\sqrt{1-p^2},\quad a=1/\sqrt2,\quad
 e=(1,1,0)/\sqrt2,\quad j=(-1,1,0)/\sqrt2,\quad k=pe-\lambda e_z,\\
 n=\lambda e+p e_z,\quad r=e\cdot z-a,\quad H=j\cdot z,\quad
 R_\sigma=\sigma(e\cdot C_\sigma-a)-\lambda/2,\quad
 H_\sigma=j\cdot C_\sigma\qquad(\sigma=\pm1).
 \end{gathered}
$$
Write $R$ for the larger $R_\sigma$, $R'$ for the other, and
$H_0,H_0'$ for the matching center coordinates. The indices $1,2$
from the previous section are no longer used. We have
$$
       \Delta=R+R'=(p^2-pd_z)/\lambda,\qquad
       R\ge -d_z^2/(8\lambda).
$$
In each cube a uniform sample has
$\sigma r=R_\sigma+pv+\lambda s$ and $H=H_\sigma+h$,
where $(h,v)$ is uniform on a centered unit square along $j,\sigma k$
and $s$ is independent uniform on $[0,1]$. Occupation requires
$\big|H-|r|\big|\le a$.

For either cube, (3) of [Two cubes](TWO_CUBES.md) lower bounds
the missed volume times $\lambda$ by
$$
 \mathbb E[b_1+LZ]_\lambda+\mathbb E[b_2+LZ]_\lambda
              -\mathbb E(-R_\sigma-pv-|H-a|)_+ ,                  \tag{3}
$$
where $[t]_\lambda=\min(\lambda,t_+)$,
$L=\sqrt{1+p^2}$, $LZ$ has the law of $h-pv$,
$b_1=\lambda+R_\sigma-a-H_\sigma$, $b_2=H_\sigma-a-R_\sigma$.
If either $b_i$ is nonnegative, the positive terms give more
than $.117$ since $|LZ|<\lambda$. Otherwise there is no upper
truncation and the minimum at fixed sum occurs at equal offsets.
Putting $x=p^2\le .24^2$, the positive terms therefore always give
at least
$$
         .082-.052x .                                               \tag{4}
$$
Indeed the equal-offset sum is $\mathbb E(|LZ|-a+\lambda/2)_+$.
Restrict to $|Z|>.208$, use (1) of the earlier note,
$L\ge1+.49x$, $1-\lambda\le .508x$ and $a-1/2<.208$.
The lower bound is $.082L-.6(.254-.208\cdot .49)x$.

If $R_\sigma\ge-m$, $|p|\le P$ and $0\le m\le .708P$, $P>0$,
the correction in (3) is at most
$$
 \int_{-.708}^{.708}(m-pv)_+^2\,dv
                 \le (m+.708P)^3/(3P).                             \tag{5}
$$
Integrate the triangle on the full $h$ line and use evenness
and convexity in $p$.

Apply (3) to the cube with offset $R$. First $|d_z|<.24$,
$\lambda>.97$, so use $(m,P)=(.0075,.24)$. Its loss is greater
than $.071$ by (4) and (5). Hence the other cube loses less than
$.015$. By (2) in that other cube, **every** compatible normal
has $q_i<.07$, so $|m_{\rm normal}\cdot n|<.07$ as the large
alternative has been excluded. In particular $|p|<.07$. Also
(1) and $\tau_i<.12$ give $|d_z|<.12+.015+(1-.9975)/2<.137$.
Now use $(m,P)=(.0024,.07)$ with $\lambda>.9975$.
The loss in the first cube exceeds $.081$. Therefore the loss in
the second cube is less than $.005$.

Repeating the slab inference gives, for every compatible normal $u$,
$$
            |u\cdot n|<.025,\qquad
            |u\cdot d|<.12+.005+(1-.9996)/2<.126 .
$$
In particular $|p|<.025$, $\lambda>.9996$ and $|\Delta|<.004$.
At entry the two transverse components of $d-n$ have magnitudes
below $.126+.025$. Since $d-n\perp n$, the length of its transverse
projection is at least $\sqrt{1-2(.025)^2}|d-n|$. Hence
$$
                     |d-n|<.215,\qquad |H_0-H_0'|<.215 .             \tag{6}
$$

## The second cube cannot fit

In the first cube $R\ge-.002$ and (5) is less than $.00011$.
We claim $|H_0-R-\lambda/2|<.095$. The case of a nonnegative
$b_i$ already contradicts the budget. For nonpositive offsets the
sum of the two expectations is convex and even in the discrepancy
$H_0-R-\lambda/2$. Up to discrepancy $.095$ the arguments $-b_i$
have magnitude below $.304$. The density of $LZ$ there exceeds
$.79$ since $L<1.001$. Thus the sum at discrepancy $.095$ is
at least its minimum plus $.79(.095)^2$, by integrating the second
derivatives of the two positive-part expectations. By (4) this
would cost more than $.086$ even after the correction. Combining
the claim with (6) gives
$$
                          H_0'> R+.189 .                            \tag{7}
$$

If $R\le .21$, then $R'\ge-.214$. The correction for the second
cube is at most $1.416(.214+.025\cdot .708)^2<1.416(.232)^2$
by the integral in (5). Subtracting this from (4) gives a loss
greater than $.005$, impossible.

If $R>.21$, restrict the second cube to $.13\le s\le .29$.
Since $\sigma r=-R+\Delta+pv+\lambda s$,
$$
                         |r|\le R-.108 .
$$
Indeed $\lambda\cdot .13-.004-.025\cdot .708>.108$ and
$2R-.29-.004-.025\cdot .708>.108$. By (7) every sample here
with $h>.413$ violates $H\le |r|+a$.

For any square projection, $\Pr(Z>.413)>.05$. In the sloping
part of the law, with support endpoint $h_*=(A+B')/2$ as in
the earlier note, this probability is
$(h_*-.413)^2/(4h_*^2-1)\ge1/4-.413^2$, by completing the square.
On the plateau $A-B'\ge .826$ implies $A>.93$ and the probability
is $1/2-.413/A>.05$. Independence now costs at least
$.16\cdot .05>.005$ in the second cube. This final contradiction
proves the proposition.
