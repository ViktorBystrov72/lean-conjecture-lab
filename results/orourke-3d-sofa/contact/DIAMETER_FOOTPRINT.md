# A diameter-one footprint for a full axial roll

Let $S$ be a compact connected planar sofa with a continuous quarter-turn passage and material coordinates $(s,u)$ in its entrance strip $0\le u\le1$. Let $D$ be a compact convex set in transverse coordinates $(u,v)$ with diameter at most one and with projection $[0,1]$ onto $u$. Define

$$
B=\{(s,u,v):(s,u)\in S,\ (u,v)\in D\}.
$$

This body has a continuous passage through the two perpendicular bends with a full axial quarter-roll between the planar sweeps. It passes $K_4$ whenever the longitudinal span of $S$ is less than $\sqrt{15}$. This gives a weighted planar construction problem.

## The passage and the weight

The projection of $B$ onto $S$ has nonempty interval fibers. Both sets are compact and $S$ is connected. A separation of $B$ would project to two disjoint compact sets covering $S$, since an interval fiber cannot meet both separating sets. Thus $B$ is compact and connected.

Use the given planar passage in the first bending plane. The coordinate perpendicular to that plane stays in a unit interval, since $D$ has diameter at most one. At the end of the first sweep the material $s$ axis points along the middle tube. The material $u$ and $v$ axes can be oriented along $-e_x$ and $e_z$. Rotation about $e_y$ by $\pi/2$ sends them to $e_z$ and $e_x$. The same planar passage in the second bending plane then uses the $s,u$ projection again. At the two seams the coordinate $u$ lies in the required lining strip, using its $[0,1]$ projection and the corresponding sign of the physical coordinate.

At a roll angle $\theta$ each component of the rotated footprint has range contained in an interval of length at most one. Translate that interval's midpoint to the square midpoint. The two support values giving the midpoint depend continuously on $\theta$ by compactness of $D$. This specifies continuous translations for every roll angle, including the seams. Any remaining alignment at a seam is a translation in the convex middle square tube. Conversely, a footprint that fits translated unit squares at every angle of a full quarter-roll has width at most one in every direction, since the two perpendicular square axes sweep all unoriented directions. Its diameter is therefore at most one.

For bends sufficiently far apart, the two compact planar sweeps and the roll can be placed in their respective elbows and the middle tube, with straight translations between them. If the longitudinal span is $L$, then $\operatorname{diam}B\le\sqrt{L^2+1}$. The length-transfer theorem carries the whole passage to $K_4$ when $L<\sqrt{15}$. [Length transfer](../upper/SEPARATION.md#transferring-every-pose)

By Fubini the volume is

$$
|B|=\int_0^1 G_S(u) h_D(u)\,du,
\qquad
G_S(u)=|\{s:(s,u)\in S\}|,\quad h_D(u)=|\{v:(u,v)\in D\}|.
$$

For the centered disk of diameter one, $h_D(u)=2\sqrt{u(1-u)}$. Thus the planar trajectory is tested by a fixed, nonconstant area density across the entrance strip.

## Optimizing the footprint for a fixed planar sofa

Convex hull preserves diameter and enlarges the available sections. For a convex footprint, center its vertical intervals without changing their lengths. For any two section stations $u,u'$, the largest vertical difference between points in the two original intervals is at least $(h_D(u)+h_D(u'))/2$. It follows that the centered intervals still give a set of diameter at most one. Its exact pairwise height constraint is

$$
h_D(u)+h_D(u')\le2\sqrt{1-(u-u')^2}.
$$

The height is concave for a convex footprint, and its two extreme heights vanish because the horizontal width is one. For a piecewise linear profile on a finite mesh, checking the pairwise diameter inequality at all polygon vertices suffices. In fact the diameter of their convex hull equals their largest pairwise distance. This supplies a finite construction test and permits linear optimization of a piecewise linear height against the planar weight.

There is also a finite upper comparison for any such footprint. Cover $[0,1]$ by intervals $I_i$ with disjoint interiors and put $H_i=\sup_{I_i}h_D$. Then $H_i\le1$ and $H_i+H_j\le2\sqrt{1-\operatorname{dist}(I_i,I_j)^2}$. If $g_i$ is an upper bound on $\int_{I_i}G_S$, the volume is at most $\sum_i g_i H_i$. Any nonnegative dual coefficients for these inequalities with column sums at least $g_i$ give an exact rational upper certificate after enclosing the square roots from above.

## Gerver-profile exploration

The numerical test used the moving-corridor path in Romik's Theorem of general ODE solutions and the numerical data in its first table. The coefficient $e_1$ was taken from the symmetry equation $e_1=a_1$. This sign reproduces the four continuous joints to the displayed numerical precision. The sampled planar mask has area about $2.21963$, consistent with an outer sampling approximation to Gerver's $2.21953\ldots$. [Romik, arXiv:1606.08111v3](https://arxiv.org/abs/1606.08111v3)

With fixed Gerver profiles, sampling the axial roll angle, relative longitudinal shift and transverse sign gives a largest volume near $1.76865$, at full quarter-roll and zero longitudinal shift. Optimizing the diameter-one polygon for the full roll gives about $1.77156$ on a 384-interval mesh. These are floating-point experiments. They leave the achieved $1.88802735132234464\ldots$ witness as the stronger lower bound. The construction theorem permits different planar trajectories, with the weighted objective above determining their value. [Achieved construction](../README.md)

Optimizing the planar translation path itself gives only a small further change in this experiment. Starting with the Gerver path, the new objective is the weighted area of the common rotating planar masks. On each material line the section endpoints are a minimum or maximum of affine wall functions, so the active rows give derivatives for the discretized objective. A 27-knot spline with the endpoint placement fixed was optimized first against the circular weight and then against the sampled optimized polygon weight. Rechecking the resulting motions on a finer time and material partition gave estimated volumes $1.77253$ and $1.77400$. This experiment suggests moving away from the separated planar sweeps and testing a spatial motion. The sampled volume estimates are exploratory.
