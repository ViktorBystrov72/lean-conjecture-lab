# Centrally symmetric bodies have volume at most 11/6

The bound $V\le11/6$ applies to any nonempty compact **connected centrally symmetric** body that traverses $K_M$, for $M>1$. The body may have holes, and its center of symmetry need not belong to it. Thus the [certified $K_4$ body](../README.md) is both nonconvex and noncentrally symmetric. The proof for symmetry uses different geometry from the [convex-body proof](REFLEX.md).

## An obligatory union of two cubes

Write $c$ for the moving center. The horizontal projection of the body is contained in the closed lower planar elbow and is connected and centrally symmetric. Its center must satisfy $c_x\ge0$ or $c_y\le1$. Otherwise reflection through the center sends a point with $x\ge0$ to a point with $x<0$, and a point with $y\le1$ to a point with $y>1$. A point satisfying both $x\ge0$ and $y\le1$ would reflect outside the elbow. The two indicated closed pieces of the projection would then be disjoint, nonempty by symmetry, and cover the projection, contradicting connectedness. The outer bounds $c_x\le1$ and $c_y\ge0$ follow by averaging any reflected pair.

At a sufficiently deep entrance pose $c_x+c_y<1$; in the exit $c_x+c_y>1$. Choose a pose where the sum is one and write $c_x=t,c_y=1-t$. The preceding conditions imply $0\le t\le1$. The body's $y$ coordinates are at most $2c_y\le2$ by symmetry and the floor $y\ge0$. Since $M>1$, the upper elbow at $M+1$ has not contributed any point with $z>1$ at this pose. Thus the vertical width is at most one. By symmetry we may use a bounding interval of length one centered at $c_z$.

For $t\ge1/2$ the outer $x,y$ walls and their reflections give both horizontal widths at most $2(1-t)\le1$, hence $V\le1$. For $0\le t\le1/2$, intersect the horizontal elbow with its reflection through the center. In center coordinates the result is exactly the union of the unit squares $[-(1-t),t]^2$ and $[-t,1-t]^2$. In particular the body lies in two unit cubes with centers $\pm(d/2,d/2,0)$, where $d=1-2t\in[0,1]$. Their union has volume $2-(1-d)^2$. If $d\le1/2$ this already bounds the volume by $7/4$.

The moving entrance tube supplies two orthogonal unit slab normals. Reflection symmetry lets us center both bounding slabs on $c$: the largest absolute projection of a centered symmetric set is half its width. Choose a normal with $|n_z|\le1/\sqrt2$. Below, the fraction of a unit cube in this slab is at most $11/12$ for the two centers just found, with $d\ge1/2$. Summing over the two cubes gives $11/6$.

## A comparison of horizontal projections

Let $a\ge b\ge0$ be the absolute horizontal components of the unit normal, $c_0=|n_z|$, and $W=\sqrt{2(a^2+b^2)}=\sqrt{2-2c_0^2}$. In a unit cube centered at the origin, a uniform point has horizontal projection $X=aU+bU'$, with $U,U'$ independent uniforms on $[-1/2,1/2]$. The displacement of a cube center changes that projection by a constant of absolute size at least $d(a-b)/2$. A centered interval captures a nonincreasing fraction as the shift increases, because $X$ has symmetric decreasing density. The same reasoning applies after convolution with the independent vertical uniform.

We claim that for *every* centered horizontal interval, the law of $X$ shifted by $(a-b)/4$ has at most as much mass in the interval as the symmetric triangular tent of full width $W$. This is sufficient: the two opposite shifts have the same mass in each centered interval. The kernel giving a centered unit slab after addition of the vertical uniform is symmetric decreasing, so integrating its superlevel intervals preserves the comparison. With the tent of width $W$ and a vertical uniform of width $c_0\le1/\sqrt2$, the loss is at least $1/12$ by the [two-case tail calculation](REFLEX.md#how-much-of-the-prism-fits-a-unit-slab).

For the horizontal comparison set $x=(a+b)/W$, $y=(a-b)/W$. Then $x^2+y^2=1$, $0\le y\le x$. For an interval of width $tW$, $0\le t\le1$, the missing fraction of the symmetric tent equals $(1-t)^2$. The corresponding missing fraction for the shifted square is
$$
\frac{\sum_{\sigma=\pm1}\big[(x-t+\sigma y/2)_+^2-(y-t+\sigma y/2)_+^2\big]}{2(x^2-y^2)}.
$$
This follows by integrating the sum of two uniforms (equivalently, subtracting the two clipped triangles in a rectangle). The shift in the doubled cutoff is $y/2$. The other possible corner contributions $(-y-t\pm y/2)_+^2$ vanish. At $b=0$ use the limit, since the limiting uniform is nonatomic. Widths $t\ge1$ need no comparison.

## Exact, one-variable arithmetic check

It remains to prove that the last fraction is at least $(1-t)^2$. The finite algebraic reduction below covers every real pair of horizontal coefficients and every cutoff. Put $r=y/(1+x)$, $m=1+r^2$, $p=1-r^2$, so $x=p/m$, $y=2r/m$. Set $u=mt$. For $0<2r<p$ and $0\le u\le m$ the required polynomial inequality is
$$
m^2\sum_{i=1}^4 e_i(k_i-u)_+^2
       -2(p^2-4r^2)(m-u)^2\ \ge\ 0,
\qquad (k_i)=(p+r,p-r,3r,r),\quad (e_i)=(1,1,-1,-1).
$$
The limiting endpoints follow by continuity of the probabilities. On each fixed active pattern $k_i\ge u$ the left side is a quadratic $Au^2+Bu+C$. There are six possible upper subsets of the partial order of the four $k_i$. The minimum on each subinterval occurs at $u=0,m$, one of the $k_i$, or $u=-B/(2A)$ with $A>0$. Substituting these seven candidates and clearing positive denominators leaves 42 systems of polynomial inequalities in **one** real variable $r$. [central_order.py](poses/central_order.py) tests for a negative value in each system by real-closed-field decision. All 42 are unsatisfiable. With Python and the open-source Z3 bindings, run

```sh
python3 results/orourke-3d-sofa/upper/poses/central_order.py
```

The overall bound uses exact polynomial comparisons and the continuous passage. An [independent cube-slab enclosure](LONG_CHORD.md) derives $46/25$ by a separate calculation.

## A quantitative asymmetry consequence

If the Hausdorff distance between $B$ and its reflection through a proposed center is at most $e$, take their union and connect the two compact connected pieces by a shortest segment and its reflection. This produces a centrally symmetric connected superset inside the closed $e$-neighborhood of $B$. Along a passage of $B$ its images stay inside the $e$-enlarged corridor. Each of the three arms of the enlarged corridor fits, after uniform scaling by $1/(1+2e)$ and shifting each coordinate by $e/(1+2e)$, in the corridor with clear length $(M-2e)/(1+2e)$. Axial extensions give the endpoint placements. For $M=4$ and $e\le1/209$ the rescaled length exceeds one. Hence $V\le(11/6)(1+2e)^3$. At $e=1/209$ this is strictly less than $1037178769323/549755813888$, by multiplication of integers. A body matching the current lower bound is therefore farther than $1/209$ in Hausdorff distance from its reflection through **every** point.
