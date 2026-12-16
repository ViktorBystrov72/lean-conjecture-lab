# A finite interval test for deforming the whole body

Let $B$ have a relaxed passage through $K_4$ with compact connected rotation trace $F$ and marked terminal rotations. Fix the material axis $e$ of its entrance square tube. In the event that $|B|>V^*(K_4)$, at most **five** unit-wall contacts must cover a common material-axis interval by their endpoint projections. The interval has length at least $2\sqrt{14}-\sqrt{33}$. Each contact has cost $1/|n\cdot e|$, where $n$ is its material normal. The total cost of the cover is at most $36/7$.

The proof gives a converse test for a particular trace. If the required cover is absent, a deformation of the form
$$
p\longmapsto (1-t)p+t\Phi(e\cdot p)e
$$
gives ordinary continuously passing bodies of volumes approaching $|B|$. The map is injective and moves the entire connected body. The conclusion permits infima of opposite-wing height gaps equal to four.

## The contacts and their axial intervals

Use the branch tests of [the deformation argument](STRESS.md#testing-a-deformation-at-all-orientations), with the following selection rule for the compact active contact space. In each brace prefer any originally nonpositive width entry to a height entry. Retain a zero height branch in a test involving a width test only if its label is a limit of labels where every width entry of that brace is strictly positive. This applies to the individual lower and upper elbow height tests as well as the opposite-wing height test. Height tests at the marked ends are singletons and remain in the list. Retain all zero width branches of active braces. The total height test has uniform slack by the diameter bound.

This selection preserves the sufficient condition for strict descent. If a deformation failed to make all brace minima strictly negative, take a sequence of offending labels at deformation sizes tending to zero. At each original label choose a nonpositive branch by the indicated rule. On a subsequence its branch type is fixed. At the limit the chosen branch is zero and all others are nonnegative. If the chosen branch is a height branch with width alternatives, its label also passes the closure condition. Thus a strictly negative derivative on all retained contacts gives uniform strict margins after a sufficiently small deformation, by compactness and the uniform first-order branch expansion.

One can also specify the choice among nonpositive width branches, and retain only limits of the chosen labels. The same argument works for that smaller contact set. Choices can differ on different compact phases of a trace, with their limits retained on both sides of a shared endpoint. In particular, if the whole body fits the lower perpendicular slab on a phase, choose the $z$ branch for every opposite-wing brace throughout that phase. One can choose the $x$ branch in the upper perpendicular slab. The cover condition is necessary for every such choice if a relaxation gap exists.

Write $C_+$ for unit-wall contacts, where $n\cdot(a-b)=1$, and $C_-$ for opposite-wing height contacts, where $n\cdot(a-b)=-4$. Here $a,b$ are the ordered material endpoints of a branch and $n=R^Te_j$ its unit normal. Put $s(p)=e\cdot p$, and write $I_c=[\min(s(a),s(b)),\max(s(a),s(b))]$. If $C_-$ is empty, uniform contraction gives strict margins. Otherwise set
$$
J=\left[\max_{c\in C_-}\min(s(a),s(b)),\
         \min_{c\in C_-}\max(s(a),s(b))\right],
\qquad m=\min_{c\in C_-}|n\cdot e|.
$$
For each opposite-wing height contact, $|a-b|\ge4$, and its transverse separation in the entrance material tube is at most $\sqrt2$. Hence its axial span is at least $\sqrt{14}$. The full axial span is at most $\sqrt{33}$ by the [diameter theorem](../upper/CHORD_YAW.md#a-diameter-bound-from-the-corner-contact), which also applies to relaxed passages. Consequently $J$ has positive length at least $2\sqrt{14}-\sqrt{33}$, and $I_c$ contains $J$ for every $c\in C_-$. Moreover
$$
(n\cdot e)(s(a)-s(b))\le-4+\sqrt2<0 .
$$
Every negative contact is a limit of rotations with genuine simultaneous opposite protrusions in $K_4$. At each of those rotations connectedness of $B$ supplies core points at both inner heights. The [bridge inclination estimate](../upper/WING_SPAN.md#inclination-at-a-bridge) gives $|R e\cdot e_y|\ge7/9$. Since $n=R^Te_y$ at these height contacts, it follows that $m\ge7/9$.

For a nondegenerate interval $I_c$ of an ordinary contact use it in the cover if
$$
k_c=\operatorname{sgn}(s(a)-s(b))\,n\cdot e>0.
$$
Its cost is $1/k_c$. It will be convenient to allow a point interval in finite tests, with cost $1/|n\cdot e|$ when $n\cdot e\ne0$. Equivalently one may attach a sign $\sigma\in\{-1,1\}$ to every ordinary contact interval, require $\sigma(s(a)-s(b))\ge0$, and take $k_c=\sigma n\cdot e>0$. Point intervals can be discarded from any finite cover of the positive-length closed interval $J$. The finite union of the nondegenerate closed intervals would otherwise leave an open subset of $J$ to be covered by finitely many points.

## Distributing an axial deformation

Assume that $J$ admits no finite cover by the indicated ordinary contacts of cost at most $4/m$. There is a finite increasing list of test points in the interior of $J$ whose minimum cover cost already exceeds $4/m$, allowing $+\infty$. Indeed, if the costs on ever finer finite grids had infimum at most $4/m$, take covers with total cost at most $4/m+o(1)$. All individual costs are at least one, so for fine grids each cover uses at most five intervals. Extract a subsequence with a fixed number of signed labels. Their ordinary branch data lie in a compact space, and the positive $k_c$ stay bounded away from zero since the costs are bounded. The limiting intervals cover $J$ by density of the grids and closedness, and their total cost is at most $4/m$. The convention for point intervals allows this limit.

For fixed test points $t_1<\cdots<t_N$, an ordinary interval meets a consecutive set of indices $[i,j]$, or none. Form a directed graph on $0,\ldots,N$. For each realized nonempty index set $[i,j]$ use a forward edge from $i-1$ to $j$, with cost the infimum of the costs of contacts realizing that set. Use zero-cost backward edges from $k$ to $k-1$. If a test point lies in no interval, put an arbitrary positive mass greater than $4/m$ there and zero at the others. Otherwise every vertex is reachable from zero. In fact, from any reached $k<N$, take an interval covering $k+1$, go back to its starting vertex and use its forward edge.

Write $d(k)$ for the shortest weighted path distance from zero. The backward edges give
$$
y_i=d(i)-d(i-1)\ge0 .
$$
For any ordinary interval, the corresponding forward edge gives
$$
k_c\sum_{i:\,t_i\in I_c} y_i\le1 .
$$
Any graph path from zero to $N$ covers every test point with its forward edges, since it crosses each index cut at least once in the forward direction. For a shortest path, choose contacts approximating those edge costs. Conversely the sum of the $y_i$ is bounded by the cost of every finite cover, by the displayed inequality. Thus $d(N)=\sum_i y_i$ equals the infimum of cover costs for these test points. Including the uncovered-point case, the tests give a vector of nonnegative masses with sum greater than $4/m$.

Multiply the masses by a common factor strictly less than one and sufficiently close to one that their sum $A$ is still greater than $4/m$. Replace each mass by a nonnegative continuous triangular density of the same mass supported within distance $\epsilon$ of its test point, inside the interior of $J$. Let $\Phi'$ be the sum of these densities. For sufficiently small $\epsilon$ all ordinary intervals with $k_c>0$ satisfy
$$
k_c\int_{I_c}\Phi'(s)\,ds<1
$$
with a common positive margin. To verify uniformity, if the bound failed along a sequence of widths $\epsilon\downarrow0$, take a convergent subsequence of the signed ordinary labels. The coefficients $k_c$ are bounded away from zero along any such violation, since the total integrated mass is $A$. An atom outside the limiting closed interval eventually contributes zero. The limiting upper bound for the product is the product of the limiting $k_c$ and the sum of the scaled masses at test points in that limiting interval. This is at most the common scaling factor, strictly below one. The treatment of point intervals makes the argument valid when endpoints coalesce.

Take a primitive $\Phi$ of $\Phi'$ and set $X(p)=-p+\Phi(s(p))e$. At a positive ordinary contact its branch derivative is $-1+k_c\int_{I_c}\Phi'$. A contact whose signed axial projection is nonpositive has derivative at most $-1$. At every opposite-wing height contact, the interval contains the entire support of $\Phi'$, so its derivative is $4-|n\cdot e|A<0$. These are precisely the strict contact inequalities. The actual map $p\mapsto p+tX(p)$ scales the two transverse material coordinates by $1-t$. Its axial coordinate has derivative $1-t+t\Phi'(s)\ge1-t$, so for $0<t<1$ it is injective, preserves compact connectedness, and gives volume at least $(1-t)^3|B|$.

## Ordinary motion for the deformed body

For the transformed body and every rotation of $F$, the argument gives all orientation tests and terminal widths with a uniform strict margin $\xi>0$ in their braces. This also gives a strictly feasible connected set of actual poses of the transformed body. To see this, normalize the outer $x,z$ translations with additional margins $\eta=\xi/4$, by placing $x_+$ at $1-\eta$ and $z_-$ at $\eta$. For a point with new $x\le\eta$ require $y\le1-\eta$. For a point with new $z\ge1-\eta$ require $y\ge M+1+\eta$. The axial translation shall also put the total range of heights in $[\eta,M+2-\eta]$, initially with $M=4$.

Such threatened points have the corresponding original normalized depth at least $1-2\eta$. The relevant width branch cannot give the strict margin $\xi$. Thus the comparison comes from the height branch in each individual or joint test. Every required lower bound on the axial translation lies below every upper bound by at least $\xi-2\eta>0$. This follows by comparing the two outer height bounds, then each outer bound against the opposite individual test, and finally the two reentrant height tests with one another. Every point therefore has clearance at least $\eta$ to the corridor complement at a chosen pose of each $R$.

Keep the outer translations as continuous functions of $R$ and use the open set of normalized pairs $(R,t_y)$ with strictly feasible placement. Each fiber is an interval, since the world $x,z$ coordinates are fixed and the axial constraints are half-lines. A locally valid constant choice of $t_y$ at each rotation remains valid nearby by openness. A finite cover and a continuous partition of unity on $F$ average these choices in their intervals. The resulting poses form a compact connected subset of the open feasible pose space. At the marked rotations the strict terminal width tests also allow entry and exit placements with the same normalized outer translations. Join to them within their axial intervals and append axial slides as needed. The component of the open feasible pose space containing this connected family is path connected, so the body has an ordinary continuous passage. This argument uses a single rigid motion for the whole body at every time.

The brace margins can be taken proportional to the deformation size $t$. The same construction works with a slightly longer middle, by increasing its length by at most half that margin. The only brace that increases is the opposite-wing height brace. For the fixed $B,F$ satisfying the cover test this yields
$$
V^*(K_{4+h})\ge |B|-O(h)
\qquad(h\downarrow0).
$$
In particular $V^*(K_4)\ge |B|$. Taking the contrapositive proves the claimed necessary cover. Its bound is $4/m\le36/7<6$, so there are at most five contacts. There are at most four when $m>4/5$.

## Exact test for a Lipschitz axial displacement

The common interval test is sufficient for constructing a displacement. There is also an exact criterion within the full class $X(p)=-p+\Phi(s(p))e$, with no requirement that $\Phi$ be nondecreasing. Prescribe a Lipschitz bound $A_0\ge0$ and a desired strict contact margin $0<\gamma\le1$. Use the real station interval $[L,U]$ as the set of graph vertices. For a contact $c$ write $v_c=n\cdot e$ and $d_c=n\cdot(a-b)$. For $v_c>0$ add a directed edge from $s(b)$ to $s(a)$, and for $v_c<0$ add one from $s(a)$ to $s(b)$. In either case the edge weight is $(d_c-\gamma)/|v_c|$. A branch with $v_c=0$ is always ordinary and already has the required margin. Also add an edge from each station $x$ to each station $y$ of weight $A_0|y-x|$.

There is an $A_0$-Lipschitz choice of $\Phi$ with every contact derivative at most $-\gamma$ precisely when every finite directed cycle has nonnegative total weight. Indeed each edge imposes an upper bound on the difference of $\Phi$ at its head and its tail. Summing gives the cycle test. Conversely, if all cycles are nonnegative, define $\Phi(x)$ as the infimum of weights of finite paths from $L$ to $x$. The direct metric edge gives an upper bound, and appending the metric edge back to $L$ bounds every such path below by $-A_0|x-L|$. The resulting function satisfies all edge inequalities by concatenation with one extra edge. The metric edges give the stated Lipschitz bound.

This choice also gives near-volume-preserving strict passages. The axial coordinate of the deformation is strictly increasing with lower Lipschitz bound $1-t-t A_0>0$ for small $t$, and the same wall proof applies since derivatives of the branch values depend only on the values of $\Phi$ at material endpoints. Equivalently, smooth the Lipschitz function on the station interval with uniform error below $\gamma/4$ to keep a strict margin. If a relaxation gap exists, the graph has a negative-weight finite cycle for every $A_0$ and every $\gamma>0$ in the stated range. The cycle must use an opposite-wing edge, since unit-wall and metric weights are nonnegative. This criterion keeps the exact two endpoint stations of every participating contact.

## A chain of contacts at the actual material points

**Theorem.** If a compact connected body and a relaxed trace satisfy $|B|>V^*(K_4)$, there is a directed chain of at most four ordinary contacts from a lower endpoint of an opposite-wing contact to an upper endpoint of an opposite-wing contact. Consecutive contacts meet at the same material point. Their total cost $\sum 1/|n\cdot e|$ is at most $4/m$, with $m$ the minimum longitudinal normal magnitude on the opposite-wing contacts. The endpoints of the chain may come from different opposite-wing contacts. The same argument gives a bound of five using only $m\ge7/9$.

Allow the scalar axial displacement to depend on the full material position. Use $X(p)=-p+f(p)e$ with $f$ Lipschitz on $B$. For a branch with endpoints $a,b$ and normal $n$, put $v=n\cdot e$ and $d=n\cdot(a-b)$. As in the station graph, for $v>0$ put an edge from $b$ to $a$ of weight $(d-\gamma)/|v|$, and for $v<0$ put the reverse edge with that same weight. Take the vertices to be the material points of $B$. Add an edge from $x$ to $y$ of weight $A|x-y|$ for every pair, where $A>0$ is the Lipschitz bound. A branch with $v=0$ is ordinary and its derivative is $-1$. With $0<\gamma<1$, a function with all derivatives at most $-\gamma$ exists exactly when every finite directed closed walk has nonnegative weight. Necessity follows by summing the difference inequalities. For sufficiency use the infimum of path weights from one fixed point as $f$. The direct metric edges give finite upper bounds, and the return metric edge bounds each such path below. Appending any edge proves its difference inequality. Both directions of each metric edge give the Lipschitz bound.

The actual deformed position is $E_t(p)=(1-t)p+t f(p)e$. For $t>0$ small,
$$
 |E_t(p)-E_t(q)|\ge \big(1-t-t A\big)|p-q|.
$$
The image is compact and connected and its volume is at least $(1-t-t A)^3|B|$, by applying the inverse Lipschitz estimate to three-dimensional Hausdorff measure. Every retained contact branch has strictly negative derivative. The uniform margin and continuous translation construction apply to this deformation, since they use the values of the field at each labeled point. Thus a relaxation gap implies a negative finite closed walk for every pair $A,\gamma$.

Each opposite-wing edge runs from its higher material station to its lower one. This follows from $(n\cdot e)(s(a)-s(b))\le-4+\sqrt2$. The set of lower endpoints is separated longitudinally from the set of upper endpoints by at least $2\sqrt{14}-(U-L)>0$. An ordinary edge has weight $(1-\gamma)/|v|>0$. An opposite-wing edge has weight $-(4+\gamma)/|v|\ge-(4+\gamma)/m$.

In a negative walk split off the opposite-wing edges. The remaining subpaths run from lower endpoints to upper endpoints using ordinary and metric edges. At least one of them has total weight below $(4+\gamma)/m$. Its metric edges have combined Euclidean length at most $(4+\gamma)/(mA)$. It contains at most $(4+\gamma)/(m(1-\gamma))$ ordinary edges, since each costs at least $1-\gamma$. For bodies relevant to a gap above $V^*(K_4)$ the inclination estimate gives $m>4/5$. Hence this number is at most four for all sufficiently small $\gamma$. Under $m\ge7/9$ it is at most five.

Take $A\to\infty$ and $\gamma\downarrow0$ along a sequence. The selected subpaths contain an ordinary edge for all sufficiently large $A$, by the positive separation between their endpoints. Pass to a fixed number of ordinary edges and a convergent subsequence of their signed labels and the two opposite-wing labels. The labels are compact, and the ordinary longitudinal coefficients stay bounded away from zero by the subpath budget. All gaps between consecutive ordinary edges, including the two endpoint gaps, have length tending to zero. The limiting chain therefore has exact point incidences and costs at most $4/m$. [Scalar cost bounds](Stress.lean)

The contrapositive gives an ordinary passage arbitrarily close in volume to a given relaxed body whenever its retained contact graph has no such short chain. This criterion uses the actual material endpoints, so overlapping longitudinal projections of contacts alone cannot supply the chain. The strict margins obtained in this case also give the same linear loss estimate for passage at lengths just above four.

### Ordinary contacts can use actual global supports

For the strict-descent test, it suffices to retain ordinary width contacts with the corresponding global outer support and ordinary height contacts with the corresponding global minimum or maximum height. The two endpoint width tests can use their two true supports. The opposite-wing height contacts keep the earlier closure requirement.

To see this, apply the orientation test to the deformed body using its actual extreme points for all outer coordinates. If a uniform strict margin fails for a sequence of small deformations, choose the offending point or pair and choose supporting extrema of the deformed body for that same brace. These labeled material points and rotations have a convergent subsequence by compactness. The extrema converge to extrema of the original body, since the field is uniformly bounded and the rotations converge. For each undeformed brace at these labels choose an originally nonpositive branch by the earlier rule, preferring a width branch in the opposite-wing test whenever available. The same limiting strict-descent argument now uses only the restricted contact set. When the chosen branch is the opposite-wing height, the two positive width entries already give actual strict protrusions before taking the limit. This proves the reduced sufficient criterion, so a gap still forces a chain in the reduced contact graph.

For the joint opposite-wing brace one can further restrict the unit width branches. At each rotation of the original body choose a width branch for a full-body unit slab whenever such a slab exists. This branch is nonpositive for every tuple of that brace. Its active limit has both endpoints supporting the full width of one. At the remaining rotations the normalized body has two strict protrusions. Any chosen width branch there has its limit in the closure of simultaneous-wing poses. When neither width branch is nonpositive, use the height branch as before. The union of these permitted limiting unit branches is closed. Thus the same strict-descent proof retains joint unit width contacts only on a unit slab containing the full body or as transverse contacts in the closure of simultaneous-wing poses.

Direct an ordinary axial-chain edge from $b$ to $a$ with $n\cdot(a-b)=1$ and $k=n\cdot e>0$, reversing both the normal and the roles if necessary. Its tail either minimizes $n\cdot p$ on $B$, or its head maximizes $n\cdot p$. Call these the lower and upper support choices, respectively. A contact with both supports permits either choice. Set $c=1/k$ and $h=\sqrt{2(c^2-1)}$, and let $L,U$ be the material longitudinal extrema. For a lower choice the tail has station at most $L+h$ and the head at most $L+c+h$. For an upper choice the head has station at least $U-h$ and the tail at least $U-c-h$. For example, under the upper choice compare the two contact endpoints with a material point of station $U$. Their signed normal gaps are at most zero at the head and at most one at the tail. The transverse difference in the entrance square contributes at most $k h$ in absolute value. Reflecting the longitudinal order gives the lower bounds for the other choice.

If two consecutive edges with costs $c_i,c_j$ and transverse amounts $h_i,h_j$ meet, this gives the following requirements. Write $D=U-L$.

| Support choices in order | Necessary inequality |
| --- | --- |
| Lower, lower | $c_i\le h_i+h_j$ |
| Upper, upper | $c_j\le h_i+h_j$ |
| Lower, upper | $D\le c_i+c_j+h_i+h_j$ |
| Upper, lower | $D\le h_i+h_j$ |

For the first row the station rises by at least $c_i-h_i$ along the first edge, while the meeting point is a lower support for the second edge within $h_j$ of $L$. The second row is the reflected argument. The last two rows compare the appropriate two endpoint intervals at the actual meeting point. These restrictions apply even to ties between the original wall tests.

The two same-support rows can also keep the signed transverse directions. Put $w_i=n_{i,\perp}/k_i$ for each edge in the common entrance square. For consecutive lower choices, with first edge from $b$ to $p$, the first contact gives $s(p)-s(b)+w_i\cdot(v_p-v_b)=c_i$. The second lower support gives $s(p)-s(b)+w_j\cdot(v_p-v_b)\le0$. Hence $c_i\le(w_i-w_j)\cdot(v_p-v_b)\le\|w_i-w_j\|_1$. For consecutive upper choices use the displacement from the meeting point to the second head to obtain $c_j\le\|w_i-w_j\|_1$. The upper bound uses both directions at the same material displacement.

### Four-edge chains have a single change of support

At volume at least $236/125$ a possible relaxation gap has chain cost at most $400/83<160/33$, by the stronger simultaneous-wing inclination. In that branch $D\ge\sqrt{14}$ because the chain has an opposite-wing contact at each end, and each such contact has material longitudinal span at least $\sqrt{14}$. For any adjacent pair put $S=c_i+c_j$. Then

$$
(h_i+h_j)^2\le 2S^2-8.
$$

Indeed $h_i h_j\le 2(c_i c_j-1)$ by squaring both nonnegative sides. The difference of the squares is $4(c_i-c_j)^2$. If $S<3/\sqrt2$, then $h_i+h_j<1$. All four rows of the table are impossible in that range, since each cost is at least one and $S+1<\sqrt{14}$. Thus every adjacent pair costs at least $3/\sqrt2$. A transition from upper to lower costs at least $\sqrt{11}$, so it cannot occur in a chain of four edges with this budget.

If all four choices were lower, the last head would be at station at least $L+\sqrt{14}$ because it is the upper endpoint of an opposite-wing contact. The last cost $c$ must therefore satisfy $c+h\ge\sqrt{14}$. This gives $c>173/100$, since for $c\le173/100$ we have $h<2$ and $c+h<\sqrt{14}$. An adjacent pair among the first three edges now has total cost at most $160/33-1-173/100<3/\sqrt2$, a contradiction. The all-upper case is the reflection of this argument. Consequently the four choices change from lower to upper exactly once.

In addition, a four-edge chain has no transverse contact at a simultaneous-wing pose or its limit. Such an edge has $k\le\sqrt{1-(33/40)^2}<23/40$, so its cost exceeds $40/23$. Among the other three edges there is an adjacent pair, with cost at most $160/33-1-40/23<3/\sqrt2$. The same argument excludes any edge whose unit slab contains the full body, since its cost is at least the body volume and $236/125>40/23$. This excludes the endpoint width contacts and the two kinds of retained unit branches of the joint opposite-wing brace. All four edges therefore arise from individual elbow contacts. Chains of fewer edges still require analysis. [Bridge inclination](../upper/END_BANDS.md#exact-replay) · [Scalar comparisons](Stress.lean)

At least one of the four edges crosses the material midpoint $(L+U)/2$ and is at a pose covered by the perpendicular unit slab of its own elbow. The two chain endpoints are on opposite sides of the midpoint, since every opposite-wing height contact spans at least $\sqrt{14}$ in the material axis and $D\le\sqrt{33}<2\sqrt{14}$. A lower width edge has full-body $x$ width above one. Its pose must therefore fit the $z$ slab, since a transverse bridge edge is excluded. The upper width argument is reflected. For the individual height braces, choose the unit width branch whenever it is nonpositive, retaining a height branch only in the limit of points with strict depth. If a lower-height edge has full-body $z$ width above one, its retained label is thus a limit of genuine simultaneous-wing poses. In those poses its two endpoints lie in the lower height-one layer. They have stations at most $U-\sqrt{14}$ by comparing to a point in the upper wing and using the positive longitudinal orientation. The bound persists at the limit and puts the entire edge below the midpoint. An upper-height edge with full-body $x$ width above one lies above the midpoint by reflection. Consequently a midpoint-crossing individual height contact also fits the perpendicular slab of its own elbow. [Signed longitudinal orientation](../upper/TWO_ELBOWS.md#the-sign-of-the-longitudinal-axis-through-both-turns)

### A finite configuration that passes the support and bridge tests

The reduced support tests still permit a four-edge configuration with a genuine opposite-wing height contact. Set $D=32/7$ and take five material points at stations $0,1,16/7,D-1,D$. Their transverse positions, in order, are $A,B,B,B,A$, where $A=(-1/2,1/2)$ and $B=(1/2,-1/2)$. Take slopes $w_1=w_4=0$, $w_2=(-4/7,4/7)$ and $w_3=(4/7,-4/7)$. For each slope display $s+w_i\cdot v$ on the five points.

| Edge | First point | Second point | Third point | Fourth point | Fifth point |
| --- | --- | --- | --- | --- | --- |
| 1, 4 | $0$ | $1$ | $16/7$ | $25/7$ | $32/7$ |
| 2 | $4/7$ | $3/7$ | $12/7$ | $21/7$ | $36/7$ |
| 3 | $-4/7$ | $11/7$ | $20/7$ | $29/7$ | $28/7$ |

The first two edges use global minima and the last two use global maxima. Their gaps are $1,9/7,9/7,1$, exactly the respective norms of the inclined axial normals before unit normalization. Thus all unit gaps hold and the total cost is $D<160/33$.

For the bridge choose the proper rotation taking the longitudinal axis to $(d,7/8,d)$ and the difference $B-A$ to $(1,0,-1)$, where $d=\sqrt{30}/16$. The target vectors have the required lengths and are perpendicular. Translate the first point to $(-d(D-1),1,1-d)$. Its last point is then $(d,5,1+d(D-1))$. The other three points have heights in $[1,5]$, $x$ in $[1-d(D-2),1]$ and $z$ in $[0,d(D-2)]$. Since $d(D-2)<1$, this is a valid $K_4$ pose with the two strict exterior protrusions and height gap exactly four. The associated cost budget is $4/(7/8)=D$. The first and last points have distance $D$ and the other three are at transverse distance $\sqrt2$ from their chord, outside the padded forbidden ellipsoid.

Thus exact material support data, the actual height-four bridge and the ellipsoid of that chord together allow the four-edge pattern. The remaining constraints include the realizability of the four unit contacts at their own poses and the full-motion restrictions on chords between their other endpoints.

### A conditional chain-cost obstruction at an endpoint contact

The exact endpoint tuple in [CONTACT_DISKS.md](CONTACT_DISKS.md) has two
simultaneous ordinary unit-width branches at its opposite-wing pair: the
`x`-width edge joins `p` to `r`, and the `z`-width edge joins `s` to `q`.
They are disjoint material edges. If a short ordinary contact chain from `p`
to `q` uses both, it must contain at least one further ordinary edge to join
the two endpoint pairs.

Let `w=R e` be the entrance material axis in the contact pose. The bridge
inclination gives `w_y^2 >= 49/81`, hence `w_x^2+w_z^2 <= 32/81`. The two
specified unit contacts then have combined costs
`1/|w_x|+1/|w_z| >= 9/2`; any extra ordinary edge costs at least one. The
resulting chain cost is at least `11/2`, above the relaxation-gap budget
`4/m <= 36/7 < 11/2` when the opposite-wing normals satisfy `m >= 7/9`.
`ContactChain.lean` proves these scalar implications with exit 0 and no
warnings (source SHA-256
`1b5d6a91d4a6765a0c660fc647d5919fdb8f719c60e12efaa9bec8b4adf97cb1`). Thus
any qualifying short chain for this endpoint tuple must avoid
at least one of its two local transverse contacts and use an alternative
ordinary contact at that endpoint. The general chain theorem may choose its
two endpoints from different opposite-wing contacts, so it need not select
this pair. This is a necessary restriction only; it does not exclude the
alternative contacts or all possible chains.

### Testing an individual elbow contact in its transverse plane

A retained lower height contact has a further signed restriction. Let $n$ be its material height normal, $p$ its threatened endpoint and $m=\min_{q\in B}n\cdot q$. Then $n\cdot p=m+1$. There is a unit vector $x$ perpendicular to $n$ with

$$
x\cdot(q-p)\ge0\quad\text{if }n\cdot q>m+1,
\qquad \max_{r\in B}x\cdot(r-p)\ge1.
$$

Indeed in the normalized pose every point above the lower layer has nonnegative world $x$. The retained depth of $p$ is at least one from the right support, so $p$ has world $x\le0$. The same two inequalities hold at a limit of strictly protruding labels. This is a feasibility test in the plane perpendicular to the height normal and can use any marked points of the body. At the other turn the reflected inequalities use the upper layer.

When the contact pose is wholly in the lower perpendicular slab, put $\pi$ for the orthogonal projection to $n^\perp$. The perpendicular unit normal is orthogonal to $x$ in this plane, so each marked pair $q,r$ also requires $(x\cdot\pi(q-r))^2\ge|\pi(q-r)|^2-1$. For a fixed height normal the conditions on $x$ are semicircles or closed arcs on its unit circle. The support inequality uses a union over its proposed right-support points. All of these arcs have algebraic endpoints for algebraic marked data, giving a finite exact test for that support realization.

The same two signed projection inequalities hold for any individual elbow contact with a lower support at the tail of the directed edge. Take $p$ as the head, $n$ as its directed normal, and $u$ as the transverse test direction. For every $q$ with $n\cdot q>n\cdot p$ one needs $u\cdot(q-p)\ge0$, and one needs $\max_{r\in B}u\cdot(r-p)\ge1$. The assignments below use the normalized world coordinates in the contact pose.

| Individual contact using the lower support | Directed normal $n$ in that pose | Transverse direction $u$ |
| --- | --- | --- |
| Lower height | $e_y$ | $e_x$ |
| Upper width | $e_z$ | $e_y$ |
| Lower width | $-e_x$ | $-e_y$ |
| Upper height | $-e_y$ | $-e_z$ |

For upper width the head has $z=1$ and $y\le5$, because its height is at least one below the top. A point with larger $z$ has $y\ge5$. For lower width the head has $x=0$ and $y\ge1$, and a point with smaller $x$ has $y\le1$. For upper height the head has $y\le5$ and $z\ge1$, and a point with smaller $y$ has $z\le1$. The corresponding support gap gives the maximum inequality in each case. Swapping the ends and negating the normal gives the condition for an upper-supported directed edge. The table concerns the individual elbow braces. A width branch of the joint opposite-wing brace has its own coupled height and depth requirements.

For example, try to realize edge two of the finite configuration as an individual elbow contact. Put $h=(0,1,-1)/\sqrt2$ in material coordinates. Its directed normal is $n=(7/9)e-(4\sqrt2/9)h$. The projections of the five points to $n^\perp$, taken relative to the third point, all lie on the unit direction $\xi=(4\sqrt2/9)e+(7/9)h$. The fourth and fifth points both have larger $n$ coordinate than the third and have positive coordinates $4\sqrt2/7$ and $5\sqrt2/21$ in direction $\xi$. The first and second points have negative coordinates. Therefore $u\cdot\xi\ge0$, and the maximum transverse difference in any tested direction from the third point is at most $4\sqrt2/7<1$. Edge two has its stated axial gap on the five-point set. An individual elbow realization requires an additional material point supplying the transverse witness. This signed test uses the other points at the same candidate pose as the support contact.

### A bound on additional material at a support transition

The following upper-supported edge also restricts every possible transverse witness for the preceding lower-supported edge. At their common point $p$, use the two directed normals $n_-$ and $n_+$. The lower support of the first edge gives $n_-\cdot(r-p)\ge-1$ for all material points $r$. The upper support of the second gives $n_+\cdot(r-p)\le1$. With the material longitudinal bounds and the entrance square, these are a bounded polytope of permitted differences $r-p$. For each vertex of its projection to $n_-^\perp$, maximize its dot product over the transverse directions allowed by the already marked points. On each allowed arc the maximum is at an endpoint or at the vertex direction itself. The largest value bounds the witness reach for the individual elbow tests. The same construction applies to the succeeding edge using the reflected support data.

In the five-point configuration this excludes the individual elbow realization of edge two even after adding material that keeps the support of edge three. For a possible point $r$ write $q=1/\sqrt2-h\cdot v_r$, and let $z$ be its coordinate on the other transverse diagonal. The entrance square gives $0\le q\le\sqrt2$ and $|z|\le \min(q,\sqrt2-q)$. The upper support of edge three gives $s(r)-s(p)\le9/7+(4\sqrt2/7)q$, where $p$ is the third point. Therefore

$$
\xi\cdot(r-p)\le 4\sqrt2/7-(17/63)q.
$$

The allowed test direction has nonnegative $\xi$ component, say $a$, and other component of absolute value $\sqrt{1-a^2}$. For fixed $a$ the upper witness value is piecewise affine in $q$, with breakpoints at $0,1/\sqrt2,\sqrt2$. The two end values are at most $4\sqrt2/7<1$. At the central breakpoint the value is at most $\sqrt{(55\sqrt2/126)^2+1/2}<1$ by Cauchy–Schwarz. Hence no added point in the square with the stated second support can supply the unit transverse reach. This rules out the configuration when edge two is required to be an individual elbow contact. [Scalar comparisons](Stress.lean)

### Regular contact points require ties among the wall tests

Call a boundary point regular if locally the body is the closure of one side of a $C^1$ surface. Call a contact *single active* if its branch is the only zero entry of its active brace. For this entry each ordered endpoint is a local support point of the corresponding linear functional on $B$. In fact, fix the rotation and all the other roles of material points in the brace. Perturb one endpoint within $B$. The other entries stay positive in a neighborhood, so feasibility forces the selected entry to stay nonpositive. Varying the first endpoint makes it a local maximum in direction $n$. Varying the second makes it a local minimum. This argument also covers singleton braces. Separate roles in a brace can be chosen independently, even when their original material points coincide.

At a smooth endpoint the outward normal of a local supporting half-space is the outward normal of $B$. In the direction of an ordinary chain edge choose its normal to have positive $e$ component by interchanging the roles and negating the normal when needed. For a single active contact the outward normal has negative $e$ component at the tail and positive $e$ component at the head. Two consecutive single active ordinary contacts therefore cannot meet at a smooth point.

For a single active opposite-wing contact, its lower endpoint has positive outward $e$ component and its upper endpoint has negative outward $e$ component. This follows from the signs of the local extremizers of the height branch $4+n\cdot(a-b)$ and the direction of its graph edge. Thus if the lower endpoint of an opposite-wing contact is single active, a chain leaving it must start with a tied ordinary contact. If its final upper endpoint is single active, the last ordinary contact must be tied. These conclusions also apply to a one-edge chain.

In particular, a relaxed body for which all retained branches are single active and all their endpoints are regular admits ordinary passages with volume arbitrarily close to its own. If a necessary chain has regular endpoints, a gap requires a tie at one of the two endpoint braces or at the adjacent ordinary contacts. This criterion needs regularity only at the indicated material points. The contact set can include limits of strictly protruding pairs.

There is a physical restriction when the first or last ordinary contact is single active. At an opposite-wing height contact take a limit of normalized placements from the strictly protruding labels. The two limiting world heights are exactly one and five, since their difference is four. If the lower point has $x<0$, it is a local upper support for $y$, regardless of the chosen four-point label. Its outward normal has positive longitudinal component. This conflicts with the negative outward component at the start of a single active ordinary edge. Thus a chain that starts with such an edge starts at a lower corner point with $x=0,y=1$. Likewise, if its last ordinary edge is single active, its endpoint is an upper corner point with $y=5,z=1$ in the corresponding limiting placement.

At the lower corner the smooth outward normal in world coordinates has the form $-a e_x+b e_y$ with $a,b\ge0$. Every direction $v_x<0,v_y>0$ points into the forbidden open wedge. It must have nonnegative dot product with the normal, since a direction strictly inward to the smooth boundary enters the body. Varying $v_z$ freely and varying the two other magnitudes gives the asserted form. The upper corner gives $a'e_z-b'e_y$ with $a',b'\ge0$. With $w=Re$ oriented as in the signed-axis theorem and $k=w_y>4/5$, the sign of the chain endpoint's normal now gives
$$
\begin{aligned}
w_x>0,\qquad b/a<w_x/k<3/4 &\quad\text{at a single active first ordinary edge},\\
w_z>0,\qquad b'/a'<w_z/k<3/4 &\quad\text{at a single active last ordinary edge}.
\end{aligned}
$$
Here the first ratio requires $a>0$, and the second requires $a'>0$. The orientations at the two endpoints may differ. This gives a corner-normal obstruction to an exact contact chain even when the opposite-wing braces have ties.

### Moving active points into locally graphical material

Suppose a compact set $C$ of boundary points meets every active tuple having an ordinary zero branch along the relaxed trace, including the marked endpoint widths. At every point of $C$, assume the body is locally the epigraph of a continuous graph in some orthonormal coordinates. Here an active tuple means that the minimum of its brace is zero, and meeting it means containing at least one of its material points. Then $|B|\le V^*(K_4)$. In particular it suffices that all endpoints of the ordinary zero branches of active tuples have the local graph property. Their union is compact, since the tuple label spaces are compact and the zero-branch condition is closed.

Choose finitely many such charts with constant inward vertical vectors $v_i$. Pick nonnegative smooth functions $\phi_i$ with compact support in the respective charts and positive sum on $C$. Put $X(p)=\sum_i\phi_i(p)v_i$ and $E_t(p)=p+tX(p)$. For sufficiently small $t>0$, the intermediate sums $p+t\sum_{j\le i}\phi_j(p)v_j$ stay in every chart with $\phi_i(p)>0$. This follows from the positive distance of each support from its chart boundary and the uniform bound on the total movement. Each nonzero step points upwards in the graph coordinates of its chart, so it preserves membership in $B$. The last nonzero step moves the point to the interior. If all steps are zero, the point lies outside $C$ by positivity of the sum there.

Thus $E_t(B)\subseteq B$ and $E_t(B)\cap C=\varnothing$. With a Lipschitz bound $L$ on $X$ the inverse on its image is $(1-tL)^{-1}$-Lipschitz for $0<tL<1$. Hence the deformed body is compact, connected and has volume at least $(1-tL)^3|B|$.

Every tuple in the deformed body is also a tuple in the original body, because $E_t(B)\subseteq B$. An active tuple of the deformed body with an ordinary zero branch would therefore meet $C$, which is impossible. The only possible remaining zero branches are opposite-wing height contacts. The deformed body still lies in the material entrance square tube, since it is a subset of $B$. At any remaining contact the affine expansion field $X_1(p)=s(p)e$ has branch derivative
$$
(n\cdot e)(s(a)-s(b))
  =-4-n_\perp\cdot(v_a-v_b)\le-4+\sqrt2<0.
$$
The strict-descent argument for the compact label spaces now applies with this field to $E_t(B)$. A sufficiently small axial expansion gives uniform strict margins on the entire trace, and its volume is at least $|E_t(B)|$ because the axial stretch has factor greater than one. The previous placement argument supplies a connected family of strictly feasible poses and then an ordinary continuous path. Taking $t\downarrow0$ proves the bound. The proof also applies when singular connections join distinct interior components.

### Localizing a balance of wall normals

Let a relaxed body be a component of the full swept material intersection for its pose family, including the endpoint restrictions and a compact material block. This is a choice available for a relaxed maximizer, since enlarging within that component preserves its passage. If this body exceeds $V^*(K_4)$, an active tuple with an ordinary zero branch has a boundary participant at which at most four active inward wall normals of the swept intersection have zero in their convex hull.

First, an active tuple has a boundary participant. If all its material points were interior, move its anchor points in their relevant coordinate directions to increase every branch of the brace. For the lower elbow move $r$ in positive $x$ and $q$ in negative $y$. For the upper elbow move $s$ in negative $z$ and $p$ in positive $y$. For the opposite-wing test move $r$ in positive $x$, $s$ in negative $z$, and $p$ in positive $y$. The last change leaves its $x$ coordinate fixed. The singleton tests permit a displacement of either endpoint. Independent roles in the brace permit all these changes simultaneously. A positive minimum would contradict feasibility. The union of the boundary participants of the indicated tuples is therefore a compact set meeting every required tuple.

At a point $p$ of this set, take the inward normals of the zero branches of all active clauses of the swept intersection. If their convex hull omits zero, strict separation supplies a unit direction $d$ having positive dot product with all of them. By compactness of the pose labels, for some $\tau,\kappa>0$ the same direction has dot product at least $\kappa$ with every branch whose value at $p$ is at least $-\tau$ in a clause with maximum at most $\tau$. This is the local separation argument for the [erosion condition](EROSION_TRANSFER.md). In a sufficiently small ball around $p$, clauses of maximum greater than $\tau$ hold throughout and branches of value below $-\tau$ can be omitted. Every remaining clause has at least one branch. Its accepted set in coordinates $(v,t)$ along $d$ is $t\ge f_i(v)$, where $f_i$ is the minimum over its affine threshold functions. Each threshold function has Lipschitz constant at most $1/\kappa$, so the same is true of the supremum of the $f_i$. The original intersection is locally the epigraph of that continuous function.

The local epigraph belongs to the component containing $p$ after restricting to a small cylinder. Indeed its graph stays below a common horizontal level of that cylinder, and vertical segments to that level followed by horizontal segments connect the portions. Thus the material body has the local graph property at $p$. If separation held at every boundary participant in the compact set above, the inward perturbation theorem would rule out a gap. Hence some participant has balanced normals. Carathéodory's theorem reduces them to at most four in three dimensions. The normals may come from several poses, while the participant belongs to a single active tuple of the orientation tests.

If such a balanced point is in the closure of the material interior, at least one retained pose places it on a reentrant edge, at both equalities of a reentrant clause. To see this, choose a finite balancing family of normals. If every corresponding clause is single active at $p$, all its other branches stay negative in some neighborhood of $p$. Any interior point $q$ of the body in that neighborhood then satisfies each of the selected affine wall inequalities strictly. The displacement $q-p$ has positive dot product with all the balancing normals, a contradiction. Thus for a body equal to the closure of its interior, a relaxation gap requires a boundary participant of an ordinary active tuple that also touches a reentrant edge along the pose family. The relevant orientations can differ.

## Independent derivation from the force balance

The proof of [the contact force balance](STRESS.md#force-balance) applies to the smaller contact set above because the same strict descent implication holds. Under a putative relaxation gap it gives $\mu(C_-)=1/5$ and $\mu(C_+)=4/5$. Test by the material velocity $e\mathbf1_{s(p)>r}$ for each $r$ in the interior of $J$. Every negative contact contributes at most $-m$, so ordinary contacts with a positive longitudinal force crossing this cut contribute at least $m/5$. Thus weighting the ordinary interval family by $5 k_c\,d\mu(c)/m$ supplies fractional coverage at least one on each such cut. The total weighted interval cost is at most $4/m$. The finite graph argument converts this to covers of all finite test grids with that same cost bound, in the sense of cost infima, and compactness supplies the finite cover of $J$.

There is a geometric restriction on the labels. At a rotation with genuinely simultaneous opposite protrusions, any retained individual lower-elbow height branch has both endpoints in the lower height-one layer in one feasible placement. This follows by approaching it through labels with strict width violation and taking the limit of their normalized placements. The upper-end protrusion at this rotation stays above height five in that same placement. By the diameter projection calculation, its material station is at least $\sqrt{14}$ higher than either lower-layer endpoint when $Re\cdot e_y>0$. With the reverse sign the station inequalities reverse. The upper-elbow height branches satisfy the analogous constraint. Thus the individual height branches at these bridge rotations cannot cross the interior interval $(U-\sqrt{14},L+\sqrt{14})$, where $L,U$ are the axial bounds of $B$. The other ordinary contacts at such a rotation have $|n\cdot e|\le\sqrt{32}/9$, by the inclination estimate. Each costs at least $9/\sqrt{32}$. A cover with budget $36/7$ can therefore use at most three of these contacts across that interval. The putative gap test still permits contacts at single-elbow rotations, and at limiting rotations where one of the protrusions becomes weak.

## An exact transfer of the chevron excursion

The [passing chevron with a thickened central part](../upper/LONG_CHORD.md#the-material-body) has a prescribed continuous rotation trace whose opposite protrusion gaps have infimum exactly four. For this trace the axial deformation transfers the body to a slightly longer corridor with only linear volume loss. Uniform scaling fails to transfer the same trace for scale factors sufficiently close to one.

Use the parameters from that construction, $a=9/4$, $0<\beta_*\!<1/16$, $C_*=\sqrt{1-2\beta_*^2}$ and $s_0=1/(1/a+\beta_*)$. The excursion at its extreme angle has limiting opposite points at stations $-s_0,s_0$, with $C_*s_0=2$. At every smaller excursion angle its infimum gap is greater than four. There are no opposite pairs on the two planar turning phases. Thus all opposite-wing height contacts have interval $[-s_0,s_0]$ and $|n\cdot e|=C_*>15/16$.

Choose the $z$ branch on the lower phase for every brace involving a test for upper protrusion, since the whole phase has unit $z$ width. Its longitudinal projection is zero. Choose the $x$ branch in the corresponding braces on the upper phase. The only other elbow braces to check are the active turn's own individual elbow tests.

On the lower planar sweep, at every angle strictly between zero and $\pi/2$, the snug pose with $x_+=1$, $y_-=0$ has no point satisfying $x\le0$ and $y\ge1$ simultaneously. Up to $\pi/4$ this follows from the strict bound on the left segment and on the added fibers. For the other segment it follows from the strict inequality in the proof of its intersection with height one. For angles after $\pi/4$, the corner symmetry exchanges the two tests. These are the same comparisons from the [whole-angle chevron proof](../upper/LONG_CHORD.md#swinging-the-planar-chevron), with their strict signs kept. Therefore its individual elbow test has no active branch at an interior angle. At angle zero the point of $x=0$ has station $a-1$ and height $(a-1)/a<1$. A possible height contact there has $n\cdot e=0$. At $\pi/2$ the symmetry exchanges the two branches, again leaving only zero axial coefficients. The upper planar sweep uses the same two-coordinate mask with the roles of its walls exchanged, so it has the same conclusion. The marked terminal widths are perpendicular to $e$.

In the middle excursion the two transverse coordinate normals have axial coefficients of magnitude $\beta\le\beta_*$. Every point has height between $3-a$ and $3+a$. A retained individual height contact would require height difference one to the nearer outer axial face with a true protrusion or its limit. On the lower side the difference from the minimum is at most $1-(3-a)=1/4$. On the upper side the difference from the maximum is at most $(3+a)-5=1/4$. Thus these height branches do not occur. At the joining orientations the transverse coefficients are zero. Hence all selected ordinary contacts on the entire trace have axial coefficient at most $1/16$ in magnitude.

Choose a nonnegative continuous $\Phi'$ supported inside $(-s_0,s_0)$ with integral five. The unit-wall contact derivative is at most $-1+5/16=-11/16$. The opposite-wing derivative is $4-5C_*<-11/16$. The strict-margin proof applies to the whole rotation trace. Since the original rotations form a continuous path, compose it with the continuous translation selection and append the endpoint slides. This gives a continuous passage including the deformed middle excursion. For sufficiently small $h>0$ choose a deformation of order $h$ and apply the longer-corridor margin, with a volume loss of order $h$.

For comparison, scale the chevron uniformly by $\rho\le1$ with $\rho(1+a\beta_*)>1$. At the extreme rotation both strict wings are still present after outer-wall normalization. Before scaling their depth thresholds are now $1/\rho$. The [tail identity](../upper/LONG_CHORD.md#the-limiting-contact) gives a new infimum of height gaps $\rho\cdot 2(1/\rho+1/\rho)=4$. At any length $4+h$ there is a strict pair with gap below $4+h$, so the extreme rotation has no feasible translation for this uniformly scaled body. This shows what the axial deformation adds for a fixed trace.

The positive-margin placement theorem and the arithmetic of the contact budget and the chevron's strict margins are checked in [Translation.lean](Translation.lean) and [Stress.lean](Stress.lean). The interval graph, volume calculation and passage arguments above are written proofs.

For the candidates relevant to a gap of the suprema, the [midpoint cap estimate](../upper/BRIDGE_INCLINATION.md#cutting-the-forbidden-ellipsoid-by-the-four-tube-slabs) gives $m>1637/2000$. Their cover has at most four ordinary contacts with total cost less than $8000/1637$. The [large-diameter bound](../upper/AXIAL_CHORD.md#a-volume-bound-for-large-diameters) gives the longer common interval $|J|>2\sqrt{14}-567/100$. Unit-wall contacts at genuine simultaneous-wing rotations that cross this interval are transverse contacts. They cost more than $40/23$ each, since $\sqrt{1-(1637/2000)^2}<23/40$. At most two can appear in the cover. A four-contact cover can use at most one of them, since any other ordinary contact costs at least one.
