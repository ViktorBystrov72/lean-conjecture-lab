# A rational double-screw passage

The following compact connected body passes through $K_4$ and through every $K_M$ with $M\ge4$. The depth-seven dyadic carve and a subsequent diagonal filling give the volume

$$
\frac{33074844023}{17179869184}=1.9252093056566081941127777099609375 .
$$

The increase over Fan's exact depth-six double-screw certificate of $2060414523/1073741824$ is $108211655/17179869184$. The new value also exceeds the published depth-seven floating-point certificate of $1.923975$ by $0.00123430565660\ldots$. The motion starts with Shane Fan's released pose list. We refine that list, round the samples to rational knots and interpolate with homogeneous quaternions. Whole-cube support and corner separators then certify the resulting continuous motion. [Source and conventions](../SOURCES.md#bounds-and-their-scope)

## The exact path

The material block is $[-4,0]\times[0,1]^2$. Each row of the [knot list](double-screw-rational-knots.txt) is $(t_x,t_y,t_z,q_w,q_x,q_y,q_z)$ in units of $2^{-40}$. At a parameter $s\in[0,1]$ of a segment set

$$
q(s)=(1-s)q_0+sq_1,\qquad
t(s)=(1-s)t_0+st_1,\qquad
g_s(p)=\frac{\operatorname{Im}(q(s)(0,p)\overline{q(s)})}{|q(s)|^2}+t(s).
$$

The two squared norms and the dot product of successive quaternions are positive. Thus $|q(s)|^2$ is positive on every segment. Quaternion conjugation gives a proper rotation, so the segment is a continuous rigid motion. Both expressions at a shared knot agree. At entry the entire material block has world $x\in[-7,-3]$. At exit the rotation is exactly $(x,y,z)\mapsto(y,z,x)$ and the translation has $x=0$, $y=5$ and $z=\operatorname{round}(2^{40}\cdot46/5)/2^{40}$. The entire block lies in the exit with $z>1$.

The knot SHA-256 is `bfb925a18056a587ef8509cd7dca0c030b4c6853265a8f211d5e5626ecf81dcf`. The seed generator uses the [published JSON path at its pinned revision](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/paths/double_screw.json), with SHA-256 `afc9645fdbe284b95f03cfe43fd86c0693dd83cea9ffcc33c94941380604075e`. The seed computation uses SciPy 1.13.1 and NumPy 2.0.2 to locate samples and round them. The geometric certificate uses only the resulting integers. The adapted knot data are attributed to Shane Fan under the [CC BY 4.0 data licence](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/LICENSE-DATA).

## Whole-cube bounds on every segment

Write $D(s)=|q(s)|^2$ and $N(s,p)=D(s) g_s(p)$. The degree-three Bernstein controls of $D$ are positive, since degree elevation uses positive combinations of the two norm squares and the dot product. Each control of $N$ is affine in $p$. Dividing each affine control by the corresponding denominator control gives four maps $C_j$. For every material point, its moving position $g_s(p)$ is a convex combination of $C_0(p),\ldots,C_3(p)$ with weights $B_j(s)D_j/D(s)$. The code reconstructs the numerator from the endpoint quaternions, their sum and the linear translation. A separate implementation reconstructs it from four rational evaluations by Hamilton multiplication. [Control generator](double_screw_knots.py) · [Independent audit](double_screw_audit.py) · [Bernstein identities in Lean](../Motion.lean)

The three rows of each affine control are rounded to nearest in units of $2^{-36}$. On the material block the sum of absolute coordinates and the affine constant multiplier is at most seven. Thus the error in each world coordinate is at most $7\cdot2^{-37}<4\cdot2^{-36}$. The extrema of a rounded row on a material cube are its value at the center plus or minus the half-side times the row's $\ell^1$ norm. The verifier adds the rounding error to these support bounds. All calculations from the controls use integers in world units $2^{-52}$.

For most segments every control image of a cube fits in one common closed convex arm. The three arms used are the extended lower arm $x\le1$, $0\le y,z\le1$, the straight prism $0\le x,z\le1$, $0\le y\le6$, and the upper arm $0\le x\le1$, $5\le y\le6$, $z\ge0$. Their union is exactly $K_4$. A common arm contains the convex combination for every point and parameter of that segment.

At a corner the verifier may keep all four outer walls and use the two binary clauses $(x\ge0\lor y\le1)$ and $(z\le1\lor y\ge5)$. For the lower corner the two signed functions are $f=x$ and $g=1-y$. For the upper they are $f=1-z$ and $g=y-5$. At all eight cube vertices and all four control maps, find a single $\lambda\in[0,1]$ with $(1-\lambda)f+\lambda g\ge0$ for the chosen corner, allowing the full rounding error in both coordinates before comparison. A negative first value gives a rational lower bound for $\lambda$, and a negative second value gives an upper bound. Cross multiplication compares the bounds exactly. The combined affine wall is preserved by taking the convex hull of the control images. Each actual position obeys the binary clause by the sign of its combination. [Wall-separation proof](CARVE.md#checking-a-binary-clause-throughout-a-convex-cell) · [Scalar implication in Lean](../Motion.lean)

A skip uses the maximum absolute coordinate change from the exact starting map $C_0$ to any $C_j$, over the whole material block. Convexity bounds each point's displacement from the starting pose by this step value throughout the full segment. Summing the outward step values bounds displacement from an earlier knot, including the interior of the final segment. A cube with larger signed clearance in a fixed arm stays in that arm over the whole skip. A subdivided cube inherits only the verified prefix of its parent. These operations cover all time parameters without relying on sample-only collision tests. [Integer support and skip checks](double_screw_carve.cpp)

## Separation and the connected volume

Up to knot 3600 the verifier also requires the full $z$ slab $0\le z\le1$. Beginning at that knot it instead requires the full $x$ slab $0\le x\le1$. A certified skip stays within one such phase. At the join both slab conditions hold. For $M\ge4$ keep the first phase and translate the second upwards by $(M-4)e_y$. At the join insert a translation from zero to $(M-4)e_y$ with fixed orientation. The body remains in the square tube during that inserted segment. The shifted second phase fits the translated upper elbow throughout. [Lengthening in Lean](../Motion.lean)

Start with all cubes of side $1/16$ in the material block. Split failures into their eight dyadic children through depth seven and count only certified closed cubes. An exterior rejection uses only an actual knot, where a bounding box disjoint from the whole corridor disqualifies every point of the cube. The retained leaves have disjoint interiors. The counts by increasing depth are $5766$, $8249$, $34815$, $144501$, $570980$, $2284897$, $9125100$ and $36722851$. Each cell from level $j$ contributes $2^{-12-3j}$. The depth-seven cube volume is $16535597123/8589934592$, and at depth six it is $2062359284/1073741824$. [Exact arithmetic in Lean](../Motion.lean)

The component check inserts the leaves into a dyadic tree, checking containment in the material block and absence of duplicates or overlapping interiors. For each face of a cube it queries the neighbor at the same scale and its ancestors. This finds every face adjacency when the smaller of its two cubes is queried. A face adjacency has positive area, so the union in a graph component is connected. A separate implementation using sorted keys also found one component of all 48,897,159 cubes with disjoint interiors. There is no loss from the volume count. [Dyadic tree verifier](dyadic_components.cpp) · [Independent sorted-key verifier at Fan's pinned revision](https://github.com/shane-fan/sofa3d-snake-corridor/blob/ea2a23b2b136fb3e616d8fdb9507e42f916f76b8/certifier/exact/conn_octree.py)

## Filling a transverse diagonal throughout the motion

Use the material direction $(0,1,-1)$ at fixed axial coordinate $s=x$. The depth-seven cubes all have material $y,z\in[1/2048,2047/2048]$, and the component verifier checks this margin. The four outer wall inequalities and both full-slab phase inequalities are affine in any material segment, so two allowed endpoints suffice for them. It remains to check the active reentrant clause in each phase.

For each Bernstein interval the independent control audit compares the slopes along $(0,1,-1)$ of its two signed wall functions. If the slopes of both at all four controls are nonnegative, the two admissible half-lines have the same increasing direction. If all slopes are nonpositive, they have the same decreasing direction. The same common sign persists for every parameter in the interval by the positive denominator weights. Their union is an interval along the chosen line, so filling a segment between two allowed points preserves the disjunction.

When the slopes lack a common sign, the audit uses the extrema of each signed wall function on the bounding box at all four controls. If one function is everywhere nonnegative, the disjunction holds throughout the box. If one is strictly negative throughout, every allowed endpoint must satisfy the other affine wall. The second wall then holds on their joining segment. The sole interval requiring a narrower axial range is the one between knots 3770 and 3771. There the audit proves the constant-sign alternative on each of $s\in[-4,-101/100]$ and $s\in[-99/100,0]$. The added prisms use only axial lattice cells contained in these two ranges. [Exact slope and wall audit](double_screw_audit.py) · [Interval-fill lemma in Lean](../Motion.lean)

For each vacant finest cell, check its two transverse neighbors on the negative side of the coordinate directions. If both are covered by the original dyadic body, add the lower triangle in the cell, in coordinates where its transverse square is $[0,h]^2$ and $h=1/2048$. Every point $(y,z)$ with $y+z\le h$ belongs to the segment from $(0,y+z)$ to $(y+z,0)$, on the two covered faces and with direction $(1,-1)$. Hold its axial coordinate fixed. There is an upper-triangle version using the two positive neighbors: every point above $y+z=h$ lies on a segment joining the full upper faces. The two parametrizations are checked in [Motion.lean](../Motion.lean). In the count the neighbor in the first transverse coordinate must itself be a finest cube, so each triangle type has one anchor. Counting both types uses disjoint interiors even when both types occur in the same cell.

The count is 3,649,777 triangular prisms, each with volume $h^3/2=2^{-34}$. An independent sorted-key count gives 1,855,066 lower and 1,794,711 upper prisms. Each joins the connected base along a covered face. Their addition keeps the same continuous motion and its full-slab phases, including the lengthening proof for every $M\ge4$. [Integer adjacency and count](dyadic_components.cpp) · [Independent count with NumPy](double_screw_fill_audit.py) · [Arithmetic in Lean](../Motion.lean)

## Reproduction

The included knots permit an offline run with Python 3.9+ and a C++17 compiler. From the repository root run

```sh
sofa_dir=results/orourke-3d-sofa/variational
sofa_tmp=$(mktemp -d)
python3 "$sofa_dir/double_screw_knots.py" "$sofa_dir/double-screw-rational-knots.txt" > "$sofa_tmp/controls.txt"
python3 "$sofa_dir/double_screw_audit.py" "$sofa_dir/double-screw-rational-knots.txt" "$sofa_tmp/controls.txt"
c++ -O3 -std=c++17 -pthread "$sofa_dir/double_screw_carve.cpp" -o "$sofa_tmp/carve"
c++ -O3 -std=c++17 "$sofa_dir/dyadic_components.cpp" -o "$sofa_tmp/components"
"$sofa_tmp/carve" 7 4 "$sofa_tmp/keys.bin" 3600 < "$sofa_tmp/controls.txt"
"$sofa_tmp/components" "$sofa_tmp/keys.bin" --diagonal-fill
lake env lean results/orourke-3d-sofa/Motion.lean
```

The control audit checks all 7,304 intervals. The expected control stream SHA-256 is `9641fb0de99f984a5577ce103b0ea4dd2cbd6475d5214ddd8e25eb79424446d6`. The depth-seven run took about half an hour on four CPU workers and wrote 373 MiB of keys. For a shorter cube-only check replace depth seven by six and omit `--diagonal-fill`.

A fresh control replay on 2026-12-03 matched that SHA-256. The audit reported:

```text
Verified all 7304 rational control and displacement enclosures.
Verified the positive yaw quadrant, pitch 1/1200 and roll deficit 1/50000.
Verified the diagonal filling signs. The axial restriction is used at [3770].
```

`lake env lean results/orourke-3d-sofa/Motion.lean` also exited successfully, with unused-variable lint warnings only. This replay rechecks the continuous path controls; it does not rerun the depth-seven body count below.

The stored full output from the component and filling checks is

```text
components 1
total 16535597123/8589934592
largest 16535597123/8589934592
added triangular prisms 3649777
enlarged volume 33074844023/17179869184
```

The optional independent prism count uses NumPy 2.0.2 and the same key file.

```sh
python3 "$sofa_dir/double_screw_fill_audit.py" "$sofa_tmp/keys.bin"
```
