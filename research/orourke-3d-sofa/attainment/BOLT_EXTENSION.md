# A lower bound at every clear length at least four

Khy Bolt's [free-end construction, Section 6](https://doi.org/10.5281/zenodo.24747014)
gives a compact connected body with a continuous passage through $K_4$.
The author's corridor has the same end planes and clear length convention
as [the distant problem](../../../results/orourke-3d-sofa/SOURCES.md).
The same body gives the lower bound
$$
      V \ge \frac{208548717602189011}{108086391056891904}
                                      >1.929463
$$
for the distant supremum. The published motion at gap four is an input.
The extension to the other gaps uses the diameter of this particular
body. An inequality for a supremum at gap four alone would not suffice.

## Lengthening a passage

Suppose $B$ is compact and nonempty and has diameter at most $D<M$.
Given a passage in $K_M$, write $l$ and $h$ for the minimum and
maximum world height at each time. Then $h-l\le D$ and $l,h$ are
continuous by compactness. For any $N\ge M$ add the translation
$$
   (0,(N-M)\theta,0),\qquad
   \theta=\max\{0,\min\{1,(l-1)/(M-D)\}\}.
$$
This is the phase from [translation normalization](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
The outer bounds are preserved, with $0\le y'\le N+2$. If $x<0$ then
$y\le1$, so $l\le1$ and $\theta=0$. If $z>1$ then $y\ge M+1$,
so $l\ge M+1-D$ and $\theta=1$. These two implications verify the
inner gates. At entry the shift vanishes, and at exit it is exactly
$(0,N-M,0)$. The same continuous formula works for any number of
returns and preserves the entire rotation path.

In Bolt's free-end data the space unit is $1/Q$, $Q=524288$. The
initial placement is translation by $(-3,0,0)$, so $0\le y,z\le1$
in material coordinates. At knot 1 the transformation is translation
by $(1,0,0)$, hence $x\le0$. At knot 4097 the quaternion in the
source order $(i,j,k,\mathrm{real})$ is $(1,1,1,1)$ and the translation
is $(0,1677722/Q,0)$. Rotation sends $(x,y,z)$ to $(z,x,y)$, so the
outer height wall gives $x\ge-1677722/Q$. Thus
$$
          \operatorname{diam}(B)^2\le (1677722/Q)^2+2
                                < (7/2)^2 < 4^2 .
$$
The construction works at every $N\ge4$, in particular at $N\ge6$.
The endpoint rotation is free, as required.

## Checks and dependencies

[BoltExtension.lean](BoltExtension.lean) proves the general lengthening
statement in the repository's pose model, the diameter estimate from
the box, the application conditional on the gap-four passage, and the
rational comparison. The external work proves connectedness, volume
and collision avoidance for the gap-four construction. Its paper
reports native evaluation for finite checks of the motion. These
external proofs are not imported into the local Lean audit.

For an independent arithmetic check, download
[`k4-zenodo-companion.zip`](https://zenodo.org/records/24747014/files/k4-zenodo-companion.zip)
and run from this directory with the path to that file.

```sh
python3 check_bolt_extension.py /path/to/k4-zenodo-companion.zip
```

[The checker](check_bolt_extension.py) checks the archive digest and
reads only the free-end data. The 100018 cells contain 149901 bands.
Two empty cells have dummy transverse coordinates and contribute no
vertices. The axial range computed directly from the vertices is
$[-838859/262144,-1/524288]$. On either triangle the integral of the
affine axial thickness equals its area times the mean of its three
vertex values. Summing with denominator $6Q^3$ gives the fraction
above. This calculation checks the volume sum, the stock box and
the three knots. It assumes the disjointness, connectivity and motion
proofs of the source. It does not establish optimality of the body.
