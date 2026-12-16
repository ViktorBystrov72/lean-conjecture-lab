# Adding certified material at lattice faces

The refined planar-axis path carries a strictly larger body than the transverse hulls of its accepted lattice cells. Forty-eight prisms extend the connected body by
$$
\Delta=\frac{40881008755335610781275}{81129638414606681695789005144064}
      >\frac1{2000000000}.
$$
The enlarged compact connected body has volume $153174976329669397045713238249051/81129638414606681695789005144064$. It passes continuously through $K_M$ for every $M\ge3$ using the same rotations and translations as the lattice construction. [Motion and baseline count](../GAP_FOUR.md#construction)

## Separating each prism from the old section hull

Use nonnegative material coordinates $(s,v,w)$ corresponding to $(-s,v,w)$ in the motion file. Write $B$ for the convexified lattice body. Fix one old accepted cell. Let $s_0$ be one of its longitudinal faces, and let $s_f$ be the far face of the next lattice slab in the direction of extension. Suppose a singleton wall row in the certificate is
$$
L(s,v,w)=a s+b v+c w+d\ge0.
$$
Every old accepted cell in that next slab satisfies the row at its far face. Therefore its transverse rectangle at every station in the open slab lies in $L(s_f,v,w)\ge0$. This half-plane is convex, so the old transverse hull lies there as well. Both adjacent grid planes have zero volume.

Choose a transverse rectangle $R$ inside the old cell's face at $s_0$ such that $L(s_f,v,w)<0$ everywhere on $R$. Extend $R$ by the tangent vector $T=(c,-b)$ through a closed interval of scalar multiples containing zero. The strict inequality at $s_f$ persists throughout $R+[t_-,t_+]T$. A prism over this enlarged region, of positive depth from $s_0$ toward $s_f$ and contained in the next slab, thus adds its whole measure to $B$. It intersects the old cell over $R$ at the common face, since zero is an allowed multiple of $T$. With one prism per open slab the added volumes sum, and their union with $B$ is compact and connected.

## Checking the full motion and the increment in volume

The [stored prisms](face-extension.txt) use coordinates in units of $1/D$ with $D=2^{30}$. The first three integers of a row identify the old cell in the original longitudinal and transverse lattices. The next seven are $s_0,s_f,v_0,v_1,w_0,w_1$ and the positive depth. The next four integers are $a,b,c,d$ from a singleton row. The last two nonnegative integers $p,n$ specify $t_+=p/D^2$ and $t_-=-n/D^2$.

The verifier checks that each old cell satisfies all the binary clauses of the record motion. It checks the base box of each prism together with $R+[0,t_+]T$ and with $R+[t_-,0]T$ separately. For a row $L_1$, the minimum on one such prism is its minimum on the base box plus the smaller of zero and the affine change at the translated endpoint. Checking all the clauses independently for both one-sided prisms verifies their entire union. This justifies the continuous passage by the same Bernstein argument as for the old cells, including the one-arm conditions near exceptional yaws. It verifies that the separating row is a singleton in the actual clause stream. [Exact prism verifier](face_extension.cpp) · [Lean affine endpoint lemma](../Motion.lean)

For a rectangle of side lengths $l_v,l_w$, adding a segment of displacement $(d_v,d_w)$ increases its area by $|d_v|l_w+|d_w|l_v$. The two added parallelograms are obtained from the two sides that face the displacement. Here the segment has displacement $(t_+-t_-)T$. Multiplying the enlarged area by the certified depth gives each prism volume. The verifier calculates these products as integers with common denominator $D^4$.

    sofa_check_dir=$(mktemp -d)
    python3 results/orourke-3d-sofa/variational/planar_axis.py \
      --motion results/orourke-3d-sofa/variational/planar-axis-refined-motion.txt \
      --subdivisions 128 --single-arm > "$sofa_check_dir/clauses"
    shasum -a 256 "$sofa_check_dir/clauses"
    c++ -O3 -std=c++17 results/orourke-3d-sofa/variational/face_extension.cpp \
      -o "$sofa_check_dir/extension"
    "$sofa_check_dir/extension" results/orourke-3d-sofa/variational/face-extension.txt \
      < "$sofa_check_dir/clauses"

The expected SHA-256 digest of the regenerated clause stream is

    32bc59b45b252e77a8e34b49c9f9bd622c1cd787591509bdb9aa1812a374ed1b

The verifier prints the count 48 and the exact volume $\Delta$ above. The baseline uses the same clause file and its previously audited count.
