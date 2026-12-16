# Four chord disks at an interior limiting contact

This note records a new hypothesis about the central-separation branch of the relaxation obstruction in [BRIDGE.md](BRIDGE.md#excluding-a-central-low-shear-limit-obstruction). It is not a theorem yet.

## Exact contact data

At an interior limiting obstruction write
$$
p=(0,1,1-d),\quad q=(c,5,1),\quad
r=(1,1-\alpha,1-d+f),\quad s=(c-e,5+\beta,0).
$$
The first-order balance gives $c=\lambda\alpha$, $d=\mu\beta$, and $\lambda+\mu\le4$. The second-order parametrization gives $e=\beta k c$ and $f=\alpha k d$. The contact bounds in `ChordHole.lean` give $\alpha,\beta\ge3/37$ and $\alpha+\beta\ge3/10$ when $c,d\in[3/10,7/10]$.

The same Lean file now proves the compact shear bound
$$
-140/9\le k\le11/4
$$
for every central contact satisfying the two edge-coordinate constraints $0\le s_x,r_z\le1$ and the second-order inequality. For $k\ge0$, bound its coefficient of $k^2$ by $-9/25$, $c^2+d^2\ge9/50$, and $c^2d^2\ge81/10000$; the resulting cubic is negative at $11/4$ and decreasing thereafter. For $t=-k>0$, the edge constraints imply $\alpha t,\beta t\le7/3$, so $\lambda,\mu\ge(9/70)t$ and the budget $\lambda+\mu\le4$ gives $t\le140/9$. This gives a bounded domain for an exact interval audit.

The four compulsory cross-chords have these projected midpoints in the $y=3$ plane:
$$
\begin{array}{c|c|c|c}
\text{chord}&(x,z)\text{ center}&\text{vertical offset}&D^2\\
pq&(c/2,1-d/2)&0&16+c^2+d^2\\
ps&(s_x/2,(1-d)/2)&\beta/2&s_x^2+(4+\beta)^2+(1-d)^2\\
rq&((1+c)/2,(1+r_z)/2)&\alpha/2&(1-c)^2+(4+\alpha)^2+(1-r_z)^2\\
rs&((1+s_x)/2,r_z/2)&|\beta-\alpha|/2&(1-s_x)^2+(4+\alpha+\beta)^2+r_z^2
\end{array}
$$
Here $s_x=c-e$ and $r_z=1-d+f$. The connected-passage chord theorem supplies a 3D empty ball of radius $3D/8-1$ for each of these chords. Intersecting it with $y=3$ gives the disk radius
$$
\sqrt{(3D/8-1)^2-\delta^2},
$$
where $\delta$ is the vertical offset in the table.

The established low-shear argument assigns one disk to each quadrant. Outside that shear interval, an individual assignment can fail. For example, the rational necessary-contact data
$$
(c,d,\alpha,\beta,k)=\left(\frac{68}{125},\frac{91}{200},
\frac{31}{100},\frac{103}{500},-\frac{383}{100}\right)
$$
satisfy $\lambda=272/155$, $\mu=455/206$, $\lambda+\mu=126557/31930<4$, and have second-order polynomial
$$
\frac{13247736480991463}{124726562500000000}>0.
$$
The other contact data are $e=-670633/1562500$, $f=-1080443/2000000$, $s_x=1520633/1562500$, and $r_z=9557/2000000$, so the four points lie in their required closed corridor faces. At the section point $(1/2,1/2)$, the $rs$ disk misses by a small margin while the $ps$ and $rq$ disks cover it. These rational equalities and strict inequalities are checked by `bridge_contact_outer_shear_sample` in [ChordHole.lean](../upper/ChordHole.lean). The data satisfy only necessary contact conditions; they do not describe a passing body or a relaxed optimizer.

The full central contact domain is now bounded by $-140/9\le k\le11/4$. The negative-side bound follows from the two endpoint-coordinate constraints and $\lambda+\mu\le4$; the positive-side bound follows from the second-order polynomial. `bridge_contact_shear_bounds` checks the rational inequalities in [ChordHole.lean](../upper/ChordHole.lean). This gives a finite parameter range for a future exact disk-union certificate.

## Floating-point scan

`contact_disk_scan.py` samples the five contact parameters subject to the central bounds, first-order balance, second-order inequality, and the two endpoint-coordinate constraints. It then tests the union of the four chord disks on a $21\times21$ grid in the central square. With seed `20261204`, the recorded run checked 7,369 feasible samples and found no uncovered grid point. Its worst sampled maximum of the nearest-disk squared-distance gap was $-0.0378098004977756$.

This is hypothesis evidence only. Random parameter samples and a finite spatial grid do not prove coverage for all contacts or all points. The next proof attempt is an exact interval cover over the newly bounded shear interval, or an analytic disk-union inequality, with a soundness argument for the certificate. Even that would only close the interior central-separation branch; boundary contacts and transverse separations outside $[3/10,7/10]$ remain.

Reproduce the scan from the repository root:

```sh
python3 results/orourke-3d-sofa/extremal/contact_disk_scan.py
```

## Fixed-height interval attempt (superseded)

The exact interval search in `contact_disk_cover.cpp` ran as PID `77419` (BB
exec session `56308`). Its fixed-height target was falsified by the exact sample
in the next section. The C++ high-precision fallback reached its
`20,000,000` node limit with 22 boxes pending and an unresolved cell
`[0,931] x [0,931]` at `10^-12` scale. The coarse parameter box was
`c=[699999,700000]`, `d=[300390,300391]`,
`alpha=[642125,642126]`, `beta=[113424,113425]`,
`k=[-3627028,-3627027]` at scale `10^6`, converging to the exact sample.
The process has ended; its final output is in
`sofa-contact-disk-cover-20261206.log` in BB thread storage. The C++ interval
search was not Lean-checked as a complete subdivision tree.

The interval source SHA-256 is
`518ee1f9df96aec886b3f947add68d628b4319061e880689c59f39d7d05a7108`; the
binary SHA-256 is
`911279dde139c5ddf014d5bdf65e91dcfa1005141a32bc52d554ae05aae3e4c3`.

Reproduce the fixed-height attempt from the repository root:

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/extremal/contact_disk_cover.cpp \
  -o /tmp/sofa-contact-disk-cover
nice -n 10 /tmp/sofa-contact-disk-cover
```

## Exact corner witnesses and the limit of four-ball methods

Lean verifies two rational necessary-contact samples. In the first,
`bridge_contact_four_ball_corner_outside` proves that the corner `(0,0)` at
height three lies outside all four chord-ball sections. The theorem
`bridge_contact_shifted_ps_disk_covers_corner` shows that this corner enters
the `ps` ball if that particular sample is sliced at its midpoint height.
These statements concern only the four necessary contact points; neither
sample constructs a passing body.

A second endpoint sample is stronger. `ContactHeight.lean` verifies
`c=7/10`, `d=259/859`, `alpha=3/5`, `beta=111/1000`, and `k=-1000/259`:
`lambda=7/6`, `mu=7000/2577`, `lambda+mu=6671/1718<4`, the second-order
polynomial equals `566153701/2020318178>0`, and the endpoint coordinates are
`s_x=1`, `r_z=0`. Its theorem
`bridge_contact_endpoint_sample_corner_outside_full_balls` proves that the
corner `(x,z)=(0,0)` is farther horizontally from each of the four chord-ball
centers than the corresponding full 3D ball radius. The point therefore lies
outside these four balls at every height. No choice of horizontal slice can
make these four balls alone exclude that point for this contact tuple.
`bridge_contact_endpoint_sample_vertical_corner_gap` proves that the entire
vertical line `x=z=0` remains outside all four balls at every height. Its
segment from `y=1` to `y=5` lies in the straight arm, so the four balls do not
separate that arm at this pose. The body is not required to contain this line;
it shows why these four balls alone cannot give a connectedness contradiction.

The fixed-height `y=3` cover and the finite four-midpoint-height cover are
therefore both false as universal claims over the necessary contact domain.
The earlier random scan sampled 7,369 contacts without finding a gap, but it
missed this boundary example. `ChordHole.lean` also formalizes the connected
height projection: a connected body containing points at heights one and five
meets every intermediate height, including all four chord-midpoint heights.
`ContactHeight.lean` and `ChordHole.lean` replay with Lean exit 0; their current
SHA-256 values are `63cb28a0615d43eaf176b974348c2ae5e5aa977767795b3ac32fcd3321f77cc1`
and `bdbf4ac13c7161836d69cc4b693cf1f7f5da9d1a585b52d307e293617529b461`,
respectively. These results rule out this specific four-ball-only obstruction
argument, not a relaxation gap or a passing body.

Reproduce the formal checks from the repository root:

```sh
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/ChordHole.olean results/orourke-3d-sofa/upper/ChordHole.lean
lake env lean results/orourke-3d-sofa/extremal/ContactHeight.lean
```

The exact interval attempt over the four midpoint heights also terminated
without a certificate. It stopped at depth 100 near
`c=[699999,700000]`, `d=[306250,306251]`, `alpha=[598096,598097]`,
`beta=[113153,113154]`, `k=[-3787524,-3787522]` at scale `10^6`, with an
unresolved section cell `[0,931] x [0,931]` at `10^-12` scale. The high-
precision fallback processed 2,145,703 boxes and 384,430,044 spatial cells.
Its log is `sofa-contact-disk-height-cover-20261206.log` in BB thread storage.

The floating height scan remains useful as hypothesis evidence: over 7,369
random feasible contacts and a `21x21` spatial grid, the best of four heights
had no sampled gaps and worst margin `-0.04372327477467547`. It also prints the
first rational sample's grid gap (`4.04073344666e-05` at `y=3` and
`-0.00318356106553` at its best shifted height) and the endpoint sample's
positive best-of-four gap `0.00223985962878`. The exact endpoint theorem
explains why the random scan missed that boundary case.
Reproduce it with:

```sh
python3 results/orourke-3d-sofa/extremal/contact_disk_height_scan.py
```

The next contact-path attempt must use constraints from the complete passage
or additional material contacts. Adding only more candidate slice heights to
the same four balls cannot resolve the exact endpoint sample.

## Padded-ellipsoid interval route

The connected-chord theorem gives a larger forbidden set than its inscribed
ball: an ellipsoid with semiaxes `7D/40` and `D/8`, enlarged by a ball of radius
`D/4-1`. The `ContactEllipsoid.lean` lemma proves the useful inclusion that an
ellipsoid with semiaxes `17D/40-1` and `3D/8-1` lies inside that padded set.
It also Lean-checks the orthogonal projection identity used by the C++
ellipsoid quadratic. Thus its sections can exclude points the four ordinary
chord balls leave available. The proof file replays with exit 0 and no
warnings; SHA-256
`0ce0300bb0e87822dfef2957773b72afb53435df1001d6e52f04f9a506d008bb`.

At the exact endpoint sample, the `ps` inner ellipsoid contains the corner
`(0,0)` at `y=3` with strict margin. `EndpointEllipsoid.lean` composes the
exact scalar margin with the padded-set inclusion, so the corner belongs to
the empty padded ellipsoid for that chord. The ContactHeight and Endpoint
modules replay with Lean exit 0; their SHA-256 values are
`1c31e60099537fe66ceef9b4c6d7121957c2250119770d2e2245bf8194634d9e` and
`86582044efd92430facd89261b10cb6c1ddd27c3864b98c88e24c6c58855ee29`.
A floating scan of the padded inner ellipsoids on a
`21x21` grid found zero uncovered samples among the same 7,369 contacts, with
worst max-gap `-0.11655706795134324`. Its reproducible script is
`contact_ellipsoid_scan.py` (SHA-256
`78a03bd2cbb2417394602fb9f8a399cc8473382f6022ff73019d65802325b85c`). This
remains finite floating-point evidence.

Reproduce the Lean geometry chain from the repository root:

```sh
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/ChordHole.olean results/orourke-3d-sofa/upper/ChordHole.lean
lake env lean -o .lake/build/lib/lean/ContactEllipsoid.olean results/orourke-3d-sofa/extremal/ContactEllipsoid.lean
lake env lean -o .lake/build/lib/lean/ContactHeight.olean results/orourke-3d-sofa/extremal/ContactHeight.lean
lake env lean results/orourke-3d-sofa/extremal/EndpointEllipsoid.lean
```

The first ellipsoid interval run was invalid: it reused the sphere-section
height-offset signs in two adaptive plane choices. It was stopped, and its log
is marked `INVALID`; its counters are discarded. The corrected source computes
all signed offsets as `H - chord_midpoint_height` and is now running as PID
`85221` (BB exec session `72267`). No progress line or terminal certificate
has appeared yet. Its log is
`sofa-contact-ellipsoid-cover-fixed-20261206.log` in BB thread storage.

Corrected source SHA-256:
`574322effda283a0914e2a2b88493b07f558aac8be0a9c6d64ffd0683a07e53a`.
Binary SHA-256:
`9d3b6d682b51a3e3d192ed0303237e5172f84018710d9c316209aa1dbc4f0ed1`.
Reproduce from the repository root:

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/extremal/contact_ellipsoid_cover.cpp \
  -o /tmp/sofa-contact-ellipsoid-cover-fixed
nice -n 10 /tmp/sofa-contact-ellipsoid-cover-fixed
```
