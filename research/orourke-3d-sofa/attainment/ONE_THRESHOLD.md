# An inward direction at one threshold suffices

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement).
Use the old normalized tests, including both gates at the switch $p$.
Fix any [minimal connected subset](LINE_DIRECTIONS.md#removing-a-terminal-segment)
$B'\subset B$ of volume $V$, keeping the original supports of $B$.

**Theorem.** In each chart the point
$$
                  (X,Y,Z)=(0,1,\alpha_i+\kappa_i)
$$
belongs to $B'$. At each of these two points the active inward
normals of the original tests admit a positive dependence. Here
both alternatives at a tie count. This includes the case
$\kappa_1=\kappa_2=0$.

Equivalently, even one threshold missing from $B'$, or admitting a
common strictly improving direction, rules out this configuration.
For a threshold on $B'$ the equivalence follows by separation of
the compact set of active normals from zero in convex hull. A finite
combination suffices. The result concerns these particular switch
hypotheses. General attainment remains open.

Use [proper reversal](END_CORRECTION.md#statement) to put the
threshold with the asserted direction or absence second. We give
two modifications of [the small margin proof](SMALL_MARGIN.md).
The first is needed to find the patch. The second compares a finite
gain on that patch with all the transition costs.

## A fixed band

Write $u=\sigma t$ with $\sigma=\pm1$. Suppose
$$
   \Phi_1(\sigma u)\le\beta\gamma_1 u^2\quad(aT\le u\le bT),
        \qquad 0<a<b,\quad 0<\beta<1,\quad T\downarrow0 .
$$
The base area of differentiability points of the free first outer
graph with $aT\le\sigma t\le bT$ is $o(T^3)$.

Use the [fixed band comparison](BOTH_SIGNS.md#a-weaker-area-bound-without-end-separation)
with weight $\theta=\delta\chi/t^2$ on the slightly enlarged band,
first letting $\delta\downarrow0$ at fixed $T$. It keeps row two
fixed and centers row one, moving its outer plane as well. Throughout
the support of the change, $W_1\asymp T^2$ and $\psi_1=o(T^2)$,
so the [centering inequality](SMALL_MARGIN.md#centering-one-row)
applies. Keep both original labels where available.

* On $A$ prescribe [the raised minimum](END_TRANSFER.md#choosing-the-height-support)
  for the first partial gate. No old point fails its two alternatives
  together. By (4) there, every loss is at the unconditional lower
  support, of thickness $O(\theta W_1^2)=O(\delta T^2)$ in height.
  A lost point satisfies $-X_1-tq_1\ge-CT^2$. The two centered probes
  at $\pm KT$ with $K$ fixed sufficiently large give $|q_1|\le CT$,
  $0\le X_1\le CT^2$. On each line of fixed $X_1,q_1$ all changed
  minima improve at rate at least $1/2$ toward increasing $Y_1$.
  The lost volume is $O(\delta T^5)$.
* On $D$ use the actual upper support of $B$ in the new frame.
  Only the second partial gate can lose old material. At such a
  point $Y_2=1+O(T)$ and $-X_2-vq_2\ge-CT^2$. The probes at
  $\pm KT$ with arbitrarily large fixed $K$ give $q_2=o(T)$ and
  $X_2=O(T^2)$. Along decreasing $Y_2$ with $q_2$ and
  $X_2+C_0T^2Y_2$ fixed, all changed second gates improve in both
  alternatives for $C_0$ large. A displacement $O(\delta)$ suffices
  since a failed gate used the old height bound and the transverse
  test is unchanged. The total cost is $o(T^3)\delta$.

Here and below the first and second prescriptions are compatible
at a switch. Both rows there stay full on $B$, so the raised
minimum is the actual minimum. More generally we impose all
prescribed tests and use the [actual extrema of the competitor](END_TRANSFER.md#counting-losses-and-retaining-the-material)
for the normalized rotation trace. A limit of the changed clauses
at $p$ is an old test there. Losses on $B'$ can accumulate only at
the bottom end or the second threshold. At the end use the
[end directions](END_PRESSURE.md#directions-on-the-end-plane).
At the second threshold use the assumed direction, or compactness
if it is absent from $B'$. The [inward displacement](MOVING_SLABS.md#local-changes-preserve-the-material-component)
thus keeps all surviving points of $B'$ in a single component. The
free graph is filled also on $B'$ since every open subset of $B$
lies in $B'$ up to its closure. The gain per unit $\delta$ on the
target graph has a fixed positive lower limit by the centering
inequality and compactness of the active planes. Fatou's lemma and
maximality give the area bound.

## A finite change

By [oscillation](OSCILLATING_SUPPORT.md) there is a sign with
lower limit zero for $\Phi_1(\sigma u)/u^2$. Use the fixed band
bound above on that side. The [two-scale patch construction](FINITE_PATCH.md#a-patch-at-two-scales)
then supplies $r=o(T)$, $r>0$, a gap from $r$ to $B_0T$ with
$\beta=1/4$, and an interior patch of base area at least $cr^2/T$.
The construction uses only the one-row support and tilt estimates,
the fixed band bound at the upward crossing, and the inner endpoint
of a realizing plane. None involves a division by a line coefficient.
With $X_1=1-f$ and $l=Y_1-Y_{01}$ the patch satisfies
$$
  |q_1|\le Cr,\qquad |l|\le Cr/T,\qquad f\ge cTr .
$$
At almost every point every original first outer plane outside the
slope band $[a_0 T,b_1 T]$ in $\sigma t$ has slack at least $cTr$,
where $0<a_0<b_1<B_0$.

Use $b_1<b_2<b<b''<B_0$. By [the end cut and chord](END_TRANSFER.md#extending-the-chord),
$N_1(b''T)+N_2(bT)\le Cr$ (apply that estimate with $b''$ as the
inner cutoff). Apply the [stopping rule](SMALL_MARGIN.md#extending-an-interval)
with scale $r$ at $b''T$ and $bT$, respectively, obtaining
$h_i\to0$, $\ell_i=\sqrt{rh_i}$. Use the two weights and the
[closed label construction](SMALL_MARGIN.md#the-final-change-of-the-two-labels)
there. In detail the first weight rises from zero to one on
$[r,2r]$ and falls from one to zero on $[h_1-2\ell_1,h_1-\ell_1]$.
The second is the corresponding cutoff in $\sigma v$ multiplied
by the continuous cutoff in $W_2(u)/(ru)$ from $L$ to $2L$.

On $A$ use just the first weight and prescribe the raised minimum
as above. At weight one the row is full on $B$. On the two
transitions the [end loss estimate](END_TRANSFER.md#counting-losses-and-retaining-the-material)
gives $C(r^7+h_1^4r^3)$ in total, using $W_1(u)\le Cru$ at the
upper transition by the stopping rule and the quadratic comparison.
On $D$ first center row one with weight $\chi(\sigma t/T)Tr/t^2$
where $\chi$ equals one on $[a_0,b_1]$ and is supported strictly
inside $(0,b_2)$. Then center row two with its weight at fixed new
first row. Keep the actual upper support of $B$ for $D$. Insert the
same two interpolation intervals on switches. They keep both widths
full on $B$ and cost nothing. All $D$ losses occur near the second
threshold. By [the two line counts](SMALL_MARGIN.md#cost-of-returning-to-the-old-poses)
they cost at most $C(h_2^4+T^2)r^3$. In particular where the
preliminary change acts and the second weight is below one,
$W_2(u)\le 2Lru$, $u\asymp T$ and $u$ is separated from $h_2$
by at least a fixed multiple of $T$. This is the smaller box in
(10) of that comparison.

The total loss is $o(r^3)$ and the same two sets of inward directions
suffice. The first outer planes are exactly those in the finite
comparison. Its [slack estimate on the patch](SMALL_MARGIN.md#the-final-change-of-the-two-labels)
gives at least $c'Tr$ for all of them. The other tests are strict
in the free box. Attaching the corresponding columns gains at least
$c''r^3$, a contradiction.
