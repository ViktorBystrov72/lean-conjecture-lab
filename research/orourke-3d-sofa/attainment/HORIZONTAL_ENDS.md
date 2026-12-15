# Projection of the ends for two horizontal contact lines

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=\kappa_2=0$. Use the original body $B$ and all
available labels on its marked trace. No inward direction at either
threshold is assumed.

**Theorem.** All the top points project to the second inner line in
abscissa, and all the bottom points project to the first inner line
in the third coordinate. In the frame at the switch,
$$
    y_m=H\ \Longrightarrow\ x_m=\alpha_2,\qquad
    y_m=0\ \Longrightarrow\ z_m=\alpha_1\qquad(m\in B).          \tag{1}
$$
The values of $z_m$ on top and $x_m$ on the bottom are unrestricted
by this assertion. In particular (1) does not require the two
corners of the inner lines at the ends to belong to the body.

By [proper reversal](END_CORRECTION.md#statement) it suffices to prove
the top assertion. Suppose it fails and choose $\epsilon=\pm1$ with
$$
               \min_{m\in B,\ y_m=H}\epsilon(x_m-\alpha_2)<0.   \tag{2}
$$
We will remove first outer planes with $\epsilon d>0$ on either
slope sign. Here $d=c$, $e=a$, $v=t+ed$ and $|d|+|e|=O(t^2)$.

## Choosing the stopping levels

Use $W_i,\psi_i,B_i,N_i$ on the sign $\sigma=\pm1$ from
[the profile estimates](SMALL_MARGIN.md#the-two-profiles). For each
small $U>0$ define, in each row independently,
$$
 n_i(U)=N_i(U),\qquad h_i(U)=\min\{u\ge U:W_i(u)\le K n_i(U)u\}.
$$
Take a single sufficiently large fixed $K$. We have $n_i(U)>0$
by $B_i(U)>0$, and $n_i(U)=o(U)$ by the
[translation estimate](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support).
The [stopping argument](SMALL_MARGIN.md#extending-an-interval)
with scale $n_i(U)$ gives $h_i(U)\to0$ and
$$
        \psi_i(u)\le C n_i(U)u\qquad(0\le u\le h_i(U)),         \tag{3}
$$
with $C$ independent of $K$. In particular we can take $K>4C$.
There is no curvature of $B_i$ for $U\le u<h_i(U)$ if $h_i(U)>U$.
Indeed at the first curvature point the estimate $W_i\le C'B_i$
already forces the stop, since $B_i(u)\le n_i(U)u$ up to and
including that point and $K>C'$. Thus
$$
 U\le U'<h_i(U)\quad\Longrightarrow\quad
        n_i(U')=n_i(U),\qquad h_i(U')=h_i(U).                   \tag{4}
$$
The first equality uses the right derivative. The second follows
from the identical stopping test over the remaining interval.

## A comparison in a rectangle

Fix $0<a<b<b'<B_0$ and $c_0>0$. Take $T\to0$, $0<r=o(T)$ and
assume
$$
         \Phi_1(\sigma u)\le u^2/8\qquad(r\le u\le B_0T).       \tag{5}
$$
Set $U=b'T$, $n_i=n_i(U)$, $h_i=h_i(U)$ and $\ell_i=\sqrt{n_i h_i}$.
By [the chord with end cuts](END_TRANSFER.md#extending-the-chord),
$n_i\le Cr\omega(Cr)\le Cr$ for both rows. On a rectangle of side
lengths $w_q,w_l$ in the first free outer box use the old graph
$X_1=1-f(q,l)$ with $q=z-\alpha_1$, $l=y-Y_{01}$. Let $E$ be its
differentiability points with gradient $(t,d)$ satisfying
$$
              aT\le\sigma t\le bT,\qquad \epsilon d\ge c_0 t^2 .
$$
Then
$$
 \begin{aligned}
   |E|&\le C D^{1/2}\big(\sqrt{w_l/T}+\sqrt{w_q}/T\big),\\
   D&=r^7+h_1^4 n_1^3+h_2^4 n_2^3 .                            \tag{6}
 \end{aligned}
$$

### Changes to the two labels

For row $i$ use a cutoff in $u=\sigma s_i$, where $s_1=t,s_2=v$.
It rises linearly from zero to one on $[r,2r]$, stays one up to
$h_i-2\ell_i$, then falls linearly to zero by $h_i-\ell_i$.
Extend by zero off this interval of change and outside the local
patch. Use this weight $\theta_1$ in row one. In row two multiply
its cutoff by a second factor rising continuously from zero to one
as $W_2(u)/(n_2u)$ goes from $K$ to $2K$, constant beyond the two
levels. Call the product $\theta_2$. Every positive weight satisfies
$W_i>0$ and $\psi_i\le W_i/4$ by (3), the stopping test and, for
row one up to $U$, (5). Thus the
[centering inequality](SMALL_MARGIN.md#centering-one-row) holds.
At strictly intermediate weights we have either $r\le u\le2r$
or $W_i(u)\le C n_i u$. For the upper transition this follows
from $W_i(h_i)\le K n_i h_i$ and the quadratic comparison there.

Use two copies of the labels as in
[the finite change](SMALL_MARGIN.md#the-final-change-of-the-two-labels).
On $A$ center only row one with weight $\theta_1$. On $D$ center
row one at fixed $(v,e)$ with a smaller weight $\lambda$, defined
below, and then center row two with $\theta_2$ at fixed new first
row. Over switches run the first weight from $\theta_1$ to $\lambda$
and then the second from zero to $\theta_2$. Both rows remain full
on $B$ along these arcs. Their label is $D$. The closed graphs
with these arcs project onto the old compact connected source with
connected fibers. In particular the new source is connected.

Choose fixed $0<a'<a<b<b''<b'$. Write $\tau=c_0a^2/4$. Take
$\lambda$ supported in
$$
        a'T<\sigma t<b''T,\qquad \epsilon d>\tau T^2,
$$
with $0\le\lambda\le 1-\xi$, where $\xi>0$ is a small fixed
constant. Make it $1-\xi$ on a closed enlargement of the target
slope interval inside this band when $\epsilon d\ge 2\tau T^2$.
Continuous cutoffs with these properties exist. Throughout this
support $\theta_1=1$, since $\ell_1/h_1\to0$. Choose $\xi$ so small
that $\xi |d|\le\tau T^2$ on the support, using $|d|\le C t^2$.
Retaining a fixed positive fraction of $d$ on $D$ will determine
which top points can be selected.

### The height check on the upper label

Where $\lambda>0$ and $\theta_2=1$, the final second width is full
on $B$. Where $\lambda>0$ and $\theta_2<1$, we have $\sigma v\asymp T$
and $W_2(\sigma v)\le 2K n_2\sigma v$, since $v=t+O(T^4)$ and the
band stays below $U$ by a fixed multiple of $T$. Hence
$|e|=O(T n_2)=o(T^2)$. We claim that the second gate holds on all
of $B$ just after the first change, before any second centering.

In fact put $d'=(1-\lambda)d$, $t'=v-ed'$. Then
$\epsilon d'\ge\xi\tau T^2$. The unit height row just after this
change has the uniform expansion
$$
 n'_y=(-d'+o(T^2),\ 1+O(T^4),\ o(T^2)),
$$
by the cross product of the unit rows in directions $(-v,e,1)$
and $(1,d',t')$. Any limiting maximizer $m$ for this height must
minimize $\epsilon x$ on the original top. Compare to any fixed
top point, discard $y_m-H\le0$ before passing to the limit, and
divide by $|d'|$. By (2) all limits satisfy
$\epsilon(x_m-\alpha_2)<0$ uniformly.

If the claim fails along a sequence, take a point $b'$ with failed
transverse test and a new height maximizer $m$ with
$n'_y\cdot(m-b')>1$. The transverse test is unchanged and the old
height difference was at most one. In the limit $z_{b'}=1$,
$y_{b'}=H-1$ and $x_{b'}=\alpha_2$ by the contact line equation.
Along the first change at fixed $(v,e)$ the derivative of the
height difference in $d$ tends uniformly to $\alpha_2-x_m$ by
[the fixed row calculation](SINGLE_OUTER.md#a-change-with-no-loss-of-material).
The increment $-\lambda d$ has sign $-\epsilon$, so the height
difference strictly decreases, a contradiction. This argument
allows arbitrarily small positive $\lambda$.

### Loss and gain

Whenever a partial row is centered, use
[the raised minimum](END_TRANSFER.md#choosing-the-height-support)
in that row's chart, measuring from the appropriate end. On $D$ with
$\theta_2<1$ start this calculation after the preliminary change,
which was just shown to preserve the gate on $B$. It leaves the
second transverse data unchanged, and the fixed first row still
tends to its original limit. With weight zero use the ordinary
extremum, and with weight one use fullness. On both label copies
all possible losses are now at the two ends. By (3) and the
[projection and line counts](END_TRANSFER.md#counting-losses-and-retaining-the-material)
with $(a,h)=(n_i,h_i)$ off the lower transition, their total
volume is at most $CD$. The lower transitions use $(a,h)=(r,4r)$
and the ordinary quadratic estimates. The same end directions on
minimal material, attachment in the free box and use of actual
extrema for the competitor apply. Neither threshold needs a cut.

Write $1-g$ for the new first outer graph. Every new plane contains
$B$ on its inner side, so $g\le f$. Maximality gives
$\int(f-g)\le CD$ on the rectangle. The columns attach to the
surviving old graph. In a fixed sufficiently small free box the
other tests have uniform room, and the new graph converges to the
old one since all changed planes tend to the switch plane, which
is retained. At common differentiability points of $E$ either the
horizontal derivatives of $f,g$ differ by at least $cT$ or the
vertical ones by at least $cT^2$. Indeed a new slope horizontally
close to the target comes from the closed enlargement where the
first cutoff is one. The shift of $t$ is $o(T)$ there, and a slope
outside a fixed comparable band cannot enter it, since the relative
shift tends to zero. The second change leaves the new first plane
fixed. At such horizontal slopes on all copies and joining arcs the new
vertical slope
multiplied by $\epsilon$ is at most $2\tau T^2$, by the choice of
$\lambda$. This is at most half the target lower bound. Applying
[the convex line estimate](PARTIAL_PLANES.md#passing-from-volume-back-to-area)
with scales $T,T^2$ on the two kinds of sections, then Cauchy–Schwarz
in the other coordinate, proves (6).

## Restricting the last crossing

As in the [one-sign estimate](NEGATIVE_TILTS.md#a-bound-on-the-last-crossing),
consider original first planes $tq+dl-A$ with $T=|t|\to0$,
$\epsilon d>0$ and $A\le C_1 L T^2$ for some $L\downarrow0$.
For $\sigma=\operatorname{sign}t$ the last crossing $r<T$ of
$\Phi_1(\sigma r)=r^2/8$ exists by the
[upper limit on both sides](OSCILLATING_SUPPORT.md#reaching-the-upper-coefficient)
and $\Phi_1(t)=o(T^2)$. Monotonicity gives $r=o(T)$. We have
$$
                            r\le C L T.                         \tag{7}
$$
Otherwise $A=o(Tr)$ along a subsequence. The
[forced patch](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
with signed coordinate $\sigma q$ gives area at least $cr^2/T$
in a rectangle of lengths $Cr,Cr/T$. Almost all its points have
signed horizontal slope between $T/2$ and $C_2T$, vertical slope
of sign $\epsilon$ with magnitude at least $c_0$ times squared
horizontal slope, and intercept ratio tending uniformly to zero.
Indeed interpolation with the material maximizer at $r$ forces
the sign, and the realizing plane with an inner endpoint gives
the magnitude. The gap extends past the essential supremum of
the occupied slopes by a fixed fraction of $T$, by monotonicity
and the $O(T)$ local Lipschitz bound as in
[the closing estimate](NO_ISOLATED_PAIR.md#closing-the-estimate).
After passing to a convergent subsequence of normalized suprema
we can use fixed band constants in (6). This yields
$$
             c r^2/T\le C D^{1/2}\sqrt r/T,
$$
impossible since $n_i\le Cr$ and $h_i\to0$ give $D=o(r^3)$.

## Summing the stopping costs

For small $l>0$ put $p(l)=\sqrt{\partial_+ f(0,\epsilon l)}$,
where the derivative is that of $l\mapsto f(0,\epsilon l)$.
This is positive, nondecreasing and tends to zero at zero by
uniqueness of the outer contact, local filling and freeness. Take
$P=p(L)$ for $L\downarrow0$. Split $(0,L)$ into the dyadic ranges
$S/2<p(l)\le S$ with $S=2^{-j}P$, $j\ge0$. For each range of
positive length $w$, the [short interval construction](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable)
through its test at the upper endpoint gives area at least $c S w^2$
in a rectangle of lengths $C S w,w$, at points with
$$
   c_2 S\le |t|\le C_2 S,\qquad \epsilon d\ge c_0 t^2,
                     \qquad A\le C_1 L t^2 .
$$
That construction uses only the first graph and the transverse
inner endpoint, so applies to these line coefficients.

Select one of the two slope signs with at least half this area.
All occupied slopes of that sign satisfy (7) and have
$\Phi_1(t)=o(S^2)$ uniformly. By monotonicity from any one of
them, the support is $o(S^2)$ down to $c_2 S$. By the local
Lipschitz estimate it stays below $u^2/8$ for a fixed fraction
of $S$ above that chosen slope. More explicitly, partition
$[c_2,C_2]$ into a fixed finite number of intervals of length
less than a quarter of this fraction. Keep an interval carrying
a fixed fraction of the area on the chosen sign. Use (6) with
$T=S$, the endpoints of this interval as $a,b$, and $b',B_0$
a little larger than $b$, fixed for this interval. By (7) and
the extension just proved, (5) holds with $r=C_3 L S$ for a
fixed sufficiently large $C_3$. Thus $n_i\le C L S$ at
$U=b'S$. Comparing the lower area bound with (6) gives
$$
       c S w^2\le C\sqrt{D w/S},\qquad
       w\le C\left(L^{7/3}S^{4/3}+
                   \sum_{i=1}^2 h_i(b'S)^{4/3} n_i(b'S)/S\right). \tag{8}
$$
All constants can be fixed for sufficiently small $L$. Indeed any
sequence violating the uniform bounds would admit the same estimates
on a subsequence with a fixed sign and interval.

The first term sums to $O(L^{7/3}P^{4/3})=o(L)$. For a fixed row,
sign and retained interval consider just the scales assigned to
these data. Write $h=h_i(U)$, $n=n_i(U)$. The scales with $h\le 2U$
contribute at most $C L P^{4/3}$. Group the rest by equal stopping
level $h$. Within a group $n$ is constant by (4), and there is a
smallest $S_*$ since $h_i(U)\to0$ at zero. Thus
$$
        \sum_{S\text{ in group}} n/S\le 2n/S_*\le CL .
$$
For different such groups the intervals $(h/2,h)$ are disjoint.
Indeed for two scales $U_1<U_2$ with different stops, (4) gives
$h_i(U_1)\le U_2<h_i(U_2)/2$. Consequently the sum of $h^{4/3}$
over these groups is at most a constant times the largest $h^{4/3}$,
which tends to zero with $P$. The contribution of all groups is
$o(L)$. This argument works first on any finite set of scales with
the same bounds, hence also for the series.

The lengths on the left of (8) sum to $L$. The right side sums to
$o(L)$, contradicting (2). This proves (1).

## A second check of the summation

Here is a telescoping proof for the last terms in (8). Work with
one fixed row, slope sign and retained interval, with scales listed
in decreasing order. Write $q=n/S$, $F=CL$ so $0\le q\le F$.
For consecutive triples $(U,h,q),(V,g,z)$ we have $2V\le U$ and
by (4) either $g\le U$ or $g=h$ and $z\ge2q$. Put
$$
                   R(U,h,q)=(12F-2q)(h+U).
$$
Then $h q+R(V,g,z)\le R(U,h,q)$. In the first case
$4(g+V)\le3(h+U)$ since $h\ge U$. The decrease in $R$ is at least
$(10F-9F)(h+U)$. In the second case the increase in $q$ alone
releases at least $2q h$. At the last scale $h q\le R(U,h,q)$.
Every finite sum of $h q$ is thus at most $12F(h_0+U_0)$, with
subscript zero indexing the first occupied scale. This is $o(L)$
and bounds the required sum since $h^{4/3}\le h$ at small levels.

[HorizontalEnds.lean](HorizontalEnds.lean) checks this finite sum,
the scalar top selection and rate sign, and the cancellations after
squaring the rectangle bounds. The changes of rotations, the stopping
rule and the area estimates are written proofs.
