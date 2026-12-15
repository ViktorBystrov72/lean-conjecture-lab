# A bound for the opposite support across a long gap

Under the hypotheses of [band removal](ANGULAR_CUTS.md), let
$T\downarrow0$, $r>0$, $r/T\to0$ and assume
$$
       \Phi_1(v)\le\beta\gamma_1 v^2\qquad (r\le v\le B_0 T)
$$
for fixed $B_0>0$, $0<\beta<1$. For any fixed $0<B_3<B_0$,
$$
                  \Psi_2(v)\le Crv \qquad(0\le v\le B_3T).       \tag{1}
$$
The constant allows arbitrary scale separation. We prove this
for the original body, using different trial traces for different
upper cuts.

## Support on the free segment

In the second material chart use a compact interval $K$ of
strictly low free contact heights, of positive length in the
interior of a longer such interval. Take the lower convex
envelope $b_Y$ of the full data $P_2(Y)$ of the original second
row at slopes $v\ge0$, including zero and using a common fixed
small cutoff. Its domain contains a fixed interval $[0,v_0]$.
The [free low segment argument](SINGLE_OUTER.md#a-centered-width-estimate-without-a-global-inward-hypothesis)
and [height concavity](TILTED_ROWS.md#translation-tests) give,
with $B_*(v)=\int_K b_Y(v)\,dY$,
$$
 \begin{aligned}
   0\le b_Y(v)&\le C B_*(v)\qquad(Y\in K),\\
   \Psi_2(v)&\le\sup_{0\le Y\le H} b_Y(v)\le C B_*(v),\qquad
                   0\le B_*(v)\le Cv^2 .                       \tag{2}
 \end{aligned}
$$
In particular subgradients on $K$ at small positive $v$ are in
$[0,Cv]$ by comparison with $2v$.

In fact, uniformly on $K$ for all sufficiently small positive $v$,
$$
        b_Y(v)=\max_{b\in B,\ Y_2(b)=Y}(-X_2(b)-v q_2(b)).       \tag{3}
$$
One inequality follows by interpolation of full inner planes.
For the other take $Q\in\partial b_Y(v)$. In the box at the free
contact the old inner boundary at $q_2=-Q$ has
$$
         X_2=b_Y^*(Q)=\max_{x\in[0,v_0]}(xQ-b_Y(x)),
$$
where we can use the whole envelope domain as $[0,v_0]$.
Indeed this is the maximum over the original full data, the
negative slopes give at most zero since their data here are
nonnegative, and all remaining clauses have slack in this box.
The local feasible material fills inwards from this graph by
maximality. The graph point approaches the free segment uniformly
since $Q=O(v)$ and $0\le b_Y^*(Q)\le vQ$ for this subgradient.
At it $-X_2+vQ=b_Y(v)$, proving (3).

## A comparison at a selected upper cut

Use [band removal](ANGULAR_CUTS.md) at scale $h$ with $r/h$
sufficiently small and the prescribed gap extending beyond the
window by a fixed fraction of $h$. Write $s\asymp h$ for its
upper endpoint, $a=2r$, and $E=\Psi_2(s)+r^2$. On $[a,s]$
raise $b_Y$ to its chord, retaining it elsewhere, and call the
result $g_Y$. It is convex. For small $Q\ge0$ we may reduce the
inner endpoint in the free box from $b_Y^*(Q)$ to $g_Y^*(Q)$.
There is no local full second test at an interior slope of the
chord. All retained full data majorize $g_Y$ at their slopes.
Any newly inserted full plane has its inner test valid on $B$,
so (3) gives the same majorization at its slope. All partial
second tests nearby have height slack. The other clauses are
strict throughout a sufficiently small box. The larger feasible
region attaches to the old graph by segments parallel to $X_2$,
and the whole old graph in this box survives. The only possible
losses approach the disjoint first threshold and second outer
point. To see disjointness from the first threshold, the compact
free interval is strict for the other transverse pair.

Here is the gain on a fixed height. Almost everywhere on the
domain use derivatives of the convex functions. For $Q\ge0$,
$$
     b_Y^*(Q)=\int_0^{v_0}(Q-b'_Y(x))_+\,dx
$$
since $b_Y(0)=0$ and the integrand before taking its positive
part is nonincreasing. The same holds for $g_Y$. Their difference
is nonnegative and vanishes for $Q>Cs$, by (2) and the equality
of the two increments on $[a,s]$. A fixed small upper limit
$Q_0>Cs$ therefore suffices. Integrating first in $Q$ over
$[0,Q_0]$, the contribution at a derivative $u\in[0,Cs]$ is
$(Q_0-u)^2/2$. Constant and linear terms cancel, so the volume
gain per unit height is
$$
     \int_0^{Q_0}(b_Y^*-g_Y^*)\,dQ
       =\frac12\int_a^s |b'_Y(x)-\overline{b'_Y}|^2\,dx,         \tag{4}
$$
where a bar denotes the average over $[a,s]$. The change of
material coordinates has absolute Jacobian one. All counted
gains tend to the free segment. The
[connected component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
of band removal includes them and all survivors in a compact
connected competitor of diameter less than $M$. Maximality
bounds the integral of (4) on $K$ by $C(r^4+E^3)$. By Fubini
and Cauchy–Schwarz,
$$
      \int_a^s |B_*'(x)-\overline{B_*'}|^2\,dx
          \le C\big(r^4+B_*(s)^3\big).                          \tag{5}
$$
Here we used (2) at $s$ itself and $r^6\le r^4$.

## Iteration

Let $m(v)=B_*(v)/v$ for $v>0$. This function is nonnegative and
nondecreasing by convexity. If $c s\le t\le b s$ for fixed
$0<c<b<1$ and $t\ge4r$, compare $B_*(t)$ to its chord from $a$
to $s$. Integrating the derivative difference and using (5)
bounds the error by $C\sqrt{s}(r^2+B_*(s)^{3/2})$. Discard the
nonnegative contribution of $B_*(a)$ to the chord. Solving for
$m(s)$ gives
$$
 m(s)\le (1+C r/s)m(t)
       +C r^2/\sqrt{s} + C s\,m(s)^{3/2}.                       \tag{6}
$$
Indeed $t(s-a)/(s(t-a))\le1+C r/s$. By (2), $m(s)\le Cs$,
so the last term is at most $C s^{3/2}m(s)$. Absorbing it
multiplies the other terms by at most $1+C' s^{3/2}$.

Choose constants $B_3<l<u_0<B_0$ and $0<\tau<l/u_0$.
Use windows $[lh_j,u_0h_j]$ with $h_j=\tau^j T$. Apply band
removal with the same constants at each scale down to the last
one with $h_j\ge C_2 r$, where $C_2$ is fixed sufficiently large
that $r/h_j\le\epsilon_0$ and $lh_j\ge4r$. The gap hypothesis
is valid at all these scales. Successive selected upper cuts
$s,t$ have ratios between $\tau l/u_0$ and $\tau u_0/l<1$.
The last cut is of order $r$ and its $m$ value is $O(r)$.
Over this finite sequence, uniformly in its length,
$$
    \sum_s (r/s+s^{3/2})\le C,\qquad
                      \sum_s r^2/\sqrt{s}\le C r^{3/2}.
$$
These follow by summing geometric series. The product of the
multipliers in (6) is thus bounded. It follows that
$m(s)\le Cr$ at the first cut, which is above $B_3T$.
Monotonicity and (2) prove (1). This also bounds $\Psi_2(s)$
by $Crs$ at that very first cut.
