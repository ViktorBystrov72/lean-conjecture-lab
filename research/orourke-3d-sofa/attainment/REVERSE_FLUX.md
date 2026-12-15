# A signed comparison for the horizontal outer graph

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$, $\kappa_2=0$. Let $\sigma k<0$ with
$\sigma=\pm1$. Suppose
$$
      \Phi_2(\sigma s)\le s^2/8\quad(r\le s\le B_0T),\qquad
                     0<r=o(T),\qquad T\downarrow0.
$$
For fixed $0<a<b<B_0$ the base area of the free second graph at
differentiability points with $aT\le\sigma v\le bT$ satisfies
$$
             \mathcal A\le C T r\omega_1(C_*r).                  \tag{1}
$$
Here $v$ is the horizontal derivative in $q_2$. Both tilt signs are
included. We give the substitutions and the gate checks for the
[signed integral argument](OUTER_FLUX.md), whose original statement
assumes two nonzero coefficients.

## Perturbing the lower label

Use $d=c+kt$, $e=a_{\rm row}$ and $v=t+ec$, with $a_{\rm row}$ the
coefficient in $n_z=(-v,e,1)/j$. Put
$$
 x=\sigma t,\quad Q=\sigma q_1,\quad l=Y_1-Y_{01},\quad
 F(x,d)=\sqrt{1+x^2+(d-\sigma kx)^2}-1,\quad F_0(x)=F(x,0).
$$
The variable $x$ here is a slope. We write $x_m$ for a material
abscissa. Take [the reverse cuts](REVERSE_CUTS.md) leaving room
on both sides of the band for nested cutoffs. Set
$$
       \rho=r\omega_1(C_*r),\qquad R=T\rho,\qquad \delta=R^2.
$$
Then $\rho=o(T)$, $R=o(T^2)$ and the join loss is at most
$CR^3=C\delta R$. Throughout a fixed enlargement of the band,
$\Psi_1(\sigma x)\le C x\rho$, with room for a further fixed
fraction of the argument. Only $A$ is required there. All first
planes there are original, including those at the inserted switch
interpolations. The second row is full on $B$.

For an original first plane put $\Delta=F(x,d)-A_1\ge c_*|d|$.
Its graph expression and inner inequality are respectively
$$
    p=xQ+dl-F(x,d)+\Delta,\qquad -X_1-xQ\le\Delta+dl.
$$
Choose a piecewise linear cutoff $\chi$ in $x/T$ supported strictly
inside the enlargement, equal to one near $[a,b]$. Write
$w=\delta\chi(x/T)$. First interpolate $e$ and the second outer
position towards the centered endpoint of the reverse cuts at fixed
$t,d$ with fraction $w/v^2$. Use no change outside the support.
Both second slacks on $B$ increase to at least
$(1-w/v^2)$ times their old value plus $c w$. Write $e'$ for the
new coefficient. We have $|e'-e|\le Cw$ independently of the
constants below.

Use $\phi(s)=\max(-1,\min(1,s))$. Let $\xi$ be zero for
$\Delta\le K R$, one for $\Delta\ge 2K R$ and linear in between.
For fixed positive constants use
$$
 \begin{aligned}
   x'&=x-Jw,        & d'&=d-LT w\xi\phi(d/R),\\
   \Delta'&=\Delta+w(C_1\rho-C_2T\xi),
                     & A_1'&=F(x',d')-\Delta'.
 \end{aligned}                                                    \tag{2}
$$
Recompute $t'=\sigma x'$, $c'=d'-kt'$, $v'=t'+e'c'$ and the height
extrema of $B$. Keep the interpolated second outer position in
centered coordinates. The perturbation is continuous on the source
and vanishes at the joins, marks and switch $p$ of the original
statement.

* For the second row the last step changes the interpolated slope
  by $O(w)$ and keeps $e'$ fixed. The cost is $o(w)$ at points
  approaching either second plane since $q_2\to0$ there and the
  normalization derivative tends to zero. Away from those planes
  half the old slack suffices. Thus each final slack is at least
  half the original post-cut slack plus $c'w$, for fixed $c'>0$.
* For the first height test take a point $b'$ failing the original
  transverse alternative and a final bottom witness $m$. Suppose
  $n_y'\cdot(b'-m)>1$. In a contrary sequence the limiting gate
  point has $x_{b'}=0,y_{b'}=1$. Since
  $n_y'=(kt+O(T^2),1+O(T^2),O(T^2))$, every limiting $m$ minimizes
  $\sigma k x_m$ on the bottom. This follows by comparison with
  each fixed bottom point, dropping $y_m\ge0$ before division by
  $|t|$. As $\sigma k<0$, the [bottom test](REVERSE_HEIGHTS.md)
  gives $x_m\to\max_{y=0} x_m>0$. At fixed $d,e$ the $x$ derivative
  of gate minus bottom height tends to $-\sigma k x_m>0$ by
  [the signed slope identity](ReverseCuts.lean). Thus the change
  $-Jw$ makes a strictly favorable contribution for sufficiently
  large fixed $J$. The other changes cost $O(w)+O(LTw)$ with the
  first constant independent of $J,L$. The old height was at
  most one for this same pair. This rules out the failure.
* At any lost first **inner** test with nonnegative original slack,
  that slack was $O(w)$. In particular $\Delta+dl\le CR+O(w)$ by
  the first support bound. Also $|Q|\le C_3T$ by the two probes of
  $\Psi_1$ at $\pm C T$ and $-X_1-xQ\ge-CT^2$. If $\xi<1$ then
  $|d|+\Delta\le C_K R$, giving $|Q|\le C'_K\rho$. For $Q\ge0$
  use $X_1\ge0$ and $X_1+xQ=O_K(R)$. For $Q<0$ subtract the test
  at $(1+\eta)x$ with a fixed small $\eta>0$ using
  $\Psi_1(\sigma(1+\eta)x)\le CR$. If $\xi>0$, take $K$ large
  enough that $|d|\ge R$ and $\operatorname{sign}(d)l\le-c_*/2$,
  using $\Delta\ge c_*|d|$ and bounded heights. The slack increment is
  $$
       w(-J Q+C_1\rho-C_2T\xi-LT\xi\phi(d/R)l).
  $$
  Choose $C_1>JC'_K+1$ and $Lc_*/2>C_2+JC_3+1$. The increment is
  positive both for $\xi<1$ and for $\xi=1$. This is impossible.

The estimates hold as $T\to0$ after all constants have been fixed.
The choice of $C_2$ below precedes that of $L$. All possible losses
are at the first outer graph.

## Integrating over both boxes

On a fixed free rectangle write $f=\max p$ for the original first
graph function and $g$ for its final counterpart. The switch plane
remains. We have $f\ge F_0^*(Q)\ge c Q^2$, using the original plane
at each sufficiently small signed slope and
$|F(x,d)-F_0(x)|=o(1)|d|$, $\Delta\ge c_*|d|$. Shrink the height
interval so this holds. Let $E$ denote the positive excess of the
join planes over $f$. Its integral on a slightly larger rectangle is
at most $C\delta R$. All other planes before (2) are original in this
box.

For clarity, the hypotheses of the [signed line calculation](OUTER_FLUX.md#a-signed-estimate-on-horizontal-lines)
can be verified directly. A changed plane can exceed $f$ only for
$|Q|\le C_4T$ by the quadratic bound. There its increment is
$$
 w\big[J(F_x-Q)+C_1\rho-C_2T\xi-LT\xi\phi(d/R)(l-F_d)\big]+O(w^2).
$$
Take $C_2$ large compared with $J|F_x-Q|/T$ in that strip, then
$L$ as above, and shrink the fixed height interval so $L|l|\le C_2/8$.
Since $F_d=O(T)$, the increment is nonpositive for $\xi=1$. For all
changed planes the upper bound is
$$
      \delta J\chi(x/T)(F_0'(x)-Q)+C\delta\rho .                 \tag{3}
$$
Indeed $F_x-F_0'=O(|d|)$, with $|d|\le C_K R$ if $\xi<1$ and
$|d|=O(T^2)$ absorbed by the negative term otherwise. For $\xi<1$
we also have $p\le F_0^*(Q)+C_K R$. Set $H=f-F_0^*(Q)$. Above
$H=M R$ for large fixed $M$, only join planes can give positive
excess. In the rest of the strip (3) gives exactly the bound (6) of
the signed line calculation with $s=f_Q$, after shifting $Q$ by
$\pm C\delta$. Unchanged planes have cutoff zero. Join planes also
have cutoff zero and use $E$ at the shifted argument. The second
difference costs $O(\delta^2)$ on each line. The signed term integrates
against $\partial_Q\min(H,MR)$ with a uniformly bounded multiplier
of bounded variation, since $F_0''$ is smooth and $s$ is monotone.
This costs $O(\delta R)$ on each line, including the endpoints.
The remaining errors cost $O(\delta\rho T+\delta R)$. Thus
$$
                         \int(g-f)\le C\delta R .                \tag{4}
$$

In the second box every post-cut plane is valid on the original
material. A cutoff in $\sigma v/T$ equal to one on $[a,b]$ can be
supported where $\chi(x/T)=1$, since $v=t+O(T^3)$. The second slack
bound and the [shifted gain calculation](OUTER_FLUX.md#gain-from-the-first-graph)
with step $C\delta/T$ give gain at least
$c'\delta\mathcal A-O(\delta^2/T^2)$. In particular the error is
$o(\delta R)$. Both boxes are free and disjoint. Only a shrinking
part of the first box can lose material. The same local displacement
and attachment argument includes surviving material and both sets
of gained columns in one connected competitor. Thus the signed
integral in (4) counts the entire change in the first box with the
loss sign. Maximality gives (1).
