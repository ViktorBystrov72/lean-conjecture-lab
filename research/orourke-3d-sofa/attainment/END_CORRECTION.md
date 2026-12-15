# A signed end condition and a correction using both rows

The [area estimate](GAP_AREA.md) can be used even when a top
point has $z=1$. The extra motion changes both transverse
directions. There is also a useful test on each sign separately.

## Statement

Use just hypotheses 1, 2 and 4 of [the area estimate](GAP_AREA.md).
In particular the two outer contacts are isolated and free, both
thresholds have the specified height convention, and an inward
direction is required at the *second* threshold. For a sign
$\epsilon=\pm1$ put
$$
 \begin{aligned}
 G(x,y,z)&=\kappa_1 x+\kappa_2 z,\\
 B_-^\epsilon&=\mathop{\rm argmin}_{b\in B,\ y(b)=0}\epsilon G(b),
 &B_+^\epsilon&=\mathop{\rm argmax}_{b\in B,\ y(b)=H}\epsilon G(b).
 \end{aligned}
$$
Replace hypothesis 3 there by the following two conditions for
this sign.

* Either $B$ misses $\{x=0,y=1\}$ or $x>0$ on $B_-^\epsilon$.
* Either $z<1$ on $B_+^\epsilon$ or $\kappa_1\kappa_2\ne0$.

Then the same area estimate holds on this sign. Moreover,
$$
                 \liminf_{s\downarrow0}
                 \frac{\Phi_1(\epsilon s)}{s^2}>0 .              \tag{1}
$$

If the conditions work for both signs this configuration is
impossible by [oscillation](OSCILLATING_SUPPORT.md). In particular
if $\kappa_1\kappa_2\ne0$, the presence of **both** a bottom
corner $x=y=0$ and a threshold point $x=0,y=1$ is necessary.
The bottom corner must minimize $\epsilon G$ on the bottom for
each sign on which (1) fails.

If the inward direction holds at both thresholds, apply this also
to the proper reversal $(x,y,z)\mapsto(1-z,H-y,1-x)$. Thus for
nonzero $\kappa_1,\kappa_2$ all four contacts
$$
        \{x=0,y=0\},\qquad \{x=0,y=1\},\qquad
        \{z=1,y=H-1\},\qquad \{z=1,y=H\}                       \tag{2}
$$
are necessary. Each is a single point by the line equations.
In the reversed charts the two coefficients are
$-\kappa_2,-\kappa_1$, the sign of the first slope is reversed
relative to the old second slope, and the new linear function
$G$ differs from the old one by a constant.

## Selecting the ends

In the local trace and in the first interpolation of
[the band construction](GAP_AREA.md#using-the-upper-label-alone-inside-the-gap),
the unit middle row has the uniform expansion
$$
                   n_y=e_y+t(\kappa_1,0,\kappa_2)+O(t^2).
$$
Indeed $c=-\kappa_1t+O(t^2)$, $a=-\kappa_2v+O(v^2)$ and
$v=t+O(t^2)$ throughout. Consider a sequence of such poses on
$\epsilon t>0$ approaching the switch. Any limiting height
minimizer lies in $B_-^\epsilon$. Compare with each fixed
bottom point, discard the nonnegative old $y$ coordinate of the
minimizer and divide by $|t|$. The maximum gives $B_+^\epsilon$
in the same way.

Consequently the lower height check in the first interpolation
still holds. If the first threshold is present, all relevant
limiting bottom witnesses have $x$ strictly positive. This gives
the same strict sign in the derivative with respect to $c$.
When checking the later upper height test we may use the selected
top set. Indeed we first let the later variation parameter
$\delta$ tend to zero at fixed $r,T$. A final witness then limits
to an old extremizer. Only afterwards do we use $T\to0$.
Equivalently one can take $\delta=o(T)$ in any contrary sequence.

This proves the change to a source using only $D$ on the inner
band. The bound $\Psi_2(\epsilon w)\le Crw$ in (5) of the area
estimate is unchanged. If all the selected top points have $z<1$,
its remaining proof now works as written. We treat the other case.

## A simultaneous correction at the upper end

Assume $\kappa_1\kappa_2\ne0$. Keep the first adjustment of
[the variation in the band](GAP_AREA.md#improving-the-first-row-and-controlling-the-gate).
In units of $\delta\chi$ its speed in $c$ is
$u=(c_*-c)/t^2$, bounded by a fixed $M_0$. It keeps $a,v$ fixed
and changes $t$ at speed $-au$. Keep the cutoff $\zeta$ in
the old $d_2$ from that proof.

**Replace** the second adjustment there. In the independent
coordinates $(c,t,a)$ add the vector
$$
            \delta\chi\zeta\,(C,R,-L),\qquad
                  R=-C/\kappa_1 ,                              \tag{3}
$$
after the first adjustment. Recompute $v=t+ac$ and normalize.
Choose $C$ so that $C\kappa_2<-(M_0+1)|\kappa_2|$, and
then take $L>0$ sufficiently large. All these constants are
independent of $r,T,\delta$. A speed $(C,R,-L)$ at the switch
has derivatives of the first outer, second outer and middle
unit rows given respectively by
$$
                 (0,C,R),\qquad (R,L,0),\qquad (-C,0,L).         \tag{4}
$$
These follow by differentiating the rows
$(1,c,t)$, $(v,-a,-1)$ and $n_z\times n_x$ with their normalizations.
The order and signs in (4) use the original physical frame.

* For an extremal pair of the full first width at the switch
  the first rate is $(C+\kappa_1 R)(y_o-y_b)=0$.
  Hence the change in that width in the second adjustment is
  $o(1)\delta\chi\zeta$, uniformly as $T\to0$ and then for
  sufficiently small $\delta$ at each fixed $T,r$. To see this
  bound, use extremal pairs before and after the adjustment to
  bound the difference in both directions. Their limits are
  extremal pairs at the switch. The derivatives along the
  shrinking segments converge to (4). Thus the strict improvement
  $c_2\delta\chi$ for small initial margins survives with
  $c_2/2$ in place of $c_2$. For initial margins at least
  $c_3t^2$ take $\delta$ sufficiently small at fixed $T$.
  Use the final support in the prescription for the outer wall,
  with $0<c_4<c_2/2$.
* For every active second transverse comparison with
  $d_2\ge K_0Tr$, the previous bound on $\Psi_2$ gives
  $Y_{02}-Y_2(b)\ge c_0/2$ at the inner point $b$, for large
  fixed $K_0$. At a limiting pair write $h=Y_{02}-Y_2(b)$.
  The physical differences in $x,y$ are $(\kappa_2h,-h)$
  by the second line equation. The second rate in (4) gives
  $(\kappa_2 R-L)h$, uniformly negative for $L>\kappa_2 R+1$.
  This applies whenever $\zeta>0$, even on the transition
  region. The first adjustment alone preserves the third row.
* For a limiting upper height comparison put
  $x_b=\alpha_2+\kappa_2$ at the threshold. If $\zeta=1$,
  the combined limiting height rate for top minus gate is
  $$
                  (u+C)(x_b-x_{\rm top})-L(1-z_{\rm top}).
  $$
  At $z_{\rm top}=1$ the second line equation gives
  $x_{\rm top}=\alpha_2$. The first term is at most
  $-|\kappa_2|$ by the choice of $C$, uniformly for
  $|u|\le M_0$. This strict bound with a smaller constant
  persists near those top points by compactness. On the rest
  of the selected top set, $1-z_{\rm top}$ is bounded below
  by a positive constant. Increasing $L$ handles that set too.
  This increase also improves the preceding transverse rate.

These strict tests allow exactly the same limiting argument as
in the area estimate. At a transverse failure from a point that
previously satisfied the transverse branch, the second adjustment
must have positive length. Divide by that length and use the
negative second rate. At a height failure with $\zeta=1$ use
the combined rate. For $d_2\le-2K_0Tr$ the exclusion by the
old transverse bound is unchanged. Thus losses can occur only
on the height branch with $|d_2|\le2K_0Tr$. The new coefficients
are still within $O(\delta)$ of the old ones, so the line count
and the volume estimate there are unchanged. The new outer
support prescription retains the strict gain on every active
target plane. This proves the area estimate on the stated sign.

If (1) failed, the lower limit on this sign would be zero.
The upper limit of the quotient in (1) is $\gamma_1$ on
**each** sign by the free low contact. The
[two-scale proof](NO_ISOLATED_PAIR.md#finding-a-larger-slope-with-a-small-intercept)
uses the area estimate only on the selected sign, contradicting
these two limits. This proves (1) and the assertions following it.

## Verification and scope

[EndCorrection.lean](EndCorrection.lean) checks skew symmetry,
the two transverse rates and the strict corner inequality in
the linearization. The passage to limiting pairs and the changes
of trace are written arguments. The test leaves open simultaneous
end contacts, some zero line slopes and thresholds without the
specified direction.
