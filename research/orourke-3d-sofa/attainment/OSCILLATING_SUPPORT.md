# Oscillation forced by a single free outer contact

Use the [isolated outer point setting](SINGLE_OUTER.md) for
one row of a switch of a relaxed maximizer. In particular all
its inner contacts and its one outer contact satisfy
$Z=\alpha+\kappa Y$. The outer contact $o$ has height $Y_0$
strictly between heights of two strictly high inner contacts.
It is free, and so is a strictly low inner contact. The same
quadratic bounds on the local trace and the same availability
of full poses from both sides are assumed as there.

Write
$$
 \begin{aligned}
   q&=Z-\alpha-\kappa Y,\qquad \gamma=(1+\kappa^2)/2,\\
   \Phi(s)&=\max_B(X-1+s q),\qquad \Psi(s)=\max_B(-X-s q),\\
   A_R&=\max_B(X-1+s q+d_R(Y-Y_0)),\\
   d_R&=k+\kappa s,\qquad F_R=\sqrt{1+s^2+k^2}-1,\qquad
   P_R(Y)=F_R-A_R+d_R(Y-Y_0).
 \end{aligned}
$$
Here $X+kY+sZ$ is the unnormalized outer form of the row at
$R$. We use the exact tests
$$
  X-1+s q+d_R(Y-Y_0)\le A_R,\qquad -X-s q\le P_R(Y)
$$
with the second imposed on the full row or the high window.
Denote the minimum and maximum of the inner contact heights
by $m,M'$, respectively. Thus
$$
                       m<1<Y_0<M' .
$$

**Theorem.** The quotient $\Phi(s)/(\gamma s^2)$ has upper
limit one from **each** sign of $s$. On at least one side its
set of limit values is exactly $[0,1]$. In particular even a
one-sided second-order expansion on each side, with possibly
different quadratic coefficients, is impossible.

There are two sequences of balanced contact packets from
[the common distribution](FORCES.md), each carrying positive
weight on a transverse branch of this row, whose rotations
approach the switch. Along one sequence $d_R>0$, and along
the other $d_R<0$. Both have
$$
         \Phi(s)=o(s^2),\qquad A_R=o(|d_R|),\qquad
                      |d_R|\asymp s^2 .                         \tag{1}
$$
The signs of $s$ on these sequences need not be distinct.
The upper limits one can also be witnessed by packets, this
time with a low inner contact on a full row and $d_R=o(s^2)$.

## Why extremal packets can be used here

Fix the probability on packets of a marked maximizing trace.
Its induced contact distribution has the following property.
At every point of the material where every ball meets the
material and its complement in positive volume, the point belongs
to the union of the two compact endpoint images of the support
of this distribution. This is the
[perimeter implication](FORCES.md#surface-area-and-force-transmission).
Consequently we may approximate this point to arbitrary accuracy
by endpoints of branches having positive weight in actual
balanced packets. This approximation is used separately at
each chosen point. It does not assert positive weight at a
particular limit packet.

For endpoints tending to a free point over the switch, the
corresponding packet rotations must tend to the switch by
compactness. Indeed an endpoint lies on an active branch of
its normalized clause. Every limit satisfies the same closed
activity condition, including the weak failure of the companion
at a gate. All clauses from other rotations and the other
row and height tests at the switch are strict there. Near $o$
only the outer side of this row is possible. Near a free
strictly low inner contact only the full inner side of this row
is possible. In these statements the entries of the two marked
width tests are included among the fixed tests.

We recall the estimates from
[the centered width argument](SINGLE_OUTER.md#a-centered-width-estimate-without-a-global-inward-hypothesis):
$$
 0\le\Psi(s)=o(s^2),\qquad
 A_R=\Phi(s)+o(s^2),\qquad d_R=O(s^2),\qquad F_R=\gamma s^2+O(|s|^3).
                                                                    \tag{2}
$$
In particular $0\le\Phi(s)\le\gamma s^2+o(s^2)$ on both
sides. For the upper bound use the two high inner contacts.
Their heights bracket $Y_0$ and they require $P_R\ge0$
there, hence also at $Y_0$. Both signs of small slopes are
covered by the trace. At a rotation of this trace near the
switch, $s=0$ only at the switch.

## Exposing the two signs of tilt

Fix $\varepsilon\in\{1,-1\}$. In the material plane $q=0$
move the height to $Y_0+\varepsilon l$ for a small $l>0$.
The upper endpoint at this height and $q=0$ is at
$$
               X=1-f(l),\qquad
  f(l)=\max_R \big(\varepsilon l d_R-A_R\big)>0 .                \tag{3}
$$
Here use just the compact local part of the trace with some
room around the switch. To justify the formula, in a small
box about $o$ all other relevant tests have strict slack.
The tests of this outer family alone describe a hypograph
with a Lipschitz upper boundary in $(Y,q)$, obtained by
taking the minimum of the affine bounds. The switch gives
the ceiling $X=1$ and $f(l)\to0$. The hypograph is filled
locally by maximality. A point above the material but in
the hypograph could be joined to the contact and a nearby
ball could be added on the strict side. This is also the
[local component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
with a constant inward axis in this box. Since $o$ is the only
material point on $X=1$, the inequality in (3) is strict.

The point in (3) is on a Lipschitz surface with both phases
of positive volume in every ball. Approximate it by an outer
endpoint of a positive-weight packet branch as above. The
approximation can be taken sufficiently close that
$$
          \varepsilon l d_R-A_R\ge f(l)/2 .
$$
Indeed at the actual endpoint the outer test is an equality,
and its coefficients are uniformly bounded. Also all these
endpoints for $l\downarrow0$ have their rotations in the local
part, by the preceding compactness argument. As $A_R\ge0$ by
testing $o$, we get $\varepsilon d_R>0$ and $A_R/|d_R|\le l$.
Together with (2) this proves all but the lower bound on $|d_R|$
in (1). At the transverse inner endpoint $b$ of this branch,
$$
                        P_R(Y_b)=-X_b-s q_b\le\Psi(s).
$$
By (2) and boundedness of $Y_b$ this implies
$|d_R|\ge c s^2$, and gives more generally for **every**
active transverse branch of this row at this rotation
$$
                d_R(Y_0-Y_b)\ge \gamma s^2-o(s^2).             \tag{4}
$$
Its outer endpoint tends to $o$ by uniqueness. In particular
all these branches have the same strict height sign with a
uniform gap, also in the rotated coordinates. This completes
the proof of (1).

## Reaching the upper coefficient

The free low point supplies a nontrivial segment of free
low inner contacts, as in the proof of (2). Choose an interior
height $Y_*$ there with $m<Y_*<1$. At $(Y,q)=(Y_*,0)$ the lower
endpoint for $X$ is zero. Locally this lower boundary is a
Lipschitz graph of the full inner inequalities, since the
partial row is strict by low height and the other tests are
strict. Its points are again material, by local attachment.
At nonzero $q$ close to zero on this height the lower endpoint
is strictly positive, since every inner contact at the switch
lies on $q=0$.

Approach with $q$ on either fixed side and approximate each
boundary point by an inner packet endpoint $b$ with $X_b>0$
and $q_b$ of that same sign. It has a full row and a slope
$s$ with
$$
              0\le P_R(Y_b)=-X_b-s q_b\le \Psi(s).
$$
The first inequality follows because $Y_b$ is between two
inner contact heights, so the full row imposes nonnegativity
there by affinity in height. Hence $s$ is nonzero and has the
opposite sign to $q_b$. Nonnegativity at $m,M'$ and
$P_R(Y_b)=o(s^2)$ now give $d_R=o(s^2)$ and $P_R(Y_0)=o(s^2)$,
since $Y_b$ stays uniformly inside $(m,M')$. Thus
$\Phi(s)/s^2\to\gamma$ by (2).

This works for both signs of the slope. On a side containing
a subsequence from (1), continuity of the quotient away from
zero gives every intermediate limit by the intermediate value
theorem. For instance a twice differentiable centered support at
zero cannot realize this isolated outer point. The conclusion
also rules out a semialgebraic centered support near zero,
since a bounded one-variable semialgebraic function has a
limit on each side.

In fact the ratios of slopes witnessing the small and the large
coefficients can be very far apart. If $s_n$ on one side has
$\Phi(s_n)=o(s_n^2)$, then for any fixed $0<a<1$,
$$
         \sup_{a\le u\le1}\frac{\Phi(u s_n)}{(u s_n)^2}\to0
$$
by convexity and $\Phi(0)=0$. Along slopes $t_n$ witnessing the
upper coefficient on that side, every maximizer of
$X-1+t_n q$ has
$$
                           q=2\gamma t_n+o(|t_n|).
$$
Indeed compare the supporting line at $t_n$ with the upper
bound in (2) at $(1\pm\eta)t_n$, and let the fixed $\eta>0$
decrease to zero. The same derivative conclusion holds for
approximate maximizers up to error $o(t_n^2)$.

These are necessary conditions in the isolated-contact case.
Convexity alone allows oscillating quadratic quotients.
