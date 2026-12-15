# A scale identity for two labels

This is a one-dimensional form of the Weiss monotonicity argument.
It applies to profiles with a continuum of height parameters. The
argument only needs two stationary variations and one comparison on
an interval. In particular there is no classification of solutions
of an obstacle problem in an infinite-dimensional space.

## Statement

Take a real Hilbert space $\mathcal H$, a fixed $e\in\mathcal H$,
and curves $w$ on $[0,\infty)$ with
$$
    v(s)=s^2 e/2-w(s),\qquad
    |w(s)|\le C s^2,\qquad |w'(s)|\le C s\quad\text{a.e.}
$$
Curves are locally absolutely continuous. Write $b_1,b_2$ for two
fixed bounded linear images of $w$ in Hilbert spaces. Consider a
nonempty class of such curves with two closed subsets $E_1,E_2$
of the half-line attached to each curve. Make the following assumptions.

1. The class is invariant under the positive dilations
   $w_R(s)=w(Rs)/R^2,\ E_{i,R}=R^{-1}E_i$. Its curves form a compact
   set for local $H^1$ convergence. It suffices that this holds on
   closed bounded intervals including zero.
2. For both $i$ the function $b_i$ is affine on every complementary
   interval of $E_i$ and $\|b_i(s)\|\ge c s^2$ with $c>0$.
3. With fixed endpoint values on every compact interval of positive
   times, the energy $\int\|w'\|^2/2$ cannot decrease under either of
   the following changes, for each smooth real $\eta$ supported in
   the interior of that interval and small $\varepsilon$ of either
   sign. Change $v$ by
   $$
        v\longmapsto (1+\varepsilon\eta)v,\qquad
        v(s)\longmapsto v(s+\varepsilon\eta(s)) .                 \tag{1}
   $$
   In both cases use $s^2e/2$ minus the new curve as the new $w$.
4. If an interval $[a,d]$, $0<a<d$, lies in both $E_i$, one may
   replace the **first** $b_i$ by its chord on that interval without
   decreasing the energy. Here we assume that $b_1$ is a coordinate
   in an orthogonal decomposition of $\mathcal H$ and other
   coordinates are left unchanged. Equivalently one can just assume
   that $b_1$ is affine on such intervals.

**These four conditions are incompatible.** The last comparison
represents releasing the full first slab while continuing to require
the full second one. Both the two-sided variations and this one-sided
comparison matter.

## Proof

With fixed endpoint values one can instead compare the integrals
$$
 I(a,d)=\int_a^d\left(\tfrac12\|v'\|^2+\langle e,v\rangle\right)\,ds.
$$
Indeed the cross term in $\tfrac12\|se-v'\|^2$ integrates by parts
to this potential plus a fixed boundary term. For the first variation
in (1) the coefficient of $\varepsilon$ gives
$$
    (\langle v,v'\rangle)'=\|v'\|^2+\langle e,v\rangle .
$$
For the second, put $t=s+\varepsilon\eta(s)$ in the integral of the
changed curve. The derivative term acquires the multiplier
$1+\varepsilon\eta'(s)$, the potential its reciprocal, where
$s=t+O(\varepsilon)$. Thus in distributions
$$
       \left(\tfrac12\|v'\|^2-\langle e,v\rangle\right)'=0 .
$$
The constant vanishes by the bounds at zero. The first identity now
gives, almost everywhere,
$$
   I(0,R)=\int_0^R\|v'\|^2\,ds,\qquad
   \langle v(R),v'(R)\rangle=\tfrac32 I(0,R).
$$
Again the integration constant vanishes at zero.

Consequently the locally absolutely continuous quantity
$$
 \mathcal W(R)=R^{-3}I(0,R)-R^{-4}\|v(R)\|^2
$$
satisfies the exact identity
$$
       \mathcal W'(R)=R^{-3}\|v'(R)-2v(R)/R\|^2
                       \quad\text{a.e. on }(0,\infty).            \tag{2}
$$
It is nondecreasing. Equality throughout an interval forces $v/s^2$
constant there by absolute continuity. Furthermore
$\mathcal W_w(R)=\mathcal W_{w_R}(1)$. By compactness choose a member
maximizing $\mathcal W(1)$, which depends continuously on the curve
in $H^1([0,1])$. For this member $\mathcal W$ is constant for $R\ge1$
by dilation invariance and monotonicity. Thus $w(s)=s^2 w(1)$
for all $s\ge1$. Both $b_i(1)$ are nonzero. Neither $b_i$ can be
affine on any open interval there, so both $E_i$ contain $[2,3]$.
The last comparison is impossible, since the chord strictly decreases
the energy of a non-affine Hilbert-valued curve with fixed endpoints.
This proves the assertion.

## Why the allowed changes occur

In applications the vector $w$ consists of outer, high inner and low
inner profiles for each of two rows. At a given time $s$ and in a
row with coefficient $\gamma>0$, a possible wall position is an
affine function $h(y)$ of the height, subject to
$$
      c_y\le h(y),\qquad u_y\le \gamma s^2-h(y),\qquad
      b_y\le \gamma s^2-h(y)\quad\text{if the row is full}.        \tag{3}
$$
Each inequality is imposed on its own height set. Put $e=\gamma$
on all three coordinates of this row, so the common baseline is
$\gamma s^2/2$. Subtracting the baseline from $h$ makes (3)
independent of $s$ in terms of $v$. The conditions are conical.
Multiplying both $v$ and the centered affine function by the same
positive scalar, or changing their time together, preserves them.
The time change transports the required full-width sets too.
Releasing one full-width condition when the other holds leaves one
low coordinate free on the open interval.

These algebraic observations alone do not justify the comparisons
for a spatial passage. That step must account for the actual volume,
the rotations and the connectedness of the competitor.

## A finite comparison for the wall profiles

For the profiles in [the varying-axis comparison](TILTED_COMPARISON.md)
there is an alternative proof requiring **no differentiation of a
scale functional**. In this proof use $w$ itself, and put
$$
     J(R)=\tfrac12\int_0^R\|w'\|^2\,ds,\qquad
     D(R)=J(R)/R^3-\|w(R)\|^2/R^4 .
$$
Select a limit maximizing $D(1)$. This is possible by the same
compactness and dilation invariance as before. Hence $D(1+h)\le D(1)$
for $0<h<1$. The following argument uses only endpoint inequalities.
Set $X=\|w(1)\|^2$ and $A=J(1)$. Write $x=w(1)$ and $y=w(1+h)$.
By Cauchy–Schwarz and the weighted triangle inequality,
$$
 A+\frac{\|y-x\|^2}{2h}\le J(1+h),\qquad
 \frac{\|y\|^2}{1+h}\le\frac{\|y-x\|^2}{2h}+\frac{X}{1-h}.
$$
Elimination gives
$$
 \begin{split}
   A-X/(1-h)&\le (1+h)^3(A-X),\\
   (2-2h^2-h^3)X&\le (3-2h^2-h^3)A .
 \end{split}
$$
Thus $2X\le 3A$. One may let $h$ tend to zero, or if $2X>3A$
just take $h=(2X-3A)/(4X)$ to get a contradiction.

Choose any full row at time one, and let $b$ be the low coordinate
of the **other** row at that time. By the lower bound this vector
has positive norm. On $(0,1)$ use just the chosen label. The
quadratic profiles $s^2w(1)$ satisfy the wall inequalities (3) by
using $s^2 h_1(Y)$ for affine data at time one. The low coordinate
of the other row is unconstrained and can be changed to $s b$.
This saves $\|b\|^2/6$ of the quadratic energy.

Here is the precise modification near zero to make the comparison
compactly supported in positive times. Keep the old profiles
through $\delta>0$. On $[\delta,2\delta]$ use the linear interpolation
from $w(\delta)$ to zero, keeping any one label present at $\delta$.
Its feasibility follows by multiplying the affine choices at
$\delta$ by the same decreasing factor and using $s^2\ge\delta^2$.
At $2\delta$ both labels are possible with zero affine data.
On $[2\delta,3\delta]$ use $s^2w(1)$ times the linear cutoff
rising from zero to one, with the chosen label from time one.
Use $s^2w(1)$ up to time one thereafter, except that the released
low coordinate on $[2\delta,1]$ is the single chord
$(s-2\delta)b/(1-2\delta)$. Keep the original required labels
at $\delta$ and one, and both at $2\delta$. The required sets
are closed and (3) holds at the joins. All coordinates except
the released one cost $O(\delta^3)$ near zero. The energy of the
released chord tends to $\|b\|^2/2$. Comparing and letting
$\delta\downarrow0$ gives
$$
                    A\le\tfrac23 X-\tfrac16\|b\|^2 ,
$$
contrary to $2X\le3A$.

This proof only needs the ability to release a nonzero coordinate
at a single maximizing scale. No description of the gaps of the
two limiting sets or equality classification is used.

### Formal scope

[ScaleComparison.lean](ScaleComparison.lean) proves the finite
inequality and incompatibility with the strict saving. Its input
includes the endpoint cost inequality, the bound at a maximizing
scale and the trial comparison. The construction establishing these
inputs for the spatial problem is a written argument.

From the repository root with the pinned Lean toolchain:

~~~sh
d=research/orourke-3d-sofa/attainment
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/ScaleComparison.olean "$d/ScaleComparison.lean"
tmp=$(mktemp -d)
lake env leanexport ScaleComparison -- OrourkeSofa.ScaleComparison.no_release > "$tmp/scale.ndjson"
bin=$(lean --print-prefix)/bin
"$bin/leanchecker" --from-export "$tmp/scale.ndjson"
"$bin/lean4lean" --import "$tmp/scale.ndjson"
~~~
