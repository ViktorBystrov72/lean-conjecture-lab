# Area on the limiting graph at a fixed vertex

Use the [replacement theorem](VERTEX_REPLACEMENT.md) and its
hypotheses. Scale the slope and upper material coordinates by
$$
           (s,t)=(s,hr),\qquad (X,Y,z)=(h^2x,hy,h^2u).
$$
Write $q=(s,r)$, $C_h(q)=C(s,hr)/h^2$ and
$\Gamma(q)=r^2/(2w_0(s))$. The functions $\Gamma_h$ of the
replacement argument converge smoothly to $\Gamma$ on compact
rectangles. Work locally in the open arc times $0<r<\infty$.
All estimates on a fixed compact subrectangle can use slightly
larger ones there. The results for the layer $1\le r\le2$ apply
on every such rectangle by finitely many changes of scale.

Let $\sigma_h$ be the image of $h^{-3}\mu$ in the scaled chart.
Let $\lambda_h$ also record the scaled upper projection $\xi=(x,y)$
of each regular area sample. Thus the projection to $\xi$ on any
set of labels has density at most one for planar Lebesgue area.
Use local weak limits $\lambda,\sigma$ on a common subsequence.
They exist after extraction since the masses are bounded locally
and the material projections over each compact rectangle are bounded.
For the latter fact use $0\le Y\le3t$ on almost every conditional
upper face by the [full-face estimate](FIXED_VERTEX.md#a-pointwise-version-on-full-faces),
and $|X|\le KtY$ by the horizontal supports. For small positive
tilts the whole upper face is near zero uniformly on inner intervals
as in [the straight case](VERTEX_LATITUDES.md#comparisons-at-a-moving-plane).
The projection bound passes to limits by testing continuous
functions and exhausting the label domain.

**Theorem.** At $\sigma$-almost every label the conditional mean
of $\xi$ is $\nabla\Gamma(q)$. The projection of $\sigma$ to $r$
on each inner rectangle has a bounded density. In particular there
can be no atom in a limiting layer, even when the approximating
measures concentrate on shrinking intervals of unscaled longitude.
Almost every conditional distribution for a nonzero limit is
supported on a nondegenerate straight segment with samples on
both sides of the mean.

## A quantitative test for the horizontal mean

Take a real test $\eta$ supported in an inner rectangle with
$|\eta|\le1$ and Lipschitz constant at most one, extending by zero.
We will show
$$
   \left|\int (\Gamma_{h,s}(q)-x)\eta(q)\,d\lambda_h\right|
                                                    \le K h^{1/3}. \tag{1}
$$
The vertical estimate is already available. At a sampled slope
the reflected vertical components are between zero and $K h^{5/3}$
by [the opposite support bound](STRAIGHT_VERTEX.md#a-section-of-the-reflected-hull).
The upper conditional mean therefore satisfies
$$
             |\overline y-\Gamma_{h,r}|\le K h^{2/3}              \tag{2}
$$
by the common mean equation, since $\Gamma_{h,r}=r/\sqrt{1+s^2+h^2r^2}$.

For a large fixed $B$ and small $\epsilon>0$ change used labels by
$$
    q_*=q+\epsilon V(q),\qquad V(q)=(\eta(q),-B|\eta(q)|).
$$
At changed labels use upper constant $h^2\Gamma_h(q_*)$ and
reflected constant $w_0((q_*)_s)$. The original tests can be kept
along with the prescriptions on the boundary where $V=0$.
The same transport, component and reflected loss arguments as in
[the replacement](VERTEX_REPLACEMENT.md) apply. In particular the
loss on the reflected side is at most $K h^{17/3}$, independently
of $\epsilon$. All inserted scaled heights stay bounded above
and away from zero. The horizontal arc stays in the trace.

An old upper point violating one of these new planes satisfies
$$
             u+s_*x+r_*y>\Gamma_h(q_*)\ge c>0 .                 \tag{3}
$$
The old supports at horizontal slopes on both sides of $s_*$ give
$u+s_*x\le-c_0|x|$ for a fixed $c_0>0$. Thus $y\ge c_1>0$ and
$|x|\le K_1 y$. Use constants from a fixed larger rectangle
chosen before $B$. The old test at $q$ gives
$u+sx+ry\le C_h(q)\le\Gamma_h(q)$. By subtraction,
$$
         \epsilon|\eta|(B y-|x|)
                <\Gamma_h(q)-\Gamma_h(q_*)\le K_B\epsilon|\eta|.
$$
Choosing $B>K_1+1$ proves a uniform upper bound on $y$ in (3),
hence bounds on $x,u$ as well. This downward change of $r$ works
for either sign of the horizontal variation. It does not require
a second used tilt above the modified one.

## Uniform differentiation of the envelope

Use a fixed closed square in the $\xi$ plane large enough for the
preceding losses and all upper samples of the affected labels.
Write the old depth in scaled coordinates as
$$
            F(\xi)=\max_q\{q\cdot\xi-C_h(q)\},                  \tag{4}
$$
where the maximum uses the compact family of all upper moving
planes in the original cap, now in scaled coordinates. This can
have a large Lipschitz constant depending on $h$. Only bounded
values of $F$ will be used to identify the material roof. For
bounded $\xi,u$ the fixed tests and reflected moving tests hold
strictly for small $h$, by strictness at zero and compactness.
For the reflected moving tests use the positive minimum width
of the hull with interior. Thus in such boxes material agrees
with the region $u\le-F(\xi)$ by the
[local component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component).

For a lower bound on the new upper roof use the following auxiliary
change in the affine functions in (4), at all labels including
the unchanged ones,
$$
 \begin{aligned}
      b_q(\xi)&=\epsilon V(q)\cdot\xi
                   -\Gamma_h(q_*)+\Gamma_h(q),\\
      F_*(\xi)&=\max_q\{q\cdot\xi-C_h(q)+b_q(\xi)\} .
 \end{aligned}
$$
The true new upper roof is at least $-F_*$, since the change
uses the old (possibly smaller) constant $C_h(q)$ in place of
$\Gamma_h(q)$ as its starting value. For $\xi$ in the square,
$|b_q|\le K\epsilon$ and $|b_q-b_p|\le K\epsilon |q-p|$.
The latter follows by integrating the first derivative of
$\Gamma_h$ on the short segments, with uniformly bounded second
derivatives near the support of $V$, and using zero outside.

Where $F_*\ne F$, at least one old or new maximizing index has
$V\ne0$. There $F,F_*$ are bounded independently of $h$, since
$0\le C_h(q)\le\Gamma_h(q)$ on the support of $V$. Thus on the
square the volume difference on the upper side is bounded below
by $h^5\int(F-F_*)\,d\xi$. To check this directly at a decrease
of depth, the added vertical interval joins the old graph and all
other tests remain strict. At an increase, the possible loss is at
most the indicated thickness, since the old graph is a true roof
and the new planes allow $u\le-F_*$. Where the auxiliary change
vanishes there is no upper loss. No actual upper loss occurs
outside the bounded box by (3). All new gains here are in the
component containing the retained material.

At a differentiability point of $F$ put $q=\nabla F(\xi)$,
the unique old maximizing slope, and choose a maximizing slope
$p$ for $F_*$. Then
$$
 \begin{aligned}
 0&\le F(\xi)-(p\cdot\xi-C_h(p))\le b_p-b_q,\\
 0&\le F_*-F-b_q\le b_p-b_q\le K\epsilon\min(1,|p-q|).          \tag{5}
 \end{aligned}
$$
We claim the integral of the middle error in the second line is
$O(\epsilon^2)$. Only positive errors matter, so one of $p,q$
is in a fixed bounded set. Put $D=|p-q|>0$. Choose a signed
coordinate with $p_i-q_i\ge D/2$. At distance $l=4K\epsilon$
forward in this direction the directional derivative of $F$ is
at least $p_i-D/4\ge q_i+D/4$ by (5) and the secant bound.
If $q$ is bounded, truncating the derivative to a fixed sufficiently
large interval still gives an increment at least $\min(1,D/4)$.
When only $p$ is bounded and $q_i$ may be very negative, use
instead the first inequality of (5) with the bound $K\epsilon$.
The derivative after the step is then at least $p_i-1/4$.
Consequently an interval extending two units beyond both signs
of every bounded coordinate suffices in this case too. As in
[the planar increment estimate](VERTEX_REPLACEMENT.md#a-planar-estimate-for-almost-active-planes),
the integral of the truncated increment over the square is
$O(l)$ for each direction. Summing and using (5) proves the claim.

Taylor expansion of $b_q$ costs another $O(\epsilon^2)$ in the
integral. Wherever $V(q)\ne0$, the graph in (4) is a true upper
material sample up to a null set. Indeed it lies in the bounded
box and a supporting upper moving plane is active. Differentiability
there gives a regular point of the hull since the hull contains the
local material and lies under the same supporting plane. Conversely
all regular samples of affected labels are counted by the square,
up to zero area. Maximality and the reflected loss now give
$$
      \epsilon\int (\nabla\Gamma_h(q)-\xi)\cdot V(q)\,d\lambda_h
                         \le K(\epsilon^2+h^{2/3}).              \tag{6}
$$
Apply (2) to the vertical term, take $\epsilon=h^{1/3}$, and use
both $\eta$ and $-\eta$. This proves (1). Local weak convergence,
rescaling tests by constants and density of Lipschitz tests give
the asserted conditional mean.

## Secants and a density bound

Take a local Hausdorff limit $W_*$ of the used scaled directions,
working inside a larger compact rectangle, and one of the upper
tests in (1) of the replacement theorem. Each point $q$ of the
support of $\sigma$ belongs to $W_*$ and has a sequence of other
points of $W_*$ tending to it. Indeed at a nearby used point before
taking limits a component reaches the boundary of any small closed
disk around $q$ containing the point in its interior. Use the
[boundary bumping argument](MOVING_SLABS.md#two-geometric-facts-about-the-conditional-samples)
on the preimage of the disk in the trace. This works also for the
ellipses obtained by undoing the scaling. Pass to limits on the
circle, and take radii tending to zero.

For any $(q,\xi)$ in the support of $\lambda$ and any limiting
upper test $p$ in the working rectangle we have
$$
           (\xi-\nabla\Gamma(q))\cdot(p-q)\le K |p-q|^2 .       \tag{7}
$$
In fact at upper samples $C_h(q)=\Gamma_h(q)+O(h^{2/3})$ by
unit width and the reflected estimate, with $\xi\in\partial C_h(q)$.
Test at an approximating upper test and pass to the limit using
the uniform second derivative bounds. A point of the support is
approximable by such samples by weak convergence. The comparison
holds simultaneously with all $p$, since it uses only the support
of the limiting joint law.

For almost every $q$ divide (7) by $|p-q|$ along a sequence in
$W_*$ tending to $q$ with unit secant tending to $e$. Thus the
component of $\xi-\nabla\Gamma(q)$ along $e$ is nonpositive.
Its conditional mean is zero by (1) and (2), so it vanishes
almost surely. A label atom is impossible, since its material
projections would be supported on a line but dominated by area.

Now take an interval of scaled heights, and the compact part of
$\operatorname{supp}\sigma$ on a closed inner rectangle above the
closed interval. Write $q_-,q_+$ for points at its extreme heights,
when nonempty. If their heights agree this is at most one point by
[the graph estimate](VERTEX_REPLACEMENT.md#limits-at-a-sequence-of-scales),
and its mass vanishes. Otherwise write $l$ for their height difference.
The graph estimate gives $|q-q_\pm|\le K l$ for every label of
this part. For any such $q$ satisfying the conditional mean law,
the expectation of the absolute value of each left side in (7)
with $p=q_\pm$ is at most $2K' l^2$, since the variable has mean
zero and is bounded above by $K'l^2$. Subtract the two projections
and divide by $|q_+-q_-|\ge l$. By the Lipschitz bound on
$\nabla\Gamma$ this gives
$$
    \mathbb E_q\left| (\xi-\nabla\Gamma(q_-))\cdot
                     \frac{q_+-q_-}{|q_+-q_-|}\right|\le K'' l.
$$
At least half of the projected area lies in the corresponding
strip of half-width $2K''l$. Its intersection with the fixed
material square has area $O(l)$. Domination by area proves the
claimed interval bound, hence bounded density. Finally labels
where the conditional projection is a singleton can only supply
points on $\nabla\Gamma(\operatorname{supp}\sigma)$, of area zero
by the graph estimate. Thus almost every conditional projection
spans a nondegenerate segment on the line already found, with
samples on both sides of its mean.

These are statements about layer limits. A zero limit or a sequence
of layers with different limiting graphs is still possible.

[VertexLimit.lean](VertexLimit.lean) verifies scalar comparisons
in the tilt variation, envelope estimate and density argument.
The changes of material, integration and limit arguments are
written proofs.
