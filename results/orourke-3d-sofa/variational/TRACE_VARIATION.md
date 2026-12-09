# First variation for a regular continuous passage

The finite-mask [facet balance](SUPPORT.md#facet-balance-at-a-regular-finite-optimum) has a continuous counterpart. It gives necessary conditions on an optimal path at regular single-contact boundary points. The time parameter of the path can be continuous throughout; the derivative is with respect to a deformation of the path.

Fix a continuous pose path $g_0$ through $K_4$, with its entrance and exit placements fixed. In a bounded material block define $E_\varepsilon$ as the full admissible set for a variation $g_\varepsilon$ of the path. Include the block and the endpoint conditions among the wall clauses. Write its signed slack as
$$
\Phi_\varepsilon(p)=\min_{\lambda}\max_{j\in I_\lambda} L^\varepsilon_{\lambda,j}(p).
$$
Here $\lambda$ encodes a time and a wall clause, together with the fixed clauses; its label space is compact. The one or two branches $L_{\lambda,j}$ are signed affine wall functions with inward unit normals. Thus $E_\varepsilon=\{\Phi_\varepsilon\ge0\}$. The variation is differentiable at zero uniformly in time in the rotation and translation coordinates.

Assume the following regularity of the reference swept set.

* $E_0$ is the closure of a bounded connected open set, contained in the interior of the material block. Its boundary is a compact $C^2$ surface with a tubular neighborhood. The slack is positive in the interior.
* In that neighborhood $|\Phi_0(p)|\ge a\,\operatorname{dist}(p,\partial E_0)$ for some $a>0$.
* At surface-almost-every boundary point the active clause label and its maximizing branch are unique.

For such a boundary point $p$ write $t(p)$ for the time of the active wall and $n(p)$ for its signed inward normal in world coordinates at that time. Static clauses have zero derivative. If the infinitesimal variation of the pose at time $t$ is a translation $\eta(t)$ and a world angular velocity $\omega(t)$, then
$$
\left.\frac{d}{d\varepsilon}|E_\varepsilon|\right|_{\varepsilon=0}
=
\int_{\partial E_0}
n(p)\cdot\left[\eta(t(p))+\omega(t(p))\times R_{t(p)}p\right]\,dA(p).
$$
The same derivative applies to the volume of the largest connected component of $E_\varepsilon$. Consequently, at a local optimum for connected volume under all continuous variations supported in the interior of the time interval, the vector measures
$$
(t(p))_\#\bigl(n(p)\,dA(p)\bigr),\qquad
(t(p))_\#\bigl((R_{t(p)}p\times n(p))\,dA(p)\bigr)
$$
vanish on the interior time interval. This is a condition on the full contact trace of the shape.

## Proof

Uniform differentiability of the pose implies $|\Phi_\varepsilon-\Phi_0|\le C|\varepsilon|$ throughout the material block for some $C$. The minimum and maximum preserve such a uniform error bound. Compactness away from the boundary and the linear clearance in the tubular neighborhood put every membership change in a normal tube of thickness $C'|\varepsilon|$. The block boundary has a positive exterior slack gap, since $E_0$ lies inside the block.

At a regular boundary point $p$ let $\nu(p)$ be the outward surface normal and let $\lambda_0,j_0$ be its unique contact. The gradient of $L^0_{\lambda_0,j_0}$ equals $-\nu(p)$. Indeed the other branch, if present, is strictly negative in a neighborhood of $p$, so $L^0_{\lambda_0,j_0}\ge0$ supports $E_0$ there, and the boundary is smooth. For any bounded real $r$ the envelope expansion is
$$
\Phi_\varepsilon(p+\varepsilon r\nu(p))
=\varepsilon\bigl(-r+\dot L_{\lambda_0,j_0}(p)\bigr)+o(\varepsilon)
\qquad(\varepsilon\downarrow0).
$$
The upper inequality follows by using $\lambda_0$ in the minimum. For the lower inequality use a minimizing label at the perturbed point. Such labels converge to $\lambda_0$ by continuity, compactness and uniqueness. Their maximizing branch stays $j_0$ in that neighborhood. Their branch value at the unperturbed point is nonnegative since the original minimum was zero. Uniform first-order expansion gives the lower inequality. Reversing the variation gives the expansion for negative $\varepsilon$. Uniqueness on this regular set also makes the selected label measurable.

In normal coordinates the volume difference is the integral of the difference of the two membership indicators, multiplied by the tubular Jacobian. Rescale the signed normal coordinate by $\varepsilon$. At a regular point its pointwise limiting signed integral in $r$ is $\dot L_{\lambda_0,j_0}(p)$, since the cutoff moves from zero to this value. The rescaled interval is bounded by $C'$ and the Jacobian tends to one. Dominated convergence gives the displayed volume derivative. The derivative of a moving signed wall is the dot product of its world normal with the infinitesimal velocity of $p$, giving the explicit integrand.

It remains to check the connected component claim. The material at distance at least $C'|\varepsilon|$ inside $E_0$ is contained in $E_\varepsilon$ and is connected for sufficiently small $\varepsilon$. Push the original near-boundary collar inward along the tubular normals to its inner edge. This continuous retraction of $E_0$ has image equal to that connected inner set.

At a regular boundary point, every minimizing label in a sufficiently small neighborhood of $(p,0)$ has its active branch gradient close to $-\nu(p)$. The active labels stay near $\lambda_0$ by compactness and the uniqueness hypothesis. Their maximizing branch is unchanged there by the strict margin to the other branch. For all nearby points on the same normal ray and small $\varepsilon$, comparison with a minimizing label at the inner of any two points shows that $\Phi_\varepsilon$ decreases along the outward ray. Thus every admissible point on that ray in the thin collar connects along the ray to the inner set. For almost every $p$ this holds for all sufficiently small $\varepsilon$, with a radius that may depend on $p$. Another dominated-convergence application on the rescaled collar bounds the volume outside the connected component of the inner set by $o(|\varepsilon|)$. This proves the derivative assertion for largest connected volume.

Finally a locally maximizing path has derivative zero for both signs of every continuous variation supported away from the two ends. Taking separately arbitrary test functions for translation and angular velocity gives the two vector-measure balances.

## Repeated contacts at a smooth surface

The force conclusion can retain repeated active times under a weaker uniqueness condition. Keep the smoothness and linear slack assumptions above. Suppose now that at every boundary point, every active branch has the same material inward normal $-\nu(p)$, with several active poses allowed. At a local optimum there is a finite nonnegative measure on the compact set of active contacts $(p,\lambda,j)$. Its marginal on the material boundary is surface area, and its world forces and torques have zero pushforward to the interior time interval. Thus the surface area at a point can be distributed among its active times, with the resulting contact distribution in equilibrium.

To see this, let $g_Z(p,\lambda,j)$ be the signed wall derivative for a test pose variation $Z=(\eta,\omega)$. Define $m_Z(p)$ and $M_Z(p)$ as its minimum and maximum over the active contacts above $p$. The compactness argument for the envelope expansion gives the weaker bounds
$$
-r+m_Z(p)\ \le\
\liminf_{\varepsilon\downarrow0}
\frac{\Phi_\varepsilon(p+\varepsilon r\nu(p))}{\varepsilon}
\ \le\
\limsup_{\varepsilon\downarrow0}
\frac{\Phi_\varepsilon(p+\varepsilon r\nu(p))}{\varepsilon}
\ \le\ -r+M_Z(p).
$$
Indeed any limiting optimizing label and any limiting maximizing branch are active at $p$, and their normal slope is $-1$. The fixed reference labels give the upper bound and the perturbed labels give the lower bound. The same normal monotonicity argument applies near $p$, because all limiting active gradients point inward. Hence the corresponding lower and upper one-sided volume derivatives for the largest connected component are bounded by $\int m_Z\,dA$ and $\int M_Z\,dA$. For example the lower bound follows by integrating the limiting indicator for $r<m_Z(p)$, with Fatou's lemma on the bounded rescaled collar. At a local optimum it follows that $\int m_Z\,dA\le0$ for every test variation supported in the interior time interval.

Let $\mathcal P$ be the set of nonnegative contact measures with boundary marginal $dA$. It is convex and weakly compact. It is nonempty by choosing one contact at a representative point of each of finitely many small boundary pieces, weighting by their areas, and taking a weak limit as the diameters tend to zero. For every fixed $Z$,
$$
\min_{\mu\in\mathcal P}\int g_Z\,d\mu=\int m_Z\,dA .
$$
The inequality from left to right is achieved in the limit by the same construction. In each small boundary piece choose a representative with $m_Z$ no larger than its average plus a vanishing error and select a minimizing contact there. The function $m_Z$ is lower semicontinuous by compactness of the contact set, so it is measurable. The reverse inequality holds for every measure with the stated marginal.

For any finite list of test variations the image of $\mathcal P$ under their integrals is a compact convex set. If it omitted the origin, strict separation would produce a linear combination $Z$ whose integral were positive for all $\mu\in\mathcal P$. That contradicts $\int m_Z\,dA\le0$. Hence every finite list has a common annihilating contact measure. Compactness supplies one measure for all tests, yielding the claimed force and torque balances. This version permits a continuum of repeated supporting poses at a surface point.

## Torque components for planar-axis paths

For the lower factorization $R_z(\alpha)R_x(\beta)$ with ordinary angles, independent variations of $\alpha,\beta$ give world angular velocities along $e_z$ and $R_z(\alpha)e_x$. At a local optimum restricted to this factorization, the corresponding two scalar components of the torque measure must vanish. In the upper factorization $R_x(\alpha)R_z(\pi/2)R_x(\beta)$ the two directions are $e_x$ and $R_x(\alpha)e_y$. These formulas follow by differentiating the product. They give contact equations incorporating the whole time interval for a regular candidate with a planar longitudinal axis.

For an unrestricted optimum the contact measure must also balance against angular velocities out of those spans. In the repeated-contact setting, a single continuous test variation with positive integral of the minimum signed wall derivative over active contacts would contradict local optimality. This supplies a precise target for testing a regular candidate against a proposed rotation change.

## Transverse reentrant contacts

The smooth-surface calculation also permits two different normals at an active reentrant edge. Let $p$ be on the smooth boundary and let $g_j$ be the material inward normals of the zero branches of an active clause, so all other branches of that clause are strictly negative. Then $-\nu(p)$ belongs to the cone generated by those $g_j$.

In fact the inward tangent half-space of the smooth body is locally accepted by that clause. If $-\nu(p)$ were outside the cone, separation would give an inward tangent direction with nonpositive dot products against every $g_j$. Perturb it slightly in the direction $-\sum_j g_j$. The zero branches are either a singleton or two orthogonal normals, so this makes both products strictly negative while preserving the inward tangent direction. Small displacements along it would lie in the material interior and violate the clause, a contradiction.

Suppose every active branch is transverse, in the sense that $a_{\lambda,j}(p)=-g_j\cdot\nu(p)>0$ at every boundary point. The active graph is compact, so these numbers have a positive common lower bound. The argument for a linear slack margin then applies uniformly. On an outward normal ray use an active clause at $p$, whose active slopes are uniformly negative. On an inward ray, use a maximizing branch at $p$ for each nearly minimizing clause. Compactness makes its inward slope uniformly positive. Clauses and branches separated from activity retain their sign for a sufficiently small displacement.

For a test variation $Z$, the upper and lower bounds for the one-sided volume derivative, including the largest connected component, can now use the minimum and maximum of
$$
\frac{g_Z(p,\lambda,j)}{a_{\lambda,j}(p)}
$$
over the active contacts at each point. Indeed each linearized branch accepts normal coordinate $r$ up to this normalized wall derivative. Every $r$ below their minimum is accepted in the limit and every $r$ above their maximum is excluded. The compact argument and normal monotonicity used earlier still apply, with slopes bounded away from zero. Integrating the indicator inequalities proves the two derivative bounds.

At a local optimum the same compact-convex argument therefore gives a contact measure with boundary marginal $dA$ whose world forces and torques, now weighted by $1/a_{\lambda,j}(p)$, balance in the interior time interval. Single tangent branches with $a_{\lambda,j}=0$ fall outside this transversality hypothesis.
