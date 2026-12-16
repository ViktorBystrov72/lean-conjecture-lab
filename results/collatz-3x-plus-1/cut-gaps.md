# How long is the longest piece in an optimal balanced certificate?

This note uses the [full clock law](full-clock-law.md), abbreviated FCL.
Write $R=4/3$. Choose $x$ uniformly in the full layer
$$
 \mathcal D_d=\{3R^d/4<x<R^d:\ \text{the first visit to 1 has clocks }(2d,d)\}.
$$
The clocks count shortcuts and odd inputs. A shortcut halves an even
input or sends an odd one to $(3x+1)/2$. The ordinary time is $3d$.
Write $M_d$ for the smallest possible maximum piece length in
[the independent cut test (2)](balanced-clock.md), in units of **two**
shortcuts. A single piece of length $d$ always works on this layer.

**Result.** The set of all valid cuts divided by $d$ converges in law,
in the Hausdorff metric, to the zero set of a standard Brownian bridge
on $[0,1]$. In particular $M_d/d$ tends in law to the length $V$ of its
longest excursion. For $1/2\le z\le1$,
$$
 \lim_{d\to\infty}\Pr(M_d\le\lfloor zd\rfloor)=2-z^{-1/2}. \tag{1}
$$
The probability at half the length tends to $2-\sqrt2$. At any
sublinear limit it tends to zero. On the very same layer the
[variable-count graph](jump-threshold.md) with a suitable logarithmic
jump succeeds with probability tending to one. The lower bound here
applies to certificates with the specified balanced endpoints only.

The arithmetic step is the strict invariant in §2. The bridge limit
comes from FCL. The excursion distribution is classical. We derive the
finite formula used here in §4 to fix the normalization.

## 1. Which cuts can be used together?

Write $y_i=T^i x$, let $u_i$ count the odd inputs before time $i$, and put
$$
 S_i=2u_i-i,\qquad Z_i=y_i-3^{u_i}2^{-i}x\ge0 .
$$
For $0\le k\le d$ the prescribed integer is
$Y_k=\lceil(3/4)^k x\rceil$. A cut at $k$ means
$u_{2k}=k$ and $y_{2k}=Y_k$. Equivalently
$$
                  S_{2k}=0,\qquad Z_{2k}<1.                 \tag{2}
$$
The strict inequality also handles the case of an integral main term.
Both 0 and $d$ are cuts on $\mathcal D_d$. From one cut to any
later cut the actual segment has the required endpoints and odd count,
so it passes test (2) of the balanced certificate. Conversely, every
successful partition uses only cuts by concatenation. Consequently
$M_d$ is the largest gap between consecutive cuts.

See [the partition lemmas](../../ConjectureLab/CollatzBalancedCuts.lean)
and [the rounding argument](../../ConjectureLab/CollatzBalancedExcursion.lean)
for the deterministic statements in Lean.

## 2. A descending walk forces rounding

At any time $i$ with $S_i\ge0$, consider the inequality
$$
                    1+Z_i<2(3/2)^{S_i}.                    \tag{3}
$$
It is preserved until the first return to zero. Indeed on an odd
step both sides are multiplied by $3/2$. On an even step from height
$h+1$ to $h\ge0$ the left side becomes
$$
 \tfrac12(1+Z_i)+\tfrac12<(3/2)^{h+1}+\tfrac12
                         \le 2(3/2)^h .
$$
The first zero is necessarily at an even time and satisfies (2).
More generally the same proof holds with $S_i$ replaced by $S_i-b$
until the first downward passage to an arbitrary integer level $b$.
The starting test is sufficient. It need not hold for every cut.

Here is a useful deterministic observation about (3). Along any
sequence of input words whose linearly interpolated walks
$S_{\lfloor 2dt\rfloor}/\sqrt{2d}$ converge uniformly to a continuous
function, one has
$$
            \max_{0\le i\le 2d}\log(1+Z_i)=o(\sqrt d).       \tag{4}
$$
In fact the log multiplier on $[j,i)$ equals
$$
    -(\log 2-\tfrac12\log 3)(i-j)+\tfrac12\log 3\,(S_i-S_j).
$$
For $i-j\ge 2d\delta$ this is negative for large $d$ at each fixed
$\delta>0$. On shorter intervals its positive part divided by
$\sqrt{2d}$ is bounded by $\tfrac12\log3$ times the modulus of
continuity of the rescaled walk at $\delta$. Take the upper limit
and then let $\delta$ decrease to zero. The affine expansion of $Z_i$
has at most $2d$ summands, each at most half the maximum multiplier
including the empty product. This proves (4). In particular every
strictly positive limiting height starts (3) for all large $d$.

## 3. From paths to closed sets

By FCL (2) and the Skorokhod representation theorem on $C[0,1]$
we may work with almost surely uniformly convergent paths with
Brownian bridge limit $B$. All marks $Z_i$ are determined by the
walk through the updates in §2 starting at zero. This representation
therefore preserves the joint law of the cuts.

Almost surely every rational open subinterval of $(0,1)$ containing
a zero of $B$ also contains a positive value followed by a negative
one. For Brownian motion, stop at the first zero after the left
endpoint. On hitting before the right endpoint, both signs occur
arbitrarily soon by the strong Markov property and reflection. This
gives the ordered signs as well. The bridge restricted to every
$[0,b]$, $b<1$, is absolutely continuous with respect to Brownian
motion, and the intervals form a countable family.

Every limit of normalized cuts is a zero by (2) and uniform convergence.
Conversely take any of the above intervals containing a zero. Choose the
two strict signs in its interior. For large $d$ the corresponding
integer times have discrepancies of those signs, separated from zero
on the $\sqrt d$ scale. Equations (3)–(4) give a cut between them.
The endpoints are already cuts. Compactness gives Hausdorff convergence
by a finite cover of the zero set at any prescribed resolution.

For closed sets containing 0 and 1, the largest gap is twice the
maximum distance of a point of $[0,1]$ from the set. It is therefore
2-Lipschitz in Hausdorff distance. This proves convergence of
$M_d/d$. Since $B(1/2)\ne0$ almost surely, $V>0$ almost surely.

## 4. The finite distribution formula

For completeness let $N_z$ count the excursions of the bridge of length
strictly greater than $z>0$. For $k\ge1$ define
$$
 I_k(z)=
 \frac{\pi^{(1-k)/2}}{2^k\Gamma((k+1)/2)}
 \int_{\substack{l_i>z\\\sum l_i<1}}
      (1-\textstyle\sum l_i)^{(k-1)/2}
      \prod_{i=1}^k l_i^{-3/2}\,dl_1\cdots dl_k .
$$
Then $I_k(z)=\mathbb E\binom{N_z}{k}$ and
$$
 \Pr(V\le z)=1+\sum_{k=1}^{\lfloor 1/z\rfloor}(-1)^k I_k(z).
                                                               \tag{5}
$$
In particular this law has no atoms at positive lengths.
For $z\ge1/2$ only $I_1(z)=z^{-1/2}-1$ can contribute, giving (1).

Here are details of the integration. Write
$p_u(v)=(2\pi u)^{-1/2}\exp(-v^2/(2u))$.
For deterministic $0<t<1$, let $(g,e)$ be the excursion containing
$t$. Conditional on $B_t=v$ the paths on the two sides are independent
bridges from $v$ to zero, after reversing the left one. The first
hitting density for ordinary Brownian motion from $v\ne0$ is
$f_u(v)=|v|p_u(v)/u$ by reflection. Conditioning on the final zero
multiplies the two hitting densities by the remaining transition
densities and divides by the densities for the full two segments.
The latter cancel against the density of $B_t$. Integrating over $v$
uses
$$
 \int_{\mathbb R} f_{t-g}(v)f_{e-t}(v)\,dv
      =(2\pi)^{-1/2}(e-g)^{-3/2}.
$$
Thus the joint density on $0<g<t<e<1$ is
$p_g(0)(2\pi)^{-1/2}(e-g)^{-3/2}p_{1-e}(0)/p_1(0)$.

For $k$ fixed ordered times in distinct excursions repeat this argument
on the bridge after each return, conditionally independent of the past
given the return time. The density is the product of the $k$ excursion
factors $(2\pi)^{-1/2}l_i^{-3/2}$ and the $k+1$ transition densities
$p_{s_i}(0)$ for the intervening gaps, including the two exterior ones,
divided by $p_1(0)$. Integrate the ordered times over their respective
excursions with weight $\prod_i l_i^{-1}$. Each chronological selection
of $k$ excursions is then counted once. Finally integrate over the
$s_i$ of sum $1-\sum_i l_i$ using the Dirichlet integral with all
parameters $1/2$. The result is $I_k(z)$. Inclusion-exclusion is finite
because total length is one. The same first moment density rules out
any excursion of a prescribed positive length.

For the classical ranked lengths see J. Pitman and M. Yor,
[The two-parameter Poisson–Dirichlet distribution derived from a stable subordinator](https://doi.org/10.1214/aop/1024404422),
*Annals of Probability* **25** (1997), 855–900. The use of this law
for the balanced integer test relies on (2)–(4). The probabilistic
argument and FCL have not been checked in Lean.
