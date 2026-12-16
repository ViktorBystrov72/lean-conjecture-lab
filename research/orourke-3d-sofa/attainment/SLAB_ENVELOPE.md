# Growth at the critical exponent and oscillation on expanding intervals

Use exactly the [hypotheses and planar limit](SLAB_GROWTH.md) of the
two-scale cut. In particular, the contact curves come from an isolated
slab patch of a relaxed maximizer, with strict fixed tests, small cones
and positive lower and upper speed bounds. All radii below are taken
**in one fixed magnification**. Write
$$
 (X,f(X)),\quad (g(Y),Y),\qquad
 F(R)=\max_{|s|\le R}\max\{|f(s)|,|g(s)|\}.
$$
Both functions vanish at zero. Let $I(R)$ be the sum of the
[integrals of squared section lengths](SLAB_GROWTH.md#a-quantity-measuring-the-spread-of-the-areas)
with slope labels in $[-R,R]^2$.

## Two conclusions

**A lower bound along a sequence.** Put
$$
                   a=\frac{5\sqrt{17}-19}{8}.
$$
Either both curves are on the axes, with limiting supports $x^2/2,t^2/2$,
or for some $c>0$ and $d\in\mathbb N$ there are arbitrarily large $R$ with
$$
             F(R)\ge c\,\frac{R^a}{(\log R)^d}.                  \tag{1}
$$
For example $F(R)=O(R^a\exp(-\sqrt{\log R}))$ forces splitting.
The earlier lower bound on the limsup exponent allowed this growth.
Equation (1) gives no particular value of $d$ and need not hold at
every large radius.

**Mean square oscillation.** For $a\le b\le3/11$ let $m_b$ be the
positive root of $2m_b^2+(1-5b)m_b-6b=0$ and put
$$
 \sigma_b=\frac{1/m_b-b}{2},\qquad
 \omega_s f(x)=\max_{|h|\le s}|f(x+h)-f(x)|.
$$
If $F(R)=o(R^b)$, then
$$
 \frac1R\int_{-R}^R\!\left((\omega_{R^{\sigma_b}} f)^2+
                  (\omega_{R^{\sigma_b}}g)^2\right)\,dx
                      \longrightarrow 0 .                     \tag{2}
$$
In particular $F(R)=o(R^{3/11})$ allows windows of radius $R^{4/11}$.
For each fixed positive threshold, only a vanishing fraction of centers
can have oscillation above that threshold on either curve. With
$O(R^b)$ in place of $o(R^b)$ the integral average in (2) is bounded.
For $b<3/11$ it tends to zero at a power rate on every smaller power
window $R^\sigma$, $0\le\sigma<\sigma_b$, even under $O(R^b)$.

## Keeping the constants in the two-scale estimate

Fix $0<b<1$. Suppose that $0<A\le1$ and
$$
               F(s)\le A s^b \qquad(s\ge r).
$$
There is a common lower cutoff $r_*$, independent of $A,r$, such that
for $R\ge\max(r,r_*)$ and **every** $T\ge32R$,
$$
 I(R)\le K\left(
       \frac{A^{5/2} R^{(3+5b)/2}}{T}+
       A^{3/2}R^{3b/2}\sqrt{I(2T)}
       \right).                                                \tag{3}
$$
The constants can depend on $b$ and the fixed geometric bounds.
Here and below $K$ may increase from line to line.

Indeed take $M=K A R^{1+b}$ as the error bound on the square of
radius $16R$ in [the cut](SLAB_GROWTH.md#the-cut-on-two-scales).
To justify the factor $A$, apply the
[weighted displacement inequality](ANISOTROPIC_LIMIT.md#a-uniform-estimate-in-terms-of-the-curves)
with weight exponent one. At physical scale $16R h_j$, first restrict
the supremum to factors $1\le v\le L$. The dimensionless displacement
has upper limit at most $K F(KvR)/(vR)\le K A(vR)^{b-1}$, uniformly
there by convergence of the curves, taking $K\ge1$. The squared physical
scale term tends to zero. The remaining weighted tail is bounded by
$K/L$ by the speed bounds. Let $j\to\infty$ and then $L\to\infty$ for
each fixed $A,R$, and restore the factor $(16R)^2$. The same proof
applies on larger squares with $R$ replaced by the new radius.

The smallness of $M/R^2$ required by the cut is uniform for $A\le1$.
In particular the minimizers used at $2T$ stay in the stated larger
square even for arbitrarily large $T/R$. Before substituting for $M$,
the averaged edge costs divided by the gain coefficient give
$$
 I(R)\le K\frac{M^{3/2}}{R^2}
                   \left(\frac{RM}{T}+\sqrt{R I(2T)}\right).
$$
This proves (3). For a fixed upper bound $A>1$ the same estimate holds
after increasing the lower cutoff in terms of that bound.

### Iterating without a loss in the power

We will use a simple observation twice. Suppose along a chain
$R_{n+1}=B R_n^\tau$, with $B\ge1$ fixed on that chain and $1<\tau<2$,
a nonnegative quantity $J$ of at most polynomial growth satisfies
$$
                  J(R_n)\le K(1+\sqrt{J(R_{n+1})}),\qquad K\ge1 .
$$
Then $J(R_0)\le(2K)^2$. Indeed $z_n=\log\max(1,J(R_n))$ satisfies
$$
 z_n\le\log(2K)+z_{n+1}/2,\qquad z_n\le D\tau^n .
$$
The second bound follows by solving the affine recurrence for $\log R_n$.
Iterate the first inequality and let $n\to\infty$. The remainder is
at most $D(\tau/2)^n$. The constant $D$ may depend on $A$ and the
starting radius. The final bound does not.

## The critical amplitude

Take $b=a$ and set
$$
 m=m_a=\frac{\sqrt{17}-1}{4},\qquad
 u=m-\tfrac12,\qquad p=2+m,\qquad \tau=(3+5a)/2-m .
$$
Here $u>0$, $1<\tau<2$ and
$$
 \begin{aligned}
 (2-a)m&=1+2a,& 2m^2+m&=2,\\
 (3a+\tau m)/2&=m,& 5/2+u&=3/2+(p-u m)/2=p.
 \end{aligned}
$$
Use $T=32 A^{-u}R^\tau$ in (3) and
$J(R)=I(R)/(A^p R^m)$. The identities above match both the radius
and the amplitude powers. We obtain the inequality of the preceding
observation with $R_{n+1}=2T_n$ and the **same** $A$ along the whole
chain. Since $I(R)=O(R^3)$, this proves
$$
                  I(R)\le K A^p R^m .                          \tag{4}
$$

Suppose $F$ is nonzero. If $F(s)/s^a$ does not tend to zero,
(1) holds directly. Otherwise put
$$
                    A_r=\sup_{s\ge r}F(s)/s^a .
$$
For all large $r$ this is positive and at most one. Continuity and
decay to zero give an attaining $R\ge r$. Put $H=F(R)=A_r R^a$
and suppose $|f(s)|=H$ for some $|s|\le R$, interchanging the curves
if needed. Take $l=L R$ for a **fixed** $L>1$ with $L^{a-1}\le1/2$.
Then $|s f(l)|\le lH/2$. The [triangle over $0,s,l$](SLAB_GROWTH.md#triangles-at-large-radii)
therefore gives, for a fixed $K_0\ge1$,
$$
 U=K_0 R^2/H=K_0 R^{2-a}/A_r,\qquad
 I(U)\ge c_1 R H^2=c_2 A_r^p U^m .
$$
The last equality uses $p-m=2$ and $(2-a)m=1+2a$.

Now apply (4) at $U$ with the **new** tail $A_U$. Comparison shows
$A_r\le K A_U$. Since $U\ge r^{2-a}$ and the tail is nonincreasing,
$$
                     A_r\le K A_{r^{2-a}}.                     \tag{5}
$$
Take $r_0>1$ sufficiently large, $r_n=r_0^{(2-a)^n}$ and choose
$d\in\mathbb N$ with $(2-a)^d\ge K$. Iterating (5) gives
$A_{r_n}(\log r_n)^d\ge A_{r_0}(\log r_0)^d>0$.
At any attaining $S_n\ge r_n$ we may replace $\log r_n$ by the
larger $\log S_n$, proving (1). If $F=0$, the splitting follows
from [the displacement bound in the limit](SLAB_GROWTH.md#the-planar-supports).

## From area to local chord errors

The proof of (2) uses a localized triangle. Fix $R\ge1$, $T\ge R$
and an interval $J\subset[-2R,2R]$ of length $l>0$. Denote by $H_J$
the maximum absolute difference between $f$ and its endpoint chord
on $J$. There are uniform constants $K,K_1$ with
$$
       H_J^2\le \frac{l^4}{T^2}
          +\frac K l\int_J L_{C,K_1 T}(X)^2\,dX .               \tag{6}
$$
Here $L_{C,S}(X)$ counts only material with slope label in $[-S,S]^2$.
The analogous inequality for $g$ uses $L_{D,S}$ with the roles of
the two coordinates exchanged.

It suffices to consider $H_J>l^2/T$. Use the two endpoints of the
graph and a point realizing $H_J$. The triangle has area $lH_J/2$
and perimeter at most $K l$ by the Lipschitz bound. Its inradius
is at least $c H_J$.

For the height estimate write $p_X=(X,f(X))$, and take the selected
slope $q_X\in\partial C^*(p_X)$. These slopes are Lipschitz functions
of $X$. Indeed the common normal in slope coordinates in the limit
is the sum of the two horizontal increments, which are Lipschitz in
the rescaled parameter. The longitudinal coordinate on the first
curve has a Lipschitz inverse. This also gives $|q_X|\le K R$ on $J$.
If $X_0$ is the left endpoint, the two subgradient tests give
$$
 0\le C^*(p_X)-C^*(p_{X_0})-q_{X_0}\cdot(p_X-p_{X_0})
 \le (q_X-q_{X_0})\cdot(p_X-p_{X_0})\le K l^2 .
$$
Subtract the same supporting plane on the whole triangle. By convexity
the remainder is between zero and $K l^2$ there. On the half-size
copy about the incenter, testing at offsets of length $c H_J/2$
bounds every original slope by
$$
                   K R + K l^2/H_J\le K_1 T .
$$
The copy is in the open domain, up to null sets, and has first
coordinate in $J$. Fubini and Cauchy–Schwarz now give
$$
      lH_J/8\le\int_J L_{C,K_1 T}\le
                 \left(l\int_J L_{C,K_1 T}^2\right)^{1/2}.
$$
This proves (6). Subtraction of the local plane is essential to
obtain the scale $l^2$ in the numerator of the slope bound.

## Summing the chords

Write $\|\cdot\|_R$ for the $L^2$ norm on $[-R,R]$ with measure $dx/R$.
For $0<l\le R$ let $H_l(x)$ and $b_l(x)$ be the maximum chord error
and chord slope on $[x-l,x+l]$. Integrate (6) in $x$. Each material
abscissa occurs for a set of centers of length at most $2l$, so
$$
         \|H_l\|_R\le K\left(l^2/T+\sqrt{I(K_1 T)/R}\right).
$$
Use $L=2^n s\le R$, $s>0$. Subtracting chords on nested intervals
gives the pointwise estimates
$$
 \omega_s f\le 2H_s+s|b_s|,\qquad
 l|b_l-b_{2l}|\le H_{2l},\qquad |b_L|\le F(2R)/L .
$$
The middle one follows by evaluating the longer chord at both endpoints
of the shorter interval. Sum for $l=2^j s$, $0\le j<n$, and use the
triangle inequality for the norm. The terms $s l/T$ form an increasing
geometric progression and the weights $s/l$ a decreasing one. This gives
$$
 \|\omega_s f\|_R+\|\omega_s g\|_R
       \le K\left(\sqrt{I(K_1 T)/R}+\frac{sL}{T}
                                     +\frac{sF(2R)}L\right).     \tag{7}
$$

## Choosing the radius of the window

For $a\le b\le3/11$ write $m=m_b$ in this section only and put
$\tau=(3+5b)/2-m$. The defining equation gives
$$
   3/4<m\le1,\qquad 1<\tau<2,\qquad (3b+\tau m)/2=m .
$$
Indeed $a>1/5$ and the polynomial at $3/4$ is negative.
Its values at $1$ and $(1+5b)/2$ are $3-11b$ and $1-b$.
In particular $m<1$ if $b<3/11$.

Take $T=32R^\tau$ in (3). For $0<A\le1$ divide by $A^2 R^m$.
Both coefficients in the normalized inequality acquire a factor
$A^{1/2}\le1$. The iteration gives $I(R)\le K A^2 R^m$, uniformly
for $R\ge\max(r,r_*)$. For a fixed larger $A$, absorb its powers
in $K$. Consequently
$$
 \begin{aligned}
 F(R)=o(R^b)&\ \Longrightarrow\ I(R)=o(R^m),\\
 F(R)=O(R^b)&\ \Longrightarrow\ I(R)=O(R^m).
 \end{aligned}                                                  \tag{8}
$$
In the first implication take arbitrarily small positive $A$ on
successive tails. The uniformity removes any need to compare their
starting radii.

In (7) set $T=R^{1/m}$ and $s=R^{\sigma_b}$. For fixed $0<\delta\le1$
choose $L=2^n s$ between $\delta R^{(1/m+b)/2}/2$ and
$\delta R^{(1/m+b)/2}$. This is possible for large $R$, since
$0<\sigma_b<(1/m+b)/2<1$. Under the little-oh hypothesis the three
terms on the right are $o(1)$, $O(\delta)$ and $o(1)/\delta$.
Let $R\to\infty$ and then $\delta\downarrow0$ to obtain (2).
Under the big-oh hypothesis take $\delta=1$ for the bounded estimate.

Finally if $b<3/11$ and $\sigma<\sigma_b$ choose
$\max(1,2\sigma+b)<\theta<1/m$. Set $T=R^\theta$, $s=R^\sigma$
and choose $L$ within a factor two below $R^{(\theta+b)/2}$.
The bound in (7) is
$O(R^{(\theta m-1)/2}+R^{\sigma+(b-\theta)/2})$, which proves
the stated power rate.

[Lean](SlabEnvelope.lean) checks the critical constants, normalization,
logarithmic iteration with its growth condition, extraction of arbitrarily
large witnesses in log-radius, the exponent ranges, translation of the
supporting plane, the local slope estimate and the dyadic chord bounds.
The passage to the planar limit, the geometric comparisons and the
integral estimates are written arguments. Neither (1) nor (2) rules out
all nonzero limiting curves. They leave ordinary attainment open.
