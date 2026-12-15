# A cut following the transverse excess at a threshold

Use the hypotheses and notation of [the interval argument](SWITCH_FIBERS.md).
In particular the selected trace $S'$ and its larger trace $S_0$
come from [selection](SWITCH_SELECTION.md), the slope sign is
one-sided, each row has strict high straddling and row $i$ has a
free low point. The row that is partial in $F$ is $j$.

**Theorem.** The threshold line $X=0,Y=1$ of row $j$ contains at
least **three** different material points.

The issue with a cut at fixed $u$ is that two different threshold
points can ask for opposite changes in the full tilt. We change the
cut to preserve the transverse excess at one point. At the other
point we compare the material at two depths chosen by a lower limit.
No tangent or connected section of the material at the threshold is
assumed.

## The two regimes

Suppose there are at most two threshold points. By
[the two tests](SWITCH_FIBERS.md#the-position-of-the-end) there are
exactly two. Write $b_L,b_H$ for them in order of increasing $U$,
and $L,H$ for their $U$ coordinates. Here $H$ denotes a transverse
coordinate. Put $\Delta=H-L>0$. We have
$$
       L<\max_{O_j}U\le H,\qquad d>0\quad(d\in D_j).
$$
For $o\in O_j$ with $a_o=1-Y(o)>0$ set
$$
 A_o=(U(o)-H)/a_o,\qquad k_0=\sup_{a_o>0} A_o\le0,\qquad
 g(k)=\max\big(0,\sup_{a_o>0} a_o(A_o-k)\big).
$$
There is at least one such $o$. The function $g$ is continuous,
zero for $k\ge k_0$ and strictly decreasing from infinity to zero
on $(-\infty,k_0]$. Indeed any positive maximum is attained with
$a_o>0$, by compactness and $U(o)\le H$.

Use $k=x/u$ for $u>0$ and put
$$
            q=u g(k),\qquad p_1=\Delta u+q.
$$
At the base switch both are zero by the local tilt bound. On
$k\le k_0$ these are the first-order transverse excesses against
$b_H,b_L$, respectively, using the worst outer contact. At $k=k_0$
the supremum is zero even if $k_0$ is not attained. Outer points
with $Y\ge1$ cannot increase the maximum since $k_0\le0$.
The first-order formula applies uniformly also to moving inner
points $b'$ tending to one of these thresholds, with $X(b')$
subtracted and error $o(u)$. This follows by expanding the true
outer support on the compact body. For a lower bound one can use
a maximizing point on $O_j$, and for an upper bound any maximizing
sequence has a limit on $O_j$.

For $q>0$ and fixed $q$, increasing $u$ to $u'$ changes $k$ to
$k'\in[k,k_0)$, with $g(k')=q/u'$. The partial tilt satisfies
$$
 x'=\sup_{a_o>0}(u'A_o-q/a_o)
             \ \le\ x+k_0(u'-u).                               \tag{1}
$$
This uses the same supremum formula at $u$.

## A material profile at the lower point

There are boundary points on $S'\setminus P$ with $u\to0$ and
$k$ tending to some $k_1<k_0$. Indeed the left endpoints of
[the failed interval joins](SWITCH_FIBERS.md#when-the-two-tests-separate)
have limiting ratio strictly below $A_-$ there, and
$A_-\le k_0$. The inequality on strictly high contacts at $k_1$
implies
$$
                 U(b)>H\quad(b\in I_j,\ Y(b)>1).
$$
For the outer contact used in $A_-$ we have
$U(o)+k_1(Y(o)-1)>H$, while for such $b$ its counterpart
$U(b)+k_1(Y(b)-1)$ is at least that large.

For $s\ge0$ define the nonnegative nondecreasing profile
$$
 f(s)=\max\{Y(b)-1:b\in B,\ X(b)\le s,\ U(b)\le(L+H)/2\}.
$$
The set contains $b_L$. We have $f(0)=0$ and all maximizers tend
to $b_L$ as $s\downarrow0$, by compactness and the preceding
strict inequality.

There is $W_0\in J$ such that, with
$\alpha=\liminf_{s\downarrow0}f(s)/s$, we have $\alpha<\infty$ and
for all $m\in E$,
$$
 \begin{aligned}
    k_0 X(m)+W_0(H-U(m))&\le0,\\
    k_0 X(m)+W_0(L-U(m))&\le-\Delta\alpha .                     \tag{2}
 \end{aligned}
$$
To see this use the shrinking punctured components containing
the left endpoints. Each contains a switch with limiting ratio
at least $\min D_j>0$. By connectedness take points in them with
$k\uparrow k_0$ strictly from below and $u\downarrow0$, with
$W\to W_0$ along a subsequence. Choose the ratios first, then the
components sufficiently small so that the fixed $b_H$ transverse
test fails, since $g(k)>0$. Its height inequality against every
$m\in E$ proves the first line. For each fixed $0<\lambda<\Delta$
take a maximizer defining $f(\lambda u)$. Its transverse excess
is at least $(\Delta-\lambda)u+o(u)$, so the height test gives
$$
 f(\lambda u)+u\big(k_0X(m)+W_0(L-U(m))\big)\le o(u).
$$
This first bounds the lower limit and then gives the second
line of (2) by letting $\lambda\uparrow\Delta$.

Take $R\downarrow0$ along a sequence with $f(R)/R\to\alpha$.
Then uniformly for $0\le s\le R$,
$$
                 f(R)\le f(s)+\alpha(R-s)+o(R),                 \tag{3}
$$
since $f(s)\ge(\alpha-o(1))s$ on this whole interval. No upper
derivative bound for $f$ on neighboring intervals is used.

## The curved part of the cut

Replace the band in [the component rule](SWITCH_BARRIERS.md#replacement-rule)
by $p_1\le R$ in the same small ball. Its boundary $p_1=R$ has
two parts meeting at $u=r=R/\Delta,\ k=k_0$.

* For $q>0$ use the coordinate $q$ along the boundary. Then
  $u'=(R-q)/\Delta$ and $k'=g^{-1}(q/u')$.
* For $q=0$ we have $u=r$ and use $k\ge k_0$.

All boundary values of $u$ are between $cR$ and $R/\Delta$
for a fixed $c>0$, by boundedness of the old ratios. The same
holds for intervening values of $q$ on the curved part.
The two parts form one ordered interval, running down to $q=0$
and then up in $k$. Use the common endpoint $z_r$ with tilt ratios
$d\in D_j,W_0$ as needed in the component rule.

We show that for each required join, every intervening positive
$q$ on the curved part admits a tilt $W'\in J$ passing all tests
on the old body to $o(R)$. Indeed there is an old point of the
same band component with that $q$, since $q$ is continuous and
all sufficiently near switches have $k>0$. At this point let the
coordinates be $u,k,W$. Then $u\le u'$. Put
$$
           u'W'=u W+(u'-u) W_0 ,
$$
projecting the old $W$ to $J$ first at cost $o(R)$ in the tests.
This is a convex combination after division by $u'$. The full
row holds to $o(R)$, since $\sigma\nu J\subset D_i$.

Consider a possible failure of the partial gate by at least
$\epsilon R$ in both alternatives. Pass to limits. The inner
material point tends to $X=0$ and its limiting height is at least
one. If strictly high, the old pose satisfies the transverse test
for every fixed such pair for all sufficiently small radii.
After division by $u$ the limiting $k$ satisfies all the high
inequalities. Every limit of $k'$ lies between that limit and $d$,
so all those inequalities hold at the new tilt as well. This
precludes a failure of order $R$ on the moving pair, since its
initial transverse difference at the base is at most one.
Thus the inner point tends to $b_H$ or $b_L$, and the adverse
height witness tends to some $m\in E$.

* At $b_H$ the new transverse excess at the moving inner point
  is at most $q-X(b')+o(R)$. Consequently the old transverse
  test failed too, and the old height test holds. By (1) its
  increase is at most
  $(u'-u)(k_0X(m)+W_0(H-U(m)))+o(R)\le o(R)$.
* At $b_L$ the new transverse failure implies $X(b')\le R$,
  hence $Y(b')-1\le f(R)$. Fix a small $\eta>0$ and put
  $s=\max(0,p_1-\eta R)$ at the old pose. If $s>0$ a maximizer
  of $f(s)$ fails the old transverse test by the formula for $p_1$.
  If $s=0$ use $b_L$ itself, which fails since
  $p_1\ge\Delta u$ and the error is $o(u)$. In either case,
  using the fixed $m\in E$ in the old height test gives
  $$
                f(s)+xX(m)+uW(L-U(m))\le o(R).
  $$
  For the moving height witness one may discard its nonnegative
  initial height. The new height excess is therefore at most
  $$
   f(R)-f(s)+(u'-u)(k_0X(m)+W_0(L-U(m)))+o(R)
              \le \alpha\eta R+o(R)
  $$
  by (2), (3) and $\Delta(u'-u)=R-p_1$. Letting $\eta$ tend
  to zero rules out the proposed failure.

All errors here are uniform in the sense of the subsequence
argument. In particular the assertion extends to the corner from
the curved side by compactness of the tilt interval.

## The straight part of the cut

On $u=r,\ k\ge k_0$ use the same interval fibers as in
[the two-test proof](SWITCH_FIBERS.md#intervals-at-a-fixed-tilt).
We give details for a join starting on the curved part, since
the corner need not be a point of the old trace. The starting
ratio for the straight part is then $k_0$, with at least one
admissible tilt up to $o(R)$ by the curved part. Otherwise it
is an actual endpoint. Order endpoints by increasing $k$ on
the straight part. For a nontrivial join with $z_r$ the other
endpoint can lie on either side of $d$.

Suppose an intervening fiber is empty at tolerance $\epsilon r$.
As in [the interval argument](SWITCH_FIBERS.md), the empty
coordinate $\xi$ has a limit strictly below $d$. For a failure
above $d$ the right endpoint is an actual point, and decreasing
the tilt from there works. The selected triples with common
outer point satisfy $f_{\rm tr}(\xi)\ge\epsilon r$, where
$f_{\rm tr}$ is the first expression of (3) of that argument.
Their transverse tests also fail at the left endpoint since
$f_{\rm tr}(d)\le o(r)$. The available height inequality there
up to $o(r)$ suffices for all the limiting and averaging steps.
In particular $a=1-Y(o)>0$ and every limiting inner point is
on the threshold. None can be $b_H$, since
$$
             U(o)-H-a\xi\le a(k_0-\xi)\le0 .
$$
All the transverse slopes $A_l$ are therefore the **same** number
$A=(U(o)-L)/a$.

Use the two [separating tests](SWITCH_FIBERS.md#when-the-two-tests-separate)
with $D$ and $T$ from that proof. The band has $0\le u\le r$.
For an actual left endpoint the proof is unchanged. When the
left endpoint is the corner, use instead the actual point on the
curved part from which this join started.

* For $A>D$ the fixed transverse tests fail at this actual
  point, since $k\le k_0<A$ with a fixed gap and $u\ge cR$.
  The punctured component argument applies there.
* For $A\le D$ all the moving inner points that fail the
  transverse test at the corner by at least $\epsilon r-o(r)$
  have $X(b'_l)\le R-\epsilon r+o(r)$. At the actual curved
  endpoint $p_1=R$ as well. The worst outer contact thus makes
  each of these transverse tests fail there too. The old height
  tests against the chosen witnesses put this endpoint below the
  separating graph. The other actual endpoint or a switch of the
  component is above, again impossible.

This proves the uniform $o(R)$ assertion on both parts. Use the
linearized tests on both parts with a common $o(R)$ tolerance
large enough for all the joins, projecting actual endpoint tilts
to $J$ as before. At each base point the permitted $W$ form a
closed interval. The coordinate functions of the ordered boundary
are continuous including at the corner. The compact graphs with
connected fibers thus give the required joins and the closed
incidence relation over the band. If there are two curved endpoints,
only the intervening $q$ interval is needed.

Retain $P$ and use its radial segments as before. All retained
local $F$ points outside the band also have $u\ge cR$. Thus the
[free disk comparison](SWITCH_BARRIERS.md#volume-comparison)
gains a positive constant times $R$ and loses only $o(R)$ in
scaling, a contradiction. This proves the theorem.
