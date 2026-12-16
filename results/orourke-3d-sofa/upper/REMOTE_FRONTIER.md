# Critical gap and the largest translation allowance

Use the [unit corridor and the three passage conditions](REMOTE_LIMITS.md).
The center lines of the two end arms differ in height by $M+1$.
At prescribed volume $v>0$ use the normalized target $r=v/(M+1)^3$.
Thus a **fixed** $r$ specifies a family of volumes as $M$ varies.

## One common boundary

Let
$$
 g(M)=\frac{O(M)}{(M+1)^3},\qquad
 f(M)=\frac{V(M)}{(M+1)^3},\qquad
 h(M)=\frac{W(M)}{(M+1)^3}.
$$
Here $O$ is the open supremum, $V(M)$ the ordinary supremum and
$W$ the relaxed maximum over compact connected traces of poses.
Write $V$ without argument for the [distant value](REMOTE_GRID.md).

For $r>0$ put
$$
 C(r)=\sup\big(\{0\}\cup\{M>0:r<f(M)\}\big).
$$
This number is finite by stabilization at large $M$. It is
nonincreasing and continuous on $r>0$. At any $M>0$,
$$
 \begin{aligned}
 M<C(r)&\iff r<g(M)
          \iff (M+1)^3r\in\mathcal O_M,\\
 M\le C(r)&\iff r\le h(M)
          \iff (M+1)^3r\in\mathcal W_M.
 \end{aligned}                                                    \tag{1}
$$
In particular an open passage exists at the **exact** target below
the critical length. Above it even a relaxed trace of at least that
volume is impossible. At equality the exact target always has a
relaxed passage by the [volume interval theorem](REMOTE_VOLUME_SETS.md).
An ordinary passage at equality is a separate question.

For the proof, $f$ is strictly decreasing by
[outer-wall scaling](REMOTE_MARGINS.md#the-open-corridor-gives-the-right-limit).
Its two limits are $g(M)=f(M+)$ and $h(M)=f(M-)$ by the
[limit theorem](REMOTE_LIMITS.md). In particular
$$
             h(L)<g(M)\le f(M)\le h(M) \qquad (0<M<L).             \tag{2}
$$
For the strict inequality insert two distinct intermediate lengths.
Taking a supremum shows $M<C(r)$ exactly when $r<g(M)$. If $r>h(M)$,
some smaller positive length already has $f<r$. If $r\le h(M)$,
every strictly smaller positive length has $f>r$. This proves the
other equivalence. The volume versions follow from the open interval
and relaxed interval theorems. For fixed $M>0$ the strict sublevel
and superlevel conditions $C(r)<M$ and $M<C(r)$ are open in $r$.
This gives continuity, including at $C(r)=0$.

For **any** family $\mathcal A_M$ between the open and relaxed
volume sets, form the region of pairs $(M,r)$ with
$(M+1)^3r\in\mathcal A_M$ in the positive quadrant. Its interior,
closure and boundary are respectively
$$
 \{M<C(r)\},\qquad\{M\le C(r)\},\qquad\{M=C(r)\}.
$$
Indeed the first set is open and contained in the region. Every
boundary candidate is approached by fixing $r$ and varying $M$ on
either side. At each fixed $M$ the fiber of the boundary is the
whole **closed interval** $[g(M),h(M)]$. There can be a nontrivial
interval precisely at a gap between the one-sided limits. The
ordinary value within that interval is a separate issue.

## Prescribing the volume first

For a nonnegative error $e<1/2$ require tolerance of **every**
additional world translation in $[-e,e]^3$, including the entrance
and the strong exit. The [erosion identity](REMOTE_MARGINS.md#the-cost-of-a-prescribed-margin)
sends the problem to
$$
 L=\frac{M+2e}{1-2e},\qquad (1-2e)(L+1)=M+1.
$$
The normalized target $r$ is unchanged. Set
$$
             E(M,r)=\frac{C(r)-M}{2(C(r)+1)}.                     \tag{3}
$$

* If $M<C(r)$, the supremum of admissible errors for $v=(M+1)^3r$
  is $E(M,r)$. Every $0\le e<E(M,r)$ works. No larger error works.
* If $M\le C(r)$, the endpoint $e=E(M,r)$ works exactly when
  $(C(r)+1)^3r\in\mathcal V_{C(r)}$. This includes the case $E=0$.
* If $M>C(r)$, the expression is negative and even $e=0$ fails.

Indeed $e<E$ is equivalent to $L<C(r)$, and similarly for weak
inequalities. Apply (1) and the exact scaling of volume sets.
The endpoint question asks for a passage at a specified volume.
The volume might be strictly below the relaxed maximum at that length.

There is a simple portion of the curve. For $0<r\le V/(19/3)^3$,
[stabilization](REMOTE_SEPARATION.md) implies
$$
 C(r)=(V/r)^{1/3}-1,\qquad E(M,r)=\tfrac12(1-(v/V)^{1/3}).
$$
For example, at $M=4$ this covers $0<v\le(15/19)^3V$. In this range
the endpoint is equivalent to ordinary attainment of $V$ at six.
The range using only the formalized transfer theorem starts with
$C(r)\ge\sqrt{33}$.

## A global modulus

Put $x(M)=M/(M+1)$ and $a=r^{1/3}$. The function
$$
 \chi(a)=x(C(a^3))\quad(a>0),\qquad \chi(0)=1
$$
is nonincreasing and takes values in $[0,1]$. The
[ball comparison](REMOTE_BALL.md#a-uniform-bound-for-the-inverse)
gives
$$
  0\le\chi(a)-\chi(b)\le(6/\pi)^{1/3}(b-a)\le\tfrac54(b-a)
  \qquad(0\le a\le b).
$$
A separate proof using only the series and diameter bound gives
$$
  0\le \chi(a)-\chi(b)\le
  \frac{\sqrt{33}}{V^{1/3}}(b-a)\le18(b-a)
  \qquad (0\le a\le b).                                           \tag{4}
$$
For the last constant, the first [distant enclosure](REMOTE_GRID.md)
already gives $V\ge6/125>1/27$. The factor in (4) uses only that
series and the diameter comparison, independently of the newer
numerical bounds.

Here is the argument. Let $T=\sqrt{33}-2$, $k=V^{1/3}/\sqrt{33}$ and
$F(M)=f(M)^{1/3}$. We claim that
$$
 F(M)-F(L)\ge k(x(L)-x(M))\qquad (0<M\le L).                       \tag{5}
$$
For $L\le T$ write $F(M)=(2-x(M))V(M)^{1/3}/(M+2)$.
The quotient is nonincreasing by outer-wall scaling, and at $T$ it
is at least $k$ since $V(T)\ge V$. For $M\ge T$ instead write
$F(M)=(1-x(M))V(M)^{1/3}$. Here $V(M)$ is nonincreasing and at
least $V$ by [compression](REMOTE_SEPARATION.md#from-distant-turns-to-a-shorter-corridor).
These two estimates give (5) on the respective ranges. Add the
inequalities across $T$ for an interval containing the pivot.

When $0<a\le b$ and the critical lengths are distinct, take
$C(b^3)<M<L<C(a^3)$. Then $F(M)\le b$ and $F(L)\ge a$. Let $M,L$
approach the endpoints in (5). When $a=0$, take $L$ to infinity,
using $F(L)\to0$. This proves (4) without a continuity assumption on
$V(M)$.

In particular the signed radius in (3) is
$$
 E(M,v/(M+1)^3)=\tfrac12\big((M+1)\chi(v^{1/3}/(M+1))-M\big).
$$
Its Lipschitz constant in $v^{1/3}$ is at most
$(6/\pi)^{1/3}/2<5/8$ independently of the starting gap by the ball
comparison. The argument in (4) gives the weaker
$\sqrt{33}/(2V^{1/3})$. This
continuity does not decide membership at the limiting radius.

## Verification

* [RemoteFrontier](RemoteFrontier.lean) proves (1) with a relaxed
  volume at least the target, (2), continuity and the three common
  region identities for arbitrary intermediate volume sets.
  [RemoteVolumeSets](RemoteVolumeSets.lean) gives the exact target
  in (1).
* [RemoteReserve](RemoteReserve.lean) proves the test, supremum and
  endpoint statements for (3).
* [RemoteModulus](RemoteModulus.lean) proves (4), (5) and the explicit
  rational constant. The last equal-target substitution and the
  stabilized formula above are written corollaries.
* [RemoteBallSlope](RemoteBallSlope.lean) proves the stronger
  estimates for both the inverse and the signed radius.
* [Finite enclosures](REMOTE_ENCLOSURES.md) give algorithms with known
  errors for $C$, $\chi$ and the signed radius. The
  [combined checker](verify_exposure.py) replays the Lean proofs.
