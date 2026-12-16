# A recursive lower bound for the Collatz count metric

16 December 2026 · Research manuscript

This note uses the square-cover estimate in [Phase content](shift-content.md), abbreviated SC. A white phase in a coarse square bounds every wait at zero gap in a short subsequent segment. This permits induction on the length of a previous wait, even when the shift itself is arbitrarily large.

Use $T(2x)=x,\ T(2x+1)=3x+2$ and let $u_n(x)$ count odd inputs before shortcut time $n$. Write

$$
 g_n(a)=2^{-n}\sum_{x=0}^{2^n-1}|u_n(x+a)-u_n(x)|,\qquad
 \gamma=\log_2 3,\qquad d=\gamma-1.
$$

**Theorem.** Let $q$ be the smaller root of $4q^2-(3+2d)q+d=0$. Then

$$
 q=\frac{3+2d-\sqrt{(3+2d)^2-16d}}8>\frac16,\qquad
 g_n(a)\gg (\log(a+1))^q
 \tag{1}
$$

for every integer $a\ge1$ and $n\ge\lceil4\log_2(a+1)\rceil$. Indeed $d>7/12$ by $3^{12}>2^{19}$, so the quadratic is positive at $1/6$ and negative at $1/2$. In particular $0<q<1/2<d$.

As in SC, (1) implies the same lower bound for the limit metric $g(a)$. By [Prefix error](prefix-error.md) (11) and §5.4, for uniform $x$ in $[2^N,2^{N+1})$, all sufficiently large $N$ and $1\le a\le2^{\eta N}$ with some absolute $\eta>0$,

$$
 \Pr\{x,x+a\to1,\ |d(x+a)-d(x)|\ge c\sqrt N\}
 \gg(\log(a+1))^q/\sqrt N
 \tag{2}
$$

for some $c>0$, where $d(x)$ denotes the first-visit odd count. The constant $d=\gamma-1$ in the exponent calculation is separate from the function $d(x)$. The proof of (1) concerns only finite parity strings. No convergence assumption on integer trajectories is used. The new argument is a paper proof pending review.

## 1. The inputs

For a uniform binary string and a fixed shift $a$, let

$$
 G_t=u_t(x+a)-u_t(x),\quad J_t=|G_t|,\quad
 Z_t(y)=T^t y-3^{u_t(y)}2^{-t}y .
$$

Use a string at least as long as all horizons in question. With $\mathcal F_t$ denoting the first $t$ low bits, the two positions at time $t$ are affine in the same unused digits with odd coefficients $3^{u_t(x)}$, $3^{u_t(x+a)}$. Thus at $G_t=0$ the signed difference $D_t=T^t(x+a)-T^t x$ is known given $\mathcal F_t$. The first position is conditionally uniform modulo any power of two for which enough digits remain. The same holds after interchanging the branches to make the shift positive and at any bounded stopping time, by conditioning on each history.

Call a step with $J_t=0,\ J_{t+1}=1$ a departure. Let $R_n$ count these steps for $0\le t<n$. We use SC (10), (12),

$$
 g_n(a)=\mathbb E R_n,\qquad
 \sum_{t=0}^{n-1}\Pr(J_t>0)\ll\sqrt n\,g_n(a).
 \tag{3}
$$

These follow from the drift of $J_t$ and the survival bound for its excursions. Each branch has fair independent parities, so

$$
 0\le Z_t\le(3/2)^t-1,\qquad \mathbb E Z_t=t/4.
 \tag{4}
$$

Indeed the update at a parity bit $p$ is $Z\mapsto 3^p Z/2+p/2$. At a time of zero gap with $D_t\ne0$, put $m=v_2(D_t)$. The next $m$ steps have equal parities on the two branches. At their end the absolute shift is $3^U b$ with $b=|D_t|/2^m$ odd, where $U$ has the $\operatorname{Bin}(m,1/2)$ law given $\mathcal F_t$. The step following these $m$ steps is a departure. Conditional on $\mathcal F_{t+m}$, the new initial residue of the lower position is still uniform at every needed binary level, so it is independent of $U$ given $\mathcal F_t$.

The geometric input is the following consequence of SC (3) and §2.1. For an odd $b\ge1$, a rectangle of integer points

$$
 u_0\le u<u_0+M,\qquad 1\le s\le B,\qquad M\ge C B
$$

with $u_0\ge0$ has a set of white points $\|3^u b/2^s\|>2^{-8}$, where $\|\cdot\|$ is distance to the nearest integer. Any cover of these points by squares of side $H\ge1$ requires at least

$$
 c M B^{d}/H^{1+d}
 \tag{5}
$$

squares. In fact the corresponding cells in coordinates $(\gamma u,-s)$ cover the complement of the phase triangles, and squares of side $O(H)$ suffice to cover those cells from the given cover. We need only this equal-size case of SC. The constants are independent of $b$ and the location of the exponent range.

## 2. A local consequence of induction

Fix a sufficiently small $\epsilon>0$ for the aspect ratio in (5). For integers $m\ge0$ put $L(m)=\max(1,\lfloor\epsilon\sqrt m\rfloor)$. Our induction statement is

$$
 \mathbb E_{U\sim\operatorname{Bin}(m,1/2)}
 g_{L(m)}(3^U b)\ \ge\ K(m+1)^q
 \quad\text{for every odd }b\ge1,
 \tag{6}
$$

with an absolute $0<K\le1$ to be chosen. For now assume (6) for every $0\le m'<m$.

Let $H$ be a sufficiently large integer with $11H<m$. Suppose a positive integer $D$ has a witness

$$
 H\le v\le4H,\qquad 9H\le s\le11H,\qquad
 \|3^v D/2^s\|>2^{-9}
 \tag{7}
$$

with integral $v,s$. Then

$$
 g_{13H}(D)\ge c K H^q .
 \tag{8}
$$

To see this, start the comparison at shift $D$. At any $0\le j<H$ with zero gap put $u=u_j(x)=u_j(x+D)$. If $2^{11H}$ divides the new difference $D_j$, then

$$
 \frac{3^v D}{2^s}
 =
 \frac{3^{v-u}D_j}{2^{s-j}}+
 \frac{3^{v-u}(Z_j(x)-Z_j(x+D))}{2^{s-j}}.
$$

The first term is an integer since $u\le j<H\le v$. By (4) the other term has magnitude at most $3^{5H}2^{-9H}<2^{-9}$ for large $H$. This contradicts (7). In particular $D_j\ne0$ and every such wait has known length $m'=v_2(D_j)<11H$.

Now partition time as in SC §5. Begin at $j=0$. While $j<H$, leave one step unmarked and advance by one if $J_j>0$. Otherwise mark the next $h=m'+L(m')$ steps and advance by $h$. Every marked interval ends by $13H$ for large $H$. Conditional on its starting history, its expected number of departures is at least $K(m'+1)^q\ge 2^{-q}K h^q$ by the wait description and (6) at $m'<m$. This also covers $m'=0$.

The expected number of unmarked steps is $O(\sqrt H\,g_H(D))$ by (3). If it is at least $H/2$, monotonicity gives (8) since $q<1/2$ and $K\le1$. Otherwise the expected marked length is at least $H/2$. Sum the conditional bounds over the disjoint marked intervals, using $h^q\ge h(13H)^{q-1}$. Their starting times and lengths are decided before using their future digits. This gives (8) by (3), with a constant independent of the induction constant $K$.

## 3. A grid of tests

Take $m$ large, $L=L(m)$, $M=\lfloor\sqrt m\rfloor$, $u_0=\lfloor m/2\rfloor$, $B=\lfloor L/2\rfloor$. Let $U\sim\operatorname{Bin}(m,1/2)$ and take the fresh string for $x$ independently of $U$. Work at the shift $a=3^U b$. Let $H$ tend to infinity as a fixed positive power of $L$ times a fixed constant, with $H=o(L)$. Its exact choice is given below.

Divide the rectangle of (5) into grid squares

$$
 [u_0+iH,u_0+(i+1)H)\times[jH,(j+1)H)
$$

and keep those containing a white point of the rectangle. Fix one such point $(u,s)$ in each kept square. Discard the rows $j<10$. These cost $O(M/H)$ squares, which is negligible in (5) since $L/H\to\infty$ and $d>0$.

For every remaining row set $t=(j-10)H$. At time $t$ register a test if, for a kept square in that row,

$$
 u_0+(i-3)H\le U+u_t(x)<u_0+(i-2)H.
 \tag{9}
$$

There is at most one test per row. Conditional on $x$, each kept square has test probability at least $cH/M$. Indeed the possible values of $U$ in (9) comprise $H$ consecutive integers within $O(\sqrt m)$ of $m/2$, since $u_t(x)\le t\le B$ and $H=o(L)$. Use the central binomial lower bound there. By (5), if $\mathcal N$ counts the tests,

$$
 \mathbb E\mathcal N\gg (L/H)^d .
 \tag{10}
$$

The test and its witness are determined by $U$ and $\mathcal F_t$. We now upper-bound the same expectation using the future of the actual two paths.

### 3.1. Tests with a nearby zero gap

At a test, suppose $J_\tau=0$ for some $t\le\tau\le t+H$. Take the first such time. Its witness satisfies

$$
 H\le v=u-U-u_\tau(x)\le4H,\qquad
 9H\le s'=s-\tau\le11H .
$$

The lower bound on $v$ uses $u-U-u_t(x)>2H$ and $u_\tau(x)-u_t(x)\le H$. At this time,

$$
 \frac{3^v D_\tau}{2^{s'}}
 =
 \frac{3^u b}{2^s}+
 \frac{3^v(Z_\tau(x+a)-Z_\tau(x))}{2^{s'}}.
 \tag{11}
$$

Provided $Z_\tau(x)+Z_\tau(x+a)\le2^H$, the last term has magnitude at most $2^{(4\gamma-8)H}<2^{-9}$ for all sufficiently large $H$. The first term is white, so $D_\tau\ne0$ and $|D_\tau|$ satisfies (7) with $v,s'$. The correction condition is decided by this stopping time. The expected number of tests violating it is $O(L^3 2^{-H})$, by (4), the union bound over times through $L$ and the trivial bound $L$ on the number of tests.

Apply (8) conditionally at $\tau$, with the lower of the two positions as the new start. The expected number of departures in $[\tau,\tau+13H)$ is at least $c K H^q$. This interval lies within $[t,t+14H)$ and within the horizon $L$ because $t\le B$ and $H=o(L)$. The latter intervals have bounded overlap as $t$ runs over multiples of $H$. Summing conditional expectations and then using (3), the expected number of these tests with a nearby zero gap and valid corrections is

$$
 \ll (K H^q)^{-1}\,\mathbb E_U g_L(3^U b).
 \tag{12}
$$

### 3.2. Tests without a nearby zero gap

Every such test costs $H$ times of positive gap in $[t,t+H)$. These intervals are disjoint. By (3) the expected number of these tests is

$$
 \ll (\sqrt L/H)\,\mathbb E_U g_L(3^U b).
 \tag{13}
$$

Equations (10)–(13) give the central inequality

$$
 (L/H)^d\ll
 \left((K H^q)^{-1}+\sqrt L/H\right)\mathbb E_U g_L(3^U b)
 +O(L^3 2^{-H}).
 \tag{14}
$$

The constants in (14) are independent of $K$ and of the fixed multiplier in the choice of $H$ once $m$ is sufficiently large.

## 4. Closing the induction

Put $\theta=1/(2(1-q))<1$. Take $H=\lfloor c_* L^\theta\rfloor$ with a small fixed $c_*>0$. First require $K\le(c_*/2)^{1-q}$. Then $\sqrt L/H\le(K H^q)^{-1}$ for large $m$, since $H\ge c_*L^\theta/2$. Absorb the negligible error in (14) into its left side. Since $d>q$,

$$
 \mathbb E_U g_L(3^U b)
 \ge c_2 K L^d H^{q-d}
 \ge c_2 K c_*^{q-d}L^{d+\theta(q-d)}.
$$

The defining quadratic is precisely $d+\theta(q-d)=2q$. For large $m$, $L^{2q}\ge c_\epsilon(m+1)^q$ with a fixed $c_\epsilon>0$. Choose $c_*$ so small that $c_2c_\epsilon c_*^{q-d}\ge1$. Then fix a threshold $m_0$ for all the preceding large-$m$ requirements including $11H<m$, independently of $K$. Finally choose

$$
 0<K\le\min(1,(c_*/2)^{1-q},(m_0+1)^{-q}).
$$

For $0\le m\le m_0$, (6) holds since every odd shift gives a departure on the first step and $L(m)\ge1$. The previous argument proves the induction step at every $m>m_0$. This proves (6).

For an arbitrary large positive $a$, a zero gap at time $j<\lfloor(\log_2 a)/4\rfloor$ has a shift between $1$ and $2^{2\log_2 a}$ by SC (16). The same disjoint marking argument as in §2, now using (6) for all waits and the time budget $\lceil4\log_2(a+1)\rceil$, gives (1). Explicitly the unmarked steps have expected count $O(\sqrt{\log a}\,g_{\lfloor(\log_2 a)/4\rfloor}(a))$. If they account for at least half the initial range in expectation, (1) follows at once. Otherwise the total marked length has expectation $\gg\log a$, and each marked interval of length $h$ gives conditional expected cost $\gg K h^q\gg K h(\log a)^{q-1}$. For bounded $a$ the first departure occurs at time $v_2(a)$, so decreasing the absolute constant suffices. This completes the proof. $\square$
