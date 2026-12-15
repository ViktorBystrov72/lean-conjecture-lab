# Exclusion for a Hölder frame with measurable positive speeds

Use a [separated arc of slab normals](LIPSCHITZ_CONTACTS.md)
with the isolated slab assumptions and strict fixed tests at
the selected contacts on an open subinterval. Use $N=P+Q$
with $P$ on the hull and $Q$ on the reflected hull. Suppose
there is a bi-Lipschitz parameter with
$$
           P'=aT,\qquad Q'=bU,\qquad 0<c\le a,b\le C
$$
almost everywhere, with unit fields $T,U$.

**Theorem.** These fields cannot have Hölder continuous
representatives of exponent $9999/10000$ on any open
subinterval. This includes every higher Hölder exponent.
There is no variation bound on the fields in this assertion
and no continuity requirement on the speeds. The exponent
is just a sufficient one.

## The slope in a fixed chart

By continuity and the [orthogonality result](LIPSCHITZ_CONTACTS.md)
the frame $T,U,N$ is orthonormal. Use the orientation in
[the cone chart](TURN_WITH_JUMPS.md#geometry-in-small-cones)
for which at every interior $v$ there are arbitrarily small
$r>0$ with the direction of $P(v+r)+Q(v-r)$ allowed.
Shorten the interval to put the frame in small cones about
$T_0,U_0,N_0$. Put
$$
                 k(v)=\frac{T(v)\cdot U_0}{T(v)\cdot T_0}.
$$
For any $v,w$ in the shortened interval, write
$$
 \begin{split}
      T(w)\cdot U(v)&=d(v,w)(k(w)-k(v))+O(|w-v|),\\
      \frac{U(w)\cdot T(v)}{U(w)\cdot U(v)}
               &=d_*(v,w)(k(v)-k(w))+O(|w-v|).
 \end{split}                                                       \tag{1}
$$
Both coefficients lie between fixed positive constants and
the error constants are uniform. For the first relation express
$T(w)$ as the normalization of
$$
 T_0+k(w)U_0-
     \frac{(T_0+k(w)U_0)\cdot N(w)}{N_0\cdot N(w)}N_0 .
$$
The derivative in $k$ of the pairing with $U(v)$ is uniformly
positive in small cones, by continuity from the reference
frame. The normal changes by at most $K|w-v|$. Exchange
$v,w$ in the first formula and divide by the positive
denominator for the second.

Fix a large constant $A$ so that a negative difference of
$k$ of size at least $A|w-v|$ in either formula dominates
its error, with at least half its contribution left. The
choice is independent of the parameter. We will show that
$$
                     k(t)-k(s)\ge -A(t-s)\qquad (s<t).            \tag{2}
$$

## A running minimum and a set of positive length

If (2) fails on $[l,r]$, the continuous function
$f(v)=-k(v)-Av$ has $f(r)>f(l)$. Define
$$
       M(v)=\min_{v\le u\le r} f(u),\qquad
             G=\{v\in[l,r]:M(v)=f(v)\}.
$$
The running minimum is continuous and nondecreasing and
$M(r)>M(l)$. Every value in its range occurs on $G$ by
taking a minimizing point of the corresponding final interval.

At each $v\in G$ with $v<r$ we have
$$
                  k(v)-k(v+s)\ge A s\quad(0\le s\le r-v).
$$
Interchange the two contacts, translating the base to $v$.
In this order the centered ratio in
[the angular work estimate](ANGULAR_WORK.md) is the second
left side in (1) with $w=v+s$. Hence it is at least a fixed
positive multiple of $k(v)-k(v+s)$, in particular of $s$.
All hypotheses of that estimate hold, with the same two
physical faces interchanged by reflection. By (2) there,
$$
        0\le\int_v^{v+h} (f(u)-f(v))\,du\le K_v h^2              \tag{3}
$$
for all sufficiently small positive $h$.

Use the compact sets $G_n$ in $G\cap[l,r-1/n]$ on which (3)
holds with $K_v=n$ for every $0<h\le1/n$. Their union is
$G\setminus\{r\}$. For $v\in G_n$, $0<h\le1/(2n)$,
$$
 h(M(v+h)-M(v))
          \le\int_{v+h}^{v+2h}(f(u)-f(v))\,du\le4n h^2 .
$$
Thus $M$ restricted to $G_n$ is Lipschitz, using boundedness
for larger gaps. Since the images cover an interval up to at
most one value, some $M(G_n)$ has positive length. The same
holds for $G_n$. This step accounts for possible singular
increases of $M$.

## Differentiation with the open gaps included

Fix such a $G_n$. Extend $M$ from $G_n$ by linear interpolation
in the gaps and constants on the two outer intervals to obtain
a nondecreasing Lipschitz function $m$. Take an interior
density point $v$ of $G_n$ at which $m$ is differentiable.
Put $b_0=-A-m'(v)\le-A$. Then
$$
      \int_{v-\rho}^{v+\rho}
         |k(u)-k(v)-b_0(u-v)|\,du=o(\rho^2).                    \tag{4}
$$
Indeed the assertion holds with $-m(u)-Au$ in place of $k(u)$
by differentiability. On a complementary gap $(a,b)$ with
$a\in G_n$ and length $h\le1/n$, the integral of $|f-m|$
is at most $K_n h^2$, by (3) at $a$ and the Lipschitz bound
for $m$. For small $\rho$ every gap meeting the indicated
window is contained in the double window, by density at $v$.
Their total length is $o(\rho)$ and hence the sum of their
squared lengths is $o(\rho^2)$. This proves (4).

## The mixed chord has the wrong sign

Write $E(u)=k(u)-k(v)-b_0(u-v)$. For $y<x$ in the window
of (4) the first line of (1) gives
$$
         T(x)\cdot U(y)
               \le -c_1(x-y)+K(|E(x)|+|E(y)|)
$$
with $c_1>0$, by the choice of $A$. Integrating on
$v-\rho<y<x<v+\rho$ with weights $a(x)b(y)$ therefore gives
at most $-c_2\rho^3+o(\rho^3)$ by the two speed bounds and
(4). By the [mixed chord identity](PAIRED_CHORDS.md#an-intrinsic-observation)
this integral is
$$
               \frac{1-|P(v+\rho)+Q(v-\rho)|^2}{2}.
$$
The identity holds for the present absolutely continuous
curves by integrating the first derivative and using
$T(x)\cdot N(x)=0$. Hence this material difference has length
greater than one for all small positive $\rho$. Its direction
cannot be allowed. This contradicts the approaching continua
at $v$ and proves (2).

Consequently $k(v)+Av$ is nondecreasing and $k$ is of bounded
variation locally. Equation (1)'s reconstruction expresses
$T$ and then $U$ as smooth functions of $k,N$ in these cones,
so they also have bounded variation locally. This contradicts
[the finite turning theorem](TURN_WITH_JUMPS.md).

The proof requires the isolated setting, a separated Lipschitz
arc with free contacts, the positive lower speed bounds and
the stated frame regularity. It does not give these hypotheses
at an arbitrary failure of ordinary attainment.

[Lean](AngleGrowth.lean) checks scalar bounds for this
proof and the angular work estimate. It does not formalize
the volume variations or the measure and compactness arguments.
