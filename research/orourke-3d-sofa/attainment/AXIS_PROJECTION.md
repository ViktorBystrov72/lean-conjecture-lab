# Projection to a fixed full row at an ordered switch

Work at an unmarked switch $p$ of unit widths in the
[whole marked component](COMPONENT_TRACE.md). Denote the two
labels by $F$ (full row $i$) and $P$ (full row $j$), and use
the [row charts](TILTED_ROWS.md#statement-and-coordinates). Assume
a [free low point](FREE_SECTOR.md) in row $i$ with respect to
this component. Suppose this row admits pairs in $O_i\times I_i$
with $Y_i(b)>1$ and with **both strict signs** of $Y_i(o)-Y_i(b)$.
No inward condition on the material is needed.

In row $j$ use $X,Y,U=\sigma Z+(1-\sigma)/2$, with $\sigma=\pm1$.
Take $u=\sigma s_i,\ v=-k_i,\ x=k_j,\ t=\sigma s_j$. Assume
there are distinct switches approaching $p$ with $u>0$.
Let $O,I$ be the material on $X=1,0$, respectively, and put
$$
 A=\{U(o):o\in O,\ Y(o)=1\},\qquad
 B_0=\{U(b):b\in I,\ Y(b)=1\},\qquad E=\{Y=0\}\cap B ,
$$
where $B$ is the body. Assume $A,B_0$ nonempty.

**Theorem.** In each of the following cases
$$
                        \min A\le\max B_0 .                      \tag{1}
$$

1. $Y(o)\le1\le Y(b)$ for all $o\in O,b\in I$.
2. $Y(o)\ge1\ge Y(b)$ for all such pairs and $\min_E X>0$.
3. The order of case 2, with $\max_E X>0$ and
   $E_0=E\cap\{X=0\}$ nonempty, where
   $B_0\subset(\min_{E_0} U,\max_{E_0} U)$.

In particular, when the [positive comparison atom](EDGE_MASS.md)
also applies, the two closed intervals spanned by $A,B_0$ intersect.
One of the two threshold lines then contains at least two distinct
material points, since a pair with $z>w$ also occurs.

The proof below uses no angular parametrization or maximality.
It projects a relatively open piece of the trace onto a scalar
axis of feasible rotations. Separation between components of that
axis is allowed.

## The axial test and the topological step

The high pairs in row $i$ force $|v|\le C|u|$ on **both**
nearby labels. In fact the transverse test is compulsory at
each such pair near $p$, since the height branch fails strictly.
Use $-v\Delta Y_i+s_i\Delta Z_i\le(v^2+u^2)/2$ at the two
pairs and absorb the quadratic term. Thus
$$
        t=u+\rho vx,\qquad \rho=-\sigma\nu_j,\qquad
        \nu_1=-1,\quad\nu_2=1,\qquad t/u\longrightarrow1
                                                                  \tag{2}
$$
for $u\ne0$. At $u=0$ also $v=t=0$, so row $i$ is unchanged
and full. Any such point in the component is $p$ by freeness.
Indeed a point of $P$ there is a switch, and every other point
of $F$ with row $i$ unchanged uses the same tight full test at
the free low point.

For any small scalar $s$ call $(u,v,x)=(0,0,s)$ the axial
rotation at $s$. It belongs to the unrestricted label $F$ if
for every triple $o,b,m$ of material points at least one of
the following holds:
$$
 \begin{split}
     X(o)-X(b)+s(Y(o)-Y(b))&\le\sqrt{1+s^2},\\
     Y(b)-Y(m)-s(X(b)-X(m))&\le\sqrt{1+s^2}.
 \end{split}                                                     \tag{3}
$$
The full row $i$ is already satisfied. In particular if the first
test alone always holds the axial rotation is a switch.

Here is the topological fact we will use. Let $T$ be the part
of the whole marked component in a sufficiently small closed
chart ball with one or more closed inequalities imposed.
Suppose $p\in T$, other points of $T$ approach $p$, and its
relative boundary in the component is confined to $p$ and the
chart rim. There cannot be a continuous real function $s$ on $T$
with only zero $p$ such that (3) holds everywhere on $T$.
Indeed the component of each approaching point in $T$ meets
$p$ or the rim by boundary bumping. On the rim $|s|$ has a
positive lower bound if the rim is met. Thus the scalar images,
which are intervals on those components, give axial feasibility
on an interval from zero of positive length. To see this also
when none of the components contains $p$, take a subsequence
with a common sign of the rim values and let the initial values
tend to zero. The corresponding continuous axial rotations
through $p$ would all lie in the whole marked component, which
contradicts the free point.

For the rest of the proof suppose $\min A>\max B_0$.
Use a fixed pair at height one with $z-w>0$. At poses with
row $j$ full it gives
$$
        (z-w)t\le\sqrt{1+x^2+t^2}-1\le(x^2+t^2)/2 .
$$
Thus $u=O(x^2)$ at these poses when $u>0$.

## Choice of sector

Use the scalar
$$
                            s=x-Du
$$
for a large fixed positive constant $D$. When both faces have
only height one, case 2 applies since $\min_E X>0$. In case 1
with some strict height difference, nearby switches with $u>0$
must have $x>0$. Indeed use a fixed strict negative difference
in the transverse test with $u=O(x^2)$. In this case impose
$u\ge0,\ s\ge0$ on $T$. In cases 2 and 3 impose only $u\ge0$.
A tail of the switches belongs to $T$ in every case.

There is a constant $k_0$ independent of $D$ such that on both
labels near $p$, $u>0$ and $x\ge k_0 u$ imply $u=O(x^2)$.
Only $F$ needs a check. Choose any $m\in E$ with $X(m)>0$.
The fixed positive pair at height one has compulsory transverse
comparison because the height excess at its inner point against
$m$ is
$$
                      x X(m)+O(u)+O(x^2)>0
$$
for large $k_0$ and small $x$, using (2). This proves the claim.
In particular for fixed $D>2k_0$ the sector boundary $s=0$
is excluded in a sufficiently small punctured ball. Thus $T$
has the required boundary property and $s$ has only zero $p$.

## Comparing the transverse tests

Suppose (3) fails along points of $T$ tending to $p$.
Take violating pairs and a height witness, passing to limits.
Write $\Delta$ for the difference at $o,b$. The limiting pair
belongs to $O\times I$, and $u>0$ throughout the sequence.
The true transverse excess at the source exceeds the axial
one by
$$
            u(D\Delta Y+\Delta U)+o(u).                         \tag{4}
$$
Indeed the difference of the two square roots has magnitude
$O_D(u(|x|+u))$ by (2).

In case 1, $s>0$ and the first violation in (3) imply
$\Delta Y>0$ along the sequence. Thus in the limit both heights
are one and $\Delta U$ has strictly positive limit.
In cases 2 and 3 the limiting $\Delta Y$ is nonnegative.
At equality both heights are one and $\Delta U>0$ in the limit.
Consequently $D$ can be fixed sufficiently large in advance so
that $D\Delta Y+\Delta U$ is strictly positive on all limiting
pairs, by compactness. This choice still works for larger $D$.
The source therefore fails the transverse comparison at $o,b$.
It cannot be in $P$, and in $F$ the height comparison must hold
against every material point.

## Comparing the height tests

In the coordinates $X,Y,U$ the true height row is proportional
to $Y+\alpha X+\beta U$ with
$$
       \alpha=-x-t\beta,\qquad |\beta|\le C_1 u,\qquad
                   L=\sqrt{1+\alpha^2+\beta^2}.
$$
The first equality is orthogonality to the transverse row
$(1,x,t)$ and the estimate follows by smoothness and (2),
since at $u=v=0$ the coefficient is zero for **every** $x$.
Thus the difference of the true and axial unnormalized height
excesses at $b,m$ is
$$
 (-Du-t\beta)(X(b)-X(m))+\beta(U(b)-U(m))
                          +\sqrt{1+s^2}-L .                      \tag{5}
$$
Use an axial height minimizer $m$ in (3), which retains the
violation. Its limit lies in $E$. We have $X(b)\to0$.
In cases 1 and 2, $\min_E X>0$. In case 3 with $s>0$, every
limit of minimizers maximizes $X$ on $E$, since minimizing
$Y-sX$ against any point of $E$ gives $X(m)\ge\max_E X$.
In these cases the last term of (5) is $o(u)$ and the entire
increment is positive for $D$ sufficiently large, a contradiction.
The constant $C_1$ is independent of $D$.

There remains case 3 with $s<0$. Now every point of $E_0$
minimizes $Y-sX$ exactly. The limiting inner point has height
one, since the axial height test fails and $Y\le1$ on $I$.
Both limiting heights are one by $\Delta Y<0$ along the
sequence. Choose $m\in E_0$ with $\beta(U(b)-U(m))\ge0$
using the strict inclusion in case 3. Also the transverse
violation in (3) gives
$$
                X(b)\le X(b)+1-X(o)<s\Delta Y=o(|s|).
$$
In (5) the first term is therefore $o(u|s|)$. The last term
has a positive lower bound of order $u|s|$. To see this,
$x<k_0 u$ eventually, since $k_0u\le x<Du$ would contradict
the earlier quadratic bound. For fixed $D>4k_0+4C_1+4$,
$$
 \begin{aligned}
     s^2-\alpha^2-\beta^2
       &=D u(Du-2x)-2xt\beta-t^2\beta^2-\beta^2\\
       &\ge D u|s|/4
 \end{aligned}
$$
eventually. Indeed $Du-2x\ge |s|/2$, $|s|\ge Du/2$ and
the two terms containing $t\beta$ are $o(u^2)$. Divide by
$\sqrt{1+s^2}+L\to2$. The positive increment again contradicts
the height condition on $F$.

All restrictions on $D$ are finite and can be met before
shrinking the chart ball. We have established (3) on $T$,
contrary to the topological step. This proves (1).

[AxisProjection.lean](AxisProjection.lean) checks the scalar
increment formulas and the positive margin in the last case,
using $a=Du$, $4x\le a$, $\beta^2\le a^2/16$ and eventually
$2xt\beta+t^2\beta^2\le a^2/32$. It does not assume a positive
lower bound on $u/|s|$.
