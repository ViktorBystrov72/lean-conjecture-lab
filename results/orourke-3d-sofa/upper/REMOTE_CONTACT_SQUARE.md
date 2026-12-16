# Four contacts and the middle square

The original [contact calculation](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/CONTACT_DISKS.md)
left an interval search with ellipsoids. A different family of chord
balls gives a short algebraic exclusion, including the previously
uncovered central parameters. The proof works at **any legal pose**
of a connected body admitting a compact connected set of legal poses
joining the arms. The inspected pose need not be on the joining set.
This covers ordinary continuous passages as well.

## Configuration and conclusions

For $M\ge4$ suppose the placed body contains
$$
 \begin{array}{ll}
 P=(0,1-i,1-d),       & Q=(c,M+1+j,1),\\
 R=(1,1-a,1-u),       & S=(v,M+1+b,0),
 \end{array}
$$
where $i,j,c,d,a,b,u,v\in[0,1]$. Then

* **At four**, if $i=j=0$, $a,b>0$ and $c/a+d/b\le4$, we must have
  $$\min(c,d)<1/5\quad\text{or}\quad 2(c^2+d^2)\ge3.$$
  This excludes the entire earlier central range
  $3/10\le c,d\le7/10$, regardless of $u,v$.
* **At all gaps** we must have $M^2\le17$. At $M=\sqrt{17}$ and
  $a,b>0$ we must have $i=j=0$ and $c=d=1$.
* Below we give four explicit necessary alternatives, including for
  configurations without a balance relation.

In the [limiting interior configuration](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/BRIDGE.md#three-directions-at-a-limiting-interior-obstruction)
the balance holds at four, $a=\alpha$, $b=\beta$,
$u=d(1-ak)$, $v=c(1-bk)$ and $i=j=0$. We do not need a bound on
$k$ or the second-order inequality. For example, the
[endpoint sample](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/CONTACT_DISKS.md#exact-corner-witnesses-and-the-limit-of-four-ball-methods)
$$
 (c,d,a,b,k)=\left(\frac7{10},\frac{259}{859},\frac35,
                     \frac{111}{1000},-\frac{1000}{259}\right)
$$
has $u=v=1$ and $c/a+d/b=6671/1718<4$. It is excluded here.
The earlier counterexample to coverage by four balls of radius
$3D/8-1$ stands. The following test uses different radii.

At $M=\sqrt{17}$ even the remaining endpoint is impossible for an
**interior** orientation. Indeed $Q-P=(1,M,1)$. An arbitrarily small
rotation taking this vector towards $(1,0,1)$ increases both transverse
coordinates above one and decreases the height below $M$. In every
legal placement $x_Q\le1$ and $z_P\ge0$, so this would force $x_P<0$
and $z_Q>1$, hence height difference at least $M$. This argument uses
the interior hypothesis only in ruling out that endpoint. For a whole
trace in the interior, [lifting by fixed-row turns](REMOTE_INTERIOR.md)
already gives passage without any contact test.

## The four inequalities

Connectedness gives a point
$H=(x/2,1+M/2,1-z/2)$ for some $x,z\in[0,2]$. The height lies between
those of $P,Q$ and the corridor there is precisely a square. All four
marks have squared distance to $H$ at most $(M/2+1)^2+2<M^2$.
Use the [local chord inequality](RemoteCompression.lean) with both
parameters equal to two. For either lower mark $L$ and either upper
mark $T$ this gives
$$
 4|T-L|^2-13-6\bigl(|H-L|^2+|H-T|^2\bigr)\le0.                 \tag{1}
$$
In particular, writing $D=|T-L|$, the open ball of squared radius
$(D^2-13)/12$ centered at $(L+T)/2$ cannot contain $H$. The argument
uses the visit of the **same material point** $H$ to the first
corner. At such a visit all four marks are still in the full $z$
slab by the distance estimates. No ordering of their visits is needed.

Define
$$
 \begin{aligned}
 f(x,s)&=s^2-3(x-s)^2, &g(x,s)&=f(2-x,1-s),\\
 E(l,h)&=M^2-16+2M(l+h)+(l+h)^2-3(l-h)^2
         \ \ge\ M^2-16+6(l+h).
 \end{aligned}
$$
For the last inequality subtract the right side. At $M=4$ the
remainder is $2l(1-l)+2h(1-h)+8lh$ and it increases with $M$.
Put $D_0=E(i,j)$, $A=E(a,j)$, $B=E(i,b)$, $C=E(a,b)$.
Expanding (1) in the order $PQ,PS,RQ,RS$ gives
$$
 \begin{aligned}
 3+D_0+f(x,c)+f(z,d)&\le0,\\
 3+B+f(x,v)+g(z,d)&\le0,\\
 3+A+g(x,c)+f(z,u)&\le0,\\
 3+C+g(x,v)+g(z,u)&\le0.                                       \tag{2}
 \end{aligned}
$$

## A convex combination excludes the middle strips

Assume $M>4$ or $a,b>0$. Then $A,B,C>0$ and $D_0\ge0$. Write
$m(t,x,s)=(1-t)f(x,s)+tg(x,s)$. For $1/3<x\le5/3$ take
$t=(3x-1)/4\in(0,1]$. Directly,
$$
 m(t,x,s)=-1+\tfrac32(x-1)^2+2s(1-s)\ge-1 .
$$
For any $z\in[0,2]$ one can choose $r\in[0,1]$ simultaneously for
all $s\in[0,1]$ with $m(r,z,s)\ge-2$. Use the same rule in the
middle, zero on the low end and one on the high end. Indeed for
$0\le x\le1/3$, $f(x,s)\ge-2$ by concavity in $x$ and the endpoint
values.

Average (2) with weights $(1-t)(1-r),(1-t)r,t(1-r),tr$.
The $x$ terms average to at least $-1$ and the $z$ terms to at least
$-2$. The extra terms contribute at least $t((1-r)A+rC)>0$.
This contradicts (2). Interchanging the roles of $x,z$ gives the
same contradiction in the other middle strip. Thus each coordinate
is within $1/3$ of an end of $[0,2]$.

For $0\le x\le1/3$ we also have $f(x,s)>-1$ or
$f(x,s)\ge-2s^2$. Indeed the second inequality holds when $x\le2s$,
and otherwise $|x-s|\le1/3$. Applying this at both ends, use the
one inequality of (2) with the matching choices of $f,g$. If either
term exceeds $-1$ we get a contradiction since the other is at
least $-2$. Otherwise the following list gives **at least one**
necessary alternative:
$$
 \begin{array}{ll}
  2(c^2+d^2)\ge3+D_0,              & 2(v^2+(1-d)^2)\ge3+B,\\
  2((1-c)^2+u^2)\ge3+A,           & 2((1-v)^2+(1-u)^2)\ge3+C .
 \end{array}                                                       \tag{3}
$$

Each left side is at most four. For $M>4$ the right sides are at
least $M^2-13$, giving the general bound. At $M^2=17$ and $a,b>0$
only the first alternative can hold, with the claimed equalities.
For $M=4$ and $c,d\ge1/5$ the balance gives $a,b\ge1/20$ and
$a+b\ge1/5$ by $(a+b)(1/a+1/b)\ge4$. The middle two left sides
are at most $2(1+(4/5)^2)<3+6/20$, and the last right side is at
least $3+6/5>4$. Hence only the first alternative remains.

## Verification and scope

[RemoteContactSquare.lean](RemoteContactSquare.lean) proves the
middle-square test, the four alternatives (`forced_corner`),
the gap bound (`block_limit`), the endpoint restriction (`end_case`)
and the balanced exclusions (`exclude` and `central`), including
the passage and connectedness hypotheses. The last small-rotation
argument at the endpoint and the earlier derivation of the balance
are written arguments. A single possible contact pattern is being
tested. The calculation does not imply that every relaxed passage
has an ordinary lift, or that the two suprema agree at four.
