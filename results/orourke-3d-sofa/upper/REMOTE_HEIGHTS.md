# Twenty-six height functions for all poses

This gives a geometric reduction of the [distant-turn series](REMOTE_GRID.md)
and an arithmetic formula for its coefficients. The geometric part works
for the entire corridor at every length. It concerns **all rigid poses at
once**, including the two endpoint conditions.

For any nonempty compact material set $B\subset\mathbb R^3$ there is a
compact superset $H(B)$ described by 26 Lipschitz height functions of two
variables. Every rigid pose placing $B$ inside the corridor places $H(B)$
inside it as well. This holds for every translation at each rotation. A
connected $B$ may be enlarged to its component in $H(B)$ without changing
a single admissible motion. The same construction works for finite sets
of material sites and the two labeled tests at any width.

On the grid, integer height codes reduce the number of candidates needed
for coefficient $A_n$ from $2^{6n^3}$ to $2^{O(n^2)}$. They also give a
finite formula by addition, multiplication, division with remainder and
comparisons. No maximum over shapes or choice of paths occurs in that
formula. The constants are large and the method is asymptotic.

The [boundary reconstruction theorem](REMOTE_SHELL.md#what-the-26-views-determine)
also uses these 26 directions. It keeps exact ray depths. Its choice of
a common direction for three axes gives a [cubic-time wall check](REMOTE_TIMED.md#intersecting-line-sections)
for a supplied time table.

## Directions inside right-angle wedges

Let $\mathcal D=\{-1,0,1\}^3\setminus\{0\}$. For every pair $a,b$ of
orthogonal unit vectors there is a $k\in\mathcal D$ with
$$
a\cdot k>1/3,\qquad b\cdot k>1/3. \tag{1}
$$
In particular the same holds for one unit vector by choosing any
orthogonal companion.

Order the absolute coordinates of $a+b$ as $x\ge y\ge z\ge0$. Their
squares sum to two. At least one of
$$
x>1.30,\qquad x+y>1.72,\qquad x+y+z>2.06
$$
holds. All decimals here are exact. Otherwise
$$
\begin{aligned}
2&=(x-y)x+(y-z)(x+y)+z(x+y+z)\\
 &\le1.30x+0.42y+0.34z\\
 &=0.88x+0.08(x+y)+0.34(x+y+z)
 \le1.982.
\end{aligned}
$$
For a successful prefix of length $j$, put the corresponding signs in $k$
and all other entries zero. With $c_j$ the indicated threshold, let
$u=a\cdot k$ and $v=b\cdot k$. Then $u+v>c_j$ and $u^2+v^2\le j$ by
orthogonality. On $u\le1/3$, the squared norm for $u+v\ge c_j$ is at
least $1/9+(c_j-1/3)^2$, which exceeds $j$ in all three cases. The same
argument excludes $v\le1/3$. This proves (1).

[RemoteConeHull.lean](RemoteConeHull.lean) checks the direction theorem
in Euclidean three-space and both wall implications below. The independent
test [test_remote_heights.py](poses/test_remote_heights.py) also checks
the signed prefix rule on the 6,560 nonzero quaternions with entries from
$-4$ to $4$.

## A closure that preserves corridor membership

Choose an axis $h$ with $k_h\ne0$ for each $k$. Use the first such axis
in the order $y,z,x$. Write
$$
l_k(p)=k_h p_h,\qquad w_k(p)=(p_i-k_i l_k(p))_{i\ne h}
$$
for its height and two base coordinates, listing the latter in coordinate
order. Set
$$
\begin{aligned}
F_{B,k}(w)&=\max_{q\in B}\bigl(l_k(q)-3\|w-w_k(q)\|_1\bigr),\\
H(B)&=\{p:\ l_k(p)\le F_{B,k}(w_k(p))\text{ for every }k\in\mathcal D\}.
\end{aligned} \tag{2}
$$
The maximum is attained. Each $F_{B,k}$ is 3-Lipschitz in the $\ell^1$
metric. The set $H(B)$ is closed, contains $B$, and is confined to its
coordinate box by the six coordinate directions. For $p\in H(B)$ and
any $w$, the triangle inequality gives
$l_k(p)-3\|w-w_k(p)\|_1\le F_{B,k}(w)$. Thus $F_{H(B),k}=F_{B,k}$
and $H(H(B))=H(B)$. Monotonicity follows immediately from (2).

For each $p\in H(B)$ and each $k$, some $q\in B$ satisfies
$$
q-p=t k+e,\qquad t=l_k(q)-l_k(p)\ge 3\|e\|_1,\qquad e_h=0. \tag{3}
$$
Indeed the other two entries of $e$ equal $w_k(q)-w_k(p)$ for the
maximizer in (2). Equation (3) says that from $p$ each of 26 fixed
closed cones reaches the set.

Suppose $B$ satisfies a clause
$$
a\cdot q\le c\quad\text{or}\quad b\cdot q\le d
$$
with orthogonal unit normals. Take $k$ from (1) for this clause. For the
point $q$ of (3), both $a\cdot(q-p)$ and $b\cdot(q-p)$ are nonnegative,
since $t\ge3\|e\|_2$. Hence the alternative valid at $q$ holds at $p$.
The same proof works for a single half-space. Taking all supporting
half-spaces even shows $H(B)\subseteq\operatorname{conv} B$.

Pull each wall clause back through a rigid pose. Its one or two normals
retain the required lengths and orthogonality. Consequently the entire
[wall predicate](REMOTE_NORMALIZATION.md), the end arms and the strong
exit are preserved. There is no selection of a witness depending
continuously on time in this argument. A separate $q$ may be used for
every clause.

In particular, for every connected ordinary or relaxed maximizing body,
the component of $H(B)$ containing it adds zero volume. One can always
choose a maximizing representative equal to that component if a maximizer
of the given kind exists. To see the last claim, write $C$ for the
component. The inclusions $B\subseteq C\subseteq H(B)$ and idempotence
give $H(C)=H(B)$. This is a necessary saturation condition up to null
sets and supplies a representative for the relaxed maximum. It leaves
ordinary attainment open.

The functions depend on the body alone and apply simultaneously to all its passages.

## Integer height words

Use [the unscaled site box and labeled graph](REMOTE_GRID.md#definition-of-the-integers)
with $N=6n^3$. All row extrema of $H(q)/\|q\|^2$ on a site set $S$ are
unchanged on $H(S)$, by the single half-space property. At a lower
vertex the disjunction at width $w=n+2$ is
$$
-X_i\le w-\max_{S} X\quad\text{or}\quad Y_i\le w+\min_{S} Y
$$
in rotated coordinates after division by the quaternion norm squared.
At an upper vertex the normals are those of $Z$ and $-Y$.
Thus all vertex tests, including the terminal width, hold on $H(S)$
whenever they hold on $S$. The same holds on $H(S)\cap G_n$.
Conversely every test passes to subsets.

If $S$ is a connected accepted set of largest cardinality, then it is
**one component** of $H(S)\cap G_n$ in the 26-neighbor graph. Indeed the
component containing $S$ is itself accepted by the same walk and cannot
contain even one extra site.

For direction $k$, put the projection $w_k(G_n)$ in its smallest integer
coordinate rectangle. For a side with site count $d_i$ along axis $i$,
the projected side length in sites is $d_i+|k_i|(d_h-1)$ when $i\ne h$.
Here $(d_x,d_y,d_z)=(6n,n,n)$. Fill each rectangle by scanning its rows in
alternating directions. Consecutive base sites are a unit step apart.

| Nonzero coordinates of $k$ | Count | Sites per rectangle |
| --- | ---: | ---: |
| $x$ | 2 | $n^2$ |
| $y$ or $z$ alone | 4 | $6n^2$ |
| $y,z$ | 4 | $6n(2n-1)$ |
| $x,y$ or $x,z$ | 8 | $n(7n-1)$ |
| All three | 8 | $(7n-1)(2n-1)$ |

The total is $D_n=242n^2-104n+8$. Each height $F_{S,k}$ on the integer
rectangle is an integer. It lies between $-33n$ and $6n$ since the
height magnitude is at most $6n$ and the sum of the side lengths is at
most $9n$. Encode the first height in that interval, then every successive
difference in $\{-3,\ldots,3\}$. Hence the word count is
$$
C_n=(39n+1)^{26}\,7^{D_n-26}. \tag{4}
$$
Allow **every** word, even those whose heights fail a Lipschitz inequality
between rows. It defines a mask by (2) restricted to $G_n$. No larger
answer can result because each component must still pass the graph test.
Every maximizing set occurs by the preceding component argument.

## A finite arithmetic coefficient

For a word $h$ of (4) and a root $p\in G_n$, set $S(h,p)$ to the component
of the root in its mask, empty when the root is absent. Let $s(h,p)$ be
its size. Put $e(h,p)=0$ if the component is empty. Otherwise $e(h,p)$ is
the following bit.

Use Boolean matrix operations, so the sum of bits is their OR and their
product is their AND. For the $L=8(80n)^3$ rotation-label pairs form the
$L\times L$ matrix $T$. A bit is one if both vertices pass the tests for
$S(h,p)$ and their cells meet. Let $a,b$ be the start and terminal indicator
columns. Define $e(h,p)=a^\top T^{L-1} b$. Loops at passing vertices permit
padding, and a simple path uses at most $L-1$ edges. The material component
itself uses the row indexed by $p$ of the corresponding Boolean power
$N-1$ of the masked material adjacency matrix with loops. All these are
finite integer operations since $u\lor v=1-(1-u)(1-v)$ on bits.

With **ordinary** integer sums and products define
$$
\begin{aligned}
B_n&=1+NC_n,\\
Z_n&=\sum_{h=0}^{C_n-1}\sum_{p\in G_n} e(h,p)\,B_n^{s(h,p)},\\
a_n&=\sum_{j=1}^{N}[Z_n\ge B_n^j].
\end{aligned} \tag{5}
$$
Here $[P]$ equals one for true $P$ and zero otherwise. Every contributing
term has exponent at most $A_n$, some term has exponent $A_n$, and the
number of terms is smaller than the base. Thus
$$
B_n^{A_n}\le Z_n < B_n^{A_n+1},\qquad a_n=A_n.
$$
In particular the [exact series](REMOTE_GRID.md) may be read entirely
as sums and comparisons of explicitly specified integers,
$$
V=6-\sum_{j=1}^{\infty}\frac{8a_{2^{j-1}}-a_{2^j}}{8^j}.
$$
The geometric argument in that theorem gives upper bounds for all passages
and scaled solid witnesses converging to the same number. A word and root
contributing the top power, followed by a graph walk, furnish the witness
at each level. One can extract a walk by retaining predecessors, or by
repeated Boolean matrix tests.

The number of bits in $Z_n$ is $O(n^5)$. Processing each word and its roots
takes polynomial time and space in $n$, using one graph at a time. Hence
$a_n$ can be evaluated in $2^{O(n^2)}$ bit operations and polynomial
space. In particular, a certified additive accuracy $\varepsilon$ and an
ordinary passage within $\varepsilon$ of the supremum cost at most
$2^{O(1/\varepsilon^2)}$ bit operations by choosing the first dyadic
$n\ge72/\varepsilon$. For a nonrational $M$, the translation uses $M$ as a
symbolic parameter. Even at small $n$ (4) can exceed the number of material
subsets. These estimates are not practical numerical claims.

## Reproduction

Run from the repository root.

```sh
u=results/orourke-3d-sofa/upper
lake env lean "$u/RemoteConeHull.lean"
python3 "$u/poses/remote_heights.py"
python3 "$u/poses/test_remote_heights.py" -v
```

[remote_heights.py](poses/remote_heights.py) implements the word bijection,
the direct height transform by two sweeps on each base axis, and (5) with
graph search substituted for Boolean powers. The tests compare the
transform with the defining maximum, check (3) separately, exercise a
nontrivial cavity fill, and verify the word count and the base bound.
The four small examples use short certificates, including the
[first two coefficients](REMOTE_GRID.md#first-two-coefficients) and
[the third coefficient and the bounds at four](REMOTE_THIRD.md).
They bypass the exhaustive sums in (5).
