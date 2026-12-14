# Primitive classes on a hypothetical escaping orbit

13 December 2026 · [Saving test](savings.md) · [Lean audit](Audit.lean)

**Conditional structure.** If a positive Collatz trajectory escapes, its component contains an infinite sequence of classes with no even member. The two directions satisfy opposite summability constraints. Every fixed leading binary block occurs with bounded gaps in the forward direction, with gaps measured in odd inputs. This gives necessary conditions for escape. We do not know whether such a sequence exists.

## Factoring out the initial halvings

For $n>0$ use $F(n)=3n+2^{\nu_2(n)}$. Write $x\sim y$ when $F^d(x)=F^d(y)$ for some $d\ge0$. Equivalently, the two shortcut orbits meet at equal times with equal counts of odd inputs. A **component** allows meetings at possibly different times, without any count condition.

Both $F$ and $D(x)=2x$ induce injective maps of the classes, and they commute. The **rank** of $n$ is the largest $k$ such that $n\sim2^k x$ for some $x$, or infinity if all $k$ work. At finite rank $k$ the class of $x$ is unique. It is **primitive**, meaning no member is even. Every representative of a primitive class is odd, but oddness alone does not suffice. For example $5\sim4$.

The rank is finite on escaping components, since each individual [partner set is finite](../../ConjectureLab/CollatzPartnerBounds.lean) there. It is infinite on the component of 1 by the [saving test](savings.md). These results leave both possibilities open for any additional cycle. When the rank is finite the maximum saving agrees with it at every sufficiently large depth.

[Definitions and factorization](../../ConjectureLab/CollatzPrimitive.lean) · [Transport](../../ConjectureLab/CollatzSavingTransport.lean)

Let $W_d$ be the [worst inverse time](frontier.md) for $d$ odd inputs. If $n$ has finite rank $k$, then $F^d(n)$ has finite rank $j$ and

$$
 k+d\le j\le k+W_d+2.
 \tag{1}
$$

For the lower bound $2^d$ divides every $F^d(x)$. For the upper bound, every class of the form $[4x]$ has a representative prime to three. If $x=2^a u$ with $u$ odd and divisible by three, use $2^a(4u+1)$, since $F(4u+1)=4F(u)$. Now a saving of $h+W_d+2$ at $F^d(n)$ gives $F^d(n)\sim 2^{h+W_d}z$ for a unit $z$. Find $v$ with $F^d(v)=2^{W_d}z$ and cancel $F^d$ to obtain $n\sim 2^h v$. This also transports infinitude of rank in both directions along $F$, and restoring the divisions gives the component assertion for $T$.

## A permutation with integer labels

For primitive $x,y$ draw the edge

$$
 [x]\xrightarrow{e}[y]\quad\Longleftrightarrow\quad F(x)\sim 2^e y .
$$

Each class has one successor, and $1\le e\le4$ by (1) and $W_1=2$. Each has a predecessor as well. The preceding construction provides a $v$ with $F(v)\sim 2^4 y$. Remove all available initial halvings from $v$. Two candidate predecessors with labels $e,f$ would have $2^f x\sim 2^e x'$ by cancellation, forcing $f=e$ by the rank and then $x\sim x'$.

A positive start $n$ has a lap somewhere on its shortcut orbit with time $p>0$ and odd count $u$ exactly when

$$
 F^u(n)\sim 2^p n .
$$

For the reverse implication, write the common image equality at depth $d$ and factor $F^d(n)=2^t v$ with $v$ odd. Then $F^{d+u}(n)=2^{t+p}v$, so the same odd state occurs at $t$ and $t+p$ with count difference $u$. Dividing out available powers of two in the class preserves this test. Thus a return in the permutation gives a genuine lap. The number of edges is its odd count, and their labels sum to the shortcut time.

[Edges](../../ConjectureLab/CollatzPrimitiveEdges.lean) · [Laps](../../ConjectureLab/CollatzSavingLaps.lean) · [Representatives at odd depths](../../ConjectureLab/CollatzPrimitiveOrbit.lean)

## Weights in the two directions

Start at a primitive $n$ on an escaping component. For $d\ge0$ choose primitive representatives $x_d,y_d$ respectively $d$ edges forward and backward. Let $f_d,g_d$ sum the labels on the respective segments. Thus

$$
 F^d(n)\sim 2^{f_d}x_d,\qquad F^d(y_d)\sim 2^{g_d}n .
$$

Both exponents lie in $[d,W_d+2]$, and

$$
 \sum_{d\ge0}\frac{2^{f_d}}{3^d}<\infty,\qquad
 \sum_{d\ge0}\frac{3^d}{2^{g_d}}<\infty .
 \tag{2}
$$

In particular $d\log_2 3-f_d$ and $g_d-d\log_2 3$ both tend to positive infinity. No linear separation is asserted.

Here is the proof. In any family of distinct classes, at most $12D^{19/20}$ chosen representatives can lie in any interval of $D\ge1$ consecutive integers. Otherwise two would have identical labels by the [interval bound](intervals.md). This estimate gives a convergent sum of $1/(x+1)$ by geometric shells. The [maximal balance function](balance.md) $G$ is bounded by $1/(x+1)$, is positive on escaping components, is constant within each class, and satisfies $G(2x)=G(x)/2$ and $G(Fx)=G(x)/3$. Consequently $G(x_d)=2^{f_d}G(n)/3^d$ and $G(y_d)=3^dG(n)/2^{g_d}$. Neither list repeats a class, so the two sums converge.

[Counting classes](../../ConjectureLab/CollatzClassCounts.lean) · [Forward weights](../../ConjectureLab/CollatzPrimitiveWeights.lean) · [Backward weights](../../ConjectureLab/CollatzPrimitiveReverse.lean)

## Leading blocks in every sufficiently late window

For every positive integer $m$ there is a $K$ depending only on $m$ with the following property. Fix **any** escaping $n>0$ and a floor $B$. At every sufficiently large $d$, some $j\in[d,d+K]$ has the following property for **every** primitive representative $x$ obtained from $F^j(n)$ by removing all available initial halvings. Its leading binary digits give $m$, that is $\lfloor x/2^i\rfloor=m$ for some $i\ge0$, and $T^r(x)\ge B$ for every $r\ge0$.

First consider $T^t(n)\sim 2^k x$. There is an $r$ with $T^{t+k+r}(n)=T^r(x)$, by extending a synchronized meeting. In general if $T^{a+r}(n)=T^r(w)$, the nonnegative lag $a$ is unique for each $w$, since $n$ does not repeat. Moving forward from $x$ only increases this lag. Thus after a fixed threshold none of the finitely many states below a given floor can occur anywhere on any such path from $x$.

By the [reciprocal tail estimate](../../ConjectureLab/CollatzCompression.lean), above a sufficiently high floor all nonrepeating orbits satisfy $L F^j(x)\le(L+1)3^j x$ at every depth, for any prescribed $L\ge1$. Indeed the sum of $1/(T^i x+1)$ is at most $1300(243/256)^q$ above $32^q$. Take the floor at least $2L$ and the sum at most $1/(2L+2)$. Apply the exponential bound on the adjusted height and $e^{-s}\ge1-s$. Comparing the two sides of a common image equality shows $T^t(n)$ and $2^k x$ are within a factor $1+1/L$ of each other.

Choose $L=4m+4$. At odd depth $d+K$ use [bounded ternary truncation](../../ConjectureLab/CollatzSmoothPrefixes.lean) to obtain the head $4m+2$ by dividing the large endpoint by $2^i3^b$, with $b\le K$. The digit identity moves the ternary division back to a state at odd depth $j=d+K-b$. There its binary head is $4m+2$. The factor estimate leaves the head $m$ on $2^k x$ after removing two more binary digits. Taking the floor above $m$ ensures that this head also occurs on $x$.

It would therefore suffice for **no escape** to find one $m>0$ and one $B$ such that every positive start with that head and its entire shortcut orbit above or at $B$ has an even partner, with no bound on the meeting time. This condition would still allow other cycles.

[Lags](../../ConjectureLab/CollatzLatePartners.lean) · [Uniform ratios](../../ConjectureLab/CollatzPartnerRatio.lean) · [Window theorem](../../ConjectureLab/CollatzPrimitiveHeads.lean)
