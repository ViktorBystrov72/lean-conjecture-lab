# Synchronized starts and the largest preimage

12 December 2026 · [Lean examples and axiom audit](Audit.lean)

**The Collatz conjecture remains open.** The results below distinguish three possible outcomes for each positive integer. A finite witness certifies the visit to 1. The proof does not supply that witness for all starts.

## Results

Put $T(x)=x/2$ for even inputs and $T(x)=(3x+1)/2$ for odd inputs. Write $a_t(x)$ for the number of odd inputs in the first $t$ steps, counting $x$ and excluding the endpoint. Call two starts **partners** if at some common time both their states and their odd counts agree. For example, at time ten the five starts $768,904,906,908,909$ all reach 8 with two odd inputs.

To read the odd count as the clock, use

$$
F(x)=3x+2^{\nu_2(x)}\qquad(x>0),\qquad F(0)=0.
$$

This expanding map also appears in [Lyapunov Weaver, equation (9)](https://rstation.ai/problems/collatz/papers/114). It is increasing along positive orbits. Its values need not increase with the input. Two positive starts are partners exactly when they have the same image under some common iterate of $F$.

Let $M_d(n)$ be the largest integer $y$ with $F^d(y)=F^d(n)$. It exists since $3^d y\le F^d(y)$. Read this maximum after one doubling for each odd input and compare it with the normalized height

$$
P_d(n)=\frac{M_d(2^d n)}{2^d},\qquad
Q_d(n)=\frac{F^d(n)}{3^d}.
$$

For **every** $n>0$ both sequences are nondecreasing in $d$ and

$$
0\le Q_d(n)-P_d(n)\le16(8/9)^{\lfloor d/2\rfloor}.
\tag{1}
$$

The same approximation can use many different starts. For any integers $j\ge0$ and $d\ge96j$ there are at least $2^j$ distinct integers $y$ with

$$
F^d(y)=F^d(2^d n),\qquad
0\le Q_d(n)-y/2^d\le16/4^j.
\tag{2}
$$

There is no restriction on the size or trajectory of $n$. The error is absolute.

| Outcome for the ordinary Collatz orbit of $n>0$ | Behavior of the maxima |
| --- | --- |
| Reaches 1 | $P_{4s}(n)\ge 2^s n$ for some integer $s>0$, hence for all sufficiently large $s$ |
| Enters a different cycle | $P_d(n)$ is unbounded and $P_{4s}(n)<2^s n$ for every integer $s>0$ |
| Tends to infinity | $P_d(n)$ is bounded |

For each $s>0$ the first test asks for just one integer $y$ satisfying

$$
F^{4s}(y)=F^{4s}(2^{4s} n),\qquad y\ge 2^{5s} n.
\tag{3}
$$

For $n=3$ take $s=2$ and $y=5094$. Both 768 and 5094 are at 1 at shortcut time 25 with eight odd inputs, so their eighth $F$-iterates equal $2^{25}$. Here $5094\ge3072$. Once $n$ reaches 1, there is an integer $A$ such that at every $s\ge A$ at least $2^{\lfloor(s-A)/3\rfloor}$ distinct starts satisfy (3).

[Diagonal estimates](../../ConjectureLab/CollatzDiagonal.lean) · [Crossing test](../../ConjectureLab/CollatzPartnerThreshold.lean)

A [faster inverse construction](routing.md) also gives an equivalent test **without any scaling**. Replace (3) by $F^{4s}(n)=F^{4s}(y)$ and $y\ge2^s n$. For example, at $s=3$ both 3 and 39 have image $2^{25}$. The proof below retains the scaled construction because it gives explicit error constants and a larger multiplicity bound.

## From two labels to one integer

Scaling by $2^k$ commutes with $F$. Restoring the divisions at every shortcut step gives

$$
F^{a_t(x)}(x)=2^t T^t(x).
\tag{4}
$$

Indeed an even input leaves the restored integer unchanged. At an odd input the restored integer has exactly $t$ trailing zeros and its next value is three times itself plus $2^t$. From any positive state finitely many halvings expose another odd input. Thus every odd count occurs.

If $F^d(x)=F^d(y)$ choose times $i\le t$ at which the two paths have odd count $d$, interchanging the paths if necessary. Equation (4) gives $T^i(x)=2^{t-i}T^t(y)$. The first path can halve $t-i$ more times. The converse follows directly from (4).

In the same way, reaching 1 is equivalent to some $F^a(n)$ being a power of two. If this value is $2^i$, all later values are $2^{i+2r}$ at odd times $a+r$. If the orbit misses 1, the odd part of every $F^d(n)$ is at least three. Thus $F(x)\le(10/3)x$ along that orbit.

[Restoration and synchronization](../../ConjectureLab/CollatzLowBit.lean) · [Growth gap](../../ConjectureLab/CollatzPartnerGrowth.lean)

## The exact largest binary prefix

First allow independent clocks. Fix nonnegative integers $t,r,k$ and write $v=T^t(n)$ and $a=a_t(n)$. Seek all starts $y$ with

$$
T^{k+r+t}(y)=v,\qquad a_{k+r+t}(y)=a.
$$

These are the starts that agree with $2^{k+r}n$ at the indicated time. For $k\ge4a$ the largest possible head $\lfloor y/2^k\rfloor$ is

$$
\left\lfloor\frac{2^{r+t}v}{3^a}\right\rfloor.
\tag{5}
$$

For integers $0\le b\le a$ and $k\ge4a+2b$, at least $2^b$ distinct starts attain this head. In fact the set of **all** heads stabilizes by $k=4a$. It consists of $\lfloor z/3^d\rfloor$ for the nonnegative integers $z,d$ satisfying

$$
T^{r+t}(z)=v,\qquad d+a_{r+t}(z)=a,\qquad d>0\ \Longrightarrow\ 3\nmid z.
$$

**Proof.** A target $w$ prime to three admits two different odd predecessors of the form $(2^e w-1)/3$, each itself prime to three, with the smaller gap at most four and the larger at most six. Start with $e=1$ or 2 as required modulo three. Increasing the gap by two sends the predecessor $u$ to $4u+1$. Three successive candidates therefore meet all three residue classes modulo three.

Fix $0\le b\le d$. Repeat the construction for $d$ odd inputs, branching the first $b$ times and using the cheaper gap thereafter. Pad with initial halvings to a fixed total time $k\ge4d+2b$. Distinct choices give distinct starts since the positions of the odd inputs can be read from the trajectory. For $d=0$ it suffices to start at $2^k w$.

The [digit identity](../../ConjectureLab/CollatzArrival.lean) gives

$$
\left\lfloor y/2^k\right\rfloor =
\left\lfloor T^k(y)/3^{a_k(y)}\right\rfloor.
$$

Cutting at step $k$ gives the condition on $z,d$, since any path containing an odd input ends prime to three. The inverse construction with $b=0$ supplies the converse. To attain (5) with the stated multiplicity take $d=a$ and $z=2^{r+t}v$. The affine lower bound $3^a y\le2^{k+r+t}v$ rules out any larger head.

[Exact inverse tree](../../ConjectureLab/CollatzInverseLabels.lean) · [Head set and multiplicity](../../ConjectureLab/CollatzPartnerBlocks.lean)

For an integer threshold $D\ge0$ and $k\ge4d$ the corresponding test for the restored map is

$$
M_d(2^k n)\ge 2^k D\quad\Longleftrightarrow\quad F^d(n)\ge 3^d D .
$$

This follows by taking $r=0$ and $t$ with $a_t(n)=d$ for attainment, and using $3^d y\le F^d(y)$ in the other direction. The smaller dilation in (1) requires a separate estimate.

## A finite inverse certificate

Write $L(d)=\lfloor 5d/2\rfloor+3$. For every $v$ prime to three and every $d\ge0$, there is a start $z$ prime to three such that

$$
T^{L(d)}(z)=v,\qquad a_{L(d)}(z)=d,\qquad
2^{L(d)}v\le3^d z+2\cdot 2^{L(d)}.
\tag{6}
$$

The final inequality controls the affine offset as well as the time. For comparison, [*Worst-root inverse cost and smaller visitors to Collatz triples*, §2](https://rstation.ai/problems/collatz/papers/229) derives stronger asymptotic inverse frequencies using stationary laws. The proof here uses a finite table with an explicit clock and offset at every depth.

### Checking the table

Each node at depth $j\ge1$ represents a ternary class $r\bmod 3^{j+1}$. A leaf uses $e=\lfloor5j/2\rfloor$. An internal node stores a fallback at $e=\lfloor5j/2\rfloor+3$ and three refinements, one for each next ternary digit. Its fallback is used only when the remaining odd count is exactly $j$.

For all 411 stored integers $z$ the Lean kernel checks

$$
3\nmid z,\qquad T^e(z)=r,\qquad a_e(z)=j,\qquad
2(2^e r-3^j z)\le 2^e.
$$

The last inequality is checked with the negative term moved to the other side. For $r+3^{j+1}q$ use $z+2^e\cdot3q$. The shortcut affine identity preserves the odd count, gives the required endpoint and leaves the offset unchanged. This lifts each check to the entire class.

The six roots have $j=1$ and cover the units modulo nine. For instance, $r=2$ is a leaf with $e=2,z=2$. At $r=7$ the fallback has $e=5,z=74$. The forest has 276 leaves, 135 internal nodes and maximum depth ten. To generate a node, try the inverse gaps for $j$ odd inputs within the leaf budget, padding any unused time with initial halvings. Minimize the normalized offset. If no witness passes, store a witness for the fallback budget and split the class. The Lean proof uses only the stored witnesses, so no optimality claim about this search is needed.

[Table, verifier and lift](../../ConjectureLab/CollatzInverseCover.lean)

### Composing the blocks

For $d>0$ the table supplies a block of $j$ odd steps with $1\le j\le d$. A terminal block fits in $L(d)$ shortcuts. For $j<d$ pad the block to $h=L(d)-L(d-j)\ge\lfloor5j/2\rfloor\ge2j$. Initial halvings preserve the normalized offset. The contribution from a recursively constructed path ending at the start of this block is multiplied by $3^j/2^h\le3/4$. Consequently the total error is at most $1/2+(3/4)\cdot2=2$. The base case $d=0$ is pure halving. This proves (6).

[Composition proof](../../ConjectureLab/CollatzInverseClock.lean)

## Uniform error at every target in the image

For all $n>0$ and $d\ge0$,

$$
3^d M_d(n)\le F^d(n)\le3^d M_d(n)+2\cdot2^{L(d)} .
\tag{7}
$$

The lower bound follows from $F(x)\ge3x$. For the other bound use induction from $d=0$. If $d>0$ the integer $F^d(n)$ is prime to three. When $2^{L(d)}$ divides it, apply (6) to the quotient. Equation (4) turns the resulting $z$ into a preimage, so $z\le M_d(n)$.

Otherwise put $x=F^{d-1}(n)$. The power of two dividing $x$ is at most $2^{L(d)-1}$, since it also divides $F(x)$. Hence

$$
F(x)\le 3x+2^{L(d)-1}.
$$

Use the preceding bound at $d-1$, together with $M_{d-1}(n)\le M_d(n)$ and $4\cdot2^{L(d-1)}\le2^{L(d)}$. The total error is at most $(6/4+1/2)2^{L(d)}$, as required.

After replacing $n$ by $2^d n$ the error in (7) divided by $2^d3^d$ is $16(8/9)^{\lfloor d/2\rfloor}$ for even $d$ and two thirds of that bound for odd $d$. This proves (1). Doubling any preimage doubles its image, proving monotonicity of $P_d$ together with monotonicity of $M_d$ in $d$.

[Largest preimage and error](../../ConjectureLab/CollatzRightmost.lean)

### Multiplicity

Let $0\le b\le d$ and $k\ge6b$. Apply (7) at $m=2^{k-6b}n$ and put $z=M_d(m)$. At odd time $b$ the exact head construction gives $2^b$ distinct starts $y$ with

$$
F^b(y)=F^b(2^{6b}z),\qquad
\left\lfloor y/2^{6b}\right\rfloor=\left\lfloor F^b(z)/3^b\right\rfloor\ge z.
$$

Advance both paths to odd time $d$. For each such $y$ we have

$$
F^d(y)=2^k F^d(n),\qquad
2^k F^d(n)\le 3^d y + 2\cdot 2^{L(d)+6b}.
\tag{8}
$$

Set $k=d$ and $b=j$. For $d\ge96j$ the error divided by $2^d3^d$ is at most $16\cdot 2^{6j}(8/9)^{48j}\le16/4^j$, since $256\cdot 8^{48}\le9^{48}$. This proves (2).

[Simultaneous estimate](../../ConjectureLab/CollatzPartnerMass.lean)

## Reading the three outcomes

**Escape.** By (4) the values of $Q_d(n)$ are precisely the values $2^tT^t(n)/3^{a_t(n)}$. These lie between half and all of the [adjusted height](../../ConjectureLab/CollatzEscape.lean) obtained by replacing $T^t(n)$ with $T^t(n)+1$. For a positive orbit that adjusted height is bounded exactly when the orbit has no repeated state. This is equivalent to tending to infinity. Inserting the omitted even states of the ordinary orbit preserves this alternative.

In fact $P_d$ and $Q_d$ have the same upper bounds. Both are nondecreasing and their difference tends to zero by (1). Even the whole family $y/2^k$ with $y$ a partner of $2^k n$, over all $k\ge0$, has the same upper bounds. Each such pair agrees after some common odd count $d$, so $3^d y\le2^k F^d(n)$, and the family includes every $P_d$. In particular, an escaping start has only finitely many unscaled partners.

[Boundedness criterion](../../ConjectureLab/CollatzPartnerBounds.lean)

**Reaching 1.** Allow a general dilation $2^k$ in (3) and require $y\ge2^{k+s}n$. One such witness implies

$$
F^{4s}(n)\ge 3^{4s}2^s n=162^s n.
$$

An orbit missing 1 has $F^{4s}(n)\le(10/3)^{4s}n$, which is strictly smaller for $s>0$.

Conversely, suppose $F^a(n)=2^i$. For $s\ge a$ the last $3s$ of the $4s$ steps all quadruple the restored integer. Thus $F^{4s}(n)\ge192^s n$. For $s\ge5$ we have $192^s\ge2\cdot162^s$. Choose $0\le b\le4s$ with

$$
6b\le k,\qquad 2s+6b+2a+5\le k+i.
$$

The error in (8) for $d=4s$ is at most half of $2^k F^{4s}(n)=2^{k+i+8s-2a}$. Each of its $2^b$ starts therefore satisfies $3^{4s}y\ge 2^k 162^s n$, the desired threshold. For the diagonal $k=4s$ use $A=a+5$ and $b=\lfloor(s-A)/3\rfloor$ for $s\ge A$.

**A different cycle.** Repetition gives unbounded $P_d$ by the escape criterion. Failure to reach 1 rules out every crossing. Conversely these two properties force eventual periodicity outside the known cycle. Neither the approximation bound nor its multiplicity proves that a crossing occurs.
