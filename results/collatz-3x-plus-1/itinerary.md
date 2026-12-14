# Exactly $9n$ lists of $n$ consecutive visits at arbitrary height

13 December 2026 · [Lean audit and examples](Audit.lean) · [Reproduction](choices.md#reproduction)

Use the shortcut $T(2x)=x$, $T(2x+1)=3x+2$. At a [visit](tally.md), the integer $x$ begins with one of the nine specified ternary words. Write $x/3^a\in[c,c+1)$ using rational division. Call $a$ its depth, and write the word $c$ in decimal. We count consecutive visits with **all** states from the first visit through the last at least 8192. Read the list from the first visit, including both endpoints.

For each integer $n\ge1$ there is a finite catalogue $\mathcal L_n$ with these properties.

* Exactly **$9n$** lists of length $n$ occur at arbitrarily large initial heights. They form $\mathcal L_n$.
* A list with initial depth $a\ge48(n-1)$ belongs to the catalogue. At **every** fixed depth $a\ge48(n-1)+13$, all lists in the catalogue occur.
* Each list occurs above any floor in any initial congruence class of positive modulus, on a trajectory that later reaches any prescribed positive target prime to three.
* For some $K_n,B_n$, from **every** start $x\ge B_n$ the set of length $n$ lists beginning at shortcut times $0,\ldots,K_n$ is exactly $\mathcal L_n$. The last visit can come after $K_n$.

In particular, on an escaping orbit every list of each fixed length would occur with bounded gaps once the orbit is sufficiently high. Conversely, if an orbit contains all the catalogues at some times, it escapes. Whether any such orbit exists remains open.

## Why pairs do not suffice

The [18 transitions](transitions.md) have labels $e=(c,d,t,h)$. The words are $c,d$, the duration is $t$, and $h=s+a-b$ with $s$ odd inputs, initial depth $a$ and final depth $b$. Put $\alpha_e=3^h/2^t$. From $x$ to $y=T^t x$ we have $y/3^b\ge\alpha_e x/3^a$.

The rows $(891,95,27,15)$ and $(95,243,24,16)$ each occur. Yet the list $(891,95,243)$ is impossible even at the original floor. Its last normalized value would be at least $891\cdot3^{31}/2^{51}>244$, while the last word requires a value below 244.

[Lean example](../../ConjectureLab/CollatzItineraryExample.lean)

## Counting without generating paths

Work over the rationals on the union $D$ of the nine half-open unit intervals $[c,c+1)$. For each row form

$$
I_e=[c,c+1)\cap [d/\alpha_e,(d+1)/\alpha_e).
$$

Both the 18 intervals $I_e$ and the 18 images $\alpha_e I_e$ partition $D$. The finite check verifies the endpoints, a piece starting at each $c$, a successor at each internal right endpoint and disjointness. Thus $f(x)=\alpha_e x$ on $I_e$ gives a bijection of $D$. Let $g$ be its inverse. Read the label of a point as the left endpoint of its unit interval.

[Endpoint check](../../ConjectureLab/CollatzItineraryTable.lean) · [Coverage](../../ConjectureLab/CollatzItineraryPartition.lean) · [Bijection](../../ConjectureLab/CollatzItineraryExchange.lean)

Write $C$ for the nine left endpoints and set

$$
D_0=\varnothing,\qquad D_{n+1}=C\cup g(D_n).
$$

Each inverse branch multiplies by $2^t/3^h$, with $t\ge20$ and $h\le24$. Every endpoint stays on a ternary grid. An inverse image of such a point cannot be a positive integer below $2^{20}$, since cancellation of powers of three leaves the factor $2^t$ in its numerator. So the union is disjoint and $|D_n|=9n$.

For $x\le y$ in $D$, the first $n$ labels agree exactly when $(x,y]$ contains no point of $D_n$. At length one this is just the unit interval partition. At length at least two the first two labels determine the row. Conversely, every row's left endpoint is in $C$ or maps into $C$. Thus a pair of points with no intervening cut is on one row. On a common row the map is increasing and maps onto the whole image piece, so cuts between the two images correspond exactly to inverse cuts between the original points. Induction proves the claim.

The catalogue reads the first $n$ labels starting at the points of $D_n$. Each occurs once there. Every point in $D$ gives the same list as the largest cut at or below it when $n\ge1$.

[Ternary grid](../../ConjectureLab/CollatzItineraryGrid.lean) · [Inverse cuts](../../ConjectureLab/CollatzItineraryBoundaries.lean) · [Separation](../../ConjectureLab/CollatzItineraryPieces.lean) · [Cardinality](../../ConjectureLab/CollatzItineraryComplexity.lean)

## Passing between the model and integers

Put $m=n-1$ and $E_m=3^{24m}$. Starting at the last word with its unit interval, pull an interval $[l,r)$ back through each successive row in reverse order by the rule

$$
L=\max(c,l/\alpha_e),\qquad U=\min(c+1,r/\alpha_e).
$$

The result can be empty. Both endpoints are on the grid of step $1/E_m$. They never coincide. For a new equality one of $c,c+1$ would have to be the inverse image of a ternary grid point, excluded above. Every rational point in a nonempty interval gives the specified list under $f$.

The [affine bound with the even count](../../ConjectureLab/CollatzTailWidth.lean) gives

$$
3^s x\le 2^t y,\qquad
2^t(y+1)\le3^s(x+2^{t-s}).
$$

Since $2^t\le2^{38}<3^{24}$, this implies $2^t(y+E_j)\le3^s(x+E_{j+1})$. Now $s+a=b+h$, so the following two deductions apply at each step,

$$
3^a(l/\alpha_e)\le x\ \Longrightarrow\ 3^b l\le y,\qquad
x+E_{j+1}\le3^a(r/\alpha_e)\ \Longrightarrow\ y+E_j\le3^b r.
$$

**Necessity.** By contraposition and induction, a true list starting at $x$ has $3^aL<x+E_m$ and $x<3^aU$. If $L>U$ and $a\ge48m$, the rescaled gap is at least $3^a/E_m\ge E_m$, a contradiction. Hence $L<U$ and the list belongs to $\mathcal L_n$.

**Sufficiency.** For a nonempty interval it suffices to have $3^aL\le x$ and $x+E_m\le3^aU$ at depth $a\ge24m$, provided all states through time $38m$ are at least 8192. Indeed the two deductions give the required bounds for the remaining list with $b=s+a-h\ge24(m-1)$ when $m>0$. The endpoint phase identity from the transition proof counts exactly one visit in the segment including the start and excluding the end. This ensures that the integer trajectory skips no visit.

Write $z=3E_m L$, a positive integer. Take **any** $x$ with $\lfloor x/3^A\rfloor=z$ and $A\ge24m+12$. Then $a=A+24m+1$. The lower inequality is immediate and the initial grid width gives $3^aU\ge3^A(z+3)$, enough for the upper inequality. Also $2^k T^k x\ge x\ge3^a$ and $2^{38m}8192\le3^{24m+13}$, giving the required floor.

For any prescribed depth in the stated range, taking $x=3^A z$ works. To prescribe a residue and later target, apply the [common time construction](transitions.md#continuing-to-a-prescribed-target) to the same $z$ and take $A$ large enough. At fixed list, modulus, floor and target the initial depth, total time to the target and odd count can be chosen simultaneously for all residues.

[Intervals](../../ConjectureLab/CollatzItineraryCells.lean) · [Margins](../../ConjectureLab/CollatzItineraryTransport.lean) · [Necessity](../../ConjectureLab/CollatzItineraryChains.lean) · [Sufficiency](../../ConjectureLab/CollatzItineraryForcing.lean) · [Cylinder](../../ConjectureLab/CollatzItinerarySeeds.lean) · [Exact language](../../ConjectureLab/CollatzItineraryRealization.lean)

## One orbit and bounded gaps

Fix a positive ternary head $z$. By the [smooth prefix lemma](../../ConjectureLab/CollatzSmoothPrefixes.lean), for some $N>0$ every $u\ge N$ has $\lfloor u/(2^t3^j)\rfloor=3z+1$ for some $t,j\ge0$. Given a minimum depth $A$, for every sufficiently large $x$ first choose $b\ge A+3N$ with $N\le u=\lfloor x/3^b\rfloor<3N$. This bounds $t$ by $3N$ independently of $A$. Then

$$
\left\lfloor\frac{x}{2^t3^{b+j}}\right\rfloor=3z+1,\qquad
\left\lfloor\frac{T^t x}{3^{s+b+j+1}}\right\rfloor=z.
$$

The second equality follows from $3^s x\le2^t T^t x$ and $2^t(T^t x+1)\le3^s x+3^t$, since $t\le b$. The extra ternary digit absorbs the error.

Apply this to the forcing head of each of the finitely many lists and take the maximum of the time bounds. Increasing the height threshold ensures every visit starting in this window also has depth at least $48m$. This proves the window assertion.

A repeated state makes the orbit bounded. Each state starts at most one list of any fixed length, since the word is unique and the next visit time is determined. A bounded orbit therefore misses lists once $9n$ exceeds its number of states. Together with the window assertion this gives the claimed escape criterion. It does not decide whether a single positive orbit can realize the full language.

[Bounded gaps](../../ConjectureLab/CollatzItineraryHeads.lean) · [Uniform windows](../../ConjectureLab/CollatzItineraryWindows.lean) · [Escape criterion](../../ConjectureLab/CollatzItineraryEscape.lean)
