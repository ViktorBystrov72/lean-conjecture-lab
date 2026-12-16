# A sparse divisibility obstruction to long delays before a Collatz meeting

Let $T(2z)=z$ and $T(2z+1)=3z+2$, and let $u_i(z)$ count the odd inputs in the first $i$ steps from $z$. A meeting means equality of both states and both counts. Write $\gamma=\log_2 3$. All starts are positive integers.

The [scale estimate](gap-scales.md) bounds the number of scales with a delay of order $M^2$ when each path has at most $M$ odd inputs. It leaves the last exceptional scale unknown. Here we give a pointwise structural restriction on **any one** such delay, with effective constants. The only external Diophantine input is the published uniform bound on the number of nondegenerate solutions of a unit equation. We need no bound on their heights.

## 1. The obstruction

Fix a rational $0<\delta\le1$, and put
$$
      s=\lceil384/\delta\rceil,\qquad \beta=1/(s+1).
$$
Choose any rational $0<\eta\le\beta/64$.

**Theorem 1.** There exist effectively computable $M_0,C,c>0$, depending only on $\delta,\eta$, with the following property. Suppose that for some integer $M\ge M_0$, integers $b,t\ge0$ and starts $x,y$,
$$
 \begin{gathered}
   |x-y|\le 2^b,\qquad u_t(x),u_t(y)\le M,\qquad
   (T^t x,u_t(x))\ne(T^t y,u_t(y)),\\
                         t-b\ge\delta M^2.                      \tag{1}
 \end{gathered}
$$
Then there are at least $cM$ times in $[b,t]$ separated by at least $20M$ with the **same signed count difference**, of absolute value $h\ge\beta M/3$. Each time lies in the middle of an interval of simultaneous halvings extending at least $\beta M$ steps to either side.

For one such $h$, there are integers $\ell,k$ with
$$
          19M\le\ell\le CM,\qquad 1\le k\le C ,
$$
and two positive sums $U,V$ of the following form. Each sum independently uses a nonempty subset $I\subseteq\{1,\ldots,k\}$ and increasing integer positions $p_r$ for $r\in I$,
$$
          \sum_{r\in I}2^{p_r}3^{k-r},\qquad
            \beta M/2\le p_r\le\ell-\beta M/2 .                  \tag{2}
$$
They satisfy
$$
     3^h V-U>0,\qquad
     \gcd(2^\ell-3^k,\,3^hV-U)\ge (2^\ell-3^k)\,2^{-\eta M}.      \tag{3}
$$
In fact there is a positive integer $D\le2^{\eta M}$ with $(2^\ell-3^k)\mid D(3^h V-U)$.

The assertion is uniform in the initial separation and in the delay. The upper bound $C$ can grow with decreasing $\eta$. The positions in (2) are indexed by subsets, so missing powers of three are allowed. We give a separate converse for complete words and exact divisibility in [Gap scales, §6.2](gap-scales.md). Condition (3) on its own is a necessary condition. We do not claim that it suffices to construct a delayed meeting.

For each fixed $\delta,\eta$, (2)–(3) are an arithmetic test with a polynomial number of candidates in $M$, once the constants are fixed. A negative test rules out (1) even at an exceptional scale. The constants from the proof are too large to suggest a practical implementation. There is no claim of an unconditional computable last exception.

### Proof outline

At many cuts followed by few odd inputs, a determinant calculation expresses the normalized integer difference as a short sum with rational coefficients common to a family of cuts. The powers of two in this expression vary in a short interval. Each term has one of two factors coming from the count difference, according to its row of origin.

Compare two cuts with the same coefficient list and few odd inputs between them. The uniform unit equation theorem provides a bounded number of ways to fix ratios within minimal vanishing subsums. A relation mixing the two row factors fixes the count difference. A relation involving two terms at the same endpoint allows those terms to be combined. A counting argument repeats these operations while keeping linearly many cuts.

Once the count difference is fixed, the two lists at the endpoints of a transition have the same coefficients. In the absence of a further combination the minimal vanishing subsums give a permutation of these terms. Following one cycle of this permutation gives (3).

## 2. Cuts with few nearby odd inputs

Write $X_i=T^i x$, $Y_i=T^i y$, $a_i=u_i(x)$, $b_i=u_i(y)$, and
$$
          d_i=3^{-b_i}Y_i-3^{-a_i}X_i,\qquad
          j_i=\max(a_i,b_i),\quad m_i=\min(a_i,b_i).
$$
The integer $3^{j_i}d_i$ is nonzero for $i\le t$. Indeed a state after at least one odd input is prime to three. If the counts differ, one term is a unit at three and the other divisible by three. For equal counts a zero would give a meeting. With $\sigma_i,\tau_i$ the parities of $X_i,Y_i$,
$$
          2d_{i+1}=d_i+\tau_i3^{-b_{i+1}}-\sigma_i3^{-a_{i+1}}.   \tag{4}
$$
Each correction before subtraction is in $[0,1/3]$. Thus $|d_i|\le2^{b-i}+1/3$ and $|d_i|\le1$ for $i\ge b+1$. Any interval of simultaneous halvings there has length at most $\gamma M$, since its initial nonzero integer $3^M d_i$ has absolute value at most $3^M$ and is divisible by two to the power of its length.

Divide $[b+1,t)$ into disjoint consecutive intervals of length $24M$ and a remainder. At least $\delta M/48$ full intervals occur for sufficiently large $M$. At most $2M/s$ contain more than $s$ odd inputs in the two rows together. This leaves at least $\delta M/64$ intervals with at most $s$ such inputs. In each of these, at offsets from $4M$ to $8M$, take $s+1$ consecutive disjoint slots of length $2w$, where
$$
              w=\lfloor 2M/(s+1)\rfloor\ge\beta M .
$$
At least one slot consists entirely of simultaneous halvings. Take its midpoint $i$ as a cut. The cuts are at least $20M$ apart, and the next $8M$ steps after each cut still belong to its full interval.

For a cut $i$ the bound
$$
       3^{m_{i-w}}|d_{i-w}|\le 3^M2^{-4M}+3^s\le 2\cdot3^s
$$
follows by expanding (4) from the left endpoint of the full interval. The initial term has been halved at least $4M$ times. Each correction after rescaling has size at most $3^s$ before the geometric weights because there are at most $s$ later odd inputs in the interval. Thus with $h_i=|a_i-b_i|$,
$$
      1\le |3^{j_i}d_i|\le 2^{1-w}3^{h_i+s},
                 \qquad h_i\ge\beta M/3                           \tag{5}
$$
for all sufficiently large $M$. In particular the counts differ. Include their orientation in all subsequent classifications and, within each orientation, name the row with larger count $X$, the other $Y$. Denote the corresponding counts by $a_i>b_i$. The signed integer
$$
                  g_i=3^{h_i}Y_i-X_i
$$
is a unit at three. The absolute value bound in (5) is unchanged.

## 3. Common coefficient lists

Take $\theta=\eta/(16s)$. A cut will be assigned a type. This means fixed data for a set of cuts in the given instance. The number of types will be bounded independently of $M,x,y,b,t$, even though the data themselves can vary with the instance.

**Lemma 2.** The cuts of §2 admit a bounded number of types, each with a representation
$$
        g_i=\sum_{l=1}^r A_l 2^{p_{il}}3^{\sigma_l(h_i-h_0)},
        \qquad 1\le r\le s,\qquad 0\le p_{il}\le\theta M.        \tag{6}
$$
The nonzero rational $A_l$, the labels $\sigma_l\in\{0,1\}$, the integer $h_0$ and the orientation are fixed in a type. The integral exponents satisfy $0\le h_i-h_0\le\theta M$. There is a common positive denominator $D\le2^{\eta M}$ for the $A_l$ in the type. At each represented cut the sum of the absolute values of the terms in (6) is at most $2^{4M}$.

**Proof.** Record the orientation, the two numbers of odd inputs in the next $8M$ steps, and the bins of width $\theta M$ of $h_i$ and of each odd position in these steps relative to $i$. Keep each row in chronological order. These data give at most
$$
              B_0=2(s+1)^2(2+\lceil8/\theta\rceil)^{s+1}        \tag{7}
$$
types. Within one type let $h_0$ be the minimum $h_i$ and let the minimum of each position separately be $q_l$. Write the position at cut $i$ as $q_l+p_{il}$. Set $\sigma_l=0$ for an input of the leading row $X$ and 1 for the other row $Y$.

Expansion of (4), or subtraction of the two affine recurrences, gives
$$
         F_i+\sum_l U_{il}C_l\equiv0\bmod 2^{8M},
   \qquad F_i=3^s g_i,\qquad U_{il}=2^{p_{il}}3^{\sigma_l(h_i-h_0)} .
$$
For the $j$th odd input in a row, $C_l$ equals $-2^{q_l}3^{s-j}$ in row $X$ and $2^{q_l}3^{h_0+s-j}$ in row $Y$. These are fixed integers. Indeed multiplication by $3^s$ clears all count changes. The vector $F$ has nonzero entries of absolute value at most $3^{M+s}\le2^{2M}$ by (4) and the bound on $d_i$. All entries of $U$ are at most $2^{3\theta M}$.

Let $d$ be the rational rank of the matrix $U$ of all cuts of this type. Every minor of size $d+1$ of the augmented matrix $[U\mid F]$ is divisible by $2^{8M}$, since $F$ is a combination of the columns modulo that number. Every such minor has absolute value at most
$$
                     (s+1)!\,2^{(2+3s\theta)M}<2^{8M}.
$$
Thus $F$ lies in the rational column span of $U$, including when the number of cuts equals the rank. The rank cannot be zero since $F\ne0$. Choose independent columns and solve on a nonzero minor. Cramer's rule gives (6) after division by $3^s$ and discarding zero coefficients. The common denominator is at most $3^s s!\,2^{3s\theta M}\le2^{\eta M}$. The coefficient numerators before division by this denominator are bounded by $s!\,2^{(2+3s\theta)M}$. Multiplication by the individual entries and summation give the bound $2^{4M}$ for sufficiently large $M$. $\square$

## 4. Comparing two cuts of the same type

We allow two refinements of (6).

* When $h_i$ is fixed on a set of cuts, put its value in the type and absorb $3^{\sigma_l(h_i-h_0)}$ into $A_l$. Call the resulting type fixed. Its representation is $g_i=\sum_l A_l2^{p_{il}}$.
* When two terms have the same label and $p_{il}-p_{ik}$ is fixed, combine them by taking the smaller power of two as the common factor. Drop a zero coefficient. In a fixed type all terms have the same label for this operation.

Each operation preserves the bounds on the common denominator and on the sum of the absolute values. A combination strictly reduces the number of terms, and at least one term remains by (5).

Take cuts $i<i'$ of the same type, with $L=i'-i$. Suppose at most $K$ odd inputs occur between them, where $K$ is a fixed bound. Write $a,b'$ for the two numbers of odd inputs in rows $X,Y$ respectively, and $h=h_i$, $h'=h_{i'}=h+a-b'$. The counts at the cuts have the same orientation. Write
$$
     C_X=\sum_{j=1}^a2^{u_j}3^{a-j},\qquad
     C_Y=\sum_{j=1}^{b'}2^{v_j}3^{b'-j}
$$
using the positions in the transition relative to $i$. The slots around the two cuts force $w\le u_j,v_j<L-w$ whenever a position occurs. Subtraction gives
$$
            2^L g_{i'}=3^a g_i+3^{h'}C_Y-C_X.                   \tag{8}
$$
From §2 and the bound on the number of odd inputs,
$$
        20M\le L\le K+(K+1)\gamma M\le3(K+1)M,\qquad a+b'>0 .     \tag{9}
$$
In particular
$$
              3^K 2^{4M}+ 3^K 2^{L-w}<2^{L-\eta M}              \tag{10}
$$
for sufficiently large $M$. The left side bounds the absolute sum of all initial terms and all terms of $C_X$. Each terminal term on the left of (8) has absolute value at least $2^{L-\eta M}$, since its denominator before multiplication by $2^L$ divides $D$.

### 4.1. How many ratios need to be considered?

Expand (8) into at most $N=2s+K$ signed terms with total zero. Choose a partition into minimal nonempty vanishing subsums. For a given type, fixed $a,b'$ and an assigned position in this list, each term is a fixed nonzero rational coefficient times
$$
                         2^e3^{\sigma h},\qquad \sigma=0,1,      \tag{11}
$$
where $e$ may include $L$. In an unfixed type the initial and terminal terms inherit their labels in (6). The factor $3^{\sigma(a-b')}$ at the terminal cut is fixed. Terms of $C_X$ have label zero and those of $3^{h'}C_Y$ have label one.

In each part divide by one term and apply [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) to the ratios of the monomials in (11). Minimality gives nondegeneracy. A part of size two has just one possible ratio. Otherwise the group lies in a direct power of $\langle2,3\rangle$ of rank at most $2N$. Thus a bound for the number of ratio lists in one part is
$$
                    R(N)=2^{\,2(6N)^{3N}(2N+1)} .
$$
Here the coefficients stay outside the variables. In particular the bound is independent of their heights. There are at most $N^N R(N)^N$ choices for the partition and all ratio lists. This is a count of choices, with no requirement to compute the solutions of the unit equations.

A part containing both labels in an unfixed type specifies $h$ by the 3-adic valuation of a ratio. It also specifies $h'$. A part with two terms from the same endpoint and the same label specifies the difference of their exponents $p_{il}$ at that endpoint by the 2-adic valuation. The common $L$ at the terminal endpoint cancels. In a fixed type two terms at the same endpoint always give such a difference. These are precisely the refinements defined above.

### 4.2. An unfixed type always admits a refinement

Suppose the type is unfixed, each part has a single label, and each part contains at most one term from each endpoint. If the type has a term with label zero, consider that terminal term. The other terms in its part can only come from the initial cut or $C_X$. Their absolute sum is strictly smaller by (10). Consequently all terms of the type must have label one.

Now $a=0$, since a part consisting only of terms of $-C_X$ cannot vanish. Hence $b'>0$. Put $B_l=A_l3^{-h_0}$ and $z_i=3^{-h}g_i=\sum_l B_l2^{p_{il}}$, and define $z_{i'}$ using $h'$. Equation (8) becomes
$$
                       2^L z_{i'}=3^{b'}z_i+C_Y .
$$
The minimum $v$ of the $\nu_3(B_l)$ is negative, since $\nu_3(z_i)=-h<0$. In the part of a terminal term with valuation $v$ every initial term has valuation at least $v+b'>v$, and the event terms have valuation at least zero. The unique least valuation contradicts vanishing. This proves that a refinement is available at one endpoint.

### 4.3. A fixed type either shortens or gives a permutation

In a fixed type $h'=h$, so $a=b'\ge1$. If a part contains two initial terms or two terminal terms we can shorten the representation at that endpoint. Otherwise let $v=\min_l\nu_3(A_l)$. The unit property of $g_i$ gives $v\le0$. If $v<0$, the same least-valuation argument at a terminal term of valuation $v$ applies, since $a>0$ and every event term is integral. Hence $v=0$.

Each terminal term must be positive and its part must contain at least one event from row $Y$. Indeed all $Y$ contributions on the right of (8) are positive, while (10) bounds the absolute sum of all other possible contributions in the part strictly below the magnitude of the terminal term. Therefore all $A_l$ are positive. Each initial term is at most $g_i$, and
$$
       3^{\nu_3(A_l)}
          \le D A_l 2^{p_{il}}\le D g_i
          \le 2^{1-(\beta-\eta)M}3^{h+s}.
$$
In particular $\nu_3(A_l)+a<h$ for sufficiently large $M$.

A part containing an initial term and no terminal term is impossible. If it has terms of $-C_X$, these have distinct valuations between $0$ and $a-1$. All other terms have valuations at least $a$ since $h>a$. This would give a unique least valuation. Without $-C_X$ every term of this part is positive. Thus each initial term has a terminal partner. There are $r$ terms of each kind and at most one of each in every part. The pairing is a permutation. No event-only part can vanish, by the same least-valuation and sign argument.

Let $\pi$ be the permutation from initial labels to terminal labels. In the part from $l$ to $\pi(l)$, if there is no event of $X$, the initial term on the right of (8) has valuation $\nu_3(A_l)+a<h$, strictly lower than the $Y$ contributions. Hence $\nu_3(A_{\pi(l)})=\nu_3(A_l)+a$. It follows that **every cycle of $\pi$ contains a part with an event of $X$**. Each part already has an event of $Y$.

## 5. Keeping a positive fraction of the cuts

Here are explicit rules for the finite descent. At some stage suppose we have at least $dM$ cuts classified in at most $B$ types. Initially $d=\delta/64$ and we can take the ceiling of (7) for $B$. Discard types represented by fewer than $dM/(2B)$ cuts. At least $dM/2$ cuts remain.

Within each remaining type take transitions between consecutive occurrences of the type in the retained list. There are at least $dM/2-B$ transitions in total. In each type their intervals are disjoint except at endpoints, so their total number of odd inputs, counting multiplicities across types, is at most $2BM$. Take
$$
                     K=\lceil 16 B/d\rceil .
$$
For $M\ge8B/d$, at least $dM/4$ transitions have at most $K$ odd inputs. Apply §4 to them. If any gives the permutation of §4.3, the proof continues in §6. Its type already fixes the orientation and the value of $h$ on at least $dM/(2B)$ cuts.

Otherwise choose for each transition an endpoint with a refinement. Each cut is an endpoint of at most two of the chosen transitions. At least $dM/8$ distinct cuts receive refinements. Retain one refinement per such cut. A valid next pair of bounds is
$$
     d'=d/8,\qquad
     B'=B(K+1)^2(4N^2+4)N^N R(N)^N,\qquad N=2s+K .
$$
Indeed one specifies the old type, $a,b'$, the partition and the ratio lists from §4.1, the chosen endpoint and a choice of a pair to combine or of fixing the count difference. All new coefficients are determined by these data. No absolute exponent at an individual cut has to be listed.

At each refinement the integer $2r+\mathbf1_{\{\text{type unfixed}\}}$ strictly decreases. Initially it is at most $2s+1$ and it stays at least two. Thus at most $2s$ rounds of this procedure suffice, including the final choice of a permutation. This argument bounds the number of types without knowing the locations of any exceptional solutions. All thresholds for $M$ in §§2–4 can be imposed at once over these finitely many rounds. They are effective, consisting of inequalities with positive linear margins in $M$ and constants already bounded in a round. For example (10) follows by requiring $4M+\gamma K+1<L-\eta M$ and $\gamma K+1<w-\eta M$, using $L\ge20M$ and $w\ge\beta M$. The estimate $\nu_3(A_l)+a<h$ follows from $1+\gamma(s+K)<(\beta-\eta)M$.

## 6. The divisor from one cycle of the permutation

Use the transition furnished by §5. Write $Z_l=A_l2^{p_{il}}$ for its initial terms and $\Delta_l=p_{i'l}-p_{il}$. The part going from $l$ to $k'=\pi(l)$ gives exactly
$$
            2^{L+\Delta_{k'}}Z_{k'}
                       =3^a Z_l+3^h C_{Y,l}-C_{X,l}.            \tag{12}
$$
Here $C_{X,l},C_{Y,l}$ consist only of the terms assigned to this part, with their original exponents unchanged. The adjusted length $L+\Delta_{k'}$ differs from $L$ by at most $\theta M$. All event positions in (12) are at least $\beta M$ from the left end and at least $(\beta-\theta)M$ from the adjusted right end.

Choose one cycle of $\pi$ of length $r_0$ and a first label $l_0$ on that cycle. Compose (12) in its cyclic order. With
$$
            k=r_0a,\qquad
            \ell=\sum_{l\ \mathrm{on\ the\ cycle}} (L+\Delta_{\pi(l)})
$$
the result is
$$
                       (2^\ell-3^k)Z_{l_0}=3^hV-U .              \tag{13}
$$
Each term from the $j$th part, numbered from zero, has its binary position translated by the sum of the preceding adjusted lengths and its ternary exponent increased by $a(r_0-1-j)$. The row index originally equal to $r$ thus becomes $ja+r$ in (2). The positive margins on both sides of every adjusted interval preserve strict ordering and imply the endpoint margins in (2). Both sums are nonempty by §4.3. Equation (9) gives $\ell\ge19M$ and $\ell\le s(3(K+1)+1)M$, while $1\le k\le sK$. These inequalities give an effective $C$ by taking the maximum over the finitely many rounds. Similarly take the minimum of $d/(2B)$ for $c$.

For sufficiently large $M$, $2^\ell>3^k$, and $Z_{l_0}>0$. The common denominator $D\le2^{\eta M}$ clears $Z_{l_0}$. Equation (13) proves (3), completing the proof. $\square$

## 7. A boundary of the argument

For a permutation with a single label the common denominator disappears because $Z_{l_0}=g_i$ is an integer. All events then belong to the single part. Thus both index sets are complete and (13) gives exact divisibility. The same conclusion about the denominator holds for an individual term whenever it is integral, independently of the size of the permutation. For several terms the integrality of their sum alone does not justify discarding $D$.

The one-letter case of complete words includes $(2^\ell-3)\mid3^h-1$ when the two one-positions coincide. Conversely [Gap scales, (15)](gap-scales.md) shows that this divisibility implies a delay of at least $\ell j$ beyond the distance exponent with budget $h+j$, for every $j\ge1$. Thus the arithmetic part left by a general effective upper bound includes a multiplicative-order problem already for a single term.

## Sources and scope

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, [*Linear equations in variables which lie in a multiplicative group*](https://arxiv.org/abs/math/0409604), Annals of Mathematics **155** (2002), 807–836. We use the uniform count in Theorem 1.1 for minimal vanishing subsums, including the independence of the bound from the rational coefficients.
* [Gap bound](gap-bound.md), [Late meetings](late-meetings.md) and [Gap scales](gap-scales.md) give the normalization, repeated-difference constructions and the quantitative count of scales, respectively.

This is a paper proof pending independent review. Neither a conjectural height inequality nor an effective form of the Subspace Theorem is used. The conclusion is a necessary obstruction at a given budget. It does not assert a practical bound on the last exceptional budget or settle the Collatz conjecture.
