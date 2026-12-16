# Positive survival constants and forced mergers for finite families of Collatz inputs

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, let $u_n$ count odd inputs before date $n$, and let $X$ have independent fair binary digits. Fix $b\ge2$ integer shifts $d_i$. Write $C_i(n)=u_n(X+d_i)$ and let $\mathcal D_n$ be the event that the $b$ labels $(C_i(n),T^n(X+d_i))$ are all distinct. This event and all count-gap tests through $n$ are determined by the low $n$ bits of $X$. Put
$$
  \Delta_n=\min_{i<j}|C_i(n)-C_j(n)|,\qquad \beta=b(b-1)/4,
  \qquad H=\lim_{n\to\infty}\mathbb E\prod_{i<j}|C_i(n)-C_j(n)|.
$$
The limit exists by [The limiting kernel](list-kernel.md), LK (2), since a repeated label makes the product zero.

**Theorem 1.** There is a threshold $D_b<\infty$ depending only on $b$. The following conditions are equivalent.

1. $H>0$.
2. For arbitrarily large $D$ some finite binary cylinder attains $\Delta_n\ge D$ at some date $n$.
3. Some finite binary cylinder attains $\Delta_n\ge D_b$ at some date $n$.

In this case $\Pr(\mathcal D_n)\sim\mathcal K_b(1)H n^{-\beta}$ in LK notation. Otherwise
$$
                      \Pr(\mathcal D_n)\le C e^{-c_b n} .         \tag{1}
$$
Here $C$ may depend on the translates. Thus there is no intermediate decay rate for fixed shifts. The threshold is existential in this proof.

**Theorem 2.** The constant is positive for every three distinct integer shifts, for every four ordered shifts $d_1<d_2<d_3<d_4$ with $d_3=d_2+1$, and for five consecutive shifts. It vanishes for six or more consecutive shifts. There are arbitrarily large runs of five consecutive positive integers all reaching 1 with pairwise distinct first clocks. Length six is impossible above a fixed threshold. An aligned block of eight also has sharp maximum five distinct first clocks.

The finite arguments use [Pair activity](shift-collisions.md), CL, [Sharp orders](list-refinement.md), LR, [Fixed lists](list-error.md), LE, and [Universal return law](shift-entrance.md), SE (13). For actual first visits we use [Averaging the first minimum](fan-mixing.md), FM (19)–(21). The obstruction for six is proved elementarily in [Six consecutive inputs](six-neighbours.md). These are paper arguments without external review or formal verification. No assumption of convergence for all positive trajectories is made.

## 1. Predictable covariances with unrestricted initial counts

After a fixed history, let the counts be $a_i\ge0$ and the positions $3^{a_i}X+c_i$, for integers $c_i$ and a fresh common $X$. Use local times, so $C_i(t)=a_i+u_t(3^{a_i}X+c_i)$. The next signs have the representation
$$
          \xi_{i,t}=2(C_i(t+1)-C_i(t))-1=s_{i,t}\varepsilon_t
$$
where $s_{i,t}=\pm1$ are known before step $t$, and $\varepsilon_t$ is the next fair sign. This follows from the odd multiplier on the unused high bits at each branch. For a pair write $J_t=C_j(t)-C_i(t)$ signed and $A_t={\bf1}_{s_{i,t}\ne s_{j,t}}$. For a horizon $m$ let $Q=2^{\lceil3\log_2 m\rceil}$.

**Lemma 1.** Uniformly in the initial states, with probability $1-o_b(1)$ as $m\to\infty$, for every pair and every $u\le m$,
$$
 \begin{split}
    \left|\sum_{t<u,\ Q\nmid J_t}s_{i,t}s_{j,t}\right|&=o(m),\\
                  \sum_{t<u}s_{i,t}s_{j,t}&\ge-o(m).
 \end{split}                                                      \tag{2}
$$
The bounds called $o(m)$ are deterministic and uniform. No upper bound is imposed on $|a_i-a_j|$.

**Proof.** In the proof of CL (1) replace the exceptional level zero by $Q\mathbb Z$. We give the details. Take $\lambda=1/2,\ \delta=1/32,\ l=\lfloor\log_2(m)/12\rfloor,\ q=2^{3l+1}$, so that $q\mid Q$. At any $j\notin Q\mathbb Z$,
$v_2(3^j-1)\le2+v_2(j)\le2+\log_2 Q$, including negative $j$ with the two-adic convention. Hence all holding intervals outside $Q\mathbb Z$ have the geometric upper tail of CL (12) beyond $O(\log m)$ steps.

At the active steps the signed gap follows a simple symmetric walk, extendible by unused signs. Use the periodic majorant
$$
              C\log m\,\big(b_0(j)+{\bf1}_{q\mid j}\big)
$$
with the one-letter bound $b_0(j)$ of CL (11), whose period mean is $O((l+1)2^{-l/2})$. The periodic Poisson equation and bounded-difference estimate CL (13) work from every initial integer. Consequently as in CL (14), outside probability $O(\exp(-c\sqrt m))$,
$$
  \sum_{t<m,\ Q\nmid J_t} b_0(J_t)
   +(\log m)\#\{t<m:Q\mid J_t,\ A_t=1\}\ll m^{1-\delta}.         \tag{3}
$$
Indeed only the bounded-cap holding intervals outside $Q\mathbb Z$ enter the first term. Every active step on $Q\mathbb Z$ consumes a visit to $q\mathbb Z$ of the simple walk. Long waits on the excluded set make no contribution.

The conditional prediction of the sign product $3l$ steps ahead is at most $b_0(J_t)$ in absolute value by CL §§1–2 at all integer gaps. Split the centered delayed tests with predictable weights ${\bf1}_{Q\nmid J_t}$ into progressions modulo $3l+1$, as in CL §4. Their maximal partial sum is $O(m^{1-\delta})$ with probability $1-o(1)$ by the same maximal inequality. Moving the weight from $t$ to $t+3l$ costs at most $3l$ times the number of changes of membership in $Q\mathbb Z$, plus $O(l)$ boundary terms. Each exit is an active step counted in (3), and entrances exceed exits by at most one. This proves the first bound with $O(m^{1-\delta})$. On the excluded dates only active steps can contribute negatively, proving the second by (3). A finite union handles all pairs. $\square$

## 2. Increasing every gap

**Lemma 2.** For all sufficiently large $D$ depending only on $b$, from any state with every count gap at least $D$, there is probability at least $c_b>0$ of having every gap at least $2D$ after $m=\lfloor\theta D^2\rfloor$ steps, with no count tie in the meantime. Here $\theta>0$ is a sufficiently small fixed constant depending only on $b$. The event can also require
$$
                   |C_i(m)-a_i-m/2|\le C_bD                     \tag{4}
$$
for all $i$.

**Proof.** With $Q$ from Lemma 1, order the initial counts on the circle modulo $Q$. Cut inside the largest circular gap, of length at least $Q/b$. Take ordered integer representatives on the resulting interval, keeping multiplicities. Group adjacent representatives whenever separated by less than $D/(4b)$, taking connected components. Each group has diameter at most $D/4$. Members of the same group must therefore have actual gaps at least $Q-D/4$, since their actual gaps are at least $D$. Number the groups from left to right, starting at one.

Set $v_g=8(2b)^g$ for group $g$, $w_i=v_{g(i)}$ for member $i$. Change the conditional mean of $\varepsilon_t$ from zero to
$$
                 \mu_t=\frac{2D}{m}\sum_i w_i s_{i,t}.
$$
For large $D$, $|\mu_t|\le C_bD/m<1$. The likelihood ratio on the $m$ new bits relative to the fair law is $\prod_{t<m}(1+\mu_t\varepsilon_t)$. Its second moment is at most $(1+C_b^2D^2/m^2)^m\le\exp(C_b'/\theta)$ by successive conditioning. By Cauchy–Schwarz, for fixed $\theta$ every event from Lemma 1 of probability $1-o(1)$ retains probability $1-o(1)$. Conversely an event of probability at least $1/2$ under the new law has fair probability at least $\frac14\exp(-C'_b/\theta)$.

In the new law the centered count $C_i(u)-a_i-u/2$ is the sum of a martingale with increments bounded by one and the drift
$$
                B_i(u)=\frac{D}{m}
                  \sum_j w_j\sum_{t<u}s_{i,t}s_{j,t}.
$$
By the maximal second-moment inequality and a union bound, for small enough $\theta$ with probability at least $3/4$ every martingale stays within $D/(32b)$ through $m$. Intersect this event with (2). Up to and including the first meeting modulo $Q$ of members of different initial groups, for $i$ in group $g$,
$$
             v_g D u/m-o_b(D)\le B_i(u)
                      \le b v_g D u/m+o_b(D).                    \tag{5}
$$
For different groups no date $t<u$ in the sum has $Q\mid J_t$, so the first bound of (2) applies. Within a group use the second bound of (2) from below, retaining the diagonal term $u$, and the trivial upper bound $u$. All the weights are positive.

Lift the moving residues by adding the actual count increments to their initial representatives, and subtract $u/2$ from all lifts. Their movements at the putative first contact are $O_b(D)$ by (5), much smaller than the gap at the cut. A contact across the cut is impossible. For ordered groups $g<g'$, the right member has moved relative to the left by at least
$$
        (v_{g'}-b v_g)D u/m-D/(16b)-o_b(D).
$$
This exceeds $-D/(4b)$ throughout. Hence their initial separation cannot vanish, ruling out any such contact. At time $m$ the relative movement exceeds $2D$. The distances on the other side of the circle are still at least $Q/b-O_b(D)$, and actual gaps within a group are at least $Q-D/4-m$. Thus every actual gap is at least $2D$ at the end and none vanished en route. Bound (4) follows as well. The probability comparison above finishes the proof. $\square$


## 3. Proof of the dichotomy

If $H>0$, then by LK (2), on survival the ordered counts centered at $n/2$ and scaled by $\sqrt n$ converge in law to a probability density in the strict chamber. A fixed box well inside this chamber has positive limiting probability. This proves the second condition and hence the third.

Take $D_b$ large enough in Lemma 2. From the cylinder at date $n_0$ of the third condition, apply the lemma a finite number $k$ of times with $D=D_b,2D_b,\ldots,2^{k-1}D_b$. Each step has positive conditional probability. At the final date $m$ the minimum gap is at least $2^kD_b$ and
$$
      m=n_0+\sum_{i<k}\lfloor\theta4^iD_b^2\rfloor,\qquad
      \max_i|C_i(m)-m/2|\le n_0+C_b2^kD_b .
$$
For all sufficiently large $k$, the sorted counts centered and divided by $\sqrt m$ therefore lie in a fixed compact subset of the strict chamber. Select one such history of positive probability. The strict-order version of LK (1) applies without offset restrictions. Its leading coefficient at test 1 is bounded below by a positive constant on the compact set by the Vandermonde factor. Choose $k$ sufficiently large for the $m^{-1/32}$ error to be smaller than half this lower bound in the limit as the final horizon tends to infinity. It follows that $\liminf_{n\to\infty}n^\beta\Pr(\mathcal D_n)>0$, including the fixed positive cost of the selected cylinder. LK (2) now gives $H>0$.

### 3.1. If a large gap is impossible

For each pair put
$$
             Z^{ij}=|Y_{\rm lo}-3^{-|C_i-C_j|}Y_{\rm hi}|,
       \qquad V=\sum_{i<j}\sqrt{Z^{ij}} ,
$$
where $Y_{\rm lo}$ and $Y_{\rm hi}$ are the positions at the lower and higher count respectively, with either choice at a tie. The common high part cancels so these values are fixed by the history. LE (9) implies, with local times from that history,
$$
     \mathbb E(V_m\mid\text{initial state})\le\vartheta^m V_0+B_b,
                       \qquad 0<\vartheta<1                     \tag{6}
$$
for absolute $\vartheta$ and fixed $B_b$.

For every fixed $R$, uniformly over initial states with $V_0\le R$,
$$
                   \Pr(\mathcal D_m,\ \Delta_m<D_b)=o(1)
                      \qquad(m\to\infty).                       \tag{7}
$$
Indeed any pair with initial gap larger than $m+D_b$ is harmless. For each other pair take $l=m-\lceil m^{3/4}\rceil$. Before its first count tie the signed gap at active moves is a free simple walk. CL (1) through $m$ with $\lambda=1/2,\delta=1/32$ controls its number of moves simultaneously. As in LK §1.1 the probability of avoiding a tie through $l$ and having gap at most $2m^{7/16}$ there is $o(1)$. On the good event the walk must visit this interval in a deterministic window of $O(m^{1-\delta})$ moves around $l/2$. Its largest atom at the start of the window is $O(m^{-1/2})$, while the independent maximum displacement through the window has expectation $O(m^{(1-\delta)/2})$. From a larger gap there, reaching a gap below $D_b$ by $m$ requires an atypical centered displacement on the remaining $\lceil m^{3/4}\rceil$ steps, of probability $o(1)$ by the sign inequality.

At a first tie through $l$, with error $O_b((1+R)m2^{-m^{1/4}/2})$ by (6) and a union bound, the two positions differ by an integer of size at most $2^{m^{1/4}}$. Use SE (13) at the tie with this current bound, paying $O(m^{-1/4})$ for survival through $m$. This includes a tie at date zero. Taking the finite union over pairs proves (7).

Now suppose the third condition in Theorem 1 fails. On every history reachable from the original translates, $\Delta<D_b$ always. Choose $\eta>0$ with $\eta B_b\le1/8$, then $R$ with $\eta R\ge4$, and finally a fixed $m$ such that $\vartheta^m\le1/8$ and (7) is at most $1/4$. Then
$$
      \mathbb E[{\bf1}_{\mathcal D_m}(1+\eta V_m)
                  \mid\text{initial state}]
                            \le\tfrac12(1+\eta V_0) .             \tag{8}
$$
For $V_0\le R$ use $1/4+\eta V_0/8+1/8$ on the left by (6), (7). For $V_0>R$ use $1+\eta V_0/8+1/8$. Both suffice. A merged pair stays merged, so iteration of (8) over blocks and monotonicity of the survival event prove (1) with $c_b=(\log2)/m$, adjusting the constant for a final partial block. This proves Theorem 1. $\square$

## 4. Constructing separated counts

An ordinary integer, possibly negative, will be used only through a finite number of its low digits. A rational with odd denominator may likewise be used via its unique residue modulo a sufficiently large power of two. Thus all constructions below specify finite cylinders of positive probability for positive starts.

For any pair with current gap at least one, one can increase the gap to at least $D$ in $O(D)$ steps by extending the common low word. At a positive gap $j$ write the ordered positions $Y,3^jY+c$. If $c$ is odd the next step can increase the gap. If $c$ is even the two possible offsets after a common parity are $c/2$ and $(3c+1-3^j)/2$. The valuation capped at $v_2(3^j-1)$ can be decreased by one at each such step until activity. This includes $c=0$. Hence the time to increase the gap by one is at most $1+v_2(3^j-1)$. Their sum up to $D$ is $O(D)$, since the valuations are 1 at odd $j$, $2+v_2(j)$ at even $j$, and $\sum_{j\le D}v_2(j)\le D$. Every other gap can shrink by at most one per step.

### 4.1. Any three shifts

Let $d_1<d_2<d_3$. Start with $X=-d_2$. The positions are a negative integer, zero and a positive integer. The two outside signs are preserved indefinitely. Both outside counts tend to infinity, since an integer with eventually only even inputs reaches zero and no nonzero integer maps to zero. The outside counts differ at arbitrarily late dates. Otherwise their parities would eventually agree forever, forcing the positions at the onset of agreement to coincide by the parity bijection modulo $2^l$ for every $l$, contrary to their signs.

For a prescribed large $D$ choose one such date when both counts exceed $D$ plus the uniform time bound just proved. Stop following $X=-d_2$ and increase their gap to at least $D$. Both gaps from the middle count remain at least $D$.

### 4.2. Four shifts with neighboring middle entries

Use $X=-d_3$. The positions are $y,-1,0,z$ with $y\le-2$ and $z\ge1$. The two middle counts at date $l$ are $l,0$. Both outside counts tend to infinity, and $z$ has infinitely many even steps, since a tail of only odd steps forces the current position to be $-1$ by the identity $T(x)+1=3(x+1)/2$. If $y$ never reaches $-1$ then it too has infinitely many even steps. In that case apply §4.1 to separate the two outside branches after all their gaps from the middle two are sufficiently large.

If $y$ reaches $-1$ then its eventual gap to the second count is the positive number of prior even steps. It cannot be zero, since only $-1$ itself can reach $-1$ by a string of odd steps. Every other gap tends to infinity, including that from the first count to that of $z$. Increase the one possibly small gap after the others are sufficiently large.

### 4.3. Five consecutive starts

Take a large even $L$, $h=2^L$, $m=2h$, and use the digits of
$$
                        X=-2+2^m W,\qquad W=-1 .
$$
For the first $m$ steps the representatives $-2,-1,0,1,2$ have the final counts and positions
$$
 \begin{array}{c|ccccc}
 \text{representative}&-2&-1&0&1&2\\ \hline
 \text{count}&m-1&m&0&h&h\\
 \text{position}&-1&-1&0&1&2 .
 \end{array}
$$
For $X+i$ the positions acquire the extra terms $3^{\text{count}}W$. As $3^h\equiv1\bmod2^L$, the next $L$ words are those of
$$
                   -4/3,\quad-2,\quad-1,\quad0,\quad1 .
$$
Here $-4/3\mapsto-2/3\mapsto-1/3\mapsto0$. The five counts at $m+L$ are thus
$$
                     2h,\quad2h+L-1,\quad L,\quad h,\quad h+L/2 .
$$
Their minimum pairwise distance tends to infinity. In contrast, (1)–(5) of [Six consecutive inputs](six-neighbours.md) force either a merger or a gap of one among six until merger, for every continuation after date three. Thus $\Delta_n$ stays bounded on all such histories.


### 4.4. Five representatives in an aligned block of eight

Take indices $0,1,3,4,7$ in the block $8P+[0,8)$. Their labels at date three, now ordered as $0,4,7,1,3$, are
$$
 \begin{array}{c|ccccc}
 i&0&4&7&1&3\\ \hline
 u_3&0&1&3&2&2\\
 T^3&P&3P+2&27P+26&9P+2&9P+4 .
 \end{array}                                                     \tag{9}
$$
Fix a large even $L$, take $l=2^{L+8}$, $h=3l$, and put
$$
           P=-1+2^h(1+2^8U),\qquad U=-3^{-h-5}.
$$
For the next $h$ steps the positions in (9) are congruent initially to $-1,-1,-1,-7,-5$ modulo $2^h$. The last two follow the phase shifts of the cycle $-5,-7,-10$ with two odd inputs every three steps. At date $3+h$ the counts are
$$
                 h,\quad h+1,\quad h+3,\quad 2l+2,\quad 2l+2 .
$$
The positions there are the five above plus, respectively, $3^{\text{count}}(1+2^8 U)$. Since $3^l\equiv1\bmod2^{L+8}$, modulo $2^{L+8}$ these positions equal
$$
        0,\quad2,\quad26,\quad2,\quad4
$$
plus their respective terms $2^8 3^{\text{count}}U$. The next eight steps on the five displayed integers produce positions $0,2,1,2,1$ and additional counts $0,4,2,4,3$. For the only longer check here the path is
$$
            26\mapsto13\mapsto20\mapsto10\mapsto5
                       \mapsto8\mapsto4\mapsto2\mapsto1 .
$$
Thus at date $3+h+8$ the counts are
$$
                  h,\quad h+5,\quad h+5,\quad 2l+6,\quad 2l+5,
$$
and the positions modulo $2^L$ are $0,2,1,2,1$ plus $3^{\text{new count}}U$, respectively. In particular they are congruent to
$$
                     -1/243,\quad1,\quad0,\quad-1,\quad0 .
$$
The first representative reaches 1 at date 14 with five odd inputs. Its path is
$$
 -1/243\mapsto40/81\mapsto20/81\mapsto10/81\mapsto5/81
 \mapsto16/27\mapsto8/27\mapsto4/27\mapsto2/27\mapsto1/27
 \mapsto5/9\mapsto4/3\mapsto2/3\mapsto1/3\mapsto1 .
$$
At the end of the next $L$ steps the first two counts are $h+5+(L-14)/2$ and $h+5+L/2$. Their distance is seven. All other gaps tend to infinity, since the third count is $h+5$ and the last two are $2l+6+L,\ 2l+5$. Apply the increasing-gap procedure at the start of §4 to the first pair, taking $L$ sufficiently large relative to the prescribed gap. This completes the construction with the alignment $8\mid x$.

## 5. Consequences

For all $b\le5$, use the singleton partition $\mathcal P$ of $b$ consecutive shifts in FM (19), (20). The probability for a uniform $x\in[2^N,2^{N+1})$ that they all reach 1 and have pairwise distinct first clocks is
$$
 \big(p^b\sigma^{\beta_b}\mathcal K_b(1)H+o(1)\big)N^{-\beta_b},
       \qquad \sigma=1-\tfrac12\log_2 3,\qquad p=\pi(1)>0 .        \tag{10}
$$
The same holds for any four shifts from §4.2 and any three distinct shifts. For pairs use SE §2.1 for positivity, and for one shift use the scalar density alone with the empty products equal to one. A fixed strictly ordered normalized window of positive volume in FM (19) also gives a positive lower bound of the same order for simultaneous separation by $c_b\sqrt N$ in all three clocks, for some $c_b>0$. By the six-input obstruction this cannot extend to six consecutive starts even with a single additional symbol for nonarrival. In particular there exist arbitrarily large five-term runs in which **all** first arrivals occur and every clock separates all five starts.

The same positivity conclusion holds for the five representatives of §4.4 conditional on the alignment. Indeed a fixed low-bit cylinder can be retained throughout the proof. In LK (2), start the dyadic argument after its fixed length, multiplying expectations by the cylinder indicator or conditioning on it. All moment and exceptional bounds cost at most the reciprocal of its fixed probability, and the continuation uses fresh bits. The strict lower bound in §3 applies inside the cylinder actually constructed. IF §4.2 reveals these bits by its cut $q$, so IF (11) and FM (19) hold with the corresponding finite-label limiting constant. The constant in (10) is taken on the five representative indices. The aligned upper bound of five in [Six consecutive inputs](six-neighbours.md), §3, proves sharpness. On aligned blocks of four the analogous maximum is three, by (3) there and the aligned-cylinder construction in LE §5, taking the three representatives in that construction.

In the notation of LE this also permits $r_3=r_4=3$ in the order estimates for lists of three and four guesses. The same choice is possible for the thresholds $r'_4,r'_5$ for whole blocks. For the list lower bound at a bounded number $r\ge3$ of hidden bits, use one aligned eight-block inside the completions, fixing enough low prefix bits to realize the construction inside it. For example take the fixed low residue of $8P$ constructed above modulo $2^r$ as its offset in the larger block, extending the prescribed word as necessary. The alignment prevents a carry out of the block. Five different successful labels require missing at least one completion in any list of four, thus a conditional cost at least $2^{-r}$ in the full measure of that block. For three guesses use a four-element subtuple with the same separated counts, choosing the initial separation above both thresholds. For ordinary whole blocks one can restrict to the fixed cylinder placing the representatives in the first eight positions. The costs for bounded $r$ are fixed factors. For all larger $r$ use LR (1). Conversely, from three guesses on, two hidden bits suffice for zero error for inputs above the fixed threshold, by the aligned four-block upper bound. These are information bounds allowing unrestricted computation.
