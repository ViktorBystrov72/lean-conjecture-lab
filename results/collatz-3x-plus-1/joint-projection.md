# Removing an odd modulus from the joint future of affine Collatz inputs

16 December 2026 · Research manuscript

Let $T(2x)=x,\ T(2x+1)=3x+2$, and let $u_t(x)$ count odd inputs in the first $t$ steps. For a fixed $b\ge1$ take the simultaneous labels
$$
 \mathscr L_t(X)=
   \left(\big(j_i+u_t(y_i),T^t y_i\big)\right)_{i=1}^b,\qquad
                   y_i=3^{j_i}X+c_i.
$$
The integer $X$ is sampled from an interval. Its digits are shared by all branches. The labels retain each actual endpoint as well as every count.

**Theorem.** Fix $0<\omega<1/2$. There are constants $\kappa>0,\ \xi>0$ depending only on $b,\omega$ such that for all sufficiently large $t$, if
$$
 \begin{gathered}
  0\le j_i\le t^{1-\omega},\quad j_i\in\mathbb Z,\quad
              c_i\in\mathbb Z,\\
  I\subset\mathbb R\ \text{an interval of length }H\ge2^{2t},
       \qquad Q\le e^{\kappa t}\ \text{a positive odd integer},
 \end{gathered}
$$
then uniformly over $I$, all such data and all residue classes $q\bmod Q$,
$$
 \boxed{\displaystyle
 d_{\rm TV}\!\left(\mathcal L(\mathscr L_t(X)\mid X\equiv q\bmod Q),
                     \mathcal L(\mathscr L_t(X))\right)
                        \ll_{b,\omega}t^{-\xi},}                \tag{1}
$$
where $X$ is uniform on $I\cap\mathbb Z$. The offsets $c_i$ have no size restriction. Negative initial values are allowed with the same shortcut rule. In particular the entire joint continuation from $t$ can be kept. The result also applies if $H\ge Q2^{(1+\epsilon)t}$ with fixed $\epsilon>0$, changing the size threshold and constants.

The one-branch result IC (34a) in [Integer clocks](integer-clocks.md) gives arbitrarily high power savings for a single input. [Prefix projection](prefix-projection.md) permits many additional tests of that one parity word. Here the additional inputs can depend on this word through affine maps, and the output includes their entire future as well. The proof uses the positive Fourier majorant and mixed projection MM §§1–2 of [Mixed moduli](mixed-moduli.md), the finite pair bounds of [Universal return law](shift-entrance.md), SE §§1–2, and elementary arguments. The method of MM follows the pair splitting of [Tao §7](https://doi.org/10.1017/fmp.2022.8) and later working papers as credited there. The argument below has no external review or formal verification.

The main issue is that the other branches can change under an individual flip of the reference parity word. We choose a logarithmic number of phase-sensitive flips in **chronological order**, while evaluating the Fourier phase from the reverse formula. A count restriction is imposed by a binomial estimate after the comparison, so it cannot select atypical surviving pairs. The second segment supplies an $L^2$ estimate at the scale of one exact count by truncation on a coarse ternary quotient.

## 1. Pair estimates and input words

In the proof replace the given $\omega$ by $\min(\omega,1/4)$, so that $1/2+\nu<1-\omega$ for the mesh parameter $\nu$ of §3.

For a binary word $w$ of length $a$ put $u=|w|$, and write
$$
      T^a y=3^u 2^{-a}y+Z(w)
$$
when $w$ is the initial parity word of $y$. The correction starts at zero and updates by $Z\mapsto(3^p Z+p)/2$ at parity $p$. Thus $0\le Z(w)\le(3/2)^a-1$. For fair input digits the parity words are uniform, because at each step the coefficient on the unused input digits is odd. Also
$$
                    \mathbb E\sqrt{Z(w)}\ll1                   \tag{2}
$$
by summing the geometric series with ratio $\vartheta=(1+\sqrt3)/(2\sqrt2)<1$. All parity statements apply also to two-adic inputs.

For two positions $Y,3^hY+d$ with initial counts $0,h$, $h\ge0$, $d\in\mathbb Z$ and $Y$ uniform in the required low digits, the probability of distinct labels after $n$ steps satisfies
$$
           \Pr(\text{distinct})\ll
                    \frac{h+\sqrt{\log(2+|d|)}}{\sqrt n}.        \tag{3}
$$
This is SE §§1–2, in particular (11) and the upper bound preceding (12) there and the trivial bound at shorter times. The common high part can be multiplied by any fixed odd integer and translated. At a common count and a triadic rational shift $\Delta=B/3^k$, $k\ge0,\ B\in\mathbb Z$, the corresponding bound is
$$
           \Pr(\text{distinct})\ll
                   \sqrt{(1+k+\log(2+|B|))/n}.                  \tag{4}
$$
Here equality of labels refers to two-adic positions. To check (4), stop at the $k$-th odd input of the shifted branch, immediately after its step. The mean duration $s_*$ is $2k$, so $\Pr(s_*> n/2)\le4k/n$. The expected absolute count gap at this stop is at most $\sqrt{2k}$ by the bounded-increment gap martingale and stopping first at bounded times. After the stop the residual affine offset is an ordinary integer. Indeed the denominator three has cleared, the remaining expression is dyadic, and it is a two-adic integer after cancellation of the common high part. Its ordinary logarithmic size is $O(1+s_*+\log(2+|B|))$ by the affine formula. Apply (3) conditionally at this stopping time on $s_*\le n/2$ and average using Cauchy–Schwarz. This proves (4), with $k=0$ covered by (3).

## 2. A Fourier factor retaining other counts

Let $a\asymp t$ be the length of a first piece, with a fixed positive proportionality constant that will be small. Choose a reference input $y$ with fair low digits. Other inputs in this section are $3^{h_i}y+d_i$, $h_i\in\mathbb Z,\ |h_i|\le t^{1-\omega}$, $d_i\in\mathbb Z_2$. An integer power of three with negative exponent uses the inverse in $\mathbb Z_2$. Write $w$ for the first $a$ reference letters and $A(w)$ for **any** complex function bounded by one of all the counts of the first $a$ steps of these branches, including the reference. These counts are functions of $w$ by the parity bijection.

Suppose $a/3\le u\le2a/3$. For characters $\chi$ of order $3^k M$, $(M,6)=1$, with
$$
              (k-u)_++\log M\le c_0 a,\qquad
                   M>1\ \text{or}\ k>u ,
$$
we claim, for sufficiently small fixed $c_0>0$,
$$
 \boxed{\displaystyle
    \left|\mathbb E\,{\bf1}_{|w|=u} A(w)\chi(Z(w))\right|
                           \ll_{b,\omega} t^{-1/2-\omega/3}.}     \tag{5}
$$
Odd-order characters on dyadic rationals use modular inversion of two. The bound is uniform in the offsets and the function of the counts. The initial proportionality constants for $a$ are allowed in the bound.

### 2.1. Finding switches without inspecting the later digits

On the slice $|w|=u$, parse the word after its initial zeros into $u$ strings $10^{g-1}$. In reverse order the $g$'s are geometric letters with mass $2^{-g}$ before fixing their sum. Explicitly, for each $l_0\ge0$ initial zeros the measure is $2^{-l_0}$ times this product measure restricted to $\sum g_i=a-l_0$. The correction is
$$
             Z(w)=\sum_{i=1}^u 3^{i-1}2^{-g_1-\cdots-g_i}.
$$
Pair letters from the end of the forward word, leaving its first one unpaired if $u$ is odd. A pair with sum three gives the two forward strings $101,110$. If the distance to the nearest integer of the phase difference for $\chi(Z(w))$, in turns, exceeds $1/32$, call this a useful pair. Its two choices have mean factor in modulus at most $\rho=\cos(\pi/32)<1$.

Fix $K=\lceil C_1\log t\rceil$ so that $\rho^K\le t^{-3}$. On the slice $|w|=u$, except for **unconditional** mass $O(t^{-3})$, at least $K$ useful pairs end by time $\lfloor3a/4\rfloor$, with their following one also visible by this time. Here times count the number of letters exposed. To verify this let $J=\lfloor u/2\rfloor$, skip the first $\lfloor J/2\rfloor$ pairs in reverse order and consider all complete pairs remaining. With an exponentially small exception their skipped total exceeds $a/4+1$, uniformly for $u\ge a/3$, by geometric concentration. After conditioning on the skipped letters, the phase has been transformed by multiplication by $3^{2\lfloor J/2\rfloor}$ and an inverse power of two. The remaining length in letters is $u'=u-2\lfloor J/2\rfloor\asymp a$, the new ternary exponent is $k'=(k-2\lfloor J/2\rfloor)_+$, and the conductor condition of MM (3) holds for $u'$ after reducing $c_0$. Indeed $(k'-u')_+\le(k-u)_+$ and $M>1$ or $k'>u'$. The **nonnegative product bound** proved in MM §§1.1–1.3, (6) and the induction following (11), gives expectation $O_D(t^{-D})$ for $\rho^{\#\mathrm{useful}}$ on these remaining pairs, for any fixed large $D$ after choosing $c_0$. Choose $D$ so that $\rho^{-K}t^{-D}\ll t^{-3}$. We may drop the condition on the total for this bound, then sum $2^{-l_0}$ over the possible initial zeros. The skipped length ensures that the next one is visible. This proves the assertion. Only central counts are needed in the application.

For a direct chronological implementation with the parameter $u$ fixed in advance, skip the initial zeros and the first one-block if $u$ is odd. Inspect pairs in forward order. At time $i$, the beginning of a potential pair, the number $e$ of ones before it is known. Whether the two blocks have length three and the next block starts immediately after is known after four bits, including that next one. If the two possible triples are exchanged, their corrections at the end of the triple differ by $2/8$ in absolute value. Their contributions to the final correction on the slice consequently differ by
$$
                  2^{i+1-a} 3^{u-e-2}
$$
up to sign. Thus usefulness is decided from the known prefix, $u$ and the character. The first $K$ useful pairs before the cutoff, or all if fewer, can be located sequentially without testing the final count. On the slice the set of locations is invariant under all the selected exchanges. The starts of subsequent pairs and their preceding counts do not change. The count restriction also remains unchanged, so the selected choices on the slice are jointly fair given the data invariant under these switches.


### 2.2. Effect of one selected switch

For a fixed selected index among the first $K$, extend the chronological rule to a free fair reference word, always using the parameter $u$ supplied in advance. If the selected triple begins at time $i$, exchanging its two choices and leaving all the other letters unchanged replaces the reference position at $i$ by its translate by $\pm2/9$. This follows by equating the two outputs of the three-step maps with numerators $9Y+7$ and $9Y+5$. The entire infinite suffix can be kept unchanged. The reference inputs before step zero then differ by $\pm 2^{i+1}3^{-e-2}$. Up to $i$, every other branch also keeps its first $i$ parities by divisibility by $2^i$. For branch $s$, with $e_s$ odd inputs by $i$, the change in position at $i$ is
$$
                    \pm2\,3^{h_s+e_s-e-2}.                      \tag{6}
$$
For free input words the event that any $|e_s-e|>t^{1-\omega}$ anywhere up to $a$ has probability $O_b(\exp(-c t^{1-2\omega}))$ by marginal maximal sign bounds. On the remaining histories the shifts (6) have triadic height $k+\log(2+|B|)\ll t^{1-\omega}$ in (4).

The selection of the specified triple at $i$ is determined by the first $i+4$ reference letters. Given the prefix through $i$, the position at $i$ of each other branch is uniform in the remaining binary digits by its odd unit multiplier. Fixing the following four reference letters costs at most a factor 16 in the free-input estimate (4). The sign in (6) can be fixed separately for either choice. Conditional on each such selection history with the height bound at $i$, the probability of distinct labels for that changed branch and its original version at $\lfloor7a/8\rfloor$ is $O(t^{-\omega/2})$ by (4), since at least a fixed multiple of $t$ steps are available. Sum over the disjoint histories for this selected index. The free-input probability that any count can still differ is $O_b(t^{-\omega/2})$. We have used the height bound only on the prefix at selection.

This failure event is determined by the first $\lfloor7a/8\rfloor$ reference letters. In particular the shift and the changed prefix can both be computed by that date. Imposing $|w|=u$ **afterwards** costs a further factor $O(t^{-1/2})$ in unconditional mass by the largest atom of the remaining fair binomial. On the slice, agreement of the labels at the earlier date implies agreement of the counts at $a$. Thus for each selected flip the mass of a change in $A$, on the slice, is $O_b(t^{-1/2-\omega/2})$.

Replace $A$ by its average on the orbits of the selected flips. Telescoping over the flips incurs $O_b(K t^{-1/2-\omega/2})$ in $L^1$ on the slice. In fact each preceding flip permutes the uniform words of the slice, and the selected set stays fixed. The same assertion holds when fewer than $K$ exist, using identity maps for missing flips. Once averaged, $A$ is constant on each orbit. The character average costs at most $\rho^K$ there when all $K$ were available, since the correction differences of the disjoint switches are additive and fixed on the orbit. The omitted mass is $O(t^{-3})$ by §2.1. This proves (5).

## 3. A truncated density of the longer segment

Fix
$$
       \theta=\omega/16,\qquad \nu=\omega/(512(b+1)).
$$
Let $d\asymp t$ be the length of the second segment, $w'$ a fair $d$-bit word, $v=|w'|$, and $P=3^v M_0$ with $M_0$ an odd integer satisfying $\log M_0\le c_2 d$ for sufficiently small $c_2>0$. For fixed $v$ with $|v-d/2|\le t^{1/2+\nu}$ form the density with respect to uniform counting measure
$$
       F_{v,P}(z)=P\Pr\{|w'|=v,\ Z(w')\equiv z\bmod P\}.
$$
There is a set $E_{v,P}$ of residues such that
$$
 \begin{split}
 \|F_{v,P}{\bf1}_{E_{v,P}}\|_1&\ll t^{-1/2-\theta/2}+t^{-3},\\
 \|F_{v,P}{\bf1}_{E_{v,P}^c}\|_\infty&\ll t^{-1/2+2\theta},\\
 \|F_{v,P}{\bf1}_{E_{v,P}^c}\|_2&\ll t^{-1/2+\theta}.
 \end{split}                                                     \tag{7}
$$
All norms use uniform probability on the quotient. A subcollection of the same words may use this same exceptional set.

Indeed put $z_*=\lfloor t^\theta\rfloor$. By MM (12), the $L^1$ difference between $F_{v,P}$ and its projection to modulus $3^{z_*}$ is $O(t^{-3})$. To see the normalization explicitly, sum the fixed-total comparison for $v$ reverse letters at totals $d-l_0$ with weights $2^{-l_0}$ for the initial zeros $l_0$. Take the power $D$ of MM (12) greater than $4/\theta$ and $c_2$ small enough for that estimate. On this coarse quotient the residue is determined by the first $z_*$ reverse geometric letters. More than a fixed multiple of $t$ letters remain, with maximum total probability $O(t^{-1/2})$ by the negative binomial formula and Stirling's estimate. The coarse density is therefore at most
$$
                 C t^{-1/2}\rho_{z_*},
$$
where $\rho_{z_*}$ is the unconditioned density of the correction $\beta_{z_*}$ on $\mathbb Z/3^{z_*}\mathbb Z$ in MM.

For $h=z_*$ restrict these geometric letters to total $s\le3h$ and correction $\beta_h\le h$. The omitted mass is $O(h^{-1/2})$, by exponential concentration and $\mathbb E\sqrt{\beta_h}\ll1$. For the latter, $\beta_h=\tfrac13\sum_{i\le h}3^i2^{-S_i}$ with independent geometric sums $S_i$, and $\sqrt3\,\mathbb E 2^{-g/2}=\sqrt3/(2\sqrt2-1)<1$. At a fixed total the integers $2^s\beta_h$ are distinct, by the parity bijection on fixed-count words. They lie in an interval of length $2^s h$. In any class modulo $3^h$ there are at most $1+2^s h/3^h$. To bound their density after multiplying by $3^h 2^{-s}$, also discard totals $s<\gamma h$, $\gamma=\log_2 3<2$, at exponentially small cost. Then the restricted density at each total is at most $h+1$ and the sum is $O(h^2)$. Thus $F_{v,P}$ is bounded above by $C t^{-1/2+2\theta}$ plus a nonnegative function of $L^1$ norm $O(t^{-1/2-\theta/2}+t^{-3})$. Discard the residues where $F_{v,P}$ exceeds twice this constant bound. Their $F_{v,P}$-mass is at most twice the last $L^1$ bound. The $L^2$ assertion follows using $\|F_{v,P}\|_1=\Pr(|w'|=v)\ll t^{-1/2}$. This proves (7).


## 4. Two approximations by counts on a common row

Take $L=\lfloor t/2\rfloor,\ a=\lfloor\epsilon_0 t\rfloor,\ d=L-a$ with $\epsilon_0>0$ fixed sufficiently small for §5. Take the mesh $s=\lfloor t^{1/2-\nu}\rfloor$. For both laws of $X$ in (1), the first $t$ bits are uniform up to total variation $O(2^tQ/H)$, by counting an odd progression. In all finite comparisons through $t$ this cost can be paid once. The row operations below are equivariant under adding multiples of $2^t$ to $X$ on the retained cases. We spell out the coefficient checks.

At time $a$ choose a branch $r$ of smallest count including initial counts, breaking ties by its index. Write $y=y_r$ for its initial value, $Y=T^a y$, $u=u_a(y)$, $A_*=j_r+u$. For each $i$ write
$$
   k_i=j_i+u_a(y_i)-A_*\ge0,\qquad
   k_i'=s\lfloor k_i/s\rfloor .
$$
Keep only outcomes with every $|u_a(y_i)-a/2|\le t^{1/2+\nu}$. The cost is $O_b(e^{-c t^{2\nu}})$ in the uniform residue law. For each $u,r$, the number of possible vectors $k'$ is $O_b(t^{2b\nu})$, since the original gap differs from $j_i-j_r$ by at most $2t^{1/2+\nu}$. The reference has $k'_r=0$.

To allow unrestricted input offsets, retain an integer translation for each branch. For fixed $r,u$ put
$$
    B_i(u)=\left\lfloor 3^u2^{-a}
              \big(3^{j_r-j_i}c_i-c_r\big)\right\rfloor .
$$
Here and in the next approximation we use ordinary real arithmetic, including for negative exponents. We have $B_r(u)=0$. Replace the true states at $a$ by
$$
          \big(A_*+k_i',\,3^{k_i'}(Y+B_i(u))\big).               \tag{8}
$$
With error probability $O_b(t^{-\nu})$, all labels at $t$ are unchanged. Indeed, writing $u_i=u_a(y_i)$ and $Z_i,Z_r$ for the first-segment corrections, the true position is $3^{k_i}(Y+B_i(u))+D_i$, where
$$
 \begin{split}
 D_i&=3^{u_i}2^{-a}c_i+Z_i
                    -3^{k_i}(3^u2^{-a}c_r+Z_r+B_i(u))\\
    &=3^{k_i}\left\{3^u2^{-a}(3^{j_r-j_i}c_i-c_r)\right\}
                  +Z_i-3^{k_i}Z_r .
 \end{split}
$$
Braces denote fractional part. This is an integer fixed by the low $a$ bits of $X$, since the common high part cancels. Its absolute value is at most $3^{k_i}(1+Z_r)+Z_i$. The retained counts give $k_i=O(t^{1-\omega})$ using $1/2+\nu<1-\omega$. Equation (2) discards corrections larger than $2^{t^{1-\omega}}$ at a cost exponentially small in a positive power of $t$. Thus $\log(2+|D_i|)\ll t^{1-\omega}$ on the remaining histories, independently of the size of $c_i$.

Given the first $a$ low bits, $Y+B_i(u)$ has an odd coefficient on the unused common bits. Apply (3) first at the same count for $D_i$, then at zero offset between $3^{k_i'}(Y+B_i(u))$ and $3^{k_i}(Y+B_i(u))$ at their displayed counts. The failure probability is at most
$$
             C(t^{-\omega/2}+(s+1)/\sqrt t)\ll t^{-\nu}.
$$
The tests are finite on the remaining $t-a$ low bits for every retained past. The choice of reference among the $b$ possible indices costs only a fixed factor.

Evolve (8) a further $d$ steps to $L$. Write $w'$ for the $d$ reference letters from $Y$, $v=|w'|,\ Z=T^dY$, and
$$
 \begin{split}
 v_i&=u_d\big(3^{k_i'}(Y+B_i(u))\big),\\
 h_i&=k_i'+v_i-v,\qquad h_i'=s\lfloor h_i/s\rfloor,\qquad
 W_i=Z+3^v2^{-d}B_i(u).
 \end{split}
$$
Keep $|v_i-d/2|\le t^{1/2+\nu}$ for every $i$, costing $O_b(e^{-c t^{2\nu}})$ under uniform low bits by conditioning at $a$. For each fixed $k'$ the new vector $h'$ has $O_b(t^{2b\nu})$ possibilities. The second auxiliary states are
$$
                  (A_*+v+h_i',\,\lfloor3^{h_i'}W_i\rfloor).
                                                                  \tag{9}
$$
Negative $h_i'$ and negative $W_i$ are allowed.

With a further error $O_b(t^{-\nu})$, evolution to $t$ from (9) gives the same labels as evolution from (8). Indeed the position at $L$ from (8) is $3^{h_i} W_i+Z'_i-3^{h_i}Z'_r$, with the two corrections computed on the second piece. As before, outside a negligible event their absolute values are at most $2^{t^{1-\omega}}$. We have $|h_i|+|h_i'|\ll t^{1-\omega}$. For every integer $h$ from $h_i'$ to $h_i$, including negative values, $A_*+v+h\ge0$ for large $t$ since $v\gg t$. Given the low $L$ bits of $X$, the translation in $W_i$ is fixed, so $\lfloor3^h W_i\rfloor$ is affine on the unused common bits with odd integer multiplier $3^{A_*+v+h}$. The actual displacement at $h_i$ from the corresponding floor is a fixed integer of logarithmic size $O(t^{1-\omega})$. The floor at $h_i$ equals $3^{h_i-h_i'}$ times the floor at $h_i'$ plus an integer in $[0,3^{h_i-h_i'})$ fixed by the same history. Apply (3) twice, with $t-L$ steps remaining. This proves the claim and shows that agreement in both comparisons is determined by the low $t$ bits of $X$.

The retained categories have a useful product structure. For a fixed reference $r$ the other initial inputs are $3^{j_i-j_r}y+c_i-3^{j_i-j_r}c_r$ in the two-adic interpretation. Selection of $r$, the first count window and the rounded $k'$ depend only on the counts of the first $a$ steps, hence give a weight $A(w)$ of the kind in (5). For fixed $r,u,k'$, all $B_i(u)$ are constant. Thus the second window and $h'$ are functions $B(w')$ of the second reference word alone, since $Y\bmod 2^d$ is determined by $w'$. Finally the tuple after $t$ from (9) is a deterministic function of $r,u,k',v,h'$ and the **single integer** $Z$. The translation in $W_i$ uses only $r,u,v$ and the given input parameters. Neither word is needed at this last stage.

## 5. Projection and total variation

For a fixed reference $r$, the input $y=3^{j_r}X+c_r$ runs over an interval $I_r=3^{j_r}I+c_r$ of length $H_r=3^{j_r}H$ in one class $b_0\bmod Q'$, where $Q'=3^{j_r}Q$ or $3^{j_r}$. We compare each of these laws for the retained auxiliary output to the same expression with $Q'=1$. In this last reference measure the other inputs before the first cut need only be two-adic. The categories in §4 remain defined by their low words. No comparison of their actual integer endpoints is used in this intermediate measure.

Choose $\epsilon_0$ sufficiently small, then $\kappa$ sufficiently small, so that for all the retained $u,v$,
$$
       \log(3^uQ')\le c_2 d,\qquad
       \log Q'\le c_3 a,\qquad
             P=3^{u+v}Q' .
$$
Here $c_2$ is as in (7) and $c_3$ is small enough in terms of $c_0$ in (5). This is possible since $j_r=o(t)$. Let $A(w)$ and $B(w')$ be the indicator weights for one fixed first and second category of §4. Use independent uniform words of their respective lengths, and the density
$$
 F_P(z)=P\,\mathbb E\left[
   {\bf1}_{|w|=u,\ |w'|=v} A(w)B(w')
   {\bf1}_{Z(w')+3^v 2^{-d}Z(w)\equiv z\bmod P}\right].
$$
The corresponding density on $3^{u+v}$ is its projection $F_{\rm old}$. In the following norm it is lifted to $P$. We will bound the sum of the $L^1$ differences $\|F_P-F_{\rm old}\|_1$ over the categories.

First restrict the second word to $Z(w')\bmod P\notin E_{v,P}$ from (7), for both measures. This cut depends only on $r,u,v,Q'$ and the second word, not on either rounded count vector. The total mass discarded per reference before taking the difference is at most
$$
   \sum_u\Pr(|w|=u)\sum_{|v-d/2|\le t^{1/2+\nu}}
                 O(t^{-1/2-\theta/2}+t^{-3})
                     \ll t^{\nu-\theta/2}.                       \tag{10}
$$
Indeed for each first word only one $k'$ can occur, and then for each second word at most one $h'$ can occur. The two measures on the quotient and its projection have equal total mass. The cost in the sum of norms is at most twice (10).

For the remaining densities take a character of $P$ not factoring through $3^{u+v}$. If its order is $3^k M$, $(M,6)=1$, then $M>1$ or $k>u+v$. The first-word multiplier uses the character composed with multiplication by $3^v2^{-d}$. Its order is $3^{(k-v)_+}M$, which satisfies the hypotheses of (5), since $M$ divides $Q'$ and $((k-v)_+-u)_+\le\log_3 Q'$. The two word weights factor. By Parseval, bounding the first-word Fourier factor by its supremum and using (7) on the second-word factor, we get for each retained category
$$
 \|F_P-F_{\rm old}\|_1
      \le\|F_P-F_{\rm old}\|_2
      \ll t^{-1/2-\omega/3}\,t^{-1/2+\theta}.                     \tag{11}
$$
Here the cut is understood on both sides, including in the projection. In particular there is no factor $Q'$. At most $O_b(t^{1+2\nu+4b\nu})$ choices of $u,v,k',h'$ occur. The sum of (11) is $O_b(t^{-\omega/3+\theta+(2+4b)\nu})$. Both this and (10) are $O_b(t^{-\nu})$ by our parameter choices.

It remains to justify that these density comparisons control the integer endpoints. For each fixed pair of words the final reference value $Z=T^L y$ is characterized by
$$
 \begin{split}
 Z&\equiv Z(w')+3^v2^{-d}Z(w)+3^{u+v}2^{-L}b_0\pmod{P},\\
 Z&\in J_{u,v}+Z(w')+3^v2^{-d}Z(w),\qquad
                  J_{u,v}=3^{u+v}2^{-L} I_r .
 \end{split}
$$
This follows by inverting the affine formula, using the parity bijection modulo $2^L$. We can replace the translated interval by $J_{u,v}$. Indeed for any counted word the inverse point $y$ changes its membership only within distance
$$
      \frac{2^L}{3^{u+v}}\,Z(ww')\le 2^L
$$
of an input endpoint, since $Z(ww')\le (3/2)^{u+v}-1$ by deleting all zero letters for an upper bound. Each integer in the given progression has a unique word and at most one pair of categories for this reference, including just outside $I_r$. The total error normalized by $H_r/Q'$ is $O((2^L+Q')/H_r)$. This same argument covers the full measure $Q'=1$. Replacing the exact input cardinality by $H_r/Q'$ costs $O(Q'/H_r)$.

On $J_{u,v}$, whose length is $H_r 3^{u+v}2^{-L}$, the normalized mass at $Z$ for this category is now
$$
       |J_{u,v}|^{-1} F_P(Z-3^{u+v}2^{-L}b_0).
$$
For the unrestricted comparison law it is $|J_{u,v}|^{-1}F_{\rm old}(Z)$. The translation vanishes on projection modulo $3^{u+v}$. Covering $J_{u,v}$ by periods of $P$ with less than one period of excess bounds the sum of absolute differences by
$$
        (1+2^L Q'/H_r)\,\|F_P-F_{\rm old}\|_1 .
$$
Indeed $|J_{u,v}|/P=H_r/(2^L Q')$. Sum over categories and use (10), (11). The output from (9) is a common function of these data, so it cannot increase total variation. Both actual input laws are compared to the same unrestricted expression, separately for each reference, and summing over the fixed $b$ reference indices costs a constant. Finally restore the two comparisons of §4 and their omitted exceptional histories. This proves (1), for example with $\xi=\min(\omega,1/4)/(512(b+1))$. $\square$

### 5.1. A prescribed later label on one branch

We record the extension of [Translation law](terminal-shift-law.md), TSL (12), to any fixed number of branches and nonzero initial exponents. Only the scalar estimate TSL (11) is used in addition to the proof above. Write
$$
                    R_{k,d}=2^k3^{-d}.
$$
There are sufficiently small absolute constants $c_0,c_1>0$ such that under the hypotheses of (1), for $t\le c_0 k,\ |d-k/2|\le c_1 k$, one has
$$
 \boxed{\displaystyle
 \left|\mathbb E(F\mid X\equiv q\bmod Q)-\mathbb E F\right|
        \ll_{a,b,\omega}
       \frac{R_{k,d}}{3^{j_1}H\sqrt k}\,t^{-\xi}.}                \tag{12}
$$
Here $a\ge1$ is fixed and $F$ is any test of $\mathscr L_t$, of modulus at most one, vanishing unless $u_k(y_1)=d,\ T^k y_1=a$. The clock $d$ counts the new odd steps only. The required total including the initial exponent is $d+j_1$. Extend tests by zero on auxiliary states without this continuation. The factor preceding $t^{-\xi}$ is $O(k^{-1/2})$ on intervals with $H\asymp3^{-j_1}R_{k,d}$.

For clarity, TSL (11) gives, for a sufficiently small linear tolerance about $d=k/2$, any odd $P\le e^{c_2' k}$ with $c_2'>0$ sufficiently small and any class $b_0$,
$$
 \#\{y\equiv b_0\bmod P:u_k(y)=d,\ T^k y=a\}
                             \ll_a R_{k,d}/(P\sqrt k).           \tag{13}
$$
This is a scalar consequence of IC and does not depend on (12) here. For $P=1$ remove the initial even run $i\le\sqrt k$. The proof of IC (22) applies at $s=k-i$ since $s=O(d)$ and $s-\gamma d\ge(1/4+c_3')d$ for some $c_3'>0$. In IC §6.1 the small prefix totals cost exponentially little by the first $\lfloor d/4\rfloor$ parities. For the other prefixes IC (21) and the largest remaining negative-binomial atom give $O_a(d^{-1/2})$ in the density at total $s$, by IC (17), (22). Sum with weights $2^{-i}$, using IC (17) alone for $i>\sqrt k$. Apply IC (32) for the other moduli. Nonpositive integers cannot reach $a$.

To prove (12), let $Q_0$ be $Q$ or 1. Conditional on a low $t$-bit history the remaining integer runs over a class of step $Q_0$, with $H/(2^tQ_0)+O(1)$ choices. The original first branch and either retained auxiliary version have total count $C$ at time $t$ and position affine in the unused integer with multiplier $3^C$. The coefficient check in §4 applies even to negative $h'_1$. On the retained histories $0\le C-j_1\le 2t$ for large $t$, since the mesh changes the total by $o(t)$ after a segment with a positive linear count. This also holds for the actual branch without any retention. At this date (13) bounds the number of successful positions by
$$
 C_a\,\frac{R_{k-t,d+j_1-C}}{3^C Q_0\sqrt k}
       = C_a\,\frac{R_{k,d}3^{-j_1}2^{-t}}{Q_0\sqrt k}.
$$
All tolerances and modulus bounds in (13) hold by choosing $c_0,c_1$ small. In particular each exceptional history in the comparisons of §4 gains the claimed factor after division by the number of choices. The disagreement is determined by the low bits alone, and a discarded side contributes zero.

In the density comparison of §5 fix a category with reference $r$. Its modulus and interval length are
$$
  P=3^{j_r+u+v}Q_0,\qquad H'=H3^{j_r+u+v}2^{-L}.
$$
Increasing $Z$ by $P$ increases the first position of (9) by $3^C Q_0$, now with $C=j_r+u+v+h'_1$. This is an integer even for $h'_1<0$. On any one class modulo $P$, (13) therefore permits at most
$$
 C_a\frac{R_{k-L,d+j_1-C}}{3^C Q_0\sqrt k}
      = C_a\,\frac{H'}{P}\,\frac{R_{k,d}}{3^{j_1}H\sqrt k}
$$
values of $Z$. Apply this to the absolute density differences in (11) as well as to the removed nonnegative densities and their projections from (10). The phase translation is fixed on each class. Summing and dividing by $H'$ gives the same additional factor. Finally the boundary and normalization errors $O((2^t Q+2^t)/H)$ are negligible on the scale in (12), since $R_{k,d}$ is exponential in $k$ and $j_1=o(t)$. This proves (12). $\square$

## 6. Limits of the assertion

The comparison leaves the current positions and counts intact in law at time $t$, up to a power-saving total variation error. It need not retain each intermediate count. In particular the arbitrary test of the counts in (5) is used on a specified earlier segment. Applying (1) to a predicate on the whole past would require additional work. The size condition on the exponents $j_i$ enters both the local switches and the two row comparisons. The translations $B_i(u)$ in §4, suggested by the author of [Arithmetic restrictions on translations](terminal-translations.md), remove the size condition on the offsets from the earlier version. For $b>1$ the proof gives a fixed power of saving. No assertion about all individual trajectories is made.
