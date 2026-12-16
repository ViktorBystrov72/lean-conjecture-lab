# A finite search by valley count with a compact Farey cutoff

Write $T(2x)=x$ and $T(2x+1)=3x+2$. A **valley** is an even-to-odd edge of a path of this shortcut map. On a positive closed walk this counts each local minimum once per visit. We count the edge to the endpoint and allow a repeated traversal of a shorter period. A walk is nontrivial if it has positive length and avoids 1.

The input to the search is an integer $k\ge0$. It returns a minimum greater than 1 of a nontrivial closed walk with at most $k$ valleys, or reports that there is no such walk. This gives a decision procedure for a bounded number of valleys. Finiteness for a given number of local minima has long been known. See [Simons and de Weger](https://doi.org/10.4064/aa117-1-3) and [Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf), together with the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).

The results here give a common implementation for two different period bounds, a short calculation of an essentially optimal cutoff from the positive logarithmic gap, and a bound on the number of individual probes. The [Lean guide](sparse-valley-roots.md) lists the entry points.

* Write $P$ for the exclusive period bound and $Z$ for the exclusive bound on the minimum. Set $h=H_2(\log_3 2)<19/20$, with $H_2$ the binary entropy. The list used by the search has length $O(Z^h)$.
* With $g_*=\min\{p\ln 2-d\ln 3>0:0<p<P,\ d\in\mathbb N\}$, one has $Z-1\le 1.01\,k/g_*$. The cutoff uses integers of $O(\log(2+k+P))$ bits and can be computed in $O(\log^3(2+k+P))$ bit operations. It does not require writing out $2^p$.
* The complete search costs
  $$
    O\!\left(\log^3(2+k+P)+(k+1)P\log(2+P)(1+Z^h)\right)
  $$
  bit operations. Uniformly $Z=O(1+kP^{14})$. If $P\le2^{2049}$, the stronger bound $Z\le 1+16kP^{3/2}$ applies.
* A purely elementary choice has $P=O((k+1)2^{2k/3})$. An alternative uses the published interval theorem of Evertse and Ferretti and gives $P=2^{O(k/\log k)}$. This yields a search subexponential in the **value** of $k$. Larger values of $k$ remain possible.

No enumeration of a full search interval is required for these statements. The [short certificate method](sparse-valley-certificates.md) can reject whole ranges by comparing the counts of low and high pair sources.

## 1. Two choices of an exponent

A pair is a run $1^a0^c$ in the parity word. At an internal boundary the preceding zero run is nonempty. An initial group of ones or a final group of zeros may be empty. At a minimum $z$ of a positive closed walk the first input is odd, since otherwise the next value would be smaller. The last input is even, since an odd step strictly increases. Hence the word read from $z$ consists of exactly as many pairs as there are valleys.

Call $b$ admissible for $k$ if for every start $0<x<2^n$ and every segment of at most $k$ pairs with $d$ odd inputs one has
$$
 d+n\le 2^b n. \tag{1}
$$
This is `Positive.RunBound k b`. The elementary and combined choices are
$$
 e(k)=\min\{k,1+\lceil 2k/3\rceil\},\qquad
 b(k)=\min\{e(k),b_0(k)\},
$$
where $b_0$ is the [integer exponent of the run estimate](sparse-run-search.md#1-an-integer-bound-for-all-prefixes). Explicitly, put
$$
 N=\lfloor\log_2 k\rfloor,\qquad r=[N-57-20\lceil\log_2 N\rceil]_+ .
$$
Use zero for the two integer logarithms at zero. Take $b_0=k$ when $r=0$ and $b_0=\min\{k,\lceil71k/(10r)\rceil\}$ otherwise.

To see that $e(k)$ is admissible, write $H(v)=\log_2(v+1)$ and $\Gamma=46/29$. Since $3^{29}<2^{46}$, an odd step raises $H$ by less than $17/29$. Even steps lower it. A pair beginning at $v$ satisfies $2^a\mid v+1$. After $D$ previous odd inputs this gives
$$
 a\le H(v)\le n+17D/29.
$$
Thus $n+D$ at most doubles, and $17D+29n$ increases by a factor at most $\Gamma$. In particular after $i$ pairs,
$$
 17d+29n\le 29n\Gamma^i,\qquad
 d\le D(n,i):=\left\lfloor\frac{29n(46^i-29^i)}{17\cdot29^i}\right\rfloor. \tag{2}
$$
Using $\Gamma^3<4$ gives $d+n\le 2^{1+\lceil 2k/3\rceil}n$, as required.

Admissibility of $b_0$ follows from the [positive expansion](sparse-positive-runs.md). Its external input is J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), 513–590, Theorem 1.2 and Lemma 15.3. This input remains an explicit hypothesis in Lean. For $k<2^{57}$ the integer formula gives $b=e$ without that hypothesis.

If the segment has length $t$, then $2^t\le 2^tT^t x\le 4^d x$ and $T^s x\le 2^d x$ for $s\le t$. With $B=2^b n$ this proves
$$
 t+n<2B,\qquad t+d+2n<3B,\qquad T^s x<2^B. \tag{3}
$$
For a first visit to 1, remove the initial zero run before applying (1). It changes neither $d$ nor the number of runs of ones. This gives the two clock bounds (3) when $k$ counts just the runs of ones. The ordinary first visit is at time $t+d$.

## 2. Logarithmic charge and period

Let $z$ be a minimum of a closed walk of length $p>0$ with $d$ odd inputs and at most $k$ valleys. Use natural logarithms in
$$
 g(p,d)=p\ln 2-d\ln 3.
$$
A pair $1^a0^c$ going from $v$ to $w$ obeys $2^{a+c}w=3^a(v+1)-2^a$. Consequently
$$
 g(a+c,a)+\ln w-\ln v\le \ln(1+1/v)\le 1/v .
$$
All pairs have $v\ge z$. Summing and using the strict increase contributed by the additive term at an odd input gives
$$
 0<g(p,d)\le k/z. \tag{4}
$$
The [certified two-logarithm bounds](approximations.md) give
$$
 z\le16kp^{15},\qquad z\le k(2^{83}p)^{14},\qquad
 z^2\le256k^2p^3\quad\text{if }p<2^{2049}. \tag{5}
$$
One also has $z<16p^{16}$ by summing the individual odd-step costs $\ln(1+1/(3v))\le1/(3z)$.

For any admissible $b$, set
$$
 n_*=148+32b,\qquad P=(296+64b)2^b=2^{b+1}n_* .
$$
Then $p<P$. Indeed, for $w=\lfloor\log_2 p\rfloor$ the last bound gives $z<2^{20+16w}$, hence (3) gives
$$
 2^w\le p<2^{b+1}(20+16w).
$$
If $w\ge2b+9$, write $w=b+9+j$ with $j\ge b$. This yields $256(j+1)\le2^{8+j}<164+32j$, impossible. Thus $w\le2b+8$ and $20+16w\le n_*$. In particular $p<P$.

Let $Z_0(k,P)$ be the minimum of
$$
 16P^{16},\quad 1+k(2^{83}P)^{14},\quad 1+16kP^{15},
 \quad 1+\left\lfloor\sqrt{256k^2P^3}\right\rfloor ,
$$
omitting the last term when $P>2^{2049}$. We have $z<Z_0(k,P)\le 2^{n_*}$. For the second inequality use $b+1\le 2^b$, so $P\le 2^{9+2b}$.

## 3. The best positive gap and a restriction on the slope

For any integer $P>1$, take a bracket
$$
 \frac aq<\log_3 2<\frac cr,\qquad qc-ra=1,\qquad
 0<q,r<P\le q+r,\qquad 0\le a<q,\quad 0<c\le r . \tag{6}
$$
Lean stores its fields as `q,a,r,b`, with the last field denoting $c$. Start with $0/1,1/1$ and replace the appropriate endpoint by the mediant until $P\le q+r$. The determinant stays one and the denominator sum strictly increases. The [mismatch algorithm](mismatch.md#reproduction) uses the lower updates as positive records.

Suppose $0<s<q+r$ and $g(s,u)>0$. Then $ur<sc$. Also $uq\le sa$, since $ur+1\le sc$ and $sa+1\le uq$ would imply $q+r\le s$ by the determinant. Hence
$$
 g(s,u)=(sc-ur)g(q,a)+(sa-uq)(-g(r,c))\ge g(q,a).
$$
In particular $g_*=g(q,a)$, since $q<P$. The bracket is unique. Comparing two such lower fractions in both directions gives equality, and the determinant makes them reduced. For a fixed lower fraction any two different right denominators must differ by a nonzero multiple of $q$, but both lie in $[P-q,P)$.

A direct integer cutoff follows from $1-\exp(-g_*)\le g_*$ and (4),
$$
 z<Z_{\rm pow}=1+\left\lfloor\frac{k2^q}{2^q-3^a}\right\rfloor. \tag{7}
$$
More information is available when $z$ is high. If $uq<sa$ then
$$
 qg(s,u)=s g(q,a)+(sa-uq)\ln 3>1 .
$$
Thus on the closed walk
$$
 z\ge kq\quad\Longrightarrow\quad dq=pa. \tag{8}
$$
This permits $p$ to be a multiple of $q$.

**Comparison rule.** Assume $dq=pa$ and $p<q+r$. For any vertex $x$ of the walk and $0<s<p$, write $u$ for the odd count from $x$ over $s$ steps. For $A,B\ge0$ integral, the sign of
$$
 3^A T^s x-3^B x
$$
is the sign of $(u+A)q-sa-Bq$ whenever the latter is nonzero. A tie in the integer counters requires $q\mid s$. In particular $u q\ge sa$ for all prefixes from the minimum, including the endpoint.

Indeed a positive counter implies $u+A>B$ and $3^{u+A-B}>2^s$ by the lower-fraction test above. Use $2^s T^s x\ge3^u x$. For a negative counter apply the positive case to the complementary arc, with $A,B$ interchanged. Rotation preserves the total odd count. A zero counter forces $q\mid sa$, so $q\mid s$. At the minimum a negative counter with $A=B=0$ is impossible. Compare the [order rule for record returns](markers.md#records-and-simplicity).

## 4. Exact comparisons with short integers

Take $P>1$ and set
$$
 s=12+16\lceil\log_2 P\rceil,\qquad U=2^s,\qquad W=\operatorname{binary}(s)+2.
$$
The [binary enclosure](approximations.md#a-binary-enclosure) used here has
$$
 (W-2)\ln 2\le U\ln 3\le W\ln 2.
$$
For completeness, the integer algorithm starts with $B=2^{s+1}$ and $(b,m)=(1,3B/2)$. Repeat $s$ times. Put $w=\lfloor m^2/B\rfloor$. Replace $(b,m)$ by $(2b,w)$ if $w<2B$, or $(2b+1,\lfloor w/2\rfloor)$ otherwise. Return $b$. At every stage $B\le m<2B$. The value $b\ln 2+\ln(m/B)$ starts at $\ln 3$. On each update it is doubled with a downward error at most $1/B$ by $\ln(1+1/m)\le1/m$ for the new mantissa. Thus after $s$ steps the accumulated loss is at most $(2^s-1)/B<1/2\le\ln 2$. This gives the stated two-unit enclosure.

For $0<p\le P$ and $0\le u\le p$ we have
$$
 U|g(p,u)|\ge256p,\qquad
 (pU-uW)\ln 2\le Ug(p,u)\le(pU-uW+2u)\ln 2 .
$$
The first inequality uses $U\ge4096 P^{16}$ and $16p^{15}|g(p,u)|\ge1$. Hence the sign of $pU-uW$ agrees with that of $g(p,u)$. In the positive case $pU-uW\ge254p$. This is an exact test for $2^p$ versus $3^u$.

Write $\Delta=qU-aW>0$ for the lower fraction of (6). We have
$$
 693\Delta\le 1000 U g_*,\qquad
 100000 U g_*\le 101\cdot693\Delta .
$$
Indeed $\ln 2>0.693$, $\ln 2<0.694$ and $2a\le2q\le\Delta/127$. The bounds on $\ln 2$ follow, for instance, from the [rational exponential bounds in Mathlib](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Complex/ExponentialBounds.lean). By (4) the desired compact cutoff is
$$
 Z(k,P)=\min\left\{Z_0(k,P),\,1+\left\lfloor\frac{1000k U}{693\Delta}\right\rfloor\right\}.
 \tag{9}
$$
It has $z<Z(k,P)$ and $(Z(k,P)-1)g_*\le 1.01k$. The 1% comparison concerns the real bound from the least positive gap. It makes no claim about how many starts actually return.

### Batching mediants

Starting at $0/1,1/1$, stop when $P\le q+r$. The two margins are
$$
 l=qU-aW,\qquad v=cW-rU .
$$
Both are positive. When $q+r<P$, the margins differ by the exact sign test at the mediant. If $l>v$, update $(q,a)\gets(q+ir,a+ic)$ with
$$
 i=\min\left\{\left\lfloor\frac{P-1-q}{r}\right\rfloor,
                  \left\lfloor\frac{l-1}{v}\right\rfloor\right\}.
$$
If $v>l$, interchange left and right and update $(r,c)$ by the corresponding formula. Each batch preserves the determinant and keeps both denominators below $P$. It has positive length when the selected side is due to move. If the sum is still below $P$, maximality gives $l-iv\le v$ after a left update, and equality would contradict the sign test at the new mediant. The next direction is therefore right. The reverse case is identical with the margins interchanged.

Take both batches as one round. A batch after reaching the target may have length zero. If the target has not been reached after a round, each denominator is at least the sum of the denominators before the round. The new sum is at least twice the old one. This proves termination within $\lceil\log_2 P\rceil$ rounds. By uniqueness the result equals the bracket from single mediants.

The digit computation uses $O(\log P)$ squarings on $O(\log P)$-bit integers. The same bounds hold for the number of integer operations and the operand lengths of the batches. The coefficients and the other terms in (9) fit in $O(\log(2+k+P))$ bits, including during the integer square root. With schoolbook multiplication, long division and a binary square root this takes $O(\log^3(2+k+P))$ bit operations. Forming the parameter $P$ itself fits this bound.

## 5. Generating and probing the candidates

For $j\ge0$ and $0\le x<2^j$ retain $x$ when every prefix of length $i\le j$ from $x$ has $3^{d_i}\ge2^i$, where $d_i$ counts odd inputs. Emit $2^j+x$ for each retained $x$. Let $\rho=2^h$, $h=H_2(\log_3 2)$.

The [descent theorem](descent.md#the-exact-count-on-a-translated-interval) says that for $y\ge 2^j$ this prefix test is equivalent to $T^i y\ge y$ for $i\le j$, and it depends only on $y\bmod 2^j$. The number of surviving residues is at most $\rho^j$ by the [count estimate](descent.md#the-growth-rate-of-the-count). A closed walk never descends below its minimum, even after more than one lap. Hence the emitted candidates for $0\le j<J=\lceil\log_2 Z\rceil$ include every possible minimum below $Z$. Use $J=0$ when $Z\le1$.

The [existing descent sieve](descent-sieve.md#integer-examples) stores $(x,3^{d_j},T^j x)$ for each retained residue. Start with $(0,1,0)$. If the stored triple is $(x,a,y)$ then the lower child starts its next update with $(x,a,y)$ and the upper one with $(2^j+x,a,a+y)$. Indeed $T^j(2^j+x)=3^{d_j}+T^j x$ by the affine formula on a binary residue class. For a child $(u,v,w)$ advance to $(u,v,w/2)$ if $w$ is even and to $(u,3v,(3w+1)/2)$ otherwise. Keep the child exactly when its new middle coordinate is at least $2^{j+1}$. This generates each retained residue once. Only the last prefix condition needs checking.

For $Z>1$ the emitted list contains at most
$$
 \frac{\rho^J-1}{\rho-1}\le\frac{(2Z)^h}{\rho-1}
$$
candidates. The number of child updates is at most twice the number of emissions. All values in the triples have $O(1+J)$ bits by $3^{d_j}\le3^j$ and $T^j x\le 2^j x$.

Reject an emitted $z$ unless $1<z<Z$ and $z$ is odd. At the odd value $v\ge z$ compute
$$
 a=\nu_2(v+1),\qquad w=3^a\frac{v+1}{2^a}-1,\qquad
 c=\nu_2(w),\qquad v'=w/2^c .
$$
This advances one whole pair. Accept on $v'=z$, stop on $v'<z$, and otherwise continue with $v'$ for at most $k$ pairs in total. The [individual probe theorem](sparse-run-search.md#5-the-finite-search) proves equivalence to a return with at most $k$ valleys and no smaller vertex. A return to the odd minimum cannot occur in the interior of a pair, since its predecessor cannot be an odd input. Conversely, a minimum of any nontrivial closed walk with at most $k$ valleys passes every filter and is accepted. The entire procedure therefore reports failure exactly in the absence of such a closed walk. This equivalence also holds with $\min\{Z_0,Z_{\rm pow}\}$ in place of (9).

### Bit cost

For each odd candidate, including one that eventually fails, (1)–(3) bound every visited value by $2^{P/2}$ strictly. This uses the same run budget for the prefix through the last executed jump. The largest temporary product is $w+1\le 2^{P/2}$, since $w$ itself is a visited peak. It may require one extra bit.

Use the multiplication bound of D. Harvey and J. van der Hoeven, [*Integer multiplication in time $O(n\log n)$*](https://doi.org/10.4007/annals.2021.193.2.4), *Annals of Mathematics* **193** (2021), 563–617. The powers of three can be formed by binary powering in $O(P\log(2+P))$ bit operations per jump, since the bit lengths decrease geometrically down the halving recursion. Other operations are shifts, additions and scans of binary words. Both choices of $b$ have $\log(2+k)=O(P)$. This follows for the combined choice from $r\le\log_2 k$ for $k\ge2$.

The resulting time is $O((k+1)P\log(2+P))$ per probe. Counting list construction and the preparation of (9) gives the claimed total. One can traverse the residue tree depth first if the full list is unnecessary. The bit complexity concerns a binary implementation. The Lean proofs cover the integer functions, all inclusions, list cardinalities, logical equivalences and the stated operand bounds.

## 6. A separate test for each binary block

For $2^j\le z<2^{j+1}$ and $m=2^j$, (4) gives
$$
 29mp<46md+42k .
$$
Indeed $29\ln3<46\ln2$ and $29<42\ln2$. Use $d\le D_j$ with
$$
 D_j=(2^b-1)(j+1)
$$
and, when $k\le2b$, take the minimum with $D(j+1,k)$ from (2). The latter guard keeps $46^k,29^k$ at $O(\log P)$ bits. Define
$$
 P_j=\max\left\{2,\min\left(P,1+\left\lfloor
 \frac{46mD_j+42k-1}{29m}\right\rfloor\right)\right\},\qquad
 L_j=\min\{2^{j+1},Z(k,P),Z(k,P_j)\}.
$$
Then necessarily $p<P_j$ and $z<L_j$. The lower cap of 2 on $P_j$ lets the bracket routine handle the empty cases.

If all positive starts below $X$ reach 1, a nontrivial minimum must be at least $X$. One may take $X=3145728$ by the [Lean range proof](../../ConjectureLab/CollatzRoundRange.lean). For $0\le j<n_*$ retain only blocks with $\max\{X,2^j\}<L_j$ and replace the global cutoff by the maximum $L_j$ of the retained blocks, or zero if there are none. Within a retained block probe only candidates $X\le z<L_j$. The resulting search has the same correctness statement. In particular, rejecting all blocks by these inequalities suffices for exclusion without any individual probes.

There are $O(\log P)$ block tests. They can be tabulated before generating the list in $O(\log^4(2+k+P))$ bit operations when $X\le 2^{n_*}$. A larger supplied floor immediately eliminates every block. The [certificate method](sparse-valley-certificates.md) gives another approach to the same bounded problem.
