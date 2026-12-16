# Additive representations of a shifted start and the lengths of zero runs

Write $T(2u)=u$ and $T(2u+1)=3u+2$. Let $x,y$ be positive odd integers. Suppose the input parities on a segment from $x$ to $y$ are
$$
              1^{a_1}0^{b_1}\cdots 1^{a_k}0^{b_k},
        \qquad k\ge1,\qquad a_i,b_i\ge1 .
$$
Set $d=\sum_i a_i$, $B=\sum_i b_i$, $t=d+B$, $q=(x+1)/2^{a_1}$, $D=\log_2(x+1)$, $\gamma=\log_2 3$ and $\rho=\gamma-1$. The shortcut time is $t$ and ordinary elapsed time is $t+d$. First visits to $1$ are included, and most statements allow any such end. We use $\log$ for $\log_2$ and $\ln$ for natural logarithms.

We study arbitrary decompositions
$$
                 x+1=z_1+\cdots+z_s,\qquad
                    z_j\in\mathbb Z\setminus\{0\}.              \tag{1}
$$
The argument has three conclusions with different hypotheses.

* The projective ratios within minimal zero sums recover **every** length $b_i$ and the terminal integer $y$. For a prescribed multiplicative group of finite rank containing the tuples of summands and ends, this gives an unconditional effective count of possible $((b_i),y)$, without any height restriction. Section 2 uses the published unit equation theorem of Evertse, Schlickewei and Schmidt.
* For a common finite list $\mathcal P$ of primes including $2,3$, write $[z]_{\mathcal P}=\prod_{p\in\mathcal P}p^{\nu_p(z)}$ and $[z]_{\overline{\mathcal P}}=|z|/[z]_{\mathcal P}$. Outside a polynomially bounded number of indices $\lfloor\log D\rfloor$, every representation of controlled height satisfies
  $$
                \sum_j\log[z_j]_{\overline{\mathcal P}}
                  \ \ge\ B+\log[y]_{\mathcal P}-\epsilon D .    \tag{2}
  $$
  For positive summands we can replace $B$ by $t-a_1$ and the height restriction is automatic. There is also a joint bound on the number of odd steps and the prime factors of $q,y$. Sections 3–5 use the unconditional [polynomial count with additional finite places](polynomial-prime-intervals.md). These arguments are research drafts pending independent review. An effective count of exceptional scales does not identify the last one.
* Section 6, **conditional** on the effective truncated Vojta statement specified there, gives a pointwise estimate with a cap on the total prime orders, without restrictions on the heights in (1).

For signed powers of two with a common multiplier there is a separate [unconditional pointwise bound](sparse-input-runs.md). The present note allows different prime powers in the different summands.

## 1. Splitting a relation into minimal parts

Put
$$
 A_i=\sum_{j\le i}a_j,\quad B_i=\sum_{j\le i} b_j,\quad
 S_i=A_i+B_i,\qquad L_i=S_{i-1}+a_i,\qquad A_0=B_0=S_0=0 .
$$
If $x_i$ is the odd source of pair $i$, with $x_1=x,\ x_{k+1}=y$, then
$$
    3^{a_i}(x_i+1)=2^{a_i}(1+2^{b_i}x_{i+1}).
$$
In particular $q$ is odd and $3\nmid x_{i+1}$. Iteration and (1) give
$$
   0=\sum_{j=1}^s3^d z_j-\sum_{i=1}^k2^{L_i}3^{d-A_i}
                +\sum_{i<k}2^{S_i}3^{d-A_i}-2^t y .             \tag{3}
$$
Call the first $s$ terms input terms and the last $2k$ terms ordinary. The ordinary terms have strictly increasing orders at two in the order $L_1,S_1,\ldots,L_k,S_k$, where the term at $S_k=t$ includes $y$. Both terms at index $i$ have order $d-A_i$ at three.

Choose any partition into minimal nonempty zero sums. Call a part active if it contains an ordinary term.

**Lemma 1.** Every active part contains an input term. At its largest ordinary index $i$ it contains both $L_i$ and $S_i$. The partition and the projective ratios of the terms within its parts determine $((b_i)_{i=1}^k,y)$.

*Proof.* A nonempty set of ordinary terms cannot sum to zero by distinct orders at two. At the largest ordinary index of a part, either both terms occur or there is a unique smallest order at three, since input orders there are at least $d$. The latter is impossible.

For each $i$, take any ordinary term later than $L_i$ in its part. Such a term exists by the preceding property. For the order function $\sigma(z)=\nu_2(z)+\nu_3(z)$ the values at $L_j$ and $S_j$ are $d+B_{j-1}$ and $d+B_j$ respectively, including at $S_k$. Consequently $\sigma$ of the ratio of the chosen term to the term at $L_i$ gives
$$
                           b_i+\cdots+b_{u(i)},\qquad u(i)\ge i .
$$
The label of the chosen term specifies $u(i)$. Descending substitution recovers all $b_i$. Finally $L_k$ is in the part of $S_k$. The absolute ratio of these two terms, with $S_k$ in the numerator, is $2^{b_k}y$. This recovers $y$. $\square$

### 1.1. Heights and coverage

For each active part $C$ let $G_C$ denote the positive gcd of its terms, $h_C$ the logarithm of the maximum absolute value after division by $G_C$, and $P_C,R_C$ the smallest and largest positions of its ordinary terms. If its largest ordinary index is $i(C)$ then
$$
 G_C=2^{m_C}3^{d-A_{i(C)}},\qquad
            m_C=\min\{\nu_2(w):w\text{ a term of }C\}\le P_C.
$$
Indeed the term at $L_{i(C)}$ has no prime factors outside $\{2,3\}$. The term at $R_C=S_{i(C)}$ gives
$$
             h_C\ge R_C-P_C+{\bf1}_{\{i(C)=k\}}\log y.          \tag{4}
$$
Any input term in the part also gives $h_C\ge\gamma A_{i(C)}$, since its order at three after division is at least $A_{i(C)}$.

For $1\le i<k$ define the negative rational number
$$
             Z_i=\sum_{j\le i}(2^{L_j}-2^{S_j})3^{-A_j}.
$$
Let $I$ consist of those $i<k$ for which $Z_i$ is the sum of some subset of the $z_j$. Define
$$
           B_* = t-a_1-\sum_{i\in I}a_{i+1}
                =B+\sum_{\substack{i<k\\i\notin I}}a_{i+1}.
$$

**Lemma 2.** For any partition as above,
$$
             \sum_{C\ {\rm active}}h_C
                    \ge\max\{B_*+\log y,\ \gamma d\}.           \tag{5}
$$
In particular $B_*\ge B$. If all $z_j$ are positive then $I$ is empty and $B_*=t-a_1$.

*Proof.* For an integer cut $v$ with $L_i<v\le S_i$, the ordinary terms at positions $<v$ have a unique smallest order at three, namely $d-A_i<d$. They cannot be the full ordinary lists of a union of parts, since each such list sums to a multiple of $3^d$. Thus at least one interval $(P_C,R_C]$ covers $v$.

For $S_i<v\le L_{i+1}$ the ordinary terms below the cut sum to $-3^d Z_i$. If the cut is uncovered, these terms are the ordinary lists of a union of parts. Hence their accompanying input terms give a subset of (1) summing to $Z_i$. This forces $i\in I$. The sum of the interval lengths is therefore at least $B_*$. Now sum (4) and use the part containing the terminal pair also for the lower bound $\gamma d$. $\square$

There is a useful alternative when the representation has few negative terms. At the uncovered gaps in increasing order, the sets of input labels in the parts to the left form a strictly nested family. Their sums $Z_i$ are negative and strictly decreasing, so the first set and each increment contain a negative term. Thus at most $\#\{j:z_j<0\}$ of the gaps can be uncovered. In (5) one may replace the sum subtracted in $B_*$ by the sum of at most that many largest $a_{i+1}$ for $i\in I$.

## 2. A count independent of the heights of the summands

Fix $k,s\ge1$ and a subgroup $\Gamma\subset(\mathbb Q^\times)^{s+1}$ of rank $r$. Take any one translate of $\Gamma$ for the tuple $(z_1,\ldots,z_s,y)$. Define
$$
             N=2k+s,\qquad
             R=2^{\,2(6N)^{3N}(r+2k+1)}.
$$

**Theorem 3.** Among all (1) and all segments above with these restrictions, the number of distinct tuples $((b_i),y)$ is at most $N^N R^N$. The same bound holds for the number of distinct full paths if each $\nu_3(z_j)$ is prescribed. If each of those orders is allowed to range over a specified set of at most $f$ values, multiply the bound by $f^s$. No restriction on which primes occur in the translate is needed.

*Proof.* There are at most $N^N$ partitions of the labeled terms. For a fixed part, divide the relation by minus one chosen term. The remaining ratios, with their fixed coefficients separated, lie in a multiplicative group of rank at most $r+2k$. In fact they are a monomial image of $\Gamma$ and the $2k$ independent integer parameters $a_i,b_i$ under addition. A change by one in each such parameter acts by a single fixed tuple of powers of two and three. The signs and the fixed translating tuple are absorbed in the coefficients.

Minimality gives a nondegenerate unit equation. For a part of size two the ratio is fixed. In higher dimensions [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) gives at most $\exp((6N)^{3N}(r+2k+1))\le R$ lists. Thus $N^N R^N$ bounds all choices of partitions and ratios. Apply Lemma 1.

For the last claims, for each $i$ choose an input $3^dz_j$ in the part containing $L_i$. The known ratio to the term at $L_i$ has order $A_i+\nu_3(z_j)$ at three. This determines all $A_i$ once the indicated orders are specified. The run formulas determine the whole path backwards from $y$. The number of representations of the same path is not being counted. $\square$

For example $\mathcal P$-unit summands and end fit this result with $r=(s+1)|\mathcal P|$. Fixed rational multipliers may be used separately in each coordinate, provided the resulting entries are nonzero integers of the required signs. If the orders at three have fixed differences and one common free shift, the ratios still determine $a_2,\ldots,a_k$ by subtraction.

Even with unrestricted orders at three there are only finitely many such paths. Indeed multiplying the positive affine step formulas gives
$$
        3^d x<2^t y,\qquad \rho d+\log x<B+\log y .              \tag{6}
$$
For fixed $((b_i),y)$ this bounds $d$. The count in Theorem 3 need not provide the actual tuples or an effective bound on their sizes. Nevertheless, for $y=1$ each tuple has $B\le t<3B$, hence covers at most three indices $\lfloor\log t\rfloor$. The same count with a factor $O(k+1)$ holds for indices $\lfloor\log D\rfloor$ at arbitrary ends. To see this, the run formulas imply
$$
           a_i\le\log(x_i+1),\quad
           x_{i+1}+1\le(x_i+1)^\gamma,\quad t\le4\gamma^k D .    \tag{7}
$$
For the last inequality sum over $a_i$ and use $2^t y\le4^d x$ and $\rho>1/2$. Now $B+\log y\le2t+D$ by $y\le2^t x$, and $D\le1+B+\log y$ by (6). This confines $D$ to a multiplicative interval of ratio at most $2(1+8\gamma^k)$ for each tuple.


## 3. A uniform estimate for integer relations at most scales

Let $\mathcal P$ be a finite set of primes containing $2,3$, put $b=1+|\mathcal P|$ and $L=\sum_{p\in\mathcal P}\ln p$. For $n\ge2,\ 1\le j\le n,\ C\ge1,\ 0<\epsilon\le1$ define
$$
 \mathcal E(n,j,C,\epsilon)=
       n^7(n+bj)(C/\epsilon)^2
                \ln(2b)\ln(2bn C/\epsilon)+\ln(2+L).             \tag{8}
$$
All implied constants below are absolute and effective. To be precise, at most $O(\mathcal E)$ exceptional indices means that there is one set of nonnegative integer indices of the stated cardinality outside which **all** the specified objects obey the conclusion. No procedure to list those indices is asserted.

**Lemma 4.** Outside $O(\mathcal E(n,j,C,\epsilon))$ indices $\lfloor\log H\rfloor$ for real $H\ge1$, take any primitive minimal zero sum $w_1+\cdots+w_l=0$ of nonzero integers, $2\le l\le n+1$, with $h=\log\max_i |w_i|\le C H$. Suppose at most $j$ of its terms have any prime factor in $\mathcal P\setminus\{2,3\}$. Then
$$
                 h\le \sum_i\log[w_i]_{\overline{\mathcal P}}
                                    +\epsilon\frac{l-1}{n}H.     \tag{9}
$$

*Proof.* The case $l=2$ has $h=0$. Otherwise use dimension $n_0=l-1$ and $w=(w_1,\ldots,w_{n_0})$. At each $v\in\mathcal P\cup\{\infty\}$ omit one term of largest $v$-adic absolute value and use the other $n_0$ as linear forms $L_{iv}$, representing the last term up to sign by the sum of the coordinates. They give a unimodular frame. No nonempty subsum of the coordinates vanishes. Thus $w$ is outside the individual distinguished subspace by [EF, Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55), for every choice of weights. The first $n_0$ coordinates have gcd one by the relation.

Let $Q=2^{4CH}$, $u_{iv}=\log|L_{iv}(w)|_v$ and $c_{iv}=(u_{iv}-\bar u_v)/(4CH)$, with $\bar u_v$ the mean over $i$. Elsewhere use the coordinates and zero weights. At infinity the range is at most $1/4$. Use $j_2=j_3=n$ and $j_p=j$ at $p>3$. Centering does not increase the sum of squares. At $2$ and $3$ separately we have $\sum_i c_{ip}^2/n\le1/16$. At the remaining primes, the contribution of each original term to the sum of the uncentered squares over all such places is bounded by
$$
      \sum_{p>3,\ p\in\mathcal P}
                 \frac{(\nu_p(w_i)\log p)^2}{(4CH)^2}
                           \le \frac{(\log|w_i|)^2}{(4CH)^2}
                           \le\frac1{16}.
$$
Omitting the selected terms can only reduce this sum. At most $j$ terms contribute here. Hence the normalization (1) of the [additional finite places theorem](polynomial-prime-intervals.md) holds, and its $J$ is at most $3+bj/n$.

The omitted term has modulus one at finite places by primitivity. Its logarithmic modulus at infinity is $h$. The product formula applied to the individual terms gives the exact identity for the twisted height
$$
             \log H_Q(w)=
                 \frac{\sum_i\log[w_i]_{\overline{\mathcal P}}-h}{l-1}.
                                                                    \tag{10}
$$
A violation of (9) yields $H_Q(w)\le Q^{-\lambda}$ with $\lambda=\epsilon/(4Cn)$. The input height in that theorem is $1+L$ because every frame has entries zero or one. Apply its Theorem 1 including the initial range, noting $\ln Q\ge1$. The count is $O(\mathcal E)$ by substitution, and each $\lfloor\log_2\ln Q\rfloor$ corresponds to at most two $\lfloor\log H\rfloor$ since $\ln Q=4C(\ln 2)H$. This proves (9). $\square$

## 4. The two ends of one segment

**Theorem 5.** Fix $K\ge1$ and $0<\epsilon\le1$. Apart from at most
$$
        O\left(K^7(K+b)\epsilon^{-2}
               \ln(2b)\ln(2Kb/\epsilon)+\ln(2+L)\right)          \tag{11}
$$
indices $\lfloor\log D\rfloor$, every segment with $k\le K$ satisfies
$$
  \boxed{\qquad
        \max\{t-D,\ \gamma d-\log y\}+\log[qy]_{\mathcal P}
                           \le \epsilon D .
         \qquad}                                                   \tag{12}
$$
For first visits to one, in particular,
$$
   \gamma d+\log[q]_{\mathcal P}\le\epsilon D,\qquad
             t+d\le \big(1+(1+1/\gamma)\epsilon\big)D.           \tag{13}
$$
At arbitrary ends the term $-\log y$ cannot simply be deleted. For odd $a\ge3$ the start $x=2^a-1$ gives one pair with $d=a$, $b_1=1$ and odd $y=(3^a-1)/2$.

*Proof.* First count on the scale $H=t+D$. In (3) take the one input term $3^d(x+1)$ and divide by $2^{a_1}$. The resulting relation is minimal since any zero subsum avoiding the input term is impossible by distinct ordinary orders at two, and taking complements handles the others. It is primitive as the term at $L_1$ becomes a power of three and the term at $L_k$ a power of two. Only the input and the terminal term can contain other primes. As $y\le2^t x$, the height $h$ obeys
$$
     \max\{t-a_1+\log y,\ \gamma d+\log q\}\le h\le3H .
$$
Use Lemma 4 with $n=2K,\ j=2,\ C=3$ and tolerance $\epsilon/4$. Subtracting $\log(qy)$ in (9) gives
$$
      \max\{t-D,\gamma d-\log y\}+\log[qy]_{\mathcal P}
                      \le (\epsilon/4)(t+D),                    \tag{14}
$$
outside the stated number of indices of $H$.

To count on the scale of $D$, discard any $\lfloor\log D\rfloor$ within zero to four positions below an exceptional index of $H$. If $t\le2D$, then (14) applies and proves (12). If $t>2D$, use the shortest prefix of complete pairs of length $u\ge2D$. Before its last pair the length is less than $2D$, so the source $z$ of that pair has $\log(z+1)\le3D$ by $T(v)\le2v$. The length of the pair is at most $(1+\gamma)\log(z+1)$ by the run formula. Hence $2D\le u<10D$ and $u+D<11D$. The prefix satisfies (14), but $u-D\ge(u+D)/3$. This contradicts (14) since $\epsilon\le1$. This step avoids any factor depending on $K$ in changing the scale variable. $\square$

## 5. Uniform control of additive representations

**Theorem 6.** Fix $K,s_0\ge1$, $C\ge1$ and $0<\epsilon\le1$. Put $n=2K+s_0-1$. Outside $O(\mathcal E(n,s_0+1,C,\epsilon))$ indices $\lfloor\log D\rfloor$, every segment with $k\le K$ and every representation (1) with $s\le s_0$ and $\log |z_j|\le C D$ satisfy
$$
 \boxed{\quad
   \sum_j\log[z_j]_{\overline{\mathcal P}}+\log[y]_{\overline{\mathcal P}}
              \ \ge\ \max\{B_*+\log y,\ \gamma d\}-\epsilon D .
       \quad}                                                     \tag{15}
$$
The enhancement following Lemma 2 is also valid here. This proves (2). For positive summands use $C=1$ and $B_*=t-a_1$.

*Proof.* First discard the indices of Theorem 5 with tolerance one to ensure $t\le2D$. Their count is covered by the stated bound. Then $\log y\le3D$. Take any minimal partition of (3). Each active part divided by its gcd has height at most $(6+C)D$, by the displayed exponents in (3) and the bounds on $t,\log y$. At most $s_0+1$ terms can involve primes above three. Apply Lemma 4 with $H=D$, height constant $6+C$, $j=s_0+1$ and the same $n,\epsilon$ to **all** active parts. We have $j\le n$ because $K\ge1$. If $l_C$ denotes the size of an active part,
$$
               \sum_{C\ {\rm active}}(l_C-1)\le 2k+s-1\le n .
$$
Thus the sum of the errors in (9) is at most $\epsilon D$. The total cost outside $\mathcal P$ is at most the left side of (15), since only input terms and the terminal term contribute and division by gcd cannot increase this cost. Lemma 2 proves the claim. $\square$


### 5.1. Separation and short sums of units

At a first visit to $1$, (6) gives $B>D-1+\rho d$. Thus the total outside the prime set in (15) is at least $(1-\epsilon)D-1+\rho d$. In particular, on the same good indices one obtains the following conclusions.

* If $x+1$ is approximated by a sum of at most $s_0-1$ signed integer $\mathcal P$-units, and the summands and the residual integer $e$ have logarithmic size at most $CD$ when nonzero, then
  $$
                    |e|\ge [e]_{\overline{\mathcal P}}
                                      \ge 2^{B-\epsilon D}
  $$
  whenever $e\ne0$. An exact representation by at most $s_0$ such units is impossible for $(1-\epsilon)D>1$. For instance choose $s_0=2,\ C=2$ and a single positive integer unit $z\le2x$. Every such $z$ has $|x+1-z|\ge2^{(1-\epsilon)D-1}$ for $(1-\epsilon)D>1$.
* At arbitrary ends, if all the summands are positive $\mathcal P$-units, then $t-a_1+\log[y]_{\mathcal P}\le\epsilon D$. For signed units under the size bound one still has $B+\log[y]_{\mathcal P}\le\epsilon D$.

### 5.2. Parameters growing with the index

We use natural density on the integer **indices** $j=\lfloor\log D\rfloor$ with $j\ge2$. Let $\mathcal P_j$ be nested finite prime sets containing $2,3$, of cardinality $O(j^f)$, with
$$
             \ln(2+\sum_{p\in\mathcal P_j}\ln p)=o(j).
$$
For fixed $c,f,r\ge0$, if $7c+\max(c,f)+2r<1$, (12) holds with $K=\max(1,\lfloor j^c\rfloor)$, $\epsilon=j^{-r}$, $\mathcal P=\mathcal P_j$ on a set of indices of density one. Indeed count through index $J_0$ using the largest list $\mathcal P_{J_0}$, the largest run budget and the smallest tolerance. The left side of (12) only increases with the list. Equation (11) gives $o(J_0)$ exceptions simultaneously.

For (15) allow in addition $s_0\le j^e$ and $1\le C\le j^a$, with $a,e\ge0$, and set $v=\max(c,e)$. The corresponding sufficient condition is
$$
               7v+\max(v,f+e)+2(r+a)<1 .
$$
Use (8) and the same argument, now decreasing the left side of (15) when enlarging the prime set. In particular for fixed $\mathcal P,C$ and any positive function $F(j)=o((j/\ln j)^{1/8})$, a first visit with (1) consisting entirely of $\mathcal P$-units of the stated size forces $2k+s>F(j)$ on a density-one set of indices. Indeed take $\epsilon=1/2$ and use $\max(1,\lceil\max_{2\le l\le J_0}F(l)\rceil)$ as both budgets. This running maximum still has the stated little-oh growth, so (8) gives $o(J_0)$ exceptions. For pure signed powers of two [the pointwise bound](sparse-input-runs.md) is stronger.

## 6. Conditional truncated estimate at every input

This section alone assumes **V**, the effective truncated Vojta inequality for rational points as specified in [Moving rational frames and a truncated higher abc inequality](vojta-moving-forms.md), §1. The source of this input is an unverified research manuscript. The deduction uses the conditional integer relation inequality (1) of that note, which applies to all primitive minimal zero sums without any further exceptions.

**Theorem 7, conditional on V.** For each $k,s$ and rational $0<\epsilon<1$, there is an effectively computable constant $C_{k,s,\epsilon}$ such that all segments and representations (1), with no size restriction on the summands, satisfy
$$
 \boxed{\quad
    (1-\epsilon)\max\{B_*+\log y,\ \gamma d\}
          \le\sum_{p>3}
                \min\left(\nu_p(y)+\sum_{j=1}^s\nu_p(z_j),
                              \binom{2k+s-1}{2}\right)\log p
                    +C_{k,s,\epsilon}.
        \quad}                                                     \tag{16}
$$
In particular when all $z_j$ and $y$ are units for a given finite set of primes, this gives effective bounds for $t,x,y$ at fixed $k,s$.

*Proof.* In each active part, divide by $G_C$ and use the conditional inequality with tolerance $\epsilon/(1-\epsilon)$, converting logarithms to base two. The left side then contributes $(1-\epsilon)h_C$. At each prime the right side costs at most both the actual sum of the orders in that primitive part and the cap $\binom{l_C-1}{2}$. The caps sum to at most $\binom{2k+s-1}{2}$ since $\sum_C(l_C-1)\le2k+s-1$. At two and three this cost is bounded in terms of $k,s$ alone. At each remaining prime the only possible factors come from the $z_j$ and $y$. Summing, absorbing the finitely many constants and using (5) proves (16).

For fixed prime support, the right side of (16) is effectively bounded since orders are capped. This bounds $B+\log y$ and $d$, and then $x$ by (6). Input terms belonging only to cancelling subsets can have unbounded size even for a fixed path, so this last conclusion concerns the path. $\square$

## Sources and scope

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, [*Linear equations in variables which lie in a multiplicative group*](https://arxiv.org/abs/math/0409604), Annals of Mathematics **155** (2002), 807–836, Theorem 1.1.
* J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), Annals of Mathematics **177** (2013), 513–590, especially Lemma 15.3.
* [Polynomially many scales with additional finite places](polynomial-prime-intervals.md), Theorem 1, for the simultaneous count used in Section 3.
* [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 11, 2026. We have not verified this manuscript. It is used conditionally through [the moving frame argument](vojta-moving-forms.md) in Section 6 only.

The estimates concern finite segments of the stated form. They give neither a first-visit formula for arbitrary starts nor a proof that all positive orbits reach $1$.
