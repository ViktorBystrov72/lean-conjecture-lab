# Shift mismatches and turns at 355,504,839,929 ordinary Collatz steps

Suppose a positive integer cycle lies at or above $H=2^{71}$ and has

$$
q=137528045312\ \text{odd operations},\quad
p=217976794617\ \text{halvings},\quad
N=p+q=355504839929.
$$

These counts follow from the ordinary length and the floor by [High.long_counts](../../ConjectureLab/CollatzHeightPeriods.lean). We take them as given here. Since $\gcd(p,q)=1$, multiple laps are impossible. The results use a lower bound on the cycle itself. They require no verified convergence range for other starts.

## Results

Use the ordinary map $x\mapsto x/2$ or $3x+1$ according to parity, the shortcut map $T$ with odd branch $(3x+1)/2$, and the sequence of odd inputs $X_i$. The words read on these three time scales are

* the ordinary parity word $w$ of length $N$,
* the shortcut parity word $v$ of length $p$,
* the exponent word $e$ of length $q$, with $2^{e_i}X_{i+1}=3X_i+1$, $e_i\ge1$, $\sum_i e_i=p$.

Indices in a word of length $n$ are cyclic. Write $s_b(h)=\#\{i:b_i\ne b_{i+h}\}$ for the Hamming distance to a shift, always with $0<h<n$.

| Word | Condition on the shift | Lower bound for $s_b(h)$ |
|---|---|---:|
| Ordinary parity | All shifts | 64,551,369 |
| Shortcut parity | $h\notin\{p/3,2p/3\}$ | 146,795,073 |
| Shortcut parity | All shifts | 372,576 |
| Odd-step exponents | $\gcd(h,q)\le1792$ | 149,836,038 |
| Odd-step exponents | $q/\gcd(h,q)\ge28$ | 57,162,187 |

The estimates in Sections 1–4 also constrain short factor counts and changes of phase in mechanical words. Section 5 gives a separate asymptotic lower bound for **all** shortcut shifts of a general simple cycle.

For $0<h<q$ put $A_i=\sum_{j=i}^{i+h-1}e_j$. Sections 6–9 give the following restrictions.

* For every integer $t$, at least **185,206,618** windows have $A_i\ne t$.
* There are at least **8,127,996** positions on each of the two sides $A_i<hp/q$ and $A_i>hp/q$.
* There are at least **4,948,142** strict local minima $X_i<\min(X_{i-h},X_{i+h})$, and as many strict local maxima. If $\{hp/q\}\in[1/4,3/4]$, each count exceeds **800 million**. This counts all components of the permutation $i\mapsto i+h$ together.
* For either Farey pair
  $$
  (h,t)=(65470613321,103768467013),\qquad
  (h,t)=(72057431991,114208327604),
  $$
  at least **365,605,698** windows have $A_i\ne t$. At least **31,185,947** are strictly above $t$, and at least that many are strictly below $t$. Read $A_i-t$ in the order $i\mapsto i+h$ and delete all zero terms. At least **15,631,263** maximal runs of each sign remain.

The last assertion counts positions on either side of the integer $t$ even if one large exponent accounts for a large fraction of the total deviation. None of these conclusions excludes every word with the prescribed length and counts.

## 1. Reciprocal sums on three time scales

Let $g=p\ln2-q\ln3$, $d=2121888820$. We use the strict bounds

$$
d<Hg<d+1,\qquad
10890332518<H(65470613321\ln3-103768467013\ln2)<10890332519.
$$

For a rational check set $u=(x-1)/(x+1)$ for $x=2,3$. After $2\sum_{j=0}^{59}u^{2j+1}/(2j+1)$ the remainder in $\ln x$ lies between $2u^{121}/121$ and $2u^{121}/(121(1-u^2))$. The second enclosure also occurs in [basis_cost](../../ConjectureLab/CollatzReturnLattice.lean). The floor of $3Hg$ is $6365666462$. The slightly weaker $3d<3Hg$ suffices below.

Multiplication around the cycle gives

$$
g=\sum_i\ln(1+1/(3X_i)),\qquad
S=\sum_i H/X_i>3Hg,\qquad
J=\sum_i H/(3X_i+1)<Hg.
$$

Here $z/(1+z)<\ln(1+z)<z$ for $z>0$. The ordinary even inputs preceding $X_{i+1}$ are $2^r X_{i+1}$ for $1\le r\le e_i$. Their total weight $H/x$ over a lap is $S-J$. The shortcut omits exactly the inputs $3X_i+1$. Hence

$$
\sum_{\rm ordinary}H/x=2S-J>5d,\qquad
\sum_T H/x=2S-2J>4d,\qquad
\sum_{\rm odd}H/x=S>3d. \tag{1}
$$

Let $Z_i$ denote the states on a selected time scale. For a block of $K$ consecutive states with minimum $Z_j$,

$$
\sum_{i=0}^{K-1}H/Z_i\le B(K)H/Z_j. \tag{2}
$$

The following rows suffice.

| Time scale | $R$ | $b$ | $K$ | $B(K)$ |
|---|---:|---:|---:|---:|
| Ordinary | $1/2$ | 6 | 31 | 14.933 |
| Shortcut | $1/2$ | 3 | 8 | 5.305 |
| Odd inputs | 3 | 2 | 5 | 3.939 |
| Odd inputs | 3 | 2 | 41 | 30 |

For each integer $r$, choose $V_r=R^r b^{k_r}$ with $1\le V_r<b$ and $k_r$ integral. For $\epsilon=10^{-15}$, the finite checks are

$$
1+\epsilon<V_r<b/(1+\epsilon)\quad (0<|r|<K),\qquad
B(K)\ge(1+\epsilon)\max_{0\le j<K}\sum_{r=-j}^{K-1-j}V_r^{-1}. \tag{3}
$$

The first check holds up through $|r|=99$ on the odd time scale, as used later. Both checks use only rational arithmetic. Multiply or divide $R^r$ by $b$ until the value belongs to $[1,b)$.

Indeed, the homogeneous part of $Z_i/Z_j$ has the form $R^{i-j}b^k$ for an integer $k$. The correction lies between $(1+\epsilon)^{-1}$ and $1+\epsilon$ by multiplication of at most 99 factors $1+1/(3X)$ or their reciprocals. If the homogeneous part is below $V_{i-j}$, it is at most $V_{i-j}/b$. For $i\ne j$ even the corrected ratio would then be less than 1, contrary to the choice of the minimum. This proves (2) and the pointwise bound $H/Z_i\le(1+\epsilon)/V_{i-j}$.

## 2. Distinct factors from a reciprocal sum

A factor is a consecutive subword, allowing wraparound. Let $P$ be the number of distinct length-$L$ factors of a word of length $n$. Then

$$
P\le \gcd(n,h)+L s_b(h). \tag{4}
$$

Connect each position to its translate by $h$, initially giving $\gcd(n,h)$ cycles. Delete the edges across which the factors differ. A single letter mismatch deletes at most $L$ edges, and the factor is constant on each remaining connected component.

Choose $K$ consecutive offsets in each length-$L$ factor. Weight each occurrence by $H$ divided by its minimum on those offsets. Write $U$ for the total. Each position is covered exactly $K$ times, so (1)–(2) yield $U>KA/B(K)$ for $A=5d,4d,3d$, respectively.

Order all occurrences of a particular factor by their initial states. All later states within them preserve this order, since each common branch is strictly increasing. At each selected offset the difference between corresponding states of two occurrences is at least $b_0$ as follows.

| Time scale | $K$ | $t$ | $L$ | Selected offsets | $b_0$ |
|---|---:|---:|---:|---|---:|
| Ordinary | 31 | 80 | $2t+K-1=190$ | $0,\ldots,K-1$ | $2^t$ |
| Shortcut | 8 | 79 | $t+K-1=86$ | $0,\ldots,K-1$ | $2^t$ |
| Odd inputs | 5 | 49 | $t+K-1=53$ | $t,\ldots,t+K-1$ | $2\cdot3^t$ |

An ordinary suffix of length at least $2t$ has at least $t$ halvings because odd inputs are never consecutive. Each shortcut branch contains one halving. In either case subtraction through the common suffix gives divisibility of the input difference by $2^t$. On the odd time scale subtract along the common **prefix** of length $j\ge t$ to get divisibility of the output difference by $3^j$. The difference is even as well. All these differences are nonzero by simplicity.

The occurrence of zero-based rank $r$ thus has minimum at least $H+r b_0$. For a factor of multiplicity $m$, the sum of occurrence weights is at most $1+(H/b_0)\mathcal H_{m-1}$, where $\mathcal H_k=\sum_{j=1}^k1/j$. For integer $M\ge1$,

$$
\mathcal H_{m-1}\le\mathcal H_{M-1}+(m-M)/M
$$

by comparing the added or removed terms with $1/M$. Take $M=20$ and $c=\mathcal H_{19}=275295799/77597520$. Then

$$
U\le P(1+(c-1)H/b_0)+(H/b_0)n/M,\qquad
P_*=\frac{KA}{B(K)(1+cH/b_0)}.
$$

In all rows $P_*\ge n/M$. If $P\le P_*$ the upper bound gives $U\le KA/B(K)$, a contradiction. Thus

$$
\gcd(n,h)+L s_b(h)\ge P>P_*. \tag{5}
$$

| Time scale | $\lfloor P_*\rfloor$ | Upper bound $G$ on $\gcd(n,h)$ | $\lfloor(P_*-G)/L\rfloor$, strictly below $s_b(h)$ |
|---|---:|---:|---:|
| Ordinary | 21,872,998,919 | $N/37$ | 64,551,368 |
| Ordinary | 21,872,998,919 | 1 | 115,121,046 |
| Shortcut | 12,624,376,231 | 3 | 146,795,072 |
| Odd inputs | 7,941,311,799 | $q/28$ | 57,162,186 |
| Odd inputs | 7,941,311,799 | 1,792 | 149,836,037 |
| Odd inputs | 7,941,311,799 | 1 | 149,836,071 |

Indeed $N=37\cdot67\cdot143406551$, $p=3\cdot72658931539$, $q=2^8\cdot7\cdot76745561$. Trial division suffices to check that $N$ has no prime divisor below 37 and that $72658931539$ and $76745561$ are prime. The two exceptions on the shortcut time scale are exactly $h=p/3,2p/3$. On the odd time scale $\gcd(h,q)\le1792$ whenever $76745561\nmid h$.

### Mechanical stretches

For a fixed slope $\beta$, the mechanical rule assigns the letter $\lfloor(i+1)\beta+\phi\rfloor-\lfloor i\beta+\phi\rfloor$. Across all phases it has at most $L+1$ length-$L$ factors. Indeed the floors for $j=1,\ldots,L$ change at at most $L$ points of the initial phase interval $[0,1)$ and take their right-hand values there. Allow $J$ joins between independently phased stretches of this slope and $E$ arbitrary letter edits. A join touches at most $L-1$ factors, an edit at most $L$. Therefore

$$
P_*<P\le L+1+(L-1)J+LE.
$$

It follows that $J+E$ exceeds 115 million for ordinary parity, 146 million for shortcut parity and 149 million for exponents. In particular the same bounds apply to the number of edits of a single cyclic mechanical reference of the respective slope $q/N,q/p,p/q$.

## 3. Small-order shifts on the shortcut time scale

Write $Y_i=Z_{i+h}$ for shortcut states and

$$
D_i=\sum_{j=i}^{i+h-1}v_j-hq/p,\qquad
Y_i/Z_i=3^{D_i}\exp(\eta_i),\qquad |\eta_i|\le g. \tag{6}
$$

Here $\eta_i$ is the sum of the natural logarithmic corrections over the window minus $(h/p)g$. The $D_i$ have mean zero, and none vanishes since $\gcd(p,q)=1$. Also $D_{i+1}-D_i=v_{i+h}-v_i$.

Put $s=s_v(h)$. Divide the circle into the $s$ constant blocks of $D$, each ending **at** a mismatch. Before the last position in each block both states follow the same branches. Number their matched odd inputs from $j=0$. At the $j$-th such input, $2\cdot3^j$ divides the nonzero difference $Y_i-Z_i$, by subtraction along the common prefix and oddness of the inputs. Put $D_+=\max(D,0)$, $D_-=\max(-D,0)$ for the block value. From (6),

$$
H/Z_i\le\frac{He^g3^{D_+}}{2\cdot3^j},\qquad
H/Y_i\le\frac{He^g3^{D_-}}{2\cdot3^j}. \tag{7}
$$

For the first inequality use $|Y_i-Z_i|\le\max(Y_i,Z_i)\le e^g3^{D_+}Z_i$. Interchange the pair for the other inequality.

Count only the odd $Z_i$. The first $r=46+\lceil D_+\rceil$ matched odd inputs are consecutive in the odd list. If there are fewer, take all of them. By splitting into groups of 41 and a remainder of at most 40, (2) bounds the weight of $k$ such inputs by $(30/41)k+11$. For $j\ge r$, (7) bounds the total by $3\cdot1001H/(4000\cdot3^{46})<0.21$, since $e^g<1001/1000$. The final mismatch costs at most one. Since $(30/41)\cdot47+11+0.21+1<47$, the whole block costs less than $47+(30/41)D_+$. For the odd $Y_i$ the same argument uses $D_-$. Each side separately gives the whole sum $S$ over a lap, so

$$
3d<47s+\frac{30}{41}
 \min\left(\sum_{\rm blocks}D_+,\sum_{\rm blocks}D_-\right). \tag{8}
$$

Successive block values differ by $\pm1$. At most $s/2$ blocks have the less frequent sign. List all $l$ blocks of this sign starting after a block of the opposite sign. At the $j$-th, numbered from one, the absolute value is at most $\min(j,l-j+1)$ by the number of unit steps since the preceding sign change and until the next one. Their sum is at most $(l+1)^2/4$. Thus

$$
3d<47s+\frac{30}{41}\frac{(s/2+1)^2}{4}.
$$

At $s=372574$ the right side is below $6365660785<3d$. As $s$ is even, $s\ge372576$, including at order three.

## 4. Exponent mismatches of arbitrary order

For $s=s_e(h)$ put $V=\sum_i|e_{i+h}-e_i|$ and $D_i=hp/q-A_i$. Again $D$ has mean zero, never vanishes and changes at $s$ transitions. Here $Y_i=X_{i+h}$ satisfies $Y_i/X_i=2^{D_i}\exp(\eta_i)$ with $|\eta_i|\le g$. Up to the $j$-th position of a constant block, numbered from zero, there have been $j$ matched exponents, so $2\cdot3^j\mid Y_i-X_i$ even at the last position. Repeat (7)–(8) with $2^{D_\pm}$ and with $46+\lceil(\log_3 2)D_\pm\rceil$ initial positions. This gives

$$
3d<47s+\frac{30}{41}(\log_3 2)
 \min\left(\sum_{\rm blocks}D_+,\sum_{\rm blocks}D_-\right).
$$

Write $a=\max D$, $b=-\min D$, and let $l$ blocks be positive. Total variation gives $a+b\le V/2$. The minimum of sums is at most $\min(la,(s-l)b)\le sab/(a+b)\le sV/8$. In particular,

$$
3d<s\left(47+\frac{30}{328}(\log_3 2)V\right),\qquad
V\le s(\max_i e_i-1). \tag{9}
$$

This forces large differences at the mismatches themselves when $s$ is small. It leaves room for a few very large exponents.

## 5. An all-shift estimate for general shortcut cycles

In this section alone, let $p$ be any least period of a positive integer cycle of $T$, $q$ the number of odd inputs, $m$ the minimum, $g=p\ln2-q\ln3$, and $\alpha=\log_2 3$. No coprimality assumption is needed. For $0<h<p$ and $s=s_v(h)$,

$$
p\le(1+\alpha+\cdots+\alpha^s)
 \left(\log_2(m+1)+\alpha s/2+g/\ln2+1\right). \tag{10}
$$

If $s=0$, $Z_{i+h}-Z_i$ would be divisible by arbitrarily large powers of 2 from the common future, contradicting simplicity. Equation (6) still holds. The total variation of $D$ is $s$, so $\max D\le s/2$ by its zero mean. If $r$ matches start at $i$, we have

$$
2^r\le |Z_{i+h}-Z_i|\le3^{s/2}e^g Z_i.
$$

Start at the minimum. Cut the lap just after each mismatch, retaining a possible final tail. There are at most $s+1$ pieces. A piece starting at $i$ has length at most $\log_2(Z_i+1)+\alpha s/2+g/\ln2+1$. The inequality $T(x)+1\le3(x+1)/2$ bounds the growth of $\log_2(Z_i+1)$ by $\alpha-1$ per step. If $a$ steps have already been covered and $B$ denotes the parenthesis in (10), the new total is at most $a+B+(\alpha-1)a=B+\alpha a$. Iteration from zero proves (10).

For the asymptotic consequence, [Lagarias, Lemma 2.2(1)](https://arxiv.org/html/math/0512006v4#S2.E24), based on Rhin's estimate, gives $|\log_3 2-q/p|\ge1/(1200p^{14.3})$. Since $0<g<q/(3m)$ and $g=p(\ln3)(\log_3 2-q/p)$, we have $m<400p^{14.3}/\ln3$. Distinct positive odd inputs give $g\le\mathcal H_q/3=O(\log p)$. If $s<\log_\alpha p$, the parenthesis in (10) is $O(\log p)$ and the geometric sum is $O(\alpha^s)$. Hence for all shifts, including $s\ge\log_\alpha p$,

$$
s_v(h)\ge\log_\alpha p-O(\log\log p).
$$

The constant is uniform in the shift. For $h=\pm1$ the known bounds in terms of the number of local minima are stronger. The estimate here concerns the binary shortcut word. It does not settle the corresponding question for exponents.

## 6. Window sums in chronological order

Return to the fixed $p,q,H$. Let $b_i=A_i-t$, $m=\#\{i:b_i\ne0\}$, $Y_i=X_{i+h}$. We have $m>0$ because $\sum_i A_i=hp$ and $q\nmid hp$. Each nonzero term ends a block consisting of that term and the immediately preceding maximal run of $L$ zeros, possibly empty. These blocks partition the positions in chronological order.

At the $j$-th zero, numbered from $0$ to $L-1$ and written here as position $i-L+j$,

$$
2^{L-j}3^j\mid Y_{i-L+j}-X_{i-L+j}\ne0. \tag{11}
$$

Indeed $b_{r+1}=b_r$ implies $e_{r+h}=e_r$. The $j$ preceding common exponents give divisibility by $3^j$. The $L-1-j$ remaining common transitions and the even difference at the last zero give divisibility by $2^{L-j}$. This local comparison also occurs in [rStation paper 22, Theorem 7](https://rstation.ai/problems/collatz/papers/22).

At every zero we have $Y_i/X_i=R\exp(E_i)$ with $R=3^h2^{-t}$ and $0\le E_i\le g$. Choose $W_i=\max(X_i,Y_i)$, or choose one side throughout the lap, $W_i=Y_i$ for $R\ge1$ and $W_i=X_i$ for $R<1$. At all zeros

$$
H|Y_i-X_i|\le a W_i \tag{12}
$$

with $a=H$, since $Y_i/X_i<2$ when $R<1$.

There is a better choice of $a$ for $(h,t)=(65470613321,103768467013)$. Here $R>1$, and at zeros

$$
0<H(Y_i-X_i)/Y_i\le H\ln(Y_i/X_i)
 <10890332519+2121888821<13100000000.
$$

We use $a=13100000000$ in this case. Passing to $(q-h,p-t)$ preserves the number of nonzeros, because complementary windows sum to $p$. These are the two Farey parents, as $hp-qt=1$ for the first pair and $-1$ for the second.

### A bound that depends on the last height

Suppose $W_i\ge2^kH$ at the nonzero position ending the block, with integer $k\ge0$. By (11)–(12) and the maximum forward growth $(3/2)^{L-j}e^g$ from the $j$-th zero to the end of the block,

$$
H/W_{i-L+j}
 \le (3/2)^{L-j}\min(a/3^L,c/2^k),\qquad c=1001/1000. \tag{13}
$$

The growth bound holds also for the maximum of two states because it holds for each one separately. The local bound (3) applies to a fixed side. For the maximum we can always use the pointwise upper bound on $H/X$.

Take $V_r$ from Section 1 on the odd time scale. For $1\le L\le L_0$ define

$$
U(k,L)=\max_{0\le u<L}\sum_{j=0}^{L-1}
 \min\left(\frac{1+\epsilon}{V_{j-u}},(3/2)^{L-j}\min(a/3^L,c/2^k)\right).
$$

For $L>L_0$ use $U(k,L)=3(3/2)^L\min(a/3^L,c/2^k)$ by the geometric sum, and set $U(k,0)=0$. The entire block costs at most

$$
F(k)=2^{-k}+\sup_{L\ge0}U(k,L).
$$

The function is nonincreasing, and

$$
F(k+1)\ge F(k)/2,\qquad \sum_{j>k}F(j)\ge F(k). \tag{14}
$$

The first inequality holds term by term before summation and maximization. The second follows by iteration.

The following $F_0,D$ bound $F(0)$ and $\sum_{k\ge1}F(k)$ from above.

| $a$ | $L_0$ | $K_0$ | $F_0$ | $D$ |
|---:|---:|---:|---:|---:|
| 13,100,000,000 | 55 | 40 | 17.411289 | 203.119716 |
| $H$ | 100 | 65 | 34.370621 | 782.177905 |
| $H/256$ | 93 | 60 | 30.612047 | 627.412119 |

Here are the finite rational checks to reproduce the table. For $0\le k<K_0$ form

$$
\widehat F(k)=10^{-6}\left\lceil10^6\left(2^{-k}
 +\max\left(\frac{3a}{2^{L_0+1}},\max_{1\le L\le L_0}U(k,L)\right)\right)\right\rceil.
$$

The first term in the maximum covers all $L>L_0$. Take $F_0=\widehat F(0)$ and $D=1/50+\sum_{k=1}^{K_0-1}\widehat F(k)$. For the infinite tail use $\min(x,y)\le x^{2/5}y^{3/5}$ and $(3/2)^5<3^2$ to get

$$
F(k)\le2^{-k}+3(a^2c^3 2^{-3k})^{1/5}.
$$

In all three rows $a^2c^3 2^{-3K_0}<2^{-45}$. Since $2^{-3/5}<2/3$, the tail starting at $K_0$ is below $2^{1-K_0}+9/512<1/50$. Apply (14) to the exact function, using the rounded bounds only for the final sums.

Using the fixed side in (12) and $k=0$ gives $3d<S\le mF_0$. The first two rows prove the respective lower bounds 365,605,698 for the Farey pairs and 185,206,618 for arbitrary $h,t$.

## 7. On each side of the mean window sum

Now take $t=\lfloor hp/q\rfloor$, $\theta=\{hp/q\}$ and put

$$
\log_2(Y_i/X_i)=-b_i+\eta_i,\qquad
\eta_i=\theta+\frac{E_i-(h/q)g}{\ln2},\qquad
|\eta_i-\theta|\le\tau:=g/\ln2<1/q.
$$

Here $E_i$ is the sum of corrections over the $h$ odd inputs of the window, including for nonzero $b_i$. Since $1/q\le\theta\le1-1/q$, all $0<\eta_i<1$. In the order $i\mapsto i+h$, descents occur precisely at $b_i>0$ and ascents at $b_i\le0$. The permutation may have several components. Define

$$
m_\pm=\#\{i:\pm b_i>0\},\qquad U_*=\sum_i H/\max(X_i,Y_i).
$$

As $S=\sum_i H/Y_i$, we have $0\le S-U_*\le m_+$.

Use integer levels $k_i=\lfloor\log_2(X_i/H)\rfloor\ge0$. A negative $b_i$ raises the level by at least one. A zero never lowers it. The chronological block ending at $b_i<0$ contributes at most $F(k_{i+h})$ to $U_*$. This is at most the sum of $F(j)$ over the upward crossings $k_i<j\le k_{i+h}$.

Every integer boundary is crossed equally often upward and downward because the shift permutes the indices. Thus the total bound for the negative blocks is at most the sum over downward crossings. For a positive block of upper level $k=k_i$ add its own weight to the cost of its downward crossings. By (14) this costs at most

$$
F(k)+\sum_{j=1}^k F(j)\le D.
$$

Hence $U_*\le m_+D$ and $3d<S\le m_+(D+1)$. The second table row gives $m_+\ge8127996$. Apply the same result to $q-h$. Exceeding the mean on a complementary window means falling below the mean on the original one.

## 8. Separate sign counts at the Farey shift

For the first Farey pair $t=\lfloor hp/q\rfloor$ and $hp-qt=1$. The shift is coprime to $q$, and $\sum_i\eta_i=\sum_i b_i=1$. Start at the minimum and read $i_j=i_0+jh\bmod q$. Set

$$
P_j=-\sum_{r=0}^{j-1} b_{i_r},\qquad
\Phi_j=\sum_{r=0}^{j-1}\eta_{i_r}.
$$

Then

$$
\log_2(X_{i_j}/X_{i_0})=P_j+\Phi_j,\qquad
0=\Phi_0<\cdots<\Phi_q=1.
$$

By minimality and integrality, $P_j\ge0$ for $j<q$ and $P_q=-1$. Each chronological block ending at a nonzero $b_{i_j}$ therefore costs at most $F(\max(P_j,P_{j+1}))$ in $U_*$. This holds also on the last edge since its upper level is nonnegative.

The level increment is exactly $-b$. Each positive integer boundary has as many upward as downward crossings. Boundary zero has just one downward crossing, on the last edge. We can now bound all descents by way of the ascents. A descent with a positive upper level costs at most the sum of $F$ at the positive boundaries crossed. A descent from zero can occur only on the last edge and costs at most $F_0$. Include each ascent's own cost as in Section 7 and use (14) to obtain

$$
U_*\le m_-D+F_0.
$$

Comparison with $S=\sum H/X_i$ costs at most $m_-+1$. Each negative term costs at most one and the zeros together cost less than $qa/H<1$ by (12). Hence

$$
3d<S\le m_-(D+1)+F_0+1.
$$

Together with $S\le m_+(D+1)$ from Section 7, now using the first table row, this proves $m_+,m_-\ge31185947$.

Both signs occur. After deleting zeros in the order $i_j$, the first sign is negative and the last is positive by the conditions on $P$. Let $R$ be the number of maximal runs of each sign. The upper levels in a run of ascents are strictly increasing and positive. In a run of descents they strictly decrease, with a zero upper level possible only in the final run. Thus $U_*\le2RD+F_0$.

Also $S-U_*=\sum_{b_i>0}(H/Y_i-H/X_i)$. In each run of descents restore the intervening zero positions in this sum, retaining their signs. The resulting sum telescopes to at most one. The total absolute contribution of the restored positions is less than $qa/H<1$. Therefore

$$
3d<S\le R(2D+1)+F_0+1,\qquad R\ge15631263.
$$

Complementation reverses the order and signs up to a rotation, giving the same bounds for the other Farey pair.

## 9. Local minima for every step size

Let $R_h$ count the strict local minima across all cycles of $i\mapsto i+h$. Now use actual heights, retaining every zero $b_i$. Each component consists of alternating strictly ascending and descending runs, including one run of each type for a two-cycle. There are $R_h$ runs of each type in total.

An ascent increases the base-two logarithm of the state by at least $\theta-\tau$ and a descent decreases it by at least $1-\theta-\tau$. Sum from the minima in both directions using geometric series. Counting each minimum once and allowing an overcount at maxima gives

$$
3d<S\le R_h\left(1+\frac1{2^{\theta-\tau}-1}+
                    \frac1{2^{1-\theta-\tau}-1}\right). \tag{15}
$$

The parenthesis is symmetric about $1/2$ and convex. On $[1/4,3/4]$ the endpoint bound is less than $1+16/3+3/2$, using $2^{1/4-\tau}>19/16$ and $2^{3/4-\tau}>5/3$. This gives more than 800 million minima. On $[1/256,1-1/256]$ the parenthesis is less than 405 by $2^{1/256-\tau}>1+1/400$ and $2^{255/256-\tau}>4/3$. These comparisons follow from $\tau<10^{-10}$, $2/3<\ln2<3/4$ and fourth powers of the rational bounds.

It remains to treat $0<\theta<1/256$, since replacing $h$ by $q-h$ preserves minima. At $b_i=0$,

$$
H(Y_i-X_i)/Y_i\le H(\theta\ln2+g)<H/256.
$$

Use the third table row in Section 6. In each ascending run every negative $b_i$ raises the logarithmic height by more than one. The upper integer levels of these transitions are positive and strictly increasing. Their combined contributions to $U_*$, including the zeros assigned in chronological order, are at most $D$.

In a descending run the $j$-th transition from the end, numbered from one, has upper logarithmic height at least $j(1-\theta-\tau)>127j/128$ above $\log_2 H$. For $j\le128$ its integer level is at least $j-1$. For larger $j$ it is at least $\lfloor j/2\rfloor$. Thus these blocks cost at most

$$
F_0+D+2\sum_{k\ge64}F(k)\le F_0+D+2/50
$$

by the tail estimate with $K_0=60$. Finally $S-U_*$ telescopes on each full descent from maximum to minimum to a value at most one. It follows that

$$
3d<S\le R_h(2D+F_0+1+2/50),\qquad R_h\ge4948142.
$$

Equivalently, each minimum corresponds to two successive windows with $A_{i-h}>hp/q>A_i$ in the unfolded exponent sequence. For $2h>q$ these windows can overlap on the circle.

## Sources and scope

* [C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf), Journal of Integer Sequences 26 (2023), 23.3.5, Corollary 29, and [D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0) provide context for this length. The [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf) concerns Hercher's Theorem 21.
* [J. C. Lagarias, *Ternary expansions of powers of 2*](https://arxiv.org/html/math/0512006v4#S2.E24), Journal of the London Mathematical Society 79 (2009), Lemma 2.2(1), supplies the Diophantine input for the asymptotic consequence of (10). See also [J. Simons and B. de Weger](https://doi.org/10.4064/aa117-1-3), Acta Arithmetica 117 (2005), Theorem 3, for local-minimum bounds.
* The [Armstrong research notebook](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/questions/rotation-distance-growth.md) asks for a growing lower bound on the minimum shift distance of the **exponent word**. Its [largest-letter reduction](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/largest-letter-rho-reduction.md) also uses variation at mismatches.
* Related rStation manuscripts include [22](https://rstation.ai/problems/collatz/papers/22) on sparse window defects and local separation, [24](https://rstation.ai/problems/collatz/papers/24) on plateaux in residue order, [205](https://rstation.ai/problems/collatz/papers/205) on changed factors, [216](https://rstation.ai/problems/collatz/papers/216) and [218](https://rstation.ai/problems/collatz/papers/218) on shortcut mismatch counts including unit-shift asymptotics, [237](https://rstation.ai/problems/collatz/papers/237) on mechanical stretches, and [309](https://rstation.ai/problems/collatz/papers/309) on Bézout shifts. These and the notebook are AI-assisted research sources. Their online review histories are distinct from journal peer review.

The estimates here combine separation of repeated factors with a lower bound on the reciprocal sum over the whole lap. For the turn and sign counts the same blocks are bounded in chronological order and then summed in the order of the shift. The numerical tables require only small rational checks. No search over candidate cycles is used.
