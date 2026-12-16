# At least six half-period mismatches at 355,504,839,929 ordinary Collatz steps

**Theorem.** Let a positive integer Collatz cycle lie entirely at or above $H=2^{71}$. Suppose it has

$$
q=137528045312\ \text{odd operations},\qquad p=217976794617\ \text{halvings}.
$$

These counts follow from the ordinary period $355504839929$ and the floor by [High.long_counts](../../ConjectureLab/CollatzHeightPeriods.lean). Write $n=q/2=68764022656$. For the odd inputs $X_i$ and exponents $e_i$ indexed modulo $q$ we have

$$
2^{e_i}X_{i+1}=3X_i+1,\qquad e_i\ge1,\qquad \sum_i e_i=p.
$$

Then

$$
\boxed{\#\{i\bmod q:e_i\ne e_{i+n}\}\ \ge 6.}
$$

The shift is half the length of the **exponent word**. The proof uses only the two counts and the floor on the cycle. It needs no assumption about the orbits of other integers. It excludes a family of words and leaves existence at this period open.

The argument for four mismatches has two parts. The cycle product forces many small inputs into the two pairs of matching segments. Their locations restrict both segment lengths and the sizes of the two mismatches. Subtracting the affine recurrences within each pair then produces two nearly equal products of powers of 2 and 3 with integer factors. Taking their quotient cancels enough of the powers to give an odd integer of absolute value less than one.

## 1. How much reciprocal weight is required?

Set

$$
\alpha=\log_2 3=1+\beta,\quad g=p\ln 2-q\ln 3,\quad \tau=g/\ln 2,\quad
d=2121888820,\quad L=10^9.
$$

We use the strict bounds

$$
d<Hg<d+1,\qquad 0<\tau<1,\qquad c_0=0.5849<\beta<c_1=0.585. \tag{1}
$$

For a rational check, evaluate $\ln 2$ and $\ln(3/2)$ using $u=(x-1)/(x+1)$ and $2\sum_{j=0}^{59}u^{2j+1}/(2j+1)$. The omitted terms are positive and sum to less than $2u^{121}/(121(1-u^2))$. Use $\ln3=\ln2+\ln(3/2)$.

Multiplication around the cycle gives

$$
g=\sum_i\ln(1+1/(3X_i)),\qquad \sum_i H/X_i>3Hg>3d. \tag{2}
$$

Call an input low if $\log_2 X_i\le\lambda=1000$ and put $\ell=\lambda+2$. All other inputs together contribute less than one to the reciprocal sum in (2) since $qH<2^\lambda$. In particular low inputs exist.

On any segment of $l$ consecutive odd inputs,

$$
\sum_{\rm segment} H/X_i\le(4/5)l+5. \tag{3}
$$

To verify (3), take five consecutive inputs with minimum at offset $u\in\{0,\ldots,4\}$. Put $V_r=3^r2^{-\lfloor r\alpha\rfloor}$ and $\epsilon=10^{-15}$. The ratio of an input to the minimum at signed distance $r$ is $V_r 2^k$ for some integer $k$, times a correction between $(1+\epsilon)^{-1}$ and $1+\epsilon$. Indeed $(1+1/(3H))^4<1+\epsilon$, including the reciprocal bound when going backwards. For $0<|r|\le4$ direct power comparisons give $1+\epsilon<V_r<2/(1+\epsilon)$. A negative $k$ would contradict minimality. Hence the weight of the five inputs is at most $(1+\epsilon)\sum_{i=0}^4 V_{i-u}^{-1}$. In order of increasing $u$ the five sums before multiplication by $1+\epsilon$ are

$$
319/81,\quad421/108,\quad557/144,\quad367/96,\quad485/128.
$$

All five resulting bounds are below 4. Split the segment into groups of five and at most four leftover inputs to obtain (3).

## 2. Cutting the word at mismatches

Mismatches come in opposite pairs, and zero mismatches would make $p$ even. Cut the word immediately after each mismatching exponent. Each segment and its opposite have equal length and agree up to their last exponent, where they differ.

We use two facts about opposite segments. First, if the half-lap exponent sum starting at a position is $p/2-u$, then

$$
\left|\log_2(X_{i+n}/X_i)-u\right|\le\tau/2. \tag{4}
$$

Indeed $n\alpha=p/2-\tau/2$, and the logarithmic correction in base two lies between 0 and $\tau$. The half-lap sum changes by $e_{i+n}-e_i$ on moving one step. It is therefore constant on a segment, including the last input. Since $u$ has fractional part $1/2$, (1) and (4) give a strict order between the two sides throughout the segment.

Second, if the segment length is $a$, its two starts are $x,y$, its two outputs are $x',y'$, and the sums of exponents are $s,s'$, then

$$
3^a(y-x)=2^{s'}y'-2^s x'. \tag{5}
$$

The common prefix gives the same additive term upon expanding both recurrences. The final powers differ but the last added 1 is also common. Thus for $A=\min(s,s')$ the quotient $(y-x)/2^A$ is an odd integer, since $x',y'$ are odd. In particular $\max(\log_2 x,\log_2 y)\ge A$.

**Two mismatches.** There is a single pair of length $n$. Choose $x<y$ and write $X=\log_2 x$. By (4) the smaller side contains a low input. If it is at offset $k$, the first $k$ exponents are common and their sum in excess of $k$ is at most $A-n$. Positive corrections give $A-n\ge X+\beta k-\lambda\ge X-\lambda$. On the other hand $u=p/2-A\le\beta n+\tau/2$. By (4)–(5),

$$
n+X-\lambda\le A\le\log_2 y\le X+\beta n+\tau,
$$

which is impossible since $(1-c_1)n>\lambda+1$.

## 3. The two pairs in the four-mismatch case

Assume exactly four mismatches. The segments in order are $S,T,S',T'$ of lengths $a,b,a,b$, with $a+b=n$. Their starting values are $x,t_0,y,z$, with base-two logarithms $X,T_0,Y,Z$. Write the sums of their exponents as $s,t,s+P,t+Q$. Here $P,Q$ are nonzero signed integers. Put

$$
\begin{aligned}
A&=\min(s,s+P)=a+E_A,& B&=\min(t,t+Q)=b+E_B,\\
u&=(P+Q)/2,& v&=(Q-P)/2,\\
M&=\max(|u|,|v|)=(|P|+|Q|)/2 .
\end{aligned}
$$

Both excesses $E_A,E_B$ are nonnegative. Since $p/2=A+B+M$,

$$
M=\beta n-E_A-E_B+\tau/2. \tag{6}
$$

The half-lap sums at $S$ and $T$ are $s+t=p/2-u$ and $t+s+P=p/2-v$, respectively. Hence (4) applies with $u$ to $S,S'$ and with $v$ to $T,T'$. By (5),

$$
\max(X,Y)\ge A,\qquad \max(T_0,Z)\ge B. \tag{7}
$$

Select any pair containing a low input. Rotate the four segments so that this pair is $S,S'$ with $x<y$. Thus $u>0$. Its last low offset, numbered from zero, occurs on $S$ by (4). Call this offset $k$ and put $w=\beta k-\ell$.

The first $k$ exponents are common. Their sum in excess of $k$ is at most $E_A$, so the low input gives

$$
E_A\ge X+\beta k-\lambda=X+w+2.
$$

From (4), (6), (7) and $\tau<1$ we deduce

$$
M\le\beta n-X-w,\qquad u\ge a+w. \tag{8}
$$

For the other segment write $P_-=\max(-P,0)$. Since $s=A+P_-$,

$$
T_0\le X+\beta a-E_A-P_-+\tau.
$$

Together with (4) and (7), this gives

$$
\begin{aligned}
 b\le B\le\max(T_0,Z)
 &\le\beta a-w+\max(v,0)-P_-\\
 &=\beta a-w+\min(u,\max(v,0)).
\end{aligned} \tag{9}
$$

The slack of 2 in $X+w+2$ absorbs $\tau+\tau/2$. The equality uses $P=u-v$ and $u>0$. In particular

$$
u\ge\max(a,n-\alpha a)+w\ge\frac{n}{2+\beta}+w
\ge\frac n{2+c_1}-\ell>\lambda. \tag{10}
$$

By (4) and $\log_2 X_i\ge71$, **the larger side contains no low input**. This applies separately to every pair containing a low input.

## 4. Only one pair can contain low inputs

There are one or two such pairs. For each take the prefix of its smaller side through the last low offset $k_i$, and put $w_i=\beta k_i-\ell$. These prefixes cover all low inputs. Let $K=\sum_i(k_i+1)$ be their total length. Equations (2) and (3) imply

$$
3d<(4/5)K+11,\qquad K>7.9L,\qquad
\sum_i w_i>c_0(7.9L-2)-2\ell>4.6L. \tag{11}
$$

Suppose both pairs contain low inputs. In the original orientation the lower bounds from (8) read $|u|\ge a+w_1$ and $|v|\ge b+w_2$. Indeed starting with the second pair replaces $u$ by $v$ or $-v$. Likewise $E_A\ge w_1+2$ and $E_B\ge w_2+2$, independently of orientation. From (6),

$$
n+w_1+w_2\le |u|+|v|\le2M\le2\beta n-2(w_1+w_2).
$$

This contradicts (11) because $(2c_1-1)n<3\cdot4.6L$. Hence exactly one pair contains low inputs. Keep the orientation of Section 3 for that pair, so $w>4.6L$.

## 5. Bounds for the two mismatches

From (8)–(9) we have $a+w\le M$ and $n-\alpha a+w\le M$. Comparing each with $M\le\beta n-w$ yields

$$
23L<\frac{(1-\beta)n+2w}{1+\beta}\le a\le\beta n-2w<32L.
$$

Thus $b>a$. Equation (10) gives $u>31L$. Also (9) implies

$$
\max(v,0)\ge n-\alpha a+w\ge(1-\alpha\beta)n+(2\alpha+1)w>24L.
$$

Consequently $v>0$ and

$$
Q=u+v\ge n-\beta a+2w\ge(1-\beta^2)n+2(1+\beta)w>59L.
$$

For example the last two numerical lower bounds use $1-(1+c_1)c_1$ and $1-c_1^2$ for the coefficients of $n$, and $3+2c_0$ and $2(1+c_0)$ for those of $w$.

Put $P_+=\max(P,0)$, $J=\min(u,v)$ and $C=B+P_+$. Now $M=\max(u,v)$, $M-P_+=v$, $Q=M+J$ and $J>24L$. It follows that

$$
C=p/2-A-v<p/2-23L-4.6L-24L<59L<Q. \tag{12}
$$

## 6. An odd integer too small to exist

By (5) and the signs of $u,v$, the numbers

$$
h=(y-x)/2^A,\qquad k'=(z-t_0)/2^B
$$

are positive odd integers. Applying (5) to both pairs, using $Q>0$, gives two exact identities

$$
\begin{aligned}
3^a h&=2^{P_+}z-2^{P_-}t_0
      =2^C k'+(2^{P_+}-2^{P_-})t_0,\\
3^b k'&=2^Q x-y.
\end{aligned} \tag{13}
$$

Here $b>a$ and $Q>C$. Therefore

$$
D=3^{b-a}(k')^2-2^{Q-C}xh
$$

is an odd integer. By (13),

$$
3^aD=-yk'-2^{Q-C}x(2^{P_+}-2^{P_-})t_0. \tag{14}
$$

Divide the two terms in absolute value by $2^Q x k'$. From (4),

$$
\frac{y}{2^Qx}<2^{1-v}\le2^{1-J}.
$$

For the second term use $z>2t_0$, $z/t_0\ge2^{v-\tau/2}$ and $v-P_-=J$. This gives

$$
\frac{|2^{P_+}-2^{P_-}|t_0}{2^C k'}
=|1-2^{-P}|\frac{t_0}{z-t_0}
<2^{P_-+2-v}=2^{2-J}.
$$

In particular the argument covers either sign of $P$. Since $k'<2^Q x/3^b$,

$$
\begin{aligned}
|D|&<2^{4-J}\frac{2^Q x k'}{3^a}\\
   &<2^{4-J+2X+2Q-\alpha n}.
\end{aligned}
$$

But $2Q-J=2M+J\le3M$. By (8) and (11) the exponent is bounded above by

$$
4+2X+3M-\alpha n
\le4+(2\beta-1)n-X-3w
<4+(2c_1-1)n-3\cdot4.6L<0.
$$

Thus $|D|<1$, contradicting oddness. This rules out four mismatches and completes the proof.

## Checks and related work

The [short arithmetic verifier](verify_half_exclusion.py) checks the logarithmic enclosures, the five-input sums and the rational comparisons. It does not construct the very large powers in (13)–(14). No search over exponents or initial values is needed.

* The [Armstrong research notebook on the half-period approximation law](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-s-unit-approximation-law/README.md) already uses two pairs of common prefixes to derive approximations involving powers of 2 and 3. Its [finiteness argument](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-period-four-mismatch-finiteness/README.md) invokes Ridout's theorem and gives no explicit length cutoff. For the counts here, the reciprocal sum forces (11), making the quotient argument (14) effective.
* The [rStation manuscript 250](https://rstation.ai/problems/collatz/papers/250) concerns a half-period of the shortcut parity word. Here the shift acts on the list of odd-step exponents. The notebook and rStation manuscript are AI-assisted research sources, cited separately from journal publications.
* For the period and height context see [C. Hercher, *There are no Collatz m-cycles with m ≤ 91*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf), Journal of Integer Sequences 26 (2023), Corollary 29, the [corrigendum to Theorem 21](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf), and [D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*](https://doi.org/10.1007/s11227-025-07337-0), Journal of Supercomputing 81 (2025).
