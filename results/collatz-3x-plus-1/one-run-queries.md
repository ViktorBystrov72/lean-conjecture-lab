# The exact bit query order for one odd run

Assume that a positive $n$-bit integer $x$ reaches 1 and that the input parities strictly before its first visit have at most one run of ones for the shortcut map $T(2v)=v$, $T(2v+1)=3v+2$. The decoder is given $n$ in binary and can request individual bits of $x$, numbered from 1 at the most significant end. Write $t$ for the number of shortcut steps, $d$ for the number of odd inputs and $D=t+d$ for the ordinary time.

**Theorem.** For arbitrary starting parity the minimum worst-case number of deterministic bit queries for the exact clocks is
$$
                     \log_2\log_3 n+O(1).
$$
Two intervals of positions fixed by $n$ and at most two additional individual queries suffice. All queried positions are $O(1+\log n)$, and all computations cost $\operatorname{poly}(1+\log n)$ bit operations. The lower bound holds even for just one of $t,d,D$ and the promise of exactly one run. This result uses only elementary approximation and arithmetic.

With the [linear-form estimate of Prefix clocks, §3](prefix-clocks.md), there is also a simpler layout using the first $O(1+\log(1+\log n))$ bits and **one** additional bit. Even if all positions must be selected before reading any answers, $O(1+\log(1+\log n))$ bits suffice. The question of matching this order for a single contiguous prefix at arbitrary starting parity is separate.

## 1. A rational expansion with an unknown cutoff

Write $\ell(z)$ for bit length, $\gamma=\log_2 3$ and $\alpha=\gamma-1$. Let $z$ be the odd part of $x$ and put $m=\ell(z)$. The zero-run case is $x=2^{n-1}$, with $m=1$. Otherwise the word from $z$ is $1^a0^b$, with $a\ge1$, $b\ge3$. By the [run identity](prefix-clocks.md),
$$
 z=2^a(2^b+1)/3^a-1
    =\left\lfloor 2^{a+b}/3^a\right\rfloor,\qquad
 m=\ell(z)=a+b-\lfloor\gamma a\rfloor .
 \tag{1}
$$
In fact the unrounded leading term exceeds $z$ by $1-(2/3)^a\in(0,1)$, and $\gamma a$ is irrational. Since $a\le m\le n$, we have $b=m+\lfloor\alpha a\rfloor<2n$. The divisibility $3^a\mid 2^b+1$ gives $b$ odd and $3^{a-1}\mid b$ by $\nu_3(2^b+1)=1+\nu_3(b)$. Put
$$
 G=1+\lfloor\log_3(2n)\rfloor,\qquad
 \theta_a=2^{\lfloor\gamma a\rfloor}/3^a=2^{-\{\gamma a\}} .
$$
Thus $1\le a\le G$ and $1/2<\theta_a<1$. In particular
$$
 \frac{x}{2^n}=\frac{\lfloor 2^m\theta_a\rfloor}{2^m},
 \qquad t=n+\lfloor\gamma a\rfloor,\quad d=a.
 \tag{2}
$$
The binary digits of $x$ are the first $m$ fractional digits of $\theta_a$ followed by zeros, and digit $m$ is 1. The clocks are independent of the unknown cutoff $m$.

We will use two consequences of (2).

* Reading $p$ leading bits, with integer value $w$, handles all cutoffs $m\le p$ as a single candidate $w2^{n-p}$. Its odd part is the result of stripping the trailing zeros of $w$. If this part is 1, return $(t,d)=(n-1,0)$ when taking this candidate. Otherwise its run length is $\nu_2(z+1)$.
* For a possible label $a$ and an index $i$, let $j$ be the first position greater than $i$ with digit 1 in $\theta_a$. Every truncation of this label with $m>i$ retains digit $j$, because its last retained digit is 1. All starts with cutoff at most $i$ have a zero there. If $j>n$, the longer truncation is impossible. Such a $j$ satisfies $j-i\le\lceil\gamma a\rceil$ since the fractional part of $2^i\theta_a$ is at least $3^{-a}$.

For the lower bound, take each $1\le a\le \lfloor\log_3 n\rfloor$ and $b=3^a$. These parameters satisfy (1) by lifting, give $z>1$ with first-visit word $1^a0^b$, and $m\le b\le n$. Multiplying by $2^{n-m}$ gives $n$-bit starts with distinct $t$, distinct $d$ and distinct $D$. Each binary query tree distinguishing them has worst-case depth at least $\log_2\lfloor\log_3 n\rfloor$.

## 2. Two predetermined windows

Choose relatively prime integers $l,q$ by Dirichlet approximation, with
$$
       1\le q\le 256G,\qquad \eta=|q\gamma-l|<1/(256G).
$$
Such an approximation follows by putting the $256G+1$ fractional parts of $j\gamma$, $0\le j\le256G$, in $256G$ equal intervals and reducing the resulting fraction. Define the rational
$$
       \Delta=1-2^{-\eta}
              =\frac{|3^q-2^l|}{\max(3^q,2^l)} .
$$
We have $1\le l\le 2q$, $2^{-2q}\le\Delta<1/(256G)$ and $\eta/2\le\Delta\le\eta$. The first lower bound uses the distinct integral powers, the second follows by concavity on $0\le\eta\le1$. In particular $q\ge5$.

Read the first $p=\ell(q)+4$ bits, or the full input if shorter. For longer cutoffs retain the labels $1\le a\le G$ satisfying
$$
                        \lfloor 2^p\theta_a\rfloor=w .
 \tag{3}
$$
All such labels have the same residue modulo $q$. Indeed, their values $\{\gamma a\}$ differ by at most $3\cdot2^{-p}$, using the derivative of $-\log_2 z$ on $[1/2,1]$. Each is within circular distance $1/(256q)$ of $al/q\bmod 1$. Two distinct residues on this rational grid have circular distance at least $1/q$. The triangle inequality proves the assertion.

If $q>G$, there is at most one remaining label. Use its first 1 after $p$ as in §1 to decide between it and the short candidate. If no label remains, take the short candidate.

Suppose now $q\le G$. Set
$$
 J=\lceil G/q\rceil,\qquad
 s=\left\lfloor\log_2(1/(4J\Delta))\right\rfloor,\qquad
 h=\lceil\log_2 J\rceil+6,\quad f=s+h .
$$
Read the $h$ digits in positions $s+1,\ldots,f$. If $f\ge n$ one may omit this window, since the longer labels $a>q$ below will be impossible. From $J\le2G/q$ and the bounds on $\Delta$ we get
$$
 s\ge \lfloor\log_2(32q)\rfloor=p,\qquad
 f\le 2q+5,\qquad
 4J\Delta\le 2^{-s}<8J\Delta,\quad 2^{-f}<\Delta/8.
 \tag{4}
$$

The second windows of the **untruncated** $\theta_a$ satisfying (3) are all distinct. For two distinct labels $a,a'$, write $|a-a'|=jq$ with $1\le j\le J$. Their phases $\{\gamma a\},\{\gamma a'\}$ have circular distance $j\eta<1/2$. The first-window test already puts their ordinary distance below $1/2$, so the latter also equals $j\eta$. On $[0,1]$ the absolute derivative of $2^{-z}$ is between $1/4$ and 1, giving
$$
       \Delta/4\le |\theta_a-\theta_{a'}|
                     \le 2J\Delta\le 2^{-s}/2 .
$$
If their windows were identical the difference would be within $2^{-f}$ of a multiple of $2^{-s}$. This contradicts (4).

For $a>q$ every legal cutoff satisfies
$$
             m=b-\lfloor\alpha a\rfloor\ge 3^{a-1}-a
                     \ge 3^q-(q+1)>2q+5\ge f .
$$
All these labels must therefore match the entire second window. At most one such label survives. The residue condition from (3) also leaves at most one label $a_0\le q$ with $m>p$. Its second window could have been truncated.

If a label $a>q$ survives, every possible start with a **different label** has cutoff at most $f$. Otherwise that label too would have matched the untruncated second window, contradicting distinctness. Query the first 1 of $\theta_a$ after $f$ to decide whether this label is correct. If it is absent or rejected, the only alternatives are $a_0$ with $m>p$ and the short candidate from §1. The first 1 of $\theta_{a_0}$ after $p$ distinguishes these when $a_0$ exists. No validity test of the omitted digits is needed under the promise.

For $q\le G$ the query count is at most $p+h+2\le\log_2 G+O(1)$ since $qJ\le2G$. For $q>G$ use $q\le256G$. This proves the upper bound.

All operations can be performed with integers. To find $l,q$ one may enumerate $q\le256G$, $l\le2q$, testing
$$
        2^{256Gl-1}<3^{256Gq}<2^{256Gl+1}.
$$
This takes polynomial time in $G$, with $O(G^2)$-bit operands. Compute $\lfloor\gamma a\rfloor=\ell(3^a)-1$, use rational comparisons for $s$ and use integer division for all requested digits of $\theta_a$. Every digit position is $O(G)$ by (4) and §1. A full-input branch requires only $n\le p$ bits, and the short candidate is represented by $w$ and a shift. Thus all computation, including the enumeration of the $G$ labels, is polynomial in $1+\log n$.

## 3. One window and one additional query

Apply the [separation estimate](leading-prefix-clocks.md) with $r=1$, $k=1$ and the above $G$. The centers $\theta_a$ have the form $2^{\lfloor\gamma a\rfloor}3^{-a}$ with $y=1$. Their log differences are all less than one in absolute value. Thus $p=p_*(1,G,1)=O(1+\log G)$ already makes (3) unique, because sharing $p$ digits would force a base-two log difference below $3\cdot 2^{-p}$. As usual use all digits if $p\ge n$. The first 1 after $p$ of the remaining $\theta_a$ gives the sole additional query by §1.

**Nonadaptive variant.** It suffices to prepare this last query for each prefix compatible with a short cutoff $m\le p$. There is one power-of-two prefix. For every other such prefix (1) gives $b<2p$, hence $a\le 1+\lfloor\log_3(2p)\rfloor$. For fixed $a$, the interval $1\le b-\lfloor\alpha a\rfloor\le p$ has $p$ integer points, and $b$ must be an odd multiple of $3^{a-1}$. Thus the number of possible short prefixes is at most
$$
 1+\sum_{a=1}^{1+\lfloor\log_3(2p)\rfloor}
            \left(1+\frac{p}{2\cdot3^{a-1}}\right)
 \le \tfrac34 p+O(1+\log p).
$$
Generate these prefixes before reading the input. For each having a long alternative by (3), include its extra position from §1 if that position is at most $n$. All other prefixes either determine the long label directly or force the short candidate. This uses at most $7p/4+O(1+\log p)$ predetermined queries and polynomial time in $1+\log n$. Together with §1 this determines the order of the nonadaptive query complexity.

## 4. How often the odd-start prefix obstruction occurs

For odd starts the [one-run construction of Prefix clocks, §6](prefix-clocks.md) works in every sufficiently long interval of bit lengths, with precision measured in terms of the interval length. Let $A\ge U$ be positive integers, set $H=\lfloor\log_3(U/2)\rfloor$ and suppose $H\ge64$. Choose $1\le h\le H$ and $j\in\mathbb Z$ with $|\eta|=|\alpha h-2j|<2/H$ by Dirichlet approximation. Select a length
$$
             n\in[A,A+U),\qquad n\equiv3^h-2j\pmod{2\cdot3^h}.
$$
This is possible since the modulus is at most $U$. Now $n$ and $u=n+2j$ are odd, $3^h\mid u$, and the two one-run parameter pairs $(1,n)$ and $(h+1,u)$ are legal by lifting. The normalized values after division by $2^{n-1}$ differ from $4/3$ and $(4/3)2^{-\eta}$ by at most $2^{1-n}$, respectively. Both are within $7/H$ of $4/3$. Since its distance to $2^{-p}\mathbb Z$ is $2^{-p}/3$ for $p=\lfloor\log_2 H\rfloor-6$, the two starts have $n$ bits, share the first $p+1$ bits and have different clocks.

In particular for any fixed $\beta>0$ there is a length requiring $\log_2\log_3 A-O_\beta(1)$ leading bits in every interval $[A,A+\lfloor A^\beta\rfloor)$ for large $A$, by using $\min(\beta,1)$. This lower bound concerns a contiguous leading segment. The unrestricted-parity query lower bound in §1 holds at every sufficiently large length.

### Two runs and odd starts at every sufficiently large length

At every sufficiently large $n$ there are also $\gg\log n$ different labels among **odd** $n$-bit starts with exactly two runs. Consequently the query lower bound of §1 holds under this promise too.

Take $1\le a\le H=\lfloor\log_3(n/6)\rfloor$ and an odd multiple $b$ of $3^a$ in $[n/3,2n/3]$, possible by the step size $2\cdot3^a\le n/3$. The odd one-run start $z$ from (1) satisfies $z\equiv-1\bmod3$ since $\nu_3(2^b+1)\ge a+1$. Let $l=\lfloor\alpha(a+1)\rfloor$ and keep the choices for which $c=n+l-b$ is even. Then $c\ge n/3$, and
$$
              x=\frac{2^{c+1}z-1}{3}
$$
is odd with first-visit word $10^c1^a0^b$.

In fact $x$ has $n$ bits. With $Y=2^{n+l}(2/3)^{a+1}$ we have $0<Y-x<2^{c+1}$. The ratio $2^{1-n}Y$ lies strictly between 1 and 2 and is at distance at least $3^{-(a+1)}$ from 1 by its denominator. The normalized error is less than $2^{2+l-b}<3^{-(a+1)}$ for all large $n$ uniformly in these choices, since $l,a=O(\log n)$ and $b\ge n/3$.

The integers $\lfloor\alpha(a+1)\rfloor$ pass through an interval of $\gg H$ consecutive values as $a$ ranges from 1 to $H$, because $0<\alpha<1$. Requiring $l\equiv1-n\bmod2$ keeps $\gg H$ choices of $a$. They have distinct values of $d=a+1$, $t=n+l+a+1$ and $D=t+d$. This proves the lower bound.


## 5. Querying bits in the reference decoder

The [program](verify_run_queries.py) exposes `one_run(n, bit)`.
It calls the supplied function once per observed position. The result
contains the clock and the ordered list of those positions. It may stop
early in the first window. As soon as at most one untruncated label
remains, the short candidate and the surviving label suffice. If the
short candidate fails its run check or both clocks agree, the extra
query is unnecessary. Otherwise apply the first-one test at this
shorter cutoff. The same two predetermined windows still suffice.

Here is the minor variant used to choose $q$. Set $M=512G$,
$u=2\ell(M)+4$, and use the [integer logarithm](prefix-clocks.md)
to compute $g$ with $|g/2^u-\gamma|\le2^{1-u}$. Take the last
continued-fraction convergent $l/q$ of $g/2^u$ with $q\le M$.
If it is the rational itself the approximation error to the rational
is zero. Otherwise $|qg/2^u-l|$ is less than the reciprocal of the
next denominator, hence less than $1/M$. It follows that
$|q\gamma-l|<1/M+2M/2^u<1/(256G)$. Allowing twice the denominator
bound of §2 costs at most one extra bit in the first window.
For the first one after position $i$, divide $3^a$ by the remainder
of $2^{i+\lfloor\gamma a\rfloor}$ modulo $3^a$. The bit length of
the integer quotient is exactly the distance to that one since the
ratio cannot be a power of two.

For $e=2^{160}$ consider $x=(2^e-1)/3$. Its $n=e-1$ bits alternate
starting with 1. The equation $3x+1=2^e$ proves the promise and
the predicted ordinary time $e+1$ independently. Supply just the
first nine digits, without constructing $x$.

~~~console
$ python3.13 -B verify_run_queries.py 1461501637330902918203684832716283019655932542975 0x155 --runs 1
under the run promise: shortcuts=1461501637330902918203684832716283019655932542976, odd=1, ordinary=1461501637330902918203684832716283019655932542977
bits read=9, positions=(1, 2, 3, 4, 5, 6, 7, 8, 9)
~~~

A second example skips bit 4. The full start supplied for validation
does not answer any queries of the decoder.

~~~console
$ python3.13 -B verify_run_queries.py 14 0x6 --runs 1 --bit 5=0 --check 12288
verified: shortcuts=17, odd=2, ordinary=19
bits read=4, positions=(1, 2, 3, 5)
~~~

See [tests](test_run_queries.py) and the [two-run extension](adaptive-runs.md).
