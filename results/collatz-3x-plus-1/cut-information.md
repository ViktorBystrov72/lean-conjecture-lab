# How much of a starting integer is lost at a Collatz cut?

Take $T(2a)=a$, $T(2a+1)=3a+2$. Continue the map through 1.
Sample $x$ uniformly in an arbitrary interval $I=(A,A+N]$ of positive
integers, $A\ge0$, $N\ge2^p$, $p\ge1$. Suppose we are given the two
quantities
$$
 J=\sum_{i=0}^{p-1}(T^i x\bmod2),\qquad Y=T^p x .
$$
This fixes the entire future. How many more bits suffice to reconstruct
$x$? The elementary answer is a sharp normal transition, with a decoder
that uses just integer division. A second result below gives a finer
entropy expansion using ternary mixing.

Set $\gamma=\log_2 3$, $\sigma=1-\gamma/2$, and let $\Phi$ denote the
standard normal distribution function. Use base-two entropies throughout.
The statements in this note concern a fixed cut, with no assumption of
eventual arrival. They do not give the forward values $J,Y$ from $x$.

## 1. One division attains the recovery threshold

Allow a message from an alphabet of size $h\ge1$, and a list of $L\ge1$
possible starts after seeing $J,Y$ and the message. Both integers can
depend on $p$. An encoder may use the whole input and a decoder may
know the interval. Define
$$
 z=\frac{\log_2(hL)-\sigma p}{(\gamma/2)\sqrt p}.
$$
**Theorem 1.** The supremum of success probabilities over all encoders
and decoders, and the success probability of the following explicit
rule, both equal
$$
                  \Phi(z)+O\left(\frac{\log(2p)}{\sqrt p}\right).
                  \tag{1}
$$
The constants are absolute and the error uniform. Send $r=x\bmod h$,
$0\le r<h$. Output
$$
 \widehat x-kh,\qquad
 \widehat x=r+h\left\lfloor\frac{2^pY-3^Jr}{3^Jh}\right\rfloor,
 \qquad 0\le k<L.                                      \tag{2}
$$
Nonpositive or out-of-interval entries may be discarded. In particular
the same formula applies to a fixed number of low binary digits by
taking $h$ a power of two.

With $L=1$ let $M_h(x)$ be the number of positive starts in the sampling
interval sharing all of $J,Y,x\bmod h$. Then
$$
 \Pr(M_h=1)=\Phi(z)+O\left(\frac{\log(2p)}{\sqrt p}\right).
 \tag{3}
$$
For instance the threshold with a single answer is
$\sigma p=(1-\tfrac12\log_2 3)p$ bits with a window of order $\sqrt p$.
To have success tending to one it is necessary and sufficient that
$z\to+\infty$. The same optimum (1) holds if the object to guess is
the entire length-$p$ parity word. Given it and the observations, the
integer is unique by (4) below.

## 2. The two finite inequalities

For $w_i=T^i x\bmod2$, $0\le i<p$, write
$$
 C_w=\sum_{i:w_i=1}2^i3^{\sum_{l>i}w_l},\qquad B_w=2^{-p}C_w .
 \qquad 2^pY=3^Jx+C_w.                               \tag{4}
$$
Every length-$p$ binary word corresponds to one residue class of $x$
modulo $2^p$. This follows by solving (4) modulo $2^p$, as $3^J$ is
odd, and then checking the parities inductively by reduction modulo two.
In particular every event on words has probability at most twice its
probability for independent fair bits. For a fair word
$\mathbb E B_w=p/4$, by the two equally likely updates $b\mapsto b/2$
and $b\mapsto(3b+1)/2$. Also
$$
 \sup_p \mathbb E\sqrt{B_w}<\infty,                    \tag{5}
$$
since the multiplier on the square-root moment is at most
$(1+\sqrt3)/(2\sqrt2)<1$ with additive term at most $1/(2\sqrt2)$.
Both moment bounds up to a factor of two hold on $I$.

Put $D_j=2^p/3^j$, $R_j=D_j/h$. By (4) the upper estimate
$2^pY/3^J$ exceeds $x$ by the nonnegative displacement $D_JB_w$.
More precisely (2) gives
$\widehat x=x+h\lfloor R_J B_w\rfloor$. Thus the list is correct
exactly when $B_w<L/R_J$. For every real $s\ge0$,
$$
 \Pr(\text{failure of (2)},\ p-\gamma J-\log_2(hL)\le-s)
                       \ll 2^{-s/2}.                 \tag{6}
$$

Conversely, at fixed $J=j$, $0\le C_w/3^j<2^p$ implies
$2^pY/3^j\in(A,A+N+2^p]$. The number of possible $Y$ is at most
$3N/D_j$, since $N\ge 2^p$. Each allows at most $hL$ correctly
identified starts under any deterministic list rule. Randomness cannot
improve this bound by conditioning on the random coins. Summing the
geometric progression over eligible $j$ gives
$$
 \Pr(\text{success of any rule},\ p-\gamma J-\log_2(hL)\ge s)
                       \le (9/2)2^{-s}.              \tag{7}
$$
These bounds allow arbitrary descriptions of the input in the message,
including information about its future.

The law of $(2J-p)/\sqrt p$ differs from the standard normal distribution
function by $O(\log(2p)/\sqrt p)$ uniformly. Indeed one may omit the
last $l=\min(p,\lceil 2\log_2(2p)\rceil)$ bits. The preceding word is
within $2^{p-l}/N$ in variation of a fair word by counting periods.
The omitted count changes $2J-p$ by at most $l$ relative to the centered
shorter count, and the usual binomial normal approximation gives the
claim. For $N$ divisible by $2^p$ the full word is fair.
Combining (6)–(7) at $s=4\log_2(2p)$ proves (1).

A singleton fiber can always be recovered, giving the upper bound
in (3). On the event in (6) specified by the count, with $L=1$,
every fiber of size greater than one gives a conditional error at
least $1/2$ for any one answer. The count condition is constant on
each fiber, so (6) bounds their **whole** mass there by $O(2^{-s/2})$.
This proves (3). More generally $\Pr(M_h\le L)$ is bounded above
by the optimum in (1). For $L\ge2$ apply (6) at list length
$\lfloor L/2\rfloor$ to bound the mass of $M_h>L$ on the favorable
counts. The conditional failure there is at least $1/2$ on each such
fiber. This constant factor in the list length changes the right side
of (1) by $O(1/\sqrt p)$, giving the same formula for $\Pr(M_h\le L)$.

## 3. Multiplicity and the fluctuations of information

**Theorem 2.** Uniformly over the same intervals and all $h$,
$$
 \log_2 M_h=(p-\gamma J-\log_2 h)_++E,\qquad
                \mathbb E|E|^q\ll_q(\log(2p))^q\quad(q>0).
                                                        \tag{8}
$$
In particular if $(\log_2 h-\sigma p)/((\gamma/2)\sqrt p)\to b$
with $b$ finite, then
$$
 \frac{\log_2 M_h}{(\gamma/2)\sqrt p}
      \ \Longrightarrow\ (Z-b)_+,\qquad Z\sim\mathcal N(0,1),
                                                        \tag{9}
$$
with convergence of every fixed positive moment. At $h=1$,
$(\log_2 M_1-\sigma p)/((\gamma/2)\sqrt p)$ tends to a standard
normal. The same statement holds after centering at
$\sigma p-\log_2 h$ whenever that quantity divided by $\sqrt p$
tends to positive infinity.

To prove (8), fix $J=j$. For the lower tail at distance $s>0$
only $R_j>1$ matters. At most $3N h/D_j$ observed triples are
possible at this count. Fibers smaller than $R_j2^{-s}$ contribute
mass at most $3\cdot2^{-s}$ for this $j$. Summing gives
$\Pr(E<-s)\le3(p+1)2^{-s}$.
For the upper tail separate starts with $B_w>2^{s/2}$ at cost
$O(2^{-s/4})$ by (5). In each observed triple at most
$1+R_j2^{s/2}$ starts remain, since they lie in an interval of length
$D_j2^{s/2}$ in a fixed residue class. If its full size exceeds
$2^s\max(1,R_j)$, those retained constitute at most $2^{1-s/2}$
of the fiber. This proves (8) by tail integration. Centered binomial
tails, with the factor of two following (4), give the claimed moment
convergence. Since the posterior within a fiber is uniform, the mean
of $\log_2 M_h$ is the Shannon entropy of the start given the triple.
Thus at the critical value $\log_2 h=\sigma p+o(\sqrt p)$ the remaining
entropy is asymptotic to $\gamma\sqrt p/(2\sqrt{2\pi})$.

There is a simple way to extract almost the full first-order number
of hidden bits, without any assertion of efficient ranking. Within
each fiber order the starts and use rank starting at zero, reduced
modulo $2^b$. For each fixed $\varepsilon>0$ and
$0\le b\le \sigma p-\log_2 h-\varepsilon p$, this output differs
from a uniform $b$-bit string independent of the triple by
$O_\varepsilon(e^{-c_\varepsilon p})$ in total variation.
Indeed except on an exponentially small set (8) with its tail bounds
and binomial concentration give $M_h\ge 2^{b+\varepsilon p/2}$.
Each rank reduction costs at most $2^b/M_h$ in variation.
Conversely no deterministic output of length at least
$\sigma p-\log_2 h+\varepsilon p$ when $\log_2 h\le\sigma p$
can have vanishing variation, by the same size bound on support.
[Hidden parities](hidden-parities.md) gives a polynomial-time linear
construction at a smaller positive rate, with no use of these ranks.

## 4. The logarithmic term and the constant

The remainder of this note uses the joint ternary estimate
[Integer clocks](integer-clocks.md), IC (7). The extension to growing
observed moduli uses [Mixed moduli](mixed-moduli.md), MM (12).
Sections 1–3 are independent of these estimates.

Let $g_i$ be independent with $\Pr(g_i=l)=2^{-l}$, $l\ge1$, and
$S_m=\sum_{i=1}^m g_i$. On the $3$-adic integers form
$$
 B_\infty=\sum_{i\ge1}3^{i-1}2^{-S_i},\qquad
 U_m=B_\infty\bmod3^m,\qquad
 \mathcal I=\lim_{m\to\infty}(m\gamma-H(U_m)).
 \tag{10}
$$
Here $U_0$ is constant. The digits after the first $m$ terms of the
series do not enter $U_m$.

**Theorem 3.** There is an absolute $\kappa>0$ such that for
$h=2^b H_0\le e^{\kappa p}$ with $H_0$ odd and $N$ divisible by
$2^p$, uniformly in the interval location,
$$
 \begin{split}
 H(x\mid J,Y,x\bmod h)
   &= \sigma p-\log_2 h-H(\mathrm{Bin}(p-b,1/2))+\mathcal I+o(1)\\
   &= \sigma p-\log_2 h-\tfrac12\log_2\!\left(\frac{\pi e(p-b)}2\right)
                    +\mathcal I+o(1).
 \end{split}                                               \tag{11}
$$
The constant in (10) is finite and strictly positive. In particular,
revealing $h$ classes of odd modulus in this range loses $\log_2 h+o(1)$
bits of uncertainty. Revealing $b$ initial binary digits also narrows
the distribution of the unobserved part of the odd count.

### 4.1. Removing the endpoints of the interval

Let $M_h^*$ count the fiber among **all** positive integers.
For $j$ ones at positions $i_1<\cdots<i_j$,
$$
 0\le\frac{C_w}{3^j}
      =\sum_{\alpha=1}^j2^{i_\alpha}3^{-\alpha}
      \le 2^{p-j}(1-(2/3)^j).
 \tag{12}
$$
Use $i_\alpha\le p-j+\alpha-1$ and sum the geometric progression.
Hence any two starts sharing $J,Y$ differ by less than $2^{p-J}$.
Except with exponentially small probability, $J\ge p/4$ and the
sampled integer is at distance greater than $2^{3p/4}$ from both
ends of $I$. Thus $M_h=M_h^*$ apart from that exception. Both sizes
are between 1 and $2^p$ since a parity word and $Y$ determine the start.
Their mean logarithms differ by $o(1)$.

Write $x=2^b z+x_0$ with $0\le x_0<2^b$. Use $T(0)=0$.
Let $i$ be the odd count of the first $b$ steps and $y_0=T^b x_0$.
The remaining word $v$ has length $n=p-b$ and count $K=J-i$. Then
$$
             2^nY=3^{i+K}z+3^K y_0+C_v.               \tag{13}
$$
Given $x_0$, the word $v$ is uniform by the complete periods assumption.
For fixed $i,x_0,K=k$ the unconstrained fiber size is exactly the
number of length-$n$ words $v'$ of weight $k$ with
$$
 C_{v'}\equiv C_v\bmod q,\qquad q=3^{i+k}H_0 .
$$
In fact (13) solves for a unique integer $z'$ in the required class
modulo $H_0$. The branch equation forces the indicated parities.
No nonpositive integer maps to a positive integer, so the reconstructed
start is positive. This proves both directions, including even $h$.

Put $B_v=2^{-n}C_v$, now read modulo odd integers. Given $K=k$, let
$P_{n,k,q}$ be the law of $B_v\bmod q$. At the sampled residue $u$,
$$
 \log_2 M_h^*=\log_2\binom nk-\log_2 q+\log_2(qP_{n,k,q}(u)).
 \tag{14}
$$
The expectations of the first two terms together equal
$\sigma p-\log_2 h-H(\mathrm{Bin}(n,1/2))$.
The last term has conditional expectation $\log_2 q-H(P_{n,k,q})$.

### 4.2. Extra digits at the cut

Read the fair bits of $v$ from the right. The distances between
successive ones, counting the first distance from just beyond the
word, have the geometric law in (10) up to truncation at $n$.
For $k\ge1$ the unnormalized measure at $K=k$ is
$$
 \Pr(K=k,B_v\bmod q\in\cdot)
 =\sum_{s\le n}2^{-(n-s)}
   \Pr\left(S_k=s,\ \sum_{l=1}^k3^{l-1}2^{-S_l}\bmod q\in\cdot\right).
 \tag{15}
$$
The last $n-s$ bits in reverse order are forced zeros. For
$k\ge n/4$, MM (12) with $m=k$ and a fixed large exponent, say 6,
replaces this measure by its projection to $3^k$ lifted uniformly
to $q$ at $\ell^1$ cost $O(k^{-6})$. In MM write $H_0=3^vM$
with $(M,6)=1$ and take the excess ternary depth $i+v$. This
applies uniformly since
$i\le b$ and $i+\log H_0$ is at most a sufficiently small constant
times $k$. At $k<n/4$ the total probability is exponentially small.
The summed cost is $O(n^{-5})$.

This replacement changes the average entropy deficit by $o(1)$.
Indeed conditional entropy at fixed $k$ changes by at most
$H_2(\alpha_k)+\alpha_k\log_2 q$, with $\alpha_k$ the conditional
variation distance and $H_2$ binary entropy. This follows by coupling
and recording the mismatch event. Average with the original count
weights and use concavity and $\log_2 q=O(p)$. There is no division by
a small count probability in the resulting bound. When $h=1$ no such
replacement is needed.

### 4.3. A summable bound digit by digit

It remains to calculate the average deficit at $3^K$. Denote by
$D_l$ the $l$-th ternary digit of $B_\infty$, numbering the units
digit by 1. At $K\ge l$ the first $l$ digits are just those of $B_v$.
Define
$$
 a_l(n)=\sum_{k\ge l}\Pr(K=k)
        \big[\gamma-H(D_l\mid U_{l-1},K=k)\big],
 \quad a_l=\gamma-H(D_l\mid U_{l-1}).
$$
On this probability space extend the reversed bits independently
past length $n$. The chain rule identifies the required deficit with
$\sum_{l=1}^n a_l(n)$.

For $l\ge2$ IC (7), with length $l$ and projection $l-1$, says the
joint law of $S_l,U_l$ changes by $O_A(l^{-A})$ in variation when
the last digit is made independent uniform. The implied constant
covers bounded $l$. On $S_l=s\le n$ one can then sample
$K=l+\mathrm{Bin}(n-s,1/2)$ independently of the earlier bits.
Dropping $s>n$ and applying this kernel cannot increase the error.
The entropy deficit of a ternary digit is bounded by a constant
times its distance in variation from uniform, for example by
$\log t\le t-1$ applied to the likelihood ratio. Averaging conditional
distances gives the joint distance to the uniform lift, even for a
subprobability restricted to $K\ge l$. Therefore
$$
             0\le a_l(n),a_l\ll_A l^{-A}\quad(l\ge2).
 \tag{16}
$$
For each fixed $l$, $a_l(n)\to a_l$. To see this, truncate $S_l$
at a large fixed value. For bounded $s$ the law of
$l+\mathrm{Bin}(n-s,1/2)$ is within $O_{s,l}(n^{-1/2})$ in variation
of $\mathrm{Bin}(n,1/2)$ by unimodality and the maximal binomial atom.
Remove the truncation after taking the limit. Conditional entropy of
a digit is continuous under this comparison independently of the
size of the count alphabet, by recording the mismatch in the coupling.
This proves the claim. Summing (16) now gives (10)–(11), with the
binomial entropy asymptotic following from Stirling's formula.
Positivity follows already from $U_1\ne0$.

### 4.4. Consequence for a sharp recovery code

For $N$ a multiple of $2^p$, use $h=1$ in (14). There is an exact
residue statistic of the word that groups the unconstrained fibers,
namely $(j,C_w\bmod3^j)$. For each such group order all the words
lexicographically. For a desired message size $h'$ send the rank
starting at zero reduced modulo $h'$. Given $j,Y$ the group is known
from $2^pY\bmod3^j$. This rule can be implemented by enumeration and
does not require knowing $I$ at the encoder. Reading the matching
ranks in order gives the optimal truncated list size on every
unconstrained fiber, up to rounding the allocation of guesses among
the messages. In fact among $M$ consecutive ranks it recovers exactly
$\min(M,h'L)$ with $L$ guesses per message. By (12) the performance
differs from the optimum with interval information by an exponentially
small absolute error. This construction is distinct from the efficient
rounding decoder (2) and does not assert efficient ranking.
