# A local limit theorem for the sum of the odd positions at exact Collatz clocks

Let $T(2i)=i$, $T(2i+1)=3i+2$. Use zero-based positions of **inputs** to
the shortcut map. When a positive integer $x$ first reaches 1 after $t$
shortcuts, put
$$
 \epsilon_i=T^i(x)\bmod 2,\qquad
 d=\sum_{i=0}^{t-1}\epsilon_i,\qquad
 S=\sum_{i=0}^{t-1} i\,\epsilon_i.
$$
The ordinary first-visit time is $t+d$. The statistic $S$ also describes
the number of inversions $10$ in the chronological word, since that number
equals $d(t-1)-\binom d2-S$. The sum of the zero-based positions of odd
inputs in the ordinary orbit is $S+\binom d2$.

## 1. Statements and dependencies

Use $X=(4/3)^d$ and fix $0<b\le1$. Take the full set
$$
 \mathcal D_d(b)=\{x\ge1:(1-b)X<x<X,\quad (t(x),d(x))=(2d,d)\}.
$$
Give equal weight to its members in one prescribed input class $r\bmod Q$
with $Q$ odd, including $Q=1$. Put
$$
 c_d=\frac{d(2d-1)}2,\qquad L=(2d)^{3/2},\qquad
 g(z)=\sqrt{\frac{24}{\pi}}\exp(-24z^2).
$$

**Theorem 1.** For some $\kappa>0$, as $d\to\infty$,
$$
 \sup_{s\in\mathbb Z}
 \left|L\Pr(S=s)-g\left(\frac{s-c_d}{L}\right)\right|\longrightarrow0,
 \tag{1}
$$
$$
 \sum_{s\in\mathbb Z}
 \left|\Pr(S=s)-\frac1L g\left(\frac{s-c_d}{L}\right)\right|\longrightarrow0 .
 \tag{2}
$$
Both limits are uniform in odd $Q\le\exp(\kappa d)$ and in $r$.
The counts used as denominators are eventually positive in this whole range.
The variance of the limiting Gaussian is $1/48$.

**Theorem 2.** For any sequence of positive integers $m$ the law of
$S\bmod m$ tends in total variation to uniform probability exactly when
$m=o(L)$. In the range $m\le L$, for each fixed $B>0$,
$$
 \max_{a\bmod m}\left|m\Pr(S\equiv a\bmod m)-1\right|
       \ll_{b,B}(m/L)^B. \tag{3}
$$
In (3) the allowed positive constant $\kappa$ in the input modulus can
be chosen smaller depending on $B$. There is no coprimality condition
between $m$ and $Q$. Section 6 gives a formula for the whole transition.
These are statements about conditional probabilities, with denominator
$|\mathcal D_d(b)\cap\{x\equiv r\bmod Q\}|$.

The results are paper deductions using the following research manuscripts
of this project.

* [A Brownian bridge at an exact first-arrival clock](full-clock-law.md)
  (FCL), (1)–(2) and the progression version, give the denominator and
  the weak limit for the central layer. We also use FCL §3, (9)–(10)
  for an upper bound for tails. These estimates include the contribution
  of the exceptional inverse paths.
* [Integer clocks](integer-clocks.md) (IC), (7) and (34), give positive
  density estimates in the sense of normalized masses on finite residue
  groups, with a fixed total of geometric letters. IC (34) uses
  [Mixed moduli](mixed-moduli.md). Only the indicated norm estimates
  enter §4.
* These inputs use, among other tools,
  [Tao's published work](https://doi.org/10.1017/fmp.2022.8). We do not
  infer the local limit from Tao's theorem alone. The project manuscripts
  have not been independently proved here. The proofs below specify where
  each input enters.

The Fourier contraction in §2 is elementary and independent of these
manuscripts. Section 3 records what already follows without the analytic
inputs. The essential issue in using a bridge limit for (1) is control
of frequencies outside a bounded interval on the rescaled Fourier axis.
A functional central limit theorem on its own would not give this control.

## 2. A Fourier estimate uniform in the affine phase

For a binary word $w$ write
$$
 j(w)=\sum_i w_i,\qquad S_w=\sum_i i w_i,\qquad
 C_w=\sum_{i:w_i=1}2^i3^{\sum_{l>i}w_l}.
$$
Then $C_{uv}=3^{j(v)}C_u+2^{|u|}C_v$ and
$S_{uv}=S_u+S_v+|u|j(v)$. Write $e(z)=\exp(2\pi i z)$ and
$\|\theta\|=\min_{n\in\mathbb Z}|\theta-n|$.
For $p\ge0$ let
$$
 F_{p,j}(\theta,\lambda)=2^{-p}
     \sum_{|w|=p,\,j(w)=j} e(\theta S_w+\lambda C_w),\qquad
 \Delta_p(\theta)=\sum_{j=0}^p\sup_{\lambda\in\mathbb R}|F_{p,j}(\theta,\lambda)|.
$$

**Lemma 3.** There are absolute $c,C>0$ with
$$
 \Delta_p(\theta)\le C\exp(-c p\|\theta\|^{2/3}).
 \tag{4}
$$
In particular the optimizing $\lambda$ may depend on $p,j,\theta$.

**Proof.** We have $\Delta_p\le1$ and
$\Delta_{p+q}\le\Delta_p\Delta_q$ by separating the phases at fixed counts.
The extra term $p j(v)$ in the position sum is then constant.

First remove $\lambda$ at the cost of one symbol. Put
$\pi_n(j)=2^{-n}\binom nj$. For words of length $n+1$ and weight $j$,
choose a unit complex number $a_j$ in the direction of the mean at a
maximizing $\lambda_j$, with arbitrary choice at zero. Let
$Z(w)=e(\theta S_w+\lambda_{j(w)} C_w)$. Under uniform words,
$$
 \mathbb E_{n+1}|Z(w)-a_{j(w)}|^2=2(1-\Delta_{n+1}).
$$
For a length-$n$ word $v$ with $j(v)=j$ set $A=Z(v0)$ and $B=Z(0v)$.
The two numerators are $C_v$ and $2C_v$, and the position sums are
$S_v$ and $S_v+j$. Hence
$$
 A^2\overline B=e(\theta(S_v-j)).
$$
The inequality $|A^2\overline B-a_j|\le2|A-a_j|+|B-a_j|$ bounds its
square by $5(|A-a_j|^2+|B-a_j|^2)$. Each of the two expectations
over $v$ on the right costs at most twice the length-$(n+1)$ expectation,
since it conditions on a bit being zero. Optimizing the comparison
phase separately for each $j$ on the left gives
$$
 1-\sum_j|F_{n,j}(\theta,0)|\le20(1-\Delta_{n+1}(\theta)).
 \tag{5}
$$
The same $\lambda_j$ was used for all words of the two forms at that
count, which is why the affine term cancels exactly.

Now take $n=2k$. Pair bit $i$ with bit $i+k$ for $0\le i<k$ and reveal
the sum of each pair. These sums determine the total count. Each mixed
pair gives an independent choice between two positions at distance $k$,
with conditional characteristic function of modulus $|\cos(\pi k\theta)|$.
A pair is mixed with probability $1/2$. By the triangle inequality
$$
 \sum_j|F_{2k,j}(\theta,0)|
 \le\left(\frac{1+|\cos(\pi k\theta)|}{2}\right)^k .
 \tag{6}
$$
For $u=\|\theta\|>0$ take $k=\lfloor(2u)^{-2/3}\rfloor\ge1$.
Then $ku\le1/2$, and $k^3u^2$ is bounded below by an absolute positive
constant, since $\lfloor v\rfloor\ge v/2$ for $v\ge1$.
Using $1-\cos(\pi x)\gg x^2$ for $0\le x\le1/2$, the right side of
(6) is bounded away from one. By (5) the same is true of
$\Delta_{2k+1}(\theta)$. Divide the full word into such blocks and a
remainder. Submultiplicativity proves (4), with $u=0$ immediate.


## 3. An elementary estimate and its logarithmic loss

For $Q$ odd put $q_j=3^j Q$ and
$$
 \mathcal E_p(\theta,Q)=
 \sum_{j=0}^p\sum_{r\bmod q_j}
 \left|2^{-p}\!
 \sum_{\substack{|w|=p,\ j(w)=j\\ C_w\equiv r\bmod q_j}}
                  e(\theta S_w)\right|.
$$
For some absolute $\kappa,c>0$ we have, for $Q\le e^{\kappa p}$,
$$
 \mathcal E_p(\theta,Q)\ll (p+1)\exp(-c p\|\theta\|^{2/3}).
 \tag{7}
$$

Here and in §4 split the word into a prefix of length
$l=\lfloor\epsilon p\rfloor$ and a suffix of length $n=p-l$, with
$\epsilon>0$ a sufficiently small fixed constant. If the respective
counts are $i,k$ then $j=i+k$. At fixed counts the masses convolve on
$\mathbb Z/q_j$ after multiplying the two numerators by $3^k$ and $2^l$.
The additional position phase $e(\theta l k)$ has modulus one.
Multiplication by $2^l$ is invertible on this group.

Let $P_k(r;q_j)$ be the mass of the suffix words with count $k$ and
numerator in class $r$, each of weight $2^{-n}$, retaining any desired
submass. Multiply these masses by the corresponding phases before
convolution. Plancherel followed by Cauchy–Schwarz gives for the sum
of absolute values in this convolution
$$
 \sup_\lambda|F_{l,i}(\theta,\lambda)|
       \left(q_j\sum_r P_k(r;q_j)^2\right)^{1/2}.
 \tag{8}
$$
More precisely this is an upper bound. The unnormalized Fourier transform
of the prefix is $F_{l,i}(\theta,3^k\xi/q_j)$, and the absolute mass
of the weighted suffix in each class is at most its unweighted mass.

For (7) discard $j>(1/2+\epsilon)p$ at exponential cost by the binomial
bound. Take $\epsilon,\kappa$ small enough that $q_j\le 2^n$ otherwise.
As in [the ordered-product argument](ordered-products.md#3-from-a-fourier-bound-to-a-sum-over-residues),
$\mathbb E(C_v/2^n)=n/4$ for a uniform suffix $v$. Keep
$C_v/2^n\le e^{\beta p\|\theta\|^{2/3}}$ at cost at most
$(n/4)e^{-\beta p\|\theta\|^{2/3}}$. Distinctness of numerators at
fixed count gives
$$
 P_k(r;q_j)\le2^{-n}+e^{\beta p\|\theta\|^{2/3}}/q_j .
$$
Sum (8) and use (4), allowing the factor $n+1$ for suffix counts.
Choosing $\beta$ sufficiently small proves (7).

For example, over all $1\le x\le N$, $N\ge2$, write $S_x$ for the sum
on the entire first-visit word when it exists. The same change of
variables as [equation (15) for ordered products](ordered-products.md#4-returning-to-integers)
gives, for $p=\lfloor(\log_2 N)/2\rfloor$,
$$
 \frac1N\sum_{t,d,r\bmod Q}^{*}
 \left|\sum_{\substack{x\le N,\ (t(x),d(x))=(t,d)\\x\equiv r\bmod Q}}
        e(\theta S_x)\right|
 \le (1+2^p/N)\mathcal E_p(\theta,Q)+O(2^p/N).
 \tag{9}
$$
The starred sum runs over all nonnegative $t,d$ and all residues $r$
modulo $Q$. Only finitely many terms are nonzero. Indeed choose a
unit phase separately for each inner sum. After the first $p$ symbols,
the later position sum, including its time shift by $p$, is determined
by the intermediate value. The initial $2^p$ starts can be omitted.

Thus (7) gives power cancellation for each fixed nonintegral frequency.
Fourier inversion gives, for $m\ge2$,
$$
 \frac1N\sum_{t,d,r\bmod Q}^{*}
   \max_{a\bmod m}\left|m\,n_{t,d,r,a}-n_{t,d,r}\right|
 \ll m(1+\log N)\exp(-c'(\log N)m^{-2/3}),                 \tag{10}
$$
where $n_{t,d,r}$ counts starts in the inner sum in (9), and $n_{t,d,r,a}$
adds $S_x\equiv a\bmod m$. This tends to zero for
$m=o((\log N/\log\log N)^{3/2})$, with odd $Q$ up to a small fixed
power of $N$. Equations (4)–(10) use no analytic inputs from §1.

## 4. Removing the loss at small frequencies

We now prove, for each $A>0$ and sufficiently small $\kappa_A>0$,
$$
 \mathcal E_p(\theta,Q)\ll_A(1+p\|\theta\|^{2/3})^{-A}
 \qquad(Q\le e^{\kappa_A p},\ Q\ {\rm odd}).
 \tag{11}
$$
This part uses IC (7) and (34). Their use is for **unweighted** words.
There is no assertion of positive domination of a signed Fourier
coefficient by the corresponding unweighted Fourier coefficient.

### A bound for the positive suffix mass

Return to the split preceding (8). We need only suffix counts
$n/3\le k\le 2n/3$, since the others have exponentially small mass.
Fix the prefix count $i\le l$. For each retained $k$, write $q=3^{i+k}Q$.
For any integer $1\le b_0\le n/3$ we claim
$$
 \sum_{n/3\le k\le 2n/3}\sum_{r\bmod q}
    \left(P_k(r;q)-\frac{3^{b_0}}q\pi_n(k)\right)_+
        \ll_A b_0^{-A}.                                  \tag{12}
$$
Here $P_k$ denotes the full positive suffix mass, and $z_+=\max(0,z)$.
The modulus in the inner sum depends on $i,k$. The bound is uniform
in $i$, with $\epsilon,\kappa_A$ chosen sufficiently small for this $A$.

To see this, read a length-$n$ suffix backwards and record the positions
of the ones starting at 1 from its right end. Write these positions as
$T_a=g_1+\cdots+g_a$ with each $g_a\ge1$. For a word with $k$ ones
$$
 C_v/2^n=\beta_k=\sum_{a=1}^k3^{a-1}2^{-T_a}.
$$
For independent geometric variables $\Pr(g_a=j)=2^{-j}$ the event of
any specified first $k$ letters has probability $2^{-T_k}$.
A word with $T_k=s\le n$ therefore carries the additional weight
$2^{s-n}$, corresponding to its leading zeroes.
The factor $2^n$ converting $\beta_k$ to $C_v$ just permutes the classes.
Let $R^{[q]}_{k,s}$ denote the unnormalized probability mass function
of $\beta_k\bmod q,\ T_k=s$ on $\mathbb Z/q$. Lifting a distribution
to a multiple of its modulus always divides each mass equally among
its lifts. We use ordinary counting $\ell^1$ norms of these masses,
equivalently normalized $L^1$ norms of the densities in IC.

By IC (34) with the extra odd factor $3^iQ$, for each such $k$,
$$
 \sum_s\big\|R^{[q]}_{k,s}
          -\operatorname{lift}R^{[3^k]}_{k,s}\big\|_1\ll_A k^{-A-2}.
 \tag{13}
$$
Indeed $i\le\epsilon p$, $k\ge n/3$, so $i\log3+\log Q$ is within the
required small multiple of $k$. Summing with weights $2^{s-n}$ for
$s\le n$ and over the indicated $k$ costs $O_A(n^{-A-1})$.

A direct sum of IC (7) over $k$ for the next projection would be
too expensive. For $a\ge1$ define
$$
 H_{a,u}=R^{[3^a]}_{a,u}-\operatorname{lift}R^{[3^{a-1}]}_{a,u}.
$$
By IC (7) and the trivial bound for $a=1$,
$\sum_u\|H_{a,u}\|_1\ll_A a^{-A-2}$.
Write $\omega_j(v)=\Pr(T_j=v)$, including $\omega_0(0)=1$.
For $k\ge a$ the difference of the same two spatial levels at length $k$
and total $s$ is exactly
$$
 \sum_u H_{a,u}\,\omega_{k-a}(s-u),
$$
since $\beta_k\equiv\beta_a\bmod3^a$ and the later letters are independent.
For every integer $v$,
$\sum_{j\ge0}\omega_j(v)\le1$, since the totals of a single infinite
sequence are strictly increasing. Consequently the cost of this
difference, after lifting as necessary and summing over all $k\ge a$
and $s\le n$ with the weights $2^{s-n}$, is at most
$$
 \sum_u\|H_{a,u}\|_1\sum_{s\le n}2^{s-n}
               \sum_{k\ge a}\omega_{k-a}(s-u)
 \le 2\sum_u\|H_{a,u}\|_1 .
$$
Sum over $a>b_0$. Together with (13) this gives a total
$\ell^1$ cost $O_A(b_0^{-A})$ to project to $3^{b_0}$.
The uniform lift from that level is bounded by
$3^{b_0}\pi_n(k)/q$ in every class, because its total mass is $\pi_n(k)$.
This proves (12).

### Applying the bound to a weighted suffix

At each $i,k,r$ retain at most $3^{b_0}\pi_n(k)/q$ of the positive mass
by reducing all weights in that class proportionally if necessary.
The phases are unchanged. For each $i$, the omitted contribution to the
sum of absolute masses after convolution is at most
$\pi_l(i) O_A(b_0^{-A})$ by (12). Hence this cost summed over $i$ is
$O_A(b_0^{-A})$. For the retained mass the square root in (8) is at most
$3^{b_0/2}\pi_n(k)$. This time summing (8) costs at most
$3^{b_0/2}\Delta_l(\theta)$ in total.

Let $z=p\|\theta\|^{2/3}$. For large $z$ choose
$b_0=\lfloor c_4 z\rfloor$ with $c_4>0$ small enough that $b_0\le n/3$
and $3^{b_0/2}\Delta_l(\theta)$ decays exponentially in $z$ by (4).
The upper bound for the omitted contribution is $O_A(z^{-A})$.
For bounded $z$ use $\mathcal E_p\le1$. This proves (11).


## 5. The estimate on one pair of clocks

Fix $\epsilon_0>0$ and $C_0>\gamma+\epsilon_0$, $\gamma=\log_2 3$.
Write $Y=2^t/3^d$. We claim that for every $A>0$, with constants
depending also on $\epsilon_0,C_0$,
$$
 \left|\sum_{\substack{x\in I,\ (t(x),d(x))=(t,d)\\x\equiv r\bmod Q}}
            e(\theta S_x)\right|
 \ll_A\frac{Y}{Q\sqrt d}(1+d\|\theta\|^{2/3})^{-A}
 \tag{14}
$$
for $d\ge1$, $(\gamma+\epsilon_0)d\le t\le C_0d$, any interval $I$,
and every odd $Q\le\exp(\kappa d)$ for a sufficiently small
$\kappa=\kappa(A,\epsilon_0,C_0)>0$. This statement is an absolute
upper bound. Dividing by the main term for a specific interval requires
a separate count in that interval.

First, the number of positive starts with $t'$ shortcuts and $d'$ odd
inputs at first arrival, in any one class modulo an odd $H$, is
$$
 \ll \frac{2^{t'}}{3^{d'}H\sqrt{d'}}
 \quad\text{if}\quad
 (\gamma+\epsilon_0/2)d'\le t'\le 2C_0d',\quad H\le e^{c_5d'} .
 \tag{15}
$$
Indeed for odd starts use FCL (9) with only the first-visit condition
and the uniform total weight bound at the end of FCL §3, then (10)
of FCL with any fixed error order greater than one. Use the slightly
wider range $(\gamma+\epsilon_0/4)d'\le t'\le2C_0d'$ for odd starts.
For general starts write $x=2^v z$ with $z$ odd. For $v\le\epsilon_0 d'/4$
the clock for $z$ is $t'-v$, the odd count is unchanged and its class
modulo $H$ is prescribed. Summation costs a geometric series in $2^{-v}$.
Larger $v$ require divisibility by $2^{\lfloor\epsilon_0d'/4\rfloor}$
among integers at most $2^{t'}/3^{d'}$ in a single odd progression.
The count is at most $2^{t'}3^{-d'}2^{-\lfloor\epsilon_0d'/4\rfloor}/H+1$,
absorbed by (15) for small enough $c_5$. We use $d'\ge1$ throughout.

Take $p=\lfloor c_6d\rfloor$ with $c_6$ small and positive. Intersect
$I$ with $[1,Y]$, which contains all starts at the prescribed clocks.
Split after the first $p$ symbols $w$ with $j=j(w)$. For a possible
intermediate value $y$ we have
$$
 2^p y=3^j x+C_w,\qquad
 2^p y\equiv 3^j r+C_w\pmod{3^j Q}.
$$
The last condition is one class of $y$ depending only on $j$ and
$C_w\bmod3^j Q$. For this cut integer solutions force the indicated
word, by (13) of [the ordered-product proof](ordered-products.md).
The remaining clocks must be $t-p,d-j$. For large $d$, $t-p>1$,
so a tail with these first-visit clocks could not have followed an
earlier visit to 1. Replacing the interval condition by $2^py/3^j\in I$
costs $O(2^p)$ starts by the same endpoint argument as in that proof.
This is exponentially small compared with $Y/(Q\sqrt d)$ for small
$c_6,\kappa$.

For every $j\le p$, the tail clocks satisfy the range in (15), and
$H=3^jQ\le e^{c_5(d-j)}$, on decreasing $c_6,\kappa$.
Hence there are at most
$$
 O\left(\frac{2^{t-p}}{3^{d-j}\cdot 3^j Q\sqrt{d-j}}\right)
 =O\left(\frac{Y}{2^p Q\sqrt d}\right)
$$
possible $y$ in each class. The phase of the tail, including the
time shift $p(d-j)$, depends only on $y$ and the counts.
Grouping by the residue of $C_w$ gives an upper bound
$O(Y\mathcal E_p(\theta,Q)/(Q\sqrt d))$ before the endpoint error.
Choose $\kappa$ still smaller to apply (11), proving (14).

For comparison, without (15) one can count all possible $y$ up to
$2^{t-p}/3^{d-j}$ in the indicated class. This gives
$Y/(2^p Q)+1$ possibilities. Using (7) in place of (11) proves
the elementary estimate
$$
 \left|\sum_{\substack{x\in I,\ (t(x),d(x))=(t,d)\\x\equiv r\bmod Q}}
    e(\theta S_x)\right|
 \ll\frac{Y}{Q}(d+1)\exp(-c d\|\theta\|^{2/3})
 \tag{16}
$$
for the same clock range and a sufficiently small absolute exponent
in the modulus depending on $\epsilon_0$. In particular a fixed
nonintegral frequency gives exponential savings on the natural
exponential scale without using FCL or IC.

## 6. Inversion at unit scale and modulo any integer

Use the probability space in §1. For $j\le 2d$ write
$u_j=\sum_{i<j}\epsilon_i$. The linear interpolation of
$$
 A_d(j/(2d))=\frac{2u_j-j}{\sqrt{2d}}
$$
converges weakly in the uniform topology to a standard Brownian bridge
$\mathbb B$, by FCL (2) and its progression version.
We have the exact identity
$$
 \frac{S-c_d}{L}=-\frac12\int_0^1 A_d(s)\,ds .
 \tag{17}
$$
Indeed $\sum_{j=1}^{2d}u_j=2d^2-S$ and the two endpoints of $A_d$
are zero. The variance of $\int_0^1\mathbb B(s)\,ds$ is
$\int_0^1\int_0^1(\min(s,t)-st)\,ds\,dt=1/12$.
Thus the limit in (17) is normal with variance $1/48$.

By FCL (1) and its progression version the denominator is asymptotic
to $h(b)X/(Q\sqrt{\pi d})$ for some $h(b)>0$.
This permits division in (14) with $t=2d$. In particular, for
$\phi_d(u)=\mathbb E e(u(S-c_d)/L)$ and $|u|\le L/2$,
$$
 |\phi_d(u)|\ll_{A,b}(1+|u|^{2/3})^{-A}.                 \tag{18}
$$
For each fixed $A$ use a modulus exponent small enough for both inputs.
Choosing $A>3/2$ makes this bound integrable.
Extend $\phi_d$ by zero outside $[-L/2,L/2]$ for the next step only.
Dominated convergence gives convergence in $L^1(\mathbb R)$ to the
characteristic function $\widehat g(u)=\exp(-\pi^2 u^2/24)$.
This is uniform over the allowed classes and moduli. Equivalently,
apply dominated convergence to every sequence of such choices, since
the weak convergence is uniform in FCL.

Fourier inversion on the integers gives
$$
 L\Pr(S=s)=\int_{-L/2}^{L/2} \phi_d(u)e(-u(s-c_d)/L)\,du .
$$
The $L^1$ error bounds the uniform error in (1). On each bounded
rescaled interval there are $O(L)$ lattice points, so the summed
absolute error tends to zero there. Tightness from (17) and the
Gaussian Riemann sums give (2).

For a modulus $m$ use (14) at $a/m$, $1\le a<m$, and divide by the
denominator as above. The sum of all nonconstant absolute coefficients
is at most
$$
 C_{A,b}\sum_{a=1}^{\lfloor m/2\rfloor}
           (1+(La/m)^{2/3})^{-A}
 \ll_{A,b} (m/L)^{2A/3}\qquad(A>3/2).
$$
This bounds the left side of (3). Choose $2A/3\ge B$. For the necessity,
if $m/L$ is bounded below on a subsequence, pass to a further subsequence
with $L/m\to u\in[0,\infty)$. We have $m\to\infty$, and by (17) and
tightness the modulus of $\mathbb E e(S/m)$ tends to
$\widehat g(u)>0$. This nonconstant character has zero uniform average.
This proves Theorem 2, including sequences with several accumulation points.

For all $m$ simultaneously, reduction of (2) modulo $m$ gives the
following formula for the variation distance from uniform,
$$
 \frac12\sum_{a=0}^{m-1}
 \left|\frac1L\sum_{j\in\mathbb Z}
   g\left(\frac{a+jm-c_d}{L}\right)-\frac1m\right|+o(1).
 \tag{19}
$$
If $m/L\to r_0\in(0,\infty)$ the limit is
$$
 \frac12\int_0^1\left|r_0\sum_{j\in\mathbb Z}g(r_0(y+j))-1\right|\,dy .
$$
The periodic sums converge uniformly for $r_0$ in compact subsets of
$(0,\infty)$ by Gaussian decay. The translating phase $c_d/m$ has no
effect on the limit of the Riemann sums. If $m/L\to\infty$, a bounded
rescaled interval carries arbitrarily nearly all mass and meets only
$O(L)$ residue classes, so the distance tends to one.

## 7. Scope and comparisons

The choice of the full clock layer and the bridge limit come from
[FCL](full-clock-law.md). Weak convergence in (17) is a direct consequence
of that result. Our additional estimates are the uniform removal of the
affine frequency in (5), the summable projection at fixed binary length
in (12), and their use in passing from weak convergence to unit-scale
probabilities and growing moduli. The earlier papers on the two clock
counts, such as [David Leen's histogram manuscript](https://doi.org/10.5281/zenodo.23252397)
and [Integer clocks](integer-clocks.md), study a different lattice
observable. The classical position formula and
[related exact comparison tests](positions.md) use the weighted numerator
$C_w$. The unweighted sum $S_w$ studied here is different.

The method of splitting words and using positive control before
Plancherel is related to [Tao, §§6–7](https://doi.org/10.1017/fmp.2022.8),
[El Jaouhari, §§3–4](https://doi.org/10.5281/zenodo.23377671) and
[the mixed-modulus argument](mixed-moduli.md).
The project texts and Zenodo manuscripts have a different review status
from the published paper. The comparisons describe dependencies and
do not certify absolute priority. No conclusion about the existence of
first visits for all integers follows from these distributional results.
