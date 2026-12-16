# Linear information in a Collatz word hidden from the entire future

Write $T(2a)=a$, $T(2a+1)=3a+2$. A length-$p$ word is
$w(x)=(T^i x\bmod 2)_{0\le i<p}$, with the map continued through 1.
Let $j=j(w)$ count its ones and write $y=T^p x$. The two first-arrival
clocks are the first $t$ with $T^t x=1$ and the number $d$ of odd inputs
before time $t$. Use a separate symbol if there is no visit.
All logarithms with a displayed base use that base, and $\log$ denotes
the natural logarithm. All proofs here are on paper.

## 1. A deterministic linear map

**Theorem.** There exist absolute $a,c,\delta>0$ and a sequence of binary
matrices $G_p$ with $p$ columns and $b=\lfloor ap\rfloor$ rows, constructible
deterministically in time polynomial in $p$, with the following property.
Choose $x$ uniformly among any $N$ consecutive positive integers,
$p=\lfloor(\log_2 N)/2\rfloor$, and let
$$
 Z=G_pw(x)\quad\text{over }\mathbb F_2,\qquad
 S=(j,y,x\bmod h),\qquad 1\le h\le N^c .
$$
Then, for independent uniform $U_b\in\mathbb F_2^b$,
$$
 d_{\rm TV}\big(\mathcal L(Z,S),\mathcal L(U_b,S)\big)
       \ll N^{-\delta}. \tag{1}
$$
All nonzero columns can be placed among indices $4i+3< p/16$.
We may append the two first-arrival clocks and the entire orbit from
time $p$ onwards to $S$. We may also reveal the index of the input
in any partition into at most $N^c$ consecutive **intervals** (one reports
the interval containing it), decreasing the constants as necessary.

In particular every rule based on the observed data, including a rule
with its own independent randomness, guesses the entire early parity
word with probability at most $2^{-b}+O(N^{-\delta})$. A list of $L$
guesses has success probability at most $L2^{-b}+O(N^{-\delta})$.
These estimates concern averages over starts. For any event determined
by the data, the bound on the joint error passes to the conditional law
at the cost of dividing by the event probability. No lower bound on the
density of first visits enters the proof.

The information in (1) consists of actual linear combinations of input
parities. The conclusion concerns recovery of a word from later data.
It gives no lower bound on the time to compute the clocks from $x$.

## 2. Three comparisons on four bits

For a word $v$ define the integer
$$
 C_v=\sum_{i:v_i=1} 2^i3^{\sum_{l>i}v_l}.
$$
Then $2^py=3^jx+C_w$ and $C_{uv}=3^{j(v)}C_u+2^{|u|}C_v$.
For a real sequence $\lambda$ of length $l$, write
$$
 F_i(\lambda,\theta)=2^{-l}
     \sum_{\substack{v\in\{0,1\}^l\\j(v)=i}}
        e(\theta C_v+\lambda\cdot v),\qquad
 \Delta(\lambda)=\sum_i\sup_\theta |F_i(\lambda,\theta)|,\quad
 e(z)=\exp(2\pi i z).
$$
We have $\Delta\le1$ and
$\Delta(\lambda\Vert\lambda')\le\Delta(\lambda)\Delta(\lambda')$
for concatenation. Indeed at fixed left and right counts the two
factors have frequencies $3^{j(v)}\theta$ and $2^{|u|}\theta$,
so the triangle inequality applies before summing the counts.

For $l=4$ let $\delta_i=\lambda_{i+1}-\lambda_i$ with indices starting
at zero. Within the count-two slice three phase differences are

| first word | second word | difference of phases |
|---|---|---|
| $1010$ | $1100$ | $2\theta+\delta_1$ |
| $0011$ | $0101$ | $6\theta+\delta_1$ |
| $1001$ | $1010$ | $4\theta+\delta_2$ |

The first minus the second plus the third is $\delta_2$.
Write $\|z\|$ for distance to $\mathbb Z$. One of the pairs has
distance at least $\|\delta_2\|/3$, simultaneously for every choice
of the frequency in this slice in the sense that the pair may depend
on the frequency. Pair just those two summands and bound the rest
separately. This proves
$$
 1-\Delta(\lambda)\ \ge\
 \frac{2-2\cos(\pi\|\delta_2\|/3)}{16}.
 \tag{2}
$$
In particular a half-integer difference costs at least
$(2-\sqrt3)/16$. On an arbitrary length choose the best of the four
residue classes of $i$ modulo four for the disjoint blocks ending
in $i,i+1$. Submultiplicativity gives an absolute $c_0>0$ with
$$
 \Delta(\lambda)\ \le\
 \exp\left(-c_0\sum_{i=2}^{l-2}\|\lambda_{i+1}-\lambda_i\|^2\right).
 \tag{3}
$$
This proof controls arbitrary positional phases. One cannot use
unrelated frequencies for the three pairs in (2).

## 3. A transfer bound with positions

Here are the details applying [Ordered products](ordered-products.md),
§§3–4, to nonstationary scalar factors. Put $l=\lfloor p/16\rfloor$,
$n=p-l$. For any $\eta>0$ suppose the first $l$ coefficients of a real
vector $\lambda$ of length $p$ have $\Delta\le\exp(-\eta p)$.
The remaining coefficients can be arbitrary. For some $\kappa,\eta'>0$
depending only on $\eta$, and all $h\le e^{\kappa p}$,
$$
 \sum_{j=0}^p\sum_{r\bmod 3^j h}
 \left|2^{-p}\!\!\sum_{\substack{w:\,j(w)=j\\C_w\equiv r\bmod 3^jh}}
                       e(\lambda\cdot w)\right|\ll e^{-\eta' p}.
 \tag{4}
$$
In fact set $q=3^jh$. The mass of $j>9p/16$ costs $O(e^{-c_1p})$
by the binomial bound. Otherwise $q\le 2^n$ for small $\kappa$ since
$9\log 3<15\log 2$. Write $w=uv$ with $|v|=n$. For uniform $v$,
$\mathbb E(2^{-n}C_v)=n/4$ by the two updates $z/2,(3z+1)/2$
of the normalized correction. Discard suffixes with
$C_v>2^n e^{\beta p}$ at cost at most $(n/4)e^{-\beta p}$.

At a fixed suffix count $k$, the $C_v$ are distinct. Their parity
recovers the first bit and peeling it off recovers the remaining
numerator. Thus the retained mass $P_k(r)$ at $C_v\bmod q$, with
individual weight $2^{-n}$, is at most $2^{-n}+e^{\beta p}/q$.
Consequently $q\sum_r P_k(r)^2\le1+e^{\beta p}$. Mapping the residues
by $2^l$ increases this bound by a factor at most $h$, as every fiber
has size at most $\gcd(2^l,q)\le h$. Suffix phases do not change the
positive majorant.

For fixed counts $i+k=j$ take the convolution on $\mathbb Z/q$ given
by the concatenation identity. By Cauchy–Schwarz and Plancherel its
sum of absolute values is at most
$$
 \sup_\theta|F_i(\lambda_{[0,l)},\theta)|
       \sqrt{h(1+e^{\beta p})}.
$$
Indeed the transform of the prefix factor at frequency $\xi$ is
$F_i(\lambda_{[0,l)},3^k\xi/q)$, and the normalized suffix
sum of squares was just estimated. Summing costs at most
$(n+1)e^{-\eta p}\sqrt{h(1+e^{\beta p})}$.
Take $\kappa,\beta>0$ small with $(\kappa+\beta)/2<\eta$.
This proves (4).

For any interval $I=(A,A+M]$ of positive integers and any $|f|\le1$,
$$
 \left|\sum_{x\in I} e(\lambda\cdot w(x)) f(j,y,x\bmod h)\right|
       \ll (M+2^p)e^{-\eta' p}+2^p. \tag{5}
$$
Indeed replace $x\in I$ by $2^p y/3^j\in I$. The displacement
$C_w/3^j$ is less than $2^p$. Any integer solution of the branch equation
has the indicated parity word, by successive reduction modulo two.
A positive $y$ has only positive integer ancestors. Hence at most
$O(2^p)$ distinct starts change inclusion. For each $j,r$ in (4)
there are at most $M/2^p+1$ eligible $y$, in a single class modulo
$3^j$, and each $y$ determines $x\bmod h$ within that group.
The remaining sum is bounded by (4) multiplied by $M+2^p$.

Equation (5) applies on each interval of a partition. Only the boundary
terms depend on the number of intervals. A visit by time $p$ requires
$x\le2^p$ since $T^i x\ge 2^{-i}x$. Outside that set $j,y$ give all
remaining information about first visits and any future behavior.
The latter step is purely set-theoretic.

## 4. Simultaneous binary outputs

Put $m=\lfloor l/4\rfloor$. Choose a binary linear code of length $m$,
dimension at least $c_2 m$ and minimum distance at least $c_2m$ for
some fixed $c_2>0$ and all large $m$. Use $b$ independent rows of
a generator matrix on positions $4i+3$, $0\le i<m$, and zeros elsewhere.
Every nontrivial character of $Z$ corresponds to a codeword with at
least $c_2m$ nonzero entries. Each contributes a separate loss (2)
with $\|\delta_2\|=1/2$. Thus (4) and (5) hold with fixed parameters
simultaneously for every such character.

For each nontrivial character $\chi$, (5), with the sign of the
conditional sum as test, bounds
$\sum_s|\mathbb E[{\bf1}_{S=s}\chi(Z)]|$ by $O(N^{-c_3})$ for
some absolute $c_3>0$. This includes the additional observations
in §1 for small enough $c$. Fourier inversion on $\mathbb F_2^b$
gives at most $(2^b-1)O(N^{-c_3})$ for twice the variation in (1).
Choose $a$ sufficiently small and then $\delta>0$. Bounded $p$ may
be covered by the implicit constant with any matrices of the indicated
shape and support.

For completeness the code can be built as follows. Take
$r=\lceil\log_2 m\rceil$, $s=\lfloor m/(32r)\rfloor$ and use the
values of polynomials of degree $<\lfloor s/2\rfloor$ at $s$
distinct points of $\mathbb F_{2^r}$. A nonzero polynomial gives
at least $s/2$ nonzero symbols. Construct a binary inner map from
$r$ to $32r$ bits with all nonzero inputs having weight at least
$8r$. For independent uniform columns the expected number of failures
is at most $2^r e^{-4r}<1$ by Hoeffding's inequality. Fix the columns
one at a time, choosing a value that does not increase this conditional
expectation. Each trial requires only binomial tails for the remaining
columns for each of the $2^r-1$ inputs. The final integer number
of failures is zero. The field can be constructed by enumerating
monic binary polynomials of degree $r$ and testing divisibility by
all monic polynomials of degrees $1$ through $\lfloor r/2\rfloor$.
All searches and exact binary operations have polynomial cost in $m$.
Concatenate the inner encodings and pad to $m$ with zeros.
This gives the claimed rates for all large $m$.

## 5. Individual first-arrival pairs

Write $\gamma=\log_2 3$. For fixed $\epsilon>0$, put
$p=\lfloor\min(1,\epsilon)d/3\rfloor$. Take the same $G_p$, decreasing
the number of rows by a fixed factor if necessary. For any
$t\ge(\gamma+\epsilon)d$ set $Y=2^t/3^d$. Take counting measure on
starts in any interval, in any one class modulo $h\le e^{c_\epsilon d}$,
with first-arrival counts exactly $(t,d)$. Let $\nu$ be its image
under $(Z,j,y)$ and $\nu_0$ its image under $(j,y)$. Then
$$
 \|\nu-\operatorname{Unif}_b\otimes\nu_0\|_1
       \ll_\epsilon (Y/h)e^{-\delta_\epsilon d}.
 \tag{6}
$$
Indeed all starts lie in $[1,Y]$. For large $d$ the tail must be a
first visit from $y$ in exactly $t-p>1$ steps with $d-j$ odd inputs.
This condition excludes an earlier visit, since thereafter the states
would stay in $\{1,2\}$. Apply (5) to the intersection with $[1,Y]$
and this tail and residue test. The term $2^p/Y$ decays exponentially.
The character count and then $h$ can be absorbed by decreasing the
rates. This proves (6), including the stated absolute scale for rare pairs.

For instance take $0<\epsilon\le2-\gamma$ and $0<b_0\le1$.
[Full clock law](full-clock-law.md), (1) and §7.1, supplies
a lower bound of order $Y/(h\sqrt d)$ on each full central layer
$\mathcal D_d(b_0)$ for fixed $b_0>0$ and its indicated odd classes,
with $t=2d$ and sufficiently small exponential modulus. On those layers
the **normalized** error in (6) is exponentially small too.
Only this last normalization uses that counting manuscript.

## 6. Scope

The comparison (2) and the code supply a way of extracting many linear
bits at once. [The local law for odd positions](odd-positions-law.md)
uses a different estimate for a small frequency varying slowly along
a word. In the reverse direction, extracting almost all the information
of an early word calls for a count of the entire fiber. See
[cut information](cut-information.md). For finite group observables
including nonassociative products see [octonion clocks](octonion-clocks.md).
These comparisons and the references in [Ordered products](ordered-products.md)
do not establish priority.
