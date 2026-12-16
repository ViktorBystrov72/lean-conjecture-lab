# Restarting the Collatz clocks at a failed descent test

## 1. The sample and the comparison

Use $T(2x)=x$, $T(2x+1)=3x+2$. Write $u_i(v)$ for the
number of odd inputs among the first $i$ shortcuts from $v$,
$$
 \begin{split}
 h(v)&=\inf\{i\ge1:T^iv<v\},\\
 r_L(x)&=\min\{i\ge0:h(T^ix)>L\}.
 \end{split}
$$
An empty infimum is infinite. A first global minimum exists
and qualifies for the finite test, so $r_L$ always exists. Fix
integers $s,d,L$ and sample uniformly from
$$
          1\le x\le X,\qquad x\equiv b\bmod Q,\qquad
                    r_L(x)=s,\quad u_s(x)=d .
 \tag{1}
$$
Here $Q$ is odd. Put $a=T^s x$. By
[Local descent](local-descent.md), LD §2, $a$ is a strict
record. If $m(v)$ is the global minimum from $v$, $D(v)$ the
odd count at its first occurrence and $J_c(v)$ its date in
shortcuts ($c=2$) or ordinary steps ($c=3$), then exactly
$$
 (J_c(x),D(x),m(x))=(s+(c-2)d+J_c(a),\,d+D(a),\,m(a)).
 \tag{2}
$$
This includes a true candidate $m(a)=a$. The question is how
the data from $a$ compare with those from an ordinary uniform
integer.

We assume the following ranges, with fixed $0<\delta<1$ and
positive $c_0,G,C$,
$$
 \begin{gathered}
 s\to\infty,\qquad |s-2d|\le C\sqrt s,\qquad
 \Lambda=2^s3^{-d},\quad H=X/\Lambda,\qquad
 c_0s^\delta\le N=\log_2 H\le Gs,\\
 \nu=\log_2 3,\quad \lambda=2-\nu,\quad
 q_*=1/\nu,\quad I=q_*\log(2q_*)+(1-q_*)\log(2(1-q_*)),\\
 L=(\log d-\tfrac32\log\log d)/I+O(1).
 \end{gathered}
 \tag{3}
$$
Logarithms without a base are natural. On fair independent bits
let $V_i=\nu u_i-i$, $\tau=\min\{i\ge1:V_i<0\}$,
$p_l=\Pr(\tau>l)$, $\mu=\mathbb E\tau$, $\omega=p_L/\mu$.
The notation $\mathcal B_l(v)$ means $V_i(v)>0$ for
$1\le i\le l$, computed from the parities of $v$. This has
probability $p_l$ on uniform residues modulo $2^l$.
By [Critical descent](critical-descent.md), CD (9),
$p_L\asymp 1/s$.

Write $\mathcal P$ for the law of $(J_c(a),D(a),m(a))$ in (1),
$P_H$ for the law of the same data from a uniform positive
$v\le H$, and $P_H^L$ for that law conditional on
$\mathcal B_L(v)$. Write $\|\cdot\|_1$ for sum of absolute
masses and $\|\cdot\|_{\rm TV}=\tfrac12\|\cdot\|_1$.

**Theorem 1.** For every $A>0$, with a sufficiently small
$\kappa_A>0$ and uniformly over odd $Q\le e^{\kappa_A s}$ and
all classes, the sample in (1) has size
$$
       (1+o(1))\,\frac XQ\,b_{s,d}\,\omega e^{-s\omega},
                    \qquad b_{s,d}=2^{-s}\binom sd .
 \tag{4}
$$
Moreover
$$
                  \|\mathcal P-P_H^L\|_1\ll_A s^{-A}.
 \tag{5}
$$
This last comparison still holds when retaining both the first
$t=\lfloor c_A N\rfloor$ parity bits and
$R_{m_0}=(u_{m_0},T^{m_0}v)$, $m_0=\lfloor N/8\rfloor$, computed
from $a$ and $v$ respectively. Here $c_A>0$ is sufficiently small.
Thus the whole continuation from the cut $m_0$ may also be kept.

There is a more explicit comparison at the first subsequent
descent. Let $n=h(a)$ and call a finite $n>L$ admissible when
$$
   e_n=\lfloor q_*n\rfloor>\lfloor q_*(n-1)\rfloor .
$$
Given any fixed $C_1$, for every admissible $L<n\le C_1\log s$
one has
$$
 \begin{split}
  \Pr(h(a)=n)&=\frac{p_{n-1}-p_n}{p_L}(1+O_A(s^{-A})),\\
 \Big\|\mathop{\rm Law}\big((J_c(a),D(a),m(a))\mid h(a)=n\big)
    -\mathop{\rm Law}\big(n+(c-2)e_n+J_c(y),\
                           e_n+D(y),\,m(y)\big)\Big\|_1
                &\ll_A s^{-A},
 \qquad y\text{ uniform on }[1,H_n],\\
 H_n&=H3^{e_n}2^{-n}\in(H/2,H).
 \end{split}
 \tag{6}
$$
The modulus exponent here may also depend on $C_1$. The other
$n$ in this range have total probability $O_A(s^{-A})$.
For $C_1$ sufficiently large depending on $A$, the tail above
$C_1\log s$, including infinity, has probability $O_A(s^{-A})$
as well. Thus one can use a mixture indexed just by $n$ in
(6), with this total error. The distribution of the integer
at the drop itself is subject to congruences. Formula (6)
compares the clocks and minimum.

**Theorem 2.** Put $M=2N/\lambda$, $\ell_c=c-\lambda$,
$z_j=(\lambda j-cN)/(\ell_c\sqrt M)$, and
$$
      \Delta_L=\mathbb E_0[2u_L-L\mid\tau>L]
                        =(2q_*-1)L+O(1),
$$
where the subscript refers to fair bits. For some fixed
$\kappa>0$ and odd $Q\le e^{\kappa s}$,
$$
            \|\mathcal P-P_H\|_{\rm TV}
                   \sim\frac{(2q_*-1)L}{\sqrt{2\pi M}}.
 \tag{7}
$$
The same equivalent holds if only the date is retained, or
if both laws are conditioned on any fixed set $B$ of minima
with $\xi(B)>0$ in [Minimum local time](minimum-local-time.md),
ML (26), including $B=\{1\}$. At a central date $|z_j|\le C_2$
one has, uniformly,
$$
   \frac{\mathcal P(J_c=j,\,m\in B)}
        {P_H(J_c=j,\,m\in B)}
      =1+\frac{\Delta_L z_j}{\sqrt M}
                                   +o(L/\sqrt N).
 \tag{8}
$$
This also holds for the conditional probabilities of the date
given $m\in B$. The comparison in (8) is with the **actual**
unweighted mass at the same bound $H$. Section 5 gives an
expansion at all fixed orders, including an absolute version
on every date.

## 2. The full terminal law before removing the odd condition

We use [Candidate law](candidate-law.md), CL (9), keeping
its finite reference density. Fix
$0<\eta<\min(\delta,1/4)$, $k=\lfloor s^\eta\rfloor$ and
$q=k+\lfloor\zeta k\rfloor$ with $\zeta$ as in CL §2.
Under the uniform bridge of length $s$ with $d$ ones let
$\beta_q$ be the reverse affine offset through $q$ letters
as in CL (2), and let $\mathcal G$ be the event CL (6).
It says that $V_s$ is a strict record low and there is no
positive barrier of length $L$ wholly inside the string.
Let $F$ be any weight allowed in CL (9), including $F=1$.
It depends on the string up to time $s$. Set
$$
 \rho_F(z)=3^q\mathbb E_*\big[
      F\mathbf1_{\mathcal G}\mathbf1_{\{\beta_q\equiv z\bmod3^q\}}
                        \big],\qquad
 \bar\rho_F=3^{-q}\sum_{z\bmod3^q}\rho_F(z).
$$
We have $|\rho_F|\le\rho_1$ and
$$
   \bar\rho_F=\mathbb E_*[F\mathbf1_{\mathcal G}],\qquad
   \bar\rho_1=\mu^{-1}e^{-s\omega}+o(1)\asymp1 .
 \tag{9}
$$
For the last equality use CL (13), (14) after exposing $q$
letters. The omitted tests cost $O(q/s)$ by CL §3, the
reverse record probability tends to $1/\mu$ by
[Terminal cap](terminal-cap.md), TC (21), and the likelihood
factor is $1+o(1)$ on the retained letters.

Denote the unweighted count of (1) by $D_X$ and the weighted
count at a given $a$ by $D_X(a;F)$. For each prescribed $A$,
decreasing the modulus exponent as necessary, we have
$$
 \sum_{a\ge1}\left|\frac{Q\,D_X(a;F)}{X b_{s,d}}-
   \frac{\mathbf1_{\{a\le H\}}\mathbf1_{\mathcal B_L(a)}}{H}
                     \rho_F(a)\right|\ll_A s^{-A}.
 \tag{10}
$$
Indeed $x=\Lambda(a-\beta_d)$ and $0\le\beta_d\le d/3$
on a record path. For the upper bound each suffix multiplier
from an earlier odd input is less than one since the final
state is strictly smaller, and contributes a third of that
multiplier to the correction. Thus $a>H$ requires $x$ in a
strip of length at most $Xd/(3H)$ at the upper endpoint,
with cost $O((d/H+Q/X)/b_{s,d})$. For $a<H/s^B$ one needs
$x<X/s^B$, with cost $O((s^{-B}+Q/X)/b_{s,d})$.
Here $b_{s,d}\asymp s^{-1/2}$ and $B$ may be as large as
necessary. For the reference density the same lower edge has
mass at most $s^{-B}+3^q/H$ by summing the nonnegative
$\rho_1$ over periods and using $\bar\rho_1\le1$.

Take dyadic half-open intervals ending at $H$ until the
remaining lower edge is at most $H/s^B$. On each interval
$[Y,2Y)$ the upper bound on $x$ is automatic and CL (9)
applies with the same $q$. The intervals satisfy its hypotheses
with slightly enlarged constants in (3). The factors $Y/H$
sum to at most one. If $a=H$ is an integer, include it by
the upper strip bound plus one class endpoint, and bound its
model mass by $3^q/H$. This proves (10).

The Chinese remainder theorem at $2^L3^q$ gives
$$
      H^{-1}\sum_{1\le a\le H}
             \mathbf1_{\mathcal B_L(a)}\rho_F(a)
         =p_L\bar\rho_F+O(2^L3^q/H).
$$
For $F=1$ this and (9) prove (4). Dividing (10) by the
actual normalizing mass gives
$$
 \sum_{a\ge1}\left|\frac{D_X(a;F)}{D_X}-
 \frac{\mathbf1_{\{a\le H\}}\mathbf1_{\mathcal B_L(a)}\rho_F(a)}
             {H p_L\bar\rho_1}\right|\ll_A s^{-A}.
 \tag{11}
$$
We increased the requested power in (10) to pay for $1/p_L$.
In particular (11) has not replaced $\bar\rho_1$ by its limit
equivalent in the normalization.

## 3. Removing the ternary residue and passing the first drop

Let $\mathcal U$ denote the joint observation of the first $t$
bits, $R_{m_0}$ and the triple of clocks and minimum from the
integer in question. Write $\mathcal P_F(\mathcal U)$ for its
mass from (1) with weight $F$ and the same denominator $D_X$
as before. Then
$$
 \left\|\mathcal P_F(\mathcal U)-
       \frac{\bar\rho_F}{\bar\rho_1}P_H^L(\mathcal U)\right\|_1
                                  \ll_A s^{-A}.
 \tag{12}
$$
To see this, split the right side model in (11) by every
$t$-bit word satisfying the first $L$ tests and by
$z\bmod3^q$. The count at each pair under the uniform
law on $[1,H]$ is $H/(2^t3^q)+O(1)$, so the aggregate
rounding cost after normalization is $O(2^t3^q/H)$ by
$|\rho_F|\le\rho_1$. Here $q=o(N)$ and $L<t$ eventually.
For every such pair apply Lemma 2 of
[Parity response](parity-response.md), PR, with modulus $3^q$
and an inverse power $N^{-D}$ with $\delta D>A$. Its model
depends only on the word's odd count. The coefficient of that
word after summing over $z$ is exactly
$\bar\rho_F/(2^t p_L\bar\rho_1)$ up to the aggregate rounding
cost. The sum of absolute coefficients before summation is
bounded by $1+o(1)$. Applying the lemma again at modulus one
gives (12), including for signed or complex $F$.
This proves (5). It also explains why the nonconstant
ternary density in CL (15) does not disappear on observing
the whole candidate $a$ itself.

For $n\le C_1\log s$ and $a>H^{1/2}$, the test $h(a)=n$
is the barrier test $\tau=n$ on its first $n$ bits by TC (14).
The discarded mass is $O_A(s^{-A})$ by (11) and
$\rho_1\le3^q$, and similarly under $P_H^L$ by counting.
If $\tau=n$, the last bit is zero, and
$q_*(n-1)<u_n<q_* n$. For $n>L$ this is possible exactly
for the indicated admissible $n$, with $u_n=e_n$. Indeed
putting all $e_n$ ones first, then all zeros, meets the
strict inequalities at every required time. Hence each
admissible event has fair probability at least $2^{-n}$.
The factor $3^{e_n}2^{-n}$ is strictly between $1/2$ and
one by the same inequalities.

To retain the continuation just after the drop, fix an
admissible word of length $n$ and the ternary class in (11).
The integer $y=T^n a$ is in one class modulo $3^{q+e_n}$
on an interval of length $H_n$ with left endpoint at most
$(3/2)^n$. Replacing the interval by $(0,H_n]$ and the joint
word and class proportions by their fair values costs an
exponentially small error in $N$, as in PR §2.
On the retained event $y<a$ and all preceding states from
$a$ exceed $y$. Therefore the clocks and minimum from $a$
are obtained by the shift in (6). The modulus $3^{q+e_n}$
is $H_n^{o(1)}$. PR Lemma 2, averaged over its prefix words,
removes it from the law of the clocks and minimum from $y$
with arbitrary inverse power accuracy. Summation over
admissible words and ternary classes proves (6), using
$2^{-n}\ge s^{-C_1\log 2}$ to pay for conditioning by increasing
the power in (11). Finally
$p_{\lfloor C_1\log s\rfloor}/p_L$ is as small an inverse
power as desired by increasing $C_1$, by CD (9). The same
bit comparison on the high starts gives the asserted tail.

### 3.1. Keeping another finite descent test

One can also retain the following data in the second comparison
of (6), computed from $y=T^n a$ on the left and the uniform
$y$ on the right. For $l\le C_3\log N$, $Np_l\le C_4$, put
$$
 s'=r_l(y),\quad a'=T^{s'}y,\qquad
             (s',u_{s'}(y),h(a'),a'\mathbf1_{\{s'\ge m_1\}}),
       \qquad m_1=\lfloor c'_A\log_2 H_n\rfloor .
 \tag{13}
$$
Here $c'_A>0$ is sufficiently small. In particular $l=L$
is allowed by (3). The proof only needs the last step of the
preceding argument, removing the odd class of $y$, strengthened
to include (13) jointly with the true clocks and minimum.

Write $Y=H_n$, $Q'=3^{q+e_n}=Y^{o(1)}$. On $s'\ge m_1$
argue as in [Prefix projection](prefix-projection.md),
PP §6, with cut $m_1$. For $y>Y^{1/2}$ all tests before
$m_1$ use the additive barrier by TC (14). Test its absence
inside the first $m_1$ bits by the product in PP (2), and
the crossing windows by the last $l$ bits and $T^{m_1}y$.
This permits the arbitrary continuation giving (13). The
global minimum is at or after $s'$, hence after this cut,
and the true clocks and minimum are retained as well.
The discarded short starts cost $O(Y^{-1/2}+Q'/Y)$.
The assumptions on PP hold since $m_1\asymp N$,
$m_1p_l=O(1)$ and $Q'=\exp(o(m_1))$.

For $s'<m_1$, choose $c'_A$ small enough that $2m_1$ fits in
the initial word of PR Lemma 2 at the needed accuracy and
$Y^{1/2}2^{-m_1}>3^{m_1}$. The first $2m_1$ bits determine
the event, both early clocks and $h(a')$ unless some position
before $m_1$ begins a barrier of length $m_1$. The latter
event costs at most $m_1p_{m_1}$ under fair bits and an
additional exponentially small error under the class by
the parity bijection. PR Lemma 2 removes the class while
retaining those bits and the true clocks and minimum.
The two parts prove the asserted joint comparison. There is
no claim about the full value of an arbitrarily early $a'$.

## 4. Expansion by degree in the initial signs

For a positive integer $i$ write $[i]=\{0,\ldots,i-1\}$,
$[0]=\varnothing$. Use the signed measures $P_{H,[i]}$
of PR for uniform starts without a congruence, in particular
$P_{H,[0]}=P_H$. Define
$$
  C_i(l,e)=[x^i](1+x)^e(1-x)^{l-e},\quad
  A_i=\mathbb E_0[C_i(L,u_L)\mid\tau>L],\quad A_0=1 .
$$
For every fixed $i\ge1$,
$$
                  A_i=\frac{((2q_*-1)L)^i}{i!}
                                       +O_i(L^{i-1}).
 \tag{14}
$$
Here is a useful overshoot estimate justifying the remainder.
For $0<\rho<\beta=\log(q_* /(1-q_*))$ one has
$$
           \sup_{l\ge1}\mathbb E_0[
                e^{\rho(u_l-q_* l)}\mid\tau>l]<\infty.
 \tag{15}
$$
In CD (5) multiply the two events defining $p_l$ and
$a_l=\Pr(V_l>0)$ by the weight $e^{\rho(u_l-q_*l)}$
inside their expectations. The identity still holds because
the weight is multiplicative over the cycles in that proof.
Equivalently use the probability law tilted on each bit and
rescale the argument of the generating function. For the
weighted $a_l$ change to Bernoulli parameter $q_*$. This gives
$$
 e^{-Il}\sum_{e>q_*l}e^{-(\beta-\rho)(e-q_*l)}
               \Pr_{q_*}(u_l=e)\ll_\rho e^{-Il}l^{-1/2}
$$
by the maximal binomial mass bound. Hence the coefficients
of the exponent after rescaling by $e^{Il}$ are
$O_\rho(l^{-3/2})$. In an $r$-fold convolution at $l$ one
index is at least $l/r$. Bound its coefficient by
$O_\rho((r/l)^{3/2})$, choose its position in $r$ ways and
sum the others at their finite total mass. Summing with $1/r!$
gives $O_\rho(l^{-3/2})$ for the rescaled weighted $p_l$.
Divide by CD (9) to prove (15). Finally $i!C_i(L,u_L)$
differs from $(2u_L-L)^i$ by $O_i(L^{i-1})$ from repeated
indices, and (15) proves (14). In particular
$A_1=\Delta_L$.

For every fixed $h\ge0$ the remainder
$$
         \mathcal R_h=\mathcal P-\sum_{i=0}^h A_i P_{H,[i]}
$$
satisfies, for a sufficiently small $\kappa_h>0$ in (1),
$$
 \|\mathcal R_h\|_1\ll_h(L/\sqrt N)^{h+1},
 \qquad
 \sup_j\sum_{D,b'}|\mathcal R_h(j,D,b')|
                  \ll_h N^{-1/2}(L/\sqrt N)^{h+1}.
 \tag{16}
$$
Here the output variables $D,b'$ are the odd count and
minimum from the candidate. The full finite sum through $L$
has error $O_A(s^{-A})$ in $\ell^1$ when the modulus exponent
is chosen for $A$.

To prove this, work first in the model of PR Lemma 2 on
$t=\lfloor c_A N\rfloor$ fair signs from $v\le H$.
Choose the error power large enough for (16).
The density $\mathbf1_{\mathcal B_L}/p_L$ relative to fair
signs expands on products of the first $L$ signs. The
coefficient of a subset is the conditional mean of its
product on $\tau>L$. Summing coefficients of degree $i$
gives $A_i$. The model depends only on $U=u_t$, so the
conditional mean density at fixed $U$ is exactly
$$
                   \sum_{i=0}^L A_i\,\frac{C_i(t,U)}{\binom ti}.
 \tag{17}
$$
The model for the unconditioned measure weighted by the
product on $[i]$ similarly uses $C_i(t,U)/\binom ti$.
The $\ell^1$ cost of replacing all measures by their models
is smaller than any desired inverse power on increasing the
power in PR Lemma 2 and (5) above. Indeed
$\sum_i |A_i|\le2^L=s^{O(1)}$, and $N\gg s^\delta$.
This proves the full finite sum assertion.

By PR (8) the fair second moment of the discarded part in
(17) is at most
$$
      \sum_{i>h}^{L}\frac{\binom Li^2}{\binom ti}
        \le\sum_{i>h}\frac{(2L^2/t)^i}{i!}
                                  \ll_h (L^2/N)^{h+1}.
$$
We used $L<t/2$ for large $s$. Its first absolute moment is
therefore $O_h((L/\sqrt N)^{h+1})$. The full model law has
mass one for each $U$ and by PR (7) the model mass at any
date is $O(N^{-1/2})$ uniformly in $U$. These two bounds
give both assertions in (16).

## 5. The leading term at any fixed order

For $h\ge1$, let $\Pi_H(j,D,b')$ be the explicit profile of
PR §1. Subtract the lower **exact** signed components as in
$\mathcal R_{h-1}$. By (16) at order $h$, (14) and PR (1),
$$
 \sup_j\sum_{D,b'}\left|
    \mathcal R_{h-1}(j,D,b')-
      A_h M^{-h/2}\mathrm{He}_h(z_j)\Pi_H(j,D,b')\right|
            =o\left(N^{-1/2}(L/\sqrt N)^h\right).
 \tag{18}
$$
For $|z_j|\le C_2$ one can again use $P_H$ in place of
$\Pi_H$. Restricting to any fixed $B$ with $\xi(B)>0$,
(16) and PR (12) give
$$
 \|\mathbf1_{b'\in B}\mathcal R_{h-1}\|_{\rm TV}
   \sim \frac{|A_h|}{2M^{h/2}}\,
                      \xi(B)\mathbb E|\mathrm{He}_h(G_0)|,
                   \qquad G_0\sim\mathcal N(0,1).
 \tag{19}
$$
This also holds with only the date retained. The signed
mass of the same restriction is $o((L/\sqrt N)^h)$.

At $h=1$, $\mathbb E|G_0|=\sqrt{2/\pi}$, so (19) gives
(7). The probabilities of $B$ in the two laws tend to
$\xi(B)$ and differ by $o(L/\sqrt N)$ by the signed mass
estimate. Dividing by them proves the conditional version.
Equation (18) on central dates gives (8), since the
unweighted mass at that date in $B$ is bounded below by
a positive constant times $N^{-1/2}$ by ML (21), (25).
The same normalization argument gives its conditional form.

For the full clocks from $x$, put $j_0=s+(c-2)d$.
By (2) the phase in the leading law at date $J$ and odd
count $D_{\rm tot}$ satisfies the exact identity
$$
    J-j_0-N-\ell_c(D_{\rm tot}-d)
                        =J-\log_2 X-\ell_c D_{\rm tot}.
$$
The width uses the remaining $M=2N/\lambda$, and the
Gaussian coordinate is $z_{J-j_0}$. The main unweighted
profile from ML (25) applies at every date up to aggregate
$o(N^{-1/2})$ error over the odd count and minimum, by
(16) at $h=0$. That error alone would not resolve the
smaller change in (8). Higher terms in (18) likewise
require subtraction of the actual lower signed measures.

## 6. References and limits of the comparison

The inputs on integer trajectories are the manuscript estimates
[CL](candidate-law.md), [PR](parity-response.md),
[ML](minimum-local-time.md), [PP](prefix-projection.md),
[LD](local-descent.md), [TC](terminal-cap.md) and
[CD](critical-descent.md). For the earlier estimates on
candidate dates see [Descent dates](descent-dates.md).
The fluctuation identity used in (15) is due to
[E. Sparre Andersen](https://doi.org/10.7146/math.scand.a-10407),
*Mathematica Scandinavica* **2** (1954), 194–222. For the
published origin of the mixing method see
[T. Tao](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12, and
[arXiv v7](https://arxiv.org/abs/1909.03562v7).

These comparisons require the high scale in (3). No estimate
is being asserted for restarting from a particular fixed
integer. The error in (12) is for each allowed test of the
earlier path, uniformly over the later data. Total variation
on all earlier paths together is not asserted. The paper
arguments do not decide which integers eventually reach 1.
