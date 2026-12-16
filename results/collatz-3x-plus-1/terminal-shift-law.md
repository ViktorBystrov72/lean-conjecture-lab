# A necessary decay condition and a sufficient summability condition for translations

16 December 2026 · Research manuscript

Use $T(2x)=x,\ T(2x+1)=3x+2$, write $u_k(x)$ for the number of odd inputs in $k$ steps and $\mathscr L_k(x)=(u_k(x),T^kx)$. Put
$$
 \gamma=\log_2 3,\quad \sigma=1-\gamma/2,\quad
 \lambda=4/3,\quad \Gamma=2^{\mathbb Z}3^{\mathbb Z},\quad
 R_{k,d}=2^k3^{-d},\quad \pi_k(d)=2^{-k}\binom kd.
$$
Let $M_a$ be the full visit measure of [Integer clocks](integer-clocks.md), IC, in the coordinate $x/R_{k,d}$ at $\mathscr L_k(x)=(d,a)$. Write $\mathcal S_c\mu=c(y\mapsto cy)_*\mu$ for $c>0$, and $\tau_t\mu=(y\mapsto y+t)_*\mu$. The finite binary metric and its increasing limit on integer shifts are
$$
  g_q(A)=\mathbb E|u_q(X+A)-u_q(X)|,\qquad g(A)=\lim_q g_q(A),
$$
where $X$ has fair binary digits. Brackets $[x]$ below mean nearest integer, with any fixed tie rule.

Define two additive groups by
$$
 \begin{split}
   D_t(n)&=\frac{1+g([t\lambda^n])}{\sqrt n}\quad(n\ge1),\\
   \mathcal H_0&=\{t:D_t(n)\longrightarrow0\},\\
   \mathcal H_1&=\left\{t:\sum_{j\ge1}D_t(2^j)<\infty\right\}.
 \end{split}                                                       \tag{1}
$$
In particular any power saving $g([t\lambda^n])\ll_t n^{1/2-\delta}$ with $\delta>0$ suffices for membership in $\mathcal H_1$.

**Theorem.** The groups in (1) are modules over $\mathbb Z[1/6]$ and $\mathcal H_1\subseteq\mathcal H_0$.

1. If $(y\mapsto wy+t)_*M_a$ and $M_b$ have nonzero common part for $w\ne0$, then
$$
                       w\in\Gamma,\qquad t\in\mathcal H_0 .       \tag{2}
$$
The group $\mathcal H_0$ is contained in the group $\mathcal G$ of [Arithmetic restrictions on translations](terminal-translations.md), TT. In particular it has packing dimension zero.

2. Conversely, if $t\in\mathcal H_1$, then for **every** fixed $a$,
$$
         \boxed{\displaystyle
          \|\tau_{\lambda^{-m}t}M_a-M_a\|_{\rm TV}
                         \longrightarrow0\quad(m\to\infty).}       \tag{3}
$$
Here the norm is total variation mass. The same convergence holds for every finite measure absolutely continuous with respect to $M_a$. In particular a nonzero member of $\mathcal H_1$ would give uncountably many translations having nonzero overlap for each such nonzero measure.

3. There is also a conclusion at the original $t$. On the positive half-line put
$$
       \mathcal V=\sum_{e\in\mathbb Z,\ b\ge1}\mathcal S_{3^{-e}}M_b .
$$
This is a $\sigma$-finite sum of mutually singular terms. For every Borel set $B\subset(0,\infty)$ with $B+t\subset(0,\infty)$,
$$
       \boxed{\displaystyle \mathcal V(B+t)=\mathcal V(B)
                              \qquad(t\in\mathcal H_1).}          \tag{4}
$$
In fact the group of local translation symmetries in (4) lies between $\mathcal H_1$ and $\mathcal H_0$. By [The closed set of inverse values](terminal-carrier.md), TC (1), $\mathcal V$ equals $\mathcal H^\psi/\sqrt\sigma$ on the union of all sets $3^{-e}K_b$ of scaled inverse values, with the gauge of that paper.

The assertions do not give a nonzero member of either group in (1). The sufficiency assertions are implications under a stated arithmetic condition. In particular (4) does not identify which two individual endpoints would occur at a specific nonzero translation.

**Dependencies.** Necessity uses the comparison of [Affine intersections](terminal-affine.md), TA §§1–3, 6, 8. Sufficiency uses the regular prefixes and projection estimates of IC and the proof of [Joint projection](joint-projection.md), JP §§2–5 with unrestricted integer offsets. The projection needed here gains a factor $k^{-1/2}$ because one final pair of clocks and its endpoint are prescribed. We prove this refinement in §3. The author of TA and JP contributed the stopped-excursion argument of §4 and the regular truncation that remove a logarithmic loss in the summability hypothesis. Both directions also use the elementary estimates of [A universal return law](shift-entrance.md), SE §§1–2. The singularity assertion for the pieces of $\mathcal V$ uses [Real correction measures](terminal-density.md), TD (1), or [Separation by an early meeting](terminal-separation.md). The new project inputs include [Mixed moduli](mixed-moduli.md), alongside the published work specified in IC. These are paper arguments, without external review or formal verification of the new claims.

## 1. Comparing two cuts

We recall from SE (3), (11)–(13) and their proofs that for positions $X,3^jX+r$ at counts $0,j$, where $j\ge0$ and $r\in\mathbb Z$, the limiting expected absolute count difference $h$ and the probability $p_q$ of distinct labels at time $q$ satisfy
$$
 \begin{split}
          j\le h&\le j+C\sqrt{1+\log(1+|r|/3^j)},\\
          p_q&\le C\big(j+\sqrt{1+\log(1+|r|/3^j)}\big)/\sqrt q.
 \end{split}                                                       \tag{5}
$$
The latter estimate also holds at small $q$ by increasing $C$. Use zero for $h,p_q$ at $j=r=0$. The input may have any fixed odd coefficient on the unused digits. For an integer shift $A$, $g(A)=h(0,A)$ and hence $g(A)\ll\sqrt{\log(2+|A|)}$. Translation invariance of fair digits gives the triangle inequality and symmetry for $g_q,g$. In all limits in (1) a bounded rounding change therefore costs only $O(n^{-1/2})$ in $D_t(n)$.

For real $x$, $A=[x]$, start $X,X+A$ at equal counts. At a cut after $p$ letters denote the counts by $u,v$ and positions by $X',Y'$. Set
$$
            W=3^u2^{-p},\qquad B=[Wx],\qquad \widehat Y=X'+B .
$$
Give $\widehat Y$ the count $u$. Conditional on the low $p$ bits, the pair $Y',\widehat Y$ has initial gap $j=|u-v|$. Its higher position is $3^j$ times its lower position plus an integer $r$ satisfying
$$
             |r|/3^j\le 1+W+Z_p(X)+Z_p(X+A),                     \tag{6}
$$
where $Z_p(y)=T^p y-3^{u_p(y)}2^{-p}y$. Indeed $Y'=3^{v-u}(X'+B+WA-B-Z_p(X))+Z_p(X+A)$. If $v<u$, solve this relation for $\widehat Y$ instead. In both cases the unused common digits cancel in $r$. Since $u$ is binomial, $\mathbb E\sqrt W\le1$, and the two $\mathbb E\sqrt Z$ are bounded by the one-step contraction in JP (2). Thus the expectation of the square-root logarithm in (5) is $O(1)$.

Apply the triangle inequality between the three future counts of $X',Y',\widehat Y$ with their indicated initial counts. Taking a limit gives
$$
 \boxed{\displaystyle
      |g(A)-\mathbb E g(B)|\le g_p(A)+C,\qquad
      \Pr\{Y',\widehat Y\text{ have different labels after }q
                   \text{ further steps}\}
            \ll \frac{1+g_p(A)}{\sqrt q}.}                       \tag{7}
$$
The second bound is (5) averaged at the cut. For the first one, the true pair has limiting expected gap $g(A)$ and the canonical pair has conditional limit $g(B)$. The remaining comparison costs $\mathbb E h(j,r)\le g_p(A)+C$. All conditioning here is on a finite binary word.

For integer $n,j$ abbreviate $G(n,j)=g([t\lambda^n3^j])$, allowing negative $n$. For $N>n$ take $p=2(N-n)$ in (7). Then
$$
      \mathbb E G(n,U-(N-n))\le 2G(N,0)+C,\qquad
                            U\sim\operatorname{Bin}(2(N-n),1/2).
                                                                    \tag{8}
$$
We shall also use $|G(n,j+1)-G(n,j)|\ll1$. For any integer $A$, compare the pair $X,X+A$ with $3X,3(X+A)$ at initial count one on both latter branches. The two cross comparisons cost $h(1,0)$ each, so $|g(3A)-g(A)|\le 2h(1,0)$. Rounding costs a bounded amount.

The module assertion in the theorem now follows. Addition and negation cost bounded rounding errors. Division by three uses the last comparison. For division by two use the exact identity $2g(2A)=g(A)+g(3A)$ from the common first letter, and again absorb rounding. To see $\mathcal H_1\subseteq\mathcal H_0$, take a dyadic $N\in[2n,4n)$ in (8). Every $|j|\le\sqrt n$ has binomial probability $\gg1/\sqrt n$. If $G(n,0)\ge\epsilon\sqrt n$ along a subsequence, the bounded successive differences give $G(n,j)\ge\epsilon\sqrt n/2$ over $\gg_\epsilon\sqrt n$ such integers, contradicting $G(N,0)=o(\sqrt N)$ along dyadic $N$.

## 2. Necessity at the full horizon

By TA (1) and the reduction of its §1, it is enough to consider slope $3^e$ with integer $e\ge0$ and to treat $z=3^{-e}t$. All the changes of intercept lie in $\pm\Gamma$ and are reversible on the module $\mathcal H_0$. For this section define $G$ with $z$ in place of $t$.

We first spell out the uniformity in a shifted central count that we need from TA. For a sufficiently small fixed $\rho>0$ and each fixed $C_0$,
$$
 \sup_{|j|\le C_0\sqrt n}
    g_{\lfloor 2\rho n\rfloor}([z\lambda^n3^j])=o(\sqrt n).        \tag{9}
$$
For $j=0$ this is the last assertion of TA §8. Here is the extension. In its notation take $l=2n$ and $u_*=u_c+j$. Along any proposed violating subsequence, pass to a limit $2j/\sqrt l\to x_0$. In TA (12), (13), (19), (20) use the first Brownian driver from $x_0$, with the same heat kernel. The compensated product in (19) and its nonnegative deficit in (20) are unchanged. For the upper comparison at contact, starting gaps $o(\sqrt l)$ give immediate contact in the limit by the first-tie estimate cited there. At any other fixed scaled separation the independent drivers up to contact give the claimed comparison. In the positive-deficit argument discard the first $\lfloor\eta q/16\rfloor$ times as in TA §8. The normal variances on the remaining times are bounded below for fixed $\eta,\rho$, so one compact set away from zero works also when $x_0=0$.

Consequently for each fixed $\eta>0$ sufficiently small there is $0<r_\eta\le\eta$ such that TA (26) holds along this subsequence with $|\xi(u)-x_0|\le r_\eta$. Indeed if every such $u,c$ had expected activity at least $\eta q/2$, their integrated deficit would be bounded below positively. Take $L>|x_0|+2$ sufficiently large to absorb the two Gaussian tails, then choose the local comparison interval of TA (3). This contradicts TA (5). The smallness condition on $\rho$ is independent of the fixed central band.

With $j_c=u_c-u_0$ compare the second input of TA (26) to
$$
                    3^{j_c+j}X_a+3^{j_c+j-e}c .
$$
These two inputs differ by the exact factor $3^{u-u_*+e}$. Their expected number of different parity letters through $q=\lfloor\rho l\rfloor$ is $O((1+|u-u_*+e|)\sqrt q)$ by summing (5) at zero offset. The additive shift $3^{j_c+j-e}c$ differs from $[z\lambda^n3^j]$ by at most $\exp(O_{L,e}(\sqrt l))$. This costs $O_{L,e}(\sqrt q\,l^{1/4})$ letters by (5) at zero count gap. Thus the upper limit of the expected mismatch fraction for the integer shift in (9) is at most $\eta/2+C r_\eta/\sqrt\rho$. Send $\eta$ to zero. Its expected mismatch count is the second moment of the signed gap by conditional fair increments. Cauchy–Schwarz proves (9).

Now (7) at $p=2\lfloor\rho n\rfloor$ implies uniformly on any fixed central band of $j$
$$
  G(n,j)\le o(\sqrt n)+
   \mathbb E G(n-p/2,j+U-p/2),\qquad U\sim\operatorname{Bin}(p,1/2).
                                                                    \tag{10}
$$
Iterate a fixed number $r$ of times, with independent binomials and the successive deterministic lengths. At every cut the accumulated offset $J$ is a centered binomial with variance at most $n/2$. The error from (7) outside a fixed band is bounded by $C\sqrt n$ times its probability, since $g_p\le\sqrt p$ by the signed martingale. For fixed $r$ these probabilities can be made arbitrarily small by enlarging the bands before taking the limit. At the last cut the remaining length parameter is $n_r=(1-\rho)^r n+O_r(1)$ and
$$
       \mathbb E G(n_r,J)\ll_z \sqrt{1+n_r}+n^{1/4}
$$
by (5) at zero gap and the variance bound. Divide by $\sqrt n$, let $n\to\infty$ and then $r\to\infty$. This proves $z\in\mathcal H_0$ and hence (2). The implication $\mathcal H_0\subseteq\mathcal G$ follows from TT (5)–(7) by $g_q\le g$.

## 3. Joint projection with one prescribed final label

We need a refinement of JP for two branches. First note the following one-branch bound. There are absolute $c_1,\kappa_1>0$ such that, uniformly for $|d-k/2|\le c_1k$, any odd $Q\le e^{\kappa_1 k}$, any class $b$, and each fixed positive $a$,
$$
 \#\{x\in\mathbb Z:x\equiv b\bmod Q,\ \mathscr L_k(x)=(d,a)\}
                    \ll_a R_{k,d}/(Q\sqrt k).                    \tag{11}
$$
For $Q=1$ repeat IC §§6.1–6.2 with no extra digits. In the notation there, the proof of IC (22) requires just $s=O(d)$ and $s-\gamma d\ge(1/4+\epsilon)d$ for fixed $\epsilon>0$. Indeed the discarded words have at most $d-\lfloor31d/32\rfloor$ odd inputs in the first $\lfloor d/4\rfloor$ steps. The range $Y=a2^{s-\gamma d}$ absorbs the binary period, and the remaining density comparison uses only the prefix bound IC (21) and the supremum of the last negative-binomial mass. By IC (17) the result is $\rho_{d,s}(a)\ll_a d^{-1/2}$. Sum over the initial even run $i$ with weights $2^{-i}$ and $s=k-i$. For $i\le\sqrt k$ the displayed gap in the proof holds by taking $c_1$ sufficiently small, since $2-\gamma>1/4$. For larger $i$ use IC (17) alone. This proves (11) at $Q=1$. IC (32) now proves it at the other moduli on reducing $\kappa_1$. Nonpositive starts do not reach positive $a$.

**Lemma.** Let $I$ have length $H=cR_{k,d}$ for fixed $c>0$, let $X$ be uniform on its integers, and use $X,X+A$ with arbitrary $A\in\mathbb Z$. Fix sufficiently small $\epsilon>0$ and let $q=\lfloor\epsilon k\rfloor$. Let $F$ be any test in $[0,1]$ of the two labels at $q$ which vanishes unless the first branch attains $\mathscr L_k(X)=(d,a)$. Here the final event is read by continuing the first label. Uniformly in $|d-k/2|\le c_2 k$ for sufficiently small $c_2>0$, any odd $Q\le e^{\kappa q}$ and any class $b$,
$$
 \left|\mathbb E(F\mid X\equiv b\bmod Q)-\mathbb E F\right|
                  \ll_{a,c,\epsilon} k^{-1/2-\xi}                 \tag{12}
$$
for absolute $\xi,\kappa>0$. The test may depend on the whole continuation from $q$.

**Proof.** Define $F$ to be zero at every auxiliary pair of labels whose first continuation lacks the stated final label. Use JP §§2–5 at time $q$ with two branches, both initial counts zero and $\omega=1/4$. Take $\kappa$ no larger than in JP. Choose $c_2,\epsilon$ small enough that $H\ge2^{2q}$, and that (11) applies at every remaining length $k-i$ with $0\le i\le q$, remaining count $d-C$ with $0\le C\le 2q$, and modulus at most $3^{2q}Q$. These are fixed strict inequalities for sufficiently small choices.

We detail where the extra factor $k^{-1/2}$ enters. Use the two auxiliary rows JP (8), (9) in the version with the translations $B_i(u)$ retained. In each comparison the exceptional histories are read on the first $q$ bits. On any such history the first actual label at $q$, and each retained auxiliary version of it, has a count $0\le C\le 2q$ and a position affine on the remaining digits with multiplier $3^C$. In the first row this follows directly from JP (8), where the translation is fixed by the first count. In the second row the multiplier of the unused integer in the reference position is $3^{u+v}$ at the cut $L=\lfloor q/2\rfloor$. The floor with exponent $h'_1$ in JP (9) changes it to the **integer** $3^{u+v+h'_1}$, also for $h'_1<0$, since $u+v+h'_1\ge0$ on the retained rows. The later actual steps update count and multiplier together. The count bound follows from the retained central windows and the mesh error $o(q)$.

Conditional on the low $q$ bits under either law, the unused integer runs through one class of step $Q_0$ with $Q_0=Q$ or 1 and has $H/(2^qQ_0)+O(1)$ possibilities. Thus any retained version of the first position runs through a class of step $3^C Q_0$. By (11), the conditional probability that its continuation has the prescribed first label is at most
$$
  C_a\,\frac{R_{k-q,d-C}}{3^C Q_0\sqrt k}\,
                \frac{2^q Q_0}{H}\ll_{a,c} k^{-1/2}.             \tag{13}
$$
This uses $R_{k-q,d-C}=R_{k,d}3^C2^{-q}$, independently of the offset. Consequently the two row replacement errors of JP §4 gain this factor, using (13) for each side on which the test could be nonzero. A discarded row has value zero. The frequency of the exceptional histories is bounded as in JP since the low digits are uniform up to exponential errors.

It remains to apply the same gain to the signed density comparison of JP §5. Use its notation $r$ for the chosen reference, $u,v$ for its two piece counts and $Z$ for its position at $L$. For fixed category $r,u,k',v,h'$ one sums a periodic density difference on an interval of length $H'=H3^{u+v}2^{-L}$ with modulus $P=3^{u+v}Q_0$. Its argument can have the fixed phase translation in JP §5. The first auxiliary position is
$$
                \left\lfloor 3^{h'_1}(Z+b_*)\right\rfloor
$$
for a real $b_*$ fixed by the category and the data. For example if the first branch is the reference, $b_*=0$ and $h'_1=0$. On any one class of $Z\bmod P$, increasing $Z$ by $P$ increases this position by $3^C Q_0$ with $C=u+v+h'_1\ge0$. This holds for a negative $h'_1$ as well. The first final label therefore permits at most
$$
                  C_a\,R_{k-L,d-C}/(3^C Q_0\sqrt k)
                             \ll_{a,c} H'/(P\sqrt k)             \tag{14}
$$
integers in that class by (11). Multiplying by the absolute density discrepancy on the class and dividing by $H'$ gives, on summation, $O_{a,c}(k^{-1/2})$ times its normalized $L^1$ norm. This works even if the reference is the second branch.

Use (14) both for the retained signed difference of JP (11) and for the two nonnegative discarded densities of JP (10), including their projections. Thus the summed bounds in JP §5 each gain $k^{-1/2}$. The interval-boundary and normalization errors there are already exponentially small. The comparison to the same unrestricted auxiliary law in JP now proves (12). $\square$

## 4. One transition with Gaussian weights

### 4.1. Keeping a terminal segment

Use IC's reverse letters for an exact label $(d,a)$ at $k$. After disregarding the initial even run there are $d$ strings of the form $10^{g-1}$ in the forward parity word. Read their lengths from the terminal end and denote the successive totals by $S'_i$. Write
$$
 \mathcal R_r(K)=
       \{|S'_i-2i|\le K+i^{3/4}\text{ for every }1\le i\le r\}.
$$
These are $G_r(K,1)$ in IC. We keep $K\ge1$ fixed until the final limit. If the first $q$ letters are removed while $d-u_q\ge r$, the condition reads identically from the continuation, including when its initial letters are zeros.

We record a bound for $0.89d\le r\le0.97d$, $|d-k/2|\le c_4 k$ and $Q$ odd with $Q\le e^{\kappa_4 k}$. Here $c_4,\kappa_4$ are sufficiently small positive constants. The left side of (11) with $\mathcal R_r(K)$ additionally imposed is at most
$$
 C_{a,K}\frac{R_{k,d}}{Q}
     \left(k^{-1/2}e^{-c(d-k/2)^2/k}+k^{-10}\right).              \tag{14a}
$$
For $Q=1$ the part satisfying $\mathcal R_r(K)$ but failing $\mathcal R_d(K)$ costs $O_{a,K}(R_{k,d}e^{-c\sqrt k})$.

Indeed, first take $Q=1$. If the shorter restriction holds but the longer one fails, retain the good prefix of length $b=\lfloor0.85d\rfloor$. Some tail increment beyond $r$ differs from its mean by at least $c d^{3/4}$, using $r^{3/4}-b^{3/4}\gg d^{3/4}$. Independent geometric letters have probability $O(d e^{-c\sqrt d})$ of this union. Transport through the good prefix by IC (6), with $B_b\ll 2^K$, $3^{d-b}W_b\le1$ since $1.70>\gamma$, and $O_K(d)$ possible prefix totals. This proves the error for odd starts in the normalized densities, and summing over the initial even run with weights $2^{-i}$ gives the stated bound.

For $\mathcal R_d(K)$ telescope IC (9) down to $b_0=\lfloor d^{1/4}\rfloor$. To any fixed inverse power accuracy in $d$, its density at an odd-start total $s$ is a convolution of the good density at $b_0$ with the law of the remaining $d-b_0$ independent geometric letters. The first density has bounded total by IC (11) and totals within $O_K(d^{1/4})$ of $2b_0$. By the negative-binomial formula and Stirling's bound the second mass at $v=O(d)$ is $O(d^{-1/2}\exp(-c(v-2(d-b_0))^2/d))$. This bound includes the far tails by exponential concentration, reducing $c$ there. For the even run $i\le\sqrt k$, use $s=k-i$, absorbing the $O_K(\sqrt k)$ total shift into the Gaussian constants. For larger $i$ sum the exponentially small weights using IC (17). This proves (14a) for $Q=1$.

For the other moduli apply IC (34a) on $[1,aR_{k,d}]$ at a sufficiently small fixed positive fraction of $k$, with error power 12. The event with $\mathcal R_r(K)$ is read from that label since $d-r\ge0.03d$. This interval includes all possible starts by the nonnegative correction. The endpoint cost is exponentially small relative to $R_{k,d}$ for sufficiently small $\kappa_4$. This proves (14a).

### 4.2. The true and translated positions

Fix an interval $J$ of positive length compactly contained in $(0,\infty)$ and a positive root $a$. Put $r(l)=\lfloor0.46l\rfloor$ and for real $s$ set
$$
 \begin{split}
   A(l,d)&=[sR_{l,d}],\\
   F_s(l,d;\mathcal B)&=
    \Pr\big\{\mathscr L_l(X)=(d,a),\
                (u_l(X+A(l,d))-d,T^l(X+A(l,d)))\in\mathcal B\big\},
 \end{split}
$$
where $X$ is uniform on the integers in $R_{l,d}J$ and $\mathcal B\subseteq\mathbb Z^2$ is any set of allowed outcomes. Write $F_s^K$ for the same probability requiring $\mathcal R_{r(l)}(K)$ also on the first input. The shortcut rule on all integers is used in intermediate comparisons. The subtraction of $d$ is important when passing from one length to another.

Take an even $l$ and an even $p=2\lfloor\alpha l/2\rfloor$ with sufficiently small fixed $\alpha>0$. Write $l'=l-p$, $q=\lfloor\epsilon l'\rfloor$ with $\epsilon$ as in §3. Use the following random variables on **fair bits** with initial shift $A=A(l,d)$:
$$
    S_i=2u_i(X)-i,\quad J_i=|u_i(X+A)-u_i(X)|,\qquad j=l/2-d.
$$
At the cut $p$ compare the actual second branch to the canonical one in §1 with $x=sR_{l,d}$. Write $\mathcal E$ for disagreement of their labels after another $q$ steps. Then for $|j|\le c_3 l$ at sufficiently small $c_3$ and all large $l$,
$$
 \begin{split}
 F_s^K(l,d;\mathcal B)\ \ge\
 &\sum_{u=0}^{p}\pi_p(u)F_s^K(l',d-u;\mathcal B)\\
 &-\frac{C_{a,J,K}}{\sqrt l}
       \left(l^{-\xi}+\mathbb E\big[{\bf1}_{\mathcal E}
                  e^{-c(j+S_{p+q}/2)^2/l}\big]\right).
 \end{split}                                                       \tag{15}
$$
The fixed cut fractions are allowed in the constant. There is no dependence on $s$ or $\mathcal B$.

First weaken $\mathcal R_{r(l)}(K)$ to $\mathcal R_{r(l')}(K)$ at the initial law, at exponentially small cost in $\sqrt l$ by §4.1. Choose $c_3,\epsilon,\alpha$ sufficiently small, in that order subject to §3, so that the lengths $r(l),r(l')$ are between $0.89$ and $0.97$ times every count in $[d-p-q,d]$, with the small linear tolerances for (11), (12) and (14a) satisfied at all the remaining lengths. This is possible because $0.46/(1/2)=0.92$. Also take $3^{p+q}\le e^{\kappa_4(l-p-q)}$ and $3^p\le e^{\kappa q}$.

Condition on the first $p$ low bits. The canonical replacement $\widehat Y=X'+B$ has $B=A(l',d-u)$ and count $u$. Off $\mathcal E$ the final tests coincide. Even on $\mathcal E$ the first label and regularity are still required. Given the first $p+q$ bits, this first branch runs over one class of step $3^{u_{p+q}}$ at the new scale. Use (14a) exactly as in (13) with remaining target $d-u_{p+q}$ and time $l-p-q$. Their deviation from the center is $-j-S_{p+q}/2$, which gives the Gaussian in (15). The low bits are fair up to exponential errors.

Given the first $p$ bits, $X'$ runs through one class modulo $3^u$ in $R_{l',d-u}J+Z_p(X)$ up to endpoint rounding. Removing the translation changes total variation by $O_J(((3/2)^p+3^u)/R_{l',d-u})$, exponentially small uniformly in $u$. Apply (12) to the canonical pair. From the labels after $q$ further steps we read the entire test, including $\mathcal R_{r(l')}(K)$, with required first label $(d-u,a)$ in the new frame. Its discrepancy is $O_{a,J}(l^{-1/2-\xi})$. Finally $u$ has law $\pi_p$ to exponential accuracy. This proves (15).

### 4.3. Two elementary estimates on rare deviations

Use a common filtration $(\mathcal F_i)$ to which both $S$ and $H$ are adapted. Let $S_0=0$ and let the sign $S_{i+1}-S_i$ be fair conditional on $\mathcal F_i$. Let $H$ be the count height of an excursion from one killed on first hitting zero, driven by fresh bits in this filtration. It stays zero thereafter. We require no independence between the two processes. By the martingale increments and the elementary first-tie bound from SE §1.3 we have
$$
 \mathbb E H_i=1,\qquad \Pr(H_i>0)\ll(i+1)^{-1/2},\qquad
 \mathbb E((H_b-H_a)^2\mid\mathcal F_a)\le b-a
                     \quad (b\ge a).
$$
The first-tie bound is uniform in the position offset. For example stop also at height $\lceil\sqrt i\rceil$ and use the Green estimate of SE §1.1. For $y\ge1$, $n\ge1$ we claim
$$
 \mathbb E[H_n{\bf1}_{\max_{i\le n}|S_i|\ge y\sqrt n}]
                                          \ll e^{-c y^2}.         \tag{15a}
$$
Partition the times into blocks $(a,b]=(\lfloor n/2^{h+1}\rfloor,\lfloor n/2^h\rfloor]$ for $h\ge0$, skipping empty blocks. Some block must have displacement from its own start at least $c_0y\sqrt n\,2^{-h/4}$, choosing $c_0$ with $c_0\sum_{h\ge0}2^{-h/4}<1$. The conditional probability of this event $B_h$ given $\mathcal F_a$ is at most $P_h=C\exp(-c y^2 2^{h/2})$ by the maximal sign inequality. The martingale property and conditional Cauchy–Schwarz give
$$
 \mathbb E[H_n{\bf1}_{B_h}]=\mathbb E[H_b{\bf1}_{B_h}]
       \le P_h+\Pr(H_a>0)\sqrt{b-a}\sqrt{P_h}.
$$
Since $b-a\le a+1$, summation proves (15a).

For two initial labels with parameters $j_0,r_0$ as in (5) write $D=1+j_0+\sqrt{\log(1+|r_0|/3^{j_0})}$. If $L_n$ denotes distinct labels at $n$, we also have
$$
  \Pr(L_n,\ \max_{i\le n}|S_i|\ge y\sqrt n)
                       \ll D n^{-1/2}e^{-c y^2}.                 \tag{15b}
$$
Indeed $L_n$ implies $L_a$ on every block. By (5), $\Pr(L_a)\ll D/\sqrt{a+1}$. Multiply by $P_h$ and sum using $(a+1)^{-1/2}\ll 2^{h/2}/\sqrt n$. Both bounds hold conditionally when starting at any given history. In (15b) the sign driver may be a third branch, since only conditional fairness was used for the block.

### 4.4. Summing the weighted error over target counts

Put $s=t\lambda^{-m}$ with integer $0\le m<l$. For each integer $b\ge0$ use the shell $b\sqrt l\le |j|<(b+1)\sqrt l$ and take $N_b(l)$ to be the least power of two at least $32(b+1)^2 l$. Throughout this paragraph $G$ uses $t$. We show
$$
 \frac1{\sqrt l}\sum_{j\ {\rm in\ shell}}
     \mathbb E\big[{\bf1}_{\mathcal E}e^{-c(j+S_{p+q}/2)^2/l}\big]
 \ \ll\ e^{-c' b^2}\left((b+1)^2D_t(N_b(l))
                          +\sqrt{\log(l+2)/l}\right).             \tag{15c}
$$
The sum can be restricted to any subset of the shell. All experiments use a common first branch $X$ with fair bits. For $A=[t\lambda^{l/2-m}3^j]$ on this shell, (8) and the central binomial lower bound give
$$
      \sum_j(1+g_p(A))\ll N_b(l)D_t(N_b(l)).
                                                                    \tag{15d}
$$
Indeed the parent binomial has variance comparable to $N_b(l)$ and each requested exponent has probability $\gg1/\sqrt{N_b(l)}$. This estimate still holds if the common value $n=l/2-m$ in $G(n,j)$ is replaced by any integer $|n|\le l$, and the exponents by distinct integers of absolute value at most $2(b+1)\sqrt l$.

The case $b=0$ follows from (7), (15d). Take $b\ge1$. On $|S_{p+q}|\le b\sqrt l$ use the Gaussian bound $e^{-cb^2/4}$ and (7), (15d) again. On its complement either the first $p$ steps or the next $q$ have maximal displacement from their own start greater than $b\sqrt l/2$. For the second possibility apply (15b) conditionally at $p$ to the actual and canonical second branches. By (6) the mean of their $D$ is $O(1+g_p(A))$. This gives (15c) for this part.

For the first possibility put $E=\{\max_{i\le p}|S_i|>b\sqrt l/2\}$. At a time $i$ put
$$
     R_i^*=\sqrt{1+\log(2+3^{u_i(X)}2^{-i}+Z_i(X)+Z_i(X+A))}.
$$
By (5), (6) the required probability is at most
$$
             Cq^{-1/2}\mathbb E[(J_p+R_p^*){\bf1}_E].
$$
The square-root moments of the three positive terms in the logarithm are uniformly bounded. Thus $\mathbb E(R_p^*)^2\ll1$ and $\mathbb E\max_{i\le p}(R_i^*)^2\ll\log(l+2)$, the latter by a union bound and integration of the exponential tail for the logarithm. The $R_p^*$ term gains $O(e^{-c b^2})$ by Cauchy–Schwarz.

Let $\tau$ be the first even $i\le p$ with $|S_i|\ge b\sqrt l/4$, or infinity if none. The event $E$ forces $\tau\le p$ for large $l$, and $\Pr(\tau\le p)\ll e^{-c b^2}$. Split $J_p$ into the heights at $p$ of the excursions started by all departures before $p$, each killed on its first return. There is at most one positive term. For a departure at time $i<\tau$, the maximum of $|S|$ through $i+1$ is at most $b\sqrt l/4+2$. Thus $E$ requires displacement at least $b\sqrt l/8$ on the remaining steps after that departure. By (15a) the conditional expected contribution of this excursion on $E$ is $O(e^{-c b^2})$ given its start at height one. This also holds for a shorter remaining horizon by the same threshold, enlarging the constant at bounded $b$. Sum over such departures to get $O(e^{-c b^2}g_p(A))$.

At $\tau\le p$ drop the condition $E$ for all later departures, including the one out of $\tau$ if present. Each contributes conditional mean one when started, by the killed martingale. The conditional expected total from these starts is bounded by the expected number of all future departures. This is the limiting expected height from the actual pair at $\tau$ minus $J_\tau$. Compare to the canonical shift at that time just as in (6)–(7). Conditional on the history, the limiting comparison cost is at most $J_\tau+CR_\tau^*$ by (5). The resulting bound after subtracting $J_\tau$ is
$$
             G\left((l-\tau)/2-m,\ j+S_\tau/2\right)+CR_\tau^* .
$$
The stopping rule uses only the common first sign walk. At a fixed history of that walk the exponents $j+S_\tau/2$ are distinct integers of absolute value at most $2(b+1)\sqrt l$ by the bounded overshoot. The first argument is a common integer of absolute value at most $l$. Apply (15d) **before** averaging over the stopped histories. This sum receives the factor $\Pr(\tau\le p)\ll e^{-c b^2}$. The remaining $O(\sqrt l)$ correction terms have individual expectations on $\{\tau\le p\}$ bounded by $O(e^{-c b^2}\sqrt{\log(l+2)})$ by the maximal moment above. With the two factors $1/\sqrt l$ and $1/\sqrt q$ this proves (15c).

## 5. Iteration with summable errors

Suppose $t\in\mathcal H_1$. Start at even $k\to\infty$ with $d=k/2$ and iterate (15) at the successive even lengths $l$, stopping at the first length $l_0\le L$, where $L$ is a large fixed integer. Thus $(1-\alpha)L\le l_0\le L$. Use
$$
                 s=t\lambda^{-m},\qquad 0\le m\le L
$$
with $m$ an integer. The two applications will be $m=L$ and $m=0$. At each intermediate length retain only
$$
          |d-l/2|\le w_l\sqrt l,\qquad
          w_l=\sqrt{C_0\log(2+\log_2 l)}                          \tag{16}
$$
with a sufficiently large absolute $C_0$. The discarded terms in the main sum are nonnegative. For large $L$ all retained terms meet (15). We estimate the total error after dividing by $\pi_k(k/2)$.

At the top length $k$ the cost after division tends to zero for each fixed $m$ by $s\in\mathcal H_1\subseteq\mathcal H_0$, using (7) and dropping the Gaussian weight. At every subsequent $l$, the coefficient reaching a given $d$ is at most
$$
                 \pi_{k-l}(k/2-d)\ll_\alpha k^{-1/2}.
$$
Indeed the product sum without the intervening restrictions is exactly this binomial probability, and $k-l\gg_\alpha k$. Division by $\pi_k(k/2)$ now costs only a constant for each $d$. By (15c), the resulting normalized error at length $l$ is at most a constant depending on $a,J,K$ times
$$
          w_l l^{-\xi}+\sqrt{\log(l+2)/l}
            +\sum_{b\ge0} e^{-c b^2}(b+1)^2D_t(N_b(l)).           \tag{17}
$$
For each $b$ any dyadic $N_b(l)$ is used at most a bounded number of times, independently of $b$, since the lengths decrease at least geometrically. Also $N_b(l)>L$. Thus summation over lengths and then over $b$ bounds the last term by a constant times $\sum_{2^j>L} D_t(2^j)$. The first two terms are summable over the geometric lengths as well. Consequently after $k\to\infty$ the normalized total error tends to zero with $L$ for fixed $K$, uniformly for the indicated choices of $m$ and all $\mathcal B$.

We give a lower estimate for the **unrestricted** $F_s$ whenever at the bottom
$$
 F_s(l_0,d_0;\mathcal B)
                =\Pr\{\mathscr L_{l_0}(X)=(d_0,a)\}
       \quad\text{for }|d_0-l_0/2|\le C\sqrt{l_0}.                \tag{18}
$$
Here $C>0$ is fixed. Assume this for all bottom lengths that occur, for sufficiently large $L$ depending on $C$. For each such $d_0$ the accumulated coefficient, before the restrictions, is $\pi_{k-l_0}(k/2-d_0)$. Condition the corresponding $k-l_0$ fair bits to have that sum. At an intermediate length $l$ the remaining target is $d_0$ plus the count among the last $l-l_0$ of these bits. Its conditional mean differs from $l/2$ by at most $C\sqrt{l_0}$. The sampling-without-replacement bound gives probability $O(e^{-c w_l^2})$ of violating (16) for large $L$. The sum over the geometric lengths tends to zero with $L$ by the choice of $C_0$. This estimate is uniform in $k$ and the bottom target.

For fixed $L$, $\pi_{k-l_0}(k/2-d_0)/\pi_k(k/2)\to1$ uniformly on the finite set of possible bottom data. By IC (1), the right side of (18) equals
$$
            \pi_{l_0}(d_0)\big(M_a(J)/|J|+o_{a,C,J}(1)\big)
$$
as $L\to\infty$. At the top use $F_s\ge F_s^K$ and at the bottom sum $F_s^K$ over the band in (18). The total loss in this band from $\mathcal R_{r(l_0)}(K)$ tends to zero on taking $L\to\infty$ and then $K\to\infty$. Indeed failure implies failure of $\mathcal R_{d_0}(K)$, and IC (23) gives this bound uniformly on the band after multiplying each probability by $\sqrt{l_0}$. For initial even runs up to $O(\log l_0)$ apply IC (23) with the band enlarged by a fixed amount and sum their geometric weights. Longer runs are negligible by IC (17) as in IC §8. The band contains $O_C(\sqrt{l_0})$ targets.

The limiting binomial mass of the band is $\Pr(|Z|\le2C)$ for a standard normal $Z$. Taking $C$ arbitrarily large proves
$$
 \lim_{L\to\infty}\liminf_{\substack{k\to\infty\\ k\ {\rm even}}}
      \frac{F_s(k,k/2;\mathcal B)}{\pi_k(k/2)}
                          = \frac{M_a(J)}{|J|} .                 \tag{19}
$$
The matching upper bound is IC (1) at the top. The sets $\mathcal B$ and $m$ may depend on $L$ as specified above. No rate for the central asymptotic IC (1) was required.

## 6. The two limits of joint visits

### 6.1. Small translations

Use $m=L$ and $\mathcal B=\{(0,a)\}$. For every fixed $C$ and every bottom target in (18),
$$
       |sR_{l_0,d_0}|\le |t|\lambda^{-L/2}3^{C\sqrt L}=o(1).
$$
Thus $A(l_0,d_0)=0$ and (18) holds. Fix a positive compact interval $J\subset(0,\infty)$ of positive length. For large $L$, $J+s$ is also positive. At the top let $R=R_{k,k/2}$. Give every selected first start $X$ of (19) mass $1/(R\pi_k(k/2))$ at $(X+A(k,k/2))/R$. For fixed $L$ and growing $k$, any weak limit along a converging subsequence of these finite measures is dominated both by $\tau_s(M_a|_J)$ and by $M_a$. The first domination follows from IC (1) and $A(k,k/2)/R\to s$. The second uses injectivity of the translation on starts and the identical second label. The measures are supported in a fixed compact interval. Their lower limiting mass tends to $M_a(J)$ by (19), since the number of integers in $RJ$ is $R|J|+O(1)$.

Exhaust the positive half-line by such $J$ and use that $M_a$ has no atom at zero. The common part of $\tau_s M_a$ and $M_a$ thus has mass tending to $\|M_a\|$. Their equal total masses prove (3). For a finite measure $fM_a$ approximate $f$ in $L^1(M_a)$ by bounded continuous functions of compact support. For each approximant the translation error is bounded by its supremum times the error in (3), plus its modulus of continuity at $|s|$ times $\|M_a\|$. This proves the absolute-continuity assertion.

If $t\ne0$, choose a subsequence of $s_i=t\lambda^{-m_i}$ for which the translation errors of a given nonzero measure $\mu=fM_a$ sum to less than $\|\mu\|$ and $|s_{i+1}|<|s_i|/4$. Every sum $\sum_i e_i s_i$ with $e_i\in\{0,1\}$ gives a distinct translation. The finite partial sums cost at most the sum of the errors by the triangle inequality. Pass to the limit using weak convergence and lower semicontinuity of the total variation norm. Each of the uncountably many translated measures has nonzero common part with $\mu$.

### 6.2. A fixed translation on the union of the carriers

Use $m=0$. Take a fixed positive compact interval $J$ of positive length with $J+t\subset(0,\infty)$. At the bottom, for $d_0$ in (18), every $X+A(l_0,d_0)$ is positive for large $L$ and at most $C_{J,t}2^L$. Its position after $l_0$ steps is at most $(3/2)^L(C_{J,t}2^L+1)$. Thus (18) holds with the **finite** set
$$
       \mathcal B_L=\{(e,b):|e|\le L,\quad 1\le b\le 2^{3L}\}
$$
for large $L$. The constants in the projection and transition errors were independent of this set.

At the top use again the translated point $(X+A(k,k/2))/R$ with mass $1/(R\pi_k(k/2))$. For fixed $L$, a limit of the selected measures is dominated by $\tau_t(M_a|_J)$. It is also dominated by
$$
              \sum_{(e,b)\in\mathcal B_L}\mathcal S_{3^{-e}}M_b .
$$
Indeed at second count $k/2+e$ the natural scale is $3^{-e}R$ and the ratio $\pi_k(k/2+e)/\pi_k(k/2)$ tends to one. Apply IC (1) separately to every fixed pair in the sum, using injectivity on the starts. By (19) the missing mass tends to zero as $L\to\infty$. For each Borel set the missing mass bounds the deficit in domination by $\mathcal V$. Exhausting the domain of positive translated values proves
$$
            (\tau_t M_a)|_{(0,\infty)}\le\mathcal V .
                                                                    \tag{20}
$$

TD (1) at zero time shows that the summands of $\mathcal V$ are pairwise mutually singular for distinct $(e,b)$. Their countable family admits disjoint full-measure sets, so the sum is $\sigma$-finite. By $\mathcal S_{3^{-e}}\mathcal V=\mathcal V$ and $3^e t\in\mathcal H_1$, (20) gives the same domination for each translated summand. These translated summands are still mutually singular. Summing on their disjoint full-measure sets gives $(\tau_t\mathcal V)|_{(0,\infty)}\le\mathcal V$. Apply the same assertion to $-t$ to get (4). The Hausdorff measure description follows from TC (1), disjointness up to null sets and the scaling rule for its gauge.

For completeness, the local translation symmetries in (4) form an additive group. The inverse property follows by swapping sets. For a sum of two shifts, apply the nonnegative shift first if the signs differ, keeping the intermediate set positive. If (4) holds for $t$, take a bounded positive interval of positive $\mathcal V$-mass with positive translate. Such intervals exist arbitrarily far out by the three-power scales. By decomposing both measures into the indicated countable families, some translated summand has nonzero common part with another summand. Undoing their powers of three reduces this to (2), whence $t\in\mathcal H_0$. This proves the theorem. $\square$

## 7. A sufficient condition on one real sequence

Here is a direct comparison to TT. In its notation, $b_n=[t\lambda^n]$, $c_n=3b_{n+1}-4b_n$ and $\mathcal D(t)=\{n:c_n\ne0\}$. Write $\mathcal C_s(E,N)$ for the normalized covering cost of TT (2) at lengths between $\sqrt N$ and $N$. We have
$$
    D_t(2^k)\ll_t 2^{-k/4}
       +\sum_{i=0}^{k-1}2^{-(k-i)/4}
                     \mathcal C_{1/2}(\mathcal D(t),2^i).        \tag{21}
$$
In particular a sufficient condition for (3) and (4) is
$$
          \sum_{i\ge1}\mathcal C_{1/2}(\mathcal D(t),2^i)<\infty . \tag{22}
$$
For instance (22) follows if the number of occupied $\sqrt N$-blocks in each dyadic range is $O(N^{1/4-\delta})$ for some $\delta>0$.

To prove (21) use the identity
$$
           b_n=\lambda^n b_0+
                 \sum_{m=0}^{n-1}(c_m/3)\lambda^{n-m-1}.
$$
It holds in $\mathbb Z[1/3]$. The two-adic metric $g$ on this ring satisfies the triangle inequality. As in [Rational approximations](shift-rational.md), RA (12), (14), for $z=b/3^k$ in lowest terms,
$$
       g(\lambda^j z)\ll \sqrt{1+k+\log(1+|b|)}+j^{1/4}
                                  \qquad (j\ge0).
$$
Indeed the first $2j$ parities agree, after which the shift is $3^{U-j}z$ with $U$ binomial of parameters $2j,1/2$. Use the triadic upper bound and $\mathbb E|U-j|\ll\sqrt j$. The terms using $b_0,c_0$ thus cost $O_t(1+n^{1/4})$.

Take $n=2^k$ and $N=2^i<n$. Assign each nonzero coefficient indexed by $[N,2N)$ to one of its covering intervals in TT (2). For an interval of length $h$ take the largest assigned index $m_*$ and factor out $\lambda^{n-m_*-1}$. The remaining triadic rational has numerator and denominator at most $\exp(O(h))$, by $|c_m|\le3$ and $0\le m_*-m\le h$. Its group of terms costs $O(\sqrt h+n^{1/4})$. Since $h\ge\sqrt N$, dividing by $\sqrt n$ gives a bound $O((N/n)^{1/4}\sqrt{h/N})$. Sum and take the infima to obtain (21). Convolution with the geometric sequence in (21) preserves summability, proving the assertion about (22).

Thus (2) and TT give a necessary test at every exponent $s>s_0$ up to one, while (22) gives a sufficient test with exponent $1/2$ and a summability requirement. The requirements differ. In particular the proof gives no converse to the necessary test.
