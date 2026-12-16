# The distribution of small conditional masses of the first Collatz clocks

16 December 2026 · Research manuscript

We retain the setup of [Clock multiplicity](clock-multiplicity.md), denoted CM. Choose $x$ in the octave $[2^N,2^{N+1})$ and observe $P=\lfloor x/2^r\rfloor$. The label $\ell$ of a successful start is any one of its first shortcut time $t$, first odd count $d$, ordinary time $t+d$, or the pair $(t,d)$. We consider two laws.

* Under the full law $x$ is uniform in the octave and all nonarrivals have one extra label.
* Under the successful law we condition this same sample on arrival at one.

For either law write $p_\ell(P)$ for the conditional label probabilities and
$I=-\log_2 p_{\ell(x)}(P)$. At each prefix select one most likely label $\ell_*(P)$, breaking ties arbitrarily. Expectations over $P$ always use the law under consideration.

**Theorem.** There are absolute $\eta>0$ and $u_0\ge1$ such that, for all sufficiently large $N$ and $1\le r\le\eta N$, under either law, uniformly for $0\le\alpha\le1$,
$$
 \boxed{\displaystyle
 \mathbb E[2^{(1-\alpha)I}-1]\asymp
 (1-\alpha)\frac{\min(r,\sqrt{r/\alpha})}{\sqrt N}.}        \tag{1}
$$
Use $+\infty$ for $\sqrt{r/0}$ and the usual limiting interpretation at $\alpha=1$ (both sides vanish). In particular, $\alpha=0$ counts the expected number of positive-mass labels beyond the most likely one. For every real $u\ge u_0$,
$$
 \boxed{\displaystyle
 \mathbb E\#\{\ell\ne\ell_*(P):p_\ell(P)\ge2^{-u}\}
 \asymp\sqrt{\frac{r\min(u,r)}N}.}                         \tag{2}
$$
The full range of $u$ matters here. For $u\ge r$ every positive conditional probability is at least $2^{-u}$, even under the successful law. For fixed sufficiently large $u$, the order is that of the error of one guess. For $1\ll u\ll r$ there is an extra factor $\sqrt u$.

Under the successful law the weight of a prefix is proportional to its successful fraction. A positive lower bound on the fraction of prefixes supporting many successful labels does not by itself give the lower bound in (1) at $\alpha=0$. We transfer pairs of successes to a common central range by rescaling two comparison rows simultaneously.

**Inputs.** Write LB for [Leading bits](leading-bits.md), PE for [Prefix error](prefix-error.md), SY for [Synchronization](synchronization.md). Use CM §§1–2, PE §§2–5 and the elementary comparisons of LB §2. The only specialized published analytic input in these prerequisites is [Tao, Proposition 1.14](https://doi.org/10.1017/fmp.2022.8) via the scalar supply PE (2a). This is a paper proof without external review or separate formal verification. It supplies no bound at every individual prefix.

## 1. Nonmodal masses and the two laws

Take $P$ uniform among prefixes of the full octave. For all successful labels let $P_\ell$ be the unconditioned fraction of the $2^r$ completions having label $\ell$. Also include the failure label in the full case only. Put $S=\sum_\ell P_\ell$, so $S=1$ in that case and $S$ is the successful fraction in the other. At $S>0$ we have $p_\ell=P_\ell/S$. When $S=0$ set all weighted contributions to zero. By PE (2a), $\mathbb E_{\rm full}S\gg1$.

For $0\le\alpha\le1/2$ let
$$
 T_\alpha=\mathbb E\sum_{\ell\ne\ell_*}p_\ell^\alpha
 =\frac{\mathbb E_{\rm full}\!\left[
 S^{1-\alpha}\sum_{\ell\ne\ell_*}P_\ell^\alpha\right]}
 {\mathbb E_{\rm full}S} .
$$
Here $0^0=0$ for a missing label. Since every nonmodal probability is at most $1/2$,
$$
 (1-2^{-1/2}) T_\alpha\le \mathbb E[2^{(1-\alpha)I}-1]
 =\mathbb E\sum_\ell(p_\ell^\alpha-p_\ell)\le T_\alpha .     \tag{3}
$$
For the upper bound on $T_\alpha$, any reference label on the full sample, even one chosen at random, may replace the excluded mode after dropping $S^{1-\alpha}$ and including all labels. Indeed removing a largest mass minimizes the remaining sum. If the reference is the failure symbol under the successful convention, all successful labels remain in the upper bound.

## 2. Upper bound by averaging the rows available to each completion

Write $x_0=2^rP,\ x=x_0+b,\ 0\le b<2^r$, $s_0=K_0r,\ v=2s_0,\ M=100v$. Choose the integer $K_0$ so large that $\sqrt{2}\vartheta^{K_0}\le1$ for $\vartheta=(1+\sqrt3)/(2\sqrt2)$, and then $\eta$ so small that $M\le N/2$. At a good block of CM §1.1 at scale $v$, every completion has more than $v$ usable rows among $0\le s<M$, hence at least $r$ among $s_0\le s<M$. On a usable row
$$
 i=u_s(x),\qquad 0\le T^s x-m_{s,i}\le128,\qquad
 m_{s,i}=\lfloor 3^i x_0/2^s\rfloor .
$$
For a row $s$, assign each usable completion to its least integer $j\ge0$ satisfying $|i-s/2|\le 2^j\sqrt r$. With the indicated counts restricted to $0\le i\le s$, denote the row fractions by $p_{s,j,\ell}$, with denominator $2^r$, using all final labels including nonarrival. Write $w_{s,j}=\sum_\ell p_{s,j,\ell}$. The $w_{s,j}$ are determined by $\mathcal G_s$, the low $s-r$ bits of $P$. No goodness condition is imposed when defining these fractions. Under the full sample the first $s$ parities of $x$ are independent fair bits, so
$$
 \mathbb E w_{s,j}\ll e^{-c4^j},\qquad
 w_{s,j}=0\quad\text{for }2^{j-1}\sqrt r>M .                 \tag{4}
$$
The constant in the first bound covers $j=0$, using $s\le200K_0 r$.

Let $P_\ell^{\rm all}$ be the full label fractions. On every good block, for a positive fraction $P_\ell^{\rm all}$,
$$
 r(P_\ell^{\rm all})^\alpha\le
 \sum_{s=s_0}^{M-1}\Big(\sum_j p_{s,j,\ell}\Big)^\alpha
 \le\sum_{s=s_0}^{M-1}\sum_j p_{s,j,\ell}^\alpha.              \tag{5}
$$
In fact the unpowered row sums have total at least $rP_\ell^{\rm all}$ and individually are at most $P_\ell^{\rm all}$. This proves the first inequality even at $\alpha=0$.

As a common reference for all rows use the final label of $x_*=x_0+b_*$ with $b_*$ an independent uniform completion. Let $D_{s,j}$ count distinct labels other than this reference obtainable in the row at the indicated counts and offsets $0,\ldots,128$. Use time $s$ and count $i$ for each such state. All these states are at least $2^{N-s}$, so distinct eventual labels require distinct finite labels at global time $N$. We claim
$$
 \mathbb E(D_{s,j}\mid\mathcal G_s,b_*)\ll
 \frac{2^j\sqrt r+U_s}{\sqrt N},\qquad
 \mathbb E U_s^2\ll r ,                                    \tag{6}
$$
where $U_s\ge0$ is determined by $\mathcal G_s,b_*$.

To see this, the indicated interval contains $\lfloor s/2\rfloor$ and $O(2^j\sqrt r)$ counts. Compare all adjacent offsets in each cell and consecutive row points at consecutive counts by the connected graph of CM §1.1. The remaining high digits are uniform modulo $2^{N-s}$, with odd coefficient at each count. The expected number of failed edges is $O(2^j\sqrt r/\sqrt N)$ by SY. For the extra comparison between the central row point and $x_*$, put $i_*=u_s(x_*)$, $e_*=T^s x_*-m_{s,i_*}$. By LB §2.1 and SY for the integer interval of length $e_*+1$, its conditional failure probability is $O(U_s/\sqrt N)$ with
$$
 U_s=1+|i_*-s/2|+\log_2(1+e_*).
$$
Here $0\le e_*\le 1+Z_s(x_*)+2^r3^{i_*}2^{-s}$, where
$Z_s(y)=T^s y-3^{u_s(y)}2^{-s}y$.
Under the full law with uniform $b_*$ the count $i_*$ is binomial, $\mathbb E\sqrt{Z_s(x_*)}\ll1$ and $\mathbb E\sqrt{2^r3^{i_*}2^{-s}}=2^{r/2}\vartheta^s\le1$. Thus the logarithm has bounded second moment, proving (6).


With $\ell_{\rm ref}$ the chosen reference, Hölder and integrality give
$$
 \sum_{\ell\ne\ell_{\rm ref}}p_{s,j,\ell}^\alpha
 \le w_{s,j}^\alpha D_{s,j}^{1-\alpha}
 \le w_{s,j}^\alpha D_{s,j}.
$$
For $0<\alpha\le1/2$, condition on $\mathcal G_s,b_*$ in (6), then use Cauchy–Schwarz and $\mathbb E w_{s,j}^{2\alpha}\le(\mathbb E w_{s,j})^{2\alpha}$. This gives
$$
 \mathbb E\sum_{\ell\ne\ell_{\rm ref}}p_{s,j,\ell}^\alpha
 \ll 2^j e^{-c\alpha4^j}\sqrt{r/N}.
$$
The same bound without the exponential holds at $\alpha=0$ directly from (6). Sum over $2^j\ll\sqrt r$ using (4). The sum of the factors $2^j e^{-c\alpha4^j}$ is $O(\min(\sqrt r,1/\sqrt\alpha))$, by splitting at $2^j=1/\sqrt\alpha$. Summing (5) over nonreference labels and averaging gives the required upper estimate on good blocks, since $M/r$ is fixed.

For bad blocks use the unweighted number of nonreference labels. It is bounded by $K_{2^r}(N,x_0)-1$ in the notation of CM, since the reference is itself a completion. Continue the scale argument CM (7) with $n=2r,\ b=r$ there, starting at scales $v'=200v,200^2v,\ldots$ while $v'\le N/200$. Require failure of goodness at $v'/200$, known from the first $v'/2$ bits. The expected contribution is bounded by
$$
 C\sum_{v'}(v'/\sqrt N)2^{2r-2v'/200}
       +2^r2^{2r-2v_f}\ll\sqrt{r/N}.
$$
Here $v_f$ is the last tested scale, possibly $v$ itself, and $N<40000v_f$ for the last term. Every initially bad sample is either good for the first time at a later tested scale or bad at the last one. This proves the upper bound on $T_\alpha$.

## 3. Two lower bounds from binomial ranges

Put $t_*=\min(r,\sqrt{r/\alpha})$ with $t_*=r$ at zero. For an integer $e$ near $r/2$ let
$$
 \mathcal B(e)=\{b:0\le b<2^r,\ |u_r(b)-e|\le c_3\sqrt r\},
 \qquad q(e)=2^{-r}|\mathcal B(e)|.
$$
We use $c_3>0$ small and fixed within each of the two ranges below. In §4 use, for example, $c_3=1/100$, then fix the threshold $C_5$ for that section. The argument in the smaller range in §3 is free to use a different, still smaller $c_3$ depending on this $C_5$. For all large $r$ and $|e-r/2|\le r/4$,
$$
 q(e)\ge c\exp\left(-C\frac{(e-r/2)^2}r\right).              \tag{7}
$$
This follows by summing the binomial point bounds from Stirling over the interval of length comparable to $\sqrt r$. The entropy deficit on $[1/8,7/8]$ is bounded above by an absolute multiple of the squared displacement from $1/2$. Thus $q(e)^\alpha\gg1$ for all $|e-r/2|\le c_4 t_*$ with any fixed $c_4<1/4$. For $e_0=\lfloor r/2\rfloor$ already $q(e_0)\gg1$.

If $t_*\le C_5\sqrt N$ with an arbitrary fixed $C_5$, choose $e_1=e_0+\lfloor c_6t_*\rfloor$. Choose $c_6>0$ small depending on $C_5$, and $c_3$ still smaller. Then for all sufficiently large $r$, any pair of residues from $\mathcal B(e_0),\mathcal B(e_1)$ has count gap comparable to $t_*$ and at most $L_0/2$ of PE §5.1. By that result the probability, over the uniform prefix, of two successes with distinct labels is $\gg t_*/\sqrt N$, uniformly over these pairs. This uses PE for each choice of the label, since the separation in odd count is at least $c\sqrt N$.

For a given prefix, let $s_i$ be the fraction of $\mathcal B(e_i)$ that are successful, and $b_i$ the fraction successful with label different from the chosen mode. Two independent completions from the two ranges have conditional probability of distinct successful labels at most $b_0+b_1s_0$. On the other hand,
$$
 S^{1-\alpha}\sum_{\ell\ne\ell_*}P_\ell^\alpha
 \ge S^{1-\alpha}\max_{i=0,1}(q(e_i)b_i)^\alpha
 \gg b_0+b_1s_0,                                           \tag{8}
$$
using $S\ge q(e_0)s_0$, $b_0\le s_0$ and (7). This is true also at zero with the convention of §1. Taking expectations proves the lower bound in this range. For bounded $r$ it follows directly from PE (1) and $\Pr(\ell(x)\ne\ell_*)\le T_\alpha$, using the positive successful fraction for the full law. All constants can be fixed after $C_5$.

For $t_*>C_5\sqrt N$ we need many separated successful labels in the presence of a successful central range. We prove this next.

## 4. Moving two comparison rows by the same number of counts

Use $\gamma=\log_2 3,\ \lambda=2-\gamma,\ \sigma=1-\gamma/2$ and $s=\lfloor\kappa_0N\rfloor$. Here $\kappa_0>0$ will be a small fixed constant, and $\eta$ sufficiently small in terms of it. For $0\le e\le r$ put
$$
 a_e=\lfloor(s-r)/2\rfloor+e,\qquad
 Y_e=3^{a_e}2^{N-s},\qquad y_e(z)=\lfloor Y_e z\rfloor,\qquad
 c_e=(N-s+2a_e)/\lambda ,
$$
where $z$ is uniform Lebesgue on $[1,2)$. The integer $y_e(z)$ is uniform in $[Y_e,2Y_e)$. For $A>0$ let $E_e(A)$ be the event
$$
 y_e(z)\to1,\qquad |a_e+d(y_e(z))-c_e|\le A\sqrt N.
$$
By PE (2a) there are absolute $A,c_7>0$ such that $\Pr(E_e(A))\ge c_7$ throughout. Indeed $a_e+\log_2Y_e/\lambda=c_e$, and $\log_2Y_e\asymp N$.

**Lemma.** For $0\le l\le e<f\le r$,
$$
 \Pr(E_e(A)\cap E_f(A))
 \le 2\Pr(E_{e-l}(A+1)\cap E_{f-l}(A+1))
             +C\sqrt{(l+1)/N}.                            \tag{9}
$$

**Proof.** At $l=0$ this is immediate. Otherwise take
$$
 p=\lfloor\gamma l/\lambda\rfloor,\qquad q_0=\lfloor\gamma(l+p)\rfloor.
$$
Use $q=q_0$ or $q_0+1$ so that $z'=3^{l+p}2^{-q}z\in[1,2)$. Thus $q=2p+O(1)$, $0\le p\le q$, and $q\ll l$. The map $z\mapsto z'$ is bijective up to endpoints: if $a=3^{l+p}2^{-q_0}\in[1,2)$, its images $[a,2)$ and $[1,a)$ come from $az$ and $az/2$, respectively. Its pushforward has density at most two.

For either choice of $q$, consider the positive integer $y=y_e(z)$. With probability $1-O(\sqrt{(l+1)/N})$, $y$ and the row state $\lfloor3^p y/2^q\rfloor$ with initial count $p$ at time $q$ agree in eventual success, and in total odd count if successful. The same is true with the row state increased by one. To justify the bound, it suffices to work on the entire $z$-interval separately for each fixed $q$. Average over the integer interval of length $Y_e$ by comparison to a complete binary block of $m=\lfloor N/3\rfloor$ bits. The discrepancy event for the finite labels at $m$ is periodic modulo $2^m$, since changing $y$ by $2^m$ changes either final position at total count $b$ by $3^b$. Also $Y_e\ge2^m$, so averaging over the interval costs at most a factor two relative to a full period. With these $m$ bits, first compare at the actual count $u_q(y)$, using offset size at most $2+Z_q(y)$ and the bounded logarithmic moment from LB §2. Then follow the row over the expected $O(\sqrt{q+1})$ count distance to $p$, with the extra adjacent test for the increase by one. By LB §2.1 and SY with $m-q\gg N$ steps remaining the total expected failure probability is $O(\sqrt{(l+1)/N})$. None of the starts or row states can reach 1 before global time $m$, since $y\ge2^m$ and the row points are at least $2^{m-q}$.

For the selected $q$ we have
$$
 y_{e-l}(z')=\left\lfloor 3^p2^{-q}Y_e z\right\rfloor .
$$
Since $\gamma p-q\le1-\gamma l<0$, this is one of the two tested points. Thus outside the stated exceptional probability, success of $y_e(z)$ implies success of $y_{e-l}(z')$ with $d(y_e(z))=p+d(y_{e-l}(z'))$. The same argument simultaneously applies to $f$. The centered counts change by at most one, since
$c_e-c_{e-l}=2l/\lambda=l+\gamma l/\lambda=l+p+O(1)$,
and likewise for $f$. The density bound for $z'$ proves (9). $\square$


### 4.1. Returning from a row to a whole bin of actual starts

Couple $z$ to the uniform prefix by taking $P=\lfloor 2^{N-r} z\rfloor$. For every $b\in\mathcal B(e)$ put $x=2^rP+b$. Uniformly in $e,b$, with probability $1-O(\sqrt{(s+1)/N})$, this $x$ and $y_e(z)$ agree in success and, on success, satisfy
$$
 d(x)=a_e+d(y_e(z)).                                        \tag{10}
$$
Indeed, compare $x$ to the row $\lfloor 3^{a_e}2^{r-s} P\rfloor$ and its successor, with initial count $a_e$. Their comparison at the actual count uses mean logarithmic offset $O(1)$ by LB (7), since $s$ is a sufficiently large multiple of $r$. The expected count distance is $O(\sqrt{s+1})$ by the binomial increment after $r$ and the width $c_3\sqrt r$ in the bin. Given the low $s-r$ bits of $P$, the remaining $N-s$ fair digits give the stated failure bound by LB §2.1. The two tests cover $y_e(z)$ since $3^{a_e}2^{r-s}\le2^{-\sigma s+(1+\gamma/2)r}<1$. The arguments at finite time $N$ apply as all row points are at least $2^{N-s}$. There is no conditioning on success or on which of the two tested points occurs.

### 4.2. Simultaneous central and distant successes

Choose an integer spacing $D=\lceil C_9\sqrt N\rceil$ with $C_9$ large enough that the intervals
$[c_e-(A+1)\sqrt N,c_e+(A+1)\sqrt N]$ for $e=e_0+iD$ are pairwise separated by at least $\sqrt N$. Let
$$
 m=\lfloor c_4t_*/D\rfloor,\qquad e_i=e_0+iD\quad(0\le i\le m).
$$
We take $C_5$ large enough that $m\gg t_*/\sqrt N$ is larger than each fixed threshold below. By the second moment of the number of events $E_{e_i}(A)$ occurring,
$$
 \sum_{0\le i<j\le m}\Pr(E_{e_i}(A)\cap E_{e_j}(A))\gg m^2 .
$$
Apply (9) with $l=iD$. The sum of its errors is $O(m^2\sqrt{(r+1)/N})$. Choose $\eta$ sufficiently small to absorb it. Each difference $j-i$ has at most $m$ representations, so
$$
 \sum_{d=1}^m\Pr(E_{e_0}(A+1)\cap E_{e_d}(A+1))\gg m.      \tag{11}
$$

For each prefix let $s_i(P)$ be the fraction within $\mathcal B(e_i)$ of successful starts with odd count in the enlarged interval about $c_{e_i}$. For two independent residues from the central and the $i$-th bin, (10) and the union bound compare the probability of those two successful outcomes to the corresponding row probability from below with loss $O(\sqrt{(s+1)/N})$. Hence, choosing $\kappa_0$ sufficiently small, and then $\eta$ sufficiently small as required throughout, we have
$$
 \sum_{i=1}^m\mathbb E_{\rm full}[s_0(P)s_i(P)]\gg m.        \tag{12}
$$
All lower constants in (11) after absorption can be chosen uniformly for small $\kappa_0$. The estimate (10) uses an absolute constant for $s\le N/2$ and $s/r$ sufficiently large.

The indicated successful labels from different bins are disjoint, also for either single first-arrival time by LB (11). For any given prefix with $S>0$,
$$
 S^{1-\alpha}\sum_\ell P_\ell^\alpha
 \ge (q(e_0)s_0)^{1-\alpha}
      \sum_{i=1}^m (q(e_i)s_i)^\alpha
 \gg\sum_{i=1}^m s_0s_i.                                   \tag{13}
$$
Here use the concavity inequality for disjoint label sets, (7), and $q(e_0)\gg1$. The same inequality holds at $\alpha=0$ with the convention of §1 and with zero value if $S=0$. Removing the mode costs at most one. Equations (12)–(13), with the lower threshold on $m$ chosen large enough, prove $T_\alpha\gg t_*/\sqrt N$. This completes both bounds in (1) for $0\le\alpha\le1/2$.

For $1/2\le\alpha\le1$ put $\delta=1-\alpha$. Convexity in $\delta$ gives
$$
 \delta(\log 2) I\le2^{\delta I}-1\le
                  2\delta(2^{I/2}-1).
$$
The lower bound $\mathbb E I\gg\sqrt{r/N}$ follows from PE (1), because a nonmodal observation has information at least one. For the full law restrict to successful observations and use the positive successful fraction. Apply (1) already proved at $1/2$ for the upper bound. This proves (1) over its whole range.

## 5. From powers to a mass threshold

For $u\ge2$, every nonmodal label with $p_\ell\ge2^{-u}$ contributes at least $1/2$ to its $1/u$ power. Thus (3) and (1) give the upper bound in (2). Conversely, for $v\ge2$ and a large absolute $K$,
$$
 \mathbb E\sum_{\substack{\ell\ne\ell_*\\0<p_\ell<2^{-Kv}}}
                 p_\ell^{1/v}
 \le 2^{-K/2}\,T_{1/(2v)}
 \le C2^{-K/2}\sqrt{\frac{r\min(v,r)}N}.
$$
Take $K$ large enough to leave at least half of $T_{1/v}$ on the complementary labels. Each contributes at most one, giving the lower bound at $u=Kv$. The replacement of $v$ by $u$ in the final order costs only an absolute factor. Take $u_0=2K$. This proves (2). $\square$

For example, one may subtract the upper bound of (2) at $u$ from its lower bound at $Cu$. For a sufficiently large fixed $C$ and $u_0\le u\le r/C$, the expected number of nonmodal labels with $2^{-Cu}\le p_\ell<2^{-u}$ is comparable to $\sqrt{ru/N}$. It follows that
$$
 c\,2^{-Cu}\sqrt{ru/N}\le\Pr(I>u)\le C'\,2^{-u}\sqrt{ru/N}.
$$
The upper bound uses (1) at $1/u$ and Markov's inequality for $2^{(1-1/u)I}-1$. We do not identify the optimal exponent in the lower probability bound.


## 6. A lower bound for lists of guesses

Let $\mathcal R_k(N,r)$ be the infimum of the probability that the actual label is absent from a list of at most $k$ guesses based on $P$, with unlimited computation and possible independent randomization. Under either law there are absolute $c,C>0$ for which
$$
 \boxed{\displaystyle
 \mathcal R_k(N,r)\ge c\exp(-C k^2N/r),
 \qquad 1\le k\le c\,r/\sqrt N,\quad 1\le r\le N .}           \tag{14}
$$
This is a necessary error for short lists. It gives no matching upper estimate in this range.

First take $r\le\eta N$. In §4.2 take $m=\lceil C_{10}k\rceil$, with a large fixed $C_{10}$, and the same spacing $D$. Choose the constant in the upper bound on $k$ so small that $mD\le r/5$. Equations (11) and (12) hold for every such $m$ above a fixed threshold. Neither uses the powers of the binomial masses. In particular for an absolute $a_0>0$,
$$
 \mathbb E_{\rm full}\left[s_0(P)\sum_{i=1}^m s_i(P)\right]\ge a_0m.
$$
All the fractions lie in $[0,1]$. Hence with probability at least $a_0/2$, $s_0(P)\ge a_0/2$ and at least $a_0m/4$ of the other fractions are at least $a_0/4$. Indeed require first that the product in brackets be at least $a_0m/2$. On these prefixes $S\gg1$ under the successful convention. By (7) each of those bins provides an unconditioned fraction at least $c'\exp(-C'k^2N/r)$ of all completions with a successful label in its respective window. The windows have disjoint sets of labels and are separated by order $\sqrt N$. Choosing $C_{10}$ large leaves at least one such bin missed by every list, pointwise on these prefixes. Integration, and division by the successful fraction if applicable, gives (14).

For $r>\eta N$ use monotonicity of the optimal error under hiding more bits and apply the result at $r_0=\lfloor\eta N\rfloor$, decreasing $c$ and increasing $C$. The support of the unconditional input law does not change with the observation. This proves (14) for the whole stated range.
