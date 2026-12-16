# A local parity bound for the multiplicity obstruction

16 December 2026 · Research manuscript

Use [Terminal concentration](phase-multiplicity.md), abbreviated PM, and its dependencies. All notation here is local to that argument. For the limiting correction measure $F_4$ put
$$
 D=\underline D_q(F_4),\quad s=1-1/q,\quad 1<q\le\infty,\qquad
 \gamma=\log_2 3,\quad r=1/\gamma,\quad
 \theta=H_2(r),\quad\chi=1-\theta .
$$
Use $1/\infty=0,\ 1/(\infty-1)=0$. For $0<\delta<(2-\gamma)/2$, let $\mathcal V_4$ be the set in PM §1. Its members greater than 4 fail to fall to $v^{1-\delta}$ within the first $b=\lfloor\log_2 v\rfloor$ shortcuts. The subprobability $P_b^\star$ retains successful $3\nmid v$ of this set in $[2^b,2^{b+1})$, with mass $2^{-b}$ at each correction
$$
 B(v)=4-3^{d(v)}2^{2-t(v)}v .
$$
Here $d(v),t(v)$ are the first-visit odd count and shortcut time.

**Theorem.** If $D<1$, necessarily $sD\ge\chi$. Define
$$
 \Psi_q(D)=
 \begin{cases}
  1-D+\chi/(q-1), &\theta\le D<1,\\[2mm]
  \chi\theta/(sD), &0<D\le\theta .
 \end{cases}
 \tag{1}
$$
For every $0<\beta'<\Psi_q(D)$ and every sufficiently small fixed $\delta>0$, there are arbitrarily large $b$, integers $n\le b$ with $n\gg b$, and **one** level-$n$ dyadic cell containing corrections of starts counted by $P_b^\star$ with at least $2^{\beta'b}$ distinct values of $d(v)$. In particular the exponent $\beta$ in PM §4 must satisfy $\beta\ge\Psi_q(D)$. The same conclusion holds for $\liminf_{\delta\downarrow0}\beta_\delta$. There can be exponentially many different large counts as in the conclusion following PM (13), by first applying (1) at a slightly larger exponent.

At $q=\infty$ and $\theta\le D<1$, the threshold is $1-D$. The earlier PM (11) gives $\chi(1/D-1)$. The gain uses the initial parity restriction **inside** a small interval of possible starts for each individual clock. No new analytic estimate is used. The theorem is a necessary condition, with no evidence supplied here for an actual dimension drop.

## 1. A short interval for a single clock

Fix $0<\delta<(2-\gamma)/2$, $b$ large, $0\le n\le b$, and put $k=b-n$. For any interval $I$ of length $2^{-n}$ and any fixed first-visit odd count $d_0$,
$$
 \#\{v:\ v\text{ contributes to }P_b^\star(I),\ d(v)=d_0\}
 \ll 2^{\theta k+C_0\delta b},\qquad
 C_0=\gamma^{-1}\log_2(r/(1-r)).
 \tag{2}
$$
Indeed PM (1) gives $b\le t(v)-\gamma d_0<b+2$, hence at most two possible values of $t(v)$. At each fixed pair the affine function $4-3^{d_0}2^{2-t}v$ has slope of magnitude $>2^{-b}$ by PM (1). Thus the starts with this pair and $B(v)\in I$ lie in an interval of length at most $2^k$. It contains at most two representatives of each residue modulo $2^k$.

The first $k$ parities are in bijection with these residues, including the case $k=0$. For $v$ failing the record test, the multiplicative formula of [Record cuts](record-cuts.md), RC §2, truncated at $k\le b$, gives
$$
 2^{-\delta(b+1)}< T^k v/v
 \le 2\cdot 3^{u_k(v)}2^{-k}.
$$
The product in that formula is at most $\exp(b/(3v^{1-\delta}))\le2$ for large $b$. Therefore $u_k(v)\ge r(k-\delta b-O(1))$. Put $z=r/(1-r)>1$. Weighting each parity word by $z^{u_k}$ bounds the number of admissible words by
$$
 (1+z)^k z^{-r(k-\delta b-O(1))}
 \ll 2^{\theta k+C_0\delta b}.
$$
This remains valid when the threshold is small or negative. The bounded multiplicities above give (2).

Consequently, writing $R_b(I)$ for the number of distinct counts in $P_b^\star(I)$,
$$
 R_b(I)\gg
 2^{\chi b+\theta n-C_0\delta b} P_b^\star(I).
 \tag{3}
$$
This replaces PM (12) for the restricted empirical measures.

## 2. Application to a dimension drop

Take $D<D'<1$ and fix a small $\delta>0$. Write $\chi_\delta=1-H_2((1-\delta)/\gamma)$. By PM (3) and the proof of PM (13), along an infinite sequence of $n\to\infty$ there are $b\ge n$ and cells $I$ of level $n$ with
$$
 sD'n\ge\chi_\delta b-O_\delta(1),\qquad
 P_b^\star(I)\gg_\delta 2^{-D'n+\chi_\delta b/(q-1)} .
 \tag{4}
$$
The first relation gives $sD\ge\chi$ on taking $D'\downarrow D,\ \delta\downarrow0$. For clarity, the second follows from
$\|P_b^\star\|_{q,n}\ge2^{-sD'n}$,
$\|P_b^\star\|_1\ll_\delta 2^{-\chi_\delta b}$
and interpolation with the largest cell mass.

Using (3), (4) we find
$$
 \frac1b\log_2 R_b(I)
 \ge \chi-C_0\delta+\frac{\chi_\delta}{q-1}
     +(\theta-D')\frac nb-O_\delta(1/b).
 \tag{5}
$$
For $D'\ge\theta$ use $n/b\le1$. For $D'<\theta$ use $n/b\ge\chi_\delta/(sD')-O_{\delta,D',q}(1/b)$. In the limit the right side in (5) is bounded below by
$$
 \frac{\chi}{s}
   +\min_{\chi/(sD)\le u\le1}(\theta-D)u=\Psi_q(D).
$$
The expression is continuous at $D=\theta$. Given the strict exponent $\beta'$, choose $D'$ sufficiently close to $D$ and then any sufficiently small fixed $\delta$. This proves the theorem by (5). $\square$

Equivalently, if $\beta$ counts the growth of the number of different first-visit odd counts over the entire octave, one obtains
$$
 D\ge
 \begin{cases}
  1,&\beta\le\chi/(q-1),\\
  1+\chi/(q-1)-\beta,&\chi/(q-1)\le\beta\le\chi/s,\\
  \chi\theta/(s\beta),&\beta\ge\chi/s .
 \end{cases}
 \tag{6}
$$
At a common endpoint the two bounds agree. The assertion at $\beta=\chi/(q-1)$ concerns dimension only. The sharp logarithmic term in the entropy requires finer information, as in PM §5.

## 3. A separate restriction on shared forward paths

At any successful odd $v\ge3$, PM (5) gives
$$
 B(v)-B(Tv)=w_v/3,\qquad w_v=3^{d(v)}2^{2-t(v)}>2/v.
$$
At a successful even $v>4$, $B(v)=B(Tv)$. Thus the correction is nonincreasing along the path until 4. If two different values on the same path lie in the octave $[2^b,2^{b+1})$, with $b\ge3$, at least one odd step lies between them. Its first odd input is no greater than the earlier value. Consequently the decrease between consecutive such visits is $>2^{-b}/3$. In one interval $I$ of length $2^{-n}$, $n\le b$, a single path can contain at most
$$
 1+3\cdot2^{b-n}
 \tag{7}
$$
of these starts.

Order the starts in this octave and cell by forward reachability. This is a partial order because a successful path cannot repeat before its first visit to 4. Bound (7) is a height bound. Grouping by length of the longest chain ending at a point gives an antichain of size $\gg 2^n P_b^\star(I)$, since the total number is $2^bP_b^\star(I)$. On the cells of (4) this implies the earlier exponent $\chi(1/(sD)-1)$ for pairwise incomparable starts as $\delta\downarrow0$, using the same calculation as PM §4. This antichain statement allows common later images and does not assert that all these incomparable starts have different labels.
