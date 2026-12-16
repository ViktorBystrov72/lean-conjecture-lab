# Weighted reverse capacities and departures of two Collatz branches

16 December 2026 · Research manuscript

We use the reverse probability from [Shift capacity](shift-capacity.md), CA, on the common grid of [Translation summability](terminal-shift-energy.md), TSE (49)–(50). The grid is indexed by an integer remaining length $L$ and a sign coordinate $z\equiv L\bmod2$. One step decreases $L$ by one and adds a fair sign to $z$. We give a bound for many different bottom lengths in one experiment. The author of [Shift boundary](terminal-shift-boundary.md) suggested the division at $m=H/(1+u^2/H)$ in the multiscale estimate.

Let $p_s(v)$ be the distribution at $v$ of a simple symmetric walk $S_s$ started at zero. Set $K_0(v)={\bf1}_{v=0}$ and use the kernel of CA (8a)
$$
                K_s(v)=\frac{p_s(v)}s\,\mathbb E|v+S_s|
                         \qquad(s\ge1).
$$
It vanishes if $|v|>s$ or $v\not\equiv s\bmod2$. All sums over sites below use the indicated parity.

Take a finite set $\mathcal H$ of positive integer bottom lengths $h$, with at most $B_0$ members in every dyadic interval $[2^i,2^{i+1})$. For each $h$ let $\psi_h(L,z)$ be nonnegative, supported on $h\le L\le4h/3$, satisfying at **every** site $(H,u)$
$$
              \sum_{L\le H,z}K_{H-L}(u-z)\psi_h(L,z)\le1 .
$$
In particular $\psi_h\le1$. Put
$$
 \begin{split}
 w_h(L,z)&=h^{-1}\exp\!\left(-\frac{z^2}{2(2h-L)}\right)
                       \quad (h\le L\le4h/3),\\
 A_h&=\sum_{L,z} w_h(L,z)\psi_h(L,z),\qquad
                  \mathcal A=\sum_{h\in\mathcal H} A_h,\\
 W_H(u)&=\frac{1+|u|/\sqrt H}{H}\exp\!\left(-\frac{u^2}{2H}\right).
 \end{split}
$$
We extend $w_h$ by zero off its interval.

**Theorem 1 (dual estimate).** For $H\ge1$ and $|u|\le H$,
$$
 \boxed{\displaystyle
     \sum_{h\in\mathcal H}\sum_{L\le H,z}
         K_{H-L}(u-z)w_h(L,z)\psi_h(L,z)
                 \ll_{B_0} (1+\mathcal A)W_H(u).}                \tag{1}
$$
The result allows a different marked set at each bottom. The term $\mathcal A$ accounts for distant scales where the initial walk probability is nearly constant across the weighted part of a slice.

**Theorem 2 (application to departures).** Use an even length $\ell\to\infty$, fix $0<\epsilon<1/4$ and assume
$$
    \ell^{1-\epsilon/2}\le h\le\ell^{1-\epsilon/4}
                                  \qquad(h\in\mathcal H).
$$
Use the real parameter $t$, the integer $e\ge0$, and the two systems of TSE (4), §5.3 at slope $3^e$. We specify them below. Write $x=3^{-e}t$. For $\psi_h$ use the reverse probabilities of TSE (50), with bottom $h$ and marks
$$
                      \big\|x\,2^L3^{(z-L)/2}\big\|>1/16 ,
                      \qquad h\le L\le4h/3.
$$
Here $\|\cdot\|$ denotes distance to the nearest integer. Marks at larger $L$ do not affect these probabilities. Set $\psi_h=0$ outside the indicated levels. The hypothesis of Theorem 1 follows by CA (7).

For each mixed pair of rows $j,k$ let $D_d^{jk}$ indicate opposite parities at equal current exponents at step $d$ and let $U_d^j$ be the first sign coordinate. Define $H_d=\ell-d$, $H_*=\ell^{1-\epsilon/2}$. For any fixed $P>0$ we have
$$
 \boxed{\displaystyle
 \frac{\mathcal A}{1+\mathcal A}
 \ll_{B_0,\epsilon,e,P}
 \frac1{\sqrt\ell}
 \sum_{|j|,|k|\le\sqrt\ell}
   \mathbb E\!\!\!\sum_{\substack{0\le d<\ell,\ H_d\ge H_*\\
                          |U_d^j|\le\sqrt{H_d}\log^2\ell}}
                D_d^{jk}\,W_{H_d}(U_d^j)
               +\ell^{-P}.}                                     \tag{2}
$$
The sum uses a single experiment for each pair. Each departure occurs there only once, regardless of the number of bottom lengths.

For the conventions of TSE put $J=\lceil\sqrt\ell\log\ell\rceil$, $R_*=2^\ell3^{-\ell/2-J}$, and use $U$ uniform on $[0,2^\ell)$. The integer part provides the fair bits and the fractional part is independent. Take
$$
 \begin{split}
       X&=3^{j+J}\lfloor U\rfloor,\qquad
       Y=3^{k-e+J}\lfloor 3^e U+tR_*\rfloor,\\
       U_d^j&=2j+2u_d(X)-d,\qquad
       G_d=k-j+u_d(Y)-u_d(X),\\
       D_d^{jk}&={\bf1}_{\{G_d=0,\ T^d X\not\equiv T^d Y\bmod2\}} .
 \end{split}
$$
Here $T(2v)=v$, $T(2v+1)=3v+2$, and $u_d$ counts odd inputs through the first $d$ steps. All starting exponents are nonnegative for the indicated rows at large $\ell$. A uniform period $2^q$ suffices for any calculation reading only $q$ bits, in particular for every term of (2) if $q\ge\ell-H_*+1$.

**Relation to TSE.** With $h=2n-\lfloor n/2\rfloor$ the bound
$$
                    W_{2,1/2}(x,n)\ll A_h+n^{-1/2}               \tag{3}
$$
follows from TSE (50). Indeed multiply that comparison by $e^{-2j^2/n}/n$ and sum over $j$. At $L,z$ the unnormalized sum of walk weights is
$$
     \mathbb E e^{-(z-S_{2n-L})^2/(2n)}
          \le e^{-z^2/(2(3n-L))}
          \le e^{-z^2/(2(2h-L))}.
$$
The first bound follows by the Gaussian tangent inequality and $\cosh\theta\le e^{\theta^2/2}$. The second uses $2h\ge3n$. Also $2n\le4h/3$. Thus a bound on the right of (2) gives control at the boundary $c+1/\delta=1$ of TSE. These estimates by themselves make no assumption or conclusion about overlaps. The arguments below use project manuscripts, without formal verification or external review.

## 1. The reverse estimate

### 1.1. Boxes and the Gaussian coefficient

For $D\ge1$ the kernel satisfies
$$
       K_D(v)\ll D^{-1}(1+|v|/\sqrt D)e^{-v^2/(2D)}.              \tag{4}
$$
Indeed $\mathbb E|v+S_D|\le |v|+\sqrt D$. The point bound for $p_D$ with the exact coefficient $1/2$ follows by Stirling on $|v|\le D/2$ and by the strict improvement over the quadratic exponent of the binary entropy bound outside this interval. Explicitly the rate function at $a=v/D$ is
$$
   \tfrac12((1+a)\log(1+a)+(1-a)\log(1-a))\ge a^2/2+a^4/12 .
$$
For reachable $|v|\le C\sqrt D$ we also have $K_D(v)\gg_C1/D$ by the local binomial bound and $\mathbb E|v+S_D|\ge\mathbb E|S_D|\gg\sqrt D$.

Uniformly for $r\ge1$, any rectangle of lengths $r$ in $L$ and $\sqrt r$ in $z$ satisfies
$$
                     \sum_{\rm rectangle}\psi_h(L,z)\ll r.       \tag{5}
$$
Take a source with level about $10r$ above the rectangle, transverse coordinate nearest its center with the prescribed parity, and use the lower bound just proved in the dual hypothesis. The same estimate holds for any fixed multiples of these side lengths with adjusted constants. In particular $A_h\ll1$ by summing exponentially weighted boxes of size $h$ by $\sqrt h$.

For a fixed source $(H,u)$ write
$$
         m=\frac{H}{1+u^2/H},\qquad D=H-L,\quad
         V=L-h,\qquad y=z-Lu/H.
$$
Then $1/2\le m\le H$, $1/m=1/H+u^2/H^2$ and $W_H(u)\asymp(Hm)^{-1/2}e^{-u^2/(2H)}$. When using (5) with $m<1$ take size one, changing constants only. For $D>0$ we have exactly
$$
 \frac{(u-z)^2}{2D}+\frac{z^2}{2(2h-L)}-\frac{u^2}{2H}
       =\frac{H y^2}{2DL}+\frac{V z^2}{L(2h-L)} .
$$
This is at least
$$
                      c\,\frac{H y^2}{D h}+c\,V/m-C .           \tag{6}
$$
Indeed $V/m=V/H+Vu^2/H^2\le1+2V(z^2+y^2)/L^2$, and the two coefficients are bounded by fixed multiples of the coefficients in the identity. Combining (4), (6) and $|u-z|\le D/\sqrt m+|y|$ gives, for $D\ge m$,
$$
 \frac{K_D(u-z) w_h(L,z)}{W_H(u)}
      \ll \frac{\sqrt{H/D}}h
             \exp\!\left(-c\frac{H y^2}{D h}-c\,V/m\right).       \tag{7}
$$
The term $|y|/\sqrt D$ is absorbed by a fixed fraction of the first Gaussian.

### 1.2. Bottom lengths $h\le H/3$

Here $D\asymp H$. First let $h\le m$. Directly from (4),
$$
          \frac{K_D(u-z)}{W_H(u)}
              \ll (1+|z|/\sqrt H)\exp(C|z|/\sqrt m).
$$
Indeed discard the nonpositive terms in $u^2/(2H)-(u-z)^2/(2D)$ other than the cross term. For $|z|\le C_0\sqrt m$ this costs a constant times $A_h$ after summation against $w_h\psi_h$. For larger $|z|$, choosing $C_0$ large and using $h\le m$, the ratio times $w_h$ is
$$
                      \ll h^{-1} e^{-c m/h} e^{-c z^2/h}.
$$
Summation by (5) costs $O(e^{-c m/h})$. This is summable over $h\le m$ with the given multiplicity.

For $m<h\le H/3$ we have $D\ge m$. The right side of (7) is at most $C h^{-1}e^{-c y^2/h-c V/m}$. Over a level interval of length $m$ the center $Lu/H$ moves by at most $\sqrt m$. Divide $V\ge0$ into intervals of length $m$ and use boxes of width $\sqrt m$ in $z$. On each such level interval the transverse Gaussian needs $O(1+\sqrt{h/m})$ boxes counting their decaying weights. Thus the total after summing against $\psi_h$ is
$$
             \ll h^{-1}m(1+\sqrt{h/m})\sum_{i\ge0}e^{-ci}
             \ll\sqrt{m/h}.
$$
This too is summable over the indicated $h$.

### 1.3. Bottom lengths $H/3<h\le H$

There are $O(B_0)$ such lengths. For $D\ge m$ take ranges $D_0\le D<2D_0$ with $D_0=2^i m$, $i\ge0$. On such a range (7) is at most
$$
                 C(D_0 H)^{-1/2}e^{-c y^2/D_0-c V/m}.
$$
The same partition by $V$ and the moving center as in §1.2 gives weighted mass $O(\sqrt{D_0 m})$ before the prefactor. Hence each range costs $O(\sqrt{m/H})$ and the total is bounded since $(1+\log(H/m))\sqrt{m/H}\ll1$.

It remains to treat $0\le D<m$. Here
$$
                 \frac{w_h(L,z)}{W_H(u)}
                    \ll \sqrt{m/H}\exp(|u-z|/\sqrt m)
$$
because $2h-L\le H$. On $|u-z|\le\sqrt m$ use the original dual hypothesis, giving a bounded contribution including $D=0$. On the complement $D>0$ is required for a nonzero kernel. By (4) the product with the kernel is bounded by
$$
                 C\sqrt{m/H}\,D^{-1}
                          e^{-c m/D}e^{-c(u-z)^2/D}.
$$
This follows by absorbing the linear exponent and polynomial factor into the Gaussian since $D<m$. Sum over $D$ on each dyadic range by (5) at the corresponding size and then sum the factors $e^{-c m/D}$ geometrically. All bounds in §§1.2–1.3 together prove (1). $\square$

## 2. From white observations to mixed departures

### 2.1. A supply of paths after their first tie

Let $\tau$ be the first time $G_d=0$, and put $b=\lfloor\ell/4\rfloor$. For every $h$ under consideration, $h\le L\le4h/3$, $|z|\le\sqrt h\log\ell$ of the required parity, and $s=\ell-L$, we have
$$
 \sum_{|j|,|k|\le\sqrt\ell}
       \Pr\{\tau\le b,\ U_s^j=z\}\gg\sqrt\ell .                  \tag{8}
$$
This holds also conditionally on the fractional part of $U$. In fact $s\ge3\ell/4$ and $z=o(\sqrt\ell)$ uniformly for large $\ell$. For $|j|\le\sqrt\ell/2$ the marginal mass is $\gg1/\sqrt\ell$ by the local binomial bound. The first-tie estimate of [Return estimates](shift-entrance.md), SE §1.3, gives $\Pr(\tau>b)\ll |k-j|/\sqrt\ell$ uniformly in the current offsets. Given the history at $b$, the remaining signs of the first branch have their fair law, giving a point bound $O(1/\sqrt\ell)$. Thus for $|j-k|\le c_0\sqrt\ell$ with $c_0$ small, the lost probability is less than half the marginal mass. There are $\gg\ell$ such pairs in the stated range.

For the first signs of this pair the natural phase at a tie at $s$ is the one used to mark $(L,z)$. To check this, put $c_*=\lfloor3^e\{U\}+tR_*\rfloor$, so
$$
                 Y=3^{k-j}\big(X+3^{j+J-e}c_*\big).
$$
For $V=X,Y$ write $Z_s(V)=T^s V-3^{u_s(V)}2^{-s}V$. If $G_s=0$ and $U_s^j=z$, then
$$
         T^sY-T^s X
           =x2^L3^{(z-L)/2}+Z_s(Y)-Z_s(X)
                      +O_e(3^{J+z/2}2^{-\sigma s}),\qquad
               \sigma=1-(\log_2 3)/2 .
$$
Indeed use $3^{j+J-e}3^{u_s(X)}2^{-s}c_*$ in the difference and $|c_*-tR_*|\le 3^e+1$. The last error is exponentially small in $\ell$. Thus on a marked site at a tie we have $|Z_s(Y)-Z_s(X)|>1/32$ for large $\ell$.

### 2.2. The correction after an early tie

For the moment fix $j,k$. Use the filtration of the fractional part and the successively revealed low bits. Let $J_d=|G_d|$ and order the two positions by the exponents on the unused bits at $d$. Define
$$
       V_d=\sqrt{|3^{-J_d}Z_d({\rm high})-Z_d({\rm low})|},
       \qquad I_d={\bf1}_{J_d>0}+D_d^{jk}.
$$
At ties either order gives the same value. In the notation $Z_d({\rm high})$ and $Z_d({\rm low})$ use the corrections along the respective original branches. CA §4 gives the pointwise inequality
$$
           V_{d+1}\le a_d V_d+I_d,\qquad
           \mathbb E(a_d\mid\mathcal F_d)\le\vartheta
                           =\frac{1+\sqrt3}{2\sqrt2}<1 .          \tag{9}
$$
At a positive gap take $a_d=3^{p/2}/\sqrt2$ where $p$ is the next parity of the lower branch. Their order cannot reverse strictly. At a tie with equal parities use the same coefficient for the common parity. At a departure take $a_d=1/\sqrt2$ by putting the even branch first. The type of a step is known before its sign. Thus (9) holds with the different initial exponents used here. It implies $\sup_d\mathbb E V_d\ll1$ since $V_0=0$.

Write $\mathcal D(d,u)=\Pr(D_d^{jk}=1,\ U_d^j=u)$ and use forward time $d$ for convolution with the kernel $K$. For $d\ge b$,
$$
       \Pr(\tau\le b,\ I_d=1,\ U_d^j=u)
                    \le C(K*\mathcal D)(d,u).                    \tag{10}
$$
For positive gaps after a tie, use the unique surviving excursion initiated by an earlier departure. Given the history just before that sign the two current positions have equal odd coefficient on the remaining bits and a fixed odd integer difference. CA (10) gives the upper bound on its survival with the indicated sign sum. Either orientation is allowed by using an integer representative of the offset modulo the needed power of two. The departure at $d$ itself is charged by $K_0$. This proves (10).

Use the nonnegative kernel on the sign lattice
$$
  R_0(v)={\bf1}_{v=0},\qquad
  R_a(v)=\vartheta^{a-1}{\bf1}_{\{|v|\le a,\ v\equiv a\bmod2\}}
                                                        \quad(a\ge1).
$$
For the marked sites in (8) we claim
$$
          \Pr(\tau\le b,\ U_s^j=z)
              \ll \vartheta^{s-b}+(R*K*\mathcal D)(s,z).         \tag{11}
$$
A positive gap is already controlled by (10). At a tie the probability is bounded by a constant times $\mathbb E[V_s{\bf1}_{\{\tau\le b,\ U_s^j=z\}}]$ by §2.1. Iterate (9) from time $b$. The initial term is $O(\vartheta^{s-b})$ by the bounded first moment and successive conditional expectations. A source $I_{s-a}$ can contribute only from $U_{s-a}^j=z-v$ with $|v|\le a$ and the proper parity. Drop all other restrictions on the signs following this source. The product $a_{s-a+1}\cdots a_{s-1}$ has conditional expectation at most $\vartheta^{a-1}$ given the history at $s-a+1$. Both $I_{s-a}$ and $\{\tau\le b\}$ are already known. Sum over the possible $v$ and use (10). This proves (11).

### 2.3. Charging each departure once

Multiply (11) by $w_h(L,z)\psi_h(L,z)$ at $s=\ell-L$ and sum over the sites of (8), the bottom lengths and the pairs. The omitted tails $|z|>\sqrt h\log\ell$ have total weight $O_P(\ell^{-P})$ for every $P>0$ by the Gaussian and $\psi_h\le1$, even after any fixed polynomial loss. The same convention applies to the term $\vartheta^{s-b}$ since $s-b\gg\ell$. The left side is at least $c\sqrt\ell\,\mathcal A$ up to these errors by (8).

For a single source $(d,u)$ write $H=\ell-d$. By commutativity of the two nonnegative convolution kernels, one may first shift the source by $(a,v)$ with mass $R_a(v)$ and then apply $K$. We must have $H-a\ge L\ge H_*$ for a contribution. Terms with $a>\log^2\ell$ are negligible by the exponential tail of the mass of $R$, even summed over the polynomially many pairs, times and retained sites. If $|u|>\sqrt H\log^2\ell$ and $a\le\log^2\ell$, the displacement required of $K$ is at least $\tfrac12\sqrt H\log^2\ell$ on the retained sites. Its time is at most $H$, so (4) gives a negligible total again.

For the remaining sources apply (1) at $(H-a,u+v)$. Its parity is correct and $|u+v|\le H-a$ for large $\ell$. The change in the Gaussian exponent is bounded by
$$
    C\left(\frac{|u|a+a^2}H+\frac{u^2a}{H^2}\right)=o(1)
$$
uniformly, since $H\ge H_*$, $|u|\le\sqrt H\log^2\ell$ and $a\le\log^2\ell$. The prefactors are comparable. Hence the entire cost per source is bounded by $C(1+\mathcal A)W_H(u)$ after summation over $R$, which has bounded total mass. Summing the source probabilities, dividing by $\sqrt\ell(1+\mathcal A)$ and using (8) proves (2). $\square$
