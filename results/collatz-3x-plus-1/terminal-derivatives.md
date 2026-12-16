# Arithmetic restrictions on the derivative at an overlap of Collatz measures

16 December 2026 · Research manuscript

Use the real visit measures $M_a$ of [Integer clocks](integer-clocks.md), IC, in the coordinate $y=x3^d2^{-k}=a-B$ when $T^k x=a,\ u_k(x)=d$. Here $T(2x)=x,\ T(2x+1)=3x+2$ and $u_k$ counts odd inputs in the first $k$ steps. Let
$$
    \Gamma=2^{\mathbb Z}3^{\mathbb Z},\qquad
    \mathcal L=\{s\in\mathbb R\setminus\mathbb Q:
       \text{ for every }D>0\text{ there are infinitely many }
       p/d\text{ with }d\ge1,\ |s-p/d|<d^{-D}\},
$$
where the approximants are rational with positive integer denominators. The set $\mathcal L$ consists of the Liouville numbers.

**Theorem.** Let $f$ be a $C^{1,\theta}$ diffeomorphism between two compact intervals of the positive half-line, $0<\theta\le1$, of either orientation. Let $\mu$ be dominated by the restrictions of $M_a$ and $(f^{-1})_*M_b$ on the domain, with the latter measure formed using the image interval. Then
$$
   \boxed{\quad (f')_*\mu\text{ is carried by }\Gamma\cup\mathcal L,
       \qquad \text{every atom of }(f')_*\mu\text{ belongs to }\Gamma .
         \quad}                                                   \tag{1}
$$
In particular the part on $\mathcal L$ must be nonatomic. The theorem also holds for first-entry submeasures and, using [The closed set of inverse values](terminal-carrier.md), TC (1), for the corresponding intersections in Hausdorff measure of gauge $r\sqrt{n\ln\ln n}$, $n=\log_2(1/r)$. We do not exclude a diffuse exceptional distribution of Liouville derivatives.

The proof uses the one-pair comparison of [Exceptional slopes](terminal-slopes.md), ES §§2–3, and the count test of [Affine intersections](terminal-affine.md), AF §§1–5, with their inputs. In particular it needs IC (34a), the mixed sign lemma of [Dilations](terminal-dilations.md), DL §3.1, and [Clock multiplicity](clock-multiplicity.md), CM (4). The additional point for rational slopes is a second binomial segment before testing the exact visit. This makes the comparison uniform over the as yet unknown visit probabilities inside short intervals. These are paper arguments without external review or formal verification.

## 1. A test under two different sampling densities

We argue by contradiction on each of the following kinds of positive common part.

* The derivative is a fixed rational $s\ne0$ outside $\Gamma$.
* The inverse derivative $\lambda=1/f'$ satisfies $\|j\lambda\|\ge c j^{-K}$ for all positive integers $j$, with fixed $K\ge1,c>0$. The bars here denote distance to integers.
* The derivative is a single fixed irrational number in $\mathcal L$.

Countable unions suffice in the first two cases. For an irrational of finite irrationality exponent the stated lower bound holds for some $K$ and $c$, and the property is preserved by inversion. In the last case we may interchange the two systems as needed. Under a change of orientation between the systems the common measure is transported by the map, preserving its positivity.

In the first case we may arrange $s=A/B_0$ with $A$ a nonzero odd integer, $B_0>0$ odd, and $s\notin3^{\mathbb Z}$. Indeed apply AF (2) with $j=v_2(s)$ when $j\ge0$ to enlarge the second measure and replace $f$ by $f/(2^j3^{-u_j(b)})$. When $j<0$ enlarge the first and precompose $f$ with multiplication by $2^{-j}3^{-u_{-j}(a)}$. Restrict the new domain accordingly. The overlap has positive mass after a fixed rescaling of that mass. These changes only multiply the derivative by constants in $\Gamma$.

Let $D$ be the Borel set in the domain carrying the derivative condition in the case considered. Fix a small $\delta>0$. As in AF (3), choose a sufficiently short compact interval $J$ in the domain, $J'=f(J)$, on which both measures have positive mass. Use
$$
      \mu_a=M_a|_J/M_a(J),\qquad \mu_b=M_b|_{J'}/M_b(J'),
                       \qquad \phi=f^{-1}.
$$
We can arrange
$$
  d_{\rm TV}(\mu_a,\phi_*\mu_b)<\delta,\qquad
           \mu_b(f(D\cap J))>1-\delta.                           \tag{2}
$$
In fact differentiate the two densities with respect to the sum of the two measures at a point of positive densities and of full relative density of $D$ for both measures. Such points exist by the assumed positive overlap on $D$.

Use AF (4) with $k=2d\to\infty$ first and then $h\to\infty$, with $L>2$ fixed. In particular
$$
 \begin{gathered}
 \sigma=1-(\log_2 3)/2,\quad l=2\left\lceil
     \frac{h+h^{3/4}}{2\sigma}\right\rceil,\quad S=k-l,\quad
 u_c=S/2,\qquad \xi(u)=2(u-u_c)/\sqrt l,\\
 \mathcal I=\{u:|\xi(u)|\le L\},\quad u_0=\min\mathcal I,\quad
 R_u=2^l3^{u-d},\quad R_*=R_{u_0},\quad
                       R=2^k3^{-d}.
 \end{gathered}
$$
Write $J_a=J,\ J_b=J'$. The $2^h$ equal cells of $J$ are $I_P^a$, their images $I_P^b=f(I_P^a)$. In system $z=a,b$, take $U_z$ uniform on $R_*J_z$ and use the cell containing $U_z/R_*$. Write $\mathbb E_z$ for its expectation. Put
$$
 X_z=\lfloor U_z\rfloor,\quad A^z_u=3^{u-u_0}X_z,\quad
 F^z_u={\bf1}_{\{\mathscr L_l(A^z_u)=(d-u,z)\}},\quad
 Y^z_u(i)=\xi(u)+(2u_i(A^z_u)-i)/\sqrt l ,
$$
where $\mathscr L_i=(u_i,T^i)$. Take $q=\lfloor\beta h\rfloor$ for a sufficiently small fixed $\beta>0$, $\rho=\beta\sigma$, $\chi=\varphi_{1-\rho}$, the centered normal density of variance $1-\rho$. Write $\varphi=\varphi_1$. Take $u_*$ nearest to $\xi=1$ on the count grid. The first test $C^a$ is $\chi(Y^a_{u_*}(q))$ as a function of $U_a$, and the second is
$$
                     C^b(U_b)=C^a(R_*\phi(U_b/R_*)).
$$
Both take values in $[0,1]$. Define $w^z(P)$ as the fraction of integers in $R I_P^z$ with $\mathscr L_k=(d,z)$ and put
$$
       D_z=\frac{\mathbb E_z[C^z w^z(P)]}{c_z\pi_k(d)},
             \qquad c_z=M_z(J_z)/|J_z|,\quad
                        \pi_n(v)=2^{-n}\binom nv .
$$

For fixed $h$, IC (1) identifies the limiting cell masses with $\mu_z(I_P^z)$ after this normalization. Indeed the cell sampling weights in the second system are $|I_P^b|/|J'|$. The two conditional test means on corresponding cells differ by $O_f(2^{-\theta h})$, since one averaging law is tilted by the absolute derivative, bounded away from zero with that oscillation. Therefore
$$
          \limsup_h\limsup_k |D_a-D_b|\le\delta .                \tag{3}
$$
In each separate system AF (7) holds in the form
$$
 \limsup_h\limsup_k\left|D_z-
    c_z^{-1}\sum_{u\in\mathcal I}\mathbb E_z[C^z F^z_u]\right|
                   \le \Pr(|Z|>L),\qquad Z\sim N(0,1).           \tag{4}
$$
For clarity, all lengths $|I_P^z|$ are between two fixed positive multiples of $2^{-h}$. The first line of ES (7) applies without change. For its reverse error, weighting by actual cell lengths makes the step weight of ES §2.2 constant. Both the true mass and the modeled mass are thus computed on the full interval $J_z$ and their normalized difference tends to $\Pr(|Z|>L)$. For the reference replacement in AF (11), a uniform integer draw from $R_u I_P^z$ has conditional point masses at most $2/(R_u|I_P^z|)$ and offsets of size at most $2R_u|I_P^z|$. The ratio of the largest to smallest lengths is bounded. The argument with (10) of AF and SE (13) applies over this common offset range with a fixed factor. This proves (4), including with any bounded test in $[0,1]$ on the respective reference.

AF (13) gives the first-system value in (4), up to the indicated tail, as
$$
        \int_{-L}^L\big(\varphi(1)\varphi(\xi)+V_\rho(\xi)\big)\,d\xi ,
                  \qquad \int_{\mathbb R} V_\rho(\xi)\,d\xi>0.   \tag{5}
$$
Here $V_\rho$ is the positive covariance in AF (12). Its value is independent of $J$.


## 2. Tangents on intermediate cells

Fix $0<\eta<\theta/(2(1+\theta))$ and group the $2^h$ image cells into consecutive groups of $2^{\lfloor\eta h\rfloor}$ cells each. Call the resulting intervals $I$. Their lengths are comparable to $2^{-(1-\eta)h}$. Keep those meeting $f(D\cap J)$, and write $\mathcal R$ for their union. For each kept interval take one such meeting point $y_I$ and use the inverse derivative $\lambda_I=\phi'(y_I)$. For $U_b/R_*\in I$ we have
$$
  R_*\phi(U_b/R_*)=\lambda_I U_b+c_I+O(2^{-c h}),\qquad
        c_I=R_*(\phi(y_I)-\lambda_I y_I),                        \tag{6}
$$
with $c>0$. Indeed $\log_2 R_*=h+o(h)$ and $(1-\eta)(1+\theta)>1$. Conditional on this interval the scaled variable is uniform on an interval of length $2^{\eta h+o(h)}$. Since $|\lambda_I|$ is bounded above and away from zero, the integer part in $C^b$ may be taken from the affine approximation with exponentially small probability of a change. Call the resulting test $\widetilde C$. Write $\bar C$ for the expectation of $C^a$ under exactly uniform low $q$ bits, so $\bar C\to\varphi(1)$.

It suffices to show, uniformly for $u\in\mathcal I$ with $L$ fixed, that
$$
 \mathbb E_b\big[{\bf1}_{U_b/R_*\in\mathcal R}
               (\widetilde C-\bar C)F^b_u\big]=o(l^{-1/2}) .    \tag{7}
$$
Indeed on discarded cells the contribution of the true normalized masses to $D_b$ is at most $\delta$ in the first limit by (2), since the cells are discarded in whole groups. Apply (4) with the test restricted to the kept groups, then (6), (7) and nonnegativity of $\bar C F^b_u$. The full-interval mean $\mathbb E_b F^b_u=c_b\pi_l(d-u)+o(l^{-1/2})$ is AF (9). Thus
$$
     \limsup_h\limsup_k D_b\le\delta+\Pr(|Z|>L)
                       +\varphi(1)\int_{-L}^L\varphi(\xi)\,d\xi .
$$
For each case choose $\beta$ and any subsequence below first, then take $L$ large and $\delta$ small. This contradicts (3) and (5).

## 3. The two irrational cases

We detail the use of AF §5 on intervals of shorter height. Write
$$
 m_0=\lfloor\alpha h\rfloor,\quad m=m_0+q,\quad
              H=2^{\lfloor m/500\rfloor},\quad M=2^m .
$$
Take $\alpha+\beta<\eta/4$. We require the two rotation estimates in AF §5.1 with $\lambda=\lambda_I$ and with the length threshold $2^{\eta h/2}$ in place of $2^{h/2}$. The estimates are uniform in $I$ in the second case of §1. Indeed take $\alpha<\eta/(32K)$, then $(3K+1)\beta<\alpha/2000$. The same regular-mesh argument gives discrepancy $O(2^{m_0}D_1^{-1/(2K)}+D_1^{-1/2})=O(2^{-2q})$ on every interval of length $D_1\ge2^{\eta h/2}$, and the frequencies $n\lambda_I/2^q$, $0<|n|\le2^{3q}$, have mutual distance at least $H^{-1}$ modulo one. In the third case all the $\lambda_I$ are the same. Apply the Liouville construction in AF §5.1 with its resolution parameter replaced throughout by $\lfloor\eta h\rfloor$, interchanging the two systems if required to get odd denominators. Equivalently take $\alpha=\eta/16$, $0<\zeta<\alpha/4000$, $h=\lfloor(\log_2 d_i)/\zeta\rfloor$ for the odd denominators $d_i$ there and $0<\beta<\zeta/10$. The mesh errors are again uniform on the required lengths.

Condition on $v=\{U_b\}$ within any kept interval and remove the two possible incomplete $M$-blocks of $X_b$. The cost is exponentially small. The remaining block indices $z$ run over at least $2^{\eta h/2}$ consecutive integers. For $X_b=Mz+x,\ 0\le x<M$, (6) gives exactly the phase in AF §5.4 with rotation $\lambda_I2^{m_0}$ and constant $2^{-q}(\lambda_I v+c_I)$. The proof of AF (14) is unchanged, since it involves only the first-system test on the full uniform residue space. The classes of equal labels $\mathscr L_m(3^{u-u_0}X_b)$ inside subblocks of $H$ points are independent of $z$. By AF (16), (18), the mean square of the class averages of the high-conductor residual test $C^\circ$ is $o(l^{-1/2})$, uniformly over the intervals and $v$, with weights proportional to class sizes. This uses $u-u_0=O_L(\sqrt l)=O_{L,\alpha}(\sqrt m)$.

Average these **squared** bounds with the actual interval and fractional-part weights. Now use Cauchy–Schwarz once with the full-interval bound $\mathbb E_b F^b_u=O(l^{-1/2})$. The test $F^b_u$ is constant on each class at given $z$. Thus the high-conductor residual contributes $o(l^{-1/2})$. The discarded low-conductor part after subtracting the mean is uniformly $o(1)$ by AF (14), giving the same final error. This proves (7) without requiring a local upper bound for the exact visit on each short interval.

## 4. The rational case

In this case $\lambda_I=B_0/A$ is fixed. Use the sequence of $h$ in AF §4 for the mixed sign estimate, and write $q'=2q$. Below $\beta>0$ is sufficiently small depending on $\eta$ and the projection constants. Within a kept interval, write
$$
 U_b=|A|(Z_0+v),\quad 0\le v<1,\qquad
 X_b=|A|Z_0+\lfloor |A|v\rfloor,\quad
 \widetilde X_a=\operatorname{sgn}(A)B_0 Z_0+
                \lfloor\operatorname{sgn}(A) B_0v+c_I\rfloor .
$$
For fixed $v$, $Z_0$ is uniform on a consecutive interval of length $2^{\eta h+o(h)}$. Its low $q'$ bits are uniform up to exponential error. Set $j=u-u_0,\ w=u_{q'}(3^j X_b)$. Conditional on these bits and on $v$, the probability of $F^b_u=1$ is
$$
                         B_{I,u}(w)+O(l^{-3}),                  \tag{8}
$$
where $B_{I,u}(w)\in[0,1]$ is independent of the particular low word and $v$.

In fact the state after $q'$ steps runs in one class of step $|A|3^{j+w}$ on $3^{j+w}2^{-q'}R_*I$, up to translation by the correction and rounding of the endpoints. The length is at least $2^{\eta h-q'+o(h)}$. The endpoint errors of size $O_A(3^{j+w}+(3/2)^{q'})$ cost exponentially little for small $\beta$. Apply IC (34a) to the test of remaining count $d-u-w$ and endpoint $b$, with delay $\lfloor\eta h/8\rfloor$ and power at least four. The test is determined by the delayed label. The logarithm of the modulus is at most $O_L(\sqrt h)+q'\ln3+O_A(1)$, admissible after reducing $\beta$. The unrestricted mean on the displayed interval is $B_{I,u}(w)$. This proves (8).

For any fixed $K_1>0$, under the exactly fair low digits, uniformly for $|w_0-q'/2|\le K_1\sqrt l$,
$$
  \mathbb E\big[(\widetilde C-\bar C){\bf1}_{w=w_0}\big]
                                =o(1)\pi_{q'}(w_0).              \tag{9}
$$
To see this expose the first $q$ bits. At that time the two standardized centered counts, divided by $\sqrt q/2$, converge to independent standard normals by DL (11) and AF §4, uniformly in the offsets. The remaining $q$ second-system letters are fair conditionally. Thus the indicator in (9) is replaced by $\pi_q(w_0-u_q(3^jX_b))$. After multiplication by $\sqrt q$, this is uniformly bounded and on each compact range of the first $q$-step count fluctuation is asymptotic to a continuous Gaussian function of that fluctuation, along each convergent sequence of $(w_0-q'/2)/\sqrt l$. The contribution outside a compact range is uniformly small by the binomial tails. The limiting centered first test is independent of this function and has mean zero. Since $\sqrt q\,\pi_{q'}(w_0)$ is bounded below on the specified range, (9) follows by compactness.

Multiply (9) by the nonnegative weights $B_{I,u}(w_0)$, sum and then integrate in $v$ and over the kept intervals. By (8) the sum with weights $\pi_{q'}(w_0)$ is at most the **full** probability of $F^b_u=1$ plus $O(l^{-3})$, hence $O(l^{-1/2})$. The part with $|w-q'/2|>K_1\sqrt l$ costs at most the unrestricted probability of the same event together with $F^b_u=1$. Multiplied by $\sqrt l$ this tends uniformly to zero as $K_1\to\infty$ after $h\to\infty$, by AF (9)–(10) on $J'$ at time $q'$. The smallness requirement there is met by first decreasing $\beta$. This proves (7) and hence (1). $\square$

The proof for Liouville atoms uses an orientation and a sequence of resolutions fixed for the entire positive-mass level set. Pointwise availability of these sequences for varying derivatives does not imply such a common choice.
