# Konyagin’s least represented sum in a prime cyclic group

Mark Watson

*Abstract.* How many times can every sum of two elements of a set of $n$ residues modulo a prime $p$ occur? Counting ordered pairs, we prove that some sum occurs at most
$$
 \exp(10^{20})\,n^{1-1/(10^9(1+c^2))}
 \qquad\text{if }\log n\le c\sqrt{\log p}.
$$
Near $\sqrt p$ we save a factor greater than every fixed power of $\log p$. Both estimates use a gap in a dilate of the sumset. For the power saving we keep all the points in one translate of a convex progression and use Fourier inversion. Near the upper end of the range we cut a short interval out of a covering progression and approximate a single generator. For $n\le(\log p)^d$ a different argument gives the bound $\binom{2d}{d}$, uniformly in a growing range of degrees. For $1/2<\alpha<1$ we construct progressions $A$ of size $n$ with $\log n\sim(\log p)^\alpha$. In every nonzero dilate of $A$, a subset whose pairwise differences are all shorter than the mean spacing $p/|A+A|$ has at most $n^{o(1)}$ points. Yet in a suitable dilate every difference of the whole set is shorter than the largest gap in its sumset. We formalize the finite estimates in Lean and deduce this distinction on paper.

## 1. The problem and the ranges

Let $p$ be prime and let $\varnothing\ne A\subseteq\mathbb F_p$. Put
$$
 n=|A|,\qquad D=A+A,\qquad
 r_A(w)=\#\{(x,y)\in A^2:x+y=w\},\qquad
 \nu(A)=\min_{w\in D}r_A(w).
$$
A pair of distinct summands counts twice and a double once. Konyagin asked [L, Problem 5, p. 6] whether there exist absolute constants $C,\varepsilon>0$ such that
$$
 \nu(A)\le Cn^{1-\varepsilon}\qquad(n<\sqrt p)
 \tag{1}
$$
for all sufficiently large primes. The difficulty is that a large mean need say very little about the minimum. An interval with $2n<p$ has mean $n^2/(2n-1)$ and minimum one.

Write $X=\log p$, $Y=\log X$ and $L=\log n$, with natural logarithms unless a base is indicated. For $Y\ge2$ put
$$
 D_p=\left\lfloor\frac{\log\log Y}{1000}\right\rfloor,\qquad
 B_d=\binom{2d}{d},\qquad
 \Psi(L,X)=\min\left\{\frac L{\log L},\sqrt{\frac X{\log X}}\right\}
 \quad(L>1).
$$
The five estimates below come from [W1]–[W5]. The last two columns give upper bounds for $\nu(A)$. The earlier estimates have their own ranges, indicated where these differ from the first column. The letters $a,a_1,a_2$ denote positive absolute constants.

| Range of the present result | Earlier estimates | Present estimate |
|:--|:--|:--|
| $n\le X^d$, $2\le d\le D_p$ integral | $B_d$ for fixed $d$ and sufficiently large $p$ [W0] | $B_d$ simultaneously for all such $d$ (§6) |
| $1024\le L\le\sqrt X/4$ | $\ll n\exp(-a_1L^{1/4})$ for $L\le a_2\sqrt X$ [SS] | $n\exp(-L/(1024\log L))$ (§3) |
| $L\le X^\alpha$, $0<\alpha<1/2$ | $n\exp(-a(\log L)^2)$ for large $n\le 2^{(\log_2 p)^{1/5}}$ [LS], also [SS] above | $C_\alpha n^{1-\varepsilon_\alpha}$ (§5) |
| $L\le c\sqrt X$, $c>0$ | [SS] for $c\le a_2$ | $\exp(10^{20})n^{1-\theta_c}$ (§5) |
| $n_0\le n<\sqrt p$ | $\max\{1,nX^{-1/2+o(1)}\}$ [GR, LS] | $n\exp(-10^{-70}\Psi(L,X))$ (§4) |

In the first row one may take $p\ge\lceil\exp(\exp 2)\rceil$. The degree range is empty until $\log\log Y\ge2000$. The power estimates hold for every prime, with
$$
 C_\alpha=\exp\big(10^{20}+\exp(10/(1-2\alpha))\big),\quad
 \varepsilon_\alpha=\frac{1-2\alpha}{4\cdot10^7},\qquad
 \theta_c=\frac1{10^9(1+c^2)}.
$$
In the last row $n_0=\lceil\exp(10^{280})\rceil$. When $n\asymp\sqrt p$, the second term of $\Psi$ is the smaller one and $\sqrt{X/\log X}/\log X\to\infty$. Thus $\nu(A)=o(n/X^a)$ for every fixed $a>0$ there. Since $\sqrt{X/\log X}=o(L)$ in this case, (1) remains open.

### Earlier results

The full range estimate in the middle column is the observation of Łuczak and Schoen [LS, (2), p. 102]. Write $R=|D|/n$. If $n/p\le(32R)^{-12R^2}$, Green and Ruzsa [GR, Theorem 1.3, p. 2] give a model in the integers preserving all pair sum equalities in both directions. The largest sum has one representation. Otherwise $12R^2\log(32R)>X-L>X/2$, so $R\gg\sqrt{X/\log X}$ and $\nu(A)\le n/R$. The earlier exponential savings in the table are due to Łuczak and Schoen [LS, Corollary, p. 102] and Schoen and Shkredov [SS, Theorem 6.1, pp. 137–138].

A power saving for $n\le X^h$ with any fixed $h\ge1$ already follows from Łuczak and Schoen [LS, Theorem 1, p. 101]. Their case $d=3$ gives $\nu(A)<n/K$ when $K\ge2^9$ and
$$
 256K^{64/3}\le n\le p^{1/(16K)}/(32K).
$$
Take $K=n^\sigma$ with $0<\sigma<\min(3/64,1/h)$. For large $n$ the upper restriction follows from $16K\log(32Kn)\ll_h X^{h\sigma}\log X=o(X)$. Croot and Schoen [CS, Lemma 3, p. 50], applied to $A$ and $-A$, give
$$
 \nu(A)\ll 1+nL^2/X\qquad(10\le n\le p/2).
$$
This is $O_h(n^{1-1/(2h)})$ on $n\le X^h$, since $L^2\ll_h\sqrt X$.

For $2\le j\le p$ write $f_j(p)$ for the largest $m$ such that every $A$ with $1\le n\le m$ satisfies $\nu(A)<j$. Jańczak [J, Corollary 3, p. 7] gives $f_j(p)+1\gg\sqrt j\,X$. Taking $j=\nu(A)$ when $\nu(A)\ge2$ gives $n\ge f_j(p)+1$ and hence $\nu(A)\ll1+n^2/X^2$, a power saving for $1\le h<2$ on the same range. Radziejewska [R, Theorem 1, p. 2] gives
$$
 f_j(p)+1\gg_h \frac{jX}{Y\log Y}\qquad(2\le j\le X^h).
$$
Her logarithms are binary. At $j=\lceil X\rceil$ her first branch applies for large $p$ and gives a lower bound of order $X^2/(Y\log Y)$. We shall obtain $f_{\lceil X\rceil}(p)\ge\lfloor X^{D_p}\rfloor$.

## 2. One gap and two ways to dilate

Fix $K\ge1$. If $|D|>Kn$, the mean of $r_A$ gives $\nu(A)<n/K$. Suppose then that $|D|\le Kn$. To save a factor $K$ it suffices to put $K^2$ points of $A$ inside a single spacing in the following sense.

Write $|x|_p$ for the least absolute value of an integer representing $x$. For a nonempty $S\subseteq A$, suppose some $\rho\in\mathbb F_p^\times$ satisfies
$$
 |\rho(u-v)|_p<p/|D|\qquad(u,v\in S).
 \tag{2}
$$
Then for some $w\in D$,
$$
 r_A(w)|S|\le |D|. \tag{3}
$$
Indeed, one of the cyclic spacings of $\rho\cdot D$ is at least $p/|D|$. Let $\rho w$ be its left endpoint. As Łuczak and Schoen observed [LS, p. 106, (16)], a gap following a sum follows each of its summands in the dilated set. For $x+y=x'+y'=w$, an intersection $x+u=x'+v$ gives $\rho(x'-x)=\rho(u-v)$. If the short representative is positive then $\rho(x'+y)$ falls in the gap, and if negative then $\rho(x+y')$ does. Thus $x=x'$ and $y=y'$. The translates $x+S$ are disjoint in $D$, proving (3). See also [SS, p. 13 of the preprint]. The integer radius in `KonyBohr.pack` can be taken to be $\lfloor(p-1)/|D|\rfloor$.

In particular, $|S|\ge K^2$ gives $\nu(A)\le n/K$. We write $tB$ for sums of $t$ elements of $B$, repetitions allowed, and $0B=\{0\}$. A dot denotes scalar dilation.

### Simultaneous approximation

Given $j$ residues $g_i$ and a positive integer $Q$ with $Q^j<p$, divide $[0,p)$ into $Q$ equal half-open intervals. Two of the $p$ vectors of least nonnegative representatives of $(ag_i)_{i=1}^j$ occupy the same cell. Subtracting their indices gives $\rho\ne0$ with $|\rho g_i|_p<p/Q$ for all $i$. If $S$ lies in a translate of the box
$$
 \left\{\sum_{i=1}^j u_i g_i: u_i\in\mathbb Z,\ 0\le u_i<B\right\},
$$
then (2) follows whenever $|D|jB<Q$ (see `KonyFull.pack_slice`).

There is a second way to supply the generators. Put $B=S-S$. If for an integer $t\ge1$
$$
 |tB|<2^t,\qquad 3tL<X,\qquad 2t<n, \tag{4}
$$
then (2) holds even with $p/n^2$ in place of $p/|D|$. Choose a maximal family in $B$ with distinct subset sums. Its size $j$ is less than $t$, since $0\in B$ allows padding. If $F$ denotes its subset sums, then $F$ meets $F+b$ for every $b\in B$ by maximality. Thus $B\subseteq F-F$. Apply the grid argument with $Q=n^3$. Each dilated difference has a representative of absolute value at most $2tp/Q<p/n^2$.

### A Fourier coefficient close to its maximum

For $B=S-S$ and $|S|\ge\sqrt n$, the inclusion of a translate of $S$ in $tB$ forces $t>L/(2\log 2)$ in (4). At $L\sim\sqrt X$ this conflicts with $t<X/(3L)$. A different use of $tB$ allows a much longer sum.

*Dilation lemma* (`KonyEnd.Proved.exists_short_dilation`). Let $n\ge2$ be an integer and $S\subseteq\mathbb F_p$ have size $1\le s\le n$. Put $B=S-S$, $t=n^6$ and $R=|tB|$. If
$$
 2R\le p,\qquad \log(2R)\le n, \tag{5}
$$
then some nonzero $\rho$ satisfies $|\rho(u-v)|_p<p/n^2$ for all $u,v\in S$.

This is a consequence of Green and Ruzsa [GR, Lemma 3.3 and the proof of Lemma 4.1, pp. 6–7]. Their moment estimate with $m=t-1$ precedes their covering hypothesis in the deduction of (4.2). We give both steps to explain why even a difference occurring just once is controlled.

*Proof.* Write $U=tB$, $b=|B|$, $\chi_j(x)=\exp(2\pi i jx/p)$ and $F(j)=\sum_{x\in B}\chi_j(x)$. Summing the Fourier expansion of $\mathbf1_U$ over the sums of all tuples in $B^t$ gives
$$
 pb^t=\sum_{j\in\mathbb F_p}F(j)^t\sum_{y\in U}\chi_j(-y).
$$
Choose $\rho\ne0$ maximizing $|F(\rho)|$ off zero. Removing the zero term yields
$$
 pb^t/2\le(p-R)b^t\le(p-1)R|F(\rho)|^t.
$$
Hence $|F(\rho)|\ge b\exp(-\log(2R)/t)$ and
$$
 b-|F(\rho)|\le b\log(2R)/t\le s/n^4,
$$
since $b\le s^2\le ns$.

Fix $u,v\in S$ and put $z=\chi_\rho(u-v)$. In two copies of $F(\rho)$ set aside $u-S$ in the first and $v-S$ in the second. Pairing the terms indexed by the same $x\in S$ gives $(1+z)\chi_\rho(v-x)$. Thus
$$
 2|F(\rho)|\le2(b-s)+s|1+z|,\qquad
 s|1-z|^2\le4s(2-|1+z|)\le8s/n^4.
$$
For $a=|\rho(u-v)|_p$ the chord has length $2\sin(\pi a/p)\ge4a/p$. This forces $a<p/n^2$. $\square$

## 3. Many small translations from entropy

*Entropy bound* [W2] (`KonyBohr.Proved.exists_sum_with_few_representations`). If $1024\le L\le\sqrt X/4$, then
$$
 \nu(A)\le n\exp\left(-\frac{L}{1024\log L}\right).
$$

Put $K=\exp(L/(1024\log L))$ and $t=\lceil4L\rceil$. We prove that in any abelian group, for $L\ge1024$ and $|A+A|\le Kn$, there is an $S\subseteq A$ with
$$
 |S|\ge\sqrt n,\qquad |t(S-S)|\le n^2. \tag{6}
$$
This suffices in $\mathbb F_p$. Indeed $K^2\le\sqrt n$, $n^2<2^t$, $3tL\le15L^2<X$ and $2t\le10L<n$. Apply (4) and (3).

The idea is to find a law $\mu$ of modest entropy which changes little under translation by any element of $S-S$. It is enough that adding an independent summand supported on $A$ should cost very little entropy, provided this summand itself has entropy close to $L$.

### The choice of laws

For independent finitely supported random variables $U,V$ write
$$
 \mathcal D(U,V)=H(U+V)-\tfrac12(H(U)+H(V)),
 \qquad H(U)=-\sum_x \Pr(U=x)\log\Pr(U=x),
$$
with $0\log0=0$. We use the chain rule and the fact that conditioning reduces entropy. Conditioning on each summand in turn gives $\mathcal D\ge0$.

We follow Raghavan’s use of a minimizing pair [Ra, Definition 2.10, p. 8, and Proposition A.10, p. 21]. Vostřák [V1, Proposition 1.1, pp. 3, 8] uses a linear penalty for entropy loss over a prescribed number of additions. Reflecting his second variable gives the functional below up to a constant and the choice of coefficient. Set
$$
 J=\left\lceil4\log L/\log 2\right\rceil,\qquad
 M=2^J,\qquad \lambda=1/(4J),\qquad
 F(U,V)=\mathcal D(U,V)-\lambda(H(U)+H(V)).
$$
Choose independent $Z,W$ minimizing $F$ over laws supported on $A$. Compactness gives a minimum. Testing the uniform laws gives
$$
 \mathcal D(Z,W)+\lambda(2L-H(Z)-H(W))\le\log K. \tag{7}
$$

For arbitrary $U,V$ with all four variables independent we claim that
$$
 F(Z+U,W+V)\le F(U,V). \tag{8}
$$
Indeed, given $P=Z+U$ and $Q=W+V$, the conditional laws of $Z,W$ are still independent and supported on $A$. By minimality, with $\beta=1/2+\lambda$,
$$
 \begin{aligned}
 F(Z,W)&\le H(Z+W\mid P,Q)-\beta(H(Z\mid P)+H(W\mid Q))\\
 &\le H(Z+W\mid P+Q)-\beta(H(Z\mid P)+H(W\mid Q))\\
 &= F(Z,W)+F(U,V)-F(P,Q).
 \end{aligned}
$$
The last equality uses $H(Z\mid P)=H(Z)+H(U)-H(P)$ and the corresponding identities for $W$ and $Z+W$.

Let $Z_j,W_j$ be sums of $j$ copies of $Z,W$, all copies independent. Write
$$
 g_j=H(Z_j)+H(W_j)-H(Z)-H(W),\qquad D_j=\mathcal D(Z_j,W_j).
$$
Adding a fresh pair at each step in (8) gives $D_j\le D_1+\lambda g_j$. To double the length, take an independent copy $U'$ of $U$. Then
$$
 H(U+U')\le H(U+U'+V)\le 2H(U+V)-H(V).
$$
Indeed the entropy gain on adding $U'$ to $U+V$ is $H(U')-H(U'\mid U+U'+V)$. Conditioning also on $U$ bounds this gain by $H(U+V)-H(V)$. Applying the resulting bound $H(U+U')-H(U)\le2\mathcal D(U,V)$ in both orders gives $g_{2j}\le g_j+4D_j$. Thus
$$
 D_1+\lambda g_M\le(1+4\lambda)^JD_1\le eD_1.
$$
Since $J\le8\log L$ and each entropy gain is nonnegative, (7) gives
$$
 L-H(Z)\le4J\log K\le L/32,\qquad
 H(Z_M)-H(Z)\le8J\log K\le L/16. \tag{9}
$$

### From one cheap addition to many translations

As $M\ge L^4$, for some $1\le j<M$ we have
$$
 \delta=H(Z_{j+1})-H(Z_j)\le L/(16(M-1))\le1/(8L^3)\le(16t)^{-2}.
$$
Let $\mu$ be the law of $Z_j$, let $\mu_x$ be its translate by $x$, and put $p_x=\Pr(Z=x)$ and $\rho=\sum_xp_x\mu_x$. Expanding the logarithm gives
$$
 \delta=\sum_{x:p_x>0}p_x\sum_{z:\mu_x(z)>0}\mu_x(z)\log\frac{\mu_x(z)}{\rho(z)}
 \ \ge\ 2\sum_xp_x\|\mu_x-\rho\|_{\rm TV}^2.
$$
For the inequality, group the terms for each $x$ according as $\mu_x(z)>\rho(z)$ or otherwise. If the first group has masses $a,b$ respectively, Jensen’s inequality for $u\log u$ gives the lower bound $a\log(a/b)+(1-a)\log((1-a)/(1-b))$. As a function of $a$ it vanishes with its derivative at $b$ and has second derivative at least four. The bound follows by continuity since $a-b$ is the total variation distance. Equal laws contribute zero.

Take $S$ to consist of the $x$ in the support of $Z$ with $\|\mu_x-\rho\|_{\rm TV}\le1/(16t)$. Then $q=\Pr(Z\in S)\ge1/2$. Splitting according to membership in $S$ gives
$$
 H(Z)\le\log 2+q\log|S|+(1-q)L,
$$
so $\log|S|\ge L-2(L-H(Z)+\log 2)\ge L/2$. Two such translates differ by at most $1/(8t)$ in total variation. By translation invariance and the triangle inequality, $\|\mu_b-\mu\|_{\rm TV}\le1/8$ for every $b\in t(S-S)$.

Now $T=\{z:\mu(z)\ge n^{-3/2}\}$ has size at most $n^{3/2}$, while $(3L/2)\mu(T^c)\le H(\mu)\le17L/16$ by (9). Hence $\mu(T)\ge7/24$ and $\mu_b(T)\ge1/6$ for every such $b$. Counting the translates on $T$ gives
$$
 \tfrac16|t(S-S)|\le\sum_{z\in T}\sum_{b\in t(S-S)}\mu(z-b)\le |T|.
$$
This proves (6), since $6n^{3/2}\le n^2$. $\square$

### Two deductions from Vostřák’s preprints

The following comparisons are arguments on paper, conditional on the statements of [V1, V2]. Assume the small doubling inequality of §2 and lift $A$ to its least nonnegative representatives $A^*\subset[0,p)$. Each modular sum has at most two lifts, so $|A^*+A^*|\le2Kn$. Reduction preserves the size of any subset of $A^*$ and can only decrease the size of its iterated difference set.

First take the value of $K$ used in (6) and put $\kappa=\log_2(2K)$, $k=1+\kappa$. Apply [V1, Lemma 3.1, p. 10] at scale $t$, with
$$
 N=\left\lceil 2^{23}(kt)^2\log_2^2(2kt)\right\rceil,\qquad
 \Delta=\tfrac{11}{5}\kappa\log_2(2N)+4\kappa.
$$
The lemma gives a subset $S^*\subseteq A^*$ with
$$
 |S^*|>n\,2^{-1-5k-80\kappa\log_2 N},\qquad
 |t(S^*-S^*)|<6n\,2^\Delta.
$$
For the second inequality choose the auxiliary prime $P$ larger than both $2t\,\mathrm{diam}(A^*)+1$ and $6n\,2^\Delta$. The lemma places the differences modulo $P$ in a Bohr set of radius $1/(6t)$, meaning that $\|\gamma x/P\|\le1/(6t)$ at each of its frequencies $\gamma$, with distance measured to the nearest integer. Their $t$-fold sums lie in the Bohr set of radius $1/6$, whose size the lemma bounds. Reduction modulo $P$ is injective on these integer sums by the choice of $P$. Since $\log_2 N\sim4\log_2 L$, the loss in $\log|S^*|$ from $L$ is at most $(320/(1024\log 2)+o(1))L<L/2$, and $\Delta\log 2=(44/(5\cdot1024\log 2)+o(1))L$. This gives (6) for large $n$.

A stronger conclusion follows from [V2, Theorem 1.1(a), p. 2]. Replace $K$ by $K_*=\exp(L/(8\log L))$ and suppose $|A+A|\le K_*n$. Put $k=\log(|A^*+A^*|/n)\le\log(2K_*)$. The stated theorem covers $A^*$ by $m$ translates of $\Phi(E\cap\mathbb Z^r)$, where $E$ is a centred ellipsoid, $\Phi:\mathbb Z^r\to\mathbb Z$ is a homomorphism and
$$
 |E\cap\mathbb Z^r|\le n,\qquad r<5.842k,\qquad
 \log m\le1.542k\log(2+k)+O(k).
$$
One translate contains a subset $S^*$ of $A^*$ with $\log|S^*|\ge(1-1.542/8-o(1))L>L/2$. Its $t$-fold differences come from lattice points of $2tE$. The lattice count in §5 below gives
$$
 \log|t(S^*-S^*)|\le L+r\log(4t)
 \le (1+5.842/8+o(1))L<2L.
$$
Thus §2 gives $\nu(A)\le n\exp(-cL/\log L)$ with $c=1/8$ for sufficiently large $n\le\exp(\sqrt{\log p}/4)$. The implicit constant in the estimate for $\log m$ matters here [V2, Remark 1.2, p. 2]. The deduction does not give the threshold $e^{1024}$.

## 4. A slice of a covering progression

*Full range bound* [W3] (`KonyFull.Proved.exists_sum_with_few_representations`). For $n_0\le n<\sqrt p$ one has
$$
 \nu(A)\le n\exp(-10^{-70}\Psi(L,X)),\qquad
 n_0=\lceil\exp(10^{280})\rceil.
$$

When $n\asymp\sqrt p$ and $Q=\lceil n^{3/2}\rceil$, one has $Q<p<Q^2$ for large $p$. Thus the grid argument can accommodate only one generator. Even a progression of small rank may have too many generators. We show how to discard directions while keeping enough points for (3).

### The slice lemma

Suppose $M$ translates of a proper box
$$
 P=\left\{\sum_{i=1}^r u_i g_i:u_i\in\mathbb Z,\ 0\le u_i<a_i\right\}
$$
cover $A$, where $r\ge1$ and the $a_i$ are positive integers. Properness means that the displayed sums are distinct. Assume that $v=|P|=\prod_i a_i\le n$. The cover gives $n\le Mv$.

Take a positive integer $s$ and put
$$
 B=2Ms,\qquad d=\left\lceil\frac{2r\log B}{L}\right\rceil.
$$
If $B^4\le n$, some translate of
$$
 \left\{\sum_{i\in I}u_i g_i: u_i\in\mathbb Z,\ 0\le u_i<B\right\},\qquad |I|\le d,
 \tag{10}
$$
contains at least $s$ points of $A$, where $I\subseteq\{1,\ldots,r\}$. The resulting bound on the support of the differences is formalized in `KonyFull.slice`.

*Proof.* It suffices to cover $A$ by at most $n/s$ such translates. Even if they overlap, the sizes of their intersections with $A$ sum to at least $n$.

If some $a_i\ge B$, hold the other coordinates fixed and divide the $i$th interval into consecutive blocks of length $B$, allowing a shorter last block. Over all $M$ translates the number of blocks is
$$
 M\frac{v}{a_i}\left\lceil\frac{a_i}{B}\right\rceil
 \le\frac{2Mv}{B}\le\frac ns.
$$
Each block lies in a translate of (10) with just one generator.

Otherwise every side is shorter than $B$. Let $I$ index the $d$ longest sides, which we can do since $4\log B\le L$ gives $1\le d\le r$. Write $V=\prod_{i\in I}a_i$. The mean of the logarithms of the chosen sides is at least the mean over all sides. Hence
$$
 \log V\ge\frac dr\log v
 \ge\frac{2\log B}{L}(L-\log M)
 \ge\tfrac32\log B,
$$
where $\log M\le\log B\le L/4$. In particular $V\ge B$. Fixing all coordinates outside $I$ gives $Mv/V\le n/(2s)$ slices, each contained in a translate of (10). $\square$

### Grenfell’s rank bound

Write $k=\log K$ and $\kappa=\log_2 K$. For any nonempty finite set $A$ in an abelian group with $|A+A|\le K|A|$ and $K\ge2$, Grenfell [G1, Theorem 1, p. 1] gives a cover by $M$ translates of a proper coset box $P$ with
$$
 |P|\le n,\qquad r=O(k),\qquad \log M=O(k\log(2+k)).
$$
Indeed, take $\varepsilon=m=1$ and $h=\lfloor\kappa\rfloor$ there. The rank is at most $\lfloor\kappa+1\rfloor+h$ and $(2+\kappa)/(1+h)\le3$.

For explicit constants we use the separate estimate in [G1, p. 12, “Arbitrary finite sets”] with $m=1$. Put $b=\lfloor10^{32}\kappa\rfloor$. This gives a cover satisfying
$$
 |P|\le n,\qquad r\le b,\qquad
 M\le 3^b\exp\bigl(10^{67}\kappa\log(2+\kappa)\bigr).                    \tag{11}
$$
Here the coset box consists of the sums
$$
 y+\sum_{i=1}^r z_i g_i,\qquad
 y\in H,\quad z_i\in\mathbb Z,\quad |z_i|\le\ell_i,
$$
with unique parameters, where $H$ is a finite subgroup and the $\ell_i$ are positive integers. In our case $H\subseteq P$ and $|P|\le n<p$, so primality forces $H=\{0\}$. Moving the lower endpoints to zero changes only the translates and gives the preceding box with $a_i=2\ell_i+1$.

### Choosing the scale

Set $s=\lceil K^2\rceil$. The number of translates determines the length $B=2Ms$ required to find $s$ points. We need $\log B$ small compared with $L$, whereas the number of directions satisfies $dL\le L+2r\log B$ and we need $r\log B$ small compared with $X$. By (11) these two costs have orders at most $k\log(2+k)$ and $k^2\log(2+k)$. This accounts for the minimum in $\Psi$.

Take $C=10^{68}$ and, for $L\ge10^{280}$, choose
$$
 k=\frac1{100C}\min\left\{\frac L{\log L},\sqrt{\frac X{\log X}}\right\},
 \qquad K=e^k.
$$
Since $X>2L$ and $\log u\le\sqrt u$ for $u\ge1$, both entries of the minimum are at least $L^{1/4}$. Thus $k\ge1$ and $K\ge2$. Also $k+2\le L$.

By §2 we may suppose $|D|\le Kn$. Apply (11). Since $\kappa\le2k$, $\log(2+\kappa)\le2\log(2+k)$ and $s\le2e^{2k}$, we have $r\le Ck$ and
$$
 \log B\le\log4+2k+b\log3+10^{67}\kappa\log(2+\kappa)
 \le Ck\log(2+k).
$$
Our two bounds on $k$ give
$$
 \log B\le Ck\log L\le L/100,\qquad
 r\log B\le C^2k^2\log X\le X/10^4.                                    \tag{12}
$$
In particular $B^4\le n$. Rank zero would give $|P|=1$ and $n\le M\le B<n$. The slice lemma therefore supplies $S$ of size at least $s$ in a translate of (10).

It remains to check the grid inequalities in §2 with $Q=\lceil n^{3/2}\rceil$. Since $d\le r\le Ck\le L/100$ and $K\le B$,
$$
 \log(dBK)\le d+2\log B\le3L/100<L/2,
$$
so $|D|dB\le nKdB<Q$. For the other inequality use $\log Q\le\tfrac32L+\log2\le\tfrac74L$. Including the rounding in $d$, we obtain
$$
 d\log Q\le\tfrac74 L+\tfrac72 r\log B
 \le\tfrac74 L+\tfrac7{20000}X<X,
$$
since $L<X/2$. Thus $Q^d<p$. In fact $d\le\lceil X/(5000L)\rceil$ by (12), so one direction suffices whenever $X\le5000L$. By (3),
$$
 \nu(A)\le\frac{|D|}{|S|}\le\frac{Kn}{\lceil K^2\rceil}\le ne^{-k}.
$$
$\square$

There is also a conditional deduction on paper from Vostřák [V1, Corollary 1.5, p. 5]. Use the lift $A^*$ of §3. With doubling parameter $2K$ and $m=1$, the stated corollary gives a cover of $A^*$ by $M$ translates of a proper integer box of size at most $n$, with $r=O(k)$ and $\log M=O(k\log(2+k))$.

Apply the slice lemma in the integers. Its proof uses only properness and counting. Reduction modulo $p$ may destroy properness of the box, but it preserves the containment (10) and is injective on the selected points of $A^*$. This is all that §2 requires. Thus the cited corollary would give the full range estimate with unspecified absolute constants. It suffices to take $C$ large enough in §4 and $L\ge(100C)^4$.

## 5. One convex translate at a fixed price

A cover by few translates may be useful even if the set being translated is much larger than $A$. Choose the translate with the most points of $A$. Its shift disappears on taking differences, and the size of the set enters the estimate for a long sum just once. We use this observation twice, with different choices of length.

Suppose $|A+A|\le Kn$, $K\ge1$, and write $d=\log(3K)$. Grenfell [G2, Theorem 4, p. 3, and §7, p. 16] gives the following bounds for $d\ge10^{20}$. At any price $1\le q\le\log(2d)$, denoted by $p$ in [G2], there is a cover
$$
 A\subseteq T+P,\qquad P=H+\phi(B\cap\mathbb Z^r)
$$
where $H$ is a finite subgroup, $\phi$ a homomorphism from $\mathbb Z^r$ and $B\subseteq\mathbb R^r$ a convex body symmetric about the origin. The parameters satisfy
$$
 r\le10^7d,\qquad \log|T|\le10^7dq,\qquad
 \log(|P|/n)\le10^7dq(2d)^{1/(8q)}. \tag{13}
$$
Keeping $q$ fixed makes the bound for $\log|T|$ linear in $d$. Increasing $q$ reduces the exponent in the last factor.

Choose $z\in T$ maximizing $|A\cap(z+P)|$ and put $S=A\cap(z+P)$. Then
$$
 |S|\ge n/|T|,\qquad |t(S-S)|\le(4t)^r|P|\quad(t\ge1). \tag{14}
$$
The first inequality follows by summing intersections. The second is Grenfell’s Lemma 3 [G2, p. 2] with one translate and $t$ coefficients of each sign. Indeed, $t(S-S)\subseteq H+\phi(2tB\cap\mathbb Z^r)$, where $2tB$ denotes real dilation. In each occupied class modulo $4t\mathbb Z^r$ fix one point $v_0$ of $2tB$. For any other point $v$ of that class in $2tB$,
$$
 \frac{v-v_0}{4t}=\frac12\left(\frac{v}{2t}+\frac{-v_0}{2t}\right)
 \in B\cap\mathbb Z^r.
$$
Modulo $H$, the class therefore contributes at most as many cosets as $P$ does. This counts at most $|P|$ elements per class, even without injectivity.

### A power saving by simultaneous approximation

For $0<\alpha<1/2$ and $L\le X^\alpha$, [W4] gives
$$
 \nu(A)\le C_\alpha n^{1-\varepsilon_\alpha}.
$$
The explicit assertion for every prime is `KonyPow.power_saving_at_price`. The existence assertion for sufficiently large primes is `KonyPow.Proved.exists_sum_with_power_saving`.

Take
$$
 q=\frac1{1-2\alpha},\qquad \eta=\frac1{8q},\qquad
 \varepsilon_\alpha=\frac1{4\cdot10^7q},\qquad K=n^{\varepsilon_\alpha}.
$$
If $K\le C_\alpha=\exp(10^{20}+e^{10q})$, use $\nu(A)\le n$. Otherwise, after averaging, we may suppose $|D|\le Kn$ and
$$
 10^{20}+e^{10q}<\varepsilon_\alpha L\le d\le2\varepsilon_\alpha L.
$$
Thus $\log L>10q$ and $1<q<\log(2d)$. Since $10^7dq\le L/2$ and $2d\le L$, (13) and (14) give
$$
 |S|\ge\sqrt n\ge K^2,\qquad r\le4\eta L,\qquad
 \log|P|\le L+\tfrac12 L^{1+\eta}.
$$
Put $U=L^{1+\eta}$ and $t=\lceil64U\rceil$, so $64U\le t\le65U$ and $L\le U\le L^2$. Since $4t\le260L^2$ and $\eta\log L\le L^\eta$,
$$
 r\log(4t)\le4\eta L(9+2\log L)\le\tfrac92 L+8U\le\tfrac{25}2U.
$$
Together with $\log(t+1)\le11U$, (14) gives the slightly stronger count
$$
 \log\big((t+1)|t(S-S)|\big)\le25U<32U\le t\log 2.
$$
For the grid we have
$$
 \delta=1-\alpha(2+\eta)=(1-\alpha/8)/q>15/(16q).
$$
As $X\ge L$ and $\log L>10q$, we get $\delta\log X>150/16>\log195$. Hence $3tL\le195L^{2+\eta}\le195X^{1-\delta}<X$. Also $2t\le130L^2<L^3/6\le n$. Thus (4) gives the required dilation, and (3) gives $\nu(A)\le n/K$. $\square$

### The square root range by Fourier inversion

For every $c>0$ and every prime $p$, [W5] (`KonyEnd.Proved.exists_sum_with_power_saving`) gives
$$
 L\le c\sqrt X\quad\Longrightarrow\quad
 \nu(A)\le\exp(10^{20})\,n^{1-\theta_c},
 \qquad \theta_c=\frac1{10^9(1+c^2)}.
$$
Here we choose the smallest price $q=1$. We can allow the resulting larger progression because the Fourier argument only asks that $n^6(S-S)$ occupy at most half the group and satisfy the logarithmic bound in (5).

Put $b=25(1+c^2)$, $k=\theta_c L=L/(4\cdot10^7b)$ and $K=e^k$. For $k\le10^{20}$ use $\nu(A)\le n$. Otherwise we may assume $|D|\le Kn$ and have $k\le d\le2k$, whence
$$
 10^7d\le L/(2b),\qquad 10^7d+2k\le L,\qquad 2b\le L.
$$
In particular $|S|\ge n\exp(-10^7d)\ge K^2$. With $t=n^6$ and $R=|t(S-S)|$, use $\log(4t)\le7L$ and $(2d)^{1/8}\le2d\le L$ in (13) and (14) to obtain
$$
 \begin{aligned}
 \log(2R)&\le\log 2+L+10^7d(2d)^{1/8}+r\log(4t)\\
 &\le2L+8L\cdot10^7d
 \le2L+4L^2/b\le5L^2/b.
 \end{aligned}
$$
This is at most $X$ since $L^2\le c^2X$, and at most $L^2/5\le n$. Now (5) and (3) give $\nu(A)\le n/K$. $\square$

For fixed $c$ the bound for $\log|P|$ is $O_c(L^{9/8})$. The quadratic term comes from $r\log(4t)=r(6L+\log4)$. Even an estimate $\log|P|=O_c(L)$ would leave this term unchanged. In §8 we ask whether the repeated sum itself can be large for every choice of $S$.

## 6. The sparse range and coincidences of pair sums

*Sparse bound* [W1] (`Konyagin.Proved.exists_sum_with_few_representations`, with the explicit range in `Konyagin.few_explicit`). If $Y\ge2$, $2\le d\le D_p$ is an integer and $n\le X^d$, then
$$
 \nu(A)\le B_d=\binom{2d}{d}.
$$

For fixed $d$ this follows from the coincidence law [W0, Theorem 1 and (2)]. Indeed, if $\nu(A)>B_d$ then every attained sum has at least $k=B_d/2+1$ unordered representations. The first $h\ge1$ with $B_h/2\ge k$ is $H=d+1$. The law gives $n\ge a_d X^H/Y^{2H}$ for sufficiently large $p$ depending on $d$. This alone implies $f_{\lceil X\rceil}(p)/X^m\to\infty$ for each fixed $m$, by taking $d>m$.

The issue is uniformity. We give the finite argument, keeping the dependence on $d$ throughout. Each reduction uses the hypothesis about *every* attained sum. We group letters under representatives and use the multiplicity of sums to express many differences of representatives in terms of a few generators. Merging the corresponding representatives eventually gives a description of the whole group. Counting the possible coefficient vectors then bounds $p$.

### Tables of representations

Suppose $\nu(A)>B_d$, and retain $k,H$ as above. We have $n\ge4$ since $k\ge4$ and a first summand determines the second. Let $[a]E$ denote all sums of at most $a$ terms from $E\cup(-E)$, including the empty sum.

We will group elements of $A$ under representatives $R\subseteq A$, with errors in a set $E$. Put $m=|R|$. A *table* has rows indexed by $R^2$ and $k$ columns. The entries in each row are pairs in $R^2$, distinct as multisets. In each column the output determines the input up to order, and the input and output sums differ by an element of $[n^3]E$. Initially $R=A$ and $E=\{0\}$. One can cycle the unordered pairs at each sum and use the first $k$ shifts as columns, ordering each output arbitrarily.

To recover a table after identifying letters we use the following argument from [W0, §§2–4]. At each stage let $\pi:A\to R$ fix $R$ pointwise and set $E=\{a-\pi(a):a\in A\}$. We first show that either $[n^3]E$ is the whole group or there is a table.

Join totals in $A+A$ whose difference belongs to $[4]E$. In a connected component $C$ take as columns the set
$$
 V=\left\{\sum_{r\in R}(a_r-r):\pi(a_r)=r\right\}.
$$
If a cell of $C\times V$ has a unique sum in this rectangle, fix its row $t$ and a selector $(a_r)$ giving its column. Every summand $a$ of every representation of $t$ equals $a_{\pi(a)}$. Otherwise replace it by $a_{\pi(a)}$ and change that selector to $a$. The row stays in $C$ and the changes cancel. Thus projection preserves all $k$ distinct pairs at $t$, and their projected sums lie in $C$. If this happens in every component, cycle all representative multisets in each component as before. A simple path costs at most $4n^2\le n^3$ signed errors, giving the table.

In a component where this fails, choose a nonempty subrectangle $U\times V'$ with no unique sum and as few rows as possible. For $t\in U+jV'$ write $U_t=U\cap(t-jV')$, with $0V'=\{0\}$. If a row is missing from $U_t$, then $|U_t|\ge j+1$. Indeed this holds for $j=0$. For $j>0$ let $V_t$ consist of the columns occurring in expressions for $t$. By minimality $U_t\times V_t$ has a uniquely represented cell $(a,v)$. Its two entries cannot occur together in an expression for $t$, since an alternative in $U\times V'$ would then lie in $U_t\times V_t$. Hence $U\cap(t-v-(j-1)V')$ still misses the old row and also misses $a$. Induction gives at least $j$ rows besides $a$.

Take $j=n^2\ge|U|$. Now every row occurs at every total, so all row translates of $jV'$ coincide. There are at least two rows, since a single row would give only unique sums. Thus $jV'$ is invariant under a nonzero row difference. Primality gives $jV'=\mathbb Z/p\mathbb Z$, and $jV'\subseteq[n^3]E$.

### Selecting equal blocks

Here is the reason for the central binomial coefficient. Suppose $d=2$ and the two outputs in each column are labelled by complementary pairs of four positions. There are just three ways to divide the positions,
$$
 12\mid34,\qquad 13\mid24,\qquad 14\mid23.
$$
For example, with source letters $0,1,3,7$ and labels given by addition, the resulting pairs are $(1,10),(3,8),(7,4)$, all of sum $11$. A fourth distinct unordered output would force some block to carry two different labels. We will arrange just such a disagreement and cancel the letters on that block.

For this argument put
$$
 J=16H4^d,\quad T=(J+1)H+d+1,\quad
 K=100(2^T+k+T+10),\quad u=10K4^T,\quad
 i=J4^Tu,\quad s=(i+2)^{i+1}.
$$
Call $x$ *linked* to $z\ne x$ at length $r$ if there are random words $U,V\in R^r$ with
$$
 x-z-\sum U+\sum V\in[n^i]E
$$
such that in either word separately any prescription on $a$ positions has probability at most $(P/m)^a$, where $P=\lceil s^6m^{1/H}\rceil$.

*Finite selection lemma* (`Konyagin.quantitative_dense_links`). If a table exists and $m\ge s$, then for some $r\le i$ at least $m/s^6$ letters are linked to another letter at length $r$.

*Proof.* Suppose otherwise. The essential choice is to fix the block in one experiment before taking two independent copies. This guarantees two blocks of equal size. We give a finite version of the selection in [W0, §§5–6]. An experiment starts with $q$ independent uniform letters $Q_1,\ldots,Q_q$ of $R$ and produces a root $x$ and a word $N_x$ of length $q-1$ such that
$$
 x+\sum N_x-\sum_{j=1}^q Q_j\in[qn^3]E.
$$
At first $q=1$ and the root is the source. To double an experiment apply a fixed column to two independent roots. Choose one output as the new root and append the other to the two old words. The complete output has at most $4^{q-1}$ preimages at length $q$, by induction using recovery up to order.

A record is a choice of the source letters. At a record $\omega$ write $v(W)=\Pr(W=W(\omega))$ for the mass of the observed value under the full uniform source law. Write $Q_S$ for the sources in positions $S$. For an observation of $a$ letters use the score
$$
 g_W(S)=\log v(W,Q_S)+aM+|S|(M-b),\qquad
 M=\log m,\quad b=M/H.
$$
Thus $g_x(S)=\log(m\Pr(x\mid Q_S))-b|S|$ at the observed values. Specifying a position costs $b$, and $g_x(S)\le M-b|S|$.

At depth $h$ put $q=2^h$, $w=K4^h$, $\epsilon=(2^h-1)u$, $\delta=M/J$ and $t_l=4^{d-l}\delta$. We keep a fixed block $I$ of size $l\le d$, an integer $j\ge0$ and an event of probability at least $e^{-w}$ on which
$$
 g_x(S)\le f+t_l,\qquad g_x(S)\le g_x(I)+\epsilon
 \quad\text{for all }S,\qquad f=(j-1)\delta.                 \tag{15}
$$
Initially take the sole position, $j=J+1$ and the whole space. We decrease $jH+l$ at every doubling by lowering the score level $j$ or, at the same level, shortening the block. The choice $H=d+1$ lets us reset the block size whenever the level drops. Its initial value is less than $T$, so we only need $h<T$. In particular
$$
 \epsilon'=2\epsilon+u\le4^Tu\le\min(\delta,\log s),
 \qquad 2q\log4\le u,\qquad 4q+3\le i.
$$

Take two independent copies of the selected event. Their blocks have the same size by construction. Let $B$ be their union, $Z$ the two roots and $F=g_Z$. Multiplication of probabilities gives
$$
 F(S)\le2(f+t_l),\qquad F(S)\le F(B)+2\epsilon.
$$
Apply all columns to $Z$. Write $x,y$ for the two output slots in any one column. Outside exceptions counted below we have
$$
\begin{aligned}
 g_x(\varnothing)&\ge-u,\\
 g_x(S)+F(B)&\le g_x(S\cap B)+F(S\cup B)+u,\\
 g_x(S)+g_y(V)+b|S\cap V|&\le F(S\cup V)+2u,\\
 F(S)+g_y(V)&\le F(S\cup V)+2u\quad(S\cap V=\varnothing).
\end{aligned}                                                   \tag{16}
$$

Here and below the estimates follow by counting cells. If $U,V$ each determine $C$ and together determine $W$, then
$$
 \mathbb E\frac{v(U)v(V)}{v(C)v(W)}\le1.
$$
Indeed replace $W$ by $(U,V)$ to increase the ratio. In each $C$-fibre the nonempty cells contribute the products of their row and column masses divided by the fibre mass. Including empty cells in this sum gives exactly the fibre mass. Also $\mathbb E[v(U)/v(W)]\le a$ if $U$ leaves at most $a$ possibilities for $W$, by splitting each $U$-fibre accordingly.

Apply Markov’s inequality at $e^u$. The first line of (16) uses the $m$ possible values of $x$, and likewise $v(Z)\ge e^{-u}/m^2$ off an exception. For the second line use $(x,Q_S),(Z,Q_B)$ with common observation $(x,Q_{S\cap B})$. For the third use $(x,Q_S),(y,Q_V)$ with common $Q_{S\cap V}$, then recover $Z$ from $(x,y)$ up to at most four choices. For the last use $(Z,Q_S),(y,Q_V)$ with common $y$ and $v(y)\le4^{2q}/m\le e^u/m$ by the preimage bound. Each test costs at most $5e^{-u}$ in probability.

If some slot has maximum score below $f$, lower $j$ by one. The first line of (16) ensures $j>0$. Use a maximizing block if it has size at most $d$. A larger one has score at most zero, so in that case the empty block is within $u$ of the maximum. In either case (15) holds with error $\epsilon'$ since $t_{l'}\ge\delta$ for the new size $l'$.

Otherwise choose for each slot a maximizing $S_x$ among subsets of $B$. The second line of (16) places it within $\epsilon'$ of the unrestricted maximum. Each maximum is at most $f+2t_l+2u$ by the third line applied to unrestricted maximizers, since the companion scores at least $f$ there. If $|S_x|<l$, keep $j$ and use this smaller block, as $t_{|S_x|}\ge4t_l\ge2t_l+2u$.

In the remaining case put $\lambda=2t_l+2u+2\epsilon'\le b/2$, using $t_l\le b/16$. The third line of (16) gives $b|S_x\cap S_y|\le\lambda$. The blocks are disjoint, hence partition $B$ into two parts of size $l$. The last line gives
$$
 F(S_x)-g_x(S_x)\le\lambda.
$$
If equal blocks carried equal letters, there would be at most $\binom{2l}{l}/2$ unordered outputs for $l>0$, and just one for $l=0$. Both are less than $k$. Thus two slots $x,z$ disagree on a common block $S$.

### Cancelling the block

Fix the two slots and $S$. Write $Q=Q_S$, let $W$ be the remaining sources and put $R_0=e^b$. At the records just found we have, for all subwords of the indicated lengths $a,c$,
$$
 \frac{v(x,Q,W_a)}{v(x,Q)}\le s(R_0/m)^a,\qquad
 \frac{v(x,(N_x)_c)}{v(x)}\le s m^{-c},\qquad
 \frac{v(x,z,Q)v(x)}{v(x,z)v(x,Q)}\le sR_0,                    \tag{17}
$$
and likewise for $z$. The first follows by adding the prescribed positions to $S$ in the score, the second by the preimage bound and $2u\le\log s$. For the third apply the cell estimate once more to $(x,z,Q),Z$ with common $(x,z)$. Since $v(x)\le e^u/m$ and $v(Z)\ge e^{-u}/m^2$, the ratio is at most
$\exp(3u+F(S)-g_x(S))\le e^b$ outside this further exception.

Let $\mathcal G$ be the event defined by (17) in both directions. Keep those records in $\mathcal G$ for which $\mathcal G$ occupies at least $1/s$ of each of the $(x,Q)$ and $(z,Q)$ fibres. Call this subset $\mathcal T$. In $\mathcal T$ keep only records whose $(x,z)$ fibre has at least a fraction $1/s$ in $\mathcal T$. Each of the three tests discards at most $1/s$ of the full space, by summing over fibres.

Fix surviving values $x\ne z$. Draw a base record uniformly from $\mathcal T$ with these endpoints. Given its $Q$, draw independently a record $a'$ from $\mathcal G$ with $(x,Q)$ fixed and a record $b'$ from $\mathcal G$ with $(z,Q)$ fixed, both uniformly. Subtraction cancels $Q$ and gives
$$
 x-z=\sum W(a')+\sum N_z(b')-\sum W(b')-\sum N_x(a')+e,
 \qquad e\in[4qn^3]E.
$$
Both words have length $4q-|S|-1\le i$ and $4qn^3\le n^i$.

Given the base record, a prescription on $a$ positions of $W(a')$ costs at most $s^2(R_0/m)^a$ by (17). For the other part we average over the base record. A particular $b'$ with its value of $Q$ has probability at most
$$
 \frac{s^2v(x,z,Q)}{v(x,z)v(z,Q)|\Omega|}
 \le \frac{s^3 R_0}{v(z)|\Omega|},
$$
where $\Omega$ is the doubled source space. The two factors of $s$ account for the restricted base and sampling fibres. At most $s m^{-c}v(z)|\Omega|$ records in $\mathcal G$ with endpoint $z$ satisfy a given prescription on $c$ positions of $N_z$. For $c\ge1$ the cost is therefore at most $s^4(R_0/m)^c$. For $c=0$ use probability one. Conditional independence and the uniform first bound give at most $(P/m)^{a+c}$ for a nonempty prescription. Interchanging the slots treats the other word.

This is a link of fixed length. By assumption fewer than $m/s^6$ first endpoints have one at that length, each of mass at most $e^u/m$. Thus for each choice of slots and block the disagreement, including the fibre losses, costs at most $4/s$.

### The loss at a doubling

Write $N=2^{2q}$. Counting the slot pairs and source subsets in (16), (17) and the fibre tests gives total exceptional probability at most
$$
 (2k)^2(10N^2+4N)e^{-u}\le e^{K-u}.
$$
There are at most $2k(T+1)N\le e^K$ choices of a new slot, level and block. Both estimates use $q\le2^T$. The doubled event has probability at least $e^{-2w}$, and $u\ge4w$ gives
$$
 e^{K-u}+e^{K-4w}\le2e^{-3w}<e^{-2w}.
$$
Consequently one fixed choice gives a smaller cost on an event of probability at least $e^{-4w}$, as required at the next depth. The nonnegative integer $jH+l$ cannot keep decreasing. This proves the lemma. $\square$

### How many differences are needed?

Put $L_*=\log(2n)$. Given a table, take all linked differences $F$ at the common length $r$ of the lemma. For $m<s$ use $F=R-R$ instead, since a table requires $m\ge2$. In both cases at least $m/s^6$ letters have a distinct partner. We claim there is a set $B$ of at most $s^{10}m^{1/H}L_*$ differences such that every member of $F$ is a signed subset sum of $B$ up to $[2n^{i+2}]E$. For $m<s$ take $B=F$. Otherwise take $B\subseteq F$ maximal with distinct subsets having sums separated by more than this error, meaning their difference lies outside $[2n^{i+2}]E$. Maximality gives the expression by adjoining one difference.

To bound $|B|$, form $r$ lists of $P$ independent uniform letters each. For each colour $z\in B$, draw the two words of its link. Replace a uniform position in each list by the corresponding letter of the first word, or by that of the second, using the same positions and background. Join the two resulting array sums by an edge of colour $z$. Their difference is $z$ up to $[n^i]E$.

For either modified array the density relative to the uniform law has second moment at most $2^r$. Indeed, multiply the densities for two independent insertions of the same kind and average over the background. If their positions coincide on exactly $a$ specified lists, the product integrates to $m^a$ on agreement there and zero otherwise. The positions cost at most $P^{-a}$ and agreement costs at most $(P/m)^a$. Sum over the $2^r$ choices of lists. Hence any set meeting every edge of one colour has uniform array-sum probability at least $\rho=1/(4\cdot2^r)$, by Cauchy–Schwarz since one endpoint hits it with probability at least $1/2$.

With $b'$ colours available, repeatedly delete vertices incident to at most $\rho b'/2$ remaining colours. Charge their probability to each such colour. If all vertices disappear the charged vertices cover each colour, costing at least $\rho b'$ in total, a contradiction. In the remaining graph we can walk more than $\rho b'/2$ steps without repeating a colour.

Assume $B\ne\varnothing$. Assign one of the four symbols $00,01,10,11$ to each member of $B$. Apply the preceding argument to the colours in a largest class, settling ties and choosing walks by a fixed rule. Orient the walk so at least $\rho|B|/16$ colours occur positively in the signed sum giving its displacement up to $[|B|n^i]E$. Record the two endpoint arrays, the class symbol and the following modified assignment. Overwrite negative colours by $00$ and positive ones by $10$ or $11$, with one free bit each.

These records determine the walk’s signs. In two accounts giving the same record no colour can have opposite signs. Moving negative terms across the equality of displacements therefore gives two subset sums differing by at most $2|B|n^i\le2n^{i+2}$ signed errors. Separation makes their subsets identical, so both sign sets agree. Restoring the class symbol recovers the assignment. Thus
$$
 4^{|B|}2^{\rho|B|/16}\le4^{|B|}\cdot4m^{2rP}.
$$
This proves the claim since $r\le i$, $P\le2s^6m^{1/H}$ and $2^i,i\le s$.

### Iteration and inversion

We now complete the reduction of [W0, §§2–4]. The corresponding iteration in Lean is `Konyagin.obstruction_of_links`. Draw edges between partners. In each nontrivial component keep the smaller colour class of a spanning tree and send every other vertex to a neighbour in that class. Keep isolated vertices. Composing with $\pi$ reduces $m$ by a factor at most $\theta=1-1/(2s^6)$. Each new offset is a signed subset sum of the current $B$ plus at most $n^{i+3}$ old signed offsets.

Starting with zero offsets, we must reach $[n^3]E=\mathbb Z/p\mathbb Z$ after some $a\le2s^6L$ reductions, since $1\le n\theta^a\le n\exp(-a/(2s^6))$ after $a$ reductions. The total number of generators collected is at most
$$
 s^{10}n^{1/H}L_*/(1-\theta^{1/H})\le 2Hs^{16} n^{1/H}L_*,
$$
using $1-\theta\le H(1-\theta^{1/H})$. Expanding offsets backwards, each coefficient in the final ball has absolute value at most $n^{3+a(i+3)}$ if each stage keeps its own generators. Counting coefficient choices gives
$$
 X\le 2Hs^{16} n^{1/H}L_*\log(2n^{3+a(i+3)}+1)
 \le s^{40}n^{1/H}L_*^3,                                      \tag{18}
$$
since $H\le i\le s$ and $s\ge1000$.

If $n\le X^d$, then $L_*\le HY$. Taking logarithms in (18) and using $H-d=1$ gives
$$
 Y\le H\big(40(i+2)^2+3\log H+3\log Y\big).
$$
This is impossible if $\sqrt Y\ge100(i+2)^3$, since $\log Y\le2\sqrt Y$ and $H\le i+2$. Indeed the definitions give $k\le4^d$, $T\le e^{40d}$ and $i+2\le e^{40T}$. Hence in the stated range
$$
 2\log100+6\log(i+2)\le440e^{40d}\le e^{1000d}\le\log Y.
$$
Exponentiating gives $\sqrt Y\ge100(i+2)^3$, the desired contradiction. $\square$

### Two consequences

For sufficiently large $p$ we have $D_p\ge2$ and $B_{D_p}+1\le4^{D_p}+1\le(\log Y)^{(\log 4)/1000}+1=o(X)$. Thus
$$
 f_{B_d+1}(p)\ge\lfloor X^d\rfloor\quad(2\le d\le D_p),\qquad
 f_{\lceil X\rceil}(p)\ge\lfloor X^{D_p}\rfloor.
$$
The universal assertion $\nu(A)<\lceil X\rceil$ for $n\le X^{D_p}$ is `KonyCor.Proved.exists_sum_below_log_ceiling`. The ratio of this last lower bound for $f$ to the explicit lower bound in [R] tends to infinity.

In the same range, choose $d=\max(2,\lceil L/Y\rceil)$. Then $d\le D_p$ and $n\le X^d$. Consequently
$$
 \nu(A)\le4^d\le16n^{(\log4)/Y}\le16\sqrt n
$$
for sufficiently large $p$ (`KonyCor.Proved.exists_sum_with_sqrt_bound`). Some growth with the degree is necessary. Taking $Q=D_p-1$ in [LS, Theorem 2] gives sets with $\nu(A)\ge2^{D_p-1}$ and $n\le(2\log_2 p)^{D_p-1}\le X^{D_p}$ for large $p$, since $D_p=o(Y)$ and $D_pY=o(X)$.

## 7. Lean formalizations

In Lean 4 the statement `Konyagin.exists_sum_with_few_representations` and the proof named in §6 have definitionally equal types. The repositories are [konyagin-least-sum](https://github.com/mkwatson/konyagin-least-sum) for §6, [least-sum-entropy](https://github.com/mkwatson/least-sum-entropy) for §3, [konyagin-range](https://github.com/mkwatson/konyagin-range) for §4, and [konyagin-power](https://github.com/mkwatson/konyagin-power) and [konyagin-endpoint](https://github.com/mkwatson/konyagin-endpoint) for §5. The main theorems use only `propext`, `Classical.choice` and `Quot.sound`.

The arguments in §§4–5 import Grenfell’s [`Bukh.Rank.logarithmic_rank`](https://github.com/macklpgr/covering-rank/blob/343478d363a2312dcab5297bb06bcdec7c1a34fb/lean/Research/Starting.lean#L29-L47) and [`Bukh.cover`](https://github.com/macklpgr/dilates-convex-covers/blob/c1c80212d0bcf99eabde9e68f27b6a48a77563b3/lean/ConvexCovers/Cover.lean#L116-L122) through a [Lean 4.35 port](https://github.com/mkwatson/covering-rank/commit/5c3729b40688cdee31df9038bf7ab9bd41b7fc94). The proof of (14) adapts his MIT-licensed [`Bukh.count_total`](https://github.com/macklpgr/dilates-convex-covers/blob/c1c80212d0bcf99eabde9e68f27b6a48a77563b3/lean/ConvexCovers/BitHeight.lean#L124-L129).

The exposition sometimes uses different intermediate estimates from the Lean proofs. In §3 the formal proof tests translations against $z\mapsto\min\{1,n^{3/2}\mu(z)\}$ in place of the indicator of $T$. In the first part of §5 it uses the weight $\sum_{j=0}^t\mathbf1_{j(S-S)}$. Adding a difference decreases the weight by at most one, and the value at zero is $t+1$. Thus each subset sum of $t$ differences has weight at least one, while the total weight is less than $2^t$. This explains the extra factor $t+1$ in the count there.

The repository accompanying this paper contains the proofs of the three finite results in §8 under `KonyObs/`. The three proofs in `KonyObs.Proved` have types definitionally equal to the corresponding statements in `KonyObs`. They use only the three axioms above. The comparison (19), its consequences for packing, the lower bound for the repeated sum and the argument with the largest spacing are deductions on paper.

## 8. The guaranteed spacing and the largest gap

Write $G_A(\rho)$ for the largest cyclic spacing between consecutive elements of $\rho\cdot D$, where $D=A+A$. For $\varnothing\ne S\subseteq A$ and $\rho\ne0$, the proof of (3) requires only
$$
 \max_{u,v\in S}|\rho(u-v)|_p<G_A(\rho).
$$
Indeed, take $\rho w$ to be the left endpoint of a largest gap. In §2 we replaced $G_A(\rho)$ by its lower bound $p/|D|$ before choosing $\rho$. How much can this cost?

For an integer $H\ge1$ put
$$
 M_A(H)=\max\{|S|:S\subseteq A,\ \exists\rho\in\mathbb F_p^\times,\
 |\rho(u-v)|_p<p/H\ \text{for all }u,v\in S\}.
$$
We shall see that $M_A(|D|)$ can be as small as $n^{o(1)}$ even when all the differences of $A$ fit the largest gap in a suitable dilate. We first give the three finite results proved in Lean.

### Three estimates for a box

Let $p$ be prime and let $m\ge2$ and $d\ge1$ be integers. Write
$$
 B_s=\{0,\ldots,s-1\}^d,\quad f_g(x)=g\cdot x\pmod p
 \quad(g\in\mathbb F_p^d),\qquad A=f_g(B_m).
$$
Set $n=m^d$, $N=(2m-1)^d$, $a=\log m$ and $b=\log(N/n)$. As before $X=\log p$ and $L=\log n$. Write $I(t,\ell)=\{t+j:0\le j<\ell,\ j\in\mathbb Z\}$, with addition modulo $p$.

*Independent tuples* (`KonyObs.Proved.card_independent_tuples`). Suppose $m\le p$ and $1\le k\le d$. If $U\subseteq B_m$ and $|U|\ge2m^{k-1}$, then
$$
 |U|^k\le 2^k\#\{(x_1,\ldots,x_k)\in U^k:
     x_1,\ldots,x_k\text{ are linearly independent modulo }p\}.
$$

*Proof.* A subspace of dimension $j$ in $\mathbb F_p^d$ projects injectively onto some $j$ coordinates, as one sees by taking a nonsingular minor of a basis matrix. Since the digits are distinct modulo $p$, the subspace contains at most $m^j$ points of the box. After any independent prefix of length $j<k$ there remain at least $|U|-m^j\ge |U|/2$ choices outside its span.

*Sparse progression* (`KonyObs.Proved.exists_sparse_progression`). Suppose $n^4\le p$. There exists $g\in\mathbb F_p^d$ for which $f_g$ is injective on $B_{2m-1}$, $|A|=n$ and $|A+A|=N$, and for every $\rho\in\mathbb F_p^\times$, $t\in\mathbb F_p$ and integer $\ell\ge0$ one has
$$
 \begin{aligned}
 \ell\le 2\lfloor p/n\rfloor+1
   &\ \Longrightarrow\ |(\rho\cdot A)\cap I(t,\ell)|\le \exp(3\sqrt{aX}),\\
 \ell\le 2\lfloor p/N\rfloor+1
   &\ \Longrightarrow\ |(\rho\cdot A)\cap I(t,\ell)|\le \exp(3aX/b).
 \end{aligned}
$$

*Proof.* Choose $g$ uniformly. Each pair of distinct points of $B_{2m-1}$ gives one nontrivial linear equation for a collision, since $2m-1<p$. The probability of any collision is at most $\binom N2/p<1/2$, as $N<n^2$. In the absence of collisions both cardinalities follow from $B_m+B_m=B_{2m-1}$ over the integers.

For $H=n,N$ it suffices to test intervals of length $w=2\lfloor p/H\rfloor+1\le5p/(2H)$, since $p/H\ge2$. Put $\lambda=\log(H/n)$ and take
$$
 z=\begin{cases}
 \tfrac32\sqrt{aX}&H=n,\\
 2aX/b&H=N,
 \end{cases}
 \qquad k=\lceil z/a\rceil.
$$
Since $X\ge4L$ and $0<b<L$, we have $k\ge3$, $m^{k-1}<e^z$ and $k(z+\lambda)\ge2X$. In either case $8e^z$ is at most the asserted bound, as $\log 8\le3a$. If $k>d$ then $n<e^z$ and there is nothing to prove at this scale.

Fix $\rho\ne0$ and $t$. Count the ordered independent $k$-tuples of digit vectors in $B_m$ whose images under $\rho f_g$ belong to $I(t,w)$. For each such independent tuple the map from $g$ to the $k$ images is surjective and linear. The expected count is therefore at most $n^k(w/p)^k\le(5n/(2H))^k$. If at least $8e^z$ digit vectors land in the interval, the first estimate gives at least $(4e^z)^k$ tuples. By Markov’s inequality the probability that this happens for any of the fewer than $p^2$ choices of $\rho,t$ is at most
$$
 p^2(5/8)^k e^{-k(z+\lambda)}\le(5/8)^3<1/4.
$$
Together the two exceptional sets and the collisions have probability less than one.

*Short subset* (`KonyObs.Proved.exists_short_subset_of_box`). Let $1\le r\le d$ be an integer with $n^{4r}\le p$. For every $g\in\mathbb F_p^d$ such that $f_g$ is injective on $B_m$, there are $S\subseteq A$ of size $m^r$ and $\rho\in\mathbb F_p^\times$ such that for all $u,v\in S$ there exists $c\in\mathbb Z$ with
$$
 c\equiv\rho(u-v)\pmod p,\qquad |c|n^2<p.
$$

*Proof.* Set the last $d-r$ digits equal to zero. The grid argument of §2 with $Q=n^3$ applies to the first $r$ generators since $Q^r<p$. Each dilated difference has a representative of absolute value less than $r(m-1)p/n^3<p/n^2$, as $r(m-1)\le d(m-1)\le m^d-1$.

### How much fits at the guaranteed spacing?

The rest of this section consists of deductions on paper. Suppose $n^4\le p$ and let $\mathcal B$ consist of all images $f_g(B_m)$ with $f_g$ injective on $B_{2m-1}$. For each of them $|D|=N$ and
$$
 b=\delta_m L,\qquad \delta_m=\frac{\log(2-1/m)}{\log m}\in(0,1).
$$
We claim that
$$
 \min\{L,aX/(8L)\}
 \le\min_{A\in\mathcal B}\log M_A(n^2)
 \le\min_{A\in\mathcal B}\log M_A(N)
 \le\min\{L,3\sqrt{aX},3aX/b\}. \tag{19}
$$

For the lower bound take $r=\min\{d,\lfloor X/(4L)\rfloor\}$. Then $r\ge1$ and $n^{4r}\le p$. The short subset gives $\log M_A(n^2)\ge ar\ge\min\{L,aX/(8L)\}$ since $\lfloor y\rfloor\ge y/2$ for $y\ge1$. The middle inequality follows from $N<n^2$.

For the upper bound take the sparse progression. If $S$ and $\rho$ qualify for $M_A(N)$ with $S\ne\varnothing$, fix $v\in S$. Then
$$
 \rho\cdot S\subseteq I\bigl(\rho v-\lfloor p/N\rfloor,2\lfloor p/N\rfloor+1\bigr).
$$
Both interval bounds apply since $N>n$. Together with $|S|\le n$ this proves (19). For fixed $m$ both minima thus have order $\min\{L,X/L\}$. In particular, every box in $\mathcal B$ gives at least $n^{\min\{1,a/(8c^2)\}}$ points at the stricter radius when $L\le c\sqrt X$. When $L/\sqrt X\to\infty$, the same construction that gives the upper bound has $M_A(N)=n^{o(1)}$.

### Consequences for packing and repeated sums

Fix $\varepsilon,C>0$ and choose an integer $m>2^{1/\varepsilon}$, so that $\delta_m<\varepsilon$. Let $L/\sqrt X\to\infty$ with $4L\le X$. For the sparse progressions $|D|=n^{1+\delta_m}$, so the mean $n^{1-\delta_m}$ eventually exceeds $Cn^{1-\varepsilon}$. To obtain the desired bound from (3) alone we would need
$$
 |S|\ge C^{-1}n^{\delta_m+\varepsilon}.
$$
No subset satisfying (2) is that large. In fact $N/|S|$ eventually exceeds even $n$ for every nonempty such subset.

The same examples answer the question about repeated sums in §5. For every nonempty $S\subseteq A$ we have
$$
 \log|S|>\min\{3\sqrt{aX},3aX/b\}
 \quad\Longrightarrow\quad 2|n^6(S-S)|>p.
$$
To see this, first observe that the size hypothesis implies $X\le n$. Otherwise $L<\log X\le\sqrt X$, and both entries in the minimum exceed $L$ since $a\ge\log 2>1/2$ and $b<L$. Now put $R=|n^6(S-S)|$. If $2R\le p$ then $\log(2R)\le X\le n$. The dilation lemma of §2 gives a multiplier at radius $p/n^2$, contradicting the two interval bounds. Thus the repeated sum itself can be too large for (5), however one chooses $S$ above the indicated size.

### Using the actual largest gap

Fix $1/2<\alpha<1$ and take $d=\lfloor X^\alpha/a\rfloor$. Then $L\sim X^\alpha$, so $4L\le X$ eventually and $L/\sqrt X\to\infty$. For these sparse progressions we have $M_A(N)=n^{o(1)}$, yet the whole box fits the actual largest gap in a suitable dilate.

Indeed, $d\log(10md)=O_m(X^\alpha\log X)=o(X)$. Thus for large $p$ the grid argument of §2 applies to all $d$ generators with $Q=10md$. For the resulting $\rho$, each point of $\rho\cdot A$ has a representative of absolute value less than $d(m-1)p/Q<p/10$. The sumset lies in $(-p/5,p/5)$ modulo $p$, so the spacing across the complement exceeds $3p/5$. Consequently
$$
 \max_{u,v\in A}|\rho(u-v)|_p<p/5<3p/5<G_A(\rho).
$$
We may therefore take $S=A$ in (3) and obtain $\nu(A)\le N/n=n^{\delta_m}$. In fact $\nu(A)=1$. If $f_g(x)+f_g(y)=0$ for $x,y\in B_m$, injectivity on $B_{2m-1}$ gives $x+y=0$ over the integers, whence $x=y=0$.

Thus beyond the square root range, the hypothesis $|D|\le n^{1+\varepsilon}$ alone cannot guarantee even $n^{\varepsilon}$ points satisfying (2). The main open question for this method is whether one can choose the multiplier and the subset together, using the largest gap of that same dilate. Are there constants $1/2<\alpha<1$ and $0<\varepsilon<1/2$ for which the following holds? For every sufficiently large prime $p$ and every $A$ with $L\le X^\alpha$ and $|D|\le n^{1+\varepsilon}$, there exist $\rho\ne0$ and $S\subseteq A$ such that
$$
 |S|\ge n^{2\varepsilon},\qquad
 \max_{u,v\in S}|\rho(u-v)|_p<G_A(\rho).
$$
Then (3) would give $\nu(A)\le |D|/|S|\le n^{1-\varepsilon}$, and the mean gives the same saving when $|D|>n^{1+\varepsilon}$. It would suffice to argue under the contrary assumption $\nu(A)>n^{1-\varepsilon}$, which already excludes the boxes above. Does (1) hold throughout $n<\sqrt p$?

At the other end, how far can $d$ grow while $\nu(A)\le B_d$ holds throughout $n\le X^d$? In §6 the repeated doubling of the experiment makes the length bound doubly exponential in $d$. Can one select complementary blocks with a smaller loss?

## References

[CS] E. Croot and T. Schoen, [On sumsets and spectral gaps](https://www.impan.pl/shop/en/publication/transaction/download/product/82052#page=4), *Acta Arith.* 136 (2009), 47–55.

[G1] M. Grenfell, [Small doubling and the rank of a covering progression](https://hexagonmath.org/2612.10516v3), Hexagon 2612.10516v3 (2026).

[G2] M. Grenfell, [Sums of dilates and the cost of convex covers](https://hexagonmath.org/pdf/2612.10513v2), Hexagon 2612.10513v2 (2026).

[GR] B. Green and I. Z. Ruzsa, [Sets with small sumset and rectification](https://arxiv.org/abs/math/0403338), *Bull. London Math. Soc.* 38 (2006), 43–52. Page numbers refer to the preprint.

[J] M. Jańczak, [A note on a problem of Hilliker and Straus](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v14i1n23/pdf#page=7), *Electron. J. Combin.* 14 (2007), N23.

[L] V. F. Lev, [Reconstructing integer sets from their representation functions](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r78/pdf#page=6), *Electron. J. Combin.* 11 (2004), R78.

[LS] T. Łuczak and T. Schoen, [On a problem of Konyagin](https://www.impan.pl/shop/en/publication/transaction/download/product/83513), *Acta Arith.* 134 (2008), 101–109.

[R] M. Radziejewska, [A note on the minimal number of representations in $A+A$](https://math.colgate.edu/~integers/m16/m16.pdf#page=2), *Integers* 12 (2012), A16.

[Ra] R. Raghavan, [Improved bounds for the Freiman–Ruzsa theorem](https://arxiv.org/abs/2512.11217v2), arXiv:2512.11217v2 (2026).

[SS] T. Schoen and I. D. Shkredov, [Additive dimension and a theorem of Sanders](https://doi.org/10.1017/S1446788715000324), *J. Aust. Math. Soc.* 100 (2016), 124–144. Theorem 6.1 is Theorem 25, p. 13, in the [preprint](https://arxiv.org/abs/1404.2044).

[V1] D. Vostřák, [Linear-dimension quasipolynomial Freiman–Ruzsa covering over the integers with explicit constants](https://doi.org/10.5281/zenodo.25726876), Zenodo preprint (2026).

[V2] D. Vostřák, [Nonlinear entropy prices and proper ellipsoidal covers of integer sets with small doubling](https://doi.org/10.5281/zenodo.25727171), Zenodo preprint (2026).

[W0] M. Watson, [Coincidence laws for finite sumsets and linear systems](https://doi.org/10.5281/zenodo.25589775), Zenodo (2026).

[W1] M. Watson, [A sparse case of Konyagin’s least represented sum problem](https://doi.org/10.5281/zenodo.25851479), Zenodo (2026).

[W2] M. Watson, [A bound for the least represented sum in a prime cyclic group](https://doi.org/10.5281/zenodo.25852962), Zenodo (2027).

[W3] M. Watson, [A sum with few representations throughout Konyagin’s range](https://doi.org/10.5281/zenodo.25855161), Zenodo (2027).

[W4] M. Watson, [A power saving in Konyagin’s least represented sum problem](https://doi.org/10.5281/zenodo.25855895), Zenodo (2027).

[W5] M. Watson, [Konyagin’s least represented sum for $\log n\le c\sqrt{\log p}$](https://doi.org/10.5281/zenodo.25856745), Zenodo (2027).
