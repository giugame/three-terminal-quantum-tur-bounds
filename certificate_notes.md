# A two-endpoint certificate for the uncertainty floor

The model and notation for the physical moments come from [Sammartino et al., arXiv:2612.04346, Eqs. (10)–(12), (22), (B15), (B26)](https://arxiv.org/pdf/2612.04346v1). The rational certificate below is an independent derivation. Section 6 gives a second proof by expansion into 1,814 monomials. Section 7 derives both polynomial certificates independently from the path probabilities.

## 1. Coordinates for the three energies

Let $x_i=\beta_i\epsilon_i>0,\ q_i=\exp x_i,\ z_i=(q_i-1)/(q_i+1)$ and $f_i=(1-z_i)/2$. The physical domain is $0<z_i<1$. We also allow $z_i=0$ to study the closure. A limit $q_i\to0$ would require negative $x_i$ and lies outside this domain.

For the equal forward and backward mixture put

$$
 \eta_{ij}=\epsilon_i-\epsilon_j,\quad
 \sigma_{ij}=\frac{1-z_i z_j}{2},\qquad
 t_{ij}=\frac{z_i-z_j}{1-z_i z_j},\qquad
 \delta_{ij}=\sigma_{ij}t_{ij}=f_j-f_i .
$$

Write $\langle u,v\rangle_\sigma=\sum_e \sigma_e u_e v_e$ on the three oriented edges $e=(23),(31),(12)$. Then

$$
 m_W=\tfrac12\langle t,\eta\rangle_\sigma,\quad
 M_2=\tfrac12\|\eta\|_\sigma^2,\quad
 S=\sum_e \sigma_e t_e\operatorname{artanh}(t_e).
$$

The identity $\sum_e\eta_e=0$ is a telescoping identity for gap differences. The driven unitary conserves excitation number and can change energy. The normal to the constraint plane in this inner product is $v_e=1/\sigma_e$. Thus the projection $t_\perp=t-v\sum_e t_e/\sum_e(1/\sigma_e)$ has squared norm

$$
 Q=\sum_e \sigma_e t_e^2-\frac{(\sum_e t_e)^2}{\sum_e 1/\sigma_e},
 \qquad C=\frac{2m_W^2}{M_2}\le Q.
$$

All fixed-entropy statements about relative fluctuations presume $m_W\ne0$. The projection calculation only uses finite-dimensional algebra. A permutation of the terminals permutes both sets of edge data and may reverse all edge orientations. Both $Q$ and $S$ are unchanged. The reduction does not require temperatures to be re-ordered independently of the gaps.

Relabel in ascending order of $z_i$, set $a=z_1$, and put

$$
 b=\frac{z_2-a}{1-az_2},\quad c=\frac{z_3-a}{1-az_3},\quad
 z_2=\frac{a+b}{1+ab},\quad z_3=\frac{a+c}{1+ac}.
$$

Then $0\le b\le c<1$. Define

$$
 p=bc,\quad h=1-p,\quad D=(c-b)^2,\quad
 m=1+ab,\quad n=1+ac,\quad T=m+n,\quad L=mn,\quad
 \gamma=\frac{1-a^2}{2L}.
$$

Here $T$ denotes the sum of the two coordinate factors. The field `R` in the witness records denotes $R_{\rm var}=\operatorname{Var}(W)/m_W^2$. We have $D<h^2$ since $h^2-D=(1-b^2)(1-c^2)>0$.
The three affinities and weights become

$$
 t=((b-c)/h,c,-b),\qquad \sigma=\gamma(h,m,n).
$$

In particular, $2L\ge T\ge2$, with $0<\gamma T\le 1-a^2$. These formulas keep zero-affinity edges without a division by an affinity.

## 2. Eliminate the common affinity

For $0\le u\le1$, take $Z=1-up,\ y=uD$ and

$$
 \beta_*=\frac{(3-h)L+(1+h)T}{L+hT},\qquad
 \alpha=\frac{5+h}{2(1+2h)},\qquad
 K(u)=\sum_e\frac{\sigma_e t_e^2}{1-u t_e^2}.
$$

The two rational identities used in the comparison are

$$
 Q=\gamma(Tp+D\beta_*),\qquad
 K(u)=\gamma\left[\frac{Tp}{Z}+
 D\left(\frac{1+(T-1)up}{Z(Z^2-y)}+\frac{h}{h^2-y}\right)\right].
$$

To check the first, use $mc^2+nb^2=Tp+D,\ \sum t_e=(b-c)p/h$ and $\sum_e1/\sigma_e=(L+hT)/(\gamma h L)$.
To check the second, combine the last two fractions over
$(1-ub^2)(1-uc^2)=Z^2-y$. Their numerator divided by $\gamma$ is $Tp Z+D$.
See the Lean proofs in [Tur.Coordinates](lean/Tur/Coordinates.lean).

Two factorizations give the bounds we need.

$$
 2\alpha-\beta_*=\frac{(1-h)^2(2L-T)}{(1+2h)(L+hT)},\qquad
 1-p-\alpha h^2=\frac{hp(2+h)}{2(1+2h)} .
$$

Set $W_*=p+D\beta_*/T$. Unless all three $z_i$ coincide, $0<Q=\gamma T W_*\le W_*\le p+\alpha D<1$. For physical $a>0$, the first inequality $Q\le W_*$ is strict. Now

$$
 \frac{Q}{1-uQ}\le\frac{Q}{1-uW_*}
 =\gamma\left[\frac{Tp}{Z}+\frac D Z\frac{\beta_*}{1-uW_*}\right].
$$

The inequality is strict if $a>0,\ u>0$ and the $z_i$ are not all equal. Since
$\beta_*/(1-uW_*)\le 2\alpha/(Z-\alpha y)$ and $1+(T-1)up\ge 2-Z$, it is enough to prove

$$
 \frac{2\alpha}{Z-\alpha y}
 \le \frac{2-Z}{Z^2-y}+\frac{Zh}{h^2-y} . \tag{1}
$$

## 3. One concave quadratic and two endpoint checks

The independent domain for (1) is $0<h\le1,\ 0\le u\le1,\ 0\le y\le M=uh^2,\ y<h^2$.
In this paragraph $p=1-h$ and $Z=1-u(1-h)$. The denominators in (1) are positive by $Z\ge h$ and $\alpha h\le1$.
Put $T_0=2(1+2h),\ k=5+h$, and define the cleared numerator

$$
 P(y)=\big[(2-Z)(h^2-y)+Zh(Z^2-y)\big]\,(T_0Z-ky)
      -2k(Z^2-y)(h^2-y).
$$

This is the right side of (1) minus the left, multiplied by $(T_0Z-ky)(Z^2-y)(h^2-y)>0$. Its quadratic coefficient is $-kZp$.
The exact interpolation identity is

$$
 MP(y)=(M-y)P(0)+yP(M)+kZp\,yM(M-y).
$$

If $M=0$, use $y=0$ directly. When $M=h^2$, only the polynomial is evaluated at this auxiliary endpoint. A pole of the rational inequality is never substituted.

At the lower endpoint

$$
 P(0)=2Zh(A-B),\qquad
 A=(1+2h)(Z^3+2h),\quad B=3h(2+h)Z.
$$

The sign follows from the identity

$$
 A^3-B^3=(1+2h)^3(Z^3-h)^2(Z^3+8h)
 +27Z^3h^2(1-h)^3(1+h).
$$

It follows by multiplying out $(Z^3+2h)^3-27Z^3h^2$ and $(1+2h)^3-h(2+h)^3$. The factors show $A\ge B>0$, with strict inequality for $p>0$.

At the upper endpoint

$$
 P(M)=Z(1-u)hp\left[
 2p(1-u)^2 + u(1-u)h(2+5h-h^2)
 +u^2h(1+h)(2-h)(2+h)
 \right]\ge0.
$$

This proves (1), including $u=1$ when $y<h^2$. The algebraic statements are in Tur.Endpoint. Combining the comparison with Section 2 yields
the stronger inequality

$$
 K(u)\ge Q/(1-uW_*)\ge Q/(1-uQ),\qquad W_*=Q/\Lambda,\qquad
 \Lambda=\gamma T=\sigma_2+\sigma_3 .
$$

The first comparison gives $S\ge\Lambda H(Q/\Lambda)$ by the same integral below with $v=\sqrt{Q/\Lambda}$, where $H(t)=\sqrt t\operatorname{artanh}\sqrt t$. The second comparison recovers the unscaled result.

Taking $u=r^2$ and integrating $0\le r\le1$ gives

$$
 S\ge \sqrt Q\,\operatorname{artanh}(\sqrt Q).
$$

Indeed the integral of $t^2/(1-r^2t^2)$ is $t\operatorname{artanh}t$ for $|t|<1$, with the zero case interpreted directly. Write $g$ for the inverse of $v\mapsto v\tanh v$ on $[0,\infty)$ and $T_S=\tanh^2 g(S)$. Thus $C\le Q\le T_S$. Since $R_{\rm var}=2/C-1$, this is the proposed floor. Strictness on $0<r<1$ excludes its attainment for finite positive $x_i$ and nonzero mean work.

## 4. Boundary tests for asymptotic equality

Let $A_\eta=C/Q$ be the squared cosine between $\eta$ and $t_\perp$ in the weighted norm. The exact decomposition

$$
 R_{\rm var}-(2/T_S-1)
 =\frac{2(1-A_\eta)}{Q A_\eta}+\frac{2(T_S-Q)}{Q T_S} \tag{2}
$$

keeps the two equality requirements separate.

* For a fixed $0<S<\infty$ in the closure, $a=0$ is necessary. If $p>0,D>0$, the lower endpoint is strictly positive, hence the integral comparison is strict. The remaining possibilities are $b=0$ or $b=c$. Both give $Q=c^2,\ S=c\operatorname{artanh}c$. Equality in (2) additionally requires $A_\eta=1$, which is exactly proportionality of the energy differences to $t_\perp$. This criterion is for the closure, so an approach sequence can have nondegenerate parameters at each finite step.
* If $S\to S_0\in(0,\infty)$, the same criterion holds in the sense of distance to the two sorted triples $(0,0,t_0),(0,t_0,t_0)$ with $t_0=\tanh g(S_0)$, together with $A_\eta\to1$. To see necessity, if $Q$ stays bounded below then $\gamma T\le1-a^2$ bounds $a$ away from 1. With this restriction, $c\to1$ would make $S$ diverge on edge $(31)$. Subsequence compactness and continuity now give the claim.
* If $S\to\infty$, then $T_S\to1$. Equality in the limit is equivalent to $Q\to1$ and $A_\eta\to1$. The estimates $\gamma T\le1-a^2$ and

$$
 1-p-\alpha D=\frac{hp(2+h)}{2(1+2h)}+\alpha(h^2-D)
$$

force $a\to0$ and every limit point of $(b,c)$ to be $(0,1)$ or $(1,1)$. Conversely, either limit gives $Q\to1$ directly from the formula in Section 2, whose denominator $L+hT$ remains positive. In sorted $z$ coordinates the set is $\{(0,0,1),(0,1,1)\}$.
* If $S\to0$, the relative ratio to the floor tends to 1 exactly when $c\to0$ and $A_\eta\to1$. Indeed $\sum \sigma t^2/S$ is the entropy-weighted mean of $t/\operatorname{artanh}t$. The outer edge $(31)$ has $|t|=c$ and contributes at least one third of $S$, since both its absolute occupation difference and its absolute affinity are largest. Thus $Q/S\to1$ requires $c\to0$. For the converse and the stronger additive statement, put $\rho=1-a^2,\ X=b^2+c^2-bc$. Uniformly for $0\le b\le c\to0$, one has

$$
 S=\rho X(1+O(c)),\qquad S-Q=\tfrac{\rho}{3}X^2(1+O(c)).
$$

Here $\sigma_e=\rho(1+O(c))/2$ and $\sum_e t_e^4=2X^2+O(c^6)$. The projection loss is $O(\rho c^6)$ since $\sum_e t_e=(b-c)p/h$, and $X\ge 3c^2/4$. Expanding $t\operatorname{artanh}t=t^2+t^4/3+O(t^6)$ proves the estimates. As $T_S=S-S^2/3+O(S^3)$, the second term of (2) is $2(a^2+O(c))/(3\rho)$. Consequently the **additive** gap tends to zero exactly when $a,c\to0$ and $1-A_\eta=o(S)$. These asymptotic arguments form part of the written proof.

## 5. Rational witnesses and logarithm enclosures

For a cyclic shift by $d=\pm1$, the work is $\sum_i N_i(\epsilon_{i+d}-\epsilon_i)$, where the random input occupations are independent Bernoulli variables with means $f_i$. Its second moment is the squared mean plus $\sum_i f_i(1-f_i)(\epsilon_{i+d}-\epsilon_i)^2$. The coefficient of $x_i=\log q_i$ in the mean entropy production is $f_{i-d}-f_i$. Mix the **raw moments** with probabilities $\theta,1-\theta$ for $d=+1,-1$, respectively. The exact path enumeration and independent moment checks are in `raw` and `physical` in [verify.py](verify.py).

For $0\le t<1$, let

$$
 L_n(t)=\sum_{j=0}^{n-1}\frac{t^{2j+1}}{2j+1},\qquad
 U_n(t)=L_n(t)+\frac{t^{2n+1}}{(2n+1)(1-t^2)} .
$$

Termwise comparison with a geometric series gives $L_n\le\operatorname{artanh}t\le U_n$.
For $q=2^k r,\ 1\le r<2$, use
$\log q=2k\operatorname{artanh}(1/3)+2\operatorname{artanh}((r-1)/(r+1))$.
All arguments are at most $1/3$, and $n=14$ suffices. Sign-aware interval arithmetic applied to each entropy coefficient also checks that $(\log q_i)/\epsilon_i$ strictly increases for the physical witnesses.

### Biased or one-direction shifts

Take $q=(2,4,16)$ and $\epsilon=(3,2,1)$. The following exact fractions are obtained by the preceding formulas.

| $\theta$ | $m_W$ | $M_2$ | $S/\log 2$ | $C=2m_W^2/M_2$ |
|---:|---:|---:|---:|---:|
| $1$ | $-106/255$ | $66/85$ | $142/255$ | $11236/25245$ |
| $9/10$ | $-529/1275$ | $351/425$ | $242/425$ | $559682/1342575$ |
| $3/4$ | $-211/510$ | $9/10$ | $10/17$ | $44521/117045$ |

In each row $0<C<1$, and the rational test $S<(S/\log2)\,7/10<C+C^2/3$ proves $T_S<C$. Hence the equal-mixture floor fails for the indicated probabilities. The first two rows already satisfy $S<C$.

### Independent channel coefficients

For $q=(1001/1000,8,14),\ \epsilon=(1,10,11)$, the unconstrained optimum is $\Pi=\sum_e\sigma_e t_e^2=487979352646/707622210955$. The physical work has $C=55841943481/81644591895$. With $r=519/625$, the logarithm bounds give

$$
 r^2<\Pi,\qquad
 S<2469/2500<r\operatorname{artanh}r.
$$

Here $S=(-24664\log(1001/1000)+10331\log 8+14333\log 14)/60030$.
Thus the independent-edge relaxation falls below the floor even though the physical work obeys it. This is an obstruction to dropping the plane constraint. An unconstrained edge current uses the signed active-edge label in the equal mixture, with zero assigned to a no-exchange trajectory.

### Longer cycles

Take $q=(5/4,31,3/2,63),\ \epsilon=(2,9,1,10)$, $\theta=1/2$. For five sites append $q_5=64,\ \epsilon_5=10$. Direct rational comparisons yield

| sites | $m_W$ | $M_2$ | $R_{\rm var}$ |
|---|---:|---:|---:|
| 4 | $12223/1920$ | $6884803/92160$ | $125990391/149401729$ |
| 5 | $158923/24960$ | $447540547/5990400$ | $21287696959/25256519929$ |

Both values are less than 1, whereas the floor exceeds 1 at every positive finite entropy production. For $N>5$ insert $N-5$ sites of gap 10 between the fourth and fifth sites with strictly increasing $q$ in $(63,64)$. All new internal work coefficients vanish in both directions. The two boundary sites of that block remain unchanged, so every $N\ge5$ has the same work moments as the five-site row. In the equal mixture the entropy production is half the sum of $(f_j-f_i)(x_i-x_j)$ over adjacent edges. This is positive and finite for every such cycle.

## 6. Independent expansion in the original variables

[`verify_sparse`](verify.py) checks a second certificate independent of the endpoint comparison. Sort the three $q_i$ and introduce nonnegative gaps
$q_1=1+A,\ q_2=q_1+B,\ q_3=q_2+C$, with $A>0,\ B+C>0$ in the physical case of interest. In this section $C$ denotes a gap. For cyclic triples $(k,i,j)$, write

$$
 w=u/(1-u),\quad D_0=\prod(1+q_i),\quad
 U_k=q_i-q_j,\quad v_k=(q_i+q_j)(1+q_k),\quad d_k=U_k(1+q_k).
$$

Then $\delta_k=d_k/D_0,\ \sigma_k=v_k/D_0$. Applying the weighted pairwise variance identity

$$
 \left(\sum d_k^2/v_k\right)\left(\sum1/v_k\right)-
       \left(\sum d_k/v_k\right)^2
 =\sum_{\rm cyc}\frac{(d_i-d_j)^2}{v_i v_j}
$$

to the projected norm gives

$$
 Q=N/H,\qquad N=\sum_{\rm cyc} v_k(d_i-d_j)^2,\qquad H=D_0\sum_{\rm cyc}v_i v_j .
$$

Both $N$ and $H-N$ have positive nonzero coefficients. The former includes $B^2,C^2$ with positive coefficients and the latter has a positive constant term. For $0\le u<1$ put $F_k=(q_i+q_j)^2+4w q_iq_j$. Multiplying $K(u)-Q/(1-uQ)$ by the positive factor $D_0[H+w(H-N)]\prod F_k/(1+w)$ gives

$$
 [H+w(H-N)]\sum_{\rm cyc} U_k^2 v_k F_i F_j-D_0 N\prod F_k.
$$

The 1,814 nonzero integer coefficients fall into 539 groups indexed by exponents of $A,B,C$, each a cubic or lower in $w$. Of these 509 are coefficientwise nonnegative. The remaining 30 have $c_1<0,\ c_0,c_2,c_3\ge0$ and $27c_3c_0^2\ge4(-c_1)^3$. Applying AM–GM to $c_0/2,c_0/2,c_3w^3$ gives a lower bound of $-c_1w$ for their sum, which absorbs precisely the only negative term. The report lists all 30 exponent triples and coefficient quadruples in `sparse.exceptional_cubics`. In the nonnegative groups the terms $3072 A^2(B^4+C^4)w$ ensure strictness for $0<u<1$. At $u=1$ use continuity for the weak bound or the endpoint proof above for strictness.

For the independent-channel example a second logarithm check uses the same series directly at $|t_k|$ and $519/625$, with 48 terms. It proves $\sum|\delta_k|U_{48}(|t_k|)<2469/2500<(519/625)L_{48}(519/625)$. This route requires no range reduction.

## 7. Independent certificate retaining the scale

In Section 6 let $J_0=\sum_{\rm cyc} v_i v_j$, $W_0=v_2+v_3=D_0\Lambda$ and $H_E=EJ_0$ for $E=D_0$ or $E=W_0$. Then $Q=N/(D_0J_0)$. In [`verify_strength`](verify.py), the same integers $N,J_0$ are constructed independently from the path-law Gram matrix. For $d'=(m_1-n_1,m_2-n_2)$, take $G=2D_0\mathbb E[d'd'^{\mathsf T}]$, $b=2D_0\mathbb E[d']$. Then $J_0=\det G$, $N=b^{\mathsf T}\operatorname{adj}(G)b$. The support contains two independent changes of positive probability, so $G$ is positive definite. The two-variable maximum of $2\mathbb E[J]^2/\mathbb E[J^2]$ is $b^{\mathsf T}G^{-1}b/D_0$.

Multiplying $K(u)-Q/(1-uQD_0/E)$ by $D_0[H_E+w(H_E-N)]\prod F_k/(1+w)$ yields

$$
 P_E=[H_E+w(H_E-N)]\sum_{\rm cyc} U_k^2v_kF_iF_j-E N\prod F_k.
$$

This handles both kernels with one normalized expansion. For $E=W_0$ the second term uses $W_0 N$. The degree in $w$ is at most 3. Each entry of the cleared Gram matrix and mean is of degree at most two since the constant string $000$ makes no changes. Hence $N,J_0$ have degree at most six and four. Both $E$'s have degree at most three, $F_k$ at most two, and the edge sum at most eight in the three gap variables. Total degree there is at most 15. Tensor Newton interpolation on $\{0,\ldots,15\}^3\times\{0,\ldots,3\}$ recovers the complete integer polynomial. This gives a universal certificate independently of the grid tests below.

| Choice of $E$ | Terms | Cubic groups | AM–GM tests | Zero AM–GM margins |
|---|---:|---:|---:|---:|
| $D_0$ | 1,814 | 539 | 30 | 4 |
| $W_0$ | 1,092 | 315 | 52 | 4 |

The polynomials $N,D_0J_0-N,W_0J_0-N$ have respectively 55, 91 and 69 positive terms and no negative terms. Each denominator gap has positive constant term. For either numerator the exceptional zero-margin cubics are positive multiples of $1-3w+4w^3=(1+w)(1-2w)^2$. They can vanish at $w=1/2$, but other groups still control strictness. For $0<u<1$ the full unscaled residual contains $3072A^2(B^4+C^4)w(1+w)^2$ and, at $A=0$, $1536BC^5w(1+w)^2$. Its groups at $A=0$ contain both $B,C$. The scaled residual contains $1536(A+B)C^5w(1+w)^2$. All its groups contain $C$ and at least one of $A,B$. Thus, excluding equilibrium, the scaled comparison is exact precisely when $C=0$ or $A=B=0$. In sorted thermal coordinates these are $q_1<q_2=q_3$ or $q_1=q_2=1<q_3$. With $q_i>1$ only the first remains.

For a separate diagnostic, the 15-node tensor grid includes all permutations, repeated values, $q=1$ and endpoints up to $10^{15}$. On each triple the raw Gram optimum is compared with the projection and the entire integration interval is tested using cubic Bernstein coefficients, subdividing once when necessary. Of 3,375 triples, 15 are equilibria, 2,730 are interior nonequilibria and 630 are boundary nonequilibria. The original and scaled residuals vanish identically on 84 and 357 triples, respectively.

## 8. Other exact comparisons

The square for the additive separation, the two denominator-cleared integrals, the Cauchy determinant expansion by pairs, the mixture variance identity and the even and odd donor counts are checked in [`verify_strength`](verify.py). Its finite tests include signed coefficients and both orientations through length 128 for the limiting work coefficients. Monotonicity and integration in the separation proof are also checked in Lean. The arbitrary-length convergence to binomial moments is proved in [the proof record](proof_summary.md).

The independent path checker [`verify_contrasts`](verify.py) uses the positive series

$$
 -\log(1-z)=\sum_{j=1}^{100}z^j/j+R,\qquad
 0\le R\le z^{101}/[101(1-z)],\quad 0\le z\le1/2 .
$$

After reducing $q=2^k h$ it uses $z=1-1/h$ and $1/2$ for $\log 2$. Signed interval arithmetic proves both sides of the channel comparison, the work-producing case and the two above-floor controls at forward probabilities zero and one half. The tied-pair, even-observable and four-site path distributions are computed directly. A separate interpolation verifies the boundary coefficients and the entropy derivative used to continue to distinct $x_i$.


## 9. Figure coordinates

The [figure](paper/fig_tur_phase_boundary.pdf) uses natural logarithms. Its source data are in [verification_report.json](verification_report.json). For any row with fields `q` and `S_coefficients`, let $a_i$ be those coefficients. Then $S=\sum_i a_i\log q_i$ and `R` is the relative variance. The two-terminal reference curve can be parametrized by $S=y\tanh y$ and $\mathcal B(S)=2/\tanh^2 y-1$ for $y>0$.

In `figure.fair` the gaps are $(3,2,1)$ and $q=(2,4,2^k)$ for $k=4,5,6,8,10,12,14,16$. The common lower bound on the additive excess is

$$
\tfrac23\sinh^2(x_{\min}/2)=\frac{(q_{\min}-1)^2}{6q_{\min}}=\frac1{12}.
$$

For each point [`figure_data`](verify.py) recomputes the raw moments in two ways. It then bounds $\mathcal B(S)$ strictly between $10001/10000$ and $R-1/12$. The test for $\mathcal B(S)<r$ with $r>1$ uses an upper dyadic approximation $t$ to $\sqrt{2/(1+r)}$ and proves $t\operatorname{artanh}t<S$ by rational intervals. The lower test reverses both approximation and comparison.

The unequal-mixture examples are in `contrasts.biases`, and the exact four-site histogram is in `contrasts.n4`. For each integer $N$ in `figure.lengths`, the field `figure.staircase` gives the limiting relative variance $(k/4)/(k/2)^2$ with $k=\lfloor N/2\rfloor$. The convergence argument appears in [Section 7 of the proof](proof_summary.md#7-sharp-all-length-infimum).
