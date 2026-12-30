# Sharp work uncertainty for a three-terminal two-level cyclic machine

## Result and source

For the equal mixture of the two directions, every site current $J$ with nonzero mean obeys

$$
 \frac{\operatorname{Var}(J)}{\mathbb E[J]^2}>
 \mathcal B(S)=2\coth^2 g(S)-1,\qquad S=\mathbb E[\Sigma],\quad
 g(S)\tanh g(S)=S,\quad g(S)>0.
$$

For work this is the exact infimum at every prescribed $S>0$. Equality requires a boundary degeneration described below. Biasing the coin and increasing the length of the cycle both change the answer.

The source is Gaetano Sammartino, Antonio D'Abbruzzo, Vittorio Giovannetti and Vasco Cavina, [Thermodynamic uncertainty relations for a chiral three-terminal quantum machine](https://arxiv.org/abs/2612.04346v1), submitted 2 December 2026. The [PDF](https://arxiv.org/pdf/2612.04346v1) is pinned by SHA-256 **75bdfd1c59e8025b17cbcf60edd1d9e6fa79b710746fd7849529b3415fbee188**. The source asks on [page 14, Appendix B.6, directly after (B26)](https://arxiv.org/pdf/2612.04346v1#page=14),

> Whether the two-level infimum can be lowered by adding a third terminal remains open.

| Source, one-based pages | Role in the proof |
|---|---|
| [§II, pp. 2–4, (7)–(12)](https://arxiv.org/pdf/2612.04346v1#page=3) | Product Gibbs preparation, shift, measurement conventions, mixture of laws, first moments. |
| [§IV, p. 6, (22)–(26)](https://arxiv.org/pdf/2612.04346v1#page=6) | Two-level second moment, channel bounds and comparison curves. |
| [Fig. 3(b), p. 7](https://arxiv.org/pdf/2612.04346v1#page=7) and [Fig. 2 caption, p. 5](https://arxiv.org/pdf/2612.04346v1#page=5) | Dotted floor and numerical protocol. |
| [Appendix A, p. 10](https://arxiv.org/pdf/2612.04346v1#page=10), [Appendix B, pp. 10–12, (B1)–(B12)](https://arxiv.org/pdf/2612.04346v1#page=11) | Reversal, direction-dependent moments and variance of a mixture. |
| [Appendix B, p. 13, (B15)–(B21)](https://arxiv.org/pdf/2612.04346v1#page=13) | Bernoulli identity, unconstrained channel estimate, near-equilibrium expansion and two-terminal reduction. |
| [Appendix B, p. 14, (B22)–(B26)](https://arxiv.org/pdf/2612.04346v1#page=14) | The factorial second moment is zero for bits. The last two equations give the two-terminal optimization. |

The proof below derives the needed moments from the path law. In particular it does not promote the intermediate channel bound (B16)–(B17) or a local expansion (B18)–(B20) to a global result. The projection specializes an existing method. The sharp entropy comparison and the separation results below go beyond the source.

## Prior results and the unresolved comparison

1. [Falasco, Esposito and Delvenne, arXiv:1906.11360, pp. 2–3, (2)–(7)](https://arxiv.org/pdf/1906.11360#page=2) give the normalized-precision projection rule. With inner product $\mathbb E[UV]$, projecting $1$ onto a current line gives squared norm $\mathbb E[J]^2/\mathbb E[J^2]=C/2$. Maximizing over a linear subspace gives the squared norm of the projection onto the subspace. This follows immediately by decomposing $1$ into parallel and orthogonal components and applying Cauchy–Schwarz.
2. For reversal-odd currents on the fair path law, put $J_*=\tanh(\Sigma/2)$. On each reversal pair the probability difference divided by the sum is $J_*$. Consequently $\mathbb E[J_*J]=\mathbb E[J]$ for every odd $J$, so $J_*$ is the projection of $1$ onto that space. This is the optimizer of [Ray, Boyd, Guarnieri and Crutchfield, Phys. Rev. E 108, 054126 (2023)](https://doi.org/10.1103/PhysRevE.108.054126), [Eq. (S27)](https://arxiv.org/pdf/2210.00914#page=15). See also the source [Appendix C, (C1)–(C4)](https://arxiv.org/pdf/2612.04346v1#page=15). The optimal normalized precision is $\Pi/2$. Projecting once more onto the nested space of site differences gives $Q/2$.
3. [Hegde, Timpanaro and Landi, Phys. Rev. E 113, 034111 (2026), (17)–(18)](https://www.pas.rochester.edu/~gtlandi/download/nbp6-kmyv.pdf#page=3) refine the exchange bound using the joint mass $p_0$ at zero current and entropy. Removing that mass divides both raw moments and $S$ by $1-p_0$. Restoring it gives the bound $(1-p_0)^{-1}\coth^2 g(S/[2(1-p_0)])-1$. This is $2y\coth y/S-1$ for $y=g(S/[2(1-p_0)])$, increasing with $p_0$ since $\sinh(2y)>2y$. At $p_0=1/2$ it equals the two-terminal floor. Two thermal bits have swap-fixed mass $(1+z_1z_2)/2\ge1/2$, where $z_i=1-2f_i$. For three distinct $x_i$ only the constant strings have zero entropy. Then

$$
 p_0=\prod_i f_i+\prod_i(1-f_i)=\frac{1+z_1z_2+z_2z_3+z_3z_1}{4}.
$$

It can approach $1/4$ and equals $12568/30015<1/2$ in the example in Section 6. At ties a zero-entropy path may carry nonzero work.

The new step is a sharp constraint on the **projected norm as a function of entropy** for these product Gibbs probabilities. With $x_1\le x_2\le x_3$, set $\Lambda=1-z_1(z_2+z_3)/2$ and $H(v)=\sqrt v\operatorname{artanh}\sqrt v$. We prove $S\ge\Lambda H(Q/\Lambda)$, including the sharp quantitative loss below. The experiment admits a classical bit description. These conclusions concern its measured single-trial statistics.

## 1. Trial law and physical reduction

Take $0<\beta_1<\beta_2<\beta_3,\ \epsilon_i>0$, in units $k_B=1$. The initial occupation bits $n_i$ are independent with means $f_i=f(x_i)=1/(1+e^{x_i})$, $x_i=\beta_i\epsilon_i$. Thus $1<q_i=e^{x_i}<\infty$ in the physical domain. All orders of the $x_i$ can occur. Values $q_i\downarrow1$ give $f_i\to1/2$, while $q_i\to\infty$ gives $f_i\to0$. The limit $q_i\to0$ would require $x_i\to-\infty$ and is excluded.

Independently choose $d=+1,-1$ with probabilities $\theta,1-\theta$. The final occupation of site $i$ is $m_i=n_{i-d}$ with cyclic indices. Work on the system, the negative local energy change and entropy production are

$$
 W=\sum_i\epsilon_i(m_i-n_i),\qquad Q_i=\epsilon_i(n_i-m_i),\qquad
 \Sigma=-\sum_i\beta_iQ_i=\sum_i x_i(m_i-n_i).
$$

The expected $Q_i$ is the heat absorbed on resetting. No separate stochastic heat during a reset is added. The stroke preserves excitation number, and the pathwise first law is $W+\sum Q_i=0$. The drive can supply energy. In particular $\sum \eta_k=0$ below comes from telescoping differences.

For arbitrary real site potentials put $J=\sum_i\ell_i(m_i-n_i)$. Taking $\ell_i=\epsilon_i$ recovers work. Write $\mu=\mathbb E[J]$, $M_2=\mathbb E[J^2]$, $\mathcal R=M_2/\mu^2-1$. Both raw moments and $S$ mix linearly in $\theta$. Subtracting $\mu^2$ therefore gives

$$
 \operatorname{Var}(J)=\theta V_++(1-\theta)V_-+
                  \theta(1-\theta)(\mu_+-\mu_-)^2
$$

for conditional variances $V_\pm$ and means $\mu_\pm$.

Until the contrasts take $\theta=1/2$. A nonconstant binary triple has one minority bit. A shift moves that bit and changes exactly two sites. On edge $e=(i,j)$ oriented $j\to i$, if $n_i=0,n_j=1$, exactly one direction implements the transfer, for either value of the spectator. Summing out that bit gives probabilities $f_j(1-f_i)/2$ and $f_i(1-f_j)/2$ for the two signs. The fixed points contribute zero. Define

$$
 \eta_e=\ell_i-\ell_j,\quad \delta_e=f_j-f_i,\quad
 \sigma_e=f_i+f_j-2f_if_j=\delta_e^2+f_i(1-f_i)+f_j(1-f_j),
 \quad t_e=\frac{\delta_e}{\sigma_e}=\frac{q_i-q_j}{q_i+q_j}.
$$

Here $e=(23),(31),(12)$. Direct addition and subtraction of the probabilities gives

$$
 \mu=\tfrac12\sum \delta_e\eta_e,\quad M_2=\tfrac12\sum\sigma_e\eta_e^2,\quad
 S=\tfrac12\sum\delta_e(x_i-x_j)=\sum\sigma_e t_e\operatorname{artanh}t_e.
$$

Indeed $(1+t_e)/(1-t_e)=q_i/q_j$. This proves (11), (12), (22), (B15) for work, including the continuous value $\sigma_e=2f_i(1-f_i)$ for a tied pair. The factorial moment $\mathbb E[n_i(n_i-1)]$ vanishes as required by (B22)–(B24). Each entropy term is nonnegative. Their sum vanishes precisely when the three occupations coincide, which would give $\mu=0$.

The ratio of the conditional forward and reversed path probabilities is $p(n)/p(m)=e^\Sigma$. Each labeled path in the fair experiment has probability $\tfrac12\prod_i q_i^{1-n_i}/(1+q_i)$. The eight input strings and two labels, normalization and the moment identities are checked directly in [Paths.lean](lean/Tur/Paths.lean). With a biased coin, a same-coin comparison **including** label reversal would add $\pm\log(\theta/(1-\theta))$ to the likelihood logarithm, with mean shift $(2\theta-1)\log(\theta/(1-\theta))$. At a pure coin the reverse label is absent. Below we keep the entropy from the conditional laws.

For comparison with the source, off a tied pair put $g_{ij}=x_{ij}\coth(x_{ij}/2)$. This channel factor is distinct from the inverse $g(S)$. In (22) each contribution $g_{ij}\langle W_{ij}\rangle^2/\langle\Sigma_{ij}\rangle$ equals $\sigma_{ij}\eta_{ij}^2/2$ by cancellation. Use the latter form at ties. Equations (B22)–(B24) have factorial coefficient zero for bits. This removes the explicit term in the channel bound, while the variance of the mixture still includes the squared difference of directional means.

To check (B16)–(B20) separately, let $K_0=\sum|\delta_e|=2(\max f_i-\min f_i)<1$. For nonzero mean, Jensen with weights $|\delta_e|/K_0$ gives $\Pi\le K_0\tanh(S/K_0)\le\tanh S$ by concavity. At a common finite reference $x_*$, put $V_*=f(x_*)(1-f(x_*))$ and let all $x_i\to x_*$. Then $S\sim(V_*/2)\sum x_{ij}^2$ and $S-\Pi\sim(V_*/24)\sum x_{ij}^4$, using the mean value theorem for each difference and the cubic term of tanh. Since $\sum x_{ij}=0$, $\sum x_{ij}^4=(\sum x_{ij}^2)^2/2$. Hence $2/\Pi-1=2/S+1/(6V_*)-1+o(1)$. This local statement uses the actual $S$. The general exchange benchmark has constant $-2/3$, whereas $\mathcal B(S)$ has constant $-1/3$. These estimates cannot replace the projected global comparison.

For the tied example $q=(2,2,8),\epsilon=(3,2,1)$, edge 12 contributes $2/9$ to $M_2$ despite zero mean. The raw mean, second moment and ratio are $-1/3,31/27,28/3$. Dropping this contribution would give $25/27$. The fixed mass is $11/27$ and zero-entropy mass $17/27$.

## 2. The current plane

Write $(v,w)_\sigma=\sum\sigma_e v_e w_e$. The admissible edge vectors comprise the plane $\sum\eta_e=0$. One potential can be set to zero and the other two recovered from the differences. Its normal in this metric is $v_e=1/\sigma_e$. Put

$$
 t^\perp=t-\frac{\sum t_e}{\sum1/\sigma_e}v,\qquad
 \Pi=\sum\sigma_e t_e^2,\qquad Q=\|t^\perp\|_\sigma^2=\Pi-\frac{(\sum t_e)^2}{\sum 1/\sigma_e}.
$$

Since $(\eta,v)_\sigma=0$, Cauchy–Schwarz gives

$$
 C=\frac{2\mu^2}{M_2}=\frac{(\eta,t^\perp)_\sigma^2}{\|\eta\|_\sigma^2}
 \le Q,\qquad \mathcal R=2/C-1.
$$

This proves $Q>0$ for nonzero mean, and equality in $C\le Q$ means $\eta$ is a nonzero multiple of $t^\perp$. The proof allows all real site potentials, so imposing physical gap and temperature constraints cannot invalidate the lower bound.

For an edge vector ordered as above, choose $\ell=(0,-\eta_3,\eta_2)$. This realizes any zero-sum vector. At specified $x_1=x_2\ne x_3$ alignment for work would force $\epsilon_1=\epsilon_2$ and equal inverse temperatures, so a free-potential optimum can exceed the attainable precision under strict ordering. Neither the site energies nor the three $t_e$ must sum to zero. Reversal oddness for $a\cdot n+b\cdot m$ on one-excitation exchanges requires $(a+b)_i+(a+b)_j=0$ on each pair, hence $a+b=0$. A counterexample to allowing raw occupations is $q=(2,3,4),\epsilon=(3,2,1),J=\sum n_i$, with mean $47/60$, variance $2051/3600$, and ratio $2051/2209<1$. This is an even current.

The triangle contains every pair. A common permutation of terminals permutes the three edges and, for an odd permutation, reverses all signs. Thus $Q,S$ and the even kernel below are invariant. This permits sorting the dimensionless gaps after elimination. There is no constraint that $\beta$ and $x$ be simultaneously sorted. Put $z_i=1-2f_i=(q_i-1)/(q_i+1)$. Then $\sigma_{ij}=(1-z_i z_j)/2$, $t_{ij}=(z_i-z_j)/(1-z_i z_j)$.

## 3. A rational comparison on a compact interval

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

Here $T$ denotes the sum of the two coordinate factors. We write $R_{\rm var}=\mathcal R$ for the relative variance. We have $D<h^2$ since $h^2-D=(1-b^2)(1-c^2)>0$.
The three affinities and weights become

$$
 t=((b-c)/h,c,-b),\qquad \sigma=\gamma(h,m,n).
$$

In particular, $2L\ge T\ge2$, with $0<\gamma T\le 1-a^2$. These formulas keep zero-affinity edges without a division by an affinity.

### Eliminate the common affinity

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

### One concave quadratic and two endpoint checks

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

This proves (1), including $u=1$ when $y<h^2$. Since $T=m+n$ and $\sigma=\gamma(h,m,n)$, the retained scale is

$$
 \Lambda=\sigma_2+\sigma_3=\gamma T=1-\tfrac12z_1(z_2+z_3)\le1-a^2,\qquad Q/\Lambda=W_*<1 .
$$

The preceding calculation bounds the middle expression before any loss of this scale. In particular

$$
 K(u)\ge \frac{Q}{1-uQ/\Lambda}\ge\frac{Q}{1-uQ},\qquad 0\le u\le1.
$$

The last inequality is strict for $u>0$ and $a>0$. This pointwise estimate is sufficient for the physical comparison. No converse is required. For $b=c>0$ the active biases are $c,-c$ and their weights sum to $\Lambda$. Thus $Q=\Lambda c^2$ and the first inequality is an equality. Alignment requires equal potentials on the repeated pair and a different value on the remaining site.

Substitute $u=r^2$ and integrate with respect to **$r$** on $[0,1]$. The primitive of $v^2/(1-r^2v^2)$ is $v\operatorname{artanh}(rv)$, including $v=0$. Since all $|t_i|<1$ and $0<Q<\Lambda\le1$, the denominators stay positive up to both endpoints. It follows that

$$
 S\ge\Lambda H(Q/\Lambda)\ge H(Q),\qquad
 \mathcal R\ge\frac{2}{\Lambda\tanh^2 g(S/\Lambda)}-1 .
$$

Indeed $H(v)=Y\tanh Y$ at $Y=\operatorname{artanh}\sqrt v$. The function $Y\tanh Y$ starts at zero, has derivative $\tanh Y+Y/\cosh^2Y>0$ for $Y>0$, and diverges. Hence the positive root is unique. For finite physical $x_i>0$, strictness on the interior of the integration interval gives $C\le Q<T_S=\tanh^2g(S)$, so $R_{\rm var}=2/C-1>\mathcal B(S)$.

### A uniform penalty away from the boundary

For $0<t<1$ write

$$
 D_*(t)=\frac{1}{t^2}-\frac{1}{t\operatorname{artanh} t},\qquad
 F(t,d,r)=\frac{(1-dt^2)(r^2-d)}{1-r^2t^2}.
$$

The following square identity holds for $0\le s\le t<1$,

$$
 F(t,d,r)-F(s,d,r)=
 \frac{(t^2-s^2)(r^2-d)^2}{(1-r^2s^2)(1-r^2t^2)}.
$$

The integral of $F(t,d,r)$ over $0\le r\le1$ is
$(1-dt^2)(D_*(t)-d)\operatorname{artanh}(t)/t$.
Indeed, write the fraction $(r^2-d)/(1-r^2t^2)$ as
$((1-dt^2)/(1-r^2t^2)-1)/t^2$.
At $t=0$ the integral is $1/3-d$.
Choose $d=D_*(t)$. The integral at $t$ vanishes and
$1-ds^2>0$ since $d<1/t^2$. Comparing first with zero and
then with $s>0$ proves $D_*(t)\ge1/3$ and
$D_*(t)\ge D_*(s)$, strictly when $s<t$.
For $s=\tanh g(S)$, $t=\tanh g(S/\Lambda)$, the terms in $1/S$
cancel and the difference between the scaled and original bounds is

$$
 2\left[(\Lambda^{-1}-1)D_*(t)+D_*(t)-D_*(s)\right]
 \ge \tfrac23(\Lambda^{-1}-1).
$$

Since $\Lambda\le1-\tanh^2(x_1/2)$, this proves
the additive penalty

$$
 \mathcal R-\mathcal B(S)\ge\tfrac23(\Lambda^{-1}-1)\ge\tfrac23\sinh^2(x_1/2).
$$

The factor governing distance to the boundary depends only on the thermal parameters. The coefficient $2/3$ cannot increase
uniformly. Fix $x_1>0$, let $x_2=x_3\downarrow x_1$, and
use an aligned site current. Then $D_*(t),D_*(s)\to1/3$
by the expansion of $\operatorname{artanh}$, and $\Lambda\to1-z_1^2<1$.
For work one may first approach alignment at each fixed triple with
$\epsilon=(2,1+v,1)$, $v\downarrow0$, maintaining strict
temperature order.

## 4. Sharpness and rigidity

Consider the effective two-terminal exchange of an energy difference $e\ne0$ across dimensionless gaps $v,v+u$ with $u>0,v\ge0$. Duplicating either site with the same potential gives two identical active terms in the three-edge formulas. With $\delta=f(v)-f(v+u)$, choose the sign of $e$ so that the mean is $e\delta$. The second moment is $e^2\delta\coth(u/2)$. Hence

$$
 S=u\delta,\qquad \mathcal R=\frac{u\coth(u/2)}{S}-1,\qquad
 \delta\le\tfrac12\tanh(u/2).
$$

The inequality follows since $-f'(v)=1/(4\cosh^2(v/2))$ decreases, with the maximum difference at $v=0$. Thus $u\ge 2g(S)$. The derivative of $u\coth(u/2)$ has the sign of $\sinh u-u>0$. This derives precisely the infimum in (B26).

For fixed $S>0$ and any $v\ge0$ let $u(v)$ solve $u[f(v)-f(v+u)]=S$. The left side is continuous and strictly increasing from zero to infinity for $u>0$, with positive derivative. By bracketing $2g(S)$ between nearby values and using continuity in $v$, $u(v)\to2g(S)$ as $v\downarrow0$. Two families of physical work machines are

$$
\begin{array}{ll}
 x=(v,v,v+u(v)), &\epsilon=(2+v,2,1),\\
 x=(v,v+u(v),v+u(v)), &\epsilon=(2,1+v,1).
\end{array}
$$

In each row $\beta_i=x_i/\epsilon_i$ are positive and strictly increasing for small positive $v$. The two equal $x_i$ ensure that $S$ is exactly the prescribed value. The potentials on the repeated pair converge to a common value distinct from the singleton's, giving a nonzero limiting mean. This proves sharpness by continuity.

Let $A_\eta=C/Q$ be the squared cosine between $\eta$ and $t^\perp$ in the weighted norm. The exact decomposition

$$
 R_{\rm var}-(2/T_S-1)
 =\frac{2(1-A_\eta)}{Q A_\eta}+\frac{2(T_S-Q)}{Q T_S} \tag{2}
$$

keeps the two equality requirements separate.

* For a fixed $0<S<\infty$ in the closure, $a=0$ is necessary. If $p>0,D>0$, the lower endpoint is strictly positive, hence the integral comparison is strict. The remaining possibilities are $b=0$ or $b=c$. Both give $Q=c^2,\ S=c\operatorname{artanh}c$. Equality in (2) additionally requires $A_\eta=1$, which is exactly proportionality of the energy differences to $t^\perp$. This criterion is for the closure, so an approach sequence can have nondegenerate parameters at each finite step.
* If $S\to S_0\in(0,\infty)$, the same criterion holds in the sense of distance to the two sorted triples $(0,0,t_0),(0,t_0,t_0)$ with $t_0=\tanh g(S_0)$, together with $A_\eta\to1$. To see necessity, if $Q$ stays bounded below then $\gamma T\le1-a^2$ bounds $a$ away from 1. With this restriction, $c\to1$ would make $S$ diverge on edge $(31)$. Subsequence compactness and continuity now give the claim.
* If $S\to\infty$, then $T_S\to1$. Equality in the limit is equivalent to $Q\to1$ and $A_\eta\to1$. The estimates $\gamma T\le1-a^2$ and

$$
 1-p-\alpha D=\frac{hp(2+h)}{2(1+2h)}+\alpha(h^2-D)
$$

force $a\to0$ and every limit point of $(b,c)$ to be $(0,1)$ or $(1,1)$. Conversely, either limit gives $Q\to1$ directly from the formula in the ordered-coordinate calculation, whose denominator $L+hT$ remains positive. In sorted $z$ coordinates the set is $\{(0,0,1),(0,1,1)\}$.
* If $S\to0$, the relative ratio to the floor tends to 1 exactly when $c\to0$ and $A_\eta\to1$. Indeed $\sum \sigma t^2/S$ is the entropy-weighted mean of $t/\operatorname{artanh}t$. The outer edge $(31)$ has $|t|=c$ and contributes at least one third of $S$, since both its absolute occupation difference and its absolute affinity are largest. Thus $Q/S\to1$ requires $c\to0$. For the converse and the stronger additive statement, put $\rho=1-a^2,\ X=b^2+c^2-bc$. Uniformly for $0\le b\le c\to0$, one has

$$
 S=\rho X(1+O(c)),\qquad S-Q=\tfrac{\rho}{3}X^2(1+O(c)).
$$

Here $\sigma_e=\rho(1+O(c))/2$ and $\sum_e t_e^4=2X^2+O(c^6)$. The projection loss is $O(\rho c^6)$ since $\sum_e t_e=(b-c)p/h$, and $X\ge 3c^2/4$. Expanding $t\operatorname{artanh}t=t^2+t^4/3+O(t^6)$ proves the estimates. As $T_S=S-S^2/3+O(S^3)$, the second term of (2) is $2(a^2+O(c))/(3\rho)$. Consequently the **additive** gap tends to zero exactly when $a,c\to0$ and $1-A_\eta=o(S)$. These asymptotic arguments form part of the written proof.

At fixed $S>0$ the full condition in unsorted coordinates is convergence in distance of $(x,\eta/\|\eta\|_2)$ to the finite set

$$
 x\in\operatorname{Perm}\{(0,0,U),(0,U,U)\},\qquad
 \eta/\|\eta\|_2=\pm t(x)/\|t(x)\|_2,\qquad U=2g(S).
$$

Indeed $z_i=\tanh(x_i/2)$ is invertible on the bounded domain left after excluding escape to infinity. There the weights are bounded away from zero. The normalized edge vector lies on a compact circle and $t^\perp=t\ne0$ at each equality point. Equality in the weighted Cauchy–Schwarz inequality at every subsequential limit is precisely the stated sign condition. Conversely the ratio is continuous there, since the normalized mean is nonzero. There is no finite positive-temperature, positive-gap equality case.

## 5. Changing the protocol

### Every unequal mixture breaks the bound at every prescribed entropy

Let $S_0>0$, $U=2g(S_0)$, and first consider
$x=(0,0,U)$. Put $\delta=1/2-f(U)$,
$s=\epsilon_3-\epsilon_1$ and $t=\epsilon_3-\epsilon_2$.
The forward and backward means are $\delta s$ and $\delta t$.
Both direction-specific entropy means are $\delta U=S_0$.
The two work coefficient vectors are $(s-t,t,-s)$ and $(s,t-s,-t)$. With $V_i=f_i(1-f_i)$, independence and $V_3+\delta^2=1/4$ give the same work second
moment in either direction,

$$
 M_2=\frac{(s-t)^2+s^2+t^2}{4}.
$$

Writing $s=v+w,\ t=v-w$ and $b_\theta=2\theta-1$, one obtains

$$
 \langle W\rangle_\theta=\delta(v+b_\theta w),\qquad
 M_2=\frac{v^2+3w^2}{2}.
$$

By Cauchy–Schwarz,
$(v+b_\theta w)^2\le(v^2+3w^2)(1+b_\theta^2/3)$.
For $v\ne0$ choose $w=b_\theta v/3$. This gives the exact
boundary optimum

$$
 \mathcal R_\theta(W)+1
   =\frac{\mathcal B(S_0)+1}{1+(2\theta-1)^2/3}.
$$

For any unequal weights the improvement is strict. To enter the
physical domain choose $v=-\operatorname{sgn}(b_\theta)$ and
$\epsilon_3=3$, so $\epsilon_1>\epsilon_2>0$. Put
$x=(a,a,a+u(a))$, with $u(a)$ the unique positive root defined above
at $S=S_0$. In either direction the mean entropy is exactly
$S_0$. The inverse temperatures are strictly ordered for small
$a>0$. The limiting mean is nonzero, so continuity preserves the
strict violation. This calculation optimizes the
specified boundary family. No global optimum for biased protocols
is needed for the contrast.

In fact, either sign of work and complete absence of ties are possible.
Take $v=1$ or $-1$, $w=b_\theta v/3$ and $\epsilon_3=3$.
Use $x=(a,2a,y)$ and the true mixed entropy function

$$
 G(a,y)=\sum_i f(x_i)
 [\theta(x_{i+1}-x_i)+(1-\theta)(x_{i-1}-x_i)] .
$$

At $a=0$, $G(0,y)=y[1/2-f(y)]$, so
$G(0,U)=S_0$ and
$\partial_yG(0,U)=\delta+Uf(U)(1-f(U))>0$.
The implicit function theorem supplies $y(a)\to U$ with
$G(a,y(a))=S_0$. All three gaps are positive and distinct for
$b_\theta\ne0$, with $2\epsilon_1-\epsilon_2=3-v(1+b_\theta)\ge1$.
Thus $\beta_1<\beta_2<\beta_3$ and $0<a<2a<y(a)$
for small positive $a$. The limiting mean
$\delta v(1+b_\theta^2/3)$ has the chosen sign.
Continuity preserves the sign and the strict violation. The
neighborhood may shrink as the bias tends to zero. This proves the asserted quantifiers.

The effect also occurs in a work-producing regime near equilibrium.
Fix $\epsilon=(3,2,1)$, $x_*>0$ and set

$$
 r=\theta(-1,-1,2)+(1-\theta)(-2,1,1),\qquad
 x_i=x_*+\tau r_i,\qquad \tau\downarrow0.
$$

Here $r$ is the mean of the two coefficient vectors of $n$ in
the work. With $V_*=f(x_*)(1-f(x_*))$, one finds

$$
 \langle W\rangle_\theta=-\tau V_*\|r\|_2^2+O(\tau^2),\quad
 \operatorname{Var}_\theta(W)=6V_*+O(\tau),\quad
 S_\theta=\tfrac32\tau^2 V_*\|r\|_2^2+O(\tau^3).
$$

Indeed the two work coefficient vectors have squared norm six,
and $-\sum_i r_i(r_{i\pm1}-r_i)=3\|r\|_2^2/2$ since
$\sum_i r_i=0$. The expansions follow from $f'(x_*)=-V_*$.
The ordering of the $\beta_i$ persists around $\tau=0$.
Using $\mathcal B(S)\sim 2/S$ and
$2\|r\|_2^2=9+3(2\theta-1)^2$ gives
$\mathcal R_\theta(W)/\mathcal B(S_\theta)\to3/(3+(2\theta-1)^2)$.

## 6. Rational witnesses and logarithm enclosures

For a cyclic shift by $d=\pm1$, the work is $\sum_i N_i(\epsilon_{i+d}-\epsilon_i)$, where the random input occupations are independent Bernoulli variables with means $f_i$. Its second moment is the squared mean plus $\sum_i f_i(1-f_i)(\epsilon_{i+d}-\epsilon_i)^2$. The coefficient of $x_i=\log q_i$ in the mean entropy production is $f_{i-d}-f_i$. Mix the **raw moments** with probabilities $\theta,1-\theta$ for $d=+1,-1$, respectively. These formulas follow by substituting $m_i=n_{i-d}$ and using independence. The exact path enumeration and independent moment checks are in `raw` and `physical` in [verify.py](verify.py).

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

Take $q=(2,4,16)$ and $\epsilon=(3,2,1)$. The two work coefficient vectors are $(-1,-1,2)$ and $(-2,1,1)$. Substitution gives

$$
 m_W=-(104+2\theta)/255,\quad M_2=(108-42\theta)/85,\quad
 S=(174-32\theta)(\log 2)/255.
$$

The following exact fractions are obtained by the preceding formulas.

| $\theta$ | $m_W$ | $M_2$ | $S/\log 2$ | $C=2m_W^2/M_2$ |
|---:|---:|---:|---:|---:|
| $1$ | $-106/255$ | $66/85$ | $142/255$ | $11236/25245$ |
| $9/10$ | $-529/1275$ | $351/425$ | $242/425$ | $559682/1342575$ |
| $3/4$ | $-211/510$ | $9/10$ | $10/17$ | $44521/117045$ |

In each row $0<C<1$, and the rational test $S<(S/\log2)\,7/10<C+C^2/3$ proves $T_S<C$. Indeed $\sqrt C\operatorname{artanh}\sqrt C>C+C^2/3$ by the positive series, and $\log 2<7/10$ by the stated upper bound. Hence the equal-mixture floor fails for the indicated probabilities. The first two rows already satisfy $S<C$.

The same physical parameters at $\theta=0$ give $\mathcal R(W)=17951/2704$ and at $\theta=1/2$ give $1234/245$. Both are above the curve, as certified by upper rational square roots and logarithm bounds in [`verify_contrasts`](verify.py). All five work means are negative. Existence at every bias allows the machine to depend on the bias.

### Independent channel coefficients

For $q=(1001/1000,8,14),\ \epsilon=(1,10,11)$, the unconstrained optimum is $\Pi=\sum_e\sigma_e t_e^2=487979352646/707622210955$. The physical work has $C=55841943481/81644591895$. With $r=519/625$, the logarithm bounds give

$$
 r^2<\Pi,\qquad
 S<2469/2500<r\operatorname{artanh}r.
$$

Here $S=(-24664\log(1001/1000)+10331\log 8+14333\log 14)/60030$.
In detail, the signed current with coefficients $t_e$ has mean and second moment $\Pi/2$. It cannot be represented by potentials since $\sum t_e\ne0$ for three distinct occupations. Its ratio $2/\Pi-1$ lies below $\mathcal B(S)$ because $\Pi>r^2>T_S$. Thus the independent-edge relaxation falls below the floor even though the physical work obeys it. This is an obstruction to dropping the plane constraint. An unconstrained edge current uses the signed active-edge label in the equal mixture, with zero assigned to a no-exchange trajectory.

Here $p_0=12568/30015<1/2$. The three ordered amplitudes of
$J_*=\tanh(\Sigma/2)$ are
$(-3/11,1857/2143,-6999/9001)$, summing to
$-38991429/212180573$. The counter records the unique signed
transfer on each path. There are no independent random trials on
different edges. Direct projection gives

$$
 Q=\frac{7658377016344}{11159368252345}<(83/100)^2
   <\tanh^2 g(S)<(519/625)^2<\Pi .
$$

For the additional lower comparison, the sum of
$|\delta_k| L_{48}(|t_k|)$ exceeds
$r U_{48}(r)$ at $r=83/100$, where $U_n$ is $L_n$ plus
the remainder bound in the logarithm bounds above. The strict ordering

$$
 \mathcal R(J_*)=2/\Pi-1<\mathcal B(S)<2/Q-1<\mathcal R(W)
$$

follows, with the last comparison obtained directly from the work
moments, $C(W)=55841943481/81644591895<Q$.

Even the higher-moment bound in Eq.~(20) of
Sammartino et al. falls short. By its Eq.~(C2) that bound is
$2/\Pi-1+\mathrm{FBA}$, where
$\mathrm{FBA}=(m_{F}-m_{B})^2/(4\langle W\rangle^2)$.
The directional work means are $23665/6003$ and $39328/10005$,
both positive, giving

$$
 \mathrm{FBA}=\frac{116281}{55841943481}
     <\frac{2}{(519/625)^2}-\frac{2}{\Pi}.
$$

For a work-producing example keep $q$ and choose gaps numerically
equal to $f_i$ in a common energy unit. They decrease as $x_i$
increase, so the inverse temperatures are strictly ordered. All edge
means are negative and
$\sum_i f_if_{i+1}=\sum_i f_if_{i-1}$ makes the two directional
means equal to $-153412891/900900225$.
Now $\kappa=1$, $\mathrm{FBA}=0$ and all three right sides
coincide at $2/\Pi-1$, below the floor. Work itself gives
$\mathcal R(W)=45270774116026799/23535515124977881$, above the floor.
These examples separate the three lower bounds from the work curve
without contradicting the work data in Fig. 3(b).

### Longer cycles

Already at four sites $1010\mapsto0101$ changes four occupations, so the single-active-edge argument is lost. Take $q=(5/4,31,3/2,63),\ \epsilon=(2,9,1,10)$, $\theta=1/2$. For five sites append $q_5=64,\ \epsilon_5=10$. Direct rational comparisons yield

| sites | $m_W$ | $M_2$ | $R_{\rm var}$ |
|---|---:|---:|---:|
| 4 | $12223/1920$ | $6884803/92160$ | $125990391/149401729$ |
| 5 | $158923/24960$ | $447540547/5990400$ | $21287696959/25256519929$ |

The strict order of inverse temperatures follows from $(5/4)^9<31^2,\ 31<(3/2)^9,\ (3/2)^{10}<63<64$. Both values are less than 1, whereas the floor exceeds 1 at every positive finite entropy production. For $N>5$ insert $N-5$ sites of gap 10 between the fourth and fifth sites with strictly increasing $q$ in $(63,64)$. All new internal work coefficients vanish in both directions. The two boundary sites of that block remain unchanged, so every $N\ge5$ has the same work moments as the five-site row. In the equal mixture the entropy production is half the sum of $(f_j-f_i)(x_i-x_j)$ over adjacent edges. This is positive and finite for every such cycle.

The four-site and padded examples consume work. In the four-site row the exact forward and backward means are $2281/360$ and $18421/2880$. The variance is $41996797/1228800$, and the coefficients of the logarithms of the four $q_i$ in $S$ are $(-485/1152,563/1440,-241/640,1171/2880)$. All 32 labeled probabilities are positive, ranging from $1/23040$ to $651/4096$. As an independent path check,
the full work distribution has the following integer weights in units
of $1/184320$.

$$
\begin{array}{c|rrrrrr}
 W & -16&-9&-8&-7&-1&0\\
 184320P(W)&30&477&1432&955&1810&58606\\ \hline
 W &1&7&8&9&16&\\
 184320P(W)&2326&23684&43718&20034&31248&
\end{array}
$$

For a simpler second example, choose $q=(4/3,27,5/3,55)$,
$\epsilon=(1,7,1,7)$. The ordering follows from
$(4/3)^7<27<(5/3)^7<55$. In either direction
$W=6(n_1-n_2+n_3-n_4)$, with mean $9/2$, variance $153/8$
and ratio $17/18$.

## 7. Sharp all-length infimum

For every fair cycle of length $N\ge2$, allowing all finite $S>0$, the relative work variance has infimum $1/\lfloor N/2\rfloor$. Each physical machine with nonzero mean is strictly above it.

We prove the lower bound even for a fair choice of any permutation
$\pi$ and its inverse, and any fixed real site potentials $E_i$.
Let $d_i=E_{\pi(i)}-E_i$, $v_i=f_i-f_{\pi(i)}$,
$A_i=V_i+V_{\pi(i)}$ and $k=\lfloor N/2\rfloor$.
Relabel the inverse stroke in the directional moment formulas. The mean and
variance of the mixture are

$$
 M=\tfrac12\sum_i d_i v_i,\quad
 V=\tfrac12\sum_i d_i^2 A_i + (m_+-m_-)^2/4 .
$$

Here $m_\pm$ are the two conditional means. The first sum in the
variance is positive if $M\ne0$. Weighted Cauchy–Schwarz gives

$$
 \frac{M^2}{V}\le\tfrac12\sum_i\frac{v_i^2}{A_i}
 \le\sum_i |v_i|< k .
$$

Indeed, $A_i>(f_i+f_{\pi(i)})/2\ge |v_i|/2$ since all
occupations are in $(0,1/2)$. The sum of the $v_i$ is zero.
Their positive and negative parts have equal total magnitude.
The smaller of the two counts is at most $k$, and each term in
that part has magnitude strictly below $1/2$. Doubling gives the
last strict inequality.

To attain the infimum in the limit for the cycle, take $L>1$
and $\beta_i=i/L$, with $\epsilon_i=1$ at odd sites and
$\epsilon_i=L^2$ at even sites. Every finite machine has ordered
inverse temperatures and finite positive entropy. After dividing work
by $L^2-1$, an odd-to-even edge contributes its input bit and an
even-to-odd edge contributes minus its input bit. For odd $N$
there is a single odd-to-odd edge of coefficient zero. Either direction
has $k$ odd donors. Their occupations approach independent fair bits,
while the even occupations go to zero. Thus the normalized work
converges in law and in its first two moments, by finite support, to
a binomial variable with parameters $k,1/2$. Its mean is $k/2$
and variance $k/4$. This proves the all-length claim, including
$N=2$ where both directions coincide. The construction lets entropy
grow. It makes no claim to the optimum at a given entropy for $N\ge4$.
