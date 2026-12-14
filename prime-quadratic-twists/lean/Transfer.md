# From an oriented CM sum to a class of primes

The argument of §§5–7 starts with one genus-character CM sum whose reduction has large two-primary order. It ends with a **single conjugacy class** on which each prime parameter yields at least one CM sum of infinite order. The orientation witnessing infinite order can vary with the prime. The character used to find the class is fixed.

The two steps meet in [`OrientedSeries.prime_class`](PrimeTwists/OrientedTransfer.lean). Character orthogonality first distinguishes the seed from every squarefree parameter for which all the sums are torsion. The Hecke recurrence then carries this distinction to primes. In between, the proof needs coefficients at integers with repeated prime factors. These coefficients have a lattice definition throughout.

## Two kinds of local data

Keep the notation $B=E^{(\varepsilon)}$, $N=N_B$, $A=|D|$ and $Dd=-Am$ of §2, with $d=\varepsilon m$. Let $m_0$ be the squarefree seed and $w_0$ the common root number on the prescribed squarefree twists. Write $M_0$ for the original prescription modulus. After choosing the detecting inert prime $\ell$, [`ExtendedClass`](PrimeTwists/Enlarge.lean) takes $M=M_0A\ell r_0$, with $m_0$ a unit nonsquare at the fresh prime $r_0$. [`exists_fresh_nonresidue`](PrimeTwists/Residues.lean) obtains this prime by quadratic reciprocity and Dirichlet's theorem. Write $S$ for the prime divisors of $M$.

For $n$ prime to $M$, let $\sigma(n)$ be its image in

$$
H_M=(\mathbb Z/M\mathbb Z)^\times\big/\big((\mathbb Z/M\mathbb Z)^\times\big)^2.
$$

An allowed index is a positive integer prime to $M$ with $\sigma(n)=s_{\ast}=\sigma(m_0)$. Reduction to divisors of $M$ recovers the original tests. It also makes $-An$ a unit square at every prime dividing $2N$ and a nonsquare unit at $\ell$. The choice of $r_0$ ensures $s_{\ast}\ne1$, so no square is allowed. The [cyclotomic action](PrimeTwists/Cyclotomic.lean) supplies $\chi:G_{\mathbb Q}\to H_M$ with open fibres and $\chi(g_p)=\sigma(p)$ for arithmetic Frobenius at $p\nmid M$.

A second group $U$ records the orientations $\mathbf r(x)$ of vectors of norm $An$. Its coordinates are the level scalars $2\alpha_p-1$ and the normalized tangent at $\ell$. For $2^e\parallel N$, the level coordinate uses modulus $2^{e+1}$. For a fixed index the [orientation choices](PrimeTwists/OrientationCube.lean) form a cube of dimension $k=1+\omega(N)$, where $\omega(N)$ counts distinct prime divisors. Write $\Omega(n)$ for this cube. Its independent sign changes in $U$ separate CM sums at a given index. The signature in $H_M$ will keep track of the index itself.

## What survives projection

For squarefree allowed $m$, the [oriented correspondence](PrimeTwists/OrientedCM.lean) identifies $Z(m,\beta)$ with the reduction of a genus-character sum up to one overall sign. Here the tangent selects one member of each conjugate pair, and the level labels select the ideal. [`PairedFamily.prime_points`](PrimeTwists/TransferAt.lean) retains the specified seed at the same place. An auxiliary odd prime $q$ of good reduction, chosen before $\ell$, fixes $\tau=v_2(\#B(\mathbb F_{q^2}))$. The [two reductions](PrimeTwists/Projected.lean) play separate roles. Reduction at $q$ is faithful on two-primary torsion. At $\ell$ the seed satisfies

$$
b_0=v_2\bigl(\operatorname{ord} Z(m_0,\beta_0)\bigr)>\tau+k+1.
$$

Choose a [cyclic projection](PrimeTwists/Projection.lean) $\Phi:B(\mathbb F_{\ell^2})\to\mathbb Z/2^a\mathbb Z$ preserving the order $2^{b_0}$ of the two-primary part of this value. When the CM sum for $\beta$ is torsion, $2^\tau\Phi(Z(m,\beta))=0$. Only complete sums enter this torsion bound.

[`ComplexAdic.equiv`](PrimeTwists/ComplexAdic.lean) fixes an abstract field isomorphism $\iota:\mathbb C\to\mathbb C_2$. Put $R=\mathcal O_{\mathbb C_2}$ and $J_j=2^jR$, viewed as closed $R$-submodules of $\mathbb C_2$. The additive inclusion of $\mathbb Z/2^a\mathbb Z$ in $\mathbb C_2/J_a$ preserves orders.

For $\psi:U\to R^\times$ let $C_\psi(n)$ denote the coefficient at $An$ of the weighted ternary series. For the supersingular pair $s$ let $w_s$ be its automorphism count and $P_s$ its image under the reduced parametrization. The corresponding lattice $L_s$ contributes with multiplier $(2c_{\ast}/w_s)b_s$, where $b_s$ is the least representative of $\Phi(P_s)$ and $c_{\ast}=\operatorname{lcm}_s(w_s/2)$.

The [orbit count](PrimeTwists/OrbitCoefficients.lean) uses the stabilizer of order two. Each orbit has $w_s/2$ vectors, so the integer factor $2c_{\ast}/w_s$ leaves $c_{\ast}$ copies of the signed point after projection. Thus [`ShellData.congruence`](PrimeTwists/ShellSeries.lean) gives, for squarefree allowed $m$,

$$
C_\psi(m)\equiv c_{\ast}\sum_{\beta\in\Omega(m)}\psi(\beta)\Phi(Z(m,\beta))\pmod{J_a}.
$$

[`exists_character_detector`](PrimeTwists/Detection.lean) extends each sign pattern on the independent flips to an ambient character of two-power order. Multiply each congruence at the seed by the inverse character value at $\beta_0$ and sum over the patterns. Orthogonality isolates $c_{\ast}2^k\Phi(Z(m_0,\beta_0))$. Since $c_{\ast}\mid6$, this still survives multiplication by $2^\tau$. In particular one $\psi$ gives a sequence

$$
f(n)=2^\tau C_\psi(n)
$$

with $f(m_0)\notin J_a$ and $f(m)\in J_a$ at every squarefree allowed $m$ where all the CM sums are torsion.

## One weight-two character

[`Lattices.coeff_eq`](PrimeTwists/LatticeMatch.lean) identifies the actual vectors before orbit counting. The weight on $L_s$ is $\omega_s(x)\psi(\mathbf r(x))$, extended by zero unless $Q_s(x)=An$ with $n$ allowed. The [support condition](PrimeTwists/ShellSupport.lean) tests the undivided norm modulo $AM$, retaining the exact divisibility at each $r\mid A$. Multiplication of a vector by an integer prime to $M$ preserves support because its norm changes by a square. The [torsion-plane signs](PrimeTwists/LocalWeight.lean) scale by $\chi_D$ and the coordinates scale diagonally. Transporting the weights to $\mathbb C$ by $\iota^{-1}$ gives the [scalar character](PrimeTwists/SignAssembly.lean) $\eta(u)=\chi_D(u)\iota^{-1}(\psi(u))$, where $u$ enters $U$ diagonally. Pairing $x$ with $-x$ shows that the detected nonzero coefficient forces $\eta(-1)=1$.

Let $F$ be the resulting complex series, with $F[An]=\iota^{-1}(C_\psi(n))$ in coefficient notation. Multiplication by $\vartheta(AMz)$ adjoins the orthogonal line of Gram entry $2AM$. Take $L$ to be $AM$ times the product of the orientation moduli. For each resulting rank-four lattice $V$, the quotient $V/LV$ is an isotropic subgroup of the discriminant group of $LV$. [`LatticeTheta.weighted_slash`](PrimeTwists/LatticeTheta.lean) uses the coset transformation and compares its Gauss scalar with that of the zero coset at $z=i$, where the unweighted theta series is positive. The upper left entry of the modular substitution permutes the classes. Its inverse acts by the lower right entry $d$, giving the factor $\eta(d)$.

The ternary [Gram determinants](PrimeTwists/GramData.lean) have one rational square class. The period lattice has discriminant $L^8(2AM)\det G_s$, so [`supported_modular`](PrimeTwists/TernaryTheta.lean) gives $W=F\vartheta(AMz)$ in one weight-two character space. The level $P=2L^8(2AM)\prod_s\det G_s$ has prime support exactly $S$. Its character satisfies the following identity with the Kronecker symbol.

$$
\xi(d)=\eta(d)\left(\frac{(2AM)\det G_s}{d}\right)\qquad ((d,P)=1).
$$

The [Fourier expansion theorem](PrimeTwists/LatticeExpansion.lean) computes the complex Fourier coefficients before applying $\iota$. The isomorphism acts on finite sums at each index, so no continuity of $\iota$ is required.

## A strict threshold at the fixed index

Section 6 transfers the exact minimum valuation in a discretely valued field. The [formal argument](PrimeTwists/Filtration.lean) transfers the precision needed for detection. Since the $f(n)$ are integral and $f(m_0)\notin J_a$, there is a first $j+1\le a$ at which some allowed coefficient leaves the filtration. All belong to $J_j$. This works even though the valuation of $\mathbb C_2$ is nondiscrete.

For allowed $n$, pairing opposite terms in the unary series gives

$$
2^\tau\iota(W[An])=f(n)+2\sum_{h\ge1,\ Mh^2<n}f(n-Mh^2).
$$

Equality $Mh^2=n$ is impossible by parity. Each positive shifted index is still allowed since it has the same residue modulo $M$. The factor two therefore puts the correction in $J_{j+1}$. The scaled product coefficient lies outside $J_{j+1}$ exactly when $f(n)$ does. At such indices the normalized valuation of $f(n)$ lies in $[j,j+1)$.

[`modular_rows`](PrimeTwists/Modular.lean) decomposes $W$ into finitely many coefficient sequences $W_i$ from [cuspidal translates](PrimeTwists/Cuspidal.lean) and [Eisenstein series](PrimeTwists/Eisenstein.lean), including $E_2(z)-dE_2(dz)$ for the trivial pair and $1<d\mid P$. Each row includes its complex scalar. At $p\nmid M$ it satisfies the prime Hecke relation even at indices already divisible by $p$.

The [weight-two representation theorem](Deligne.md) supplies continuous two-dimensional representations of normalized cuspidal newforms with the prescribed Frobenius polynomials. Lean constructs integral bases by maximizing the determinant norm among tuples of translates of standard basis vectors and applying Cramer's rule. The [Eisenstein representations](PrimeTwists/EisensteinRep.lean) are $\alpha\oplus\chi_{\mathrm{cyc},2}\beta$ for $\alpha\beta=\xi$. Every $\rho_i$ has determinant $\iota(p\xi(p))$ at $g_p$ for $p\nmid M$. [`common_determinant`](PrimeTwists/RowTransfer.lean) deduces agreement everywhere by continuity and Chebotarev. Any disagreement would persist on an open conjugation-invariant set containing a Frobenius away from $S$. Write $\delta$ for the common determinant and $T(g)$ for the tuple of traces.

Form the integral tuple $a(n)$ multiplicatively from the prime-power recurrence with trace $T(g_p)$ and determinant $\delta(g_p)$. Since $(n,A)=1$, [`IsHeckeRow.fixed_index`](PrimeTwists/RowSpectrum.lean) gives $\iota(W_i[An])=\iota(W_i[A])a_i(n)$ for every allowed $n$. Thus $2^\tau\iota(W[An])=\mathcal L(a(n))$ for the $R$-linear functional

$$
\mathcal L(x)=2^\tau\sum_i\iota(W_i[A])x_i.
$$

This uses Hecke operators only away from $S$, even when $A$ shares factors with the level. The functional takes values in $\mathbb C_2$, allowing denominators and zero row coefficients. The field isomorphism allows direct use of the complex decomposition without descending a linear system to a number field.

## From one trace to a conjugacy class

Multiplying the two-dimensional adjugate identity by $\rho_i(g)$ and taking traces gives the [tuple identity](PrimeTwists/Trace.lean)

$$
T(g)T(h)=T(gh)+\delta(h)T(gh^{-1}).
$$

The common determinant makes $\delta(h)$ a single scalar across the tuple. The elements $gh$ and $gh^{-1}$ have the same signature $\chi(g)\chi(h)$, even when $g,h$ do not commute. [`hecke_span`](PrimeTwists/Hecke.lean) inducts on the index using $a(pn)=T(g_p)a(n)-\delta(g_p)a(n/p)$, omitting the second term when $p\nmid n$. Deleting two copies of $p$ preserves the signature since $\chi(g_p)^2=1$. The induction permits the constant tuple $1$ only in the fibre of signature $1$. Since $s_{\ast}\ne1$, each allowed $a(n)$ lies in the $R$-span of single traces of signature $s_{\ast}$. In particular the induction never divides by $2$ to replace the constant tuple by half the trace of the identity.

Choose an allowed $n$ with $f(n)\notin J_{j+1}$. Then $\mathcal L(a(n))\notin J_{j+1}$. If all single traces in that span mapped into $J_{j+1}$, the same would hold for the tuple by $R$-linearity. [`Spectrum.trace_witness`](PrimeTwists/Spectrum.lean) therefore gives a $g$ with $\chi(g)=s_{\ast}$ and $\mathcal L(T(g))\notin J_{j+1}$. These two conditions define an open conjugation-invariant set by continuity of the finite linear combination and closedness of $J_{j+1}$. [`transfer_class`](PrimeTwists/Transfer.lean) takes an open normal subgroup small enough that the entire inverse image of the quotient conjugacy class lies inside this set. This avoids choosing a uniformizer or bounding the denominators of $\mathcal L$. [`OnClass.arithmetic`](PrimeTwists/Class.lean) realizes the quotient by restriction to a finite Galois extension.

For each unramified prime $p$ of this class outside $S$, the signature makes $p$ allowed. Now $a(p)=T(g_p)$ and hence $f(p)\notin J_{j+1}$. As $j+1\le a$ we have $f(p)\notin J_a$. The prime $p$ is squarefree, so [some corresponding CM sum in characteristic zero has infinite order](PrimeTwists/Geometry.lean). [`PairedFamily.prime_analytic`](PrimeTwists/Ranks.lean) applies the height criterion to this sum, reversing its use at the seed. The resulting nonzero derivative of $L(B^{(D)},s)L(E^{(p)},s)$ at $1$, together with the [opposite sign and minimal order](PrimeTwists/Family.lean) of the fixed factor, forces the variable factor to have analytic rank $(1-w_0)/2$. The low-rank input gives the algebraic rank and finiteness of the Tate–Shafarevich group.

[`ChebotarevClass.exact_density`](PrimeTwists/ClassDensity.lean) uses the [rational prime counts](PrimeTwists/Density.lean) to give the witnessing class density $|\mathcal C|/|\operatorname{Gal}(K/\mathbb Q)|$ relative to all primes. Here $\mathcal C$ is the conjugacy class in the witnessing extension $K/\mathbb Q$. The limit is unchanged by finitely many omissions. The [main theorem](Proof/Verified.lean) asserts containment of this class in the prescribed set of successful primes under its five stated hypotheses. The density of the entire set remains a separate question.

## Exact attainment by compactness

[`exact_prime_transfer`](Proof/Verified.lean) proves the stronger conclusion of Remark 6.2. This is a separate route through the transfer step. The theorem takes a convergent series $F$ and an actual modular form $W=F\vartheta(AMz)$ with its level and character. The [specialization of the representation theorem](Deligne.md) works for a given field embedding $\iota:\mathbb C\hookrightarrow\mathbb C_2$. No integrality or discreteness assumption on the coefficients of $F$ is needed.

Allow the shift $M$ to have extra prime factors. The [signature modulus](PrimeTwists/ExactSignature.lean) $m=8\prod_{p\in S,\ p\ne2}p$ divides $M$. Use $m$ for the exclusion and signature tests throughout. This keeps every allowed index in the comparison, including multiples of the extra primes. The nonsquare condition excludes the identity signature. Put $X(n)=\iota(F[An])$. In the preceding trace calculation drop the multiplier $2^\tau$ from $\mathcal L$.

The [spectral bound](PrimeTwists/Maximum.lean) is

$$
r=\max\bigl(\{0\}\cup\{|\mathcal L(T(g))|_2:\chi(g)=s_{\ast}\}\bigr).
$$

The signature fibre is closed in a compact group. The maximum exists because the trace functional is continuous. The closed ball of radius $r$ is an $\mathcal O_{\mathbb C_2}$-submodule. The integral trace span therefore gives $|\iota(W[An])|_2\le r$ at every allowed index.

[Strong induction](PrimeTwists/ThetaMaximum.lean) gives $|X(n)|_2\le r$. Indeed the difference $\iota(W[An])-X(n)$ equals twice a finite sum of $X(n-Mh^2)$ at strictly smaller allowed indices. The ultrametric inequality bounds this difference by $r/2$. A nonzero allowed coefficient forces $r>0$. Wherever the product coefficient has absolute value $r$, the original coefficient has that same absolute value.

Choose a maximizing $g$. Inside the fibre, the condition $|\mathcal L(T(x))-\mathcal L(T(g))|_2<r$ defines an open conjugacy-invariant neighbourhood on which the maximum persists. It contains the inverse image of a conjugacy class in a finite quotient. The corresponding good primes have $|X(p)|_2=r$. Thus the exact minimum of the valuation is attained on an entire Chebotarev class even in this nondiscrete setting.
