# Modularity and the genus-character derivative

The [general deduction](Proof/Verified.lean) uses two classical inputs.
`PrimeModularity` gives a normalized newform at the conductor with the
correct coefficient at each prime. `GrossZagier` supplies a rational
parametrization with a nonvanishing criterion for a class derivative.
Neither input is proved in this project. This chapter describes their
classical realizations, the normalizations, and the identification of
the genus sum on the two sides of the argument.

The [formal proof of nonvanishing](Moment.md) supplies the split
discriminant from modularity. The [algebraic proof of the rank sum](Descent.md)
and [the proof of finiteness](Selmer.md) use the parametrization and a genus
sum of infinite order. The main paper can instead cite classical
nonvanishing and low-rank theorems.

For each rational short Weierstrass equation $E$ write $N_E$ for its conductor,
$g_E$ for its normalized weight-two newform and $L_E(s)$ for the elliptic
$L$-function in arithmetic normalization, with all finite Euler factors.
Use $w(E)=w_E\in\{\pm1\}$ throughout, where

$$
\Lambda_E(s)=w_E\Lambda_E(2-s),\qquad
\Lambda_E(s)=\left(\frac{\sqrt{N_E}}{2\pi}\right)^s\Gamma(s)L_E(s).
$$

The [intermediate implication](PrimeTwists/Main.lean) separates
representation, geometry, analytic and low-rank inputs. The stronger
[proof for prescribed classes](Proof/FCRanks.lean) passes directly
from the transferred prime genus point to its analytic order, rank and
finiteness. It has no assumption about arbitrary curves of small analytic rank.

## Modularity at the exact level

The hypothesis [`PrimeModularity`](Proof/ModularData.lean) prescribes
only the prime coefficients at this level, including the bad primes. We
first explain the level and the trace convention.

[`EllipticModularity N`](PrimeTwists/FrickeSign.lean) asks, for every $E$,
that $N_E=N(E)$ be nonzero and that there exist a weight-two `Newform` $g_E$
at that level with trivial diamond character and

$$
a_n(g_E)=a_n(E)\quad(n\ge1).
$$

Here $a_n(E)$ is `E.model.LFunction n` and $a_n(g_E)$ is the coefficient of
$q^n$ in the width-one expansion at infinity. The main theorem fixes
$N(E)$ to be the absolute norm of `E.model.algorithmicConductor ℤ`.

**Conductor.** At $p$ the algorithm uses a minimal equation over
$\mathbb Z_{(p)}$ and the exponent

$$
f_p=v_p(\Delta_{\min})+1-m_p,
$$

where $m_p$ counts the irreducible components of the geometric special fiber
of the minimal regular model. [Tate’s algorithm, §§0, 7–8](https://wstein.org/Tables/antwerp/tate/)
identifies the fiber type and hence this count. The valuation and residue
tests agree over $\mathbb Z_p$. Minimality persists under completion, since a
$p$-adic change of variables lowering the discriminant could be approximated
by a rational one preserving integrality and the valuation of the scale factor.
The Ogg–Saito formula identifies $f_p$ with the conductor exponent, including
at $2$. See [Saito, Theorem 1 and Corollary 2](https://doi.org/10.1215/S0012-7094-88-05706-7)
and [Liu’s account of the elliptic case](https://www.math.u-bordeaux.fr/~qliu/Notes/Ogg-Saito.pdf#page=1).
Thus the norm is $\prod_p p^{f_p}$, even for a nonminimal input equation.

**Newness and coefficients.** Apply [Breuil–Conrad–Diamond–Taylor, Theorem A](https://math.stanford.edu/~conrad/papers/tswfinal.pdf#page=1)
in [form (2)](https://math.stanford.edu/~conrad/papers/tswfinal.pdf#page=3).
One needs a primitive form at the exact level. In particular, it matters
that the definition of eigenform there specifies Hecke operators away
from the level. Take the normalized primitive constituent. See
[Darmon–Diamond–Taylor, Definition 1.21 and Theorem 1.22](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=31).
The Galois representations agree by equality of traces outside a finite
set of primes. The determinants identify the character as trivial.
Comparing conductors and local factors, using auxiliary characteristic
different from each prime being compared, gives the level and the complete
finite series. See their [Proposition 3.20](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=92)
and [Propositions 1.53 and 1.56](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=47),
and [Carayol, §0.8](https://numdam.org/item/10.24033/asens.1512.pdf#page=4).
Rational isogeny preserves both conductor and series.

Regard the $\Gamma_0(N_E)$ newform as a form on $\Gamma_1(N_E)$. TauCeti’s
`HeckeRing.GL2.Newform` requires $a_1=1$, Hecke eigenvector equations at indices coprime to
$N_E$, and Petersson orthogonality to the oldspace. The diamond character is
trivial, so the Hecke equations here are those for $\Gamma_0(N_E)$. To check
orthogonality, average each oldform over the diamonds. This preserves its
pairing with $g_E$ by invariance of the Petersson product. On a level raise
$h(tz)$ from $M<N_E$ with $tM\mid N_E$, the diamonds act through reduction
of units modulo $M$. This reduction is surjective, so the average is a level
raise of a $\Gamma_0(M)$ form. Such forms pair to zero with $g_E$ by
classical newness. Indeed, on invariant forms the two Petersson pairings
agree up to a positive factor since $\Gamma_1(N_E)$ has finite index in
$\Gamma_0(N_E)$.

Equality of the finite $L$-functions gives equality of all positive
coefficients by uniqueness of Dirichlet series. In the elliptic series the
Euler factor is $P_p(p^{-s})^{-1}$, with

$$
P_p(T)=
\begin{cases}
1-a_pT+pT^2 & \text{good reduction},\\
1-T & \text{split multiplicative},\\
1+T & \text{nonsplit multiplicative},\\
1 & \text{additive}.
\end{cases}
$$

At a good prime $a_p=p+1-\lvert E(\mathbb F_p)\rvert$, using a minimal model.
At the other primes $a_p$ is $1,-1,0$, respectively. The
[reduced trace](Proof/LocalRecurrence.lean) counts the entire projective
cubic, including its singular point if present. Normalize the singular
cubic by the projective line. For a split node two rational points
coalesce, for a nonsplit node a conjugate pair becomes one rational point
and for a cusp the rational point count is unchanged. This gives
$p,p+2,p+1$ points respectively, hence precisely the three traces.
[The prime power recurrences](Proof/PrimeCoefficients.lean), with the
$U_p$ operator at the bad primes, and multiplicativity give every positive
coefficient in Lean. This deduction requires the exact level.

**Signs and continuation.** In weight two the normalized Fricke operator sends
$g(z)$ to $(N_E z^2)^{-1}g(-1/(N_E z))$. Its eigenvalue is $-w_E$ because
the Mellin transform contributes $i^2$. See [Gross–Zagier, IV §0, p. 268](https://wstein.org/papers/bib/Gross-Zagier_Heegner_points_and_derivatives_of_Lseries.pdf#page=45).

The Lean hypothesis leaves the signs unspecified. [The Fricke result for
newforms](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/ModularForms/Newforms/Fricke.lean#L221-L238)
gives an eigenvalue in $\{\pm1\}$ for the trivial character.
[`EllipticModularity.signs`](PrimeTwists/FrickeSign.lean) chooses its negative as
$w_E$, obtaining [`ClassicalModularity N w`](PrimeTwists/RankinNewform.lean).
Forgetting newness gives [`ModularInput`](PrimeTwists/Modularity.lean).
Lean constructs entire continuations and proves the functional equation on
$0<\Re s<2$. Its [completion](PrimeTwists/Pairing.lean) divides $\Lambda_E$
by the constant $\sqrt{N_E}/(2\pi)$. The predicate `Continues E f` requires
an entire function given by the actual Dirichlet sum on some right half-plane.
[`Continues.unique`](PrimeTwists/Pairing.lean) identifies each such function with $L_E$.
[`ClassicalModularity.root_iff`](PrimeTwists/FrickeSign.lean) shows that the
sign just constructed is the unique one for this functional equation.
All central orders and derivatives below use the finite part.

For a nonzero squarefree integer $b\equiv1\pmod4$ with $(b,N_E)=1$ put
$\chi_b(n)=\left(\frac b n\right)$, the Kronecker symbol. Lean proves the
[coefficient identity](PrimeTwists/TwistCoefficientsConductor.lean) and
the [root-number rule](PrimeTwists/RootFormula.lean)

$$
a_n(E^{(b)})=\chi_b(n)a_n(E),\qquad
w(E^{(b)})=w_E\chi_b(-N_E).
$$

The sign proof compares Fricke eigenvalues using the coefficients, allowing
the two forms to have different levels. It applies also to negative $b$.

## One split discriminant

The main paper uses classical nonvanishing here. The formal proof
establishes the needed assertion for elliptic curves by another argument.
To compare these routes, start with the published theorem.

For every curve $F$ and finite set $T$ in [`Seed.SplitNonvanishing`](PrimeTwists/PrimeSeed.lean), apply
[Bump–Friedberg–Hoffstein, pp. 543–544](https://wstein.org/papers/bib/bump-friedberg-hoffstein-nonvanishing.pdf#page=2)
to $g_F$ and the primes in $T$. These include $2$ and all primes dividing
$N_F$. For $w_F=-1$ their [theorem, part (i)](https://wstein.org/papers/bib/bump-friedberg-hoffstein-nonvanishing.pdf#page=3)
gives a simple central zero. For $w_F=1$ part (ii) gives a nonzero central
value. The sign here is that of $F$ **before** twisting.

In both cases the theorem supplies a real quadratic field of fundamental
discriminant $b>1$. Splitting at $2$ gives $b\equiv1\pmod8$, hence $b$ is
odd and squarefree. Splitting at the other primes gives exactly the remaining
tests in [`localClass T 1 b`](PrimeTwists/Silverman.lean). Since $(b,N_F)=1$,
the twisted coefficients $a_n(g_F)\chi_b(n)$ are those of $F^{(b)}$.
[The central-order argument](PrimeTwists/PrimeSeed.lean) uses the sign
and functional equation. In sign $-1$ the value is forced to vanish, so
a nonzero derivative gives a simple zero. Uniqueness of continuation
allows any choice of the elliptic series.

For the version proved in Lean, [Moment.nonvanishing](Proof/Moment.lean)
takes elliptic modularity and returns the required split twist.
[The double Dirichlet series](Moment.md) proves that assuming failure at
every eligible $b>1$ forces an impossible local bound on a second moment.
Only one such $b$ is needed for each $F,T$.

## The class derivative and its parametrization

[`GrossZagier`](Proof/ECClassical.lean) asks for one
[`Parameter`](Proof/ECCharts.lean) for each $B$ such that
`ClassDerivative` holds. Given a based nonconstant modular parametrization
$\varphi_B:X_0(N)\to B$ over $\mathbb Q$, send $(W,T)$ to its value
on $(W,\langle T\rangle)$ if $T$ has order $N$, and to the identity
otherwise. This is invariant under isomorphisms and changes of generator.
The rational parametrization is supplied by modularity, allowing composition
with an isogeny to $B$. See [Gross–Zagier V §2](https://wstein.org/papers/bib/Gross-Zagier_Heegner_points_and_derivatives_of_Lseries.pdf#page=87).

The definition asks for polynomial charts. Here is why they are available.
In the seven coordinates consisting of the five Weierstrass coefficients and
the coordinates of $T$, take the reduced locally closed scheme of nonsingular
equations with a point of exact order $N$. For $N>1$ impose the equation and
the vanishing of the squared division polynomial at $N$, inverting the
discriminant and all the squared division polynomials at smaller positive
indices. For $N=1$ take the identity section, recorded by two zero entries.
This is the [locus used in the code](Proof/ECPairLocus.lean).
The multiples of the section from $0$ through $N-1$ are pairwise disjoint
and form a cyclic subgroup scheme. The coarse moduli morphism to $Y_0(N)$
is defined over $\mathbb Q$, including at the points with extra
automorphisms. See [Diamond–Im, §8.2](https://wstein.org/edu/Fall2003/252/references/diamond-im/Diamond-Im-Modular_forms_and_modular_curves.pdf#page=17).

Compose with $\varphi_B$. Cover the source by basic opens $D(s)$ over
$\mathbb Q$ mapping into individual projective coordinate charts of $B$.
On each such open clear a common denominator from the three homogeneous
coordinates, increasing the power of $s$ if necessary. Multiply all three
once more by $s$ so the triple vanishes on its complement in the source.
Clear rational scalar denominators. Every nonzero triple now gives the
required point, and every pair has at least one nonzero triple. This works
also at the identity of the target and for complex equations with
transcendental coefficients. The verified
[passage to other characteristics](Periods.md) starts with just this
characteristic-zero condition.

### The points and the quantifiers

Fix $B$, set $N=N_B$, and take a [`HeegnerPair`](PrimeTwists/CMInput.lean)
$(D,d)$. The factors are coprime squarefree integers congruent to $1\bmod4$,
with $|D|>2$, $|d|>1$ and $\Delta=Dd<-4$. Thus $\Delta$ is a fundamental
discriminant. Write $K=\mathbb Q(\sqrt\Delta)$, taking the root of positive
imaginary part. The local conditions give $\Delta\equiv1\pmod8$ and
splitting of every prime dividing $N$ in $K$. In particular $(N,\Delta)=1$.

Fix an embedding $\overline{\mathbb Q}\hookrightarrow\mathbb C$ and
the parametrization just chosen. Allow every ideal $\mathfrak n$ with
$\mathcal O_K/\mathfrak n\simeq\mathbb Z/N\mathbb Z$. For each such ideal
take the full group $J=\operatorname{Pic}(\mathcal O_K)$ and all choices
of integral representatives $\mathfrak a_i$ prime to $2N\Delta$ with
$\mathfrak a_1=\mathcal O_K$. Keep $\mathfrak n$ fixed within the sum

$$
\begin{aligned}
f_i &= \varphi_B\bigl([\mathbb C/\mathfrak a_i
       \longrightarrow \mathbb C/(\mathfrak a_i\mathfrak n^{-1})]\bigr),\\
\kappa(i)&=\chi_D(\mathrm N\mathfrak a_i),\qquad
Y=\sum_{i\in J}\kappa(i)f_i .
\end{aligned}
$$

The formal hypothesis allows either embedding of $K$ and arbitrary
integral ideals in their classes. A quotient $q:\mathcal O_K\to
\mathbb Z/N\mathbb Z$ specifies $\mathfrak n=\ker q$. The subgroup
cut out by $\mathfrak n$ on the torus of $\mathfrak a_i$ is
$\mathfrak a_i\mathfrak n^{-1}/\mathfrak a_i$, of order $N$.
Thus the condition on a point of order $N$ in `ClassDerivative` specifies
the entire desired cyclic subgroup. Scaling the ideal, changing its
period basis or changing the generator preserves the image. Conjugating
changes the CM type and conjugates the level ideal. The formula allows
every one of these orientations, including independent choices at distinct
prime powers. One embedding and quotient are fixed for a whole sum.

[`common_images`](Proof/ECClassical.lean) uses actual complex tori with these
periods and level points to produce a system of algebraic images. The code
proves that the very same system satisfies the reduction law and the
derivative criterion. The [algebraic argument](Geometry.md) and
[period construction](Periods.md) give the details.

The [square-root actions](PrimeTwists/Quadratic.lean) `qD` and `qd` have
characters $\chi_D,\chi_d$ on $G_{\mathbb Q}$. Their common restriction
$\psi$ to $G_K=\ker(\chi_D\chi_d)$ cuts out $F/K$, where
$F=\mathbb Q(\sqrt D,\sqrt d)$. For a rational prime $p$ splitting in $K$ outside a finite exceptional
set, [CM reciprocity, Gross–Zagier II §1](https://wstein.org/papers/bib/Gross-Zagier_Heegner_points_and_derivatives_of_Lseries.pdf#page=12)
translates every image by the class of a prime above $p$ or its inverse.
Either class contains an integral ideal of norm $p$. This is the
[`SplitAction` law](PrimeTwists/CMReciprocity.lean), proved for these
images via reduction at split primes in [`ECSpecialization`](Proof/ECSpecialization.lean). The action on the
weighted sum is a deduction. Lean proves that the class character agrees
with $\chi_D$ on the chosen prime-to-$D$ norms and at each such prime.
[Chebotarev on the finite set of images](PrimeTwists/CMFrobenius.lean)
then gives the translation rule with sign $\psi(g)$ for every $g\in G_K$.
Consequently $gY=\psi(g)Y$. One may take the point over $F$ for
`height.point` and the inclusion of $F$ into $\overline{\mathbb Q}$ for
`hsum`. The individual images may require the Hilbert class field.

The [intermediate height statement](PrimeTwists/RankinHeight.lean) uses
the collection $C$ obtained from these images. It applies to
**every** such $B,D,d,Y$ admitted by $C$. It takes three facts proved in Lean about $\psi$.
These are [unramifiedness](PrimeTwists/GenusUnramified.lean) at finite places,
[surjectivity](PrimeTwists/GenusNontrivial.lean) onto $\{\pm1\}$ and
the [induction isomorphism](PrimeTwists/GenusInduction.lean)
$\operatorname{Ind}_{G_K}^{G_{\mathbb Q}}\psi\simeq\chi_D\oplus\chi_d$.

Given an entire function $R$ represented on some right half-plane by the
Dirichlet series of [`Rankin.byIdeals`](PrimeTwists/RankinHeight.lean),
the hypothesis asks for a scalar $c\in\mathbb C^\times$ with

$$
R'(1)=c\,\widehat h_{\mathrm{Lean}}(Y).
$$

The series uses the very same quadratic field, ideal class group and
character as the CM sum. The point $Y$ can be defined over a larger field.
The construction of $R$ with the required expansion is part of the proof.

### Which Rankin series occurs

For $n\ge1$, [`normSign` and `genusNumber`](PrimeTwists/RankinGenus.lean) are

$$
\epsilon_p =
\begin{cases}
\chi_d(p) & p\mid D,\\
\chi_D(p) & p\nmid D,
\end{cases}
\qquad \eta(n)=\prod_{p^e\parallel n}\epsilon_p^e,
$$

$$
r(n)=\eta(n)\,\#\{\text{integral ideals }\mathfrak a\subseteq\mathcal O_K
      \mid \mathrm N\mathfrak a=n\}.
$$

The input uses $\sum_{\mathrm N\mathfrak a=n}\kappa([\mathfrak a])$.
Its equality to $r(n)$ is [proved for every positive index](PrimeTwists/CMIdealWeights.lean).
For a principal integral ideal, four times its norm is congruent to a
square modulo either factor of $\Delta$, by the discriminant of the
basis pair $1,x$ for a generator $x$ (the determinant formula also
covers a dependent pair). This gives [independence of representatives](PrimeTwists/CMChar.lean)
when the norms are coprime to the factor used. To handle ramified prime
ideals, first observe that $r(n)$ is symmetric in $D,d$ by the local
formula below and multiplicativity. For the norm of any nonzero ideal
the ideal count is positive, so [the two norm signs agree](PrimeTwists/CMNormSymm.lean).
Every prime ideal has prime-power norm, hence at least one of $D,d$ is
coprime to that norm. Factorization of ideals finishes the argument.

The classical interpretation as the theta series of $\psi$ agrees with
this computation. At a prime ideal of residue degree $f$ over $p$, restrict
Frobenius to the unramified quadratic factor used in $\epsilon_p$.
Its sign there is $\epsilon_p^f$.

Write $a_n=a_n(B)$. The [coefficient definition](PrimeTwists/RankinEuler.lean)
takes the Dirichlet convolution of $n\mapsto a_nr(n)$ with a
[square-supported function](PrimeTwists/RankinCorrection.lean). At $m^2$ its
value is $m\chi_\Delta(m)$ if $(m,N)=1$ and zero otherwise. Thus the
coefficient $A(n)$ and the series on a right half-plane are

$$
\begin{aligned}
A(n)&=\sum_{\substack{m^2\mid n\\(m,N)=1}}
       m\chi_\Delta(m)\,a_{n/m^2}r(n/m^2),\\
R(s)&=\sum_{n\ge1}\frac{A(n)}{n^s}
     =L^{(N)}(2s-1,\chi_\Delta)
       \sum_{n\ge1}\frac{a_nr(n)}{n^s}.
\end{aligned}
$$

This is the weight-two series of [Gross–Zagier IV (0.1)](https://wstein.org/papers/bib/Gross-Zagier_Heegner_points_and_derivatives_of_Lseries.pdf#page=44)
summed over classes as in [(0.3)](https://wstein.org/papers/bib/Gross-Zagier_Heegner_points_and_derivatives_of_Lseries.pdf#page=45).
The superscript $(N)$ removes the Euler factors at $p\mid N$ from the
**correction alone**. All positive $n$ occur in the second sum.

### The coefficient identity proved in Lean

Fix a prime $p$ and put $x=\chi_D(p)$, $y=\chi_d(p)$, $u_k=a_{p^k}$ and
$z_p=p$ if $p\nmid N$, $z_p=0$ otherwise. The quadratic Dedekind zeta
coefficient formula gives $\sum_{i=0}^k(xy)^i$ ideals of norm $p^k$.
With the norm sign included, [`genusNumber_prime_pow`](PrimeTwists/RankinGenus.lean)
gives

$$
r(p^k)=\sum_{i=0}^k x^i y^{k-i}.
$$

The newform hypothesis enters through [`ClassicalModularity.recurrence`](PrimeTwists/RankinNewform.lean).
Lean uses $T_p$ for $p\nmid N$ and $U_p$ for $p\mid N$ to deduce
$u_{k+2}=a_pu_{k+1}-z_pu_k$.
Since both discriminants are prime to $N$, the [product of the two elliptic
twist series](PrimeTwists/RankinProduct.lean) has coefficient at $p^k$

$$
b_k=\sum_{i=0}^k(x^iu_i)(y^{k-i}u_{k-i}).
$$

The [local calculation](PrimeTwists/RankinLocal.lean) uses
$u_{i+1}u_{j+1}=u_{i+j+2}+z_pu_i u_j$ to prove

$$
b_0=1,\qquad b_1=a_p(x+y),\qquad
b_{k+2}=u_{k+2}r(p^{k+2})+z_pxy\,b_k .
$$

The square correction has coefficient $(z_pxy)^j$ at $p^{2j}$ and zero at
odd powers of $p$. Thus $A(p^k)$ satisfies the same recurrence with the same
initial values.
Multiplicativity now gives [`Rankin.factorization`](PrimeTwists/RankinEuler.lean)
as an identity of integral arithmetic functions. [`product_series` and
`Series.unique`](PrimeTwists/RankinProduct.lean) identify the unique entire
continuation with

$$
R(s)=L_{B^{(D)}}(s)L_{B^{(d)}}(s).
$$

This proves the identity in [Gross–Zagier IV (0.4)](https://wstein.org/papers/bib/Gross-Zagier_Heegner_points_and_derivatives_of_Lseries.pdf#page=45)
for these coefficients. In particular the newform already suffices for the
existence of a continuation for the corrected series.

### Local factors and the external height theorem

The external hypothesis uses every nontrivial quadratic character of
the ideal class group. [Gross–Zagier I (5.2)–(5.5)](https://wstein.org/papers/bib/Gross-Zagier_Heegner_points_and_derivatives_of_Lseries.pdf#page=6)
gives the exact series in this generality. The ideal count is unrestricted,
the square correction includes the factor $r^{1-2s}$ for $(r,N)=1$
weighted by $\chi_{\Delta}(r)$, and the center is $1$.
The series is entire and has central value zero. Inverting an ideal class
does not change a quadratic weight. Because the character sum of a
constant is zero, replacing CM images by images of the associated
degree-zero divisors gives the same point. The derivative test follows
from the elliptic height identity below. For the genus characters in the
application, the factorization just proved gives an additional check
prime by prime.

The local factor just computed is $[P_p(xT)P_p(yT)]^{-1}$ with $T=p^{-s}$.
These are the finite Rankin factors in the elliptic-curve normalization.

At $p\mid N$ the prime splits in $K$, so $x=y=\epsilon\in\{\pm1\}$.
The two primes over $p$ give the same twisted factor. Their product is

$$
\begin{cases}
(1-\epsilon T)^{-2} & \text{split multiplicative reduction of } B,\\
(1+\epsilon T)^{-2} & \text{nonsplit multiplicative reduction of } B,\\
1 & \text{additive reduction of } B.
\end{cases}
$$

At $p\mid D$ the curve has good reduction and $x=0$. The single prime of
norm $p$ gives $P_p(yT)^{-1}$. At $p\mid d$ it gives $P_p(xT)^{-1}$.

At $p\nmid N\Delta$ a split prime gives $P_p(xT)^{-2}$. At an inert prime
$y=-x$ and the prime of norm $p^2$ has trivial $\psi$-value. Writing
$P_p(T)=(1-\alpha_pT)(1-\beta_pT)$ gives the factor
$[(1-\alpha_p^2T^2)(1-\beta_p^2T^2)]^{-1}$.

This includes repeated level primes and $p=2$. At $2$ the two signs agree
but can both be $-1$, as for $D=5$ and $d=-3$.

Apply the elliptic-curve clause of [Cai–Shu–Tian, Theorem 1.1, pp. 2524–2525](https://msp.org/ant/2014/8-10/ant-v8-n10-p05-p.pdf#page=4).
Their discriminant is $\Delta$ and $\psi$ is a primitive ring class
character of conductor $1$. The factors above identify $R$ with their Rankin
series for $g_B$ and the theta series of $\psi$, omitting the factor at infinity. All
level primes split, even those dividing the level more than once. The
condition at primes common to the level and the discriminant is empty.
The unit index is $1$ since $\Delta<-4$. Their point is $Y\otimes1$
because the weights are $\pm1$. For the finite series above the theorem
gives, in their height convention,

$$
R'(1)=
\frac{8\pi^2(g_B,g_B)_{\Gamma_0(N)}}{\sqrt{|\Delta|}\deg\varphi_B}
\,\widehat h_K(Y).
$$

The scalar is nonzero. Both canonical heights vanish exactly on torsion,
and [embedding preserves the order](PrimeTwists/GenusAction.lean). Hence
$R'(1)$ and the Lean height vanish together. For the
[`HeightIdentity`](PrimeTwists/Height.lean) take $c=1$ if both vanish and
$c=R'(1)/\widehat h_{\mathrm{Lean}}(Y)$ otherwise. The scalar may depend on the individual
instance, so numerical height conventions need no further identification.

The relation between the derivative and the actual CM point is the external
Gross–Zagier input. [`HeightFormula.grossZagier`](PrimeTwists/RankinHeight.lean)
supplies the product itself to the height formula using the proved coefficient identity, giving the
[product derivative criterion](PrimeTwists/Ranks.lean) for any family of
elliptic continuations. The proof uses this criterion in both directions,
first at the initial class sum and then at the prime twists.

## Two routes to the arithmetic conclusions

The short paper uses the following classical implication.

[Zhang, Theorem 3.7, p. 18](https://web.math.princeton.edu/~shouwu/publications/elc.pdf#page=18)
states the Gross–Zagier–Kolyvagin consequence for elliptic curves over
$\mathbb Q$, including those with complex multiplication. If
$\operatorname{ord}_{s=1}L_E(s)=j\le1$, the Mordell–Weil rank is $j$ and
the entire Tate–Shafarevich group is finite.

This supplies [RankZeroOne](PrimeTwists/Main.lean) in the
intermediate statement. The strongest [formal route](Proof/FCRanks.lean)
does something different. For a transferred point at a prime index,
the derivative formula identifies the analytic order. [Fricke
reflection](Reflection.md) identifies the component of positive rank.
The two descents limit its rank to one and prove that the other rank
is zero. [Finiteness for the pair](Proof/SFClasses.lean) follows by
bounding the orders of everywhere locally trivial cohomology classes.

The [rank](PrimeTwists/Silverman.lean) is that of the rational point group
including the identity. The group `E.model.sha` is the kernel of restriction
in continuous $H^1$ to all completions, including the real place. The
finiteness conclusion applies to the whole kernel, with no restriction to
a primary component.
