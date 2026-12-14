# From complex periods to the reduction of the same CM points

The analytic argument tests the order of a sum of points on $B(\mathbf C)$. The argument at an inert prime computes a sum on a curve over a residue field. To compare them we construct the individual summands over a fixed $\overline{\mathbf Q}$, before choosing the prime. We also need to know how Frobenius permutes these summands at split primes. Both calculations use the same isogenies between ideal lattices.

Write $N$ for the conductor of $B$. Let $K$ have fundamental discriminant $\Delta<-4$, with every prime of $2N$ split, and write

$$
\mathcal O=\mathcal O_K=\mathbf Z[\theta],\qquad
\theta^2-\theta+c=0,\qquad c=(1-\Delta)/4.
$$

Fix an embedding $\tau$ of $K$ in $\overline{\mathbf Q}$ and let $\iota$ be its composite with the chosen embedding in $\mathbf C$. For $i$ in $\operatorname{Pic}(\mathcal O)$ choose a nonzero integral ideal $\mathfrak a_i$ of class $i$. A $\mathbf Z$-algebra map $q$ from $\mathcal O$ to $\mathbf Z/N\mathbf Z$ determines the ideal $\mathfrak n=\ker q$. The complex pair in the paper is

$$
\left(\mathbf C/\mathfrak a_i,\,
       \mathfrak a_i\mathfrak n^{-1}/\mathfrak a_i\right),
$$

where $\iota$ is understood. Denote its image under the parametrization by $P_{q,i}$, reserving $X_{\mathfrak a_i,\mathfrak n}$ for the pair itself. We also use $P_{q,i}$ for the algebraic point giving this image, written $X(q,i)$ in the [chapter on supersingular pairs](Geometry.md). Several different pairs can have the same image on $B$.

## Scalar maps of complex tori

The period lattice $L_i$ is exactly $\iota(\mathfrak a_i)$. Indeed, if $h=\mathrm N\mathfrak a_i$, the ideal contains $h$ and $h(2\theta-1)$. Their images span the real plane since $(2\theta-1)^2=\Delta<0$. A basis of the rank-two integral ideal therefore gives a period pair. [ECIdealPeriods](Proof/ECIdealPeriods.lean) constructs it, and [ECPeriodIndex](Proof/ECPeriodIndex.lean) records the equality of lattices independently of the chosen basis.

Write $E_L$ for the short model $y^2=x^3-g_2(L)x/4-g_3(L)/4$ and $w_L$ for the [uniformization](Proof/TCUniformization.lean) of a lattice $L$. Its affine coordinates are $\wp_L(z)$ and $\wp'_L(z)/2$, and $w_L(z)=O$ for $z\in L$. For $u\ne0$ with $uL\subseteq M$, [ECPeriodHom](Proof/ECPeriodHom.lean) proves the existence of an algebraic isogeny $e$ with all three properties

$$
e(w_L(z))=w_M(uz),\qquad \deg e=[M:uL],\qquad
e^*\omega_M=u\omega_L,
$$

where $\omega$ denotes the invariant differential. In particular the differential records which embedding acts on the tangent line.

For the inclusion $L\subseteq M$, the ratio of covolumes gives finite index. The image $\Phi=w_L(M)$ has order $[M:L]$. For each $Q\in\Phi$ take a lift $a_Q\in M$. Then $(Q,w)\mapsto w-a_Q$ gives a bijection from $\Phi\times L$ to $M$. For either coordinate $r=x,y$ and $z\notin M$ we have

$$
r(w_M(z))=\sum_{Q\in\Phi}
   \bigl(r(w_L(z+a_Q))-r(Q)\bigr).
$$

Here the coordinate functions have the formal value zero at $O$, so the identity summand is just $r(w_L(z))$. For the first coordinate, regroup the absolutely summable differences $(z-w)^{-2}-(-w)^{-2}$ over $w\in M$, omitting the second term at $w=0$. This keeps the cancellation inside each summand. The same argument with $-t^{-3}$ gives the second coordinate. The indexing and convergence steps are in [ECPeriodKernel](Proof/ECPeriodKernel.lean) and [ECPeriodSum](Proof/ECPeriodSum.lean).

These are precisely the two coordinates of the normalized Vélu quotient by $\Phi$, as [ECVeluCoords](Proof/ECVeluCoords.lean) shows by evaluating its rational functions away from the kernel. The equations for its target and $E_M$ agree on infinitely many such images. A nonzero regular function on the curve has only finitely many zeros, so the coordinate comparison identifies the target equation. Both maps send the kernel to $O$. See [ECChangeCoords](Proof/ECChangeCoords.lean) and [ECPeriodInclusion](Proof/ECPeriodInclusion.lean).

To check the normalization, differentiate the sum giving the quotient abscissa using translation invariance of $\omega_L$. Comparing with the pullback of the target differential gives a linear relation in $1,x',y'$ on the quotient, with $y'$ coefficient $2-2\lambda$ for pullback scalar $\lambda$. The three functions have distinct pole orders $0,2,3$, so $\lambda=1$. This proof in [ECVeluScalar](Proof/ECVeluScalar.lean) also works in residue characteristic greater than two. For a general $u$, first rescale the coordinates by $u^{-2},u^{-3}$ as in [ECPeriodScale](Proof/ECPeriodScale.lean), then use the inclusion $uL\subseteq M$.

## The ideal action and its direction

Multiplication by $\iota(\alpha)$ for $\alpha\in\mathcal O$ gives an endomorphism $[\alpha]_i$ of $E_{L_i}$, with the zero map for $\alpha=0$. Surjectivity of the uniformization and equality of homomorphisms on points give the ring laws. The scalar on the invariant differential is $\iota(\alpha)$ by [ECPeriodAction](Proof/ECPeriodAction.lean).

Let $I$ be a nonzero integral ideal and $j=[I]i$. There is a scalar $u\in\iota(K)^\times$ with $uL_j=\iota(I\mathfrak a_i)\subseteq L_i$. Multiplicativity of ideal norm gives index $\mathrm N I$. For $0\ne\alpha\in I$ the scalar $\iota(\alpha)/u$ carries $L_i$ into $L_j$. Thus [ECIdealScale](Proof/ECIdealScale.lean) and [ECPeriodFamily](Proof/ECPeriodFamily.lean) give

$$
E_{L_j}\xrightarrow{\ e_I\ }E_{L_i}
   \xrightarrow{\ d_\alpha\ }E_{L_j},\qquad
\deg e_I=\mathrm N I,\qquad d_\alpha e_I=[\alpha]_j.
$$

The map $e_I$ intertwines the two actions of $\mathcal O$. These conditions, including the factorization for every such $\alpha$, define the [ideal family](Proof/ECReductions.lean). The inclusion goes **from** the translated class $[I]i$ **to** $i$. At a split prime its dual will go in the direction of Frobenius.

## A valuation bound from the two kernels over 2

For every multiplicative valuation $v$ of the algebraically closed characteristic-zero ground field with $v(2)=1$, every member of the family satisfies $v(j)\leq1$. We use $j$ here for the invariant of a curve. The proof in [ECFamilyJ](Proof/ECFamilyJ.lean) needs only the family properties just established.

Since $\Delta\equiv1\pmod 8$, the polynomial of $\theta$ has the two roots $0,1$ modulo $2$. The ideals of norm two obtained from them give two outgoing isogenies at each class, by taking the target class $[I]^{-1}i$. The nonzero points of their kernels are distinct. Indeed $[\theta]$ kills one and acts as the identity on the other by the factorization through $e_I$. This argument in [ECTwoNeighbors](Proof/ECTwoNeighbors.lean) permits the two target classes to coincide.

For a kernel generated by $P$, complete the square and move $x(P)$ to zero. Write the equation as $Y^2=X^3+aX^2+bX$. The quotient has coefficients $-2a,a^2-4b$ in place of $a,b$. For $t=16(a^2-4b)/b$, the source and target invariants satisfy

$$
j t=(t+16)^3,\qquad j' t^2=(t+256)^3.
$$

For $j\notin\{0,1728\}$ the parameter distinguishes the kernels. In the original equation put $A=12x(P)+b_2$. Then

$$
(t+16)(A^2-c_4)=48c_4,\qquad A^3-3c_4 A=2c_6.
$$

Since $c_4c_6\ne0$, the first equation determines $A^2$ and the second distinguishes opposite roots. The abscissa determines the point of order two. See [ECTwoFormula](Proof/ECTwoFormula.lean) and [ECTwoMarked](Proof/ECTwoMarked.lean).

If any $v(j)>1$, choose the least such value in the finite family. This excludes $j=0,1728$. If $v(t)\geq1$, the first equation for $j$ forces $v(t)>1$. Then $v(j)=v(t)^2$ and $v(j')=v(t)$, contrary to minimality. Both outgoing parameters $t,u$ must therefore have value less than one. Subtracting the two equations for $j$ and cancelling $t-u$ gives

$$
j=(t+16)^2+(t+16)(u+16)+(u+16)^2,
$$

whose right side has value at most one. This proves the bound by [ECTwoVal](Proof/ECTwoVal.lean).

Every valuation ring of $\mathbf C$ containing $\mathbf Q$ makes $2$ a unit. Their intersection is the integral closure of $\mathbf Q$ in $\mathbf C$. Thus [ECBoundedJ](Proof/ECBoundedJ.lean) gives algebraicity of the complex invariants. The same bound will also apply to the algebraic family at every place needed for reduction.

## Descent of the family and its level structure

Choose a Weierstrass model $W_i$ over $\overline{\mathbf Q}$ with the given $j$ and use an isomorphism over $\mathbf C$ to transport the family to these models. To descend its maps, [ECIsoFull](Proof/ECIsoFull.lean) proves that every isogeny between two such base changes is defined over the smaller algebraically closed field.

Indeed the kernel is killed by the degree, by the dual isogeny identity. For any $n>0$ in characteristic zero, base extension is injective on $n$-torsion and source and target both have $n^2$ points. Take the Vélu quotient by the descended kernel. Over $\mathbf C$ the same kernel determines the separable isogeny up to a change of variables on the target. The twelfth power of the scale factor is a ratio of discriminants, so the scale factor descends. The transformation rules for $b_2,a_1,a_3$ recover the remaining parameters. To check equality of the maps one can compare pullbacks of the invariant differential. A nonzero difference of homomorphisms in characteristic zero is separable and has nonzero pullback. See [ECIsoFullChange](Proof/ECIsoFullChange.lean).

Faithfulness of base change now gives the ring laws, the intertwining and the factorizations over $\overline{\mathbf Q}$. The differential scalar of $[\alpha]_i$ there is $\tau(\alpha)$. [ECFamilyDescent](Proof/ECFamilyDescent.lean) and [ECAlgebraicFamily](Proof/ECAlgebraicFamily.lean) retain a degree-one comparison from each period model to the corresponding complexified $W_i$, respecting the action.

Choose $T_i$ of exact order $N$ on $W_i$ satisfying

$$
[\alpha]_i T_i=q(\alpha)T_i\qquad(\alpha\in\mathcal O).
$$

Over an algebraically closed field in which $N$ is nonzero, these eigenvectors of exact order $N$ generate a single cyclic subgroup. To see why the argument works at composite level, put $\lambda=q(\theta)$. On the free rank-two module of $N$-torsion the operator $[\theta]-(1-\lambda)$ has determinant zero and unit trace $2\lambda-1$, whose square is $\Delta$ modulo $N$. At each prime power dividing $N$ a unit entry and vanishing determinant give a free image of rank one. The Chinese remainder theorem gives a cyclic image of order $N$. The quadratic relation places the image in the $\lambda$-eigenspace, and on that eigenspace the operator acts by the unit $2\lambda-1$. See [ECUnimodular](Proof/ECUnimodular.lean).

On the period torus the same condition says that $w_{L_i}(z_i)$ has order $N$ and $\iota(\alpha)z_i\in L_i$ for every $\alpha\in\mathfrak n$. Indeed $q$ is surjective and every $\alpha$ differs from an integer by an element of $\mathfrak n$. Since $N\in\mathfrak n$, such a $z_i$ belongs to $\iota(K)$. The annihilation condition gives exactly the fractional ideal $\iota(\mathfrak a_i\mathfrak n^{-1})$ modulo $L_i$. The comparison isomorphism therefore identifies the two cyclic subgroups, allowing a unit multiple of a chosen generator.

## Rational charts and the complex derivative

The characteristic-zero input in [ECClassical](Proof/ECClassical.lean) supplies a single parametrization $f$ for $B$ and a derivative criterion for its complex class sums. The chapter on the classical inputs discusses the precise analytic interpretation. Here is the algebraic content required of $f$ in [ECCharts](Proof/ECCharts.lean).

For every complex elliptic equation $W$ and marked point $T$ of order $N$, the value $f(W,T)$ is invariant under changing the generator and under isomorphism of pairs. The value is described by charts, each a triple of integer polynomials in

$$
(a_1,a_2,a_3,a_4,a_6,x(T),y(T)).
$$

At least one triple is nonzero at the pair. Every nonzero triple represents the same point on $B$, using ordinary homogeneous coordinates $[x:y:1]$ and $[0:1:0]$. In particular a chart can vanish on part of the domain. No single choice of affine denominator needs to work for every CM point.

For an algebraic pair, a nonzero triple has algebraic entries, so the complex value comes from a unique algebraic point. Polynomial evaluation commutes with field embeddings. Uniqueness then gives Galois equivariance, and comparison in $\mathbf C$ gives invariance under isomorphisms and generator changes over $\overline{\mathbf Q}$. These are the conclusions of [ECValueLift](Proof/ECValueLift.lean) and [ECParamAlgebraic](Proof/ECParamAlgebraic.lean).

Define $P_{q,i}=f(W_i,T_i)$ over $\overline{\mathbf Q}$. The comparison of generators proves in [ECSamples](Proof/ECSamples.lean) that its complex image is exactly $f(E_{L_i},w_{L_i}(z_i))$. The embedding on $B$-points is an injective group homomorphism, so for every nontrivial quadratic class character $\chi$ it preserves the order of

$$
Y_{\chi,q}=\sum_i\chi(i)P_{q,i}.
$$

Consequently the theorem `common_images` in [ECClassical](Proof/ECClassical.lean) transfers the complex criterion to the algebraic points. For the corresponding Rankin series $L_\chi$ it gives

$$
Y_{\chi,q}\text{ has infinite order}
\quad\Longleftrightarrow\quad L_\chi'(1)\ne0.
$$

In Lean, `addOrderOf` equal to zero means infinite order. This equivalence is where the proof uses the external derivative criterion. The specialization theorem below applies to every parametrization with the stated charts and invariances.

## One exceptional integer for the charts

It is essential to choose a reduction prime and then let the CM field vary. A finite exceptional set obtained separately for each field would leave open whether the prime works for the next field. To get a uniform bound, [ECPairLocus](Proof/ECPairLocus.lean) describes all marked pairs by polynomial conditions on the seven entries above. For $N>1$ impose the Weierstrass equation and $\psi_N^2(x)=0$, and require

$$
H=\Delta_W\prod_{0<r<N}\psi_r^2(x)\ne0,
$$

where $\Delta_W$ is the discriminant of the equation and the squared division polynomials are polynomials in $x$. For $N=1$ use $x=y=0$ for the formal coordinates of the identity and require $\Delta_W\ne0$.

Adjoin to the defining equations the vanishing of all entries of all charts. Coverage over $\mathbf C$ says that $H$ vanishes on this common zero locus. The Nullstellensatz puts a power of $H$ in the ideal over $\mathbf Q$. Clearing denominators gives $bH^r$ in the integral ideal for a nonzero integer $b$. Even if the charts form an infinite set, this ideal membership uses only a finite sum. Hence they cover all exact-order pairs over every field in which $b$ is nonzero. See [ECSpread](Proof/ECSpread.lean) and `spread_cover` in [ECCharts](Proof/ECCharts.lean).

Fix $\ell>3$ with $\ell\nmid bN$ and a place above $\ell$ with the specified good equation for $B$ and arithmetic Frobenius lift, as in [Fibre](PrimeTwists/Fibre.lean). Write $k$ for its algebraically closed residue field. A good model has integral coefficients and unit discriminant in the valuation ring of $\overline{\mathbf Q}$. The construction works with this valuation ring directly.

For $n$ prime to $\ell$, a nonidentity $n$-torsion point has integral abscissa because the squared division polynomial has unit leading coefficient $n^2$. The curve equation gives integral ordinate. Such a point reduces to an affine point, so reduction is injective on prime-to-$\ell$ torsion. The two groups of points killed by $n$ each have order $n^2$, giving surjectivity and preservation of order. Thus one can lift any marked pair over $k$ by lifting its equation and then its point. See [ECAway](Proof/ECAway.lean), [ECGoodLift](Proof/ECGoodLift.lean) and [ECParamModel](Proof/ECParamModel.lean).

Evaluate $f$ on a lift and reduce the result. Every chart nonzero at the reduced pair has an integral triple with some unit entry on the lift. [ECProjectiveValue](Proof/ECProjectiveValue.lean) proves that this triple reduces to a representative of the reduced value, including the case of an affine value specializing to infinity. Chart coverage and uniqueness give independence of the lift. To compare isomorphic pairs one can lift the change of variables along with a model of the source, using the changed model as the lift of the target. Generator invariance follows by lifting a generator and its multiple. The integer polynomials commute with raising coordinates and coefficients to the $\ell$-th power. Thus [ECGoodLiftMap](Proof/ECGoodLiftMap.lean), [ECParamPower](Proof/ECParamPower.lean) and [ECParamReduced](Proof/ECParamReduced.lean) give one function $\bar f$ on all cyclic pairs over $k$, compatible with arithmetic Frobenius.

## Good models and reduction of isogenies of arbitrary degree

Take $g\in G_{\mathbf Q}$ and conjugate the algebraic family first. The type on differentials is now $g\tau$. Apply the valuation bound to this family at the chosen place. For each invariant $j$ take $u^3=j$ and $v^2=j-1728$ in $\overline{\mathbf Q}$. Both roots are integral at the place. The equation

$$
y^2=x^3-3ux-2v
$$

has discriminant $1728(u^3-v^2)=1728^2$ and $c_4=144u$, hence invariant $j$. This gives a good model even at the exceptional invariants $0$ and $1728$. [ECGoodExists](Proof/ECGoodExists.lean) and [ECGoodOrbit](Proof/ECGoodOrbit.lean) transport the family to these models by isomorphisms.

It remains to reduce the maps. Call a homomorphism on the special fibre compatible with a given homomorphism upstairs if it agrees with reduction on all prime-to-$\ell$ torsion. This condition determines at most one homomorphism. Indeed those torsion points lift and form an infinite set on the special fibre, whereas a nonzero difference of homomorphisms has finite kernel. Compatibility is preserved under addition, subtraction and composition.

First suppose $\ell\nmid\deg e$. The kernel reduces injectively. Form the normalized Vélu quotient by the reduced kernel. At prime-to-$\ell$ torsion points outside the original kernel all translated points occurring in the quotient formula remain affine. The coordinate sums therefore reduce term by term. This controls the normalized quotient by [ECVeluRed](Proof/ECVeluRed.lean).

To identify its target with the chosen good model, write the change of variables between the quotient coordinates $(X,Y)$ and the prescribed target coordinates $(x,y)$ as

$$
X=u^2x+r,\qquad Y=u^3y+s u^2x+t.
$$

There are infinitely many images on each side, so we may take two distinct reduced abscissas on each side. A unit difference of $x$-coordinates makes $u^2$ integral by subtraction. A unit difference of $X$-coordinates then forces $u$ to be a unit. Subtraction in the ordinate equation recovers integral $s$, and substitution gives integral $r,t$. The reduced equations agree on infinitely many points, determining the target change of variables. This proves compatibility, equality of degrees and reduction of the differential scalar. See [ECChangeIntegral](Proof/ECChangeIntegral.lean), [ECVeluChange](Proof/ECVeluChange.lean) and [ECPrimeMap](Proof/ECPrimeMap.lean).

The inclusion maps needed at split primes have degree $\ell$ itself. For a general homomorphism $a$ between two family members choose a homomorphism $h$ between the same curves with $\ell\nmid\deg h$. An ideal in the required class of norm prime to $\ell$ gives one. Degree is a quadratic form, so

$$
Q(t)=\deg(a+th)=\deg a+t\langle a,h\rangle+t^2\deg h,
$$

where the middle coefficient is the polarization. The second difference $2\deg h$ is nonzero modulo $\ell$. Some $t$ among $0,1,2$ therefore works, and at $t,t+\ell,t+2\ell$ the degrees are all prime to $\ell$.

Reduce $a+th$ and subtract $t\bar h$ to obtain $\bar a$. By uniqueness the reductions for the other two shifts are also given by the corresponding translates of $\bar a$. The two degree polynomials agree at three distinct integers, so their constant terms agree **as integers**. This recovers the degree even when the reduced isogeny is inseparable. [ECDegreeShift](Proof/ECDegreeShift.lean) and [ECMapExtend](Proof/ECMapExtend.lean) prove the interpolation step.

For an endomorphism one may shift by the identity. Additivity of the scalar on differentials gives its specialization by subtracting the shift. In particular the reduced action has type $\alpha\mapsto\overline{g\tau(\alpha)}$. Uniqueness on torsion preserves every intertwining and factorization identity. [ECGoodEnd](Proof/ECGoodEnd.lean) and [ECFamilyReduce](Proof/ECFamilyReduce.lean) thus produce the full ideal family over $k$.

## Evaluation and reciprocity

Let $\overline W_i^{\,g}$ denote the reductions of the chosen good models of the conjugate family. For every $q$ and every generator $T$ of its eigensubgroup on $\overline W_i^{\,g}$ we have

$$
\bar f(\overline W_i^{\,g},T)=\operatorname{red}(g P_{q,i}).
$$

Indeed the transported conjugate of $T_i$ reduces to a generator, and every other generator is a unit multiple. Apply the invariances and Galois equivariance of the chart value. [ECParamSpecialization](Proof/ECParamSpecialization.lean) proves this with one $\bar f$ for the place, simultaneously for all fields as above with $\ell\nmid\Delta$ and all $g$. At an inert prime the argument uses $g=1$ and the fixed type $\tau$. The [geometric classification](Geometry.md) then applies to precisely these values, as assembled in [ECFromDeuring](Proof/ECFromDeuring.lean).

At a split prime, the reduced type on $\mathcal O/\ell\mathcal O\simeq\mathbf F_\ell\times\mathbf F_\ell$ selects one factor. Choose the [prime ideal](Proof/SplitIdeal.lean) $\mathfrak p$ above $\ell$ distinct from the kernel of that type on $\mathcal O$. This choice works for all classes. Some $\alpha\in\mathfrak p$ acts with nonzero differential, and its action factors through

$$
\mu\colon\overline W_{[\mathfrak p]i}^{\,g}
       \longrightarrow\overline W_i^{\,g},\qquad \deg\mu=\ell.
$$

Hence $\mu$ is separable. Since $\mu^\vee\mu=[\ell]$ has zero differential, the dual of degree $\ell$ is inseparable and factors as relative Frobenius followed by an isomorphism. Moreover $\mu$ respects the action and is invertible on $N$-torsion, so it takes a generator to a unit multiple of a generator. The dual composite multiplies by $\ell$, again a unit at level $N$. The identities for $\bar f$ give

$$
\operatorname{Frob}_{\ell}\bigl(\operatorname{red}(gP_{q,i})\bigr)
   =\operatorname{red}(gP_{q,[\mathfrak p]i})
$$

with arithmetic Frobenius. The direction follows from the dual in [ECValues](Proof/ECValues.lean). See also [ECLevelSplit](Proof/ECLevelSplit.lean), [ECDual](Proof/ECDual.lean) and [ECSplit](Proof/ECSplit.lean).

For fixed $K,q$ the union of the Galois orbits of the $P_{q,i}$ is finite. For each nonzero difference of two such points, some nonzero integer multiple of its abscissa is an algebraic integer. Away from the divisors of this integer the abscissa is integral, so the difference stays nonzero. Thus [ReductionSeparation](Proof/ReductionSeparation.lean) gives injectivity of reduction on the finite set away from finitely many further primes. Apply the displayed identity with $g^{-1}$ and use compatibility with the chosen Frobenius lift. Injectivity on this set and application of $g$ give

$$
(g\operatorname{Frob}_{\ell}g^{-1})P_{q,i}=P_{q,[\mathfrak p]i}
$$

for one prime $\mathfrak p$ and every $i$. This is the split-prime action in [SplitReduction](Proof/SplitReduction.lean). These extra exclusions depend on the fixed points. They enter only the recovery of the Galois action at varying split primes. The inert reduction argument keeps the uniform exception from the charts.

Finally write $\Delta=Dd$ and $m=|d|$ as in the paper. Let $\chi$ be the genus character, given on an ideal of norm prime to $D$ by $\chi_D$ of that norm. Then $Y_{\chi,q}=Y_{m,\mathfrak n}$. For $\sigma$ fixing $K$ the two quadratic characters $\chi_D,\chi_d$ agree on $\sigma$. By Chebotarev, [CMFrobenius](PrimeTwists/CMFrobenius.lean) matches its action on all the $P_{q,i}$ and on both characters by a conjugate Frobenius outside the exceptional set and away from $2Dd$. The matching prime splits in $K$. The translating ideal has that prime as norm, so its genus character is $\chi_D(\sigma)$. Reindexing the sum gives

$$
\sigma Y_{m,\mathfrak n}=\chi_D(\sigma)Y_{m,\mathfrak n}
\qquad(\sigma\in G_K).
$$

This gives rationality over $F_m=K(\sqrt D)$ and the minus sign under its nontrivial automorphism over $K$. See [CMReciprocity](PrimeTwists/CMReciprocity.lean) and [ClassPoint](PrimeTwists/ClassPoint.lean). [ClassSum](Proof/ClassSum.lean) also shows that changing the representatives for the norm weights and interchanging the admissible discriminant factors preserve the sum. Thus [CommonImages](Proof/CommonImages.lean) can use the derivative criterion, split-prime action and inert reduction for one collection of algebraic points.
