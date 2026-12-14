# Class points and their reduction

[ReductionInput](PrimeTwists/Lifting.lean) asks for a collection of class points, one model for each eligible residue place, and an unordered lifting correspondence for certain discriminants. [ReductionInput.geometric](PrimeTwists/CMReduction.lean) deduces the oriented family from those hypotheses. This chapter describes the classical construction in the notation of those records. The [period construction](Periods.md) and the [proof of the lifting correspondence](Geometry.md) give their formal counterparts.

## Class points before reduction

Use the conductor $N=N(B)$ and fix a nonconstant modular parametrization over $\mathbf Q$ $f_B:X_0(N)\to B$ sending $\infty$ to zero. See [Breuil–Conrad–Diamond–Taylor, Theorem A](https://math.stanford.edu/~conrad/papers/tswfinal.pdf#page=1) and the [conductor-level formulation in Kazalicki–Sakai–Tasaka, §1](https://web.math.pmf.unizg.hr/~mkazal/reprints/parametrizations.pdf#page=1). Fix an embedding of the common algebraic closure into $\mathbf C$.

For a [Heegner pair](PrimeTwists/CMInput.lean) $(\delta,e)$ put $\Delta=\delta e$, $K=\mathbf Q(\sqrt\Delta)$ and $O=\mathcal O_K$. Use the root of positive imaginary part. Every prime of $2N$ splits in $K$. For **every** ideal $\mathfrak n$ with $O/\mathfrak n\simeq\mathbf Z/N\mathbf Z$, take $J=\operatorname{Pic}(O)$ and integral representatives $\mathfrak a_i$ prime to $2N\Delta$, with $\mathfrak a_1=O$. Set

$$
X_i=[\mathbf C/\mathfrak a_i,\ \mathfrak a_i\mathfrak n^{-1}/\mathfrak a_i],
\qquad f_i=f_B(X_i),\qquad d_i=\mathrm N\mathfrak a_i,\qquad
Y=\sum_{i\in J}\left(\frac{\delta}{d_i}\right)f_i .
$$

For these pairs let `C` admit precisely the [class presentations](PrimeTwists/ClassPoint.lean)
obtained this way, including all these representatives. The map from $J$
to the class group sends $i$ to $[\mathfrak a_i]$. Use $d_i$ for the degree. For the separate quadratic actions take roots $r_\delta$ and $r_e$ of $\delta$ and $e$ in the fixed closure. Choose the positive real root for the positive factor and the root of positive imaginary part for the negative factor. Their product is the chosen $\sqrt{\Delta}$. The weighted sum is
an algebraic point, so one can choose a number field of definition and
an embedding into the common algebraic closure for `ι`.

**What the theorem of complex multiplication supplies here.** At a good
rational prime $r$ split in $K$, arithmetic Frobenius at a place over
$r$ acts on the CM images by translation by the class of a prime over
$r$ or its inverse. Changing the place conjugates Frobenius. The two
classes are inverse and both have a representative of norm $r$. The same
translation acts on every $f_i$ at a given place because reciprocity
multiplies both lattices by a common idele. See [Cornut–Jetchev, §§4.4–4.6](https://webusers.imj-prg.fr/~christophe.cornut/papers/liftings.pdf#page=12).
This supplies the [split-prime action](PrimeTwists/CMReciprocity.lean).
Primes dividing $2N\Delta$ can be excluded.

**How Lean recovers the sign.** The [principal norm congruence](PrimeTwists/CMPrincipal.lean)
implies that the norm weight of a principal ideal prime to $\delta$ is
$1$. Multiply two representatives of a class by the same representative
of the inverse class to compare their weights. This gives a [character](PrimeTwists/CMChar.lean)
$\kappa(i)=(\delta/d_i)$ independent of the representatives. The preceding
Frobenius translations have sign $(\delta/r)$. For $g$ fixing $K$,
[Chebotarev](PrimeTwists/CMFrobenius.lean) matches the action on the
finitely many $f_i$ and on both square roots simultaneously, at a split
prime outside the exclusions. Thus $g f_i=f_{\gamma i}$ for a common
class with $\kappa(\gamma)=\chi_\delta(g)$. This proves `ClassPoint.hrec`.
Reindexing gives $gY=\chi_\delta(g)Y$. Classically one may take
$F=K(\sqrt\delta)=K(\sqrt e)$ as field of definition for $Y$. The
proof does not require a single field of definition for all discriminants.

## One model at every eligible place

For each admitted seed choose $b>0$ divisible by $|\delta|$, the seed degrees $d_i$, and the finitely many primes excluded when extending $B$ and $f_B$ over a good integral base. This choice precedes $p$. Fix any [fibre](PrimeTwists/Fibre.lean) above $p>3$ with $p\nmid bN$. Its valuation ring restricts on every number field in the closure to the local ring at a prime over $p$. Indeed the valuation ring contains the integers and their localization at the contracted prime, and the inverse of an element of negative local order lies in its maximal ideal. For each finite subfield, the embeddings into $\overline{\mathbf Q}_p$ inducing the contracted prime form a nonempty finite set. The inverse limit is nonempty by compactness, since any finite set of restrictions can be met in a common finite extension. Thus one may use the supplied place throughout. [Cornut–Jetchev, §4.7](https://webusers.imj-prg.fr/~christophe.cornut/papers/liftings.pdf#page=13) identifies proper reduction with specialization after acquiring good reduction.

For [ReductionModel](PrimeTwists/ReductionModel.lean) index the geometric isomorphism classes $a=(E_a,C_a)$ of supersingular curves with a cyclic subgroup of order $N$. The coarse points are defined over $\mathbf F_{p^2}$ by [Cornut–Jetchev, §4.10, Remark 4](https://webusers.imj-prg.fr/~christophe.cornut/papers/liftings.pdf#page=15), giving a finite set and $P_a=\bar f_B(a)$ in `s.small`. Even if $p$ splits in the seed field, this set is nonempty. Reduce a CM curve for any auxiliary imaginary quadratic field in which $p$ is inert and choose a cyclic subgroup on its reduction. Such a field is obtained by adjoining a square root of a negative integer nonsquare modulo $p$.

* For [OrderLattice](PrimeTwists/OrderLatticeBasic.lean) use $R_a=\operatorname{End}(E_a,C_a)$, an Eichler order of level $N$ in the quaternion division algebra ramified at $p,\infty$. Reduced trace and norm give the integral characteristic identity, and norm is degree. Units are pair automorphisms, a subgroup containing $\{\pm1\}$ of a group of order $2,4$ or $6$ in characteristic $p>3$. Inside the real trace-zero space take $L_a=(\mathbf Z+2R_a)\cap\ker\operatorname{Trd}$ with squared length $2\operatorname{Nrd}$. This is a full even lattice of rank three. See [Jetchev–Kane, §1.3](https://wstein.org/misc/sagedays18_papers/jetchev-kane-equidistribution_of_heegner_points_and_ternary_quadratic_forms.pdf#page=2) and [§4.1](https://wstein.org/misc/sagedays18_papers/jetchev-kane-equidistribution_of_heegner_points_and_ternary_quadratic_forms.pdf#page=8).
* For [GramData](PrimeTwists/GramData.lean) a quaternion basis with $i^2=-u$, $j^2=-v$, $ij=-ji$ gives pure norm coefficients $u,v,uv$. At every $q\nmid 2Np$ the completed lattice is all trace-zero matrices over $\mathbf Z_q$. Reduction therefore reaches every triple $(x,y,z)$ with determinant $-x^2-yz$.
* The [LocalActions](PrimeTwists/OrderCoordinates.lean) ring maps are the differential and restrictions to $C_a[q^h]$ for $q^h\parallel N$. The cyclic action uses modulus $q^h$ even at $2$. Only the later label $2\alpha-1$ requires an extra binary digit.
* For [OrderTate](PrimeTwists/OrderTate.lean) fix one primitive $r$-th root of unity per $r\mid\delta$. For every $a$ lift a symplectic basis of $E_a[r]$ for that root to a basis of $T_r E_a$. Here $r\ne p$ by the choice of $b$. Covariant action on column vectors gives the ring map. Determinant is degree by Weil duality. Applying this also to $1-y$ gives the trace identity for $y\in R_a$. Units have degree one. See [Snowden, Lecture 2, “The Weil pairing”](https://websites.umich.edu/asnowden/teaching/2013/679/L02.html).

## One discriminant, all levels at the fixed place

[HasLifting](PrimeTwists/Lifting.lean) now assumes a Heegner pair with $m=|e|$ and $p$ inert. Then $\Delta=-|\delta|m=1-4c$ is squarefree and below $-4$. The [quadratic algebra](PrimeTwists/Orientations.lean) has generator $\theta=(1+\sqrt\Delta)/2$ satisfying $\theta^2-\theta+c=0$. It is the maximal order. Each unital $\mathbf Z$-algebra map to $R_a$ extends over $\mathbf Q$ to a map from the field $K$ into the quaternion algebra, hence is injective. Maximality makes the embedding optimal. No lifting is required for nonfundamental discriminants.

For [Unordered](PrimeTwists/Unordered.lean) take all enhanced CM points of coarse conductor one. For a source with full CM the quotient has full CM precisely when its superlattice, equivalently the subgroup, is $O$-stable. [Cornut–Jetchev, Corollary 4.1 and Remark 6](https://webusers.imj-prg.fr/~christophe.cornut/papers/liftings.pdf#page=15) identify the points reducing to $a$ with $R_a^\times$-orbits of unordered conjugate pairs of embeddings by specialization. Invert this bijection after forgetting the ordering. This gives `lift`, `onto` and `fibre`, while uniqueness of reduction gives `unique`. The tangent-normalized action specializes with $t=\overline{\sqrt\Delta}$ for every class. Conjugation sends $\theta$ to $1-\theta$ and $t$ to $-t\ne t$. Unit conjugation preserves the scalars. Thus tangent $t$ singles out the original action and prime-to-$p$ specialization gives `specialize`.

The [level values](PrimeTwists/DegreeWindow.lean) are the scalars of $\theta$. At $q^h\parallel N$, the torsion is free of rank one over $O/q^h O\simeq(\mathbf Z/q^h)^2$. Idempotents split any stable subgroup, so cyclicity and order $q^h$ force one entire factor. The two scalars are exactly the two simple roots lifted modulo $q^h$, starting at $0,1$ when $q=2$. Every permitted tuple thus gives one ideal $\mathfrak n$, and homothety identifies the points of that level with $J$.

For [AtLevel](PrimeTwists/LevelPairs.lean) take base class $1$. Use representatives avoiding $p$ as well, possible by the Chinese remainder theorem in ideals. When $e$ is the seed parameter and $p$ is inert in the seed field, reuse the exact original presentation at its own level for `LiftAt.initial`. The choice of $b$ makes its degrees prime to $p$. Every orbit over $X_i$ has $P_a=s.\mathrm{red}(f_i)$ by specialization of $f_B$. The inclusion $\mathfrak a_i\subset O$ gives an $O$-linear isogeny to the base of degree $d_i$ preserving the level subgroup. On reduction its matrix $T$ on $r$-torsion has determinant $d_i\bmod r\ne0$ by Weil duality in the common pairing convention. For **any** representatives at tangent $t$, let $g_i,g_1$ conjugate the specialized embeddings to those representatives. The matrix $g_1Tg_i^{-1}$ intertwines the two actions of $2\theta-1$ and retains the determinant. This supplies [MatrixWitness](PrimeTwists/OrbitTransport.lean) and completes `LiftAt.all_levels` for every tuple as well as the seed case.

[OrbitTransport](PrimeTwists/OrbitTransport.lean) and [OrientedCM](PrimeTwists/OrientedCM.lean) handle the opposite tangent at the same place. [Lifting](PrimeTwists/Lifting.lean) retains the seed exactly. Finite extensions for good reduction can vary with the discriminant. Finite index sets can be represented by finite ordinals, orders by integral coordinates and the CM fields by subfields of the fixed algebraic closure, all in `Type`.

**Connecting the two arguments.** The [specialization proof](Proof/FCRanks.lean)
uses the map supplied with the derivative identity. For that map, the
period, reciprocity and lifting arguments construct the geometric data
for the same collection of points. This leaves no separate geometric
hypothesis in the final implication. The input involving the derivative
still requires a suitable map for every curve. The algebraic route can
instead start from explicit map data and one point of infinite order.
