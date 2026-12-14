# Supersingular pairs and oriented CM actions

Why does the sum in Proposition 4.1 have exactly one term for each
ideal class, even when several classes reduce to the same supersingular
pair? The distinguishing datum is the action of the full quadratic
order on the pair. The proof recovers the ideal class from that action
by minimizing the degree of a separable isogeny. It also constructs the
finite set of pairs and their degree lattices.

Let $k$ be an algebraically closed field of characteristic $\ell>3$.
Fix $N>0$ prime to $\ell$. Let $s=(J_s,C_s)$ run through representatives
of the geometric isomorphism classes of supersingular elliptic curves
with a cyclic subgroup of order $N$. Put $R_s=\operatorname{End}(J_s,C_s)$.
Take an imaginary quadratic field $K$ of discriminant $\Delta<-4$
with $\Delta\equiv1\pmod 8$, all primes dividing $N$ split in $K$,
and $\ell$ inert. Write

$$
O=\mathcal O_K=\mathbf Z[\theta],\qquad
\theta=\frac{1+\sqrt{\Delta}}2,\qquad
c=\frac{1-\Delta}{4},\qquad
\theta^2-\theta+c=0.
$$

Choose a homomorphism $\tau:O\to k$. It specifies the action on the
tangent line. All ring maps in what follows preserve the identity.

## The classification and its input

The [family of curves](Proof/ECReductions.lean) consists of elliptic
curves $W_i$ over $k$ indexed by $i\in\operatorname{Pic}(O)$, with
actions $a_i:O\to\operatorname{End}(W_i)$ of tangent type $\tau$.
For every nonzero integral ideal $I$ and $j=[I]i$ there is an
$O$-linear isogeny $\mu$ satisfying

$$
\mu:W_j\longrightarrow W_i,\qquad \deg\mu=\mathrm N I,
\qquad a_j(z)=\nu_z\circ\mu\quad(0\ne z\in I)
$$

with an isogeny $\nu_z:W_i\to W_j$ for each such $z$. The direction
comes from $I\mathfrak a\subset\mathfrak a$ in the convention
$\mathbf C/\mathfrak a$. The factorization records the inclusion
$z\mathfrak a\subset I\mathfrak a$. This property includes ideals
supported at ramified primes. We choose the level subgroup later.

**Classification.** For a family with these properties, the curves
$W_i$ are supersingular. For every supersingular curve with an
$O$-action of type $\tau$ there is a unique $i$ for which it is
$O$-isomorphic to $(W_i,a_i)$. Restoring the level gives a bijection

$$
\coprod_s R_s^\times\backslash
 \{a:O\to R_s\mid \operatorname{Lie}\circ a=\tau\}
\simeq
\operatorname{Hom}_{\mathbf Z\text{-alg}}(O,\mathbf Z/N\mathbf Z)
 \times\operatorname{Pic}(O).
$$

The units act by conjugation. The first coordinate on the right is
the scalar action on $C_s$. The kernel of this map is the level ideal
$\mathfrak n$. The second coordinate comes from the curve with its
action after forgetting $C_s$. The two assertions are proved in
[Family.deuring](Proof/ECDeuring.lean) and
[Deuring.same and Deuring.pair_eq](Proof/ECLiftLabels.lean),
with existence at each level in [Deuring.all](Proof/ECLevelInert.lean).
The paper uses this statement for $\Delta=-|D|m$ squarefree. The
argument below explains exactly where maximality and squarefreeness
enter.

## A finite set independent of the discriminant

In [Pair](Proof/ECPair.lean) a point $T$ of order $N$ presents
$C=\langle T\rangle$. The curve has two noncommuting geometric
endomorphisms. This rules out ordinary reduction. The
[quotient by isomorphism](Proof/ECIndex.lean) identifies two
presentations when a degree-one isogeny sends the first generator
to a multiple of the second. The multiple still has order $N$, so
the two subgroups agree under the isomorphism.

For such a curve $J$ let $F_J:J\to J^{(\ell)}$ be relative
Frobenius. Its dual is purely
inseparable of degree $\ell$ and hence factors through the next
relative Frobenius. The [two Frobenius steps](Proof/ECTwice.lean)
give a degree-one map $u:J^{(\ell^2)}\to J$ with

$$
u\circ F_{J^{(\ell)}}\circ F_J=[\ell].
$$

A degree-one isogeny is a change of variables. It follows that
$j(J)^{\ell^2}=j(J)$. For each of the finitely many possible
invariants, move all curves with that invariant to a single model
over $k$. Equal images of generators in its finite $N$-torsion
imply isomorphism of pairs. This proves
[finite_index](Proof/ECFinite.lean). Also $[\ell]T$ generates $C$.
Thus any [value on pairs](Proof/ECValues.lean) invariant under
isomorphism and changes of generator, and compatible with Frobenius,
is [fixed by Frobenius squared](Proof/ECFixed.lean) on this index.
This is how the values $P_s$ land in $G=B(\mathbf F_{\ell^2})$.

The same finite list serves all discriminants at the given place.
Nonemptiness in [CMAt.inert](Proof/ECSpecialization.lean) uses the
classification below for one [auxiliary field](Proof/ECField.lean).
Choose a prime $q>4$ with $-q\equiv1\pmod{8N}$ and $-q$ a nonsquare
modulo $\ell$, by the Chinese remainder theorem and Dirichlet's
theorem. The discriminant $-q$ admits the level quotient
$\theta\mapsto0$. The principal class then supplies a pair.

## Connecting two supersingular curves

[Mass.connected](Proof/ECMass.lean) proves that any two supersingular
curves over $k$ admit a separable isogeny between them. The proof
counts actual maps. For an integer radius $L>0$ and a supersingular source $W$, count
pairs $(t,\varphi)$ with supersingular Legendre target

$$
E_t:\ y^2=x(x-1)(x-t),\qquad
\varphi:W\longrightarrow E_t,\qquad
1\leq\deg\varphi\leq L^2,\qquad \ell\nmid\deg\varphi .
$$

Write $M_W(L)$ for this count. Keeping the [parameter and the map](Proof/ECMassBase.lean)
separately makes the multiplicities at $j=0$ and $1728$ transparent.

**Number of targets.** In the local coordinate $Z=-x/y$ the invariant
differential has series $1/H_t(Z)$, with $H_t(0)=1$. Eliminating the
second formal coordinate gives

$$
H_t(Z)^2=1+2(1+t)Z^2+(1-t)^2Z^4.
$$

Since $H_t^\ell\equiv1\bmod Z^\ell$, the coefficient of $Z^{\ell-1}$
in the reciprocal is the same as in $(H_t^2)^{(\ell-1)/2}$. Its
degree in $t$ is at most $(\ell-1)/2$, since each increase of two in
the exponent of $Z$ costs at most one degree in $t$. At $t=0$ the
series is $1/(1+Z^2)$ and the coefficient is $(-1)^{(\ell-1)/2}$.
This evaluation serves only to show that the polynomial is nonzero.
Supersingularity forces its vanishing by the Hasse invariant criterion.
Thus [target_bound](Proof/ECMassHasse.lean) gives at most
$(\ell-1)/2$ target parameters.

**Lower bound for one source.** For $d$ prime to $\ell$, identify
$W[d]$ with $(\mathbf Z/d\mathbf Z)^2$. The graphs of the $d$ scalar
maps on $\mathbf Z/d\mathbf Z$ are distinct subgroups of order $d$,
as one sees by testing the first coordinate $1$. Each gives a
[Vélu quotient](Proof/ECMassVelu.lean) of degree $d$ with
supersingular target. The [graph argument](Proof/ECMassVeluTorsion.lean)
works for composite $d$ as well.

Each quotient admits [twelve markings](Proof/ECMassLabels.lean).
Choose two ordered distinct nonzero points of order two and a square
root of the difference of their abscissas. The change of variables
retains the first abscissa and the signed scale, hence determines
both points and the sign. The six ordered pairs and two signs give
twelve distinct maps with parameter, even when parameters repeat.
Postcomposition with these isomorphisms preserves the quotient
kernel. For a fixed kernel one can cancel the quotient map on the
right. Thus the count at degree $d$ is at least $12d$.

Take $L$ divisible by $\ell$. The allowed degrees pair under
$d\mapsto L^2-d$, and their number is $(\ell-1)L^2/\ell$. The
[sum over complete blocks](Proof/ECMassSum.lean) gives the
[lower bound](Proof/ECMassLower.lean)

$$
M_W(L)\geq
12\sum_{\substack{1\leq d\leq L^2\\ \ell\nmid d}}d
=\frac{6(\ell-1)}{\ell}L^4.
$$

**Upper bound for one target.** Consider all homomorphisms from $W$ to a
fixed curve $V$, including zero. Their additive group is free of
rank at most four. The [rank bound](Proof/ECMassRank.lean) is immediate
if the group is zero. Otherwise postcompose with the dual of a fixed
nonzero map to embed it in $\operatorname{End}(W)$. On the
$2$-adic Tate module, the [integral matrices](Proof/ECMatrix.lean)
have determinant equal to degree, as explained below. Their trace is

$$
\operatorname{tr}(z)=1+\deg z-\deg(1-z).
$$

Choose endomorphisms $u_i$ whose matrices form a basis of the
$\mathbf Q_2$-span of the image. There are at most four. The
integer coordinates $\operatorname{tr}(u_i z)$ detect $z$. If they
vanish, taking linear combinations gives
$\operatorname{tr}(z)=\operatorname{tr}(z^2)=0$, by pairing with
$1$ and $z$ respectively. The determinant then vanishes, so $z=0$.
This embeds the group in a free integral group of rank at most four.

In an integral basis $f_1,\ldots,f_h$ of the group of maps let $A$
be the Gram matrix of the polarization

$$
b(f,g)=\deg(f+g)-\deg f-\deg g.
$$

Then $x^{\mathsf t}Ax=2\deg(\sum x_i f_i)$. This [integral form](Proof/ECMassCoordinates.lean)
is positive on nonzero integral vectors. Clearing denominators and
using density gives real semidefiniteness. A zero determinant would
give a nonzero rational null vector, so the [real form](Proof/ECMassPositive.lean)
is positive definite.

In rank four we claim that $\ell^2\mid\det A$.
Let $u_i,v_i$ now denote the pullback scalars on invariant differentials
for $f_i$ and its dual. Polarize $\widehat f f=[\deg f]$ and take
differentials. In $k$ the resulting entries satisfy

$$
A_{ij}=v_i u_j+u_i v_j.
$$

The [rank modulo the characteristic](Proof/ECMassDifferential.lean)
is therefore at most two. Every entry of $\operatorname{adj}(A)$ is
divisible by $\ell$. Taking determinants gives
$\ell^4\mid(\det A)^3$, hence [the square divisor](Proof/ECMassDivisor.lean)
$\ell^2\mid\det A$.

The [lattice count](Proof/ECMassLattice.lean) divided by $L^h$ tends
to the volume of $\{x\in\mathbf R^h:x^{\mathsf t}Ax\leq2\}$ by the
Riemann sum theorem. The region is bounded and convex with boundary
of measure zero. In dimension four a linear change of variables
takes it to the ball of radius $\sqrt2$, giving
[volume](Proof/ECMassVolume.lean)

$$
\frac{2\pi^2}{\sqrt{\det A}}\leq\frac{2\pi^2}{\ell}<\frac{22}{\ell}.
$$

In smaller dimensions the count is $o(L^4)$. In either case
[upper](Proof/ECMassUpper.lean) bounds the number of maps of degree
at most $L^2$ by $22L^4/\ell$ for all sufficiently large $L$.

**The common target.** Choose such an $L$ divisible by $\ell$ for both
sources $W,V$ and every one of the finitely many targets. If the two
sets of target parameters were disjoint, each target would contribute
to at most one count. The resulting inequalities would be

$$
12\,\frac{\ell-1}{\ell}L^4
\leq M_W(L)+M_V(L)
\leq 11\,\frac{\ell-1}{\ell}L^4.
$$

Thus there are maps $f:W\to E_t$ and $g:V\to E_t$ in the two counts.
The composite $\widehat g f$ has degree prime to $\ell$ and is
[separable](Proof/ECSeparable.lean).

## The integral action and the ternary lattice

For every prime $r\ne\ell$ one can prescribe the basis of $J[r]$
before constructing the integral action on $T_rJ$. Indeed, the
transition maps on the geometric $r$-power torsion are surjective,
and the kernel of the first projection from $T_rJ$ is $rT_rJ$.
Lift the two basis vectors along this projection. Nakayama's lemma
makes them generators of the free module of rank two, hence a basis.
Their projections are bases of $J[r^a]$ over
$\mathbf Z/r^a\mathbf Z$ for every $a\geq1$.

In [matrices](Proof/ECMatrix.lean) an endomorphism acts on each
compatible sequence of points. Projecting the basis expansion of
each image shows that reduction of the integral matrix gives the
matrix of the actual torsion action. By Weil duality its determinant
is the degree modulo $r^a$ for every $a$. This proves the determinant
identity in $\mathbf Z_r$. Applying it also to $1-z$ gives the trace
formula used in the count. The representation is faithful since every
nonzero endomorphism has positive degree. Thus Cayley-Hamilton gives the integral
[characteristic identity](Proof/Endomorphisms.lean)

$$
z^2-\operatorname{tr}(z)z+\deg z=0.
$$

Take noncommuting $x,y\in\operatorname{End}(J_s)$. The matrix of
$xy-yx$ has nonzero determinant over $\mathbf Q_r$. In a relation
$A(x)+B(x)y=0$ with $A,B$ of degree at most one, commuting with
$x$ gives $B(x)(xy-yx)=0$. Thus $B(x)=A(x)=0$. Commuting each
with $y$ kills its linear coefficient. This gives [four independent
matrices](Proof/ECSpan.lean) $1,x,y,xy$. Together with the trace
bound this proves [rank four](Proof/ECFour.lean) over $\mathbf Z$.
The [level order](Proof/ECLevel.lean) contains
$N\operatorname{End}(J_s)$, so it too has rank four. It comes with
two ring homomorphisms, the scalar on $C_s$ modulo $N$ and the
[multiplier on invariant differentials](Proof/ECMultiplier.lean)
in $k$.

For a unit $u$, $\deg(1-u)+\deg(1+u)=4$. If $u\ne1$ acted
trivially on the tangent line, the characteristic identity for $1-u$
would make its positive degree divisible by $\ell>3$. This proves
faithfulness on units. For $u\ne\pm1$, positivity of both degrees
also forces the trace to be $-1,0$ or $1$. Hence every unit has
fourth or sixth power one. The group embeds in the twelfth roots of
unity in $k$, so is cyclic. Applying the power bound to a generator
and using $-1$ gives [the orders $2,4,6$](Proof/UnitOrders.lean).

The [trace-zero module](Proof/PureModule.lean) and its
[metric](Proof/OrderMetric.lean) are

$$
L_s=(\mathbf Z+2R_s)\cap\ker\operatorname{tr},\qquad
\langle x,y\rangle=-\operatorname{tr}(xy),\qquad
Q_s(x)=\tfrac12\langle x,x\rangle=\deg x.
$$

The trace kernel has rank three since $\operatorname{tr}(1)=2$.
It contains $L_s$, which in turn contains twice the kernel. The
characteristic identity gives $x^2=-\deg x$ there. This proves
positivity and evenness.
Two independent orthogonal pure elements can be chosen by clearing
denominators in orthogonalization. They anticommute, and their product
is orthogonal to both. If their degrees are $a,b$, the three degrees
are $a,b,ab$. These [rational coordinates](Proof/PureNorm.lean)
give Gram determinant $8a^2b^2$ in this basis.

For $r\nmid 2N\ell$, an endomorphism killing $J_s[r]$
[factors through multiplication by $r$](Proof/ECFactor.lean).
For a separable map use inclusion of kernels. If its differential
vanishes, subtract $[r]$ to obtain a separable map with the same
restriction to $J_s[r]$. If $r z$ preserves $C_s$, so does $z$,
since multiplication by $r$ is invertible on $J_s[N]$. Thus the
action embeds $R_s/rR_s$ into $M_2(\mathbf F_r)$. Both have
$r^4$ elements, giving [surjectivity](Proof/Saturated.lean).
To obtain a traceless lift of $M$ with $\operatorname{tr}M=0$,
lift $M/2$ to $z$ and take
$2z-\operatorname{tr}(z)$. The [local degree form](Proof/GoodTorsion.lean)
is therefore $-x^2-yz$ in the coordinates of a traceless matrix.
It has nonsingular polarization. This proves both properties of the
[Gram determinant](PrimeTwists/GramData.lean) used in the paper.
It is twice a rational square and its prime divisors divide $2N\ell$.

## Obtaining a separable map of the prescribed CM type

Suppose $a:O\to\operatorname{End}(W)$ is any action over $k$.
A nonzero point of order $\ell$ would generate the whole geometric
$\ell$-torsion. The scalars of the action on that cyclic group would
give a map $O\to\mathbf F_\ell$, taking $2\theta-1$ to a square
root of $\Delta$. Inertness excludes this, proving
[supersingularity](Proof/ECInertSS.lean).

We also need noncommuting endomorphisms to place $W$ in our index.
By connectivity there is a separable isogeny
$\varphi:W^{(\ell)}\to W$. If an endomorphism $z$ commutes with
$\varphi F_W$, naturality of Frobenius and cancellation of $F_W$
give $z\varphi=\varphi z^{(\ell)}$. Since $\varphi$ has nonzero
differential, the tangent scalar of $z$ is then fixed by Frobenius.
For $z=a(2\theta-1)$ this scalar is a nonzero square root of the
nonsquare $\Delta$ modulo $\ell$, and Frobenius negates it. This
proves [inert_noncomm](Proof/ECSSAction.lean).

Let $a,b$ be actions of type $\tau$ on $W,V$ respectively. Start
with any separable isogeny $\varphi:W\to V$ from connectivity.
To impose $O$-linearity while retaining separability, put

$$
\psi=b(\theta)\varphi+\varphi a(\theta)-\varphi .
$$

Expanding $b(\theta)\psi-\psi a(\theta)$ and substituting
$\theta^2=\theta-c$ gives zero. This suffices for every element
of $O$. On invariant differentials

$$
\psi^*\omega_V=(2\tau(\theta)-1)\,\varphi^*\omega_V .
$$

The scalar has square $\Delta\ne0$ in $k$. The differential is
therefore nonzero, so $\psi$ is a separable $O$-linear isogeny.
This is [linear_isogeny](Proof/ECLinear.lean). The equality of
tangent types is essential here.

## Descent by an ideal of prime or prime-square norm

Write $z=a(\theta)$ and $P(X)=X^2-X+c$. We first record the
[degree calculation](Proof/ECChar.lean)

$$
\deg(z-[m])=P(m)\qquad(m\in\mathbf Z).
$$

The two factors $z-[m]$ and $z-1+[m]$ multiply to $[-P(m)]$.
Their degrees thus have product $P(m)^2$. The sum of the factors
is $2z-1$, of degree $4c-1$ by squaring, and their difference is
$[1-2m]$. The parallelogram identity gives the sum of their degrees
as $2P(m)$. Both degrees are $P(m)$. Polarizing on $1,z$ now gives
the [norm formula](Proof/ECNorm.lean)

$$
\deg a(x+y\theta)=x^2+xy+cy^2=\mathrm N((x+y\theta)).
$$

For each prime $r\ne\ell$, the action of $z$ on $W[r]$ is
[nonscalar](Proof/ECNonscalar.lean). Otherwise $z-[m]$ kills
$W[r]$ for some $m$. Factoring through $[r]$ gives
$r^2\mid P(m)$ and likewise $r^2\mid P(m+r)$. Subtraction forces
$r\mid 2m-1$. But then

$$
r^2\mid (2m-1)^2-4P(m)=\Delta,
$$

contrary to squarefreeness. The argument covers $r=2$ and the
primes ramifying in $K$.

Now fix a target $(V,b)$ of type $\tau$. Among all separable
$O$-linear isogenies $f:W_i\to V$, **allowing the source class $i$
to vary**, choose one of least degree. Existence follows by applying
the preceding construction to $W_1$. If the degree exceeds one,
the geometric kernel has order $\deg f$ by separability. It contains
a point $T$ of prime order $r$. Supersingularity gives $r\ne\ell$.
Both $T$ and $a_i(\theta)T$ are in the kernel.

Write $W_i[I]$ for the points killed by all $a_i(z)$ with $z\in I$.
The [ideal step](Proof/ECTorsionIdeal.lean) constructs a nontrivial
ideal with $W_i[I]\subseteq\ker f$.

* If $a_i(\theta)T$ lies outside the line of $T$, these two points
  [span the full torsion plane](Proof/ECTorsionSpan.lean).
  Take $I=rO$, of norm $r^2$.
* Otherwise $O$ acts on $\langle T\rangle$ by a surjective map
  $O\to\mathbf F_r$ sending $\theta$ to some $m\bmod r$. Its
  kernel $I$ has norm $r$ and contains $r$ and $\theta-m$.
  Thus $W_i[I]$ lies in the $m$-eigenspace in $W_i[r]$. This
  eigenspace contains $T$ and has dimension one by nonscalarity.
  This handles a repeated root of $P$ modulo $r$ as well.

Set $j=[I]^{-1}i$. The family supplies $\mu:W_i\to W_j$ of
degree $\mathrm N I$, prime to $\ell$. Since each nonzero element
of $I$ acts through $\mu$, we have
$\ker\mu\subseteq W_i[I]\subseteq\ker f$. Only these inclusions
are needed. By [separable factorization](Proof/ECSeparable.lean),
$f=g\mu$ for a separable isogeny $g:W_j\to V$. Right cancellation
of $\mu$ in the intertwining equations gives $O$-linearity of $g$.
Its degree is $\deg f/\mathrm N I<\deg f$. This is the
[strict descent](Proof/ECDescent.lean) that proves the minimum is one.

## The centralizer and uniqueness of the class

The action $a$ is [faithful](Proof/ECNormInj.lean). The geometric
endomorphism ring has characteristic zero even in characteristic
$\ell$, and a nonzero ideal of $O$ meets $\mathbf Z$ nontrivially.
For $z=a(\theta)$ we have $\widehat z=1-z$ since $z(1-z)=[c]$
and $\deg z=c$.

Let $f$ commute with the action. Set $t=b(f,1)$ and $u=b(f,z)$
using the degree polarization $b$ from the count. Then $\widehat f=t-f$ and
$\widehat f z+\widehat z f=[u]$. It follows that

$$
(2z-1)f=tz-u,\qquad
\Delta f=(2z-1)(tz-u)\in a(O).
$$

If $\Delta f=a(\gamma)$, the characteristic equation of $f$
makes $\gamma/\Delta$ integral over $O$ in its fraction field.
The full ring of integers is integrally closed. Consequently
$f=a(\gamma/\Delta)$. This is the integral
[centralizer theorem](Proof/ECCentral.lean) used here.

Suppose $e:W_i\to W_j$ is an $O$-linear isomorphism. Choose any
integral ideal $I$ representing $ij^{-1}$ and the corresponding
$\mu:W_i\to W_j$. The endomorphism $e^{-1}\mu$ centralizes the
action, so equals $a_i(\alpha)$ for some nonzero $\alpha\in O$.
The degree calculation gives $\mathrm N((\alpha))=\mathrm N I$.
For each $0\ne z\in I$ we have

$$
a_i(z)=(\nu_z e)a_i(\alpha).
$$

Commuting the equality with $a_i(O)$ and cancelling $a_i(\alpha)$
shows that $\nu_z e$ also centralizes the action. Apply the same
centralizer theorem and faithfulness to get $\alpha\mid z$ in $O$.
Thus $I\subseteq(\alpha)$, and equality of norms implies equality of
ideals. This proves [class_free](Proof/ECFree.lean), hence $i=j$.
Together with the minimal degree argument this completes
[Family.deuring](Proof/ECDeuring.lean) before imposing the level.

## A unique subgroup at the full cyclic level

Fix an action $a$ on $W$ and a unital ring map
$q:O\to\mathbf Z/N\mathbf Z$. Its restriction to the integers is
surjective. The value $\alpha=q(\theta)$ is a root of $P$ modulo
$N$, and $(2\alpha-1)^2=\Delta$ is a unit by the splitting
hypothesis. A [tuple of local roots](Proof/CyclicLevel.lean) at
the full prime powers dividing $N$ is equivalent to such a quotient
map by the Chinese remainder theorem. Its kernel determines the map,
since every residue is represented by an integer.

On $W[N]$, a free module of rank two over $\mathbf Z/N\mathbf Z$,
let $Z$ be the matrix of $a(\theta)$. The determinant formula on
torsion and the integral degree calculation give
$\det(Z-m)=P(m)\bmod N$ for every integer $m$. Form

$$
U=Z-(1-\alpha)I_2,\qquad
\det U=0,\qquad \operatorname{tr} U=2\alpha-1,\qquad
(Z-\alpha I_2)U=0.
$$

Here the trace follows by evaluating the determinant also at $U-1$.
The following [matrix argument](Proof/ECLine.lean) works over
the full residue ring. At each prime power dividing $N$, some
diagonal entry of $U$ is a unit. Choose the corresponding column
locally, and combine the choices to obtain $v$ in the image and a
linear functional $\lambda$ with $\lambda(v)=1$. This gives $v$
additive order $N$. For any $w$ in the image,
$\det(v,w)=0$ implies $w=\lambda(w)v$ by expanding in the two
coordinates. The [image is cyclic](Proof/ECGenerator.lean).

Every $\alpha$-eigenvector $w$ of $Z$ satisfies
$Uw=(2\alpha-1)w$. Since this scalar is a unit, the image is the
whole eigenspace. As $\theta$ generates $O$, [unique_line](Proof/ECUnimodular.lean)
gives exactly one cyclic subgroup of order $N$ with action $q$.
The proof applies in positive characteristic with repeated prime
factors of $N$, including powers of two.

Transport this subgroup on $W_i$ to the chosen
[representative of the pair](Proof/ECOnRep.lean). Changing generators
preserves all scalars. This realizes $(q,i)$. Conversely two
actions giving the same $(q,i)$ are isomorphic as actions on curves,
and uniqueness of the subgroup forces that isomorphism to preserve
the level. Thus their underlying pair indices agree. On one
representative the automorphisms preserving the subgroup are
exactly $R_s^\times$. In fact a degree-one endomorphism preserving
the subgroup has inverse equal to its dual, which is its trace
minus itself. By [conjugacy](Proof/ECStabilizer.lean) the two
actions are conjugate by a unit, and conversely any such conjugation
preserves both coordinates. This proves the asserted
bijection. In particular, a fixed $q$ leaves exactly
[one copy of the class group](Proof/ClassPacket.lean).

## Reading the orientation on the norm shell

Take $\Delta=-|D|m$ as in the paper, with $m$ squarefree and
$(|D|,2N\ell)=1$. A vector $x\in L_s$ with $Q_s(x)=|D|m$ has
$x^2=\Delta$. Since the degree is odd, the scalar part of $x$
modulo $2R_s$ is odd. Otherwise the degree would be divisible by
four. Thus $x=2y-1$ with $y\in R_s$ and $P(y)=0$. The
[odd shell equivalence](PrimeTwists/OrderLattice.lean) and
[fullEmbedding](Proof/FullEmbedding.lean) identify these vectors
with the embeddings $a:O\to R_s$ by $y=a(\theta)$. The
identification respects [conjugation and negation](PrimeTwists/OrderAction.lean).

Use the [residue map](Proof/CMResidue.lean) of a chosen embedding
of $K$ at the fixed place for $\tau$. Write
$t_0=\tau(2\theta-1)$. Since $2$ is invertible in $k$, specifying
the tangent scalar $t(x)=t_0$ is equivalent to specifying the
[entire tangent type](Proof/CMType.lean) of $a$. Therefore the
classification gives [Setting.param](Proof/EmbeddingClasses.lean),
a bijection from orbits at $t_0$ to pairs $(q,i)$. On each orbit
the level scalars are the reductions of $q(\theta)$.

For $p^e\parallel N$ let $\alpha_p$ be this scalar modulo $p^e$.
The label $2\alpha_p-1$ determines it modulo $p^e$ for odd $p$.
At $2^e\parallel N$ one keeps the label modulo $2^{e+1}$.
The [extra digit](PrimeTwists/DyadicCoordinate.lean) distinguishes
the two roots already at $e=1$, where the labels are $3$ and $1$
modulo $4$. The subgroup itself still has $2$-part of order $2^e$.

The other tangent is $-t_0\ne t_0$. The substitution
$\theta\mapsto1-\theta$ negates $x$ and complements every
$\alpha_p$ simultaneously. Exactly one orbit in each conjugate
pair has tangent $t_0$, because unit conjugation preserves the
differential. [OrientedLift](Proof/OrientedLift.lean) recovers the
unordered correspondence by selecting this member. To realize a
prescribed tuple at $-t_0$, take the complementary tuple at $t_0$
and conjugate the action. [LevelPairs](PrimeTwists/LevelPairs.lean)
therefore uses the same place and pair indices for both tangents.
There is no factor of two in the count at a fixed orientation.

## The isogenies and their pairing multipliers

Suppose two oriented actions have the same level quotient and
classes $[I]$ and $1$. Use the isomorphisms to the family to carry
the map $W_{[I]}\to W_1$ back to these representatives. This
[isogeny towards the principal class](Proof/ECLevelInert.lean)
commutes with the full $O$-actions and has degree $h=\mathrm N I$.
For the application choose $h$ prime to $2N\ell|\Delta|$.

For each $r\mid D$ choose one primitive $r$-th root of unity for
all curves. Rescaling the second vector in a torsion basis gives the
[normalized frames](Proof/ECFrame.lean) in which the Weil pairing
has exponent $B_r(v,w)=\det(v,w)$. The matrix $T$ of the isogeny
in the two frames satisfies

$$
X'T=TX,\qquad B_r(Tv,Tw)=hB_r(v,w),\qquad
\det T=h\bmod r\ne0,
$$

where $X,X'$ are the actions of $2\theta-1$. Indeed the
[map of torsion points](Proof/ECTransport.lean) intertwines every
element of $O$. Duality gives the multiplier $h$, and evaluation
on the standard basis gives the [determinant](Proof/TorsionAction.lean).
[Data.classification](Proof/ECClass.lean) supplies these comparisons
in the common [special fibre](Proof/SpecialFibre.lean). At the
opposite tangent both operators change sign. Any further changes
of representatives by units preserve the determinant, as checked in
[OrbitTransport](PrimeTwists/OrbitTransport.lean). The resulting
relative signs in the [oriented sum](Orbits.md) compare each class
to the principal one.

## The interface with reduction of complex CM points

The [specialization statement](Proof/ECReductions.lean) fixes the
target curve $B$, its conductor $N$, the algebraic class images
$X(q,i)$ for each field, and a choice of CM type for each field.
One exceptional integer for $B$ is chosen before the prime, the
place and the quadratic field. At each eligible place there is one
function $v$ on pairs with the invariance and Frobenius properties
used above. For each permitted field unramified at $\ell$, the
required data are a family as above and the individual evaluations

$$
v(W_i,T)=\operatorname{red}_{\ell} X(q,i)
\quad\text{whenever}\quad
\begin{cases}
\operatorname{ord}(T)=N,\\
a_i(z)T=q(z)T\quad(z\in O).
\end{cases}
$$

The statement also requires these data for the conjugates of the
class images, with the correspondingly conjugated CM type. At an
inert prime use the original family. Invariance under isomorphism
carries each evaluation to its representative. Thus
[Deuring.with_level](Proof/ECLevelInert.lean) gives the individual
specializations and comparison isogenies in
[Lifting](Proof/ECGeometry.lean). The [passage to norm shells](Proof/TypedReduction.lean)
and [choice of representatives](Proof/ClassReduction.lean) preserve
the original seed by excluding primes dividing its chosen ideal norms.
At other discriminants the representatives can be chosen after $\ell$.

There is a second use of the same data when $\ell$ splits in $K$.
Choose a [prime ideal](Proof/SplitIdeal.lean) $\mathfrak p$ of
norm $\ell$ containing some $z$ with $\tau(z)\ne0$. At most one of
the two primes above $\ell$ can be contained in $\ker\tau$.
The inclusion isogeny $W_{[\mathfrak p]i}\to W_i$ is separable
because $a_{[\mathfrak p]i}(z)$ factors through it and has nonzero
differential. Its dual is relative Frobenius followed by an
isomorphism. As $\ell\nmid N$, the isogeny takes a generator of the
[chosen level subgroup](Proof/ECLevelSplit.lean) to a generator.
Consequently, for $Y_i=v(W_i,T_i)$ at one fixed quotient $q$,

$$
\operatorname{Frob}_\ell(Y_i)=Y_{[\mathfrak p]i}
\qquad\text{for every }i .
$$

The [same ideal](Proof/ECSplit.lean) works across the entire family.
For a given field and level quotient, reduction separates the finite
set of class images and all their conjugates outside finitely many
primes. This gives the [split Frobenius action](Proof/SplitReduction.lean)
on the algebraic points.

[SpecializationAt.cm](Proof/ECFromDeuring.lean) combines the inert
and split arguments. Its input describes the reductions of individual
curves, their actions, ideal inclusions and values. Its conclusions
supply the oriented lifting correspondence and the Frobenius
permutation used in the genus argument. Constructing that input from
the complex CM family and the chosen parametrization is a separate
step.
