# First descent from a genus point

The descent in this and the next chapter uses [Kolyvagin's Euler
system method](https://doi.org/10.1007/978-0-8176-4575-5_11).
For the extension to ring class characters see
[Bertolini and Darmon, Theorem 2.2](https://math.mcgill.ca/darmon/pub/Articles/Research/04.Kolyvagin-descent/paper.pdf#page=2)
and [Nekovář, Theorem 3.2](https://webusers.imj-prg.fr/~jan.nekovar/pu/euler.pdf#page=19).
In particular [Nekovář, Theorem 7.3 and §7.5](https://webusers.imj-prg.fr/~jan.nekovar/pu/euler.pdf#page=45)
treats the two primes for a quadratic character, including losses at
two. We work with the two rational twists directly. We construct
integral derivative cocycles and compare their local orders through
the size of a pairing kernel.

Let $B/\mathbf Q$ have conductor $N$, let $P$ be the rational
[parametrization](Proof/ECCharts.lean) used to form the CM images,
and let $D,d$ be a
[Heegner pair](PrimeTwists/CMInput.lean) at level $N$. Thus the two
factors are coprime squarefree integers congruent to $1$ modulo $4$,
with $|D|>2$, $|d|>1$, and
$\Delta=Dd<-4$. We have $\Delta\equiv1\pmod 8$ and every prime of
the level splits in $K=\mathbf Q(\sqrt{\Delta})$. Put
$G=\operatorname{Gal}(\overline{\mathbf Q}/\mathbf Q)$, write
$\chi_D,\chi_d$ for the two quadratic characters, and put
$\kappa=\chi_D\chi_d$. Fix a complex conjugation $c$ in $G$.

For the marked CM pairs $(A_i,T_i)$ indexed by the ideal classes of
$O=\mathcal O_K$, let $\eta$ be the genus character of the factorization.
Write the group law additively and set

$$
X=\sum_{i\in\operatorname{Pic}(O)}\eta(i)P(A_i,T_i),
\qquad Z=X-\chi_D(c)cX .
$$

The first descent proves the following implication.

$$
Z\ \text{has infinite order}\quad\Longrightarrow\quad
\operatorname{rank}B^{(D)}(\mathbf Q)=0,\qquad
\operatorname{rank}B^{(d)}(\mathbf Q)>0 .
$$

The argument uses one auxiliary inert prime at a time. Its key
estimate compares two evaluations in the same local cohomology group.
If a rational point of infinite order existed on the opposite twist,
these evaluations would force a lower bound of order $m^3$ for a group
of order at most $4m^2$, with $m$ an arbitrarily large power of $2$.
The constants lost in the lower bound must be fixed before choosing
$m$. We give the construction and keep track of these losses.

## Which twist has rank zero

For $g\in\ker\kappa$ the two characters agree.
[CM reciprocity](PrimeTwists/CMReciprocity.lean) gives a translation
$i\mapsto t_g i$ on the marked images with
$\eta(t_g)=\chi_D(g)=\chi_d(g)$. Indeed at a split prime $r$ the
translating ideal has norm $r$, so its genus sign is the quadratic
symbol of $D$ at $r$. Chebotarev realizes the required finite action
by such a Frobenius up to conjugation. The two primes above $r$ give
the same sign. Reindexing the [class sum](PrimeTwists/ClassPoint.lean)
therefore gives $gX=\chi_d(g)X$.
Since $\kappa(c)=-1$, we have $cZ=-\chi_D(c)Z=\chi_d(c)Z$.
Normality of $\ker\kappa$ gives the same eigencharacter on both terms
of $Z$ over $K$. Hence $gZ=\chi_d(g)Z$ for every $g\in G$.
This [eigencharacter](Proof/ProjectEigen.lean) descends $Z$ to a
rational point on $B^{(d)}$.

For the vanishing assertion take $E=B^{(D)}$ and use the twisting
isomorphism $e:E\to B$ over $\overline{\mathbf Q}$, with
$e(gQ)=\chi_D(g)g e(Q)$. The point $Y=e^{-1}Z$ has infinite order
and satisfies

$$
gY=\kappa(g)Y .
$$

We will prove that every $R\in E(\mathbf Q)$ is torsion. The geometric
data needed for this are made explicit in [KDEuler](Proof/KDEuler.lean).
Choose one open normal subgroup $H\subseteq\ker\kappa$ of $G$ and
put $L=[G:H]$. For each sufficiently large inert prime $q$, write
$n=q+1$, let $\sigma$ be the chosen arithmetic Frobenius lift at $q$,
and use a bar for reduction at its place. Write $F$ for the $q$-power
Frobenius on the good fibre of $E$ and $a=a_q(E)=q+1-\#E(\mathbf F_q)$.
Thus $\overline{\sigma Q}=F\overline Q$. Write $I_r$ for inertia
at the chosen place over each rational prime $r$.

We need a locally constant homomorphism
$\delta:H\to\mathbf Z/n\mathbf Z$ and points
$\alpha_j\in E(\overline{\mathbf Q})$, indexed by
$j\in\mathbf Z/n\mathbf Z$, satisfying

$$
\begin{aligned}
\delta(g^{-1}hg)&=\kappa(g)\delta(h),&
 h\alpha_j&=\alpha_{j+\delta(h)},\\
\sum_j\alpha_j&=aY,&
 \overline{g\alpha_j}&=\kappa(g)F\overline Y
\end{aligned}
$$

for all $g\in G$ and $h\in H$. Also $\delta$ vanishes on $H\cap I_r$
for $r\ne q$, and $\delta(h)$ is odd whenever $h\in H$ acts on
$\mu_q$ by a nonsquare exponent modulo $q$. Parity is well defined
since $n$ is even. The last reduction identity includes conjugations
that move the chosen place. This extra strength will let us transfer
a cocycle from $H$ to $G$.

## Numbering the cyclic subgroups simultaneously

First work on the principal CM curve $A_1$. The action of
$\theta=(1+\sqrt{\Delta})/2$ on $A_1[q]$ satisfies

$$
\theta^2-\theta+(1-\Delta)/4=0 .
$$

For an inert $q$ the polynomial is irreducible modulo $q$.
The two-dimensional $\mathbf F_q$-space $A_1[q]$ is therefore a line
over $\mathbf F_{q^2}$. Its subgroups of order $q$ are the
$\mathbf F_q$-lines. After choosing an initial line and a generator,
the cyclic group $\mathbf F_{q^2}^{\times}/\mathbf F_q^{\times}$
numbers them by $\mathbf Z/n\mathbf Z$.

An automorphism commuting with $\theta$ acts by multiplication and
translates the numbering. If its displacement is even, the multiplier
is a scalar in $\mathbf F_q^\times$ times a square, so its determinant
over $\mathbf F_q$ is a square. The [Weil pairing](Proof/KDDet.lean)
identifies the determinant for any automorphism fixing the equation
with its exponent on $\mu_q$. This proves the parity assertion.
An invertible map intertwining $\theta$ with $1-\theta$ acts by a
multiplier followed by field conjugation. The latter raises to the
$q$th power and hence acts by inversion modulo scalars. Such a map
acts on the labels by $j\mapsto b-j$ for some $b$.
See [KDWheelSubgroup](Proof/KDWheelSubgroup.lean) and
[KDWheelGal](Proof/KDWheelGal.lean).

To obtain the conjugation law for every $g\in G$ we need a comparison
of $gA_1$ with $A_1$. Here is how the
[orbit calculation](Proof/KDOrbit.lean) supplies it. At a large split
prime $r$, choose an ideal $\mathfrak r$ of norm $r$ containing an
element with nonzero image under the reduced tangent character.
The ideal inclusion $A_{[\mathfrak r]i}\to A_i$ on the reduced family
is separable, since the endomorphism of that element factors through
it and has nonzero differential. The dual is relative Frobenius up
to isomorphism. Thus on the whole list of reduced invariants

$$
\overline{j(A_i)}^{\,r}=\overline{j(A_{[\mathfrak r]i})}.
$$

For $g$ fixing $K$, apply Chebotarev to the finite list of conjugate
invariants together with $\sqrt{\Delta}$. It gives a split $r$ and
$u\in G$ with $\operatorname{Frob}_r(ux)=u(gx)$ on this list.
Apply the reduced identity to the family conjugated by $u$. We may
avoid all primes where distinct entries have equal reductions, by
clearing denominators of the inverses of their nonzero differences.
The resulting equality in characteristic zero represents $g$ on the
whole list by one class translation.

The [principal invariant is real](Proof/KDReal.lean). Its lattice
can be scaled to $O$, where conjugation permutes the terms of the
absolutely convergent invariant sums. Thus for $g$ outside
$\ker\kappa$ we can use $gc$ to identify $g j(A_1)$.
Ideal inclusions and their duals now supply
[isogenies](Proof/KDTransport.lean) from each conjugate of $A_1$ to
$A_1$, and from $A_1$ to each $A_i$. Only finitely many conjugate
equations occur, so choose these maps once and take $q$ larger than
their degrees. Each gives an isomorphism on $q$-torsion.

Choose $H$ small enough to fix the equations, markings, CM action
and these maps. The composite of $g$ on points with the chosen
isogeny $gA_1\to A_1$ intertwines $g^{-1}hg$ with $h$.
It commutes with $\theta$ if $\kappa(g)=1$ and intertwines $\theta$
with $1-\theta$ otherwise. In fact, for a chosen isogeny
$\psi:gA_1\to A_1$, compare $\psi\circ g(\theta)$ with
$\theta\circ\psi$ or $(1-\theta)\circ\psi$ according to the sign.
Here $g(\theta)$ denotes the conjugated endomorphism on $gA_1$.
The two maps have the same multiplier on invariant differentials
by the tangent type of the CM action. Their difference has zero
differential and vanishes since every nonzero isogeny in
characteristic zero is separable. The translations and reflections
above give precisely $\delta(g^{-1}hg)=\kappa(g)\delta(h)$.
Transport the numbering to $A_i[q]$ by the fixed isogenies. The same
$\delta$ works for every $i$.
See [KDThetaTransport](Proof/KDThetaTransport.lean),
[KDPrincipal](Proof/KDPrincipal.lean) and
[KDLinearNumber](Proof/KDLinearNumber.lean).

## Inertia away from the auxiliary prime

There is one more condition on $H$. Its intersection with inertia at
$r\ne q$ must act trivially on $A_1[q]$, uniformly in $q$.
The given equation is good away from finitely many primes.
At each remaining place we use an isomorphic good equation over
$\overline{\mathbf Q}$ and include that equation and the isomorphism
among the fixed data. Here integrality at $2$ matters.

For a multiplicative valuation $v$, suppose some $v(j)>1$ and take
the least such value in the finite family. Since $2$ splits, there
are two distinct degree-two kernels with targets in the family. Each
has a parameter $t$ with

$$
jt=(t+16)^3,\qquad j't^2=(t+256)^3
$$

where $j'$ is the target invariant. If $v(t)>1$, then
$v(j)=v(t)^2$ and $v(j')=v(t)>1$, contradicting minimality.
Two distinct integral parameters cannot occur either. Subtract the
two cubic identities for $j$ and divide by the difference of the
parameters to obtain an integral expression for $j$. The two marks
are distinct since $j$ is different from $0$ and $1728$.
This proves $v(j)\le1$.

The [good model construction](Proof/KDGood.lean) uses
$y^2=x^3+t x^2+x$ when $2$ is a unit, and
$y^2+txy+y=x^3$ above $2$. In the first case solve
$(u+1)^3=(j/256)u$ and take $t^2=u+4$. In the second solve
$(u+3)^3(u+27)=ju$ and take $t^3=u+27$. These are monic equations
in $u$ with integral coefficients and unit constant term. Thus $u$
is a unit, and the discriminants $16u$ and $u$, respectively, are
units. Over the algebraic closure equality of invariants gives the
required isomorphism. Inertia fixes reductions and reduction is
injective on torsion of order prime to $r$. This proves the uniform
claim in [KDGoodGal](Proof/KDGoodGal.lean). All finitely many
stabilizer conditions can be met by a single open normal subgroup.

## The quotient values at the inert prime

Let $U_{i,j}$ be the subgroup with label $j$ on $A_i$. Take $q$ prime
to $N$, and write $T_i'$ for the image of $T_i$ on the quotient in
each term. The [Hecke identity](Proof/HCompare.lean) gives a common
point $R_q$ independent of the marked pair such that

$$
\sum_j P(A_i/U_{i,j},T_i')=a_q(B)P(A_i,T_i)+R_q .
$$

Put $B_j=\sum_i\eta(i)P(A_i/U_{i,j},T_i')$. The two independent
quadratic characters attain $-1$ simultaneously. Reciprocity
therefore gives a [class of sign minus one](Proof/ClassCharacter.lean).
Permuting the classes by it shows that $\sum_i\eta(i)=0$.
Consequently $\sum_j B_j=a_q(B)X$. Galois equivariance of
the quotient and invariance under isomorphism give
$hB_j=B_{j+\delta(h)}$.

To calculate $\overline{gB_j}$, start with the family conjugated by
$g$, including its conjugated tangent character. Put it on good
models and specialize the action of $O$. Inertness implies
[supersingularity](Proof/KDFrobCM.lean). Indeed a nonzero geometric
$q$-torsion group would be a one-dimensional $\mathbf F_q$-space
with an action of $\mathbf F_{q^2}$, which is impossible. Thus every
point of each degree-$q$ kernel specializes to the origin.

The following coordinate argument identifies the marked quotient.
Let $\varphi:A\to A'$ be one such isogeny, with good source equation,
and choose $U$ with nonzero reduction. Off the kernel the
[vertical line product](Proof/KDProduct.lean) gives

$$
\prod_{S\in\ker\varphi}\bigl(x(Q+S)-x(U)\bigr)
=\lambda\bigl(x(\varphi Q)-x(\varphi U)\bigr),
\qquad \lambda\ne0 .
$$

The divisor of $x-x(U)$ is $[U]+[-U]-2[0]$, with multiplicity
two when $U=-U$. Summing its translates gives the pullback of the
corresponding divisor on $A'$, so the quotient of the two functions
is a nonzero constant. Evaluation uses regular factors off the
kernel, including their zeros. See [KDProductDivisor](Proof/KDProductDivisor.lean)
and [KDProductPullback](Proof/KDProductPullback.lean).

Use $x(U)^q$ plus the product as the new target abscissa at
$\varphi Q$. This affine change of abscissa is possible over the
algebraic closure. For $\overline Q\ne0$ the new coordinate is
integral and reduces to
$x(\overline U)^q+(x(\overline Q)-x(\overline U))^q=x(\overline Q)^q$.
Prescribe the first and third Weierstrass coefficients to lift
the corresponding Frobenius transforms. Lift the three nonzero
two-torsion points of the good fibre. The images of their lifts are
two-torsion with distinct reduced abscissas. These abscissas determine
the monic cubic after completing the square, hence the remaining
coefficients integrally, since $q$ is odd. The target therefore has
good reduction with equation the Frobenius transform of the source.
See [KDQuotNormalize](Proof/KDQuotNormalize.lean) and
[KDQuotGood](Proof/KDQuotGood.lean).

The reduced marking agrees with the Frobenius image up to sign by
equality of abscissas. The sign disappears because negation is an
isomorphism of marked pairs. A marking of order prime to $q$ that
reduces to the origin is already the origin, which also handles
$N=1$. Away from a fixed finite set of primes the
[charts still cover](Proof/ECCharts.lean) all pairs with a marking of
order $N$. Specialization of the rational charts now gives

$$
\overline{gB_j}=F_B\overline{gX}
$$

where $F_B$ denotes Frobenius on the fibre of $B$. Applying the
argument after conjugating the source explains the unrestricted
$g$ in this formula. See [KDQuotValue](Proof/KDQuotValue.lean),
[KDNeighbor](Proof/KDNeighbor.lean) and [the construction of the rows](Proof/QRFamily.lean).

Intersect $H$ with $\ker\chi_D$ and use this final subgroup in $L$.
Take

$$
\alpha_j=e^{-1}\!\left(\chi_D(\sigma)
  \bigl(B_j-\chi_D(c)cB_{-j}\bigr)\right).
$$

The reversed index compensates for the reversal of $\delta$ under
$c$. The sum is $aY$ since $a_q(E)=\chi_D(\sigma)a_q(B)$.
One can check the trace identity on every $2$-power torsion group
by faithful reduction and the Frobenius polynomial. Full-order
points then determine the integer trace uniquely. For reduction,
the kernels of reduction on $E$ and $B$ correspond under $e$ at
the chosen large primes. The formula for $\overline{gB_j}$ shows
that $e(g\alpha_j)$ and $e(\kappa(g)\sigma Y)$ have equal reductions,
using $gZ=\chi_d(g)Z$. This gives the required identity on $E$.
See [KDFibre](Proof/KDFibre.lean), [KDTwistTrace](Proof/KDTwistTrace.lean)
and [KDPart](Proof/KDPart.lean).

## One prime detecting two division points

Suppose for a contradiction that $R\in E(\mathbf Q)$ has infinite
order. For $m=2^j$, choose $T,U\in E(\overline{\mathbf Q})$ with
$mT=R$ and $mU=Y$. The [simultaneous detection theorem](Proof/KDPrime.lean)
gives a positive integer $C$ independent of $j$ such that at each
level there are arbitrarily large inert primes $q$ with the following
properties. The action of $\sigma$ on $E[m]$ is conjugate to that of
$c$. The two points

$$
D_T=(\sigma^2-1)T,\qquad D_U=(\sigma^2-1)U
$$

belong to $E[m]$, and

$$
m\mid C\operatorname{ord}(D_T),\qquad
m\mid C\operatorname{ord}(D_U).
$$

Here $\operatorname{ord}$ is additive order. These differences are
independent of the choices of division points since $\sigma^2$
acts trivially on $E[m]$.

For the proof use $R$ on $E$ and the rational point corresponding
to $Y$ on $E^{(\Delta)}$. On each curve we have a rational point
of infinite order. The [division bound](PrimeTwists/Division.lean)
gives positive integers $b_1,b_2$ such that, at every level, the
translation subgroup of each division fibre over its torsion field
has index dividing the corresponding $b_i$ in the full torsion
group. Over $\ker\kappa$ the two linear kernels coincide by twisting.

For either tower write $J$ for the integral matrix of $c$ on the
two-adic Tate module. It satisfies $J^2=1$ and $\det J=-1$.
There is a primitive row $\lambda J=\lambda$ with one entry
$\lambda_s=1$, obtained by scaling a nonzero eigenvector over
$\mathbf Q_2$. On the kernel of the linear action modulo $m$ write
$v(h)$ for the translation of the fibre by $h$. The translation by
$(ch)^2$ is $(1+J)v(h)$, since the affine contributions of $c$
cancel by $c^2=1$. If the translation subgroup has index $d_0$,
it contains $d_0 e_s$, where $e_s$ is the corresponding coordinate
vector. Square an element giving that translation to arrange
$\kappa(h)=1$. Applying $\lambda$ to $(1+J)v(h)$ now gives
$4d_0$ modulo $m$. Thus the required divisibility holds for this
tower with $C=4b_1 b_2$.

The two witnesses lie in the common linear kernel over $K$. On it each
map $h\mapsto(1+J)v(h)$ is additive. If neither witness works for
both towers, their product does. In each tower one summand reaches
the required order and the other has strictly smaller order. Adding
the latter preserves the former order in a two-group. This uses only
the two individual index bounds. See [KDSimKernel](Proof/KDSimKernel.lean)
and [KDSim](Proof/KDSim.lean).

The resulting $ch$ has character $-1$. Its square acts compatibly
with the twist because the twisting sign squares to one. At fixed
$m$ its action on torsion, the character, and the action of its
square on the two finite fibres can all be prescribed on an open
neighbourhood. Chebotarev realizes these conditions up to conjugation.
Conjugation takes the fibre over $Y$ to the fibre over $Y$ or $-Y$.
Negating the latter preserves every order in question.

## Fixed torsion and matching the local place

A primitive row $\ell J=-\ell$ with one coefficient $1$ gives a
particularly useful [fixed group bound](Proof/KDFixed.lean).
For a fixed vector $x$ modulo $m$, the value $\ell x$ is killed by
$2$, so it has at most two possibilities. This value and the other
coordinate recover $x$. Conjugation preserves the count, giving

$$
\#\bigl(E[m]^\sigma\bigr)\le 2m .
$$

This allows the two integral eigenspaces to have a sum of index
greater than one. The determinant on $E[m]$ gives $q\equiv-1\pmod m$.
On the special fibre we have $F^2-aF+q=0$. Apply it to the reduction
of a point of exact order $m$. Its order is preserved, $F^2$ fixes
it, and $F$ is bijective on geometric points, so $m\mid a$. Write

$$
n=q+1=mk,\qquad a=mb,\qquad k\in\mathbf N,\quad b\in\mathbf Z .
$$

See [KDCong](Proof/KDCong.lean) and [KDPoly](Proof/KDPoly.lean).

We require a local lift of $\sigma$ and an inertia element $\iota$
at this very same place. To match the embeddings into the algebraic
closures of the completions, first conjugate the valuations on finite
Galois layers. Their centres are primes above the given rational
prime, and local denominators at each centre determine integrality.
Transitivity on those primes and compactness give compatible
embeddings. See [KDPlaceFinite](Proof/KDPlaceFinite.lean) and
[KDPlaces](Proof/KDPlaces.lean).

For the [local lift](Proof/KDLocalLift.lean), take the closure of
the graph of $\sigma$ in the product of two copies of the local
algebraic closure. It contains the diagonal of the completion by
density. It excludes $(0,1)$, since multiplying this pair by a
nonintegral diagonal element would contradict preservation of
integrality on the graph. Indeed the valuation ring is open and
closed. If two points of the graph closure agreed in their first
coordinate and differed in the second, their difference could be
multiplied to give $(0,1)$, since the second projection is an
algebraic subalgebra over the completion and hence a field. The
first projection is therefore injective. The second defines an
embedding on the image of the first and normality extends it.

The field fixed by $H$ is finite Galois over $\mathbf Q$ and is
unramified at every sufficiently large $q$. One can exclude finitely
many primes by clearing denominators of a primitive element and of
the inverses of the nonzero differences of its conjugates. Then
$I_q\subseteq H$. The cyclotomic layer
$\mathbf Q_q(\mu_q)/\mathbf Q_q$ is totally ramified. The shifted
cyclotomic polynomial is Eisenstein and the norm of $\zeta_q-1$
for a primitive root is $q$, forcing residue degree one. Lift an
automorphism of nonsquare exponent to absolute inertia and denote
its restriction by $\iota$. Thus $\delta(\iota)$ is odd. Moreover
$\iota$ fixes $E[m]$ and $T$. Indeed for $Q\in E[m]$ or $Q=T$,
$mQ$ is rational. Thus $\iota Q-Q$ is killed by $m$ and reduces
to zero. Faithful reduction on $E[m]$ gives $\iota Q=Q$.
See [KDInr](Proof/KDInr.lean) and [KDCyclo](Proof/KDCyclo.lean).

## The cyclic derivative and transfer

For a residue $i$ let $[i]$ denote its representative between $0$ and
$n-1$. Form

$$
\beta=\sum_i [i]\alpha_i,\qquad
f(h)=\sum_{0\le i<[\delta(h)]}(k\alpha_i-bY).
$$

The corrected summands have total $kaY-nbY=0$. Thus partial sums
are periodic in the upper endpoint. Since $H$ fixes $Y$ and acts by
translations on the indices, concatenating segments gives
$f(hh')=f(h)+hf(h')$, including when the endpoints wrap around.
Translating the weighted sum by one index changes it by
$n\alpha_0-\sum_i\alpha_i$. Summing this identity along the segment
gives $mf(h)=(h-1)\beta$. This proof in [KDCycle](Proof/KDCycle.lean)
works for any image of $\delta$.

Choose representatives $s(t)$ for $t\in G/H$. Define

$$
\begin{aligned}
u(g,t)&=s(gt)^{-1}g s(t)\in H,\\
w(g)&=\sum_t s(gt) f(u(g,t)),\qquad
A=\sum_t s(t)\beta .
\end{aligned}
$$

The identity $u(gg',t)=u(g,g't)u(g',t)$ and reindexing give
$w(gg')=w(g)+gw(g')$ and $mw(g)=(g-1)A$. The sum is finite and
locally constant. On $H$ the arguments of $f$ are $s(t)^{-1}hs(t)$,
so $w$ vanishes on $\ker\delta$. See [KDTransfer](Proof/KDTransfer.lean).

Put $V=F\overline Y$ and $T_0=kV-b\overline Y$. Reduction of the
sum relation gives $nV=a\overline Y$, hence $mT_0=0$. In the
restriction of $w$ to $H$, the summand for $t$ reduces to

$$
[\kappa(s(t))\delta(h)]\,\kappa(s(t))T_0=[\delta(h)]T_0 .
$$

One sign comes from conjugating the index and one from reducing the
translated points. The representatives can be changed by multiples
of $n$ because $m\mid n$. Thus [KDDerive](Proof/KDDerive.lean) gives
$\overline{w(h)}=L[\delta(h)]T_0$.

The order of this reduction at $\iota$ can be read from $D_U$.
Using $mU=Y$, the Frobenius polynomial and $m\mid a$, we obtain

$$
\begin{aligned}
T_0&=(nF-a)\overline U\\
   &=(a-F)(F^2-1)\overline U\\
   &=(a-F)\overline{D_U}=-F\overline{D_U}.
\end{aligned}
$$

Indeed $F^2(a-F)=qF$, and $D_U$ is killed by $m$. Faithful
reduction on $E[m]$ and bijectivity of $F$ preserve the order of
$D_U$. The odd integer $[\delta(\iota)]$ also preserves it.
Multiplication by $L$ can lose at most a factor $L$. With
$t=\operatorname{ord}(\overline{w(\iota)})$ we therefore have

$$
m\mid CLt .
$$

This is the [inertia order estimate](Proof/KDOrder.lean).

## A uniform local Kummer condition

Choose $X_A$ with $mX_A=A$. The locally constant crossed homomorphism

$$
z(g)=w(g)-(g-1)X_A
$$

takes values in $E[m]$ and gives a continuous cohomology class
$[z]\in H^1(\mathbf Q,E[m])$. Since inertia fixes reduction,
$\overline{z(\iota)}=\overline{w(\iota)}$ for any choice of $X_A$.
In particular $t\mid\operatorname{ord}(z(\iota))$.

We now find one positive integer $M$, independent of $m$ and $q$,
such that $M[z]$ is locally Kummer at every finite place $v\ne q$.
The inertia vanishing proved above applies to $w$ as a cocycle in
geometric points. Passing from $w$ to $z$ can change its inertia
values. We therefore first work with coefficients in
$E(\overline{\mathbf Q_v})$.

Write $I$ for local inertia and $J$ for its intersection with the
preimage of $H$ under restriction to $G$. Then $w|_J=0$ and
$e_v=[I:J]$ divides $L$. Sum the values of the localized $w$ over
$I/J$ to get $S$. Translation of this sum by $s\in I$ gives
$S=e_v w(s)+sS$. Subtracting the coboundary of $-(L/e_v)S$ from
$Lw$ gives a cocycle zero on all of $I$. Its zero subgroup is open.
The normal core of that subgroup still contains $I$, and fixes
all the cocycle values by the cocycle identity. Thus this cocycle
descends to a finite unramified Galois extension $L_v/\mathbf Q_v$
with values in $E(L_v)$. See [KDInertiaAverage](Proof/KDInertiaAverage.lean)
and [KDInertiaFinite](Proof/KDInertiaFinite.lean).

Let $d_v$ be the minimal discriminant valuation of $E$ at $v$.
A minimal equation stays minimal over an unramified extension.
The index of the subgroup $E_0(L_v)$ of points with nonsingular
reduction is bounded by $\max(4,d_v)$. Multiplication by
$\max(4,d_v)!$ therefore puts the values of the cocycle in $E_0(L_v)$.
The following two steps prove vanishing of first cohomology there.

* On the nonsingular group of the special cubic over a finite field
of size $s$, Frobenius minus the identity is geometrically surjective.
For an elliptic fibre it is a nonzero isogeny. For a cusp it becomes
$x\mapsto x^s-x$ on the additive group. For a node it becomes
$x\mapsto x^{\pm s-1}$ on the multiplicative group, with sign given
by the action on the two branches. Solve the coboundary equation for
the Frobenius generator. If the residue extension has degree $f$,
telescoping and the cocycle relation show that the solution is fixed
by the $f$th power of Frobenius. Lift this solution by surjectivity
of nonsingular reduction and subtract its coboundary.
See [KDResidueLang](Proof/KDResidueLang.lean),
[KDResidue](Proof/KDResidue.lean) and
[KDUnramReduction](Proof/KDUnramReduction.lean).
* The remaining cocycle lies in the formal group. In the parameter
$-x/y$, the group law on $\mathfrak m^r$ is additive modulo
$\mathfrak m^{r+1}$ for $r\ge1$, where $\mathfrak m$ is the maximal
ideal of the integers of $L_v$. Choose an integer $a_0$ of $L_v$
with trace one, possible by unramifiedness. For an additive cocycle
$v_g$ on this quotient put $u=-\sum_g g(a_0)v_g$. Reindexing gives
$hu-u=v_h$. Lift $u$ and correct the formal cocycle by a coboundary
to improve its depth by one. The closed sets of solutions to these
successive congruences are nested and nonempty in the compact maximal
ideal. A point in their intersection solves the equation exactly by
separatedness. This step works also above $2$, even if the extension
degree is even. See [KDFormal](Proof/KDFormal.lean).

Only finitely many $d_v$ are nonzero. Take
$B_0=(\max_v\max(4,d_v))!$ and $M=B_0 L$.
The argument in [KDUnram](Proof/KDUnram.lean) and
[KDUniform](Proof/KDUniform.lean) shows that $Mw$ is locally a
coboundary on geometric points at each $v\ne q$. The same holds for
$Mz$, so $Mz(g)=(g-1)Q_v$ locally for a geometric point $Q_v$.
Now $mQ_v$ is fixed by the local group and belongs to
$E(\mathbf Q_v)$. Its Kummer class is the localization of $M[z]$,
as proved in [KDAllLocal](Proof/KDAllLocal.lean).

## Reciprocity and the size of the local group

Let $x_R$ be the global Kummer class of $R$, represented by
$g\mapsto(g-1)T$. In $\mathcal H_q=H^1(\mathbf Q_q,E[m])$ put

$$
x=\operatorname{loc}_q(x_R),\qquad
y=\operatorname{loc}_q(2M[z]).
$$

Use the local pairing induced by cup product, the Weil pairing,
and the local Brauer invariant. At every finite place away from
$q$, the localizations of $M[z]$ and $x_R$ pair to zero by isotropy
of the Kummer image. Doubling the first input kills the real
invariant, which is killed by $2$ for every Brauer class. Global
reciprocity for the cup product now gives
$\langle y,x\rangle_q=0$. Also $\langle x,x\rangle_q=0$ by the
same Kummer isotropy at $q$. See [KDReciprocity](Proof/KDReciprocity.lean)
and [KDGlobalSize](Proof/KDGlobalSize.lean).

Local duality and the Weil pairing identify the orders of $H^2$
and $H^0$ with coefficients in $E[m]$. The local Euler characteristic
is one since $q\nmid m$. Hence [KDH1Size](Proof/KDH1Size.lean) gives

$$
\#\mathcal H_q
=\bigl(\# H^0(\mathbf Q_q,E[m])\bigr)^2
\le \bigl(\#(E[m]^\sigma)\bigr)^2
\le 4m^2 .
$$

Here the middle comparison embeds the local fixed points into the
global geometric torsion fixed by the chosen lift. Indeed the
embedding of algebraic closures identifies the two geometric
$m$-torsion groups by injectivity and their common cardinality
$m^2$.

There are two useful evaluations of local classes. At an element
acting trivially on $E[m]$, evaluation of a representing cocycle is
independent of the representative, since every coboundary vanishes
there. Use [KDLocTest](Proof/KDLocTest.lean) with the two elements
already placed in the same local group.

* At the square of the lift of $\sigma$, the value of $x$ is $D_T$.
Thus $r=\operatorname{ord}(D_T)$ divides $\operatorname{ord}(x)$.
* At the lift of $\iota$, the value of $x$ is zero because $\iota$
fixes $T$. The value of $y$ is $2M z(\iota)$. Put
$d_1=\operatorname{ord}(2M z(\iota))$. Every relation $i y=j x$
with integer coefficients forces $d_1\mid i$. Moreover $t\le 2M d_1$
since $t$ divides the order of $z(\iota)$.

Consider the homomorphism $v\mapsto\langle v,x\rangle_q$. Its
kernel contains the $d_1$ distinct cosets
$i y+\langle x\rangle$ for $0\le i<d_1$. Its image has size at
least $\operatorname{ord}(x)$, since the order of the image kills
all the pairings with $x$ and perfection then forces it to kill $x$.
This [count](Proof/KDSize.lean) requires just the two specified
vanishings in the perfect pairing. Consequently

$$
r^2 t\le 2M\,\operatorname{ord}(x)^2 d_1
\le 2M\,\#\mathcal H_q\le 8M m^2 .
$$

The factor $\operatorname{ord}(x)$ enters twice, once from the
kernel and once from the image. This is the reason two local tests
suffice. Combining [KDBound](Proof/KDBound.lean) with the two
divisibilities gives the [obstruction](Proof/KDObstruction.lean)

$$
m^3\le (Cr)^2(CLt)
=C^3 Lr^2 t\le 8M C^3 Lm^2 .
$$

The subgroup and its index $L$ came from the fixed CM data.
The local multiplier $M=B_0 L$ depends only on $E$ and $L$.
The division constant $C$ depends on the two fixed points and
curves. We can therefore take $m=2^j>8M C^3 L$ and then choose
$q$ beyond every exceptional prime. This contradicts the displayed
inequality and proves that every point of $E(\mathbf Q)$ is torsion.
The proof combining the choices in this order is
[KDNoBoth](Proof/KDNoBoth.lean).

## When only the full genus sum is known to survive

Interchanging the two characters replaces $Z$ by
$Z'=X-\chi_d(c)cX$. Since $Z+Z'=2X$, at least one projection has
infinite order whenever $X$ does. The same unprojected family of
quotients works in either direction. Applying the implication to
the surviving projection shows that exactly one twist has rank
zero and the other has positive rank. In particular

$$
\operatorname{rank}B^{(D)}(\mathbf Q)=0
\quad\Longleftrightarrow\quad
\operatorname{rank}B^{(d)}(\mathbf Q)>0 .
$$

This [dichotomy](Proof/KDSigns.lean) is useful when a transfer
keeps the $D$-twist fixed and preserves infinite order of the full
sum. The fixed rank determines whether the varying rank vanishes,
even if the transfer has supplied no information about which
projection survived. Bounding the positive rank above by one
requires the further descent with two auxiliary primes.
