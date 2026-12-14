# Fricke reflection and the sign of the rank-one twist

Let $B$ be a rational elliptic curve of conductor $N$. Suppose that
the genus sum $Y$ attached to a Heegner pair $D,d$ and a parametrization
of $B$ at level $N$ has infinite order. The two-prime descent gives

$$
\operatorname{rank} B^{(D)}(\mathbf Q)
  +\operatorname{rank} B^{(d)}(\mathbf Q)=1.
$$

Which twist has rank one? Write $s=w(B)$ for the root number and
$\chi_D(m)=(D/m)$ for the Kronecker symbol. Let
$\sigma$ be complex conjugation for the chosen embedding of
$\overline{\mathbf Q}$ into $\mathbf C$. We use $[a]$ for multiplication
by an integer on an elliptic curve. The key identity is

$$
\sigma Y=[-s\chi_D(N)]Y.
$$

It holds even for torsion $Y$. Three signs enter the rank calculation.
The Fricke eigenvalue in weight two is $-s$. The level ideal contributes
$\chi_D(N)$ when we sum over the classes. Projection to the quadratic
characters introduces $\chi_D(-1)=\operatorname{sgn}(D)$. We first compute
conjugation on individual CM images up to translation, then show
how the genus character cancels the translation.

## Differentiating a parametrization

A [parametrization](Proof/ECCharts.lean) $P$ assigns a point of
$B(\mathbf C)$ to a complex Weierstrass curve $W$ with a point $T$ of
exact order $N$. Its value is invariant under isomorphisms and under
changing the generator of $\langle T\rangle$. Its charts are triples
of integral polynomials in $a_1,a_2,a_3,a_4,a_6,x_T,y_T$. At least
one triple is nonzero at each such pair, and every nonzero triple
represents the assigned point. The definition leaves the value at a
cusp and the scale of a pullback differential unspecified.

Write $\Lambda_\tau=\mathbf Z\tau+\mathbf Z$ for $\tau\in\mathfrak H$.
Use the period model $y^2=x^3-g_2x/4-g_3/4$ with coordinates
$(\wp,\wp'/2)$, and put

$$
\Phi(\tau)=P(\mathbf C/\Lambda_\tau,1/N).
$$

The coefficients and division values are holomorphic. A chart
nonzero at $\tau$ stays nonzero near $\tau$, giving a
[local holomorphic representative](Proof/FTTau.lean) of $\Phi$.

For a point $Q$ let $r_k(Q)$ be its homogeneous triple divided by
coordinate $k$ wherever this coordinate is nonzero. Number the
coordinates $0,1,2$, so $r_1$ works at the origin $O=(0:1:0)$.
[Normalization](Proof/FTNormal.lean) makes $r_k$ independent of the
representative. For any holomorphic point-valued map $f$ use the
three components of the [translated differential](Proof/FTBase.lean)

$$
D_i f(t)=
 \left.\frac{d}{dz}\bigl(r_1(f(z)-f(t))\bigr)_i\right|_{z=t}.
$$

Here the center $f(t)$ stays fixed during differentiation. The
[two addition formulas](Proof/FTGroup.lean) of Bosma and Lenstra
give a local analytic formula for addition at any pair of points,
including coincident points. Thus the expression inside the derivative
is analytic near each diagonal point in $(z,t)$. Taking the partial
derivative in $z$ and then restricting to the diagonal proves
[holomorphy of the result](Proof/FTLocal.lean).

To see additivity, center both maps at $t$. Take the derivative $A$
of a single local formula for addition at $(O,O)$ with output
normalized in chart $1$. If $v,w$ are the two centered velocities,
linearity gives $A(v,w)=A(v,0)+A(0,w)$. Holding one point at the
origin identifies the two summands with $v$ and $w$. This
[argument](Proof/FTDiff.lean) gives $D_i(f+g)=D_i f+D_i g$.
Constants have derivative zero, so integer multiples and finite sums
can be [differentiated term by term](Proof/FTCalc.lean).

Conversely, if all three components vanish at $t$, adding the fixed
point $f(t)$ back to the centered map gives zero derivative in every
valid chart at $f(t)$. If they vanish everywhere, a single chart near
each point has all its coordinate derivatives zero throughout that
neighborhood. Local constancy and connectedness of $\mathfrak H$
give [global constancy](Proof/FTConst.lean).

## Weight two and the cusps

For a real matrix $A$ of positive determinant with bottom row $(c,d)$,
the [chain rule](Proof/FTSlash.lean) is the weight-two slash action

$$
D_i(f\circ A)(\tau)
 =\frac{\det A}{(c\tau+d)^2}D_i f(A\tau)
 =((D_i f)|_2 A)(\tau).
$$

For $\gamma\in\mathrm{SL}_2(\mathbf Z)$ with this bottom row,
multiplication by $c\tau+d$ identifies $\Lambda_{\gamma\tau}$ with
$\Lambda_\tau$ and takes the marking to $(c\tau+d)/N$. For
$\gamma\in\Gamma_0(N)$ this is a unit multiple of the original
marking modulo $\Lambda_\tau$. Hence [invariance of the
parameter](Proof/FTTransform.lean) gives weight-two invariance of
$F_i=D_i\Phi$ under $\Gamma_0(N)$.

For arbitrary $\gamma$ the transformed pair on $\Lambda_\tau$ has all
seven coordinates analytic at zero in the common parameter
$q_N=\exp(2\pi i\tau/N)$. A period of $N$ suffices even if the cusp
width is smaller. In the [tuple expansion](Proof/FTExp.lean), with
$v=(c,d)\bmod N$, the normalizations are

$$
\begin{aligned}
g_2&=\frac{4\pi^4}{3}E_4,&
g_3&=\frac{8\pi^6}{27}E_6,\\
x_T&=N^2 G^{\mathrm{reg}}_{2,v},&
y_T&=-N^3 G_{3,v}.
\end{aligned}
$$

Here $G_{3,v}$ sums $(a\tau+b)^{-3}$ over nonzero pairs in residue
class $v$. In weight two the residue sum is regularized by subtracting
$N^{-2}G_2$ with the same row summation convention. Equivalently
$G^{\mathrm{reg}}_{2,v}$ is $N^{-2}$ times the division value of
$\wp$. The factor $-2$ from $\wp'$ combines with the $1/2$ in the
ordinate. At level one the tuple uses zero for both coordinates of
the marking at the origin.

The chart that works at one marking could vanish at another.
All polynomial triples evaluated on the tuple are analytic on one
disk, even if the set of charts is infinite. Every sufficiently small
nonzero $q_N$ lifts to $\mathfrak H$. Choose a chart nonzero at one such point in
the disk. The identity theorem excludes the zero germ, so this
[one chart](Proof/FTCusp.lean) works throughout a smaller punctured
disk. Factor its triple as $q_N^m r(q_N)$ with $r(0)\ne0$.
Removing the common factor preserves the projective point. The
homogeneous cubic equation persists at zero by continuity, so $r(0)$
[represents a point](Proof/FTRemove.lean) even if its last coordinate
vanishes.

Thus $\Phi(\gamma\tau)=u(q_N)$ near infinity for a holomorphic
point-valued germ $u$ at zero. The chain rule gives

$$
(F_i|_2\gamma)(\tau)=\frac{2\pi i}{N}q_N D_i u(q_N)
  \longrightarrow 0.
$$

This proves cuspidality. The [resulting forms](Proof/FTForm.lean)
lie in $S_2(\Gamma_1(N))$ and every diamond operator fixes them.

## Identifying the differential

Let $g$ be the normalized newform of exact level $N$, weight two and
trivial character supplied by [prime modularity](Proof/ModularData.lean).
Its prime coefficients agree with the traces on the chosen minimal
reductions. The [geometric Hecke relation](Proof/FTGood.lean) asserts
that for each sufficiently large prime $p$ there is a point
$R_p\in B(\mathbf C)$ such that for every $\tau$

$$
\Phi(p\tau)+\sum_{j=0}^{p-1}\Phi\left(\frac{\tau+j}{p}\right)
  -[a_p]\Phi(\tau)=R_p,\qquad a_p=p+1-\#B_p(\mathbf F_p).
$$

The uniformity in $\tau$ matters here. The [reduced Hecke
difference](Proof/HFinite.lean) has finite image at a chosen good
place above $p$. The [comparison over the two fields](Proof/HCompare.lean)
forces every complex difference to have algebraic abscissa. These
points form a countable set, since the abscissa has finite fibres.
The map to the projective curve is continuous even at the origin.
Its image is connected and countable, hence
[a singleton](Proof/HConstant.lean). To compare the two traces, the
good equation lifts over the local integers with unit discriminant,
hence is minimal. A change of minimal equation and the residue field
identification preserve the point count.

Differentiation removes $R_p$. The slopes of the two types of maps
are $p$ and $1/p$, giving

$$
pF_i(p\tau)+\frac1p\sum_{j=0}^{p-1}F_i\left(\frac{\tau+j}{p}\right)
  =a_p F_i(\tau).
$$

For $p\nmid N$ the left side is precisely $T_p F_i$ with the
[weight-two convention](Proof/FTEigen.lean) and trivial diamonds.
Only agreement outside a finite set of primes is needed here.

The [multiplicity argument](Proof/FTMultiplicity.lean) takes the
joint eigenspaces of the diamonds and these good Hecke operators.
Level raises of newforms $h$ of levels $M$ with raising factors $e$
satisfying $Me\mid N$ span the space. Each belongs to a joint
eigenspace, using the character of $h$ pulled back to level $N$.
Distinct systems give independent eigenspaces. For a system matching
$g$, strong multiplicity one forces $M=N$ and $h=g$. Consequently
$e=1$. Exact level is what excludes additional oldforms with this
system. Since the first coefficient of $g$ is one,
[`derived_newform`](Proof/FTEigen.lean) gives

$$
F_i=([q]F_i)\,g,\qquad q=\exp(2\pi i\tau).
$$

This includes the zero form. No component needs to be nonzero,
and the argument requires no choice of scale.

## From the Fricke eigenvalue to dual cyclic pairs

Write $W_N\tau=-1/(N\tau)$. The [choice of sign](PrimeTwists/FrickeSign.lean)
sets $s$ equal to the negative of the normalized Fricke eigenvalue.
The functional equation of the elliptic Dirichlet series identifies
this $s$ with the root number. The extra normalizing factor for the
Fricke operator is one in weight two, so $g|_2 W_N=-s g$. The derivative
of the transformation contributes $1/(N\tau^2)$, already included
in the slash action. Thus every component of the differential of
$\Phi\circ W_N-[-s]\Phi$ vanishes. Constancy gives a single point
$R\in B(\mathbf C)$ satisfying

$$
\Phi\left(-\frac1{N\tau}\right)=[-s]\Phi(\tau)+R.
$$

The theorem [`fricke_parameter`](Proof/FCFricke.lean) expresses this
on arbitrary [dual cyclic pairs](Proof/FCBase.lean). Suppose $L,M$
are period lattices with $uL\subseteq M$ of index $N$, $u\ne0$.
Let $z\bmod L$ and $w\bmod M$ both have order $N$ and suppose
$uz\in M$ and $Nw\in uL$. These are kernel conditions for the map
induced by $u$ and its dual induced by $N/u$.

[Normalize the marked source](Proof/HMarked.lean) by choosing a
scale $\lambda$ and a lift $t\equiv z\bmod L$ with
$\lambda L=\Lambda_\tau$ and $\lambda t=1/N$. The subgroup generated
by $t$ has the full kernel order, so $u^{-1}M=L+\mathbf Z t$.
With $\mu=\lambda/(u\tau)$ this gives

$$
\mu M=\tau^{-1}\left(\Lambda_\tau+\frac1N\mathbf Z\right)
     =\Lambda_{-1/(N\tau)}.
$$

Write $Nw=ux$ with $\lambda x=a\tau+b$ for integers $a,b$. Then
$\mu w=a/N+b/(N\tau)\equiv a/N\bmod\mu M$. Exact order forces
$a$ to be a unit modulo $N$. Invariance under isomorphism and change
of generator now gives [the same reflection](Proof/FCReflect.lean)

$$
P(\mathbf C/M,w)=[-s]P(\mathbf C/L,z)+R.
$$

The constant is independent of both lattices and both markings.

## Conjugation and the level ideal

Take a [Heegner pair](PrimeTwists/CMInput.lean) of coprime squarefree
integers $D,d$ each congruent to $1\bmod 4$, with $|D|>2$, $|d|>1$
and $Dd<-4$. The local conditions impose $Dd\equiv1\bmod 8$ and
splitting of every prime dividing $N$ in $K=\mathbf Q(\sqrt{Dd})$.
A [sheet](Proof/ClassSheet.lean)
fixes the field and a level quotient $\mathcal O_K\to\mathbf Z/N\mathbf Z$.
Its kernel $\mathfrak n$ has norm $N$ by surjectivity. For any
nonzero integral ideal $\mathfrak a$ the [quadratic norm
identity](Proof/FCIdeal.lean) gives

$$
\mathfrak a\overline{\mathfrak a}=(\mathrm N\mathfrak a),
\qquad [\overline{\mathfrak a}]=[\mathfrak a]^{-1}.
$$

Let $X_i$ be the algebraic image for $i=[\mathfrak a]$ and denote
the embedding on points by $\iota$. Thus $\iota X_i$ is the value on
$\mathbf C/\mathfrak a$ with marking $v$ of order $N$ killed by
$\mathfrak n$. [Complex conjugation](Proof/FCConj.lean) gives the
value $\iota(\sigma X_i)$ on the lattice $M=\overline{\mathfrak a}$
with marking $w=\bar v$ killed by $\overline{\mathfrak n}$. One
reindexes the lattice sums defining the coefficients, $\wp$ and
$\wp'$, then uses the integral chart polynomials. This works for
any chosen basis of the conjugate lattice.

The source of the isogeny to this conjugate curve has class
$j=[\mathfrak n]i^{-1}$. Its chosen lattice $L$ can be scaled so that
$uL=\mathfrak n M$. The [index calculation](Proof/FCDual.lean)
identifies the two lattices by containment and equality of their
indices in $M$, both $N$. For the source marking $z$ we have
$\mathfrak n z\subseteq L$, hence
$\mathfrak n uz\subseteq\mathfrak n M$. Multiplying by
$\overline{\mathfrak n}$ gives $Nuz\in NM$, whence $uz\in M$.
Likewise $\overline{\mathfrak n}w\subseteq M$ gives
$Nw\in\mathfrak n M=uL$. Applying reflection to these two markings
proves [the class formula](Proof/FCImages.lean)

$$
\iota(\sigma X_i)=[-s]\iota X_{[\mathfrak n]i^{-1}}+R.
$$

Both the inverse and the position of the level ideal follow from
the convention $\mathbf C/\mathfrak a$.

## Cancellation and the two projections

Let $\eta$ be the quadratic genus character on $\operatorname{Pic}(\mathcal O_K)$
and put $Y=\sum_i[\eta(i)]X_i$. The [norm formula](Proof/ClassHeight.lean)
for ideals of norm prime to $D$ gives
$\eta([\mathfrak n])=\chi_D(N)$, since splitting implies $(N,D)=1$.
The Kronecker symbol here includes the full power of two in $N$.
To prove [nontriviality](Proof/ClassCharacter.lean), use the
independence of the square classes of $D$ and $d$. There is a
Galois element negating both square roots. It fixes $K$ and CM
reciprocity gives a class of genus sign $-1$.

Translation by this class permutes the terms of $\sum_i\eta(i)$
and negates each one. Thus the sum vanishes in $\mathbf Z$.
Inversion preserves the weights and translation by $[\mathfrak n]$
multiplies them by $\chi_D(N)$. Summing the class formula gives

$$
\begin{aligned}
\iota(\sigma Y)
 &= [-s]\sum_i[\eta(i)]\iota X_{[\mathfrak n]i^{-1}}
       +\Bigl[\sum_i\eta(i)\Bigr]R\\
 &= [-s\chi_D(N)]\iota Y.
\end{aligned}
$$

The $R$ term disappears in $B(\mathbf C)$ without any torsion or
rationality requirement on $R$. Injectivity of $\iota$ proves
[`Reflected.conjugation`](Proof/FCSign.lean) in $B(\overline{\mathbf Q})$.

The quadratic characters agree on the subgroup fixing $K$, where
$Y$ transforms by their common value. Their values at $\sigma$ are
opposite. Consequently the [integral projections](Proof/CommonImages.lean)

$$
Y_d=Y-[\operatorname{sgn}(D)]\sigma Y,\qquad
Y_D=Y+[\operatorname{sgn}(D)]\sigma Y
$$

transform under the [full Galois group](Proof/ProjectEigen.lean)
by the characters of $d$ and $D$, respectively. They add to $[2]Y$.
Substitution gives [`Reflected.project`](Proof/FCSign.lean)

$$
Y_d=[1+s\operatorname{sgn}(D)\chi_D(N)]Y
    =[1+s\chi_D(-N)]Y.
$$

Suppose now that $Y$ has infinite order. If $s\chi_D(-N)=-1$,
then $Y_d=O$ and $Y_D=[2]Y$ has infinite order. If the sign is
$+1$, it is $Y_d$ that equals $[2]Y$. The surviving point
[descends to a rational point](Proof/RankWitness.lean) of infinite
order on the corresponding twist. The [two-prime descent](Proof/QRGenus.lean)
and [rank sum](Proof/PairedRanks.lean) therefore give
[`Reflected.ranks`](Proof/FCSign.lean)

$$
\operatorname{rank} B^{(D)}(\mathbf Q)=1
   \quad\Longleftrightarrow\quad s\chi_D(-N)=-1.
$$

## Returning to the varying twist

The varying discriminant is $d$. The proof of
[`pair_ordinal`](Proof/FCPair.lean) applies the preceding equivalence
with the factors exchanged. The inequality $|d|>2$ follows from
$|d|>1$ and $d\equiv1\bmod 4$. The field, level quotient and
individual images stay fixed, and [`reverse_value`](Proof/ClassHeight.lean)
identifies the weighted sums exactly. Thus the infinite-order
hypothesis applies on the reversed sheet. The version
[`ranks_of_parametrizes`](Proof/FCSign.lean) allows a common system
of images by requiring agreement with $P$ on each split field,
quotient and ideal class. Since $d$ is prime to $N$, $B$ has good
reduction at the prime divisors of $d$. The
[odd twist formula](PrimeTwists/RootFormula.lean) identifies
$s\chi_d(-N)$ with $w(B^{(d)})$. The rank sum now gives rank zero
for sign $+1$ and rank one for sign $-1$ on $B^{(d)}$.

Finally [`ranks_at_units`](Proof/FCRanks.lean) chooses one
parametrization per curve from the [complex Gross–Zagier
input](Proof/ECClassical.lean). Its images serve for the derivative
criterion, reduction, reflection and descent. The other general hypothesis is
[prime modularity](Proof/ModularData.lean). It supplies
[nonvanishing for split real quadratic twists](Proof/Moment.lean).
The [weight-two representations](Deligne.md) are proved independently.

For a curve $E$ and a prescription of unit square classes at a finite
set containing the primes dividing $2N_E$, the root number is constant
on all positive squarefree twists in the prescription. The
[paired family](PrimeTwists/Family.lean) identifies
$B^{(d(p))}=E^{(p)}$ even when $d(p)=-p$. Outside a finite exceptional
set, every prime in the [Chebotarev class](PrimeTwists/Class.lean)
supplied by the transfer meets the prescription. For each such prime
the same infinite-order genus sum gives both the analytic order at
one and the rational rank dictated by that sign. The [finiteness proof](Selmer.md)
applies to the same pair. This implication
uses no separate theorem identifying arithmetic and analytic ranks.

## Returning to the given equation

Let $W$ be any rational elliptic equation and $E$ its short model.
The quadratic algebra with generator satisfying $X^2-t=0$ has trace zero
and norm $-t$. Thus the equation denoted by $W^{(t)}$ in the paper
is written as `W.quadraticTwistOf 0 (-t)` in the formalization.
The [coordinate change](Proof/GeneralTwists.lean) from this equation to
$E^{(t)}$ is rational. It first transports the change to short form and
then removes the factor $4$ in the discriminant of the quadratic algebra
by scaling. This identifies the rational point groups.

[The same change](Proof/OnEquation.lean) preserves the algorithmic conductor.
Its isogeny of degree one identifies the full Dirichlet series, including
the bad factors, and transfers finiteness of the Tate–Shafarevich group.
The identical analytic function therefore witnesses the functional equation
and order of vanishing on the original twist. None of these steps changes
the prime class.

Write $e$ for the root number of $W$. Choose $p$ locally square at $2$
and the bad primes for the positive twist. For the negative twist apply
the construction to $E^{(-1)}$ and prescribe $-p$ locally square at $2$
and the bad primes of both curves. The resulting root numbers are $e$
and $-e$, respectively. This gives rank zero for twisting parameter $ep$
and rank one for $-ep$ on their respective classes. Each class has a positive
relative density among primes. Taking the smaller of two eventual positive
lower bounds gives one constant valid for both counts.

### Checking the counts

For $j=0,1$ let $\mathcal{P}_j$ be the set of primes $p$ for which
$W^{((-1)^j ep)}$ has both ranks $j$ and finite Tate–Shafarevich group.
Each $\mathcal P_j$ contains a Chebotarev class up to finitely many
exceptions. If $\delta_j$ is the relative natural density of that class
among the primes, take for instance $c=\min(\delta_0,\delta_1)/2$.
Convergence for each of the two classes gives one common threshold
beyond which

$$
\min\bigl(\#\{p\le X:p\in\mathcal P_0\},\,\#\{p\le X:p\in\mathcal P_1\}\bigr)
\ \ge\ c\,\pi(X).
$$

No intersection of the two classes is taken. The proof does not need a
density for either full set $\mathcal P_j$.

The file [`Check.lean`](Check.lean) makes this distinction visible in Lean.
It fixes $e$ and $c$ outside the quantifier on the cutoff, then filters
the primes separately. The two mathematical hypotheses of this check
are precisely those in Chapter A. The other two checks in that file
write out the equations of the examples. They count primes with the stated
arithmetic ranks and finiteness, with no claim about the analytic order in
those checks.
