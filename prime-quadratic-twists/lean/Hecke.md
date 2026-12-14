# The Hecke difference of a rational parametrization

Why should a sum over the $p+1$ cyclic quotients of an elliptic curve
obey the Frobenius trace law of a *different* elliptic curve $B$?
The link is a rational parametrization with values in $B$. At a fixed
place of good reduction of $B$, the Hecke difference reduces to zero
on every source curve with integral $j$. To recover an equality in
characteristic zero we also control the sources with nonintegral $j$.
Together the two calculations force the complex difference to take
only countably many values. Continuity then makes it constant.

## The trace law

Fix an elliptic curve $B$ given by a short Weierstrass equation over
$\mathbf Q$ and an integer $n>0$. A [rational parametrization](Proof/ECCharts.lean)
$P$ assigns a point $P(W,T)\in B(\mathbf C)$ to each nonsingular complex
Weierstrass equation $W$ with a point $T$ of exact order $n$. Its value
is invariant under isomorphisms of marked curves and under replacement
of $T$ by any generator of $\langle T\rangle$. The rationality datum
is a set of triples of integral polynomials in

$$
a_1,\ a_2,\ a_3,\ a_4,\ a_6,\ x(T),\ y(T).
$$

At least one triple is nonzero at each pair. Every such triple represents
$P(W,T)$ in homogeneous coordinates. The input convention is
$x(O)=y(O)=0$, so level one is included. The output $O$ is represented
by $[0:1:0]$. The same charts give [values over the algebraic
closure](Proof/ECParamAlgebraic.lean) of $\mathbf Q$, with both
invariances. Write $K=\overline{\mathbf Q}$.

Fix a prime $p\nmid n$. A line $H$ in $W[p]$ is a subgroup of order $p$.
Write $\phi_H:W\to W/H$ for the corresponding isogeny. For any integer $a$
define the Hecke difference by

$$
D_{p,a}(W,T)=
\sum_{H\subset W[p],\ |H|=p}P(W/H,\phi_H T)-[a]P(W,T).
$$

The sum counts each line once, even when some quotients are isomorphic.
Since $\widehat\phi_H\phi_H=[p]$, the order of $\phi_H T$ is still $n$.

A [fibre](PrimeTwists/Fibre.lean) $s$ above $p$ specifies a place of $K$
compatible with the chosen arithmetic Frobenius lift. The fixed equation
of $B$ has good reduction there, given by $C/\mathbf F_p$ after extending
scalars to the algebraically closed residue field $k$. Write
$\operatorname{red}:B(K)\to C(k)$ for reduction and put

$$
a_s=p+1-\#C(\mathbf F_p).
$$

**Trace law.** For each $P$ and $n>0$ there exists $N$ such that for every
prime $p>N$ and every such $s$, there is a point $R\in B(K)$ with

$$
\sum_{H\subset W[p],\ |H|=p}P(W/H,\phi_H T)
   =[a_s]P(W,T)+R
$$

for every elliptic equation $W/K$ and every $T$ of exact order $n$.
The declaration `PrimeTwists.Hecke.trace_law` in
[`Proof/HCompare.lean`](Proof/HCompare.lean) allows any numbering
of the lines by a bijection from $\mathbf Z/(p+1)\mathbf Z$.
The threshold precedes the choice of $p$ and $s$, and the translation
precedes the choice of the entire marked pair. The statement allows
any level $n$, with no eigenform or normalization assumption on $P$.
Indeed translating $P$ by a fixed rational point $Q$ changes the
difference by $[p+1-a_s]Q$.

For computation over either $K$ or $\mathbf C$, the proof uses a
[list of directions](Proof/HList.lean). Choose $p+1$ points $U_i$ of
order $p$ such that $U_i\ne[r]U_j$ for $i\ne j$ and $0\le r<p$.
Two cyclic groups of prime order sharing a nonzero point coincide.
Thus the lists account for $(p+1)(p-1)=p^2-1$ distinct nonzero
points and [exhaust the lines](Proof/HDirections.lean). The quotient
is given by Vélu's isogeny with kernel $\langle U_i\rangle$. Any
degree-$p$ isogeny killing $U_i$ factors through it by a map of
degree one and gives the same marked value. This proves independence
of the quotient model over [algebraic numbers](Proof/KDNeighborBase.lean)
and [complex numbers](Proof/HComplexListIso.lean). In particular an
isomorphism of sources can permute the lines freely.

## Specialization of the charts

Use a multiplicative valuation $|\cdot|$ at $s$, so the valuation ring
is defined by $|x|\le1$. Take $p>3$. The chart cover survives outside
one finite set of primes. Indeed, the [locus of exact order](Proof/ECPairLocus.lean)
is given by integral polynomial equations and one inequation $d\ne0$.
For $n>1$ impose the curve equation and vanishing of the squared
$n$-division polynomial. Take $d$ to be the discriminant times the product
of the squared division polynomials for $1\le m<n$. For $n=1$ impose
the two zero input coordinates and take $d$ to be the discriminant.
Adjoin the vanishing of every entry of every chart to the equations.
The complex cover says that $d$ vanishes on the resulting locus.
The [Nullstellensatz and clearing denominators](Proof/ECSpread.lean)
put $b d^r$ in the integral ideal for some $b\ne0$ and $r\ge0$.
This uses only finitely many entries even for an infinite chart set.
Hence the charts cover in characteristic $p\nmid b$.

For these primes [`make_values`](Proof/ECParamReduced.lean) gives a
function $\bar P$ on marked pairs over $k$ such that on every good
model $M$ over the valuation ring,

$$
\bar P(\bar M,\bar T)=\operatorname{red}P(M,T).
$$

Here and below we use the same letter for a model and its generic fibre.
The prime-to-$p$ marking lifts and retains exact order under reduction.
A chart nonzero at the reduced pair has a unit entry on a lift, so
its projective value reduces correctly and forces independence of the
lift. Lifting a change of variables on the source gives invariance under
isomorphism. The generator invariance also descends. Since the chart
polynomials have integral coefficients, for relative Frobenius
$\operatorname{Fr}:\bar M\to\bar M^{(p)}$ we have

$$
\bar P(\bar M^{(p)},\operatorname{Fr}\bar T)
   = F\bar P(\bar M,\bar T),
$$

where $F$ raises coordinates on $C(k)$ to their $p$-th powers.
This is an automorphism of the group of geometric points.

## A good model for the quotient

Suppose $|j(W)|\le1$. A [good equation](Proof/ECGoodExists.lean) for
$W$ over $K$ is obtained by taking $u^3=j(W)$, $v^2=j(W)-1728$ and

$$
y^2=x^3-3ux-2v.
$$

The coefficients are integral, the discriminant is $1728^2$ and the
invariant is $j(W)$. This includes $j=0,1728$. An isomorphism $e$ to
the good model carries the marking to $eT$ and replaces a quotient map
$\phi$ by $\phi e^{-1}$, preserving the kernel incidences and all values.
We can therefore take the source $M$ itself to be good.

Call a point *formal* if it reduces to $O$. A nonzero point is formal
exactly when $|x|>1$. For any degree-$p$ isogeny $\phi:M\to V$ we need
a good equation for $V$ on which $\phi$ carries formal points to
formal points. When the whole kernel is formal we also need the
specialized marked value. Both assertions follow from the same
[kernel product](Proof/KDProduct.lean). For $G=\ker\phi$ and
$U\notin G$ there is a scalar $c_U\in K^\times$ such that for $X\notin G$,

$$
\prod_{A\in G}\bigl(x(X+A)-x(U)\bigr)
   =c_U\bigl(x(\phi X)-x(\phi U)\bigr).
$$

Indeed, the divisor of each translated vertical function is
$(U-A)+(-U-A)-2(-A)$ in point notation. Their sum is the
[pullback of the vertical divisor](Proof/KDProductPullback.lean)
at $\phi U$, since the fibres are cosets of $G$ and the characteristic
is zero. The quotient of the two rational functions is constant.
Evaluating away from the poles proves the formula, including at zeros.

Choose $U_0,U_1,U_2$ lifting the three nonzero points of order two on
the special fibre. Their reduced abscissae are distinct, and $p$ odd
ensures $\phi U_i\ne O$. In the target equation we can prescribe any
change $x'=cx+l$ with $c\ne0$ and independently prescribe $a'_1,a'_3$.
Indeed, the scale has a square root in $K$ and the two free terms in
the change of the ordinate adjust those coefficients. Once $a'_1,a'_3$
are fixed, the three abscissae $r_i=x'(\phi U_i)$ determine the equation
by completing the square,

$$
\left(y'+\frac{a'_1x'+a'_3}{2}\right)^2
    =\prod_{i=0}^2(x'-r_i).
$$

Integral choices with pairwise unit root differences give a good equation.
Its discriminant is $16\prod_{i<j}(r_i-r_j)^2$.

**The kernel reduces to zero.** Set $U=U_0$ and
[normalize the target](Proof/KDQuotNormalize.lean) by

$$
x'=x(U)^p+c_U\bigl(x-x(\phi U)\bigr).
$$

If $\bar X\ne O$, all $X+A$ have the same nonzero reduction. The
product formula proves integrality of $x'(\phi X)$ and gives

$$
\overline{x'(\phi X)}
 =x(\bar U)^p+\bigl(x(\bar X)-x(\bar U)\bigr)^p
 =x(\bar X)^p.
$$

In particular the three $r_i$ reduce to the $p$-th powers of the three
source abscissae. Set $a'_1=a_1^p$ and $a'_3=a_3^p$. The completed square
now identifies the [reduced target equation](Proof/KDQuotGood.lean)
with $\bar M^{(p)}$. For $\bar X\ne O$, the image reduces to a nonzero
point with the abscissa of $\operatorname{Fr}\bar X$, hence equals it
up to sign. For a formal point $X$, apply this result to $U+X$ and
$U$. Their reduced images agree since negation fixes the image of a
point of order two. Subtracting shows that $\phi X$ is
[formal](Proof/HFormal.lean).

For the marking the sign disappears by invariance under the isomorphism
$[-1]$. If $\bar T=O$, prime-to-$p$ torsion injectivity gives $T=O$
and the assertion at the origin follows directly. Thus the
[forward Frobenius identity](Proof/KDQuotValue.lean) is

$$
\operatorname{red}P(V,\phi T)=F\operatorname{red}P(M,T).
$$

**Reduction is injective on the kernel.** These cases exhaust the
possibilities since $G$ has prime order. Put $x_i=x(\phi U_i)$ and
$c_i=c_{U_i}$. Evaluate the product with $U=U_i$ and $X=U_j$ for $j\ne i$.
For each $A\in G$,

$$
[p]\overline{U_j+A}=\bar U_j.
$$

Thus $\overline{U_j+A}$ is nonzero and cannot have the abscissa of
$\bar U_i$, since both signs of $\bar U_i$ equal $\bar U_i$ and $p$ is odd.
Every factor is a unit, giving $|c_i(x_j-x_i)|=1$. Interchanging $i,j$
shows that all $|c_i|$ agree. Take $x'=c_0(x-x_0)$ and $a'_1=a'_3=0$.
The new roots are integral with pairwise unit differences. This gives
the [good target model](Proof/HEtaleModel.lean).

For a nonzero formal $X$, injectivity on $G$ gives $\phi X\ne O$.
In the product for $U_0$, the $A=O$ factor has absolute value greater
than one. Every other factor is a unit because $\overline{X+A}=\bar A$
is a nonzero $p$-torsion point. Thus $|x'(\phi X)|>1$.
The [product estimates](Proof/HEtaleProduct.lean) establish preservation
of the formal subgroup [in this case too](Proof/HEtale.lean).

## The forward term and the remaining terms

There is a [nonzero formal point](Proof/HDirections.lean) $X\in M[p]$.
Indeed $M(K)[p]$ has $p^2$ points and $\bar M(k)[p]$ has at most $p$.
Write $y=\operatorname{red}P(M,T)$ and let $z_H$ be the reduced value
of the marked quotient by $H$. The unique line $H_0=\langle X\rangle$
containing $X$ is formal, so $z_{H_0}=Fy$.

For every other line, $\phi_H X$ is nonzero, formal on the good
quotient model just constructed, and killed by $\widehat\phi_H$.
It therefore generates the entire dual kernel. Apply the forward
identity to the [dual isogeny](Proof/HDual.lean). The composite sends
$T$ to $[p]T$, another generator of the same marking, whence
$Fz_H=y$. This argument also works when *all* of $M[p]$ reduces to
the origin. Only the line containing the chosen $X$ was distinguished.

The [Frobenius polynomial](Proof/KDPoly.lean) on $C(k)$ now gives

$$
F\left(\sum_H z_H\right)
     =F^2y+[p]y=[a_s]Fy.
$$

Injectivity of $F$ proves [`total_red`](Proof/HSpecial.lean),

$$
|j(W)|\le1\quad\Longrightarrow\quad
\operatorname{red}D_{p,a_s}(W,T)=O.
$$

The quotient argument also settles an issue at the other end of the
valuation range. If $|j(W)|>1$, then $|j(W/H)|>1$ for every line.
Otherwise we could start with a good equation for $W/H$ and apply
the good quotient construction to the dual. This would give a good
equation for $W$, whose $j=c_4^3/\Delta$ would be integral.
See [`bad_of_degree_p`](Proof/HBadQuotient.lean).

## Realizing sequences over the complex numbers

We use an ultrapower twice. First it turns pointwise algebraic dependence
on $1/j$ into one polynomial relation valid for all algebraic pairs.
Then it turns finite image after reduction into algebraicity of the
complex Hecke difference. We describe the common construction.

Fix a free ultrafilter $\mathcal U$ on $\mathbf N$, and say a statement
holds almost everywhere if its set of indices belongs to $\mathcal U$.
The field

$$
K^*=K^{\mathbf N}/\mathcal U
$$

identifies sequences agreeing almost everywhere. The diagonal copy of
$K$ gives characteristic zero. The field is
[algebraically closed](Proof/HUExistCore.lean).
Lift the coefficients of a monic polynomial of positive degree to
sequences. Almost everywhere the coefficient of that degree is one.
Choosing a root in $K$ at those indices gives a root in $K^*$.

The cardinality of $K^*$ is the continuum. Countability of $K$ gives
the upper bound. For the lower bound encode each subset of $\mathbf N$
by the sequence of codes of its finite initial segments, using distinct
elements of $K$ for distinct finite sets. Two different subsets give
eventually different codes. Also, the class of any injective sequence
$t_i\in K$ is transcendental over $\mathbf Q$, since a nonzero rational
polynomial can vanish at only finitely many of its terms.

Consequently, given any such sequence and any transcendental
$\xi\in\mathbf C$, there is a [surjective evaluation](Proof/HUExist.lean)

$$
L:K^{\mathbf N}\longrightarrow\mathbf C,\qquad
L(t)=\xi,\qquad
L(x)=L(y)\ \Longleftrightarrow\ \{i:x_i=y_i\}\in\mathcal U.
$$

Extend the class of $t$ and the number $\xi$ to transcendence bases
over $\mathbf Q$ in the two fields. Both bases have cardinality the
continuum, since an algebraic extension of a rational function field
over $\mathbf Q$ has cardinality at most the maximum of $\aleph_0$
and the size of the basis. Match the two bases with the designated
elements corresponding and extend the induced isomorphism to their
algebraic closures. Compose with the quotient map to get $L$.

The [evaluation of points](Proof/HUPoint.lean) keeps track of the five
coefficients of the equation, both coordinates of the point and the
separate test for equality to $O$. The last test distinguishes the
origin from a possible affine point $(0,0)$. Polynomial identities
pass through $L$. So do nonvanishing, inversion on nonzero terms and
each branch of a finite equality test, since the ultrafilter selects
one branch almost everywhere. In particular the discriminant, $j$,
and the [group law](Proof/HUAdd.lean) pass through $L$, including the
tangent and vertical cases of addition. Exact order $n$ is a finite
test on multiples.

To evaluate $P$, choose a chart nonzero at the resulting complex
pair. That same chart is nonzero almost everywhere on the sequence
and so represents its values there. Its last coordinate detects
infinity, and otherwise the two affine coordinates are ratios.
This proves [`rel_value`](Proof/HUParam.lean). Only a single chart
is used in the argument, even if the set of charts is infinite.

## A finite set above a nonintegral invariant

For a complex marked pair with $j(W)\ne0$ put
$z=1/j(W)$ and $x=x(P(W,T))$. Then $x$ is
[algebraic over $\mathbf Q(z)$](Proof/HAlgebraic.lean).
Indeed, over an algebraic closure of $\mathbf Q(z)$ inside $\mathbf C$
choose an equation with invariant $1/z$. It is isomorphic over
$\mathbf C$ to $W$. The transported marking belongs to the smaller
algebraically closed field, since extension to $\mathbf C$ preserves
the full $n$-torsion. The chart formula on that equation gives the
claim, including $x=0$ at infinity.

Since $\mathbf Q(z)$ is the fraction field of $\mathbf Z[z]$, clear
denominators and lift the coefficients to polynomials in a variable $Z$.
The resulting nonzero polynomial in $\mathbf Z[X,Z]$ vanishes at
$(x,z)$. Divide out its largest power of $Z$, permissible because
$z\ne0$. We have obtained a [relation](Proof/HRelation.lean)

$$
G(x,z)=0,\qquad G(X,0)\ne0\quad\text{in }\mathbf Z[X].
$$

For all pairs over $K$ with $j\ne0$ we can take **one** such $G$.
Enumerate the polynomials satisfying $G(X,0)\ne0$ as $G_0,G_1,\ldots$.
Their finite products still satisfy that condition. If none worked
uniformly, at index $i$ we could choose an algebraic marked pair
avoiding the zero locus of $\prod_{r<i}G_r$. Evaluate this sequence
with any $L$ as above. We obtain a complex marked pair of exact order
$n$ with nonzero invariant and coordinates $L(x),L(z)$ in the relation.
Some $G_r$ vanishes there, so it vanishes almost everywhere in the
sequence. This contradicts avoidance at every $i>r$.
This [uniformity argument](Proof/HUniform.lean) supplies the
[boundary polynomial](Proof/HBad.lean) before $p$ or $s$ is chosen.

Take $p$ larger than the absolute value of the leading coefficient
of $G(X,0)$. This polynomial stays nonzero over $k$. For $|j(W)|>1$
we have $|z|<1$. If $P(W,T)$ reduces to an affine point, its abscissa
is integral and reduces to a root of $G(X,0)$ modulo the place.
Above each root there are at most two affine points. Including $O$
gives a [finite set](Proof/HBoundary.lean) $S_s\subset C(k)$ containing
every reduced value on these pairs. The nonintegrality result for
quotients puts all $p+1$ neighbors in the same set after reduction.

Combining the two cases, every reduced difference lies in

$$
A_s=\{O\}\ \cup\
\left\{\sum_{i=0}^{p}Q_i-[a_s]Q:
                  Q,Q_0,\ldots,Q_p\in S_s\right\}.
$$

This proves [`total_finite`](Proof/HFinite.lean). It suffices to take $p$
larger than $3,n,|b|$ and the absolute leading coefficient above.
Only finiteness for each fixed $p,s$ is used in the next step.

## Finiteness forces algebraic abscissae

Fix $p,s$ as above and write $a=a_s$. In the infinite field $k$
choose distinct nonzero elements outside the abscissae of $A_s$ and
lift them to integral $t_i\in K$. For every $Y\in B(K)$ we have

$$
\operatorname{red}Y\in A_s\quad\Longrightarrow\quad
x(Y)\ne t_i\quad\text{for every }i.
$$

Indeed $x(O)=0$, and any affine point with abscissa $t_i$ has
nonzero reduction with the chosen residue as abscissa.
See [`avoiding`](Proof/HAvoid.lean).

Suppose some complex marked pair and list of directions gave a
difference with transcendental abscissa $\xi$. Choose $L$ sending
the sequence $t$ to $\xi$. Surjectivity lifts the five coefficients
and the point coordinates. The [curve](Proof/HUCurve.lean) is
nonsingular almost everywhere, and the equations of the lifted
points hold almost everywhere. The order and distinctness tests for
the marking and all $p+1$ directions hold simultaneously almost
everywhere, since $p,n$ are fixed. Replacing each exceptional tuple
by one valid tuple gives a [lift of the whole list](Proof/HULift.lean)
valid at every index, with unchanged evaluation.

We need to know that the operation of taking the marked quotient
commutes with this evaluation. For a direction $U$ the kernel test
is the finite disjunction $X=[r]U$ for $0\le r<p$. On the kernel
the image is $O$. Off it the [Vélu coordinates](Proof/HVeluFacts.lean)
of the projection $\phi$ satisfy, for $f=x,y$,

$$
f(\phi X)=\sum_{r=0}^{p-1}
          \bigl(f(X+[r]U)-f([r]U)\bigr).
$$

The $r=0$ summand is $f(X)$ by our convention. Both sums pass through
$L$. To identify the target equation, take any affine point of the
complex Vélu quotient, choose a preimage on the complex source and
lift that preimage on the given sequence of source curves. The
coordinate formulas show that this affine point satisfies the
equation obtained by evaluating the quotient coefficients. This
determines the whole equation. For all but finitely many abscissae
the complex equation has two distinct ordinates, so the two monic
quadratics in the ordinate agree there. Their coefficients are
polynomials in the abscissa and therefore agree identically.
Thus [`curve_quotient` and `rel_projection`](Proof/HUVelu.lean)
give the equation as well as the image of the marking.

Now [`rel_total`](Proof/HCompare.lean) follows by evaluating the
charts, summing the projected values and subtracting the multiple
of the original value. If $Y_i$ are the algebraic differences of
our lifted lists, then

$$
L\bigl((x(Y_i))_i\bigr)=\xi=L(t).
$$

This forces $x(Y_i)=t_i$ almost everywhere. Even one such index is
impossible since $\operatorname{red}Y_i\in A_s$. This proves
[`ctotal_algebraic`](Proof/HCompare.lean) for every complex marked
pair and every list. The valuation enters through the choice of the
avoided sequence. All the operations transported by $L$ are over
fields of characteristic zero.

## One connected family of marked curves

Put $\Lambda_\tau=\mathbf Z\tau+\mathbf Z$ for $\tau$ in the upper
half-plane $\mathfrak H$. Let $W_\tau$ be the Weierstrass model of
$\mathbf C/\Lambda_\tau$, let $T_\tau$ be the class of $1/n$, and
write $f(\tau)=P(W_\tau,T_\tau)$. The
[standard directions](Proof/HPeriodsDirections.lean)
are the classes of

$$
\frac1p,\qquad \frac{\tau+i}{p}\quad(0\le i<p).
$$

In the first case multiplication by $p$ maps the source torus to the
torus of period $p\tau$, with kernel generated by $1/p$. The image
of the marking is $[p]T_{p\tau}$. In the other cases the identity
on $\mathbf C$ gives the quotient by adjoining $(\tau+i)/p$ to
$\Lambda_\tau$ and preserves the standard marking. These are
[degree-$p$ isogenies](Proof/HPeriods.lean). Generator invariance
in the first term and independence of the list give the
[upper half-plane formula](Proof/HComplexList.lean)

$$
D_{p,a}(W_\tau,T_\tau)=
f(p\tau)+\sum_{i=0}^{p-1} f\left(\frac{\tau+i}{p}\right)-[a]f(\tau).
$$

Every complex marked curve occurs up to isomorphism. First,
[$j$ is surjective](Proof/HSurj.lean). If it omitted $w$, the function
$1/(j-w)$ would be a level-one holomorphic modular form of weight zero
tending to zero at infinity, since $qj\to1$ for $q=e^{2\pi i\tau}$.
Constancy of such forms would make this reciprocal identically zero.
Equal invariants give an isomorphism to a period model.

On that model the marking is represented by $(u\tau+v)/n$ with
$u,v\in\mathbf Z$ and $\gcd(u,v,n)=1$ by exact order. Choose a
[primitive lift](Proof/HPrimitive.lean) $(c,d)\equiv(u,v)\pmod n$
and complete it to the bottom row of $\gamma\in\mathrm{SL}_2(\mathbf Z)$.
For instance one may choose a nonzero lift $c$ and adjust $d$ by
multiples of $n$ to avoid the primes dividing $c$ and prime to $n$.
Primes dividing both $c$ and $n$ already miss $v$. Scaling by
$(c\tau+d)^{-1}$ carries the lattice to $\Lambda_{\gamma\tau}$ and
the marking to $1/n$ modulo that lattice. This gives the
[marked isomorphism](Proof/HMarked.lean).

## Constancy and return to algebraic points

The five coefficients of $W_\tau$ and the two coordinates of $T_\tau$
vary continuously. For $n>1$ the latter are the division values
$\wp_\tau(1/n)$ and $\wp'_\tau(1/n)/2$. For $n=1$ the input coordinates
are constantly zero. A chart nonzero at one parameter stays nonzero
nearby and provides [continuous homogeneous representatives](Proof/HTau.lean)
of $f$. The [projective group law](Proof/HGroup.lean) preserves such
local representatives. For addition choose a Bosma–Lenstra addition
law nonzero at the pair in question and use it on a neighborhood.
Hence the displayed difference is continuous into the projective
curve, including when a summand or the difference equals $O$.

There are countably many complex numbers algebraic over $\mathbf Q$.
Each is the abscissa of at most two affine points, with $O$ an
additional possibility at zero. The difference therefore has
countable image. A connected subset of the complex projective curve
with two distinct points would have uncountable image under a
continuous real function separating them, since the image contains
the interval between their values. Connectedness of $\mathfrak H$
proves [`along_constant`](Proof/HConstant.lean). The marked
isomorphisms above give [`ctotal_constant`](Proof/HConstancy.lean)
on all complex pairs and all lists of directions.

Finally fix one evaluation $L$ and apply it to constant sequences of
algebraic marked curves and lists. Each resulting complex difference
is the same point. Equality under $L$ for two constant point sequences
implies equality of the original points, by the origin test and
injectivity on constant coordinates. This proves
[`total_constant`](Proof/HCompare.lean) over $K$. Choosing one
generator in each line of any proposed numbering and applying
[`neighbor_sum`](Proof/HDifference.lean) gives the trace law.

The order of its quantifiers matters for [the two-prime
construction](Proof/QRFamily.lean). For marked pairs $(W_i,T_i)$
and integers $m_i$ with $\sum_i m_i=0$, the weighted sum of the
differences is $[\sum_i m_i]R=O$. This also applies after replacing
each pair by a marked quotient at another prime. The same translation
works across the entire family each time, giving the exact trace
relations for the weighted points.
