# From unordered embeddings to the reduced genus point

Proposition 4.1 of the paper identifies a sum in $G=B(\mathbf F_{\ell^2})$.
Fix the place over $\ell$ throughout. Write $A=|D|$, take a squarefree
admissible $m$, and put $\Delta=-Am$. For each supersingular pair $s$,
let $P_s$ be its image under the reduced modular parametrization. For an
orientation $\beta$ the assertion is

$$
\begin{aligned}
Z(m,\beta)
&=\sum_s\ \sum_{\substack{[x]\in R_s^\times\backslash L_s\\
 Q_s(x)=Am,\ \mathbf r(x)=\beta}}\omega_s(x)P_s\\
&=\epsilon_{m,\beta}\,\operatorname{red}_{\ell}Y_{m,\mathfrak n},
\qquad \epsilon_{m,\beta}\in\{1,-1\}.
\end{aligned}
$$

Here $R_s^\times$ acts by conjugation, and $\mathbf r(x)$ records the
level and tangent of $x$. The [geometric input](Reduction.md) identifies
CM pairs with unit orbits of unordered conjugate pairs of embeddings.
It supplies the individual specializations and the matrices of ideal
isogenies for one tangent. The [formal deduction](PrimeTwists/CMReduction.lean)
starts from this correspondence. The choice of level ideal $\mathfrak n$
is represented by the corresponding tuple of scalars on the cyclic subgroup.
Lean then constructs the indexing by oriented orbits and proves the sign formula.

## Norm shells and stabilizers

The [order lattice](PrimeTwists/OrderLatticeBasic.lean) has squared length
$2Q_s$ on $L_s=(\mathbf Z+2R_s)\cap\ker\operatorname{Trd}$.
Polarization of the supplied rational and local norm coordinates
gives the [Gram determinant](PrimeTwists/GramData.lean) as twice a rational
square, with prime divisors among those of $2N\ell$. For every retained
degree $An$, trace zero gives $x^2=-An$. Since $x$ is scalar modulo $2R_s$
and its norm is odd, $x=2y-1$ with $y\in R_s$. On our squarefree shell,
[OrderLattice.equiv](PrimeTwists/OrderLattice.lean) sends $x$ to the embedding
taking $\theta=(1+\sqrt\Delta)/2$ to $y$. This bijection respects
[unit conjugation and negation](PrimeTwists/OrderAction.lean), with negation
corresponding to $\theta\mapsto1-\theta$.

The stabilizer can be computed without assuming the quaternion centralizer
theorem. [OrderCentralizer](PrimeTwists/OrderCentralizer.lean) uses
the hypothesis $w_s=|R_s^\times|\in\{2,4,6\}$. A unit $u\ne\pm1$ then satisfies
$u+u^{-1}=t$ for $t\in\{-1,0,1\}$, by factoring the power equations in a
ring without zero divisors. If $u$ commutes with $x$, then

$$
\bigl(x(u-u^{-1})\bigr)^2=\Delta(t^2-4).
$$

The right side is a positive nonsquare since $\Delta$ is squarefree and
$|\Delta|>4$. If $z^2=b$ in the order for such an integer $b$, a
Pell solution $a^2-bc^2=1$ with $a>1$ would give a unit $a+cz$
whose sum with its inverse is $2a>2$. Thus the stabilizer is exactly
$\{\pm1\}$. Each orbit contains $w_s/2$ vectors, even at pairs with extra
automorphisms. The [orbit sum](PrimeTwists/Orientations.lean) takes one
term per orbit directly, so no division in $G$ is needed.

## Recovering the level and the tangent

For any retained $n$, the local conditions give $-An\equiv1\pmod 8$
and make $-An$ a square unit at each odd level prime. For $q^e\parallel N$, write
$\alpha_q$ for the scalar of $y$ on $C_s[q^e]$. Then
$F(\alpha_q)\equiv0\pmod{q^e}$ for $F(T)=T^2-T+(1+An)/4$. At odd $q$,
[LevelCoordinate](PrimeTwists/LevelCoordinate.lean) lifts a unit square
root of $-An$ and obtains the two opposite labels $2\alpha_q-1$ modulo
$q^e$. At $2$, the constant term is even. Starting with the root $0$
modulo $2$, the identity $F(a+F(a))=F(a)(2a+F(a))$ lifts a root one
digit at a time. In $F(b)-F(a)=(b-a)(b+a-1)$ exactly one factor is
even. Thus if $a$ is a root modulo $2^e$, the only roots are $a$ and
$1-a$.

The [dyadic coordinate](PrimeTwists/DyadicCoordinate.lean) keeps the
scalar modulo $2^e$ and the label modulo $2^{e+1}$, since

$$
2a-1\equiv 2b-1\pmod{2^{e+1}}
\quad\Longleftrightarrow\quad a\equiv b\pmod{2^e}.
$$

For $e=1$ the two labels are $3$ and $1$ modulo $4$. Both would become
$1$ modulo $2$. The full lattice map sends $c+2z$ to $c+2\lambda(z)$,
where $\lambda$ is the cyclic action. Lean obtains the parity of $c$
from that action modulo $2$ and cancels doubling in the torsion-free
order to prove independence of the presentation.

The tangent $t(x)$ satisfies $t(x)^\ell=-t(x)$ by inertness. On this
line the [Lie coordinate](PrimeTwists/LieCoordinate.lean) is division
by a fixed nonzero $\rho$ with $\rho^\ell=-\rho$. A linear projection
extends it to every lattice vector. [LocalFrame](PrimeTwists/LocalFrame.lean) records the
choices by one bit per level prime and one for the tangent. Even for
$N=2^e$ there are four distinct tuples. Decoding recovers the actual
tangent and all the $\alpha_q$. These local constructions work for
nonsquarefree admissible $n$ as well. Since each coordinate is additive
on the full lattice, [scaling](PrimeTwists/Coordinates.lean) by an
integer $u$ prime to the prescribed modulus multiplies all coordinates
by $u$ simultaneously.

## One orbit per class at a fixed place

Return to $n=m$. On the disjoint union of unit orbits, the map $\pi$ to
CM pairs in [Unordered](PrimeTwists/Unordered.lean) is surjective and
satisfies

$$
\pi(o)=\pi(o')\quad\Longleftrightarrow\quad o=o'\ \text{or}\ o=-o'.
$$

The two orbits above a CM pair have nonzero opposite tangents, which
unit conjugation preserves. Restricting to either tangent gives a
[bijection](PrimeTwists/Orientations.lean) with the CM pairs. The second
embedding therefore contributes no factor of two to a fixed orientation.

Let $t_0$ be the residue of the chosen $\sqrt\Delta$, and decode $\beta$
as $(t,\alpha)$ with $\alpha=(\alpha_q)_{q\mid N}$.
[LevelPairs](PrimeTwists/LevelPairs.lean) requests the class presentation
at level $\alpha$ if $t=t_0$ and at level $1-\alpha$ if $t=-t_0$.
Indeed, conjugating the order action complements every level scalar
simultaneously. The place and the underlying reduction of each class
image stay fixed. Restricting the preceding bijection by this level
condition gives an equivalence $i\mapsto o_i$ from the ideal classes to
the orbits of label $\beta$. The [index specification](PrimeTwists/OrbitCoefficients.lean)
identifies $\pi(o_i)$ with the original CM pair of class $i$. Distinct
classes still contribute separately if their reductions coincide.

Conversely, each level presentation yields a label with tangent $t_0$.
At the seed, [Lifting](PrimeTwists/Lifting.lean) selects this label
and retains the original algebraic point before reduction.

## The relative Weil sign

The fixed $A$ is squarefree and $(n,A)=1$ for every retained $n$.
Thus for $r\mid D$ the determinant $An$ of the integral Tate action of
$x$ has valuation one. [LocalWeightInput](PrimeTwists/LocalWeightInput.lean)
uses this to prove that the reduced matrix $X$ is nonzero. Otherwise
every entry would be divisible by $r$. Trace and determinant vanish
modulo $r$, so Cayley–Hamilton gives $X^2=0$. This supplies the rank-one
action directly from matrices.

In the chosen symplectic basis the Weil exponent is the alternating
form $B_r(v,w)=\det(v,w)$. If $Xv\ne0$, the vectors $v,Xv$ form a basis.
Another admissible vector $av+bXv$ multiplies $B_r(v,Xv)$ by $a^2$
with $a\ne0$. Thus the following signs are independent of the auxiliary
vectors, which can be chosen separately at each prime.

$$
\omega_{s,r}(x)=\left(\frac{B_r(v,Xv)}{r}\right),
\qquad \omega_s(x)=\prod_{r\mid D}\omega_{s,r}(x).
$$

An [intertwining matrix](PrimeTwists/OrderTate.lean) $T$ satisfying
$X'T=TX$ gives

$$
B_r(Tv,X'Tv)=\det(T)\,B_r(v,Xv).
$$

For invertible $T$ the target sign is the source sign times
$(\det(T)/r)$. Units have determinant one, so the sign descends to orbits.
[LocalWeight](PrimeTwists/LocalWeight.lean) also proves the scaling law
$\omega_s(ux)=\chi_D(u)\omega_s(x)$ for the permitted integer scalars.

The input supplies matrices at tangent $t_0$ from class $i$ to a base
class $i_0$ (the trivial class in the geometric construction), of determinant $d_i=\mathrm N\mathfrak a_i$ modulo $r$.
For the other tangent, negating both operators preserves intertwining.
The chosen representatives of opposite orbits may differ from literal
negatives by units. [OrbitTransport](PrimeTwists/OrbitTransport.lean)
therefore replaces $T$ by $g_{\mathrm{target}}Tg_{\mathrm{source}}^{-1}$,
preserving its determinant. [OrientedCM](PrimeTwists/OrientedCM.lean)
now supplies the same transport law at either tangent.

For the selected orientation write $\omega(o_i)$ for the weight of
the orbit indexed by $i$. Since $r\nmid d_i$, the Legendre multiplier
is its own inverse. Solving for the source sign and applying
[quadratic reciprocity](PrimeTwists/GenusCharacter.lean) gives

$$
\omega(o_i)=\omega(o_{i_0})\prod_{r\mid D}\left(\frac{d_i}{r}\right)
=\omega(o_{i_0})\chi_D(d_i).
$$

Finally, [the oriented sum identity](PrimeTwists/Orientations.lean)
reindexes by $i\mapsto o_i$. If $s(i)$ is the supersingular pair
under $o_i$ and $f_i$ is the class image, the specialization hypothesis
gives $P_{s(i)}=\operatorname{red}_\ell(f_i)$.
The conclusion combines [TorsionShell.value_signed](PrimeTwists/OrbitCoefficients.lean)
with [OrientedCM.descend](PrimeTwists/ClassPoint.lean), which
identifies the weighted class sum with the specified genus point.
The sign $\epsilon_{m,\beta}=\omega(o_{i_0})$ is common to the entire
sum. It may depend on the shell and the orientation.
