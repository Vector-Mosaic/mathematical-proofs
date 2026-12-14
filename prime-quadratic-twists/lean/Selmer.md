# Finiteness of both Tate–Shafarevich groups

A genus sum of infinite order gives two curves in the same situation
as in the rank calculation. On one of them we have a rational point
of infinite order. On the other we have a point of infinite order on
which Galois acts by the imaginary quadratic character $\kappa$.
Both come with the rows of CM images and the two-prime grids of the
preceding descent arguments. We prove that **both** curves have finite
Tate–Shafarevich group. This time the points will be tested against
Selmer classes, and the precision must run through powers of every prime.

For a classical reference on rank and finiteness in a character
component, see [Nekovář, §§3.1–3.2](https://webusers.imj-prg.fr/~jan.nekovar/pu/euler.pdf#page=19).
For this comparison take the ordinary modular curve, subtract the
value at the cusp and pass to the quotient of the Jacobian.
Hecke operators away from the level act on its $B$-isotypic part by
the same scalars, as in [Proposition 1.18](https://webusers.imj-prg.fr/~jan.nekovar/pu/euler.pdf#page=12).
The quadratic character cuts out $\mathbf Q(\sqrt D,\sqrt d)$
over $K$. Its eigenspace gives the two twist spaces over $\mathbf Q$
after tensoring with $\mathbf Q$. Every quadratic subfield of this
biquadratic field ramifies at some odd prime of good reduction for
$B$. Inertia there acts trivially on a Tate module of different
residue characteristic, hence on all geometric endomorphisms.
This excludes containment of a CM endomorphism field. Restricting
each twist's locally trivial classes to the ring class field lands
in the character component. The kernel is killed by the extension
degree and is therefore finite. We give the argument below directly
for each rational twist, including the primes dividing that degree.

Fix one of the two curves $E$, write $G=G_{\mathbf Q}$, let $c$ be
complex conjugation and write $Y$ for the point on $E$. We use
$\operatorname{ord}$ for additive order. Our finite groups include the
identity of order one. A large order at precision $m$ will mean an
order $r$ for which $m\mid A r$, with $A$ a positive integer independent
of the class and the auxiliary primes. We specify below the allowed
dependence on the prime power $m$.

## From local triviality to a question about orders

Take a class of exact order $m=\ell^j$ in the kernel of localization
of $H^1(\mathbf Q,E)$ at all places. By the Kummer sequence it lifts to
a locally constant cocycle $z:G\to E[m]$. We need two facts about the
lift.

* At each finite place its local class lies in the Kummer image. We
  call such a cocycle a Selmer representative here. The starting
  class was trivial also at the real place.
* If $d z$ becomes a coboundary with values in the full group of
  geometric points, then $m\mid d$. We call this the full order condition.

See the [definitions](Proof/SBBase.lean) and the
[transport of representatives](Proof/SLift.lean). Replacing $z$ by
$az+r\delta_m(Y)$ for a rational $Y$ leaves the first property intact.
For the second we obtain $m\mid ad$. Here $\delta_m(Y)$ is the Kummer
cocycle for any chosen $m$-division point of $Y$.

It suffices to bound $m$ in terms of two multipliers in the
[restriction argument](Scalar.md) and the fixed initial data. Indeed,
for each fixed $\ell$ the multipliers can be chosen independently of
$j$. For sufficiently large $\ell$ and $j=1$, both multipliers can be
taken to be one. This excludes every sufficiently large prime order.
Any divisor of the order of a class occurs as the order of a multiple
of that class. Since the Weil–Châtelet group is torsion, the bounds
give one finite exponent. The subgroup of the Tate–Shafarevich group
killed by a fixed integer is finite by finiteness of the corresponding
Selmer group. This is the reduction in [SSha](Proof/SSha.lean) and
[finite_of_control](Proof/SBounds.lean).

## Large values on the torsion kernel

Write $N_m$ for the kernel of the action on $E[m]$. Suppose
restriction has control multiplier $C$ for $E$. In other words,
a cocycle with values in $E[m]$ vanishing on $N_m$ becomes a
coboundary after multiplication by $C$. For a Selmer representative
choose a value on $N_m$ of maximal order $d$. The other orders divide
$d$, since they divide a power of the same prime. Thus $Cd z$ is a
coboundary and $m\mid Cd$ for a full order lift. The same proof with
$az+r\delta_m(Y)$ gives $m\mid Cad$.

For rational $Y$ of infinite order choose a homomorphism
$\theta:E(\mathbf Q)\to\mathbf Z$ with $\theta(Y)\ne0$.
For $mT=Y$ use the same maximum $d$ for $g\mapsto(g-1)T$.
There exists $W\in E[m]$ with $CdT-W$ rational. Multiplying by $m$
and applying $\theta$ gives

$$
m\mid C d |\theta(Y)|.
$$

For $\kappa$-eigenpoint $Y$, first make it rational by twisting and
use the control multiplier of that twist. If $g$ gives a large
translation there, then $g^2$ kills the character, acts trivially on
the original $m$-torsion and gives twice the translation after
transport. Thus on $N_m\cap\ker\kappa$ we have a large value for
the signed cocycle $g\mapsto\kappa(g)gT-T$ with at most a factor
two lost. See [the maximum argument](Proof/SProbes.lean) and
[the quadratic twist](Proof/SAnti.lean).

## Simultaneous detection

Fix the open normal subgroup $H$ of the CM construction, contained
in $\ker\kappa$, and let $h=[G:H]$. We keep it fixed throughout.
The tests above have either the ordinary action or the action
multiplied by a character $\chi$ with $\chi=1$ or $\chi=\kappa$.
For a cocycle $f$ with this action, a large value on
$N_m\cap\ker\chi$ gives a large value on $H\cap N_m$ on taking
the $h$-th power. This costs at most the factor $h$.
On this common kernel we have

$$
 f((cx)^2)=f(x)+\chi(c)c f(x).
$$

The equality follows by writing $(cx)^2=(cxc^{-1})x$.
Conjugating $x$ first replaces its value by a Galois conjugate
up to sign. The [projection estimate](Proof/SRotate.lean) bounds
the loss in order by a fixed multiplier $L$ independent even of $\ell$.
For $\ell=2$ use the factor $32$ of the rank argument. For odd $\ell$
let $d$ be the maximum order of a projection of a conjugate of a given
torsion point $V$. Then all the conjugates of $dV$ are in the
opposite eigenspace of $c$. At the exact order of $dV$ this eigenspace
is cyclic, generated by $dV$ if it is nonzero. Its span is Galois stable.
By the [stable cyclic bound](Proof/SCLBound.lean) its order is at most
a fixed $K$. The choice $L=32K!$ works in both cases.

For two tests one can arrange the required orders at the same $x$.
If $x$ works only for the first test and $y$ only for the second, use
$xy$. Each projected test is additive there. The larger of two unequal
prime-power orders is preserved on addition. This proves the
[simultaneous assertion](Proof/SDetect.lean) without a
nondegeneracy assumption on a pair of classes.

Chebotarev applied to the conjugacy class of $cx$ in a suitable finite
quotient now supplies an arbitrarily large inert prime $q$. One takes
a common open normal subgroup fixing the torsion and the division
data and contained in the identity fibres of the locally constant
tests. The [conjugation calculation](Proof/SHit.lean) transports the
tests on the square of Frobenius using the same conjugator. With
$\sigma_q$ a Frobenius lift, its action on $E[m]$ is conjugate to
that of $c$, so

$$
 \sigma_q^2|_{E[m]}=1,\qquad
 \#E[m]^{\sigma_q}\le 2m,\qquad
 m\mid q+1,\qquad m\mid a_q(E).
$$

The last two relations follow from determinant and trace, and the
fixed point bound allows the factor two at even $m$. We may impose a
lower bound for $q$ after choosing the cocycles. In particular $q$ is
good, $q\nmid m$, and inertia at $q$ kills the value of the Selmer
representative under test.

## Why we can use a generator of the entire rotation group

At a sufficiently large inert prime $q$ we need an inertia element
which rotates the row of $q+1$ cyclic subgroups by exactly one step.
Having odd displacement sufficed at powers of two. It would not
control the loss at an arbitrary prime.

For the classical inertia action compare
[Serre, §1.11, Proposition 12(c)](https://wstein.org/sage_summer/bsd_comp/Serre-properties_galoisiennes_des_points_dordre_fini_des_courbes_elliptiques.pdf#page=18).
Use one fixed CM equation underlying the row. Away from a fixed finite
set its coefficients are inertia invariant and integral at the
chosen place, the reduction is good, and inertia lies in $H$.
[Specialization at an inert prime](Proof/SIRFull.lean) gives
supersingularity. All nonzero geometric $q$-torsion points thus
reduce to the identity. Their abscissae are nonintegral roots of
the odd division polynomial, integral in its coefficients with
leading coefficient $q$.

Normalize the valuation by $v(q)=1$. For any subset of distinct
nonintegral roots the sum of the negatives of their valuations is
at most one. Indeed one may remove a root $a$ by dividing by
$1-X/a$, preserving integrality by coefficient recursion, and the
new leading coefficient is the old one times $-a$. For a whole
inertia orbit the product of the roots is inertia invariant.
The finite extension generated by this product is unramified, so
a negative valuation is at most $-1$. Consequently there is only
one such orbit. See the [polynomial estimate](Proof/SITBound.lean),
[valuation lemma](Proof/SIV.lean) and
[transitivity on abscissae](Proof/SITTransitive.lean).

Inertia therefore acts transitively on lines in the $q$-torsion.
The common numbering of the row turns its action into translations
of $\mathbf Z/(q+1)$. A translation sending the line numbered zero
to the line numbered one gives the required generator. The
[argument for numbered lines](Proof/SIRLines.lean) is uniform in
the precision and in the choice of the other auxiliary prime.

## One local inequality

Let $p$ denote a possible additional prime of ramification. Allow
$p=q$ when there is no extra prime. Let $z$ now denote the Selmer
representative to be tested and assume its local class at $p$ is zero
if $p\ne q$. Take a point-valued derivative cocycle $w$ from the row
or grid construction. Thus $mw(g)=(g-1)\beta$ and on $H$ its values
on inertia vanish away from $p,q$. Put

$$
 r=\operatorname{ord} z(\sigma_q^2),\qquad
 t=\operatorname{ord}(\operatorname{red}_q w(\iota_q)),
$$

where $\iota_q$ is the chosen generator in inertia. The required bound is

$$
 r^2t\le 2bh(2m)^2 .
$$

Here $b$ is the fixed local multiplier of the first descent.
Choose $mX=\beta$ and replace $w$ by $u(g)=w(g)-(g-1)X$.
It has values in $E[m]$ and the correction reduces to zero on inertia.
Away from $p,q$ the class $bh[u]$ is locally Kummer by the argument
of the [first descent](FirstDescent.md).
At $p\ne q$ the other input vanishes. The real invariant is killed
by two. Thus in $\mathcal H=H^1(\mathbf Q_q,E[m])$ the local classes
$x$ of $z$ and $y$ of $2bh\,u$ satisfy

$$
 \langle y,x\rangle_q=\langle x,x\rangle_q=0
$$

by reciprocity and Kummer isotropy. Now $r$ divides the order of
$x$ by evaluation at $\sigma_q^2$. Any relation $i y=j x$ forces
$t\mid 2bh i$ by evaluation at inertia and reduction, since $z$
vanishes there. Thus the kernel of pairing with $x$ contains at
least $t/(2bh)$ cosets of $\langle x\rangle$. Perfection gives
image of order $\operatorname{ord}(x)$. The local Euler characteristic
gives $\#\mathcal H=(\# E[m]^{G_{\mathbf Q_q}})^2\le(2m)^2$.
This proves the inequality. The [evaluation proof](Proof/SGlobalEval.lean)
allows different choices of embedding over the same rational prime
for the two tests. See also [the size bound](Proof/SGlobalSize.lean)
and [sel_bound](Proof/SGlobal.lean).

## Comparing a derivative with a division point

For the good prime under consideration write $q+1=mk$, $a_q(E)=mv$
and let $F$ be Frobenius on the special fibre. Suppose $mU=A$ with
$\sigma_q^2 A=A$. The row and grid calculations use the expression
$kF\overline A-v\overline A$. Its order equals the order of
$(\sigma_q^2-1)U$. Indeed

$$
 kF\overline A-v\overline A
 = (a_q-F)(F^2-1)\overline U
 = -F(F^2-1)\overline U .
$$

The first equality uses $F^2-a_q F+q=0$, and the second uses
$m(F^2-1)\overline U=0$. Reduction is injective on $E[m]$, and
Frobenius preserves orders. The [fibre calculation](Proof/SFibre.lean)
also keeps track of any fixed scalar multiplying this expression.

## The curve with an anti-invariant point

Here $gY=\kappa(g)Y$. Apply simultaneous detection to $z$ and to
the signed division test of $Y$ on this curve. We get one prime $q$
with $p=q$ in the local inequality. The first test makes $r$ large.
For the second use the transferred derivative of the row at $q$,
with the ordinary Galois action. Its inertia reduction is
$h(kF\overline Y-v\overline Y)$, since the displacement is one.
The division test and the fibre calculation make $t$ large as
well. Thus $m$ divides $A_1r$ and $A_2t$ for fixed multipliers,
and $m^3\le A_1^2A_2\,2bh(2m)^2$. This bounds $m$.
The proof is [finite_anti](Proof/SZero.lean).

## The curve with a rational point

Now $Y$ is rational. First choose a large inert prime $p$ detecting
division of $Y$. Thus for $mT=Y$ we have
$m\mid C_0\operatorname{ord}((\sigma_p^2-1)T)$.
The Kummer image in $H^1(\mathbf Q_p,E[m])$ has size at most $2m$,
by local duality and isotropy. The Kummer class of $Y$ has order
at least $m/C_0$ by evaluation at $\sigma_p^2$. Its cyclic subgroup
therefore has index at most $2C_0$ in that image. Consequently for
some $1\le a\le 2C_0$ and integer $s$,

$$
 z'=az+s\delta_m(Y)
$$

has trivial local class at $p$. See [first_relation](Proof/SRelation.lean).
The multiplier $a$ is uniformly bounded, so the full order property
still gives a large test for $z'$.

Take the [first derivative](Proof/QRFirst.lean) of the $p$-row,
with the action twisted by $\kappa$. This gives a signed torsion
cocycle $f$, a first sum $A$ and an $m$-division point $U$ of $A$.
The value of $f$ at a generator of inertia at $p$ has large order by
the same fibre calculation, with the factor $h$ from transfer.
On the kernel in $H$ of the $p$-rotation, $f(g)=U-gU$ and $gA=A$.
This kernel contains $(cx)^2$ for $x\in H$, since conjugation by $c$
negates the rotation. It also contains all conjugates of those squares.

Choose $q>p$ by simultaneous detection of $z'$ and $f$, avoiding
ramification of $z'$ and all exceptional primes of the grid.
The [comparison on squares](Proof/SChoose.lean) makes
$\operatorname{ord}((\sigma_q^2-1)U)$ large and gives $\sigma_q^2 A=A$.
The [double derivative](Proof/QRDoubleDerive.lean) on the grid gives
an ordinary point-valued $w$. At the inertia generator for $q$ the
$p$-rotation vanishes and the $q$-rotation is one. Its reduction is
$kF\overline A-v\overline A$. Thus $t$ is large. The first test
makes $r$ large for $z'$, which already vanishes locally at $p$.
The same cubic versus quadratic bound now controls $m$. All multipliers
are independent of $z$, the varying primes, and the chosen local
relation apart from the controlled $a$. The proof is
[finite_rational](Proof/SOne.lean).

[Combining the two results](Proof/SPair.lean) proves finiteness
for the two initial twists. Each new prime provided by the
detector has a genus sum of infinite order, so the argument applies
to that new pair too. [The final transfer](Proof/SFClasses.lean)
retains finiteness on the very same classes as the exact ranks.
