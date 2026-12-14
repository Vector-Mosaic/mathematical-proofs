# The two-prime descent on the nonzero component

A genus point of infinite order supplies a rational point $Y$ of
infinite order on one of the two twists. Why should every rational
point of this twist be dependent on $Y$ modulo torsion? The difficulty
is that the first descent pairs a rational point with a point on
which Galois acts by an imaginary quadratic character. On the twist
carrying $Y$, both $Y$ and a prospective second independent point
are rational. We need a new source for the opposite sign.

The argument uses two auxiliary primes at each precision $m=2^s$.
At the first prime $p$ we arrange that a suitable integral combination
$R$ of the two points has trivial local Kummer class. A derivative of
the $p$-indexed family supplies the opposite sign. At the second prime
$q$ we detect $R$ and this derivative together. The resulting two
orders $r,t$ are each bounded below by a positive constant times $m$,
whereas reciprocity gives $r^2t\ll m^2$. Keeping the constants uniform
is essential because $R$, the derivative and both primes can change
with $s$.

The arithmetic implication is
[two_layers_rank_one](Proof/QROne.lean). The construction of its
input from the same parametrization that gives the class images
culminates in [genus_bound](Proof/QRGenus.lean). We explain the
construction first, then the two prime choices and the contradiction.

## The rational projection

Let $B/\mathbf Q$ be the original curve, let $N$ be its conductor,
and fix a [sheet](Proof/ClassSheet.lean) of discriminant
$\Delta=Dd<-4$. Here $D,d$ are relatively prime odd fundamental
discriminants of opposite signs, $\Delta\equiv1\pmod 8$, and all
primes dividing $N$ split in $K=\mathbf Q(\sqrt{\Delta})$. Let
$G=G_{\mathbf Q}$ and let $c\in G$ be complex conjugation. Write
$\xi=\chi_D$, $\eta=\chi_d$, $\chi=\xi\eta$. Thus
$\chi(c)=-1$ and $\ker\chi=G_K$.

Let $Z$ be the genus-weighted sum of the class images. On $G_K$
it transforms by the common restriction of $\xi$ and $\eta$.
The [two projections](Proof/ProjectEigen.lean) are

$$
Z_d=Z-\xi(c)cZ,\qquad Z_D=Z-\eta(c)cZ.
$$

They transform on $G$ by $\eta$ and $\xi$ respectively. Their sum
is $2Z$, so if $Z$ has infinite order,
[at least one projection](Proof/PrimeComponent.lean) has infinite
order. Interchange the two labels if necessary and take this to be
$Z_d$. Under the twist isomorphism $\psi:E=B^{(d)}\to B$ over
$\overline{\mathbf Q}$ we have $Z_d=\psi(Y)$ with $Y\in E(\mathbf Q)$
of infinite order. We retain the factor of two in the projection.

The [one-prime argument](Proof/KDSigns.lean) applied to the same
projection on $B^{(D)}$ gives rank zero there. Our task here is to
prove $\operatorname{rank} E(\mathbf Q)=1$.

## Two compatible families of cyclic quotients

At an odd good prime $\ell$ write $\sigma_\ell$ for the chosen
arithmetic Frobenius lift, $F_\ell$ for Frobenius on the geometric
special fibre of $E$, and $\operatorname{red}_\ell$ for reduction.
Set $n_\ell=\ell+1$ and
$a_\ell=\ell+1-\#\widetilde E(\mathbf F_\ell)$. Reduction intertwines
$\sigma_\ell$ and $F_\ell$ and is invariant under inertia $I_\ell$
at the chosen place. We use [compatible places](Proof/KDPlaces.lean) for local
cohomology and the tests on division points.

The [two-layer condition](Proof/QRGrid.lean) fixes an open normal
subgroup $H\subset G$ contained in $\ker\chi$. Put $L=[G:H]$.
For each sufficiently large inert prime $p$ there is a row of points
$\alpha_i\in E(\overline{\mathbf Q})$ indexed by
$i\in\mathbf Z/n_p\mathbf Z$. Once this row has been fixed, for
every sufficiently large inert $q>p$ there are a second row
$\gamma_j$ and an array $\beta_{ij}$ with $j\in\mathbf Z/n_q\mathbf Z$.
The threshold for $q$ may depend on $p$ and the entire first row.

The action of $h\in H$ translates $i$ by $\delta(h)$ and $j$ by
$\epsilon(h)$ in all three families, simultaneously on the array.
For $\ell=p,q$ the corresponding [rotation](Proof/KDEuler.lean)
$\delta_\ell:H\to\mathbf Z/n_\ell\mathbf Z$ is a locally constant
homomorphism satisfying

$$
\delta_\ell(g^{-1}hg)=\chi(g)\delta_\ell(h)
\qquad (g\in G,\ h\in H).
$$

It vanishes on $H\cap I_v$ at finite primes $v\ne\ell$. If an
element of $H$ acts on $\mu_\ell$ by a nonsquare exponent, its
rotation is odd. Parity is well defined since $n_\ell$ is even.
We take the primes large enough that $I_\ell\subset H$ and use
[an inertia element](Proof/QRBounds.lean) $\iota_\ell$ with such
an exponent.

The trace identities are

$$
\begin{aligned}
 \sum_i\alpha_i&=a_pY,& \sum_j\gamma_j&=a_qY,\\
 \sum_i\beta_{ij}&=a_p\gamma_j,&
 \sum_j\beta_{ij}&=a_q\alpha_i .
\end{aligned}
$$

For every $g\in G$ the specializations satisfy

$$
\begin{aligned}
 \operatorname{red}_p(g\alpha_i)&=F_p\operatorname{red}_p(gY),\\
 \operatorname{red}_q(g\gamma_j)&=F_q\operatorname{red}_q(gY),\\
 \operatorname{red}_q(g\beta_{ij})&=F_q\operatorname{red}_q(g\alpha_i).
\end{aligned}
$$

The last identity retains $g\alpha_i$ inside the reduction. These
points need not be rational. Only specialization at the newer prime
is required for the array.

### Why the two traces hold together

Start with the original marked CM curves and a
[parametrization](Proof/ECCharts.lean) giving the
[prescribed class images](Proof/ECParamSpecialization.lean).
At each inert prime the [numbering of the torsion lines](Proof/KDPrincipal.lean)
on the principal curve transports to the other curves by fixed
isogenies of degree prime to the auxiliary primes. The choices
of curves, markings and transports are finite. The construction in
[two_family_rows](Proof/QRFamily.lean) fixes their common stabilizing
subgroup before either prime is chosen.

For a marked source $(J,T)$ choose a line $U\subset J[p]$ and a
line $V\subset J[q]$. Projection to $J/U$ identifies the full
$q$-torsion on the two curves. Quotient next by the transported
line $V$ and evaluate the parametrization at the image of $T$.
The composite has degree $pq$ and kills both original lines.
Conversely every such isogeny factors through $J/U$, with a
degree-$q$ factor killing the transported line. The
[comparison of the two orders](Proof/QRDouble.lean) follows by
applying this characterization with $p$ and $q$ interchanged.
The [Galois action](Proof/QRDoubleGal.lean) transports both lines
on the original source. There is no requirement that $H$ fix all
the new quotient curves.

Summing over either line gives the relevant
[Hecke trace](Proof/HCompare.lean) up to a translation independent
of the marked source. The genus character is nontrivial. Multiplication
by a class on which it is $-1$ negates its total sum, so the sum of
its integer weights is zero. Thus both translations disappear in
the weighted families, including the traces taken after one quotient.

For the [specialization at $q$](Proof/QRDoubleRed.lean), all
$q$-torsion of the inert CM source reduces to zero on a good model.
The first isogeny has odd degree $p$ prime to $q$, and reduction is
injective on its kernel. Pass to a good model of its quotient.
The dual sends a $q$-torsion point there back to a point reducing
to zero. Applying the original isogeny shows that its $p$-multiple
reduces to zero, which suffices since $p\ne q$. The single-quotient
Frobenius formula now applies to the second quotient. The argument
works on every Galois conjugate.

Finally take the [projection to $E$](Proof/QRPart.lean). If
$\alpha_i^0,\gamma_j^0,\beta_{ij}^0$ denote the weighted families
on $B$, then, for instance,

$$
\begin{aligned}
 \psi(\alpha_i)&=\eta(\sigma_p)
       \bigl(\alpha_i^0-\xi(c)c\alpha_{-i}^0\bigr),\\
 \psi(\beta_{ij})&=\eta(\sigma_p)\eta(\sigma_q)
       \bigl(\beta_{ij}^0-\xi(c)c\beta_{-i,-j}^0\bigr).
\end{aligned}
$$

The formula for $\gamma$ uses $q$ in place of $p$. Intersect the
original subgroup with $\ker\eta$ once. Conjugation reverses both
offsets, explaining the negative indices. Each trace acquires the
sign $\eta(\sigma_\ell)$ of its own prime, exactly the change of
Frobenius trace under the twist. The same signs give the specialization
identities by equivariance of reduction and equality of the two
reduction kernels under $\psi$. From here on $H,L$ refer to this
fixed subgroup and its index.

## A uniform division estimate for a varying rational point

It suffices to show that any homomorphism
$\theta:E(\mathbf Q)\to\mathbf Z$ vanishing at $Y$ is zero.
Indeed, finite generation gives an
[integral coordinate](PrimeTwists/Sah.lean) $\lambda$ with
$\lambda(Y)\ne0$. If $W\in\ker\lambda$ has infinite order, choose a
coordinate $\mu$ nonzero on $W$. Then
$\lambda(Y)\mu-\mu(Y)\lambda$ vanishes at $Y$ and is nonzero on $W$.
Consequently the desired assertion makes $\ker\lambda$ torsion, and
$\operatorname{im}\lambda$ has rank one. This is the
[rank criterion](Proof/QRRank.lean).

Suppose, towards a contradiction, that $\theta(Y)=0$ and
$z_0=|\theta(W)|>0$. For $m=2^s$ put

$$
 H_m=H\cap\ker(G\longrightarrow\operatorname{Aut}E[m]).
$$

For any $R\in E(\mathbf Q)$ and $mT=R$ write $a_T(g)=gT-T$.
This Kummer cocycle takes values in $E[m]$. On $H_m$ it is a
homomorphism. We will use a constant $D_0>0$ depending only on
$E,H$ such that for every $s,R,T$ and integral coordinate $\nu$
there exists $x\in H_m$ with

$$
 m\mid D_0|\nu(R)|\operatorname{ord}\bigl(a_T((cx)^2)\bigr).
$$

The uniformity in $R$ is what lets us choose a linear combination
after choosing $p$. Here and below $\operatorname{ord}$ is additive
order, with $\operatorname{ord}(0)=1$.

### The scalar and the translation

Choose $\tau\in G$ acting on the two-adic Tate module as $uI$ with
$u\ne1$, by [Tate.scalar](PrimeTwists/Division.lean). Put
$C_0=2^{v_2(u-1)}$. The [finite-level scalar argument](Proof/QRSah.lean)
looks at the values of $a_T$ on the kernel of the full two-adic
representation. Choose $g$ on this kernel maximizing the order
$e=\operatorname{ord}(a_T(g))$. All the orders divide $m$, hence $e$
kills every such value. Thus $V_0=eT$ is fixed by the kernel.
The scalar commutes with the image, so $\tau xV_0=x\tau V_0$ for
all $x\in G$.

Choose an integer $d_s$ with $d_s(u-1)\equiv C_0\pmod m$, by inverting
the unit part of $u-1$. Then $Q=C_0V_0-d_s(\tau V_0-V_0)$ is rational.
Indeed

$$
 (x-1)(\tau V_0-V_0)=(\tau-1)(xV_0-V_0),\qquad xV_0-V_0\in E[m].
$$

It follows that $mQ=C_0eR$, giving $m\mid C_0e|\nu(R)|$ for every
$\nu$. The element $g^L$ belongs to $H_m$ and has translation
$L a_T(g)$. Passing to this subgroup costs at most the fixed factor
$L$ in the order.

### Keeping either sign at the prime two

For each $P\in E[m]$ and each sign $\varepsilon$,
[rotate_bound](Proof/QRRotate.lean) supplies $v\in G$ with

$$
 \operatorname{ord}(P)\mid
 32\operatorname{ord}\bigl((1+\varepsilon c)vP\bigr).
$$

Here is why the loss is bounded even at two. An involution of
determinant $-1$ on the Tate module has at most $2m$ fixed vectors
modulo $m$. A primitive row on which it acts by $-1$ evaluates on
fixed vectors in the subgroup killed by two. This value and one
further coordinate determine the vector. The
[fixed-vector argument](Proof/KDFixed.lean) applies to both $c$
and $-c$.

In particular the kernel of $1+\varepsilon c$ on $E[64]$ has order
at most $128$. If it contains every conjugate of a point $P_0$
of order $64$, then $\langle P_0\rangle$ has index at most two in
that kernel. Every double in the kernel belongs to
$\langle P_0\rangle$ and has order dividing $32$, so belongs to
$\langle2P_0\rangle$. This would make $\langle2P_0\rangle$ a
[Galois-stable cyclic subgroup of order 32](PrimeTwists/Isogeny32.lean),
which is impossible. Apply this to $P_0=2^{a-6}P$ if $P$ has order
$2^a$ with $a\ge6$. A nonzero projected conjugate of $P_0$ gives
order at least $2^{a-5}$ for the projected conjugate of $P$.
For $a\le5$ the claimed divisibility is automatic.

For $x\in H_m$ we have $a_T((cx)^2)=(1+c)a_T(x)$ and
$a_T(vxv^{-1})=v a_T(x)$. Taking a suitable conjugate of $g^L$
therefore gives the asserted [uniform estimate](Proof/QRSelect.lean)
with $D_0=32LC_0$. The negative sign will be used on a different
cocycle.

## Choosing the first prime and cancelling one local class

Set $C=D_0|\lambda(Y)|>0$, take $mV=Y$, and apply the estimate to
$Y,\lambda$. Chebotarev gives an arbitrarily large prime $p$ whose
Frobenius agrees with a conjugate of $cx$ in a finite quotient
recording $G/H$, $E[m]$ and $V$. Thus $\chi(\sigma_p)=-1$,
$\sigma_p$ acts on $E[m]$ as a conjugate of $c$, and

$$
 m\mid C\operatorname{ord}\bigl((\sigma_p^2-1)V\bigr).
$$

Conjugating the square preserves the translation order since the
square fixes $E[m]$ and any two lifts of $Y$ differ by $m$-torsion.
This is [rational_prime](Proof/QRHit.lean).

At either selected prime $\ell$ the [determinant](Proof/KDCong.lean)
gives $\ell\equiv-1\pmod m$. Also $\sigma_\ell^2$ fixes $E[m]$,
and the fixed subgroup of $\sigma_\ell$ has at most $2m$ elements.
Good reduction preserves the order of a point of exact order $m$.
Applying the [Frobenius polynomial](Proof/KDPoly.lean)
$F_\ell^2-a_\ell F_\ell+\ell=0$ to its reduction gives
$m\mid a_\ell$. Write

$$
 n_\ell=mk_\ell,\qquad a_\ell=mb_\ell,
 \qquad k_\ell\in\mathbf N,\quad b_\ell\in\mathbf Z .
$$

Let $\kappa_p$ be the map from $E(\mathbf Q)$ to
$H^1(\mathbf Q_p,E[m])$ given by the local Kummer class.
[Local duality and the Euler characteristic](Proof/KDH1Size.lean)
give

$$
 \#H^1(\mathbf Q_p,E[m])=\bigl(\#E[m]^{G_{\mathbf Q_p}}\bigr)^2
 \le (2m)^2 .
$$

The Kummer image is isotropic for the perfect local Tate pairing.
An isotropic subgroup injects into the character group of the
quotient, so its order is at most $2m$. The order of
$\kappa_p(Y)$ is at least $m/C$. Indeed a multiple of this class
which vanishes locally gives a coboundary on $E[m]$. Evaluation at
$\sigma_p^2$ kills the coboundary, hence kills the corresponding
multiple of $(\sigma_p^2-1)V$.

Take $k$ to be the index of $\langle\kappa_p(Y)\rangle$ in
$\operatorname{im}\kappa_p$. By [local_dependence](Proof/QRLocal.lean)
there exists $a\in\mathbf Z$ with

$$
 0<k\le 2C,\qquad R=kW+aY,\qquad \kappa_p(R)=0.
$$

There is no bound needed on $a$. We have
$|\theta(R)|=kz_0$, so for $mT=R$ the same uniform estimate
gives $x\in H_m$ satisfying

$$
 m\mid D_0kz_0\operatorname{ord}\bigl(a_T((cx)^2)\bigr).
$$

The vanishing at $p$ will remove a possible ramified term in
reciprocity at precisely the prime where we form the first derivative.

## A signed derivative at the first prime

For a cyclic family $u$ of length $n_\ell$ put

$$
 \mathcal D_\ell u=\sum_{i=0}^{n_\ell-1} i u_i.
$$

Shifting the family forward by one changes this weighted sum by
$n_\ell u_0-\sum_i u_i$. Consequently the
[corrected partial sum](Proof/KDCycle.lean)

$$
 f_p(h)=\sum_{0\le i<[\delta(h)]}(k_p\alpha_i-b_pY)
$$

satisfies $mf_p(h)=(h-1)\mathcal D_p\alpha$. Here brackets denote
the least nonnegative representative. A full period of the summands
has sum zero. Concatenating intervals therefore proves the cocycle
identity on $H$, even when addition of the offsets wraps around.

Transfer with the signed action $g*P=\chi(g)gP$ of $G$, which
restricts to the original action on $H$. Fix representatives $s_u$
for $u\in G/H$. The [explicit transfer](Proof/KDTransfer.lean) is

$$
 w_p(g)=\sum_{u\in G/H}s_{gu}*f_p(s_{gu}^{-1}g s_u),
 \qquad A=\sum_{u\in G/H}\chi(s_u)s_u\mathcal D_p\alpha .
$$

The identity $mw_p(g)=g*A-A$ follows by reindexing the cosets.
Take $mU=A$ and put $z(g)=w_p(g)-(g*U-U)$. This is an
$E[m]$-valued cocycle for the signed action. For $h\in\ker\delta$
every conjugate in the transfer also has zero rotation. Thus

$$
 hA=A,\qquad z(h)=U-hU\qquad(h\in\ker\delta).
$$

Here $\ker\delta$ is a subgroup of $H$. These identities will let us
measure the division of $A$ even though $A$ need not be rational.

### Measuring the action of inertia

For either prime let $\overline P$ denote the reduction at that prime
and put $J_\ell(P)=(k_\ell F_\ell-b_\ell)\overline P$. The basic
[order identity](Proof/KDOrder.lean), for $mS=P$ with
$\sigma_\ell^2P=P$, is

$$
 J_\ell(P)=-F_\ell\operatorname{red}_\ell((\sigma_\ell^2-1)S).
$$

Indeed the left side is $(n_\ell F_\ell-a_\ell)\overline S$.
As $F_\ell^2\overline P=\overline P$ and $a_\ell=mb_\ell$,
we may replace $a_\ell\overline S$ by $a_\ell F_\ell^2\overline S$.
The Frobenius polynomial gives the formula. The displacement is
$m$-torsion, so reduction preserves its exact order, as does
Frobenius. In particular $J_\ell(P)$ is killed by $m$.

Apply this with $P=Y$ and $\ell=p$. On $\iota_p$ the coboundary
adjustment reduces to zero. In each coset the length of the interval
in $f_p$ has residue $\chi(s_u)\delta(\iota_p)$, while the signed
action on its reduced summands contributes another $\chi(s_u)$.
We may use the signed length because $m\mid n_p$ and $mJ_p(Y)=0$.
The signs cancel, giving [the first derivative formula](Proof/QRFirst.lean)

$$
 \operatorname{red}_p z(\iota_p)
   =L[\delta(\iota_p)]J_p(Y),\qquad
 m\mid CL\operatorname{ord}(z(\iota_p)).
$$

Here $[\delta(\iota_p)]$ is odd. The factor $L$ accounts for the
possible loss from adding the $L$ equal contributions.

## One second prime detects both orders

The two cocycles $a_T,z$ are homomorphisms on $H_m$. For $x\in H_m$,
their values at the square of $cx$ are

$$
 a_T((cx)^2)=(1+c)a_T(x),\qquad z((cx)^2)=(1-c)z(x).
$$

Indeed $(cx)^2=(cxc^{-1})x$ and conjugation acts on the two
homomorphisms by the ordinary and signed actions, respectively.
More generally $z(vxv^{-1})=\chi(v)vz(x)$ for any $v\in G$ since
$x$ acts trivially on the signed coefficient group.

Take $x$ detecting $R$ as above. The element $\iota_p$ lies in
$H_m$ and $a_T(\iota_p)=0$. To see the latter, $\iota_p T-T$ is
$m$-torsion and reduces to zero. Likewise $\iota_p$ fixes $E[m]$
pointwise. The negative-sign projection estimate supplies a conjugate
$v$ of $\iota_p$ with

$$
 \operatorname{ord}(z(\iota_p))\mid
 32\operatorname{ord}\bigl(z((cv)^2)\bigr).
$$

We still have $a_T(v)=0$. Replacing $x$ by $xv$ leaves the rational
test unchanged and adds $z((cv)^2)$ to the signed test. For two
elements $P,Q$ of a finite abelian two-group, the larger
of the orders of $P$ and $P+Q$ kills both, hence kills $Q$.
Thus one of $x,xv$, say $x'$, works for both tests. This is the
[simultaneous choice](Proof/QRSelect.lean).

Put $g=cx'$. Then $g^2\in H_m$ and $\delta(g^2)=0$, since
conjugation by $c$ reverses the offset. The same holds for every
conjugate of $g^2$. In particular all these conjugates fix $A$.
The displacement of $U$ under each of them is the negative of the
corresponding value of $z$. Its order is therefore unchanged by
conjugation. The rational displacement of $T$ has the same invariance.

Choose an open normal subgroup contained in $H$ fixing $E[m],T,U$.
[Chebotarev in this finite quotient](Proof/QRChebotarev.lean)
gives a prime $q$ above all previous thresholds and above $p$ whose
Frobenius agrees with a conjugate of $g$. Normality gives agreement
also for the squares. As $g$ acts by $c$ on $E[m]$ and $\chi(g)=-1$,
$q$ meets the same inertness and congruence conditions as $p$.
The [two division tests](Proof/QRHit.lean) give

$$
\begin{aligned}
 r&=\operatorname{ord}((\sigma_q^2-1)T),&
      m&\mid D_0 k z_0 r,\\
 \sigma_q^2 A&=A,&
      m&\mid 32CL\operatorname{ord}((\sigma_q^2-1)U).
\end{aligned}
$$

The smaller subgroup used for Chebotarev serves only to specify
this finite quotient. The transfer still uses $H$ of index $L$.

## The integral double derivative

Now choose the array at $p,q$. We need an ordinary cocycle on $H$
whose multiple by $m$ is the coboundary of
$\mathcal D_p\mathcal D_q\beta$. Division of this coboundary point by
point could leave an $m$-torsion error in the cocycle identity.
[The construction on the array](Proof/QRCycle.lean) writes
down increments and checks the identity before multiplication by $m$.

Write $\mathcal D_\ell^x u=\sum_i i u_{x+i}$ with the same integer
weights as before. At $(i,j)$ the increments for a step in the first
and second directions are respectively

$$
\begin{aligned}
 P_{ij}&=k_p\mathcal D_q^j(\beta_{i,\cdot})-b_p\mathcal D_q^j\gamma,\\
 Q_{ij}&=k_q\mathcal D_p^i(\beta_{\cdot,j})-b_q\mathcal D_p^i\alpha .
\end{aligned}
$$

Their sums around full periods in their own directions are zero by
the two traces. The mixed differences agree. In fact

$$
\begin{aligned}
 P_{i,j+1}-P_{ij}
  &= k_p(n_q\beta_{ij}-a_q\alpha_i)-b_p(n_q\gamma_j-a_qY)\\
  &= k_q(n_p\beta_{ij}-a_p\gamma_j)-b_q(n_p\alpha_i-a_pY)\\
  &= Q_{i+1,j}-Q_{ij}.
\end{aligned}
$$

The middle equality uses only the four integer factorizations of
$n_p,n_q,a_p,a_q$. Summing over a rectangle proves that the two
orders of traversal agree, with no cancellation of $m$.

Sum first horizontally, then vertically, from $(0,0)$ to
$(\delta(h),\epsilon(h))$, calling the result $f(h)$. Translation
of the increments by $h$ and the rectangle identity give the
cocycle law by concatenation. Multiplication by $m$ turns each step
into the corresponding difference of
$\mathcal D_p^i\mathcal D_q^j\beta$. Thus

$$
 mf(h)=(h-1)\mathcal D_p\mathcal D_q\beta.
$$

This calculation needs only the actual pair of offsets for each $h$.
No surjectivity or independence of the two rotations is assumed.

### Recovering the signed sum by ordinary transfer

Transfer $f$ to $G$ with the ordinary action. Write $w$ for this
cocycle and $B_0$ for the sum of the conjugates of
$\mathcal D_p\mathcal D_q\beta$ over the chosen representatives.
Then $mw(g)=(g-1)B_0$. On $H$ the transfer vanishes wherever both
rotations vanish. In particular $w$ vanishes on $H\cap I_v$ for
all finite $v\ne p,q$.

For $h\in\ker\delta$ the horizontal segment is empty. The remaining
sum uses the terms

$$
 k_q\mathcal D_p(\beta_{\cdot,j})-b_q\mathcal D_p\alpha
 \qquad (0\le j<[\epsilon(h)]).
$$

After acting by $s_u$ and reducing at $q$, each term becomes
$J_q(s_u\mathcal D_p\alpha)$. To see that $m$ kills this point, sum
the conjugate first derivatives over $j$. This sum reduces both to
$n_q F_q\operatorname{red}_q(s_u\mathcal D_p\alpha)$ by
specialization and to $a_q\operatorname{red}_q(s_u\mathcal D_p\alpha)$
by the trace. Thus the segment length for $s_u^{-1}hs_u$ may
again be replaced by the signed integer $\chi(s_u)[\epsilon(h)]$.
This time the transfer has ordinary action. The surviving sign
recovers exactly the first sum $A$, so the
[double derivative formula](Proof/QRDoubleDerive.lean) is

$$
 \operatorname{red}_q w(h)=[\epsilon(h)]J_q(A)
 \qquad(h\in\ker\delta).
$$

In particular $\delta(\iota_q)=0$ and $\epsilon(\iota_q)$ is odd.
Since $\sigma_q^2 A=A$ and $mU=A$, the order identity at $q$ yields

$$
 t=\operatorname{ord}(\operatorname{red}_q w(\iota_q))
   =\operatorname{ord}((\sigma_q^2-1)U),\qquad
 m\mid 32CLt .
$$

## Reciprocity with the first prime allowed to ramify

Choose $mX=B_0$ and put $w_0(g)=w(g)-(g-1)X$. This gives a
locally constant $E[m]$-valued cocycle. At $\iota_q$ the adjustment
reduces to zero. Reduction is injective on $E[m]$, giving
$\operatorname{ord}(w_0(\iota_q))=t$.

Choose the [uniform multiplier](Proof/KDUniform.lean) $b>0$
divisible at every finite place $v$ by
$\bigl(\max(4,v(\Delta_{\min,v}))\bigr)!$, where $\Delta_{\min,v}$
is a local minimal discriminant of $E$. This is possible by good
reduction outside a finite set. For $v\ne p,q$ the
[local inertia bound](Proof/KDAllLocal.lean) makes $bL[w_0]$ locally Kummer.
It uses the vanishing of $w$ on $H\cap I_v$ and absorbs the subgroup
index and the uniform local multiplier. This includes $v=2$.
At $p$ the class $\kappa_p(R)$ already vanishes. This is the reason
for taking the combination with $Y$ at the first prime.

Put $u=\kappa_q(R)$ and $v_0=2bL[w_0]_q$ in
$\mathcal H=H^1(\mathbf Q_q,E[m])$. The pairing of $bL[w_0]$
with the Kummer class of $R$ vanishes at every other finite place
by the preceding alternatives and isotropy. Doubling kills the
archimedean invariant. Hence [global reciprocity](Proof/KDReciprocity.lean)
gives $\langle v_0,u\rangle_q=0$, while
$\langle u,u\rangle_q=0$ by isotropy.

Two local evaluations control the number of elements these classes
supply in the kernel of $\langle\,\cdot\,,u\rangle_q$.

* Evaluation at $\sigma_q^2$ gives $r\mid\operatorname{ord}(u)$
  since $\sigma_q^2$ fixes $E[m]$.
* If $i v_0=j u$, evaluation at $\iota_q$ gives
  $i(2bL)w_0(\iota_q)=0$ because $\iota_q$ fixes $T$ and $E[m]$.
  Thus the multiples of $v_0$ occupy at least
  $d_0=\operatorname{ord}(2bLw_0(\iota_q))$ distinct cosets of
  $\langle u\rangle$, and $t\le 2bL d_0$.

These [evaluations](Proof/KDLocTest.lean) are independent of the
torsion coboundary representative at the indicated elements.
The kernel has size at least $\operatorname{ord}(u)d_0$. By
perfection the character $x\mapsto\langle x,u\rangle_q$ has image
of size $\operatorname{ord}(u)$. The [pairing count](Proof/KDSize.lean)
and the local Euler characteristic give

$$
 r^2d_0\le\operatorname{ord}(u)^2d_0\le\#\mathcal H
 =\bigl(\# E[m]^{G_{\mathbf Q_q}}\bigr)^2\le (2m)^2.
$$

This proves the [second-prime bound](Proof/QRBounds.lean)
$r^2t\le 2bL(2m)^2$. The version of
[the global estimate](Proof/KDBound.lean) used here permits a
vanishing rational Kummer class as an alternative at each finite
place other than $q$.

## The bound independent of the precision

We have $m\le D_0 k z_0 r$, $m\le 32CLt$ and $k\le2C$.
Squaring the first inequality and multiplying by the second gives

$$
 m^3\le (2D_0 C z_0)^2(32CL)r^2t
 \le 8bL(2D_0 C z_0)^2(32CL)m^2 .
$$

Every factor on the right apart from $m^2$ was fixed before the
choice of precision. In [precision_bound](Proof/QRPrecision.lean)
one cancels $m^2$. The formal proof takes $s$ equal to the resulting
integer bound for $m$ and uses $s<2^s$. This rules out the proposed
$\theta,W$ and proves $\operatorname{rank} E(\mathbf Q)=1$.

Finally the [integral genus eigenspace](Proof/GenusRank.lean) consists
of the points of $B(\overline{\mathbf Q})$ on which $G_K$ acts by
the common restricted character. The two rational twist images lie
inside it. Their intersection is killed by two, and their sum contains
the double of every point in the eigenspace by the projection formulas.
Hence its rank is the sum of the two twist ranks. Using the one-prime
rank-zero conclusion for the opposite component gives

$$
 \operatorname{rank} B^{(D)}(\mathbf Q)
 +\operatorname{rank} B^{(d)}(\mathbf Q)=1 .
$$

If the other projection survives, the same argument with the two
characters exchanged uses the very same unprojected families.
This proves the [genus rank bound](Proof/SinglePair.lean) for
the given class images whenever the genus sum has infinite order.
The argument starts with that arithmetic hypothesis. Finding such
a sum and deducing assertions about analytic ranks are separate
questions.
