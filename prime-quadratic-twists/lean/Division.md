# Large two-primary order at an inert prime

This supplement gives an alternative proof of the division estimate used in §3 of the paper and follows it through to the reduction of the genus point. The paper obtains the estimate from Theorem 1.1 of Davide Lombardo and Sebastiano Tronto, *Explicit Kummer theory for elliptic curves* (published as *Effective Kummer theory for elliptic curves*). Here we prove just the case of equal two-power levels needed in §3. The bound may depend on both the curve and the point.

**Inert reduction.** Let $E/\mathbb Q$ be an elliptic curve, $R\in E(\mathbb Q)$ a point of infinite order, and $K_0/\mathbb Q$ an imaginary quadratic field. Given an integer $u\geq 0$, a single conjugacy class in a finite Galois extension of $\mathbb Q$ supplies, up to finitely many exceptions, odd primes $\ell$ of good reduction inert in $K_0$ such that

$$
2^{u+1}\mid \operatorname{ord}_{E(\mathbb F_\ell)}(\overline R).
$$

The class has positive natural density relative to the rational primes. Any additional finite set of primes may be excluded. We use a short Weierstrass equation over $\mathbb Q$, as in [Division.lean](PrimeTwists/Division.lean). Every elliptic curve over $\mathbb Q$ admits one, and we may exclude primes at which the chosen change of coordinates fails to be integral and invertible.

There are two uses of irreducibility in this proof. It first supplies a conjugate of complex conjugation that lets us construct a nonidentity scalar in the two-adic image. Sah's argument then produces one nonzero Kummer translation. A second use of irreducibility gives two independent translations and hence the required index bound. The proof works also for curves with geometric complex multiplication.

## 1. The degree to be bounded

Write $G=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ and choose coordinates on the Tate module

$$
T=T_2E\simeq\mathbb Z_2^2,\qquad
V_j=T/2^jT\simeq E(\overline{\mathbb Q})[2^j],\qquad
\rho:G\longrightarrow\operatorname{GL}_2(\mathbb Z_2).
$$

Choose $R_0=R$ and $2R_{j+1}=R_j$, using surjectivity of multiplication by two on geometric points. Then

$$
z(g)=(gR_j-R_j)_j\in T,\qquad
z(gh)=z(g)+\rho(g)z(h).
$$

The differences lie in the stated torsion groups and are compatible under doubling. Both $\rho$ and $z$ are continuous since each finite-level action is determined by finitely many algebraic coordinates. Write $\rho_j,z_j$ for their reductions. The Weil pairing gives $\det\rho=\chi_{\mathrm{cyc},2}$, the two-adic cyclotomic character. Thus for complex conjugation $c$ the matrix $C=\rho(c)$ satisfies $C^2=I$ and $\det C=-1$. An arithmetic Frobenius lift at $3$ has determinant $3$, of infinite order in $\mathbb Z_2^\times$. Only the cyclotomic action is used at $3$, so $E$ may have bad reduction there. See [Tate.lean](PrimeTwists/Tate.lean) and [Cyclotomic.lean](PrimeTwists/Cyclotomic.lean).

Set

$$
F_j=\mathbb Q(E[2^j]),\qquad L_j=F_j(R_j),\qquad
H_j=z_j(\ker\rho_j)\subseteq V_j,\qquad I_j=[V_j:H_j].
$$

Here fields of points are formed by adjoining coordinates. All the $2^j$-division points of $R$ are $R_j+V_j$, so adjoining the whole fibre gives the same $L_j$. On $\ker\rho_j$ the cocycle is a homomorphism modulo $2^j$. Its image parametrizes the orbit of $R_j$ over $F_j$. Every $F_j$-embedding of $L_j$ into $\overline{\mathbb Q}$ extends to an automorphism over $F_j$, and two restrictions agree exactly when the images of $R_j$ agree. Separability therefore gives

$$
|H_j|=[L_j:F_j],\qquad
I_j=\frac{2^{2j}}{[L_j:F_j]}.
$$

The assertion called `Tate.LombardoTronto` in [TateDegree.lean](PrimeTwists/TateDegree.lean) is that **one positive integer is divisible by every $I_j$**. A uniform integer upper bound $B_{\ast}$ suffices, since each $I_j$ then divides $B_{\ast}!$. This is the assertion proved by `Tate.division` in [Division.lean](PrimeTwists/Division.lean).

## 2. Irreducibility from the level 32 obstruction

We need the following property, called `Mixing` in [ScalarMixing.lean](PrimeTwists/ScalarMixing.lean).

$$
0\ne v\in T\quad\Longrightarrow\quad
\exists h\in G,\quad \det(v,\rho(h)v)\ne 0. \tag{1}
$$

This is irreducibility over $\mathbb Q_2$. If it failed, divide the vector spanning an invariant line by a nonzero coordinate of least valuation. The new vector belongs to $T$ and has a coordinate equal to $1$. Every translate is a $\mathbb Z_2$-multiple of it, as one sees from that coordinate. Modulo $32$ the vector has exact order $32$ and generates a Galois-stable cyclic subgroup. Thus it suffices to rule out this one subgroup order. See [TateMixing.lean](PrimeTwists/TateMixing.lean).

### Four rational square roots

Suppose that $P$ generates a stable cyclic subgroup of order $32$. Its unique point of order two, $16P$, is fixed by $G$. It has coordinates $(r,0)$ with $r\in\mathbb Q$. Translating this root to zero gives a model

$$
E_{a,b}:\quad y^2=x^3+ax^2+bx,\qquad
b\ne0,\quad a^2\ne4b.
$$

Indeed, starting from $y^2=x^3+Ax+B$, substitution of $x+r$ for the old abscissa gives $a=3r$, $b=A+3r^2$. The discriminant of the translated equation is $16b^2(a^2-4b)$.

At any stage let the stable subgroup have order $2^s$ with $s\geq2$, generator $P$, and point of order two $T_0=(0,0)$. The usual two-isogeny with kernel $\{O,T_0\}$ is

$$
X=x+a+\frac b x,\qquad Y=y\left(1-\frac b{x^2}\right),\qquad
Y^2=X^3-2aX^2+(a^2-4b)X.
$$

For $x\ne0$ the equation follows from $x^2X=y^2$ and $(X-a)^2-4b=(x-b/x)^2$. The target is nonsingular since $a^2-4b\ne0$ and $(-2a)^2-4(a^2-4b)=16b\ne0$. The coordinate $X$ has poles at $O$ and $T_0$, with no others. The rational map extends between the smooth projective curves and takes these two points to infinity. We use the standard theorem that a morphism of elliptic curves preserving the identity is a homomorphism. Its formulas are rational, hence Galois equivariant. The coordinate and morphism arguments are in [IsogenyTwoCoordinates.lean](PrimeTwists/IsogenyTwoCoordinates.lean), [IsogenyTwoMorphism.lean](PrimeTwists/IsogenyTwoMorphism.lean) and [IsogenyTwo.lean](PrimeTwists/IsogenyTwo.lean).

The image subgroup is stable and cyclic of order $2^{s-1}$. Its unique point of order two is the image of $2^{s-2}P$, a point of order four. This image has the form $(r',0)$ with $r'\in\mathbb Q$ and **$r'\ne0$**. Indeed an affine preimage of $(0,0)$ on the target would satisfy $x\ne0$ and $y^2=x^2X=0$, hence would be killed by two. The nonzero root $r'$ satisfies $(r'-a)^2=4b$. Put $d=(r'-a)/2$. Translating $r'=a+2d$ to zero gives

$$
d^2=b,\qquad a'=a+6d,\qquad b'=4d(a+2d). \tag{2}
$$

In particular $b'\ne0$ and $(a')^2-4b'=(a-2d)^2\ne0$. The successive orders $32,16,8,4,2$ supply four rational choices $d_0,d_1,d_2,d_3$ by (2), with $d_i^2=b_i$ for the coefficients at stage $i$. This is the recursion in [Isogeny32.lean](PrimeTwists/Isogeny32.lean).

### Fermat descent rules out the chain

All four roots are nonzero. Write $u_i=d_{i+1}/(2d_i)$ for $i=0,1,2$. Equation (2) gives

$$
d_i u_i^2=a_i+2d_i,\qquad
2u_i u_{i+1}^2=(u_i+2)^2\quad(i=0,1\text{ in the second identity}).
$$

For the second identity, substitute $a_{i+1}=a_i+6d_i$ and $d_{i+1}=2d_i u_i$ in the first identity at $i+1$. Taking $x=(u_0+2)/(2u_1)$ and $y=(u_1+2)/(2u_2)$ now yields

$$
u_0=2x^2,\qquad xu_1=x^2+1,\qquad u_1=2y^2.
$$

Thus $x\ne0$ and

$$
y^2=\frac{x^2+1}{2x},\qquad
y^4-1=\left(\frac{x^2-1}{2x}\right)^2.
$$

Fermat's square-area theorem forces $x^2=1$. Indeed, if $y^4-1=z^2\ne0$ and $y=p/q$ with $p,q\in\mathbb Z$ and $q>0$, then the positive integral legs $p^4-q^4,2p^2q^2$ and hypotenuse $p^4+q^4$ give a right triangle of area $(zq^2pq)^2$.

Here is the descent proof of the theorem. If a positive integral right triangle has area equal to the square of a rational number, choose one such triangle with least hypotenuse. The greatest common divisor of the legs also divides the hypotenuse. Dividing all sides by this divisor preserves the square-area property, so the triangle is primitive. Put the odd leg first and use the primitive Pythagorean parametrization

$$
A=m^2-n^2,\qquad B=2mn,\qquad C_0=m^2+n^2,\qquad m>n>0.
$$

The area $Amn$ is an integer. Its rational square root, written in lowest terms, must have denominator one. The factors $A,m,n$ are pairwise coprime, so $A=t^2,\ m=r^2,\ n=s^2$ with positive integers $t,r,s$. Now $(t,n,m)$ is again a primitive right triangle with $t$ odd. Its parametrization gives $n=2ij$ and $m=i^2+j^2$ for positive integers $i,j$. Consequently $(i,j,r)$ is a right triangle of area $(s/2)^2$ with $r\le m<C_0$, a contradiction.

Finally $x^2=1$ implies $u_0=2$, whence $d_0u_0^2=a_0+2d_0$ gives $a_0=2d_0$. This contradicts nonsingularity. The arithmetic is in [IsogenyChain.lean](PrimeTwists/IsogenyChain.lean) and [FermatDescent.lean](PrimeTwists/FermatDescent.lean). This proves (1).

## 3. A scalar in the two-adic image

Let $\Gamma=\rho(G)$, a compact subgroup of $\operatorname{GL}_2(\mathbb Z_2)$, and put

$$
\Gamma_n=\{A\in\Gamma:A\equiv I\pmod{2^n}\}.
$$

We will prove that $\Gamma$ contains $\lambda I$ with $\lambda\ne1$. We work with matrices in $\Gamma$ throughout, so roots taken below must also belong to $\Gamma$.

### Two involutions and a trace

The involution $C$ has eigenvalues $1,-1$ over $\mathbb Q_2$. By (1), some element of $\Gamma$ moves the first eigenline and some element moves the second. There is a single $H\in\Gamma$ moving both. If neither witness already works, each preserves the line moved by the other, and their product moves both. Indeed, the second witness fixes the first line before the first witness moves it. On the second line the first witness cannot undo the move, since it preserves this line and is invertible.

Put $\alpha=\operatorname{tr}(CHCH^{-1})$. Then

$$
\alpha\ne2. \tag{3}
$$

Indeed $CH-HC$ takes each eigenline nontrivially into the opposite eigenline, so it is invertible over $\mathbb Q_2$. For $M=CHCH^{-1}$ we have $(M-I)HC=CH-HC$ and $\det M=1$. Therefore $2-\alpha=\det(M-I)\ne0$. This is `Mixing.trace_ne_two` in [ScalarMixing.lean](PrimeTwists/ScalarMixing.lean). The two eigenlines need not give a basis over $\mathbb Z_2$.

### Improving a scalar congruence

For $n\ge2$ and $A=I+2^nX\in\Gamma_n$, products add the leading matrices $X$ modulo $2^n$, because the cross term vanishes modulo $2^{2n}$. For $J\in\Gamma$ the leading matrix of $JAJ^{-1}$ is $JXJ^{-1}$. Set

$$
P(A)=A(CAC),\qquad U=X+CXC.
$$

Then $P(A)\equiv I+2^nU\pmod{2^{2n}}$. The two-by-two identity

$$
X+CXC=\operatorname{tr}(X)I+\operatorname{tr}(CX)C
$$

is integral. To see it, use $Z+\operatorname{adj}(Z)=\operatorname{tr}(Z)I$ for $Z=CX$ and multiply on the right by $C$. Since $\operatorname{adj}(C)C=-I$, this gives $\operatorname{tr}(CX)C=CXC-\operatorname{adj}(X)$. Also $\operatorname{tr}C=0$.

Put $Y=HUH^{-1}$. For any nonnegative integer $r$, consider the word

$$
W=P\bigl(HP(A)H^{-1}\bigr)P(A)^r.
$$

Its leading matrix is

$$
\begin{aligned}
Y+CYC+rU
&=(2+r)\operatorname{tr}(X)I\\
&\quad+(\alpha+r)\operatorname{tr}(CX)C.
\end{aligned}
$$

Indeed $\operatorname{tr}Y=2\operatorname{tr}X$ and $\operatorname{tr}(CY)=\alpha\operatorname{tr}(CX)$. Choosing $r\equiv-\alpha\pmod{2^n}$ makes the second term vanish modulo $2^n$. We have proved

$$
W\in\Gamma_n,\qquad W\text{ is scalar modulo }2^{2n},\qquad
\det W=(\det A)^{4+2r}. \tag{4}
$$

The determinant equality is exact because each application of $P$ squares the determinant. See [ScalarAverageReduction.lean](PrimeTwists/ScalarAverageReduction.lean) and [ScalarAverage.lean](PrimeTwists/ScalarAverage.lean).

### Taking square roots inside the image

For $n\ge2$ let $\mathcal D_n$ consist of the matrices $X\bmod 2$ for which $I+2^nX\in\Gamma_n$. Squaring gives

$$
(I+2^nX)^2=I+2^{n+1}(X+2^{n-1}X^2).
$$

It follows that $\mathcal D_n\subseteq\mathcal D_{n+1}$. These are subsets of the finite set $M_2(\mathbb F_2)$, so they are equal from some level $b\ge2$ onward.

For every $n\ge b$ and $D\in\Gamma_{n+1}$ there exists $S\in\Gamma_n$ with $S^2=D$. Start with $S=I$, so that $S^2\equiv D\pmod{2^{n+1}}$. Suppose $S\in\Gamma_n$ satisfies $S^2\equiv D\pmod{2^{k+1}}$ for $k\ge n$. The error $DS^{-2}$ belongs to $\Gamma_{k+1}$. By equality of the leading digit sets, choose $V\in\Gamma_k$ with matching leading digit one level earlier. The square formula gives $V^2\equiv DS^{-2}\pmod{2^{k+2}}$. Since $S\equiv I\pmod4$, the difference $VS-SV$ vanishes modulo $2^{k+2}$. Thus $(VS)^2\equiv D\pmod{2^{k+2}}$, and $VS$ still belongs to $\Gamma_n$. The sets of approximate roots in $\Gamma_n$ are nested, closed and nonempty, so compactness gives the exact root. Iterating yields

$$
D\in\Gamma_{b+t}\quad\Longrightarrow\quad
D=S^{2^t}\quad\text{for some }S\in\Gamma_b. \tag{5}
$$

This is [ScalarRoots.lean](PrimeTwists/ScalarRoots.lean). The stabilization argument works even when the leading digit sets are proper subsets of the matrix space.

### Keeping the determinant away from one

To pass from (4) to an actual scalar, we must prevent convergence to $I$. Take a positive power $A_0$ of the image of a Frobenius lift at $3$ that lies in $\Gamma_b$, using finiteness of the matrix group modulo $2^b$. Put $d=\det A_0$. We have $d\in1+4\mathbb Z_2$ and $d\ne1$ since $d$ is a positive power of $3$.

Choose $a\ge1$ with $\alpha\not\equiv2\pmod{2^a}$ by (3). Squaring is injective on $1+4\mathbb Z_2$, since two equal squares have equal or opposite roots and the opposite sign is impossible modulo four. Thus $d^{2^a}\ne1$. Fix $k\ge1$ large enough that $d^{2^a}\not\equiv1\pmod{2^k}$. The unit group modulo $2^k$ has order $2^{k-1}$, so the order of $d$ in it is a power of two greater than $2^a$. For each $n$ choose $r\ge0$ with

$$
r\equiv-\alpha\pmod{2^{\max(n,a)}}.
$$

Then $2^a\nmid 2+r$ and $2^{a+1}\nmid 4+2r$. It follows that

$$
d^{4+2r}\not\equiv1\pmod{2^k} \tag{6}
$$

with the **same** $k$ for all $n$. This is [ScalarPower.lean](PrimeTwists/ScalarPower.lean).

Now take $t\ge0$ and $n=b+t$. The square formula above gives $A=A_0^{2^t}\in\Gamma_n$. Apply (4) with this $A$ and the chosen $r$. By (5), write $W=S_t^{2^t}$ with $S_t\in\Gamma_b$. Both $\det S_t$ and $d^{4+2r}$ belong to $1+4\mathbb Z_2$, and their $2^t$-th powers agree. Injectivity gives $\det S_t=d^{4+2r}$, so (6) applies to $S_t$.

Write $\operatorname{off}(Z)=Z-Z_{11}I$, using the upper left entry. This vanishes precisely for scalar matrices. Cayley–Hamilton gives

$$
\operatorname{off}(Z^2)=\operatorname{tr}(Z)\operatorname{off}(Z).
$$

For $Z\equiv I\pmod4$, its trace is twice a unit. Hence if $Z^2$ is scalar modulo $2^{m+1}$, then $Z$ is scalar modulo $2^m$. Apply this $t$ times to $W=S_t^{2^t}$. The matrix $S_t$ is scalar modulo $2^{2n-t}=2^{2b+t}$, in particular modulo $2^t$. The nested closed sets

$$
\{S\in\Gamma : \operatorname{off}(S)\equiv0\pmod{2^t},\quad
\det S\not\equiv1\pmod{2^k}\}
$$

are nonempty for every $t$. Their intersection contains a scalar $\lambda I$ with $\lambda\ne1$, as required. See [ScalarLimit.lean](PrimeTwists/ScalarLimit.lean), [Homothety.lean](PrimeTwists/Homothety.lean) and `Tate.scalar` in [Division.lean](PrimeTwists/Division.lean).

## 4. From a scalar to bounded division indices

Let $N=\ker\rho$ be the kernel on the entire Tate module. Suppose $z$ vanished on $N$. The cocycle equation then implies $z(g)=z(g')$ whenever $\rho(g)=\rho(g')$. Choose $h\in G$ with $\rho(h)=\lambda I$ as above. The elements $hg$ and $gh$ have the same image, so

$$
z(h)+\lambda z(g)=z(g)+\rho(g)z(h).
$$

This is Sah's scalar argument. Write $\lambda-1=2^e\varepsilon$ with $\varepsilon\in\mathbb Z_2^\times$ and set $\eta=\varepsilon^{-1}z(h)$. Then

$$
2^e z(g)=\rho(g)\eta-\eta\qquad(g\in G).
$$

Let $\eta_j\in E[2^j]$ be the projection of $\eta$. The point $Q_j=2^eR_j-\eta_j$ is fixed by every $g$, hence rational, and $2^j Q_j=2^eR$. The Mordell–Weil theorem gives a homomorphism $f:E(\mathbb Q)\to\mathbb Z$ with $f(R)\ne0$, by taking a coordinate of the free quotient. Now $2^j$ divides the fixed nonzero integer $2^e f(R)$ for every $j$, a contradiction. Thus some $\sigma\in N$ has $v=z(\sigma)\ne0$. See [Sah.lean](PrimeTwists/Sah.lean).

Choose $h$ by (1) so that $w=\rho(h)v$ is independent of $v$. The cocycle equation gives

$$
h\sigma h^{-1}\in N,\qquad z(h\sigma h^{-1})=w.
$$

The reductions of $v,w$ lie in $H_j$ at **every** level $j$. Write $\delta=\det(v,w)\ne0$ and $s=v_2(\delta)$. For any $x\in T$,

$$
\delta x=\det(x,w)v+\det(v,x)w.
$$

Reducing this identity gives $\delta V_j\subseteq H_j$, since an additive subgroup of $V_j$ is closed under scalars in $\mathbb Z/2^j\mathbb Z$. Removing the unit factor of $\delta$ yields $2^s V_j\subseteq H_j$. Consequently $I_j\le 2^{2s}$, also when $j<s$. This proves the division estimate by §1. See [TranslationBounds.lean](PrimeTwists/TranslationBounds.lean).

The statement `DivisionInput` in [SeedDetection.lean](PrimeTwists/SeedDetection.lean) includes the hypothesis $\operatorname{End}_{\mathbb Q}(E)=\mathbb Z$ from the cited theorem. [TateEnd.lean](PrimeTwists/TateEnd.lean) verifies it by the faithful action on invariant differentials in characteristic zero and the integrality of endomorphisms. The proof of `Tate.division` above works without that hypothesis, so `divisionInput` follows immediately.

## 5. An affine action with no fixed point

Let $\chi:G\to\{\pm1\}$ be the character of $K_0$. In fact the argument works for any continuous sign character with $\chi(c)=-1$. Set $m=2^u$. In the coordinates $x\mapsto mR_j+x$ on the fibre of multiplication by $2^j$ above $mR$, the action is

$$
A_j(g)x=\rho_j(g)x+m z_j(g). \tag{7}
$$

A nonzero row of $I+C$ is fixed by right multiplication by $C$. Such a row exists because $C=-I$ would give $\det C=1$. Divide the row by a nonzero entry of smallest valuation to obtain an integral row $L$ with $LC=L$ and $L_i=1$ for some $i$. The relation $z(c)+Cz(c)=0$ implies $2Lz(c)=0$, hence $Lz(c)=0$ in $\mathbb Z_2$. This cancellation takes place before reduction.

Take $B_{\ast}$ bounding the $I_j$ and choose $j$ with $2^j>2mB_{\ast}$. The quotient $V_j/H_j$ has order $I_j$, so $I_j e_i\in H_j$ for the $i$-th coordinate vector $e_i$. Choose $\tau\in\ker\rho_j$ realizing this translation. Put $\sigma=\tau^2$. Then

$$
\chi(\sigma)=1,\qquad \rho_j(\sigma)=I,\qquad z_j(\sigma)=2I_j e_i.
$$

Squaring removes the quadratic sign even if $K_0$ intersects the torsion field. Now $g=c\sigma$ has $\chi(g)=-1$, $\rho_j(g)=C\bmod 2^j$ and $Lz_j(g)=2I_j\bmod 2^j$. A fixed point of (7) would give $2mI_j\equiv0\pmod{2^j}$ on applying $L$. This contradicts $0<2mI_j<2^j$. Equivalently,

$$
m z_j(g)\notin(\rho_j(g)-I)V_j.
$$

The map $g\mapsto(\chi(g),A_j(g))$ is a continuous homomorphism to the finite group $\{\pm1\}\times\operatorname{Sym}(V_j)$. Its kernel is open and normal. In the finite Galois extension cut out by this kernel, take the conjugacy class of the image of $g$. Both the character value and absence of fixed points persist under conjugacy. The finite-level calculations are in `Action.find_element` and `Action.detector` in [Kummer.lean](PrimeTwists/Kummer.lean).

## 6. Specialization and the order of the reduction

Discard the prime two, the bad primes and the finitely many primes needed for the chosen equation to have integral coefficients and unit discriminant. For an unramified prime $\ell$ of the chosen class, take an arithmetic Frobenius lift $\varphi$ at a place above $\ell$. The extension contains $K_0$ because the kernel of the finite action lies in $\ker\chi$. Thus $\chi(\varphi)=-1$ implies inertness in $K_0$. Write $F$ for the $\ell$-power map on geometric points of the special fibre. Reduction is a group homomorphism and satisfies $\overline{\varphi Q}=F(\overline Q)$.

Here is how one can arrange compatibility with a preselected absolute Frobenius, as in [Frobenius.lean](PrimeTwists/Frobenius.lean) and [TateReductionPlace.lean](PrimeTwists/TateReductionPlace.lean). In each finite Galois layer the condition of being a lift of residue Frobenius at some place over $\ell$ defines a nonempty closed set of absolute automorphisms. The conditions are compatible under restriction, so compactness gives a common $\varphi$. To recover a place, choose a witnessing place in each layer and an ultrafilter on the layers containing every final segment under inclusion. Declare an algebraic number integral if it lies in the chosen local ring for a set of layers in the ultrafilter. This gives a subring containing either $x$ or $x^{-1}$ for each $x\ne0$, hence a valuation ring. An element in the maximal ideals on such a set of layers stays in the maximal ideal, since its inverse cannot be integral. In particular $\ell$ lies in the maximal ideal and $\varphi x-x^\ell$ does too for every integral $x$. The finite-layer congruence extends from algebraic integers to local integers by clearing a denominator that is a unit.

At this place reduction identifies the geometric $2^j$-torsion groups. To see injectivity, use a multiplicative valuation. A nonidentity point in the kernel has $|x|>1$, and the integral Weierstrass equation forces $|y|>|x|$ since otherwise $x^3$ strictly dominates all other terms. An affine point killed by two satisfies $2y+a_1x+a_3=0$, impossible since $|2|=1$. A nonzero kernel point of two-power order would have a nonzero multiple of order two. For surjectivity, both torsion groups have order $2^{2j}$ by the prime-to-characteristic torsion theorem. The residue field of the algebraic closure is algebraically closed, as one sees by lifting a monic polynomial and reducing a root, which is necessarily integral. See [TateIntegral.lean](PrimeTwists/TateIntegral.lean), [TateReductionBasic.lean](PrimeTwists/TateReductionBasic.lean), [TateReduction.lean](PrimeTwists/TateReduction.lean) and [Fibre.lean](PrimeTwists/Fibre.lean).

If a point $Q\in E(\mathbb F_\ell)$ satisfied $2^j Q=m\overline R$, then $Q-m\overline{R_j}$ would be the reduction of a unique $x\in V_j$. Applying $F$ to $Q=m\overline{R_j}+\overline x$ would give $A_j(\varphi)x=x$, a contradiction. But if $v_2(\operatorname{ord}(\overline R))\le u$, then $m\overline R$ has odd order, and multiplication by $2^j$ is invertible on the cyclic group it generates. This proves the required divisibility.

By the Chebotarev density theorem the selected class has relative natural density $|\mathcal C|/|\mathcal G|>0$, where $\mathcal C$ is its conjugacy class in the finite Galois group $\mathcal G$. Finite exclusions leave the limit unchanged. This concerns the witnessing class of primes. The argument requires no density formula for all primes satisfying the order condition. See [Chebotarev.lean](PrimeTwists/Chebotarev.lean), [Class.lean](PrimeTwists/Class.lean) and [ClassDensity.lean](PrimeTwists/ClassDensity.lean).

## 7. Return to the genus point

The application in `genus_detection` of [Division.lean](PrimeTwists/Division.lean) starts from $B/\mathbb Q$, nonzero integers $D,d$ with $Dd<0$, and a point $Y\in B(\overline{\mathbb Q})$ of infinite order satisfying

$$
gY=\chi_d(g)Y\quad\text{whenever}\quad\chi_D(g)=\chi_d(g). \tag{8}
$$

Here $\chi_a$ is the sign of the action on $\sqrt a$. The character $\chi=\chi_D\chi_d$ cuts out $K_0=\mathbb Q(\sqrt{Dd})$ and $\chi(c)=-1$. On $\ker\chi$ the two characters coincide. For $h\in\ker\chi$, (8) gives $h(cY)=\chi_d(h)cY$ by applying it to $c^{-1}hc$. On the other coset, $c$ itself fixes $Y+cY$ and negates $Y-cY$. Thus the sum transforms by whichever of $\chi_D,\chi_d$ is positive on $c$, and the difference by the other character. At least one of the two points has infinite order, since their sum is $2Y$.

Call that point $Z$, with character $\chi_a$ for $a=D$ or $a=d$. If $B$ has short coefficients $A,B_0$, the twist $B^{(a)}$ has coefficients $a^2A,a^3B_0$. With $s=\sqrt a$ the isomorphism to $B$ sends $(x,y)$ to $(x/s^2,y/s^3)$. Conjugating the isomorphism introduces exactly the sign $\chi_a$, so the inverse image of $Z$ is a rational point $R$ of infinite order on this twist. See [Quadratic.lean](PrimeTwists/Quadratic.lean) and [TwistDescent.lean](PrimeTwists/TwistDescent.lean).

Apply inert reduction to this $R$ and $K_0$, excluding also primes dividing $2Dd$ and any further bad primes of the two models. At a common place over a witnessing prime $\ell$, the twisting isomorphism preserves orders after reduction because $s$ is a unit. Since $\chi(\varphi)=\chi(c)=-1$, the element $\varphi^{-1}c$ lies in $\ker\chi$. By (8),

$$
\overline{cY}=\pm F(\overline Y),\qquad
F^2(\overline Y)=\overline Y.
$$

For the first equality use $cY=\varphi((\varphi^{-1}c)Y)$. The second equality uses (8) on $\varphi^2$, for which both signs are positive. In particular $\overline Y\in B(\mathbb F_{\ell^2})$. Its order annihilates both $\overline Y$ and $F(\overline Y)$, hence also $\overline Z$. We obtain

$$
2^{u+1}\mid\operatorname{ord}(\overline R)
=\operatorname{ord}(\overline Z)
\mid\operatorname{ord}(\overline Y).
$$

This uses one nontorsion combination, with either sign allowed. See [TwistReduction.lean](PrimeTwists/TwistReduction.lean) and [SeedDetection.lean](PrimeTwists/SeedDetection.lean).

For the class sum in [ClassPoint.lean](PrimeTwists/ClassPoint.lean), (8) comes from the translation law on class points by reindexing the character sum as in [GenusAction.lean](PrimeTwists/GenusAction.lean). The infinite-order hypothesis belongs to the separate height argument. In [TransferAt.lean](PrimeTwists/TransferAt.lean) one first fixes an odd good prime $q$ and puts

$$
\tau=v_2\bigl(\#B(\mathbb F_{q^2})\bigr),\qquad
k=1+\#\{p:p\mid N_B\},\qquad u=\tau+k+1,
$$

where $N_B$ is the conductor of $B$ and $p$ runs over primes. The same Frobenius-square identity puts the reduction of any such genus point at $q$ in $B(\mathbb F_{q^2})$. Injectivity on two-power torsion therefore bounds the two-primary part of a torsion point's order by $2^\tau$. At the chosen inert prime the infinite-order seed satisfies

$$
v_2\bigl(\operatorname{ord}(\overline Y)\bigr)>\tau+k+1.
$$

This is the strict inequality used for the subsequent projection and orientation sums in [Projected.lean](PrimeTwists/Projected.lean).
