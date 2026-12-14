# Galois representations of weight-two forms

The [`Deligne` condition](PrimeTwists/Deligne.lean) applies to **all** normalized weight-two newforms of trivial or nontrivial nebentypus. The modular forms obtained after the theta multiplication in §6 of the paper can involve levels and characters other than those of the original elliptic curve. An input only about Tate modules of elliptic curves over the rationals would leave these summands untreated.

## The assertion used by the transfer theorem

For a normalized newform $g$ of level $M$ and character $\chi$, write $a_p$ for its Fourier coefficient at $p$. Fix a field embedding $\iota$ from $\mathbb C$ to $\mathbb C_2$, the completion of an algebraic closure of $\mathbb Q_2$. The assertion gives a continuous representation

$$
\rho_g:\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)
\longrightarrow\operatorname{GL}_2(\mathbb C_2)
$$

with the following characteristic polynomial for every prime $p\nmid 2M$ and every arithmetic Frobenius lift $\sigma$ at $p$.

$$
\det(XI-\rho_g(\sigma))=X^2-\iota(a_p)X+p\,\iota(\chi(p)).
$$

See [Deligne–Serre, Theorem 6.1 and (6.1.1), p. 520](https://www.numdam.org/item/10.24033/asens.1277.pdf#page=15) and the [Frobenius convention on p. 513](https://www.numdam.org/item/10.24033/asens.1277.pdf#page=8). Restrict $\iota$ to the number field of the coefficients and character values, take its induced place above $2$ and embed the completion in $\mathbb C_2$. At weight two the power of $p$ in the determinant is one. Unramifiedness makes the polynomial independent of the choice of lift. The formal statement asks only for these polynomials and continuity of the representation.

## Passing to the two-adic representation

The larger build proves this assertion. Its source for the [weight-two representation theorem](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_CuspForm_IsEigenformWith_exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt.lean#L32-L55) is the Anthropic formalization of Fermat's Last Theorem. We port its [import closure](Representation/PORTING.md) and use that theorem directly. The following steps explain why a result in terms of complete discrete valuation rings applies here. [Verified.lean](Proof/Verified.lean) checks the exact type used at the point of import.

* **Form and level.** [GammaEigen](Proof/GammaEigen.lean) passes from a normalized newform to the eigenform condition on $\Gamma_1(M)$. It checks the diamond character and the Hecke operators, including the eigenvector condition at primes dividing $M$.
* **Integral coefficients.** First suppose $\iota$ is an isomorphism of fields. The Fourier coefficients and character values lie in a common number field and are integral at 2. [Coeff](Proof/Coeff.lean) puts their images in the ring of integers of one finite extension of $\mathbb Q_2$ inside $\mathbb C_2$. Send that ring back to $\mathbb C$ by $\iota^{-1}$. [Specialize](Proof/Specialize.lean) takes $\lambda=2$ and the exceptional set $\{2\}$ in the imported theorem. It obtains a rank-two representation over a finite extension of the discrete valuation ring.
* **Continuity and Frobenius.** Extend the embedding to the larger coefficient ring. [AdicRealization](Proof/AdicRealization.lean) chooses coordinates and proves continuity on matrix entries. [ValuationFrobenius](Proof/ValuationFrobenius.lean) converts arithmetic Frobenius on finite Galois layers into a single valuation-ring witness. The primes on the layers need not have been chosen compatibly. A cofinal ultrafilter preserves the congruences $\sigma(x)\equiv x^p$ modulo the maximal ideal. This covers every lift used in the transfer theorem.
* **An arbitrary embedding.** [Extending](Proof/Extending.lean) supplies a field isomorphism agreeing with a given $\iota$ on the algebraic numbers. Both sides of the characteristic polynomial use only that restriction. The two-adic absolute values of general complex coefficients of a modular form need not come from any number field. The subsequent trace argument keeps the original $\iota$ on those coefficients.

## Specifying the place

For a number field $K$ with complex embedding $\kappa$ and a prime $v$ over 2, [PlaceExtension](Proof/PlaceExtension.lean) realizes $v$ by a choice of $\iota$ on $\mathbb C$. It proves the equivalence of the comparisons on **all** $x,y\in K$

$
 \lVert\iota(\kappa x)\rVert\le\lVert\iota(\kappa y)\rVert
 \quad\Longleftrightarrow\quad |x|_v\le |y|_v.
$

Here the right side denotes the multiplicative valuation used by Lean. A maximum of this valuation on nonzero coefficients is a minimum of the additive order in the paper. The theorem `prime_transfer_at_place` allows the values at the prescribed indices alone to be given in $K$. The larger theorem `exact_prime_transfer` works with any embedding and does not assume algebraicity or a discrete value group for the coefficients to be transferred.

## Integral matrices in the transfer argument

[The coefficient field](PrimeTwists/ComplexAdic.lean) is chosen using the fact that the two algebraically closed fields have characteristic zero and the same uncountable cardinality. No continuity of $\iota$ is required. The Galois representation, in contrast, has its usual two-adic continuity.

One may choose an integral model despite the nondiscrete valuation on $\mathbb C_2$. For a continuous representation of a compact group, take columns among translates of the standard basis vectors so as to maximize the absolute value of their determinant. A maximum exists by compactness and is at least one by the identity element. Denote this basis matrix by $P$. Replacing its $i$-th column by the translate of its $j$-th column under $g$ multiplies the determinant by the $(i,j)$ entry of $P^{-1}\rho(g)P$. The replacement is an admissible choice, so the entry has absolute value at most one. This also applies to $g^{-1}$.

[`ComplexAdic.integral_model` and `Deligne.attached`](PrimeTwists/Deligne.lean) perform this argument and preserve continuity and characteristic polynomials under conjugation. [Simultaneous Frobenius lifts](PrimeTwists/Frobenius.lean) specify the elements used in the proof, and the normalized Fourier coefficient is their required trace. The input leaves the split Eisenstein representations to be built [directly from characters](PrimeTwists/EisensteinRep.lean).

The change of basis and the subsequent passage to a finite quotient use no assumption that the Galois image is open.
