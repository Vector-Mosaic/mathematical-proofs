# Dependencies and mathematical scope · Two-marked 2-Selmer mean (v1)

## Software and formal library dependencies

The Lean 4 project in `lean/` (`TwoMarkedSieve`, 733 modules) uses **only** permissively licensed, separately pinned upstream packages declared in [lean/lake-manifest.json](lean/lake-manifest.json):

| Package | Pinned revision | License | Role |
| --- | --- | --- | --- |
| Lean 4 | `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) | Apache 2.0 | Compiler and default kernel |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Apache 2.0 | Algebraic geometry, elliptic curves, Galois cohomology, measure theory, analysis |
| TauCeti | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` | Apache 2.0 | Continuous Galois cohomology, Kummer maps, and local elliptic-curve bridge |
| Nanoda (external replay) | `0.4.17` | MIT / Apache 2.0 | Independent Rust kernel verification |

The Lean project contains **zero** files from Alpöge–Anonymous–Claude Project 11 or any other unlicensed upstream archive, and **zero** unproven axioms beyond Lean's standard core axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Relationship between the manuscripts and the Lean proof

This release provides two written expositions of the proof alongside the unconditional Lean formalization:

1. **Detailed proof + geometric supplement (`two-marked.pdf`, `geometric-supplement.pdf`, `referee.pdf`, and `flags-companion.pdf`):**
   - Uses a four-scale weighted prime-square sieve controlling actual Selmer classes on labels where $p^2 \mid \Delta(A)$ for large primes $p$: integral $2\times 2\times 2\times 2$ hypercubes, determinant bidegree projections with a spherical-cap partner bound, distinguished slices, and cubic fields via classical 2-torsion class-group estimates.
   - Completely independent of Alpöge–Anonymous–Claude Project 11 and Oller's sieve.
   - Directly corresponds to the strategy formalized unconditionally in `lean/` (see Appendix C of the detailed proof and `flags-companion.pdf` for exact correspondence notes).

2. **Short proof exposition (`mean-short.pdf`, 10 pp.):**
   - Presents an alternative condensed narrative citing Oller's sieve on equations ([arXiv:2306.05961](https://arxiv.org/abs/2306.05961)), Laga's local geometry and volumes ([arXiv:2204.02048](https://arxiv.org/abs/2204.02048)), and a field-counting bound from Alpöge–Anonymous–Claude ([Project 11](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html)) in §3—and explicitly shows on page 10 how replacing Lemma 3.1 with the geometric supplement removes both external dependencies.
   - The eight standalone modules in `shortcuts/` formalize individual algebraic and lattice lemmas from this shorter exposition without altering the self-contained 733-module `lean/` proof.

## Closest prior mathematical work

- **Bhargava and Ho** (*Coregular spaces and genus one curves*, Camb. J. Math. 2016; *On average sizes of Selmer groups and ranks in families of elliptic curves having marked points*, [arXiv:2207.03309v2](https://arxiv.org/abs/2207.03309v2)): introduced the two-marked family $F_2$, its $2\times 2\times 2\times 2$ orbit parametrization, the upper bound $\limsup \le 12$ (Theorem 1.1(g)), and identified the missing uniformity/tail estimate for equality (after Proposition 8.5).
- **Laga** (*Graded Lie algebras, compactified Jacobians and arithmetic statistics*, [arXiv:2204.02048v2](https://arxiv.org/abs/2204.02048v2)): established type-$D_4$ upper bounds and equality conditional on Conjecture 8.19.
- **Helfgott and Venkatesh** ([arXiv:math/0405180](https://arxiv.org/abs/math/0405180)) & **Bhargava, Shankar, Taniguchi, Thorne, Tsimerman, and Zhao** ([arXiv:1701.02458](https://arxiv.org/abs/1701.02458)): spherical-code packing and pointwise cubic class-group 2-torsion bounds used in the geometric tail estimates.
- **Thorne** (*Doc. Math.* 2015): established the exact mean 12 over $\mathbb{F}_q(X)$ for a specified function-field subfamily.

## Scope limits

This release settles the limiting average of $\#\operatorname{Sel}_2(E_A/\mathbb{Q})$ over ordered integral labels in Bhargava–Ho's family $F_2$ (Theorem 1.1(g)). It does not assert a convergence rate, determine individual ranks or positive proportions of rank-2 curves, or formally prove the other Bhargava–Ho upper-bound cases (1.1(c), 1.1(f)) or Laga's Conjecture 8.19 in full generality.

## Licensing

Original code, manuscripts, documentation and computational scripts in this release are offered under the repository's [MITNC-1.0](../LICENSE) license. See the [repository licensing guide](../README.md#licensing) for scope. Separately obtained upstream Lean packages (`Mathlib`, `TauCeti`) and `Nanoda` retain their own licenses and notices.
