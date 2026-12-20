# Mathematical sources and software dependencies

Justin Sublette directed the research and provided the computational environment. ChatGPT Astra 6.3, working within the Apeiros framework, developed the arguments, performed internal adversarial checks and prepared the manuscript and formalization. See [the contribution statement](manuscript/prime-twists.tex#L1454-L1455) and [citation metadata](CITATION.cff). The work is a proposed proof for independent review. We make no claim of priority.

## The two inputs to the general Lean result

[Verification](VERIFICATION.md) gives the exact Lean types. [Chapter A](lean/Analytic.md) explains the comparison with the literature.

- **Elliptic modularity.** The starting point is [Breuil, Conrad, Diamond and Taylor, Theorem A](https://math.stanford.edu/~conrad/papers/tswfinal.pdf#page=1). The [exact level and coefficient discussion](lean/Analytic.md#modularity-at-the-exact-level) explains the use of Tate's algorithm, the Ogg–Saito conductor formula and the comparisons of local factors in Darmon–Diamond–Taylor and Carayol.
- **Genus-character Gross–Zagier.** A based modular parametrization must give the derivative criterion for all the stated choices of CM data. Compare [Gross and Zagier](https://wstein.org/papers/bib/Gross-Zagier_Heegner_points_and_derivatives_of_Lseries.pdf), [Cai, Shu and Tian, Theorem 1.1](https://msp.org/ant/2014/8-10/ant-v8-n10-p05-p.pdf#page=4) and the [local normalization used here](lean/Analytic.md#local-factors-and-the-external-height-theorem).

The short proof also invokes [Bump, Friedberg and Hoffstein](https://wstein.org/papers/bib/bump-friedberg-hoffstein-nonvanishing.pdf#page=3) for starting twists, [Lombardo and Tronto](https://arxiv.org/pdf/1909.05376v1#page=2) for a Kummer bound and the [Gross–Zagier–Kolyvagin theorem](https://web.math.princeton.edu/~shouwu/publications/elc.pdf#page=18) for ranks and finiteness. The companion develops the longer Lean arguments for [split twists](lean/Moment.md), [division points](lean/Division.md), [descent](lean/Descent.md) and [finiteness](lean/Selmer.md).

## Related mathematics

This is a guide to selected sources. The [paper's bibliography](manuscript/prime-twists.tex#L1460-L1693) and the [companion chapters](lean/README.md#how-the-proof-is-organized) give the full references and indicate how the arguments use them.

| Subject | Work to compare |
|---|---|
| Formulation | [Kriz and Li, Conjecture 1.1](https://arxiv.org/pdf/1710.00294v2#page=1) gives the signed version attributed to Silverman. [The introduction](manuscript/prime-twists.tex#L84-L104) discusses the different formulations in Ono and Ono–Skinner. |
| Heegner points and ternary forms | [Cornut and Jetchev, Corollary 4.1 and Remark 6](https://webusers.imj-prg.fr/~christophe.cornut/papers/liftings.pdf#page=15) on lifting and orientations, and [Jetchev and Kane, §§1.3 and 4.1](https://wstein.org/misc/sagedays18_papers/jetchev-kane-equidistribution_of_heegner_points_and_ternary_quadratic_forms.pdf) on ternary forms. |
| Theta multiplication and prime coefficients | [Ono and Skinner](https://wstein.org/people/ono/ono-skinner.pdf), [Bellaïche, Theorem I and §10.3](https://arxiv.org/pdf/1505.01216v2), and [Bellaïche, Green and Soundararajan, §2.3](https://arxiv.org/pdf/1704.07440v1). |
| Genus sums, weighted theta series and trace identities | OpenAI's October 2026 preprints on [Goldfeld's analytic density conjecture, §§4–5](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/paper.pdf) and [the pointwise 2-converse, §7](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-pointwise-2-converse-for-elliptic-curves-with-rational-two-torsion-October-7-2026/paper.pdf), and [Burungale and Tian, §7.4.3 and Proposition 10.9](https://arxiv.org/pdf/2611.11566v2#page=74). The paper draws on related methods and assumes no recent density or converse theorem. |
| Worked examples | The [level-32 discussion](manuscript/prime-twists.tex#L680-L718) credits Tian and draws on Tian–Yuan–Zhang. The [descent](manuscript/prime-twists.tex#L963-L969) credits Genocchi, Lagrange and prior Lean work by yachi and MoistGavin. The [level-11 comparison](manuscript/prime-twists.tex#L1417-L1438) identifies related results of Adachi and Zhai. |

## Lean and imported proofs

The [toolchain](lean/lean-toolchain) is Lean 4.36.0. The [Lake manifest](lean/lake-manifest.json) pins ten packages, including [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). Keep these revisions for reproduction. Lake obtains the packages from their public repositories or matching local checkouts.

**Weight-two Galois representations.** The project includes the 3,237 Lean files needed to import [the weight-two theorem from Anthropic's formalization of Fermat's Last Theorem](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_CuspForm_IsEigenformWith_exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt.lean). The [application](lean/Proof/Verified.lean#L34-L39) uses that theorem for the transfer to primes. See the [porting notes](lean/Representation/PORTING.md), [modified files](lean/Representation/MODIFIED.txt) and [upstream source hashes](lean/Representation/UPSTREAM.sha256). Copyright 2026 Anthropic, PBC. The original [license](lean/Representation/LICENSE), [notice](lean/Representation/NOTICE) and [attributions](lean/Representation/ATTRIBUTION.md) identify the contributors and earlier projects, including the FLT project, flt-regular and mathlib.

**Period theory and marked points.** The project also includes adapted TauCeti sources for uniformization, addition, torsion, marked points and recovery of a lattice. Copyright 2026 The Tau Ceti contributors. The [source and change record](lean/Proof/TAUCETI.md) gives upstream and local hashes and links to the original files. The [Apache 2.0 license](lean/Proof/TAUCETI-LICENSE) is included.

## Other tools and licenses

The examples and export inventory use Python 3.10 or later with its standard library. The papers use Tectonic for typesetting. The [checking guide](lean/Checks.md) describes the independent Nanoda check.

[Version 3](https://github.com/Vector-Mosaic/mathematical-proofs/blob/9972157a2a021050adacbc800baaa83048adafe6/LICENSE) retains [Apache 2.0](../LICENSE-APACHE-2.0) for original code and [CC BY 4.0](../LICENSE-CC-BY-4.0) for original writing. See [MITNC-1.0](../LICENSE) for subsequent original work and the [licensing guide](../README.md#licensing) for its scope. Third-party material retains the licenses and notices above.
