# Third-party credits

The [repository license](LICENSE) applies only to original material that Justin Sublette can license on those terms. Incorporated upstream work keeps its own terms. References in upstream file headers to the Apache license refer to [Apache 2.0](LICENSE-APACHE-2.0), also included with each source collection below.

## The average size of the 2-Selmer group of elliptic curves with two marked points

The original work is credited to Justin Sublette with ChatGPT Astra 6.3 in the Apeiros framework.

The Lean 4 project in `two-marked-selmer/lean/` includes no vendored third-party Lean trees. Its [Lake manifest](two-marked-selmer/lean/lake-manifest.json) pins separately obtained packages—including [Mathlib](https://github.com/leanprover-community/mathlib4) (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Apache 2.0) and [TauCeti](https://github.com/TauCetiProject/TauCeti) (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, Apache 2.0). Independent kernel replay uses [Nanoda](https://github.com/ammkrn/nanoda_lib) (`0.4.17`). Each separately obtained package retains its own license and notices. See [two-marked-selmer/DEPENDENCIES.md](two-marked-selmer/DEPENDENCIES.md).

## Prime quadratic twists

The original work is credited to Justin Sublette with ChatGPT Astra 6.3 in the Apeiros framework. The manuscript and companion identify the mathematical sources and the model's role in the work.

The following material is included in the Lean project under its upstream Apache 2.0 terms.

* **Fermat’s Last Theorem in Lean 4**, copyright 2026 Anthropic, PBC. The [source and porting record](prime-quadratic-twists/lean/Representation/PORTING.md) identifies the commit, import closure, modifications and original hashes. See the upstream [license](prime-quadratic-twists/lean/Representation/LICENSE), [notice](prime-quadratic-twists/lean/Representation/NOTICE) and [file-level attribution](prime-quadratic-twists/lean/Representation/ATTRIBUTION.md).
* **TauCeti**. The [adaptation record](prime-quadratic-twists/lean/Proof/TAUCETI.md) identifies the sources used for the complex period theory and the changes to the original files. See the [upstream license](prime-quadratic-twists/lean/Proof/TAUCETI-LICENSE).

The [Lake manifest](prime-quadratic-twists/lean/lake-manifest.json) pins separately obtained packages, including Mathlib and TauCeti. Their own licenses apply. The [dependency guide](prime-quadratic-twists/DEPENDENCIES.md) explains the mathematical and software dependencies of the proof.
