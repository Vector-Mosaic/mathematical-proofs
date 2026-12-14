# Source of the weight-two representation theorem

This directory contains the 3,237 Lean files in the import closure of the [weight-two theorem](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_CuspForm_IsEigenformWith_exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt.lean) from [Fermat’s Last Theorem in Lean 4](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2), commit `6e837e75355538c7f80bab5b956861e86c4eacc2`. The original work is copyright 2026 Anthropic, PBC. The [license](LICENSE), [notice](NOTICE) and [attribution record](ATTRIBUTION.md) are reproduced intact. References in those upstream documents describe the original repository, of which only a subset is included here. No claim of authorship of that theorem or of the underlying infrastructure is made here.

## Scope of the port

The original tree targeted Lean 4.33.1. This project needs Lean 4.36.0 and mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. 412 files have been modified and are marked in their headers. The [list of modified paths](MODIFIED.txt) is relative to this directory. The [original source hashes](UPSTREAM.sha256) are relative to the upstream root at the cited commit. Run `sha256sum -c` on that file from a checkout of the upstream revision to verify the original inputs. Use the enclosing project's `SHA256SUMS` to check the distributed files.

Changes include renamed and reorganized library interfaces, coercions, typeclass inference, rewritten proofs where tactic behavior changed, and factorizations that keep elaboration tractable. In `P2M/Util.lean` the temporary change to a scope flag is marked unlogged for Lean’s environment extension API. The ordinary activation operation still records the entries. Some elliptic-curve identifiers carry the suffix `ForFLT` to distinguish this library’s definitions and proofs from similarly named declarations in TauCeti. An instance in `Def_WeierstrassCurve_EDSEngine.lean` retains its previous name explicitly so that references still resolve. The dependent files retain their original internal imports. The enclosing Lake configuration supplies the representation library’s elaboration options.

## Use in this project

The root import appears in `Proof/Verified.lean`. Its first theorem assigns the imported result to the precise type needed by `Proof/Specialize.lean`. The surrounding proofs pass from an eigenform on Γ₁ to the required representation, use arithmetic Frobenius, and allow the choice of an embedding at 2. This is the only result the transfer argument takes from this library. It does not use Fermat’s Last Theorem as a premise.

The project separates this source from `PrimeTwists/` so that the latter can be inspected and built on its own. In that smaller build the weight-two theorem is still an explicit parameter. For the complete statements inspect `PrimeTwists.Verified` and their axiom reports.
