# Period theory and marked points

The Tau Ceti contributors wrote the upstream material identified below in the [TauCeti project](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/README.md). They are copyright 2026 The Tau Ceti contributors and distributed under the [Apache License, Version 2.0](TAUCETI-LICENSE). The complete applicable license is included here. We retain their copyright and authorship headers and mark the changes in each file.

The [uniformization](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Elliptic/Uniformization.lean), [addition theorem](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Elliptic/AdditionTheorem.lean) and [torsion](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Elliptic/Torsion.lean) sources come from the same revision as the pinned package. The integrated proof imports both this period theory and the weight-two representation proof. To avoid two declaration-name collisions we changed `weierstrassCurve` to `ellipticLatticeModel` and `equation_weierstrassP` to `latticeEquation_weierstrassP` throughout these files. We also changed imports of the adapted files to the local module names. The mathematical proofs in those three files are unchanged. Two further modules contain adapted portions. [HMarked.lean](HMarked.lean) adapts the argument from [Gamma1/Moduli](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Elliptic/Gamma1/Moduli.lean) to the renamed model and a degree-one isogeny. [SCLReal.lean](SCLReal.lean) adapts the lattice recovery argument of [LatticeClassification](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/Elliptic/LatticeClassification.lean) for real uniformization with that model.

## Source hashes

For each file the first SHA-256 value identifies the upstream source and the second identifies the full local file, including our additions where applicable.

[TCUniformization.lean](TCUniformization.lean)

```text
f561b9e67580d66c5be5080cc091fd93a619d98ded46a33df71d00dbd1fadc13
73d98891de09d93cc7efc1dab83f7b3f3fec0ba8b642ff808dee941d51697908
```

[TCAdditionTheorem.lean](TCAdditionTheorem.lean)

```text
cefe3af48772b70895bdf9791a477e4703fc9e53cd4e13585abdc1c959af7d5d
880435562b4660a239768744f350b43b826a5ec9fa73999dd8ddebd0653734fa
```

[TCTorsion.lean](TCTorsion.lean)

```text
e5a51228ad1907e5deaf10452a534b32628c1684730c58b051d90b2c75ff9105
ee7b5a439342299f29f02d21c0fc9cf1dcfc3a432b115bb8593dfa39b569dae2
```

[HMarked.lean](HMarked.lean)

```text
0ba8bdbabb04642893435781a79af25edd296ca2ac6b9d6c6beec2f1680f63b5
eab13522e7e818a70c7793fe21b6b3d54589b4c49dc56c4ece5801c0dad9b17a
```

[SCLReal.lean](SCLReal.lean)

```text
6e0d835b8acb7ef1cac4ccb6ed8aa52d869777fd3a59c9faeb0137baac8f623f
bade4b9451765edc9606cd141f9c48e5d165ede02708c176b37c6d3646fa1b0e
```
