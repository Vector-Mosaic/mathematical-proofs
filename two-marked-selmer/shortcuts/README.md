# Lean proofs for the shorter arguments

These eight files accompany the new articles. They build separately from the [archived proof of the mean](../formal/two-marked/lean/Solution.lean). Their only local input from it is [Statement.lean](../formal/two-marked/lean/Statement.lean), which imports Mathlib and defines the family and Selmer quotient. No theorem about the average is imported.

## The short proof

1. [D4Coordinates.lean](D4Coordinates.lean) proves the coordinate equivalence on the specified affine open sets, the inverse on the label space, the weighted scaling, the first-order increment with determinant −192 and the polynomial discriminant identity with factor 256. See `D4Coordinates.openEquiv`, `parameters`, `jacobian_det` and `discriminant`. Extending the map to smooth projective models is a separate step of §2.
2. [Tangent.lean](Tangent.lean) proves the test in §3.1 for the actual affine point group. In any characteristic, if an affine point with abscissa r is a double and a point fixed by negation has abscissa s, then r − s is a square. See `Tangent.square_of_double` and its application to this family in `Tangent.mark_not_double`. The identity `Tangent.delta` factors the discriminant. `labels_card` counts exactly (q − 1)³/2 selected labels in a finite field of order q and characteristic above three. `labels_valid` proves smoothness and the obstruction for every selected label.
3. [PrimeTests.lean](PrimeTests.lean) proves the Chinese remainder count in arbitrary dimension (`simultaneous`), identifies the proportion from `Tangent.labels` (`tangent_share`), and proves the product of miss rates tends to zero for the label test (`labels`) and for any uniform positive multiple of its incidence (`vectors`). The use of these limits in §§3–4 needs equidistribution in a fixed residue box and a geometric estimate on the size of a finite-field orbit.
4. [OrbitLists.lean](OrbitLists.lean) implements the list used in Lemma 3.1. The fixed field of the closed subgroup fixing one lift may be nonnormal. The list is indexed by **embeddings** into an algebraic closure. `OneLift.Differences.count` gives the factorial bound. `OneLift.Lift.field_eq_adjoin` identifies the field from equivariant coordinates. `descend` shows that equal differences give a transformation fixed by Galois. `four` bounds an orbit family with stabilizer of size four by six times the size of any finite set covering its fields.
5. [SelmerLists.lean](SelmerLists.lean) applies the argument to the actual quotient in the archived statement. `SelmerLists.same_curve` identifies the two curve definitions. `at_most_four` bounds the geometric two-torsion by the roots of the cubic and the origin. `degree` bounds the degree attached to a chosen representative. For any finite set of embedded fields, `over_fields` bounds the number of classes whose chosen fields belong to that set. `bound` gives the full-group inequality under a covering hypothesis.

The covering in this last inequality is substantive. The unramified models, the external estimate for the number of fields, the identification and local masses of the orbits, and their use together in the new short proof are written arguments.

## The geometric supplement

6. [SegreLift.lean](SegreLift.lean) proves the Taylor, shift and bilinear identities in Section C. See `SegreLift.Form.unique_shift`, `SegreLift.projected_iff` and `SegreLift.loss_bound`. The lattice equivalence works for a positive odd modulus. For the paired-product estimate, `loss_bound` gives the exact simplified form and proves that the cube of the loss is at most the tenth power of the incidence scale.
7. [TranslatedBall.lean](TranslatedBall.lean) gives the translation and dimension increase for the packing argument of Section D. See `TranslatedBall.radius`, `retained` and `partners`. The inputs include the separation inequalities. The arithmetic derivation of those inequalities and the asymptotic packing estimate are outside this file.
8. [SliceWidths.lean](SliceWidths.lean) proves the estimate for the eight widths in Section E. In `SliceWidths.slice_bound`, `A` denotes the threshold K and `l` denotes the common scale λ. Each `pair` has already been divided by λ². The four pairs give the full bound before the sum over dyadic scales.

## Reproduction

Use a fresh extraction, Git and Lean’s toolchain manager. Starting here, use the pinned Lean 4.36.0 and [Mathlib revision](../formal/two-marked/lean/lakefile.toml) of the original project.

```sh
cd ../formal/two-marked/lean
lake exe cache get
lake env sh ../../../shortcuts/check.sh
```

The [script](check.sh) compiles a temporary copy of the statement and all eight files with warnings treated as errors, then removes the temporary build. The seven initial modules, including the statement, are independent. The prime tests and the Selmer application use their outputs. In an already configured environment with the pinned Mathlib on Lean’s search path, `sh check.sh` from this folder suffices.

The [Lean transcript](lean-output.txt) records a clean run in such an environment with 36 axiom reports. All use subsets of `propext`, `Classical.choice` and `Quot.sound`. The independent Nanoda replay described in the archive covers the original proof of the mean. These eight additions were checked with Lean.
