module

public import PrimeTwists.Orientations
public import PrimeTwists.Projected

@[expose] public section

/-!
# Literal squarefree shell coefficients

The integer lifts in the ternary sum are least representatives in the chosen
cyclic quotient. Unit conjugation partitions each norm shell into orbits.
Each orbit contributes its label and a signed point. Clearing the stabilizer
denominators precedes reduction of the Fourier coefficient.
-/

namespace PrimeTwists

open Orientations
noncomputable section

/-- Data on one squarefree shell. The supersingular pairs are indexed by
`S`, their automorphisms by `H s`, and norm vectors by `X s`. -/
structure ShellData (A U : Type) [AddCommGroup A] [CommGroup U] (k : ℕ) where
  S : Type
  [pairs : Fintype S]
  H : S → Type
  [groups : ∀ s, Group (H s)]
  [units : ∀ s, Fintype (H s)]
  sizes : ∀ s, Fintype.card (H s) = 2 ∨ Fintype.card (H s) = 4 ∨ Fintype.card (H s) = 6
  X : S → Type
  [vectors : ∀ s, Fintype (X s)]
  [actions : ∀ s, MulAction (H s) (X s)]
  stabilizers : ∀ s (x : X s), Nat.card (MulAction.stabilizer (H s) x) = 2
  P : S → A
  β : (s : S) → X s → Labels k
  invariant_β : ∀ s (g : H s) x, β s (g • x) = β s x
  ω : (s : S) → X s → ℤ
  signs : ∀ s x, ω s x ^ 2 = 1
  invariant_ω : ∀ s (g : H s) x, ω s (g • x) = ω s x
  coord : Labels k → U

attribute [instance] ShellData.pairs ShellData.groups ShellData.units ShellData.vectors
  ShellData.actions

namespace ShellData

variable {A U : Type} [AddCommGroup A] [CommGroup U] {k a : ℕ}

section Coefficients

variable (d : ShellData A U k) (π : A →+ ZMod (2 ^ a)) {R R' : Type*}
    [CommRing R] [CommRing R']

/-- The same clearing factor works for every vector and every projection. -/
def c : ℕ := clearingFactor d.H

theorem clears : d.c ∣ 6 := clearingFactor_dvd_six d.H d.sizes

/-- The oriented point, summed once per conjugacy orbit. -/
def value (u : Labels k) : A := orientedSum d.H d.X d.β d.ω d.P u

/-- A fixed integral lift of the projected point at each supersingular pair. -/
def lift (s : d.S) : ℤ := (π (d.P s)).val

/-- The literal coefficient before orbit counting. The natural scalar
clears each unit-group denominator in the integers. -/
def coeff (ψ : U → R) : R :=
  ∑ s, (2 * d.c / Fintype.card (d.H s)) •
    ∑ x : d.X s, (d.lift π s : R) * (d.ω s x : R) * ψ (d.coord (d.β s x))

/-- An arbitrary change of coefficient ring commutes with the vector sum. -/
theorem map_coeff (ρ : R →+* R') (ψ : U → R) :
    ρ (d.coeff π ψ) = d.coeff π (ρ ∘ ψ) := by
  simp only [coeff, map_sum, map_nsmul, map_mul, map_intCast, Function.comp_apply]

/-- The squarefree coefficient identity, for arbitrary test functions on
the ambient label group. No character relation or invertibility of two
in the coefficient ring is needed. -/
theorem coeff_eq_transform (f : ZMod (2 ^ a) →+ R)
    (hf : ∀ z : ℤ, f (z : ZMod (2 ^ a)) = (z : R)) (ψ : U → R) :
    d.coeff π ψ = (d.c : R) * ∑ u, ψ (d.coord u) * f (π (d.value u)) := by
  have hb (s : d.S) : (d.lift π s : R) = (f.comp π) (d.P s) := by
    rw [← hf]
    simp [lift]
  rw [← nsmul_eq_mul]
  exact coefficient_eq_orientation_transform d.H d.X d.β d.ω d.invariant_β
    d.invariant_ω d.stabilizers d.P (f.comp π) (ψ ∘ d.coord) (d.lift π) hb

end Coefficients

/-- An orbit includes its underlying supersingular pair. -/
abbrev Orbits (d : ShellData A U k) := AllOrbits d.H d.X

/-- The conjugation-invariant label on orbits. -/
def tag (d : ShellData A U k) (x : d.Orbits) : Labels k := orbitLabel d.H d.X d.β x

/-- The reduction correspondence with *unordered* pairs of conjugate
embeddings. The type `I` indexes classes at the specified level. The
level on a lifted pair is read using the tangent selected by `u`. -/
structure CMChoice (d : ShellData A U k) (u : Labels k) (I : Type) where
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  F : Type
  [field : Field F]
  [char : CharP F ℓ]
  [algebra : Algebra (ZMod ℓ) F]
  δ : ZMod ℓ
  inert : ¬IsSquare δ
  L : Type
  decode : Labels k → F × L
  injective : Function.Injective decode
  roots : ∀ b, (decode b).1 ^ 2 = algebraMap (ZMod ℓ) F δ
  Y : Type
  q : d.Orbits → Y
  conj : d.Orbits → d.Orbits
  lifts : Function.Surjective q
  pairs : ∀ x y, q x = q y ↔ x = y ∨ x = conj y
  opposite : ∀ x, (decode (d.tag (conj x))).1 = -(decode (d.tag x)).1
  level : Y → L
  compatible : ∀ x, (decode (d.tag x)).1 = (decode u).1 →
    level (q x) = (decode (d.tag x)).2
  classes : I ≃ {y : Y // level y = (decode u).2}

attribute [instance] CMChoice.prime CMChoice.field CMChoice.char CMChoice.algebra

/-- Inertness gives two distinct tangents. One of each conjugate pair
survives the chosen tangent condition, after which the level condition
picks the prescribed class set. -/
def CMChoice.index {d : ShellData A U k} {u : Labels k} {I : Type}
    (C : CMChoice d u I) : I ≃ OrientedOrbits d.H d.X d.β u := by
  have ht := (inert_differential C.inert (C.roots u)).2.2
  have hcover (x : d.Orbits) :
      (C.decode (d.tag x)).1 = (C.decode u).1 ∨
        (C.decode (d.tag x)).1 = -(C.decode u).1 :=
    eq_or_eq_neg_of_sq_eq_sq _ _ ((C.roots _).trans (C.roots u).symm)
  let e := orientedIndex C.q C.conj (C.decode ∘ d.tag) (C.decode u).1 ht
    C.lifts C.pairs C.opposite hcover C.level C.compatible (C.decode u).2 C.classes
  exact e.trans
    { toFun := fun x => ⟨x.val, C.injective x.property⟩
      invFun := fun x => ⟨x.val, congrArg C.decode x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Forgetting the chosen embedding recovers exactly the prescribed CM
pair for that class. The indexing equivalence does not permute classes. -/
theorem CMChoice.index_spec {d : ShellData A U k} {u : Labels k} {I : Type}
    (C : CMChoice d u I) (i : I) : C.q (C.index i).val = (C.classes i).val := by
  have aux (x : OrientedOrbits d.H d.X d.β u) :
      C.q x.val = (C.classes (C.index.symm x)).val := by
    have hx : d.tag x.val = u := x.property
    let y : {y : C.Y // C.level y = (C.decode u).2} :=
      ⟨C.q x.val, by rw [C.compatible _ (by rw [hx]), hx]⟩
    change C.q x.val = (C.classes (C.classes.symm y)).val
    rw [C.classes.apply_symm_apply]
  simpa only [Equiv.symm_apply_apply] using aux (C.index i)

/-- Each class contributes precisely one orbit at the requested label. -/
theorem CMChoice.unique_orbit {d : ShellData A U k} {u : Labels k} {I : Type}
    (C : CMChoice d u I) (i : I) :
    ∃! x : OrientedOrbits d.H d.X d.β u, C.q x.val = (C.classes i).val := by
  refine ⟨C.index i, C.index_spec i, ?_⟩
  intro x hx
  obtain ⟨j, rfl⟩ := C.index.surjective x
  rw [C.index_spec] at hx
  exact congrArg C.index (C.classes.injective (Subtype.ext hx))

/-- Geometric input for the squarefree coefficient. The centralizer is the
image of the order units. The alternating forms and endomorphisms on the
torsion planes come with degree-one similitudes for unit conjugation.
Neither the stabilizer size nor sign invariance needs to be supplied. -/
structure TorsionShell (A U : Type) [AddCommGroup A] [CommGroup U] (k : ℕ) where
  S : Type
  [pairs : Fintype S]
  H : S → Type
  [groups : ∀ s, Group (H s)]
  [units : ∀ s, Fintype (H s)]
  sizes : ∀ s, Fintype.card (H s) = 2 ∨ Fintype.card (H s) = 4 ∨ Fintype.card (H s) = 6
  X : S → Type
  [vectors : ∀ s, Fintype (X s)]
  [actions : ∀ s, MulAction (H s) (X s)]
  c₀ : ℤ
  negative : 1 - 4 * c₀ < -4
  centralizer : ∀ s (x : X s), ∃ f : (CMOrder c₀)ˣ → H s, Function.Injective f ∧
    ∀ g : H s, g • x = x ↔ g ∈ Set.range f
  P : S → A
  β : (s : S) → X s → Labels k
  invariant_β : ∀ s (g : H s) x, β s (g • x) = β s x
  coord : Labels k → U
  J : Type
  [indices : Fintype J]
  r : J → ℕ
  [primes : ∀ j, Fact (r j).Prime]
  T : ∀ s, X s → ∀ j, TorsionData (r j)
  isom : ∀ s (g : H s) x j, Transport (T s x j) (T s (g • x) j) 1

attribute [instance] TorsionShell.pairs TorsionShell.groups TorsionShell.units
  TorsionShell.vectors TorsionShell.actions TorsionShell.indices TorsionShell.primes

namespace TorsionShell

variable (W : TorsionShell A U k)

/-- Construct the signs and prove the group-action hypotheses from the
order and the torsion similitudes. -/
def data : ShellData A U k where
  S := W.S
  H := W.H
  sizes := W.sizes
  X := W.X
  stabilizers := by
    intro s x
    obtain ⟨f, hi, hc⟩ := W.centralizer s x
    exact stabilizer_card_of_centralizer W.negative x f hi hc
  P := W.P
  β := W.β
  invariant_β := W.invariant_β
  ω := genusWeight W.X W.r W.T
  signs := genusWeight_sq W.X W.r W.T
  invariant_ω := genusWeight_invariant W.H W.X W.r W.T W.isom
  coord := W.coord

variable {u : Labels k} {I B : Type} [Fintype I] [AddCommGroup B]
    (C : W.data.CMChoice u I) (i₀ : I) (degree : I → ℤ)

/-- The torsion plane at a class, using the chosen representative of
the corresponding orbit at this orientation. -/
def plane (i : I) (j : W.J) : TorsionData (W.r j) :=
  W.T (C.index i).val.1 (C.index i).val.2.out j

/-- The actual genus sum in the source group. The indexing family
is the set of primes dividing the odd fundamental discriminant, and
`degree i` is the norm of the chosen ideal representative. -/
def genusPoint (Y : I → B) : B :=
  ∑ i, (∏ j, legendreSym (W.r j) (degree i)) • Y i

variable (transport : ∀ i j, Transport (W.plane C i j) (W.plane C i₀ j) (degree i))
    (Y : I → B) (red : B →+ A) (hred : ∀ i, W.P (C.index i).val.1 = red (Y i))

include transport hred in
/-- The CM orbit sum is a reduction of the genus point up to one global
sign. The ideal isogenies point from the varying class to the trivial one. -/
theorem value_signed :
    W.data.value u = red (W.genusPoint degree Y) ∨
      W.data.value u = -red (W.genusPoint degree Y) := by
  let e : I ≃ OrientedOrbits W.H W.X W.β u := C.index
  obtain ⟨ε, hε, h⟩ := oriented_sum_eq_genus_reduction W.H W.X W.r W.T W.β W.P
    u e i₀ degree transport Y red hred
  change W.data.value u = ε • red (W.genusPoint degree Y) at h
  rcases hε with rfl | rfl
  · exact Or.inl (by simpa only [one_smul] using h)
  · exact Or.inr (by simpa only [neg_smul, one_smul] using h)

include transport in
/-- It suffices to know the reduction of the underlying unordered pair.
The tangent selection then keeps one orbit with this same point. -/
theorem value_signed_of_pairs
    (hp : ∀ i (x : W.data.Orbits), C.q x = (C.classes i).val → W.P x.1 = red (Y i)) :
    W.data.value u = red (W.genusPoint degree Y) ∨
      W.data.value u = -red (W.genusPoint degree Y) :=
  W.value_signed C i₀ degree transport Y red (fun i => hp i _ (C.index_spec i))

/-- Package these two reductions for the torsion cutoff and the common
cyclic projection. The class points can belong to a larger group `B`.
Only the genus point must descend to the smaller group `B₀`, on which
the fixed auxiliary reduction is faithful on 2-power torsion. -/
def reductions {B₀ T : Type} [AddCommGroup B₀] [AddCommGroup T]
    (ι : B₀ →+ B) (point : B₀) (descend : ι point = W.genusPoint degree Y)
    (fixed : B₀ →+ T)
    (faithful : ∀ y : B₀, ∀ n : ℕ, (2 ^ n : ℕ) • y = 0 → fixed y = 0 → y = 0) :
    Reductions A T where
  Y := B₀
  point := point
  fixed := fixed
  faithful := faithful
  reduce := red.comp ι
  value := W.data.value u
  signed := by
    rw [AddMonoidHom.comp_apply, descend]
    exact W.value_signed C i₀ degree transport Y red hred

end TorsionShell

end ShellData
end

#print axioms ShellData.CMChoice.index
#print axioms ShellData.TorsionShell.data
#print axioms ShellData.TorsionShell.value_signed
#print axioms ShellData.TorsionShell.value_signed_of_pairs
#print axioms ShellData.TorsionShell.reductions
#print axioms ShellData.CMChoice.index_spec
#print axioms ShellData.CMChoice.unique_orbit
#print axioms ShellData.clears
#print axioms ShellData.map_coeff
#print axioms ShellData.coeff_eq_transform

end PrimeTwists
