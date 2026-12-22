import GlueOrbit

/-! # Product of local choices

The map from integral orbits in a rational orbit to tuples of local cosets
is injective by the integral intersection theorem. Surjectivity uses the
explicit upper-triangular gluing construction.
-/
noncomputable section
open TwoMarked.Orbit Filter
namespace TwoMarked.Glue

abbrev At (B : Mat ℚ) (p : Nat.Primes) := ↥(choices (atPlace B p))
abbrev Tuple (B : Mat ℚ) := (p : Nat.Primes) → At B p

theorem realize {B : Mat ℚ} (q : Tuple B)
    (hq : ∀ᶠ p in cofinite, (q p).val = localClass 1) :
    ∃ (A : Mat ℤ) (u : G ℚ), u • B = rationalize A ∧
      ∀ p, (q p).val = localClass (G.map (place p) u) := by
  choose g hg _ using (fun p => (q p).property)
  have hco : ∀ᶠ p in cofinite, g p ∈ K p.val := by
    filter_upwards [hq] with p hp
    have he := localClass_eq_iff.mp (hp.symm.trans (hg p).symm)
    simpa using he
  obtain ⟨u,hu⟩ := glue g hco
  have he (p : Nat.Primes) : (q p).val = localClass (G.map (place p) u) :=
    (hg p).symm.trans (localClass_eq_iff.mpr (hu p))
  have hi (p : Nat.Primes) : LocalLift.integral (atPlace (u • B) p) := by
    have hm := (q p).property
    rw [he,mem_choices] at hm
    rwa [atPlace,G.map_smul]
  obtain ⟨A,hA⟩ := exists_integral _ hi
  exact ⟨A,u,hA.symm,he⟩

/-- Local integrality at every place gives an integral point in the
rational orbit, without any regularity or stabilizer hypothesis. -/
theorem fibre_nonempty_iff (B : Mat ℚ) :
    (fibre B).Nonempty ↔ ∀ p, (choices (atPlace B p)).Nonempty := by
  constructor
  · rintro ⟨o,ho⟩ p
    obtain ⟨A,rfl⟩ := Quotient.exists_rep o
    obtain ⟨u,hu⟩ := fibre_mk.mp ho
    refine ⟨localClass (G.map (place p) u), mem_choices.mpr ?_⟩
    rw [atPlace, ← G.map_smul, hu]
    exact integral_atPlace _ _
  · intro h
    classical
    let q : Tuple B := fun p =>
      if hi : LocalLift.integral (atPlace B p) then ⟨localClass 1, choices_one.mpr hi⟩
      else ⟨(h p).choose, (h p).choose_spec⟩
    have hco : ∀ᶠ p in cofinite, (q p).val = localClass 1 := by
      filter_upwards [integral_atPlace_cofinite B] with p hp
      simp only [q,dite_eq_left hp]
    obtain ⟨A,u,hu,_⟩ := realize q hco
    exact ⟨integralOrbit A, fibre_mk.mpr ⟨u,hu⟩⟩

theorem transport_exists {B : Mat ℚ} (o : fibre B) :
    ∃ u : G ℚ, u • B = rationalize (Quotient.out o.val) := by
  apply fibre_mk.mp
  change Quotient.mk _ _ ∈ fibre B
  rw [Quotient.out_eq]
  exact o.property

def transport {B : Mat ℚ} (o : fibre B) : G ℚ := (transport_exists o).choose
theorem transport_spec {B : Mat ℚ} (o : fibre B) :
    transport o • B = rationalize (Quotient.out o.val) := (transport_exists o).choose_spec

def localize {B : Mat ℚ} (o : fibre B) : Tuple B :=
  fun p => ⟨localClass (G.map (place p) (transport o)), mem_choices.mpr (by
    rw [atPlace, ← G.map_smul, transport_spec]
    exact integral_atPlace _ _)⟩

theorem localize_injective {B : Mat ℚ} (hB : ∀ g : G ℚ, g • B = B → g = 1) :
    Function.Injective (localize (B := B)) := by
  intro o v e
  have he := (orbit_iff_local hB (transport_spec v) (transport_spec o)).mpr fun p =>
    congrArg Subtype.val (congrFun e.symm p)
  apply Subtype.ext
  simpa only [integralOrbit,Quotient.out_eq] using he

theorem localize_surjective {B : Mat ℚ} (hB : ∀ g : G ℚ, g • B = B → g = 1)
    (hf : ∀ᶠ p in cofinite, Subsingleton (At B p)) :
    Function.Surjective (localize (B := B)) := by
  intro q
  have hc : ∀ᶠ p in cofinite, (q p).val = localClass 1 := by
    filter_upwards [hf,integral_atPlace_cofinite B] with p hp hi
    exact congrArg Subtype.val (hp.elim (q p) ⟨localClass 1,choices_one.mpr hi⟩)
  obtain ⟨A,u,hu,hq⟩ := realize q hc
  let o : fibre B := ⟨integralOrbit A,fibre_mk.mpr ⟨u,hu⟩⟩
  refine ⟨o,funext fun p => Subtype.ext ?_⟩
  have he : integralOrbit A = integralOrbit (Quotient.out o.val) :=
    (Quotient.out_eq o.val).symm
  exact ((orbit_iff_local hB (transport_spec o) hu).mp he p).trans (hq p).symm

def fibre_equiv {B : Mat ℚ} (hB : ∀ g : G ℚ, g • B = B → g = 1)
    (hf : ∀ᶠ p in cofinite, Subsingleton (At B p)) : fibre B ≃ Tuple B :=
  Equiv.ofBijective localize ⟨localize_injective hB,localize_surjective hB hf⟩

/-- Restrict the product to any finite set outside which every local choice
is uniquely determined. -/
def restrict_equiv (B : Mat ℚ) (S : Finset Nat.Primes)
    (ho : ∀ p ∉ S, Nonempty (At B p) ∧ Subsingleton (At B p)) :
    Tuple B ≃ ((p : ↥S) → At B p.val) where
  toFun q p := q p.val
  invFun q p := if hp : p ∈ S then q ⟨p,hp⟩ else Classical.choice (ho p hp).1
  left_inv q := by
    funext p
    by_cases hp : p ∈ S
    · simp [hp]
    · exact (ho p hp).2.elim _ _
  right_inv q := by
    funext p
    simp [p.property]

def product_equiv {B : Mat ℚ} (hB : ∀ g : G ℚ, g • B = B → g = 1)
    (S : Finset Nat.Primes)
    (ho : ∀ p ∉ S, Nonempty (At B p) ∧ Subsingleton (At B p)) :
    fibre B ≃ ((p : ↥S) → At B p.val) :=
  (fibre_equiv hB (S.eventually_cofinite_notMem.mono fun p hp => (ho p hp).2)).trans
    (restrict_equiv B S ho)

theorem fibre_card {B : Mat ℚ} (hB : ∀ g : G ℚ, g • B = B → g = 1)
    (S : Finset Nat.Primes)
    (ho : ∀ p ∉ S, Nonempty (At B p) ∧ Subsingleton (At B p)) :
    Nat.card (fibre B) = ∏ p ∈ S, Nat.card (At B p) := by
  rw [Nat.card_congr (product_equiv hB S ho), Nat.card_pi, Finset.prod_coe_sort (f := fun p => Nat.card (At B p))]

end TwoMarked.Glue
#print axioms TwoMarked.Glue.fibre_nonempty_iff
#print axioms TwoMarked.Glue.product_equiv
#print axioms TwoMarked.Glue.fibre_card
