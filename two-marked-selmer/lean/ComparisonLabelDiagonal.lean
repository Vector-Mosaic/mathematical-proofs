import ComparisonLabel
import DescentGlobal
import FrequencyHex

/-! # Recovering undilated integral labels from local masks

The local cylinders enforce that the four rational invariants have no
denominators after undoing the dilation. Prime-power congruences then
recover the original residue, in the same order as the height count. -/

noncomputable section
open scoped Classical
namespace TwoMarked.Comparison.Tensor
open Coverage LocalLift

variable {m : ℕ} (u : Quad m) (p : ℕ) [hp : Fact p.Prime]
variable (z : Index → ℤ)

abbrev ratMat (z : Index → ℤ) : Orbit.Mat ℚ := matrixOf (Int.castRingHom ℚ) z

theorem diagonal_matrix : padicMatrix (fun i => (z i : ℤ_[p])) =
    (algebraMap ℚ ℚ_[p]).mapMatrix (ratMat z) := by
  ext i j
  change algebraMap ℤ_[p] ℚ_[p] (z (i,j)) =
    algebraMap ℚ ℚ_[p] (Int.castRingHom ℚ (z (i,j)))
  rw [Int.coe_castRingHom,map_intCast,map_intCast]

theorem diagonal_coords (i : Fin 4) :
    readLabel (padicMatrix (fun j => (z j : ℤ_[p]))) i =
      (↑(readLabel (ratMat z) i) : ℚ_[p]) := by
  rw [diagonal_matrix, readLabel, Orbit.map_label]
  fin_cases i <;> simp [readLabel, Orbit.dilate, Jacobian.labels]

def HasLabel (z : Index → ℤ) (x : Label) : Prop :=
  Orbit.label (ratMat z) = Orbit.dilate 4 (Selmer.Descent.data ℚ x)

theorem hasLabel_iff {x : Label} : HasLabel z x ↔
    readLabel (ratMat z) = Jacobian.labels (Selmer.Descent.data ℚ x) := by
  unfold HasLabel readLabel
  rw [labels_injective.eq_iff]
  constructor
  · intro h
    rw [h]
    simp only [Orbit.dilate]
    ext <;> ring
  · intro h
    rw [←h]
    simp only [Orbit.dilate]
    ext <;> ring

def atPrime (p : ℕ) [Fact p.Prime] (x : Label) : Fin 4 → ℤ_[p] :=
  Jacobian.labels ((x.1 : ℤ_[p]), x.2.1, x.2.2.1, x.2.2.2)

theorem include_atPrime {x : Label} (h : HasLabel z x) :
    includeLabel p (atPrime p x) = readLabel (padicMatrix (fun j => (z j : ℤ_[p]))) := by
  ext i
  rw [diagonal_coords,(hasLabel_iff z).mp h]
  fin_cases i <;> simp [includeLabel,atPrime,Jacobian.labels,Selmer.Descent.data]

theorem reduce_atPrime (x : Label) (n : ℕ) :
    PadicCell.reduce n (atPrime p x) = Jacobian.labels (Frequency.residue (p^n) x) := by
  ext i
  change PadicInt.toZModPow n (atPrime p x i) = _
  fin_cases i <;> simp [atPrime,Frequency.residue,Jacobian.labels]

theorem diagonal_prime {x : Label} (h : HasLabel z x) :
    (fun i => (z i : ℤ_[p])) ∈ labelMask u p ↔
      Frequency.residue (p^m.factorization p) x = project (p^m.factorization p) u := by
  change readLabel (padicMatrix (fun i => (z i : ℤ_[p]))) ∈
    includeLabel p '' labelCell u p ↔ _
  rw [← include_atPrime p z h,(include_injective p).mem_set_image]
  change PadicCell.reduce _ _ = _ ↔ _
  rw [reduce_atPrime, labels_injective.eq_iff]

theorem diagonal_split {x : Label} (h : HasLabel z x) :
    (fun i => (z i : ℤ_[p])) ∈ splitMask p ↔ Frequency.residue p x ∈ Witness.splitGood p := by
  change readLabel (padicMatrix (fun i => (z i : ℤ_[p]))) ∈
    includeLabel p '' splitCell p ↔ _
  rw [← include_atPrime p z h,(include_injective p).mem_set_image]
  have he (v : Quad p) : atPrime p x ∈ labelCell v p ↔ Frequency.residue p x = v := by
    change PadicCell.reduce _ _ = _ ↔ _
    rw [reduce_atPrime, labels_injective.eq_iff, hp.out.factorization_self, pow_one]
    have hv : project p v = v := by simp [project]
    rw [hv]
  simp only [splitCell,Set.mem_iUnion,exists_prop,he]
  exact ⟨fun ⟨_,ha,he⟩ => he.symm ▸ ha,fun ha => ⟨_,ha,rfl⟩⟩

theorem hasLabel_of_masks (h : ∀ (a : ℕ) [Fact a.Prime],
    (fun i => (z i : ℤ_[a])) ∈ labelMask u a) : ∃ x, HasLabel z x := by
  let v := readLabel (ratMat z)
  have he (i : Fin 4) : ((v i).num:ℚ) = v i := by
    apply Glue.int_of_all_integral
    intro a
    obtain ⟨w,_,hw⟩ := h a.val
    change ‖(↑(readLabel (ratMat z) i) : ℚ_[a.val])‖ ≤ 1
    rw [← diagonal_coords]
    change includeLabel a.val w = readLabel (padicMatrix (fun i => (z i : ℤ_[a.val]))) at hw
    rw [←hw]
    exact (w i).norm_le_one
  refine ⟨((v 0).num,(v 1).num,(v 2).num,(v 3).num), (hasLabel_iff z).mpr ?_⟩
  ext i
  fin_cases i
  · exact (he 0).symm
  · exact (he 1).symm
  · exact (he 2).symm
  · exact (he 3).symm

variable [NeZero m]

private theorem zmod_eq (a : ℤ) (b : ZMod m)
    (h : ∀ (p : ℕ) [Fact p.Prime], (a : ZMod (p^m.factorization p)) = b.cast) :
    (a : ZMod m) = b := by
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective b
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  have : Fact p.Prime := ⟨hp⟩
  have hh := h p
  rw [ZMod.cast_intCast (Nat.ordProj_dvd m p),ZMod.intCast_eq_intCast_iff,
    Int.modEq_iff_dvd,Int.natCast_dvd] at hh
  exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization (NeZero.ne m)).mp hk)).trans hh

theorem diagonal_iff :
    (∀ (p : ℕ) [Fact p.Prime], (fun i => (z i : ℤ_[p])) ∈ labelMask u p) ↔
    ∃ x, HasLabel z x ∧ Frequency.residue m x = u := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hasLabel_of_masks u z h
    have he (a : ℕ) [Fact a.Prime] := (diagonal_prime u a z hx).mp (h a)
    refine ⟨x,hx,Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · exact zmod_eq x.1 u.1 fun a _ => congrArg Prod.fst (he a)
    · exact zmod_eq x.2.1 u.2.1 fun a _ => congrArg (·.2.1) (he a)
    · exact zmod_eq x.2.2.1 u.2.2.1 fun a _ => congrArg (·.2.2.1) (he a)
    · exact zmod_eq x.2.2.2 u.2.2.2 fun a _ => congrArg (·.2.2.2) (he a)
  · rintro ⟨x,hx,rfl⟩ a _
    apply (diagonal_prime _ a z hx).mpr
    exact (project_int (Nat.ordProj_dvd m a) _ _ _ _).symm

#print axioms diagonal_iff
#print axioms diagonal_split

end TwoMarked.Comparison.Tensor
