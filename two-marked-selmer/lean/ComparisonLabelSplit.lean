import ComparisonLabelCell
import WitnessPadic
import SectionAtlasOrder
import DescentLocalMass

/-! # The split cell and the four local branches

The strict test is imposed on every p-adic label in the residue cylinder,
including those that do not arise from integral global labels. Scaling a
model by four preserves its two-torsion order. -/

noncomputable section
open scoped Classical
namespace TwoMarked.Comparison.Tensor
open Coverage SectionAtlas WeierstrassCurve

variable {p : ℕ} [hp : Fact p.Prime] {a : Fin 4 → ℤ_[p]}

private theorem reduce_one {x : ℤ_[p]} {z : ℤ} :
    PadicInt.toZModPow 1 x = (z : ZMod (p^1)) ↔ PadicInt.toZMod x = (z : ZMod p) := by
  rw [← map_intCast (PadicInt.toZModPow 1), ← map_intCast PadicInt.toZMod,
    ← sub_eq_zero, ← sub_eq_zero (a:=PadicInt.toZMod x),← map_sub,← map_sub,
    ← RingHom.mem_ker,← RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p,pow_one]

private theorem reduce_power {x : ℤ_[p]} {z : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (h : PadicInt.toZModPow n x = (z : ZMod (p^n))) :
    PadicInt.toZMod x = (z : ZMod p) := by
  apply reduce_one.mp
  rw [← PadicInt.cast_toZModPow 1 n hn,h,ZMod.cast_intCast (pow_dvd_pow p hn)]

theorem mem_label_prime {v : Quad p} : a ∈ labelCell v p ↔
    Witness.padicResidue (a 0) (a 1) (a 2) (a 3) = v := by
  rcases v with ⟨i,j,k,l⟩
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective j
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective k
  obtain ⟨e,rfl⟩ := ZMod.intCast_surjective l
  change PadicCell.reduce _ a = Jacobian.labels _ ↔ _
  rw [hp.out.factorization_self,project_int (by simp : p^1 ∣ p)]
  constructor
  · intro h
    exact Prod.ext (reduce_one.mp (congrFun h 0)) (Prod.ext (reduce_one.mp (congrFun h 1))
      (Prod.ext (reduce_one.mp (congrFun h 2)) (reduce_one.mp (congrFun h 3))))
  · simp only [Witness.padicResidue,Prod.mk.injEq]
    rintro ⟨h₁,h₂,h₃,h₄⟩
    ext i
    fin_cases i
    · exact reduce_one.mpr h₁
    · exact reduce_one.mpr h₂
    · exact reduce_one.mpr h₃
    · exact reduce_one.mpr h₄

theorem mem_splitCell_iff : a ∈ splitCell p ↔
    Witness.padicResidue (a 0) (a 1) (a 2) (a 3) ∈ Witness.splitGood p := by
  simp only [splitCell, Set.mem_iUnion, exists_prop, mem_label_prime]
  exact ⟨fun ⟨_,ha,he⟩ => he.symm ▸ ha,fun ha => ⟨_,ha,rfl⟩⟩


theorem project_at_prime {m : ℕ} [NeZero m] {u : Quad m} (hd : p ∣ m)
    (h : a ∈ labelCell u p) :
    Witness.padicResidue (a 0) (a 1) (a 2) (a 3) = project p u := by
  rcases u with ⟨i,j,k,l⟩
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective j
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective k
  obtain ⟨e,rfl⟩ := ZMod.intCast_surjective l
  change PadicCell.reduce _ a = Jacobian.labels _ at h
  rw [project_int (Nat.ordProj_dvd m p)] at h
  rw [project_int hd]
  have hn : 1 ≤ m.factorization p :=
    (hp.out.pow_dvd_iff_le_factorization (NeZero.ne m)).mp (by rwa [pow_one])
  exact Prod.ext (reduce_power hn (congrFun h 0)) (Prod.ext (reduce_power hn (congrFun h 1))
    (Prod.ext (reduce_power hn (congrFun h 2)) (reduce_power hn (congrFun h 3))))

theorem labelCell_subset_splitCell {m : ℕ} [NeZero m] {u : Quad m} (hd : p ∣ m)
    (hs : project p u ∈ Witness.splitGood p) : labelCell u p ⊆ splitCell p := by
  intro a ha
  rw [mem_splitCell_iff,project_at_prime hd ha]
  exact hs

private def stretch (K : Type) [Field K] [CharZero K] : VariableChange K :=
  ⟨(Units.mk0 4 (by norm_num))⁻¹,0,0,0⟩

private theorem scale_model {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] (v : Fin 4 → K) :
    modelAt v = stretch K • Orbit.weier (v 0) (v 1) (v 2) (v 3) := by
  have hv : v = Jacobian.labels (v 0,v 1,v 2,v 3) := by
    ext i
    fin_cases i <;> rfl
  rw [modelAt,hv,Jacobian.scale_labels]
  ext <;> simp [stretch,Orbit.weier,Orbit.dilate,Jacobian.labels,variableChange_def] <;> ring

theorem split_order (h : 101 ≤ p) (ha : a ∈ splitCell p) :
    LocalMass.order (modelAt (includeLabel p a)) = 4 := by
  let W := Orbit.weier (a 0 : ℚ_[p]) (a 1) (a 2) (a 3)
  have hs := mem_splitCell_iff.mp ha
  have : W.IsElliptic := by
    rw [isElliptic_iff]
    exact isUnit_iff_ne_zero.mpr (Witness.padic_delta h hs)
  rw [scale_model,LocalMass.order]
  apply (Witness.torsion_equiv (Affine.Point.addEquivVariableChange W (stretch ℚ_[p]))).trans
  obtain ⟨_,_,he⟩ := Witness.local_formula p W
  rw [ite_eq_right (by omega : p ≠ 2), mul_one] at he
  exact he.symm.trans (Witness.padic_four h hs)

/-- The branches over this label are in bijection with the local soluble orbits. -/
private theorem branch_card {v : Jacobian.Y ℚ_[p]} {P : Patch ℚ_[p]} (h : P.At v) :
    P.n = Nat.card (Classes v) := by
  let f : Fin P.n → Classes v := fun i => ⟨orbit (P.rep i v),_,rfl,h.label i,h.soluble i⟩
  have hsur : Function.Surjective f := by
    rintro ⟨q,B,hq,hl,hs⟩
    obtain ⟨i,hi,_⟩ := h.cover B (label_iff.mpr hl) hs
    exact ⟨i,Subtype.ext ((orbit_eq.mpr hi).trans hq)⟩
  have hinj : Function.Injective f := by
    intro i j e
    have he : orbit (P.rep i v) = orbit (P.rep j v) := congrArg Subtype.val e
    exact (h.cover _ (label_iff.mpr (h.label j)) (h.soluble j)).unique
      (orbit_eq.mp he) ⟨1,one_smul _ _⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsur⟩),Nat.card_fin]

theorem split_patch (h : 101 ≤ p) (ha : a ∈ splitCell p)
    {P : Patch ℚ_[p]} (hA : P.At (includeLabel p a)) :
    P.n = 4 ∧ ∃! i, LocalLift.HasRoot (P.rep i (includeLabel p a)) := by
  refine ⟨?_,hA.unique_root⟩
  rw [branch_card hA]
  have he : Nat.card (Classes (includeLabel p a)) =
      LocalMass.order (modelAt (includeLabel p a)) * (if p = 2 then 2 else 1) :=
    (LocalLift.padic_count hA.good.1 hA.good.2).2
  rw [he,split_order h ha,ite_eq_right (by omega : p ≠ 2),mul_one]

theorem split_branch (h : 101 ≤ p) (ha : a ∈ splitCell p)
    {D : Family ℚ_[p]} (hd : D.Padic) {j : ℕ} (hj : includeLabel p a ∈ D.region j) :
    (D.patch j).n = 4 ∧ ∃! i, LocalLift.HasRoot ((D.patch j).rep i (includeLabel p a)) :=
  split_patch h ha (hd.sound j _ hj)

#print axioms split_branch
#print axioms labelCell_subset_splitCell

end TwoMarked.Comparison.Tensor
