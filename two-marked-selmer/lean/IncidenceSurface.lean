import IncidenceIntegral

/-! # Exact 7-dimensional upper cover of the four-flag configurations -/
namespace TwoMarked.Incidence.Chart
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

def axis (a : Corner) (D : Finset (Fin 4)) : Finset Corner :=
  univ.filter (fun b => ∀ i ∉ D, b i = a i)

theorem axis_size (a : Corner) (D : Finset (Fin 4)) (hd : D.card = 2) :
    (axis a D).card ≤ 4 := by
  let f := fun b : Corner => fun i : D => b i.1
  have hi : Set.InjOn f ↑(axis a D) := by
    intro u hu v hv he
    funext i
    by_cases hi : i ∈ D
    · exact congrFun he ⟨i,hi⟩
    rw [(mem_filter.mp hu).2 _ hi,(mem_filter.mp hv).2 _ hi]
  have h := card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) hi
  simpa [Fintype.card_fun,hd] using h

def cross (a : Corner) (D : Finset (Fin 4)) := axis a D ∪ axis a Dᶜ

theorem cross_size (a : Corner) (D : Finset (Fin 4)) (hd : D.card = 2) :
    (cross a D).card ≤ 7 := by
  have h₁ := axis_size a D hd
  have h₂ := axis_size a Dᶜ (by rw [card_compl,Fintype.card_fin,hd])
  have ha : a ∈ axis a D ∩ axis a Dᶜ := by simp [axis]
  have h₃ := card_pos.mpr (show (axis a D ∩ axis a Dᶜ).Nonempty from ⟨a,ha⟩)
  have h₄ := card_union_add_card_inter (axis a D) (axis a Dᶜ)
  unfold cross
  omega

def patch (n : ℕ) (D : Finset (Fin 4)) (a : Corner) :=
  (cube 16 n).filter (fun B => integral B D ∧ B (index a) ≠ 0)

theorem patch_size (n : ℕ) (D : Finset (Fin 4)) (hd : D.card = 2) (a : Corner) :
    (patch n D a).card ≤ (2*n+1)^7 := by
  let S := cross a D
  let f := fun B : Tensor => fun u : S => B (index u)
  let T := Fintype.piFinset (fun _ : S => Icc (-(n : ℤ)) (n : ℤ))
  have hf : ∀ B ∈ patch n D a, f B ∈ T := by
    intro B hB
    simp only [T,f,Fintype.mem_piFinset,mem_Icc]
    exact fun u => mem_cube.mp (mem_filter.mp hB).1 _
  have hi : Set.InjOn f ↑(patch n D a) := by
    intro B hB C hC he
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hB
    obtain ⟨_,h₃,_⟩ := mem_filter.mp hC
    have eq (u : Corner) (hu : u ∈ S) : B (index u) = C (index u) := congrFun he ⟨u,hu⟩
    funext j
    obtain ⟨u,rfl⟩ := index.surjective j
    apply mul_right_cancel₀ h₂
    have h₄ : join u a D ∈ S := mem_union.mpr (.inl (by simp [axis,join]; tauto))
    have h₅ : join a u D ∈ S := mem_union.mpr (.inr (by simp [axis,join]; tauto))
    rw [h₁,eq _ h₄,eq _ h₅,eq a (by simp [S,cross,axis]),h₃ u a]
  have h := card_le_card_of_injOn f hf hi
  have e : (Icc (-(n:ℤ)) (n:ℤ)).card = 2*n+1 := by rw [Int.card_Icc]; omega
  simp only [T,Fintype.card_piFinset,e,prod_const,card_univ,Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (cross_size a D hd))

def surfaceBox (n : ℕ) : Finset Tensor :=
  ((univ : Finset (Finset (Fin 4))).filter (fun D => D.card = 2)).biUnion
    (fun D => univ.biUnion fun a => patch n D a)

theorem surface_size (n : ℕ) : (surfaceBox n).card ≤ 256*(2*n+1)^7 := by
  let U := (univ : Finset (Finset (Fin 4))).filter (fun D => D.card = 2)
  have hu : U.card ≤ 16 := (card_filter_le _ _).trans (by simp)
  have hv : (univ : Finset Corner).card = 16 := by simp [Corner]
  unfold surfaceBox
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ U, ∑ _ : Corner, (2*n+1)^7 := by
      apply sum_le_sum
      intro D hD
      exact card_biUnion_le.trans (sum_le_sum fun a _ => patch_size n D (mem_filter.mp hD).2 a)
    _ ≤ _ := by
      rw [sum_const,sum_const,hv,smul_eq_mul,smul_eq_mul,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

theorem surface_real {r : ℝ} (hr : 1 ≤ r) :
    ((surfaceBox ⌊r⌋₊).card : ℝ) ≤ 559872 * r^7 := by
  have h : ((surfaceBox ⌊r⌋₊).card : ℝ) ≤ 256 * (2*(⌊r⌋₊:ℝ)+1)^7 := by
    exact_mod_cast surface_size ⌊r⌋₊
  have hh : 2*(⌊r⌋₊:ℝ)+1 ≤ 3*r := by linarith [Nat.floor_le (by linarith : 0 ≤ r)]
  calc
    _ ≤ 256*(3*r)^7 := h.trans (by gcongr)
    _ = _ := by ring

theorem surface_contains {p : ℕ} [Fact p.Prime] {B : Tensor} (X : Finset (Flag p))
    (ha : ∀ x ∈ X, Balanced x) (h₂ : (2:ZMod p) ≠ 0) {r : ℝ}
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hr' : 0 ≤ r)
    (hb : B ∈ cube 16 ⌊r⌋₊) (hn : B ≠ 0) (hp : planeWitness (X.filter fun x => B ∈ A x)) :
    B ∈ surfaceBox ⌊r⌋₊ := by
  have hh (n : Fin 16) : |(B n : ℝ)| ≤ r := by
    apply le_trans _ (Nat.floor_le hr')
    exact_mod_cast abs_le.mpr (mem_cube.mp hb n)
  obtain ⟨D,hd,ht⟩ := plane_integral X ha h₂ hh hr hn hp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨a,rfl⟩ := index.surjective i
  refine mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨mem_univ _,hd⟩,?_⟩
  exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hb,ht,hi⟩⟩

theorem large_enough {T : ℝ} {p : ℕ} (hT : 16 ≤ T) (hp : T ≤ p) :
    2*(T^((1:ℝ)/3+1/35976))^2 < ((p : ℝ)^((49 : ℝ)/100))^2 := by
  have ht : 1 < T := by linarith
  have ht' : 0 ≤ T := by linarith
  have he : (2 : ℝ) ≤ T^((1:ℝ)/4) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast ht',show (1:ℝ)/4 * ↑(4:ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num
    exact hT
  calc
    _ ≤ (T^((1:ℝ)/4))*(T^((1:ℝ)/3+1/35976))^2 := by gcongr
    _ < (T^((49:ℝ)/100))^2 := by
      rw [← Real.rpow_mul_natCast ht',← Real.rpow_mul_natCast ht',
        ← Real.rpow_add (by linarith : 0 < T)]
      apply Real.rpow_lt_rpow_of_exponent_lt ht
      norm_num
    _ ≤ _ := by gcongr

def surface (P : Finset ℕ) {r σ K : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ σ) (hk : 559872 ≤ K) :
    Cover P r σ K 7 where
  E := surfaceBox ⌊r⌋₊
  F := fun _ => ∅
  exact_bound := by
    have h₀ : 0 ≤ K := by linarith
    have h₁ : 0 ≤ r := by linarith
    exact (surface_real hr).trans ((mul_le_mul_of_nonneg_right hk (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr hs)))
  mod_bound := by
    have h₀ : 0 ≤ K := by linarith
    have h₁ : 0 ≤ r := by linarith
    simp only [card_empty,Nat.cast_zero,sum_const_zero]
    positivity

structure LowerPatterns (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p)) (r σ K : ℝ) where
  isolated : Cover P r σ K 13
  curve : Cover P r σ K 10
  covers : ∀ p ∈ P, ∀ B ∈ cube 16 ⌊r⌋₊, B ≠ 0 →
    let S := (X p).filter fun x => B ∈ A x
    (S.Nonempty → B ∈ isolated.E ∪ isolated.F p) ∧
    (lineWitness S → B ∈ curve.E ∪ curve.F p)

def complete {P : Finset ℕ} {X : (p : ℕ) → Finset (Flag p)} {T K : ℝ}
    (hT : 16 ≤ T) (hp : ∀ p ∈ P, p.Prime ∧ T ≤ p)
    (ha : ∀ p ∈ P, ∀ x ∈ X p, Balanced x) (hk : 559872 ≤ K)
    (h : LowerPatterns P X (T^((1:ℝ)/3+1/35976)) (1/35976) K) :
    Patterns P X T (T^((1:ℝ)/3+1/35976)) (1/35976) K where
  isolated := h.isolated
  curve := h.curve
  surface := surface P (Real.one_le_rpow (by linarith) (by norm_num)) (by norm_num) hk
  covers := by
    intro p h' B hb hn
    have hp' := hp p h'
    let _ : Fact p.Prime := ⟨hp'.1⟩
    obtain ⟨h₁,h₂⟩ := h.covers p h' B hb hn
    refine ⟨h₁,h₂,fun h₃ => mem_union_left _ ?_⟩
    have ht : 0 ≤ T := by linarith
    have hh : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith [hp'.2])
    have htwo : (2 : ZMod p) ≠ 0 := by
      have e : ((2:ℕ) : ZMod p) ≠ 0 := by
        intro he
        exact hh.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp he))
      exact_mod_cast e
    exact surface_contains (X p) (ha p h') htwo (large_enough hT hp'.2)
      (by positivity) hb hn h₃

/-- Through the full middle-prime range, using just two remaining
configurations. Surface rank-one reduction and counting are internal. -/
theorem through_lower (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p))
    {H C β τ K : ℝ} (hh : 1 < H) (hc : 1 ≤ C) (hb : 0 < β) (ht : 0 ≤ τ)
    (hk : 559872 ≤ K) (hmin : 16 ≤ H^β)
    (ha : ∀ p ∈ P, ∀ x ∈ X p, Balanced x) (hcost : 128 * τ ≤ β/17988) (hp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p ∈ P, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (w : ∀ T : ℝ, H^β ≤ T → T ≤ H^((1499 : ℝ)/1000) →
      ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, T ≤ p ∧ (p : ℝ) < 2*T) →
      Nonempty (LowerPatterns Q X (T^((1 : ℝ)/3+1/35976)) (1/35976) K)) :
    (∑ p ∈ P, ∑ x ∈ X p, (N (L x) (C * H^((1 : ℝ)/2+4*τ)) : ℝ)) / H^8 ≤
      transferenceConstant C (K*(9*K+2)) * H^(-β/35976) := by
  apply through_patterns P X hh hc hb ht (by linarith : 81 ≤ K) hcost hp hP
  intro T h₁ h₂ Q hQ hq
  obtain ⟨h⟩ := w T h₁ h₂ Q hQ hq
  exact ⟨complete (hmin.trans h₁) (fun p m => ⟨hp _ (hQ m),(hq p m).1⟩)
    (fun p m => ha p (hQ m)) hk h⟩

end
end TwoMarked.Incidence.Chart

#print axioms TwoMarked.Incidence.Chart.through_lower
