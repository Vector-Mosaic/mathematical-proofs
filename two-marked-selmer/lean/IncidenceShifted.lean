import IncidenceShiftCount
import IncidenceTriple

/-! # Counting all shifted pencils at the small flag radius -/
namespace TwoMarked.Incidence.Chart
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.GeometricSieve
open scoped Classical
noncomputable section
namespace Shift

def accidental (r : ℝ) (p : ℕ) (X : Finset (Flag p)) :=
  shiftedBox r p X \ exceptional r

def test (B : Tensor) (i : Step × Fin 5) : ℤ := residue (blocks i.1 B) i.2

theorem accidental_test {p : ℕ} [Fact p.Prime] {B : Tensor} {r : ℝ}
    {x y : Flag p} (hx : B ∈ A x) (hy : B ∈ A y) (h : fullCase B x y)
    (h₂ : (2:ZMod p) ≠ 0) (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2)
    (hr' : 1 ≤ r) (hB : B ∈ cube 16 ⌊r⌋₊) (hn : B ∉ exceptional r) :
    ∃ i, (p:ℤ) ∣ test B i ∧ test B i ≠ 0 ∧ |(test B i : ℝ)| ≤ 167772160*r^8 := by
  have hb := boxsize (by linarith : 0 ≤ r) hB
  rcases select hx hy h h₂ with hs | ⟨s,hs⟩
  · exfalso
    apply hn
    apply mem_union_left
    obtain ⟨D,hd,hm⟩ := split_minor hx hy h.1 hs
    have ht := integer_minor hb hr D hm
    have hn' : B ≠ 0 := by
      obtain ⟨i,j,k,l,_,he⟩ := h.2.2.1
      intro hzero
      simp [hzero,edge,value] at he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn'
    obtain ⟨a,rfl⟩ := index.surjective i
    exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨mem_univ _,hd⟩,
      mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hB,ht,hi⟩⟩⟩
  rcases detect hs with hg|⟨i,hd,hi⟩
  · exact False.elim (hn (mem_union_right _ (mem_biUnion.mpr
      ⟨s,mem_univ _,mem_filter.mpr ⟨hB,hg⟩⟩)))
  exact ⟨(s,i),hd,hi,residue_size hr' hb s i⟩

theorem accidental_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p)),
      1048576 ≤ T → (∀ p ∈ P, p.Prime ∧ T ≤ p) →
      let r := T^((1:ℝ)/3+1/35976)
      2 ≤ r → (∑ p ∈ P, ((accidental r p (X p)).card:ℝ)) ≤ C * r^13 := by
  obtain ⟨J,hJ,maps,hmap⟩ := triple_chart
  obtain ⟨C,hC,h⟩ := chart_sum (d:=12) (k:=4) maps (fun _ => 1)
    (fun _ => one_ne_zero) (by decide) (Step × Fin 5) 167772160 8
  refine ⟨C,hC,?_⟩
  intro T P X hT hp r hr
  have ht : 1 < T := by linarith
  have hP (p) (hm : p ∈ P) : p.Prime ∧ r < p := by
    refine ⟨(hp p hm).1,lt_of_lt_of_le ?_ (hp p hm).2⟩
    exact (Real.rpow_lt_rpow_of_exponent_lt ht (by norm_num :
      (1:ℝ)/3+1/35976 < 1)).trans_eq (Real.rpow_one T)
  apply h r hr test P _ hP
  intro p hm B hB
  obtain ⟨hB,hn⟩ := mem_sdiff.mp hB
  obtain ⟨hb,hp',x,_,y,_,hx,hy,hf⟩ := mem_filter.mp hB
  have hp₂ : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith [(hp p hm).2])
  have h₂ : (2:ZMod p) ≠ 0 := by
    have he : ((2:ℕ):ZMod p) ≠ 0 := by
      intro e
      exact hp₂.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    exact_mod_cast he
  obtain ⟨z,hz,hxz,hyz⟩ := hf.2.1
  have hs : 8*(2*r)^2 < ((p : ℝ)^((49 : ℝ)/100))^2 := large_scale hT (hp p hm).2
  obtain ⟨i,hi,hu,hsize⟩ := accidental_test hx hy hf h₂
    (r:=r) (by nlinarith only [hs,sq_nonneg r]) (by linarith) hb hn
  exact ⟨boxsize (by linarith : 0 ≤ r) hb,hmap hx hy hz hf.1 hxz hyz,
    i,hi,hu,by simpa using hsize⟩

end Shift

theorem shifted_cover :
    ∃ A : ℝ, 0 < A ∧ ∀ (T K : ℝ) (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p)),
      1048576 ≤ T → A ≤ K → (∀ p ∈ P, p.Prime ∧ T ≤ p) →
      let r := T^((1:ℝ)/3+1/35976)
      ∃ g : Cover P r (1/35976) K 10, captured g (fun p => shiftedBox r p (X p)) := by
  obtain ⟨C,hC,hc⟩ := Shift.exceptional_bound
  obtain ⟨D,hD,hd⟩ := Shift.accidental_bound
  refine ⟨C + D,by positivity,?_⟩
  intro T K P X hT hK hp r
  have ht : 1 < T := by linarith
  have ht' : 0 ≤ T := by linarith
  have hr : 2 ≤ r := by
    have he : (2:ℝ) ≤ T^((1:ℝ)/4) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
      rw [← Real.rpow_mul_natCast ht',show (1:ℝ)/4 * ↑(4:ℕ) = 1 by norm_num,Real.rpow_one]
      norm_num
      linarith
    exact he.trans (Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num))
  have hr' : 0 < r := by linarith
  have hk : C ≤ K := by linarith
  have hk' : D ≤ K := by linarith
  have he : ((Shift.exceptional r).card:ℝ) ≤ K * r^10 * r^((1:ℝ)/35976) :=
    (hc r (by linarith)).trans (by gcongr)
  have hf : (∑ p ∈ P, ((Shift.accidental r p (X p)).card:ℝ)) ≤ K * r^13 :=
    (hd T P X hT hp hr).trans (by gcongr)
  refine ⟨⟨_,_,he,hf⟩,?_⟩
  intro p _ B hB
  by_cases h : B ∈ Shift.exceptional r
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_sdiff.mpr ⟨hB,h⟩)

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.shifted_cover
