import FieldTailRaw

/-! # The wide entries forced by the field multiplication law -/

noncomputable section
open NumberField TwoMarked.ClassBound
open scoped Classical Real
namespace TwoMarked.FieldTail

/-- A nonzero functional on a field induces a nondegenerate
multiplication pairing. -/
lemma nondegenerate {K : Type} [Field K] [Algebra ℚ K]
    (b : Module.Basis (Fin 3) ℚ K) (f : K →ₗ[ℚ] ℚ)
    (hn : ∃ x, f x ≠ 0) {x : K} (hx : x ≠ 0) :
    ∃ j, f (x*b j) ≠ 0 := by
  by_contra! h
  have he : f.comp (LinearMap.mulLeft ℚ x) = 0 := b.ext h
  obtain ⟨u,hu⟩ := hn
  have h0 : f (x*(u/x)) = 0 := DFunLike.congr_fun he (u/x)
  rw [mul_comm x, div_mul_cancel₀ _ hx] at h0
  exact hu h0

lemma nonempty_block {K : Type} [Field K] [Algebra ℚ K]
    (b : Module.Basis (Fin 3) ℚ K) (f : K →ₗ[ℚ] ℚ)
    (hn : ∃ x, f x ≠ 0) :
    ∃ i : Fin 3, i < 2 ∧ ∃ j : Fin 3, j < 2 ∧ f (b i*b j) ≠ 0 := by
  by_contra! h
  obtain ⟨j,hj⟩ := nondegenerate b f hn (b.ne_zero 0)
  have h0 : f (b 0*b 2) ≠ 0 := by
    fin_cases j
    · exact (hj (h 0 (by decide) 0 (by decide))).elim
    · exact (hj (h 0 (by decide) 1 (by decide))).elim
    · exact hj
  let x := f (b 1*b 2) • b 0 - f (b 0*b 2) • b 1
  have hx : x ≠ 0 := by
    intro hx
    have h1 := congrArg (b.coord 1) hx
    simp [x,Module.Basis.coord_apply,b.repr_self,h0] at h1
  obtain ⟨i,hi⟩ := nondegenerate b f hn hx
  apply hi
  simp only [x,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul]
  by_cases e : i = 2
  · rw [e]
    ring
  · have hlt : i < 2 := by omega
    rw [h 0 (by decide) i hlt, h 1 (by decide) i hlt]
    ring

namespace Raw
variable {K : ℝ} {k : Cubic} {i : TwoClasses k.F} (t : Raw K k i)

def f := (LinearMap.snd ℚ ℚ ℚ).comp t.data.p.p

theorem lower_entry (hK : 0 < K) {i j : Fin 3} (h : t.f (t.data.b i * t.data.b j) ≠ 0) :
    t.b ≤ K * side t.c t.d t.e i * side t.c t.d t.e j := by
  have mem (i) : t.data.b i ∈ t.data.frame.lattice := Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨m,n,he⟩ := t.integral _ (mem i) _ (mem j)
  have hn : n ≠ 0 := by
    change (t.data.p.p _).2 ≠ 0 at h
    simpa only [he,ne_eq,Int.cast_eq_zero] using h
  have hf := (t.estimate (t.data.b i) (t.data.b j)).2
  rw [he] at hf
  simp only [Rat.cast_intCast] at hf
  have hu : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  apply ((one_le_div (zero_lt_one.trans_le (t.ha.trans t.hab))).mp (hu.trans hf)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (t.lengths i) hK.le)
    (t.lengths j) (t.nonneg _) (mul_nonneg hK.le ((t.nonneg _).trans (t.lengths i)))

theorem necessary (hK : 0 < K) : t.b ≤ K * t.c * t.e ∧ t.b ≤ K * t.d * t.d := by
  have hc := zero_lt_one.trans_le t.hc
  have hd := hc.trans_le t.hcd
  have aux (j : Fin 3) (hj : j < 2) : side t.c t.d t.e j ≤ t.d := by
    fin_cases j
    · exact t.hcd
    · exact le_rfl
    · contradiction
  constructor
  · obtain ⟨j,hj⟩ := nondegenerate t.data.b t.f t.snd (t.data.b.ne_zero 0)
    have he : side t.c t.d t.e j ≤ t.e := by
      fin_cases j
      · exact t.hcd.trans t.hde
      · exact t.hde
      · exact le_rfl
    exact (t.lower_entry hK hj).trans (mul_le_mul_of_nonneg_left he (mul_pos hK hc).le)
  · obtain ⟨i,hi,j,hj,h⟩ := nonempty_block t.data.b t.f t.snd
    exact (t.lower_entry hK h).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (aux _ hi) hK.le) (aux _ hj)
      ((t.nonneg _).trans (t.lengths j)) (mul_pos hK hd).le)

end Raw
end TwoMarked.FieldTail
