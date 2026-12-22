import TransferencePencilCount

/-! # Integral hyperbolic pairs in the orthogonal complement of a nonsingular row -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

theorem dependent (u h k d e : Block) :
    ∃ a b c m n : ℤ, a • u + b • h + c • k + m • d + n • e = 0 ∧
      ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ m = 0 ∧ n = 0) := by
  let f : Fin 5 → Block := ![u,h,k,d,e]
  have h : ¬LinearIndependent ℤ f := by
    intro hi
    have hb := hi.fintype_card_le_finrank
    simp [Block,Module.finrank_pi_fintype] at hb
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  rw [Fin.sum_univ_five] at hg
  refine ⟨g 0,g 1,g 2,g 3,g 4,hg,?_⟩
  rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
  apply hi
  fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄

theorem inner_add (x y z : Block) : inner x (y+z) = inner x y + inner x z := by
  simp only [inner,Pi.add_apply]
  ring

theorem inner_smul (a : ℤ) (x y : Block) : inner x (a • y) = a * inner x y := by
  simp only [inner,Pi.smul_apply,smul_eq_mul]
  ring

theorem inner_sub (x y z : Block) : inner x (y-z) = inner x y - inner x z := by
  simp only [inner,Pi.sub_apply]
  ring

theorem inner_zero (x : Block) : inner x 0 = 0 := by simp [inner]

theorem inner_nondegenerate (x : Block) (h : ∀ y, inner x y = 0) : x = 0 := by
  have h₀ := h ![![0,0],![0,1]]
  have h₁ := h ![![0,0],![1,0]]
  have h₂ := h ![![0,1],![0,0]]
  have h₃ := h ![![1,0],![0,0]]
  simp [inner] at h₀ h₁ h₂ h₃
  funext i j
  fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃

structure Frame (u h k : Block) : Prop where
  pivot : inner u u ≠ 0
  left : inner h u = 0
  right : inner k u = 0
  hh : inner h h = 0
  kk : inner k k = 0
  cross : inner h k ≠ 0

variable {u h k d e : Block} {a b c m n : ℤ}

private theorem zero_coeff {x : Block} (hx : x ≠ 0) (h : a • x = 0) : a = 0 :=
  (smul_eq_zero.mp h).resolve_right hx

theorem Frame.reduce (f : Frame u h k) (hd : inner h d = 0 ∧ inner k d = 0)
    (he : inner h e = 0 ∧ inner k e = 0)
    (ha : a • u + b • h + c • k + m • d + n • e = 0) : b = 0 ∧ c = 0 := by
  have hb := congrArg (inner k) ha
  have hc := congrArg (inner h) ha
  simp only [inner_add,inner_smul,inner_zero,f.left,f.right,f.hh,f.kk,hd.1,hd.2,he.1,he.2,
    inner_symm k h,mul_zero,zero_add,add_zero] at hb hc
  exact ⟨(mul_eq_zero.mp hb).resolve_right f.cross, (mul_eq_zero.mp hc).resolve_right f.cross⟩

theorem Frame.orthogonal (f : Frame u h k) (hu : inner u d = 0)
    (hd : inner h d = 0 ∧ inner k d = 0) (hz : inner d d = 0) : d = 0 := by
  by_contra hn
  apply hn
  apply inner_nondegenerate
  intro e
  by_contra hne
  obtain ⟨a,b,c,m,n,ha,hb⟩ := dependent u h k d e
  have hN : n = 0 := by
    have h₁ := congrArg (inner d) ha
    simp only [inner_add,inner_smul,inner_zero,inner_symm d u,inner_symm d h,inner_symm d k,
      hu,hd.1,hd.2,hz,mul_zero,zero_add] at h₁
    exact (mul_eq_zero.mp h₁).resolve_right hne
  rw [hN,zero_smul] at ha
  obtain ⟨b0,c0⟩ := f.reduce (e:=0) (n:=0) (a:=a) (b:=b) (c:=c) (m:=m) hd ⟨inner_zero _,inner_zero _⟩ (by rw [zero_smul]; exact ha)
  rw [b0,c0,zero_smul,zero_smul,add_zero,add_zero,add_zero] at ha
  have hA : a = 0 := by
    have h₁ := congrArg (inner u) ha
    simp only [inner_add,inner_smul,inner_zero,hu,mul_zero,add_zero] at h₁
    exact (mul_eq_zero.mp h₁).resolve_right f.pivot
  rw [hA,zero_smul,zero_add] at ha
  exact hb ⟨hA,b0,c0,zero_coeff hn ha,hN⟩

theorem Frame.anisotropic (f : Frame u h k) {i j : Fin 2} (hui : u i j ≠ 0)
    (hdi : d i j = 0) (hd : inner h d = 0 ∧ inner k d = 0)
    (hq : inner u u * inner d d = (inner u d)^2) : d = 0 := by
  let E := inner u u • d - inner u d • u
  have h₁ : inner u E = 0 := by
    unfold E
    rw [inner_sub,inner_smul,inner_smul]
    ring
  have h₂ : inner h E = 0 ∧ inner k E = 0 := by
    simp only [E,inner_sub,inner_smul,hd.1,hd.2,f.left,f.right,mul_zero,sub_zero,and_self]
  have h₃ : inner E E = 0 := by
    have h₄ : inner d E = 0 := by
      unfold E
      rw [inner_sub,inner_smul,inner_smul,inner_symm d u,hq,sq,sub_self]
    calc
      _ = inner u u * inner E d - inner u d * inner E u := by
        conv => lhs; arg 2; unfold E
        rw [inner_sub,inner_smul,inner_smul]
      _ = 0 := by rw [inner_symm E d, inner_symm E u,h₁,h₄,mul_zero,mul_zero,sub_zero]
  have h₀ := sub_eq_zero.mp (f.orthogonal h₁ h₂ h₃)
  have h₄ : inner u d = 0 := by
    have h₅ := congrFun (congrFun h₀ i) j
    simp only [Pi.smul_apply,smul_eq_mul,hdi,mul_zero] at h₅
    exact (mul_eq_zero.mp h₅.symm).resolve_right hui
  rw [h₄,zero_smul] at h₀
  exact (smul_eq_zero.mp h₀).resolve_left f.pivot

theorem Frame.line (f : Frame u h k) {i j : Fin 2} (hui : u i j ≠ 0)
    (hdi : d i j = 0) (hei : e i j = 0)
    (hd : inner h d = 0 ∧ inner k d = 0) (he : inner h e = 0 ∧ inner k e = 0) :
    ∃ m n : ℤ, m • d = n • e ∧ ¬ (m = 0 ∧ n = 0) := by
  obtain ⟨a,b,c,m,n,ha,hb⟩ := dependent u h k d e
  obtain ⟨rfl,rfl⟩ := f.reduce hd he ha
  rw [zero_smul,zero_smul,add_zero,add_zero] at ha
  have h₀ := congrFun (congrFun ha i) j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hdi,hei,mul_zero,add_zero] at h₀
  obtain rfl := (mul_eq_zero.mp h₀).resolve_right hui
  rw [zero_smul,zero_add] at ha
  exact ⟨m,-n, by rw [neg_smul,← add_eq_zero_iff_eq_neg]; exact ha,
    fun h' => hb ⟨rfl,rfl,rfl,h'.1,neg_eq_zero.mp h'.2⟩⟩

end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.Frame.anisotropic
