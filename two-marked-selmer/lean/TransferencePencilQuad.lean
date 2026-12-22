import TransferencePencilGram

/-! # Integer fibres on the Gram quadrics

On an affine line three distinct zeros would force the direction
to be isotropic for the quadratic part. -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

def quad (u : Block) (l : ℤ) (x : Block) :=
  inner u u * inner x x - (inner u x-l)^2

def linear (u : Block) (l : ℤ) (x d : Block) :=
  2 * ((inner u x-l)*inner u d - inner u u * inner x d)

variable {u x y z d e h k : Block} {l m n : ℤ}

theorem quad_smul (u x : Block) (m : ℤ) : quad u 0 (m • x) = m^2 * quad u 0 x := by
  rw [quad,quad,inner_smul,inner_smul,inner_symm (m • x) x,inner_smul]
  ring

theorem linear_smul (u x d : Block) (l m : ℤ) :
    linear u l x (m • d) = m * linear u l x d := by
  simp only [linear,inner_smul]
  ring

theorem difference (h : quad u l x = 0) (h' : quad u l (x+d) = 0) :
    quad u 0 d = linear u l x d := by
  simp only [quad,linear,inner_add] at h h' ⊢
  rw [inner_symm (x+d) x, inner_symm (x+d) d, inner_add, inner_add,inner_symm d x] at h'
  linear_combination h' - h

theorem isotropic (hx : quad u l x = 0) (hd : quad u l (x+d) = 0) (he : quad u l (x+e) = 0)
    (he' : e ≠ 0) (hne : d ≠ e)
    (h : m • d = n • e) (h' : ¬ (m = 0 ∧ n = 0)) : inner u u * inner d d = (inner u d)^2 := by
  have hm : m ≠ 0 := by
    intro hm
    rw [hm,zero_smul] at h
    exact h' ⟨hm,(smul_eq_zero.mp h.symm).resolve_right he'⟩
  have hn : m-n ≠ 0 := by
    intro hn
    rw [← sub_eq_zero,← sub_eq_zero.mp hn,← smul_sub] at h
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hm))
  have h₁ := congrArg (quad u 0) h
  rw [quad_smul,quad_smul] at h₁
  have h₂ := congrArg (linear u l x) h
  rw [linear_smul,linear_smul,← difference hx hd,← difference hx he] at h₂
  have hz : quad u 0 d = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hm hn)
    linear_combination h₁ - n*h₂
  rw [quad,sub_zero,sub_eq_zero] at hz
  exact hz

theorem quad_card (S : Finset Block) (P : Block → Prop)
    (hq : ∀ x ∈ S, quad u l x = 0)
    (hd : ∀ x ∈ S, ∀ y ∈ S, P (y-x))
    (hl : ∀ d e, P d → P e → ∃ m n : ℤ, m • d = n • e ∧ ¬ (m = 0 ∧ n = 0))
    (ha : ∀ d, P d → inner u u * inner d d = (inner u d)^2 → d = 0) :
    (S.card : ℝ) ≤ 2 := by
  suffices S.card ≤ 2 by exact_mod_cast this
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
  have hd' := hd x hx y hy
  have he' := hd x hx z hz
  obtain ⟨_,_,h₁,h₂⟩ := hl _ _ hd' he'
  have h₃ : quad u l (x+(y-x)) = 0 := by rw [add_sub_cancel,hq y hy]
  have h₄ : quad u l (x+(z-x)) = 0 := by rw [add_sub_cancel,hq z hz]
  have h₅ := isotropic (hq x hx) h₃ h₄ (sub_ne_zero.mpr (Ne.symm hxz))
    (fun h' => hyz (sub_left_inj.mp h')) h₁ h₂
  exact hxy (sub_eq_zero.mp (ha _ hd' h₅)).symm

theorem Frame.bound (f : Frame u h k) {r : ℝ} (hr : 1 ≤ r)
    (S : Finset Block) (hb : ∀ x ∈ S, Bounded r x)
    (hq : ∀ x ∈ S, quad u l x = 0)
    (hc : ∀ x ∈ S, ∀ y ∈ S, inner h x = inner h y ∧ inner k x = inner k y) :
    (S.card:ℝ) ≤ 6*r := by
  have hu : u ≠ 0 := fun e => f.pivot (by rw [e,inner_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  have hh : u i j ≠ 0 := hj
  have he (x) (hx : x ∈ S) : ∃ b ∈ segment r, x i j = b :=
    ⟨x i j,mem_segment.mpr (hb _ hx i j),rfl⟩
  have hs := mul_le_mul_of_nonneg_right (segment_size hr) (by norm_num : (0:ℝ) ≤ 2)
  apply le_trans _ (hs.trans_eq (by ring : 3*r*2 = 6*r))
  apply cover S _ (fun a x => x i j = a) he
  intro a _ T ht ha
  apply quad_card T (fun d => d i j = 0 ∧ inner h d = 0 ∧ inner k d = 0)
    (fun x hx => hq x (ht hx))
  · intro x hx y hy
    obtain ⟨h₁,h₂⟩ := hc y (ht hy) x (ht hx)
    simp only [Pi.sub_apply,ha _ hx,ha _ hy,inner_sub,h₁,h₂,sub_self,and_self]
  · exact fun _ _ hd he => f.line hh hd.1 he.1 hd.2 he.2
  exact fun _ hd hq => f.anisotropic hh hd.1 hd.2 hq

end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.Frame.bound
