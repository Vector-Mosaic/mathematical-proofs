import ClassBoundDet

/-!
# From short generators to short Weierstrass equations

For β with square norm n², put x = 3 Tr β and γ = 9β − x. Then
Tr γ = 0 and N(x + γ) = (27 n)². As a polynomial in x, this norm is
already monic and depressed. If γ is nonzero then −γ is a primitive
root of the short cubic. If γ = 0, the ideal class is trivial.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound

variable {K : Type*} [Field K] [NumberField K]

def tr (z : 𝓞 K) : ℤ := Algebra.trace ℤ (𝓞 K) z
def nm (z : 𝓞 K) : ℤ := Algebra.norm ℤ z
def shift (z : 𝓞 K) : ℤ := 3 * tr z
def proj (z : 𝓞 K) : 𝓞 K := 9 * z - shift z
def lin (w : 𝓞 K) : ℤ := nm (1+w) - 1 - nm w

omit [NumberField K] in
lemma proj_shift (z : 𝓞 K) : (shift z : 𝓞 K) + proj z = 9*z := by
  unfold proj
  ring

private lemma tr_int (hK : finrank ℚ K = 3) (z : ℤ) : tr (z : 𝓞 K) = 3*z := by
  unfold tr
  simpa [RingOfIntegers.rank,hK] using Algebra.trace_algebraMap (S := 𝓞 K) z

private lemma nm_int (hK : finrank ℚ K = 3) (z : ℤ) : nm (z : 𝓞 K) = z^3 := by
  unfold nm
  simpa [RingOfIntegers.rank,hK] using Algebra.norm_algebraMap (S := 𝓞 K) z

theorem trace_proj (hK : finrank ℚ K = 3) (z : 𝓞 K) :
    Algebra.trace ℤ (𝓞 K) (proj z) = 0 := by
  have hb : Algebra.trace ℤ (𝓞 K) (shift z : 𝓞 K) = 3 * shift z := tr_int hK _
  rw [proj,map_sub,hb,show (9:𝓞 K) * z = (9:ℕ) • z by simp, map_nsmul]
  simp [shift,tr]
  ring

private lemma norm_shift (hK : finrank ℚ K = 3) (z : 𝓞 K) :
    nm ((shift z : 𝓞 K) + proj z) = 27^2 * nm z := by
  have hn : Algebra.norm ℤ (9:𝓞 K) = 27^2 := by
    simpa [nm] using nm_int hK 9
  rw [proj_shift,nm,map_mul,hn,nm]

def root (hK : finrank ℚ K = 3) (w : 𝓞 K) (i : Fin 3) : ℂ := embs hK i (w:K)

lemma trace_eq (hK : finrank ℚ K = 3) (z : 𝓞 K) :
    (tr z:ℂ) = root hK z 0 + root hK z 1 + root hK z 2 := by
  have h := trace_eq_sum_embeddings (K := ℚ) ℂ (x := (z:K))
  rw [← Algebra.coe_trace_int,← Equiv.sum_comp (embs hK),Fin.sum_univ_three] at h
  simpa [tr,root] using h

lemma norm_eq (hK : finrank ℚ K = 3) (z : 𝓞 K) :
    (nm z:ℂ) = root hK z 0 * root hK z 1 * root hK z 2 := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (z:K)
  rw [← Algebra.coe_norm_int,← Equiv.prod_comp (embs hK),Fin.prod_univ_three] at h
  simpa [nm,root] using h

lemma norm_translate (hK : finrank ℚ K = 3) (z : 𝓞 K) (x : ℤ) :
    (nm ((x:𝓞 K) + z):ℂ) =
      (x + root hK z 0) * (x + root hK z 1) * (x + root hK z 2) := by
  have h (i : Fin 3) : root hK ((x:𝓞 K)+z) i = x + root hK z i := by
    unfold root
    change embs hK i (algebraMap (𝓞 K) K ((x:𝓞 K)+z)) = _
    rw [map_add,map_intCast,map_add,map_intCast]
  rw [norm_eq hK,h,h,h]

lemma lin_eq (hK : finrank ℚ K = 3) {w : 𝓞 K} (ht : Algebra.trace ℤ (𝓞 K) w = 0) :
    (lin w:ℂ) = root hK w 0 * root hK w 1 + root hK w 0 * root hK w 2 +
      root hK w 1 * root hK w 2 := by
  have h := (trace_eq hK w).symm
  rw [tr,ht,Int.cast_zero] at h
  have h₁ := norm_translate hK w 1
  rw [Int.cast_one,Int.cast_one] at h₁
  rw [lin,Int.cast_sub,Int.cast_sub,Int.cast_one,h₁,norm_eq hK]
  linear_combination h

lemma norm_cubic (hK : finrank ℚ K = 3) (x : ℤ) {w : 𝓞 K}
    (ht : Algebra.trace ℤ (𝓞 K) w = 0) :
    nm ((x:𝓞 K) + w) = x^3 + lin w * x + nm w := by
  have h := (trace_eq hK w).symm
  rw [tr,ht,Int.cast_zero] at h
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_add,Int.cast_add,Int.cast_pow,Int.cast_mul,norm_translate hK,
    lin_eq hK ht,norm_eq hK]
  linear_combination (x:ℂ)^2 * h

lemma primitive_root (hK : finrank ℚ K = 3) {w : 𝓞 K} (hw : w ≠ 0)
    (ht : Algebra.trace ℤ (𝓞 K) w = 0) :
    ∃ θ : K, θ^3 + (lin w:K)*θ + nm w = 0 ∧ Algebra.adjoin ℚ ({θ}:Set K) = ⊤ := by
  refine ⟨-(w:K), ?_, primitive hK
    (neg_ne_zero.mpr (show (w:K) ≠ 0 from Subtype.coe_ne_coe.mpr hw)) ?_⟩
  · have h := (trace_eq hK w).symm
    rw [tr,ht,Int.cast_zero] at h
    apply (embs hK 0).injective
    rw [map_add,map_add,map_pow,map_mul,map_neg,map_intCast,map_intCast,map_zero (embs hK 0).toRingHom,
      lin_eq hK ht,norm_eq hK]
    rw [show (embs hK 0).toRingHom (w:K) = root hK w 0 by rfl]
    linear_combination -(root hK w 0)^2 * h
  rw [map_neg,trace_coe_zero ht,neg_zero]


theorem on_curve (hK : finrank ℚ K = 3) (z : 𝓞 K) (n : ℤ)
    (hn : Algebra.norm ℤ z = n^2) :
    (27*n)^2 = (shift z)^3 + lin (proj z) * shift z + nm (proj z) := by
  rw [← norm_cubic hK _ (trace_proj hK z),norm_shift hK,mul_pow,nm,hn]

private lemma zero_proj_cube (hK : finrank ℚ K = 3) (z : 𝓞 K) (hp : proj z = 0) :
    z^3 = (nm z : 𝓞 K) := by
  have hs := norm_shift hK z
  rw [hp,add_zero,nm_int hK] at hs
  have he := proj_shift z
  rw [hp,add_zero] at he
  have h := congrArg (fun n : ℤ => (n:𝓞 K)) hs
  simp only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat, he] at h
  apply mul_left_cancel₀ (show (9:𝓞 K)^3 ≠ 0 by norm_num)
  rw [← mul_pow,h]
  norm_num

theorem class_one_of_zero_proj (hK : finrank ℚ K = 3) {z : 𝓞 K} {n : ℤ}
    (hn : Algebra.norm ℤ z = n^2) (hp : proj z = 0)
    {c : TwoClasses K} (hc : Carried c z) : c.val = 1 := by
  have hz : z^3 = (n:𝓞 K)^2 := by
    rw [zero_proj_cube hK z hp,nm,hn,Int.cast_pow]
  obtain ⟨I,hI,hIz⟩ := hc
  have h₃ : (I : Ideal (𝓞 K))^3 = Ideal.span {(n : 𝓞 K)} := by
    apply pow_left_injective (n:=2) (by decide)
    dsimp only
    rw [pow_right_comm,hIz,Ideal.span_singleton_pow,hz,Ideal.span_singleton_pow]
  have hh : ClassGroup.mk0 (I^3) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨n,show (I : Ideal (𝓞 K))^3 = _ from h₃⟩
  have h₂ : c.val^2 = 1 := c.property
  rwa [map_pow,hI,pow_succ c.val 2,h₂,one_mul] at hh

end TwoMarked.ClassBound
