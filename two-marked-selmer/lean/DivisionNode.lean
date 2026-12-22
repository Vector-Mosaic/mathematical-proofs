import Division
import DistinguishedChart
import UpperFieldDiscr

/-! # A larger integral lattice at a node

Translate the short cubic to z³+a z²+p d z+p² e. Then
w=(z²+a z+p d)/p satisfies w³−d w²+a e w−p e²=0.
Thus 1,z,w are integral, and their trace discriminant is the original
one divided by p². We never need to compute the full local index.
-/
noncomputable section
open Polynomial NumberField IntermediateField TwoMarked.UpperBound
open scoped NumberField Matrix
namespace TwoMarked.Division

lemma lifted_constant {p : ℕ} [Fact p.Prime] (f : Cubic ℤ)
    (h₂ : (2:ZMod p) ≠ 0) (hb : ¬ (p:ℤ) ∣ f.b)
    (hc : (p:ℤ) ∣ f.c) (hd : (p:ℤ) ∣ f.d) (hΔ : (p:ℤ)^2 ∣ f.discr) :
    (p:ℤ)^2 ∣ f.d := by
  have h : ((f.discr) : ZMod (p^2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rwa [Nat.cast_pow])
  have hz := Nodal.lift_node (p := p)
    (f := ⟨f.a, f.b, f.c, f.d⟩) h₂
    (by rw [map_intCast]; exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb)
    (by rw [map_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc)
    (by rw [map_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)
    (by simpa [Cubic.discr] using h)
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd f.d (p^2)).mp hz

theorem locate {p : ℕ} [Fact p.Prime] (x : Label)
    (h₂ : (2:ZMod p) ≠ 0) (h₃ : (3:ZMod p) ≠ 0)
    (hc : ¬ (p:ℤ) ∣ (model x).c₄) (hΔ : (p:ℤ)^2 ∣ (model x).Δ) :
    ∃ r d e : ℤ, 3*r^2 + (coeff x).1 = p*d ∧
      r^3 + (coeff x).1 * r + (coeff x).2 = (p:ℤ)^2*e := by
  have hm : model x = Nodal.marked x.1 x.2.1 x.2.2.1 x.2.2.2 (third x) := by
    simp only [model, Nodal.marked, third]
    congr 1
    ring
  rw [hm] at hc hΔ
  obtain ⟨u, hb, hc', hd⟩ := Distinguished.find_node _ _ _ _ _ h₂ h₃ hc hΔ
  have hd' := lifted_constant _ h₂ hb hc' hd
    (by rw [Nodal.discr_eq]; exact dvd_mul_of_dvd_right hΔ _)
  obtain ⟨d, hd₁⟩ := hc'
  obtain ⟨e, he₁⟩ := hd'
  refine ⟨36*u+3*x.1^2,324*d,11664*e,?_,?_⟩ <;>
    simp only [coeff,model,WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,Nodal.shifted,third] at hd₁ he₁ ⊢
  · linear_combination 324*hd₁
  · linear_combination 11664*he₁

open scoped Matrix
variable {K : Type} [Field K] [NumberField K]

private theorem generator (p a d e : ℤ) (hp : p ≠ 0)
    {z : K} (hz : z^3 + a*z^2 + p*d*z + p^2*(e:K) = 0) :
    ∃ w : 𝓞 K, (p : K)*w = z^2+a*z+p*d := by
  let w : K := (z^2+a*z+p*d)/p
  have h0 : (p : K) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hw : (p:K)*w = z^2+a*z+p*d := mul_div_cancel₀ _ h0
  have h1 : z*w = -(p:K)*e := by
    apply mul_left_cancel₀ h0
    linear_combination z*hw + hz
  have h2 : w^2 - (d:K)*w = -(e:K)*(z+a) := by
    apply mul_left_cancel₀ h0
    linear_combination w*hw + (z+a)*h1
  let F : Cubic ℤ := ⟨1,-d,a*e,-p*e^2⟩
  have hi : IsIntegral ℤ w := by
    refine ⟨F.toPoly, Cubic.monic_of_a_eq_one (by rfl),?_⟩
    change aeval w F.toPoly = 0
    simp [F, Cubic.toPoly]
    linear_combination w*h2 - (e:K)*h1
  exact ⟨⟨w,hi⟩,hw⟩

private theorem integral_triple {p r d : ℤ} {u : K}
    (hu : IsIntegral ℤ u) (w : 𝓞 K)
    (hw : (p:K)*w = (u-r)^2+3*(r:K)*(u-r)+p*d) :
    ∃ v : Fin 3 → 𝓞 K,
      Algebra.discr ℚ ![1,u,u^2] = (p : ℚ)^2 * Algebra.discr ℤ v := by
  let t : 𝓞 K := ⟨u,hu⟩
  let v : Fin 3 → 𝓞 K := ![1,t,w]
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0;0,1,0;2*r^2-p*d,-r,p]
  let y := (M.map (algebraMap ℤ (𝓞 K))) *ᵥ v
  have hd : M.det = p := by simp [M, Matrix.det_fin_three]
  have hy : (fun i => (y i : K)) = ![1,u,u^2] := by
    funext i
    fin_cases i <;> simp [y,M,v,Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · rfl
    · rw [map_ofNat, show algebraMap (𝓞 K) K t = u from rfl]
      linear_combination hw
  refine ⟨v,?_⟩
  have hh := Algebra.discr_of_matrix_mulVec v M
  rw [hd] at hh
  rw [← hy, ← discr_cast, show Algebra.discr ℤ y = p^2 * Algebra.discr ℤ v from hh]
  push_cast
  rfl

theorem index_at_node (hK : Module.finrank ℚ K = 3) {x : Label} {u : K}
    (hroot : aeval u (poly x).toPoly = 0) (hgen : ℚ⟮u⟯ = ⊤)
    {p : ℕ} [Fact p.Prime] (h₂ : (2:ZMod p) ≠ 0) (h₃ : (3:ZMod p) ≠ 0)
    (hc : ¬ (p:ℤ) ∣ (model x).c₄) (hΔ : (p:ℤ)^2 ∣ (model x).Δ) :
    (p:ℤ)^2 * NumberField.discr K ∣ (poly x).discr := by
  obtain ⟨r,d,e,hd,he⟩ := locate x h₂ h₃ hc hΔ
  have hi : IsIntegral ℤ u := ⟨(poly x).toPoly, Cubic.monic_of_a_eq_one rfl,hroot⟩
  have hu : u^3 + (coeff x).1 * u + (coeff x).2 = 0 :=
    (eval_short x u).symm.trans hroot
  have hd' := congrArg (Int.cast (R := K)) hd
  have he' := congrArg (Int.cast (R := K)) he
  have h0 : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  obtain ⟨w,hw⟩ := generator (p:ℤ) (3*r) d e h0 (z := u-r) (by
    push_cast at hd' he' ⊢
    linear_combination hu - (u-r)*hd' - he')
  rw [Int.cast_mul,Int.cast_ofNat] at hw
  obtain ⟨v,hv⟩ := integral_triple hi w hw
  have hf : (poly x).discr = (p:ℤ)^2 * Algebra.discr ℤ v := by
    apply Int.cast_injective (α := ℚ)
    rw [← power_discr K hK (poly x) rfl u hroot hgen,hv]
    push_cast
    rfl
  rw [hf]
  exact mul_dvd_mul_left _ (discr_dvd K hK v)

theorem node_bound (hK : Module.finrank ℚ K = 3) {x : Label} {u : K}
    (hroot : aeval u (poly x).toPoly = 0) (hgen : ℚ⟮u⟯ = ⊤)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hc : ¬ p ∣ (model x).c₄.natAbs) (hΔ : p^2 ∣ (model x).Δ.natAbs)
    (hn : (model x).Δ ≠ 0) :
    p^2 * (NumberField.discr K).natAbs ≤ 136048896 * (model x).Δ.natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff (2:ℕ) p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff (3:ℕ) p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
  have hd := index_at_node hK hroot hgen h2 h3
    (by simpa [← Int.natAbs_dvd_natAbs] using hc)
    (by simpa [← Int.natAbs_dvd_natAbs] using hΔ)
  rw [discr_eq] at hd
  have h := Int.natAbs_le_of_dvd_ne_zero hd
    (mul_ne_zero (by norm_num) hn)
  simpa [Int.natAbs_mul,Int.natAbs_pow] using h

#print axioms node_bound

end TwoMarked.Division
