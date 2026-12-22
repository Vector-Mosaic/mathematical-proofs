import WitnessSolubleQuartic

/-! An affine solution to the binary quartic double cover over the p-adic integers.
Use Hensel on the ordinate at a nonzero square and on the abscissa at a simple root. -/

noncomputable section
open Polynomial
namespace TwoMarked.Witness.Soluble
open QuarticGap hiding eval
variable {p : ℕ} [Fact p.Prime]

lemma mod_zero (a : ℤ_[p]) : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal]
  exact PadicInt.not_isUnit_iff

lemma mod_ne (a : ℤ_[p]) : PadicInt.toZMod a ≠ 0 ↔ ‖a‖ = 1 := by
  rw [ne_eq,mod_zero,not_lt]
  exact ⟨fun h => le_antisymm a.norm_le_one h,fun h => h.ge⟩

lemma lift_simple {f : ℤ_[p][X]} {x : ZMod p} (hx : (f.map PadicInt.toZMod).eval x = 0)
    (hd : (derivative (f.map PadicInt.toZMod)).eval x ≠ 0) :
    ∃ z : ℤ_[p], f.eval z = 0 := by
  obtain ⟨w,rfl⟩ := ZMod.ringHom_surjective PadicInt.toZMod x
  rw [eval_map_apply,mod_zero] at hx
  rw [derivative_map,eval_map_apply,mod_ne] at hd
  have hi : ‖aeval w f‖ < ‖aeval w (derivative f)‖^2 := by
    change ‖f.eval w‖ < ‖(derivative f).eval w‖^2
    rwa [hd,one_pow]
  obtain ⟨z,hz,_⟩ := hensels_lemma hi
  exact ⟨z,hz⟩

theorem lift_ordinate (hp : 17 ≤ p) {a : ℤ_[p]} {y : ZMod p}
    (he : y^2 = PadicInt.toZMod a) (hy : y ≠ 0) :
    ∃ z : ℤ_[p], z^2 = a := by
  let f : ℤ_[p][X] := X^2-C a
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hf : (f.map PadicInt.toZMod).eval y = 0 := by simp [f,he]
  have hd : (derivative (f.map PadicInt.toZMod)).eval y ≠ 0 := by
    simpa [f,one_add_one_eq_two] using mul_ne_zero h₂ hy
  obtain ⟨z,hz⟩ := lift_simple hf hd
  exact ⟨z,by simpa [f,sub_eq_zero] using hz⟩

theorem lift_value (hp : 17 ≤ p) {f : ℤ_[p][X]} (hs : SmoothValue (f.map PadicInt.toZMod)) :
    ∃ x y : ℤ_[p], y^2 = f.eval x := by
  obtain ⟨x,y,he,hn⟩ := hs
  by_cases hy : y = 0
  · have hx : (f.map PadicInt.toZMod).eval x = 0 := by rw [← he,hy]; simp
    obtain ⟨z,hz⟩ := lift_simple hx (hn.resolve_left (not_not.mpr hy))
    exact ⟨z,0,by simp [hz]⟩
  · obtain ⟨w,rfl⟩ := ZMod.ringHom_surjective PadicInt.toZMod x
    rw [eval_map_apply] at he
    exact ⟨w,lift_ordinate hp he hy⟩

theorem lift_chart (hp : 17 ≤ p) {f : Q ℤ_[p]}
    (hs : SmoothValue (chart (f.map PadicInt.toZMod))) :
    ∃ x y : ℤ_[p], y^2 = QuarticGap.eval f x 1 := by
  have e : (chart f).map PadicInt.toZMod = chart (f.map PadicInt.toZMod) := by
    simp [chart,Q.map]
  obtain ⟨x,y,h⟩ := lift_value hp (f := chart f) (e.symm ▸ hs)
  exact ⟨x,y,h.trans (chart_eval f x)⟩

theorem good (hp : 17 ≤ p) {f : Q ℤ_[p]} (hd : ‖disc f‖ = 1) :
    ∃ x y : ℤ_[p], y^2 = QuarticGap.eval f x 1 := by
  apply lift_chart hp
  apply good_field hp
  rwa [← map_disc,mod_ne]

theorem nodal (hp : 17 ≤ p) {f : Q ℤ_[p]} (ha : ‖f.a‖ < 1) (hb : ‖f.b‖ < 1)
    (hc : ‖f.c‖ = 1) (hd : ‖f.d^2-4*f.c*f.e‖ = 1) :
    ∃ x y : ℤ_[p], y^2 = QuarticGap.eval f x 1 := by
  apply lift_chart hp
  apply nodal_field hp ((mod_zero _).mpr ha) ((mod_zero _).mpr hb) ((mod_ne _).mpr hc)
  simpa only [Q.map,map_sub,map_pow,map_mul,map_ofNat] using (mod_ne _).mpr hd

#print axioms good
#print axioms nodal
end TwoMarked.Witness.Soluble
