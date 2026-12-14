import QRFirst
import QRRotate
import QRSah
import KDPrime
import KDLoc

/-!
# Translating into the two conjugation eigenspaces

Over the torsion kernel, the two maps are ordinary translations. The
one with twisting character needs to be seen in the opposite eigenspace.
The inertia witness for it has zero translation on rational divisions.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve

def Quiet (E : ShortCurve) (m : ℕ) (g : GQ) : Prop :=
  ∀ X : Tate.Points E.model, m • X = 0 → Tate.act E.model g X = X

variable {E : ShortCurve} {m : ℕ} {g h : GQ}

theorem Quiet.mul (a : Quiet E m g) (b : Quiet E m h) : Quiet E m (g*h) := by
  intro X hX
  rw [Tate.act_mul,b _ hX,a _ hX]

theorem Quiet.conj (u : GQ) (a : Quiet E m g) : Quiet E m (u*g*u⁻¹) := by
  intro X hX
  rw [mul_assoc,Tate.act_mul,Tate.act_mul,
    a _ (by rw [← map_nsmul,hX,map_zero]),← Tate.act_mul,mul_inv_cancel]
  exact WeierstrassCurve.Affine.Point.map_id X

theorem Quiet.pow (a : Quiet E m g) (n : ℕ) : Quiet E m (g^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun X _ => WeierstrassCurve.Affine.Point.map_id X
  | succ n ih => rw [pow_succ]; exact ih.mul a

theorem Quiet.ccsq (a : Quiet E m g) : Quiet E m (cc*g*(cc*g)) := by
  have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
  have hc' := inv_eq_of_mul_eq_one_right hc
  rw [← mul_assoc]
  exact ((show Quiet E m (cc * g * cc) by simpa only [hc'] using a.conj cc)).mul a

variable {χ : GQ →* ℤˣ} {z : GQ → Tate.Points E.model}

structure TestMap (E : ShortCurve) (m : ℕ) (χ : GQ →* ℤˣ)
    (z : GQ → Tate.Points E.model) : Prop where
  cocycle : ∀ g h, z (g*h) = z g + (χ g : ℤ) • Tate.act E.model g (z h)
  torsion : ∀ g, m • z g = 0

namespace TestMap

theorem conjugate (f : TestMap E m χ z) (a : Quiet E m g) (hg : χ g = 1) (u : GQ) :
    z (u*g*u⁻¹) = (χ u : ℤ) • Tate.act E.model u (z g) := by
  have he := f.cocycle (u*g*u⁻¹) u
  rw [inv_mul_cancel_right, f.cocycle, a.conj u _ (f.torsion u),
    map_mul, map_mul, map_inv, hg, mul_one, mul_inv_cancel, Units.val_one, one_zsmul] at he
  exact add_right_cancel (he.symm.trans (add_comm _ _))

theorem conjugate_order (f : TestMap E m χ z) (a : Quiet E m g) (hg : χ g = 1) (u : GQ) :
    addOrderOf (z (u*g*u⁻¹)) = addOrderOf (z g) := by
  rw [f.conjugate a hg]
  rcases Int.units_eq_one_or (χ u) with h|h <;> simp [h]

theorem shift (f : TestMap E m χ z) (a : Quiet E m g) (hg : χ g = 1) :
    z (g*h) = z g + z h := by
  rw [f.cocycle, hg, Units.val_one,one_zsmul,a _ (f.torsion h)]

theorem norm (f : TestMap E m χ z) (a : Quiet E m g) (hg : χ g = 1) :
    z (cc*g*(cc*g)) = z g + (χ cc : ℤ) • Tate.act E.model cc (z g) := by
  have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
  have hc' := inv_eq_of_mul_eq_one_right hc
  have h1 := f.conjugate a hg cc
  rw [← mul_assoc, show cc*g*cc = cc*g*cc⁻¹ by rw [hc']]
  rw [f.shift (a.conj cc) (by rw [map_mul,map_mul,map_inv,hg,mul_one,mul_inv_cancel]), h1,add_comm]

theorem norm_mul (f : TestMap E m χ z) (a : Quiet E m g) (hg : χ g = 1)
    (b : Quiet E m h) (hh : χ h = 1) :
    z (cc*(g*h)*(cc*(g*h))) = z (cc*g*(cc*g)) + z (cc*h*(cc*h)) := by
  rw [f.norm (a.mul b) (by rw [map_mul,hg,hh,one_mul]),f.norm a hg,f.norm b hh,
    f.shift a hg,map_add,zsmul_add]
  abel

theorem pow (f : TestMap E m χ z) (a : Quiet E m g) (hg : χ g = 1) (n : ℕ) :
    z (g ^ n) = n • z g := by
  induction n with
  | zero =>
    have hz := f.cocycle 1 1
    rw [mul_one,map_one,Units.val_one,one_zsmul,show Tate.act E.model 1 (z 1) = z 1 from
      WeierstrassCurve.Affine.Point.map_id _] at hz
    rw [pow_zero,zero_nsmul]
    exact add_left_cancel (show z 1 + z 1 = z 1 + 0 by rw [add_zero, ← hz])
  | succ n ih => rw [pow_succ',f.shift a hg,ih,add_smul,one_smul,add_comm]

end TestMap

def rationalCocycle (E : ShortCurve) (T : Tate.Points E.model) (g : GQ) : Tate.Points E.model :=
  Tate.act E.model g T - T

theorem rational_test {T : Tate.Points E.model} {R : E.model.toAffine.Point}
    (hT : m • T = Tate.rational E.model R) : TestMap E m 1 (rationalCocycle E T) := by
  refine ⟨?_,kummer_torsion E.model m R T hT⟩
  intro x y
  simp only [rationalCocycle,Tate.act_mul,MonoidHom.one_apply,Units.val_one,one_zsmul,map_sub]
  abel

theorem TestMap.project {j : ℕ} (f : TestMap E (2^j) χ z)
    {H : Subgroup GQ} [H.Normal] (hχ : ∀ h : H, χ h = 1)
    (hg : g ∈ H) (a : Quiet E (2^j) g) :
    ∃ u : GQ, addOrderOf (z g) ∣
      32 * addOrderOf (z (cc * (u*g*u⁻¹) * (cc * (u*g*u⁻¹)))) := by
  obtain ⟨u,hu⟩ := rotate_bound E j _ (f.torsion g) (χ cc)
  refine ⟨u,?_⟩
  rw [f.norm (a.conj u) (hχ ⟨_,(inferInstance : H.Normal).conj_mem g hg u⟩),
    f.conjugate a (hχ ⟨g,hg⟩),map_zsmul,smul_comm (χ cc : ℤ),← zsmul_add]
  rcases Int.units_eq_one_or (χ u) with he|he <;> simpa only [he, Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul, addOrderOf_neg] using hu

theorem order_pair {A : Type*} [AddCommGroup A] {j : ℕ} (x y : A)
    (hx : (2^j : ℕ) • x = 0) (hy : (2^j : ℕ) • y = 0) :
    addOrderOf y ∣ addOrderOf x ∨ addOrderOf y ∣ addOrderOf (x+y) := by
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (2^j : ℕ) • (x+y) = 0 by rw [smul_add,hx,hy,zero_add]))
  rcases le_total r s with h|h
  · right
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf x ∣ addOrderOf (x+y) by
      rw [hr,hs]; exact pow_dvd_pow _ h)
    have ha := addOrderOf_nsmul_eq_zero (x+y)
    rw [smul_add,hd,zero_add] at ha
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  left
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf (x+y) ∣ addOrderOf x by
    rw [hr,hs]; exact pow_dvd_pow _ h)
  rw [smul_add,addOrderOf_nsmul_eq_zero,zero_add] at hd
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd


/-- A rational division translation seen by the square of an element
in the conjugation coset, uniformly in all integral linear combinations. -/
theorem rational_probes (E : ShortCurve) (H : Subgroup GQ) [H.Normal] [H.FiniteIndex] :
    ∃ D : ℕ, 0 < D ∧ ∀ (j : ℕ) (R : E.model.toAffine.Point)
      (T : Tate.Points E.model), (2 ^ j : ℕ) • T = Tate.rational E.model R →
      ∀ θ : E.model.toAffine.Point →+ ℤ, ∃ x ∈ H, Quiet E (2^j) x ∧
      (2 ^ j ∣ D * (θ R).natAbs * addOrderOf (rationalCocycle E T (cc*x*(cc*x)))) := by
  obtain ⟨C,hC,h⟩ := sah_translation E
  have hpos : 0 < H.index := Subgroup.index_pos
  refine ⟨C * H.index * 32, by positivity, ?_⟩
  intro j R T hT θ
  obtain ⟨g,hg,hd⟩ := h j R T hT θ
  change Quiet E (2^j) g at hg
  let f := rational_test hT
  have hm := H.pow_index_mem g
  obtain ⟨u,hu⟩ := f.project (fun _ : H => rfl) hm (hg.pow _)
  refine ⟨_,(inferInstance : H.Normal).conj_mem _ hm u,(hg.pow _).conj u,?_⟩
  apply hd.trans
  rw [show ∀ x, C * H.index * 32 * (θ R).natAbs * x =
    C * ((θ R).natAbs * (H.index * (32 * x))) by intro; ring]
  apply Nat.mul_dvd_mul_left
  apply Nat.mul_dvd_mul_left
  apply dvd_trans _ (Nat.mul_dvd_mul_left H.index hu)
  change addOrderOf (rationalCocycle E T g) ∣ _
  rw [f.pow hg rfl,addOrderOf_dvd_iff_nsmul_eq_zero,Nat.mul_comm,mul_smul,addOrderOf_nsmul_eq_zero]

theorem TestMap.join {j : ℕ} {H : Subgroup GQ} [H.Normal]
    (hχ : ∀ h : H, χ h = 1)
    (f : TestMap E (2^j) χ z)
    {a : GQ → Tate.Points E.model} (r : TestMap E (2^j) 1 a)
    {x y : GQ} (hx : x ∈ H) (qx : Quiet E (2^j) x)
    (hy : y ∈ H) (qy : Quiet E (2^j) y) (hya : a y = 0) :
    ∃ t ∈ H, Quiet E (2^j) t ∧
      a (cc*t*(cc*t)) = a (cc*x*(cc*x)) ∧
      addOrderOf (z y) ∣ 32 * addOrderOf (z (cc*t*(cc*t))) := by
  obtain ⟨u,hu⟩ := f.project hχ hy qy
  let v := u*y*u⁻¹
  have hv := (inferInstance : H.Normal).conj_mem _ hy u
  have hv' : a (cc*v*(cc*v)) = 0 := by
    rw [r.norm (qy.conj u) rfl,r.conjugate qy rfl,hya]
    simp
  rcases order_pair (z (cc*x*(cc*x))) (z (cc*v*(cc*v))) (f.torsion _) (f.torsion _) with h|h
  · exact ⟨x,hx,qx,rfl,hu.trans (Nat.mul_dvd_mul_left _ h)⟩
  refine ⟨x*v,H.mul_mem hx hv,qx.mul (qy.conj u),?_,?_⟩
  · rw [r.norm_mul qx rfl (qy.conj u) rfl,hv',add_zero]
  · rw [f.norm_mul qx (hχ ⟨_,hx⟩) (qy.conj u) (hχ ⟨_,hv⟩)]
    exact hu.trans (Nat.mul_dvd_mul_left _ h)

#print axioms rational_probes
#print axioms TestMap.join
end PrimeTwists.Descent
