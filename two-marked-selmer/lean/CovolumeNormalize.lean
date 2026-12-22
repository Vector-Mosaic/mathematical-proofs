import CovolumePacket

/-!
# The eight-fold real covering

The three independent determinant magnitudes are removed by positive square
roots. The residual kernel consists precisely of the same eight central
signs that already occur in the integral group.
-/
noncomputable section
open Matrix TwoMarked.Orbit
open scoped MatrixGroups
namespace TwoMarked.Covolume

theorem realCast_injective : Function.Injective realCast := by
  intro g h he
  apply G'.ext
  funext i
  ext j k
  apply (Int.cast_injective (α := ℝ))
  exact congrArg (fun a : G' ℝ => a.val i j k) he

theorem sign_abs (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

theorem sign_of_abs {a : ℝ} (ha : |a| = 1) : ∃ u : ℤˣ, ((u:ℤ):ℝ) = a := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at ha
    exact ⟨1,by simp [ha]⟩
  · rw [abs_of_nonpos h] at ha
    exact ⟨-1,by simp; linarith⟩

theorem packetPoint_abs (x : Packet) (i : Fin 3) :
    |(dets (packetPoint x) i : ℝ)| = 1 := by rw [dets_packet, sign_abs]

theorem packet_of_abs (g : G' ℝ) (hg : ∀ i, |(dets g i : ℝ)| = 1) :
    ∃ x, packetPoint x = g := by
  choose u hu using fun i => sign_of_abs (hg i)
  have h : dets (realCast (step u)) = dets g := by
    funext i
    apply Units.ext
    rw [dets_cast, dets_step, hu]
  let b := stripDet ((realCast (step u))⁻¹ * g) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  exact ⟨(u,b), by simp [packetPoint,b]⟩

theorem dets_center {R : Type} [CommRing R] (u : Units3 R) (i : Fin 3) :
    (dets (center u) i : R) = (u i : R)^2 := by
  rw [dets_apply]
  change ((expand u i.castSucc : R) • (1 : Orbit.Small R)).det = _
  rw [expand_castSucc, det_smul, det_one, Fintype.card_fin, mul_one]

def cover (x : Packet) : G ℝ := project (packetPoint x)

theorem cover_surjective : Function.Surjective cover := by
  intro g
  obtain ⟨r,rfl⟩ := project_surjective g
  have hpos (i : Fin 3) : 0 < |(dets r i : ℝ)| := abs_pos.mpr (dets r i).ne_zero
  let u : Units3 ℝ := fun i =>
    Units.mk0 (Real.sqrt |(dets r i : ℝ)|)⁻¹ (inv_ne_zero (Real.sqrt_pos_of_pos (hpos i)).ne')
  have hu (i : Fin 3) : |(dets (center u * r) i : ℝ)| = 1 := by
    rw [map_mul, Pi.mul_apply, Units.val_mul, dets_center, abs_mul, abs_of_nonneg (sq_nonneg _)]
    change ((Real.sqrt |(dets r i : ℝ)|)⁻¹)^2 * _ = _
    rw [inv_pow, Real.sq_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
  obtain ⟨x,hx⟩ := packet_of_abs _ hu
  exact ⟨x, by rw [cover,hx,map_mul,project_center,one_mul]⟩

theorem realCast_center {u : Signs} {v : Units3 ℝ}
    (h : ∀ i, ((u i : ℤ) : ℝ) = (v i : ℝ)) :
    realCast (center u) = center v := by
  have he : (fun i => ((expand u i : ℤ) : ℝ)) = fun i => (expand v i : ℝ) := by
    apply determined _ (prod_expand v)
    · intro i
      rw [expand_castSucc, expand_castSucc, h]
    · rw [← Int.cast_prod, prod_expand, Int.cast_one]
  apply G'.ext
  funext i
  ext j k
  have ht : ((expand u i : ℤ) : ℝ) = (expand v i : ℝ) := congrFun he i
  change (↑((expand u i : ℤ) * (1 : Orbit.Small ℤ) j k) : ℝ) =
    (expand v i : ℝ) * (1 : Orbit.Small ℝ) j k
  rw [Int.cast_mul, ht]
  simp [Matrix.one_apply]

theorem cover_fibre (x y : Packet) :
    cover y = cover x ↔ ∃ u : Signs, center u • x = y := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := center_ker
      (g := packetPoint y * (packetPoint x)⁻¹) (by rw [map_mul,map_inv,show
        project (packetPoint y) = project (packetPoint x) from h,mul_inv_cancel])
    have he (i : Fin 3) : |(v i : ℝ)| = 1 := by
      have ht : |(v i : ℝ)|^2 = 1 := by
        rw [← abs_pow, ← dets_center, hv, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
          Units.val_mul, Units.val_inv_eq_inv_val, abs_mul, abs_inv, packetPoint_abs,
          packetPoint_abs, inv_one, one_mul]
      nlinarith [abs_nonneg (v i : ℝ)]
    choose u hu using fun i => sign_of_abs (he i)
    exact ⟨u, packetPoint_injective (by rw [packet_smul, realCast_center hu, hv,
      inv_mul_cancel_right])⟩
  · rintro ⟨u,rfl⟩
    rw [cover,packet_smul,map_mul]
    have he := congrArg (G.map (algebraMap ℤ ℝ)) (project_center u)
    rw [G.map_project,map_one] at he
    rw [show project (realCast (center u)) = 1 from he, one_mul]
    rfl

theorem real_lifts (g : G ℝ) : Nat.card {x : Packet // cover x = g} = 8 := by
  obtain ⟨x,rfl⟩ := cover_surjective g
  let f : Signs → {y : Packet // cover y = cover x} :=
    fun u => ⟨center u • x,(cover_fibre _ _).2 ⟨u,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v he
      have H := congrArg (fun y => packetPoint (Subtype.val y)) he
      change packetPoint (center u • x) = packetPoint (center v • x) at H
      rw [packet_smul, packet_smul] at H
      exact center_injective (realCast_injective (mul_right_cancel H))
    · rintro ⟨y,hy⟩
      obtain ⟨u,hu⟩ := (cover_fibre x y).mp hy
      exact ⟨u,Subtype.ext hu⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card]
  decide

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.real_lifts
