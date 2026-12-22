import OrbitTranslation

/-! The transporter cocycle and Galois invariance of a point on the
original cover, checked with actual weighted coordinates. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit.Cover
variable {K : Type} [Field K] {a b r s : K}

theorem change_encode (φ : K →+* K) (ha : φ a = a) (hb : φ b = b)
    (ρ : (weier a b r s).toAffine.Point →+ (weier a b r s).toAffine.Point)
    (hρ : ∀ x y, ∀ h : (weier a b r s).toAffine.Nonsingular x y,
      ∃ h', ρ (.some x y h) = .some (φ x) (φ y) h')
    (P : (weier a b r s).toAffine.Point) : change φ (encode P) = encode (ρ P) := by
  rcases P with _|⟨x,y,h⟩
  · change change φ (encode (0 : (weier a b r s).toAffine.Point)) = encode (ρ 0)
    rw [map_zero]
    apply raw_ext
    · funext i
      fin_cases i <;> simp [change,encode]
    exact map_zero φ
  obtain ⟨_,he⟩ := hρ x y h
  rw [he]
  apply raw_ext
  · funext i
    fin_cases i <;> simp [change,encode]
  simp only [change,encode,map_mul,map_add,map_ofNat,ha,hb]

theorem fixed_iff [CharZero K] (φ : K →+* K)
    {P U T : (weier a b r s).toAffine.Point}
    (he : change φ (encode P) = encode U) (ht : T+T=0)
    {f : G' K} (h : G.map φ (project f) = project f * inclusion T ht)
    {q : Raw K} (hq : equiv (pull (f.val 0) q) (encode P)) :
    equiv (change φ q) q ↔ T = U - P := by
  let d := G'.map φ f
  have ha : equiv (pull (d.val 0) (change φ q)) (encode U) := by
    have hh := hq.map φ
    rw [change_pull,he] at hh
    exact hh
  obtain ⟨l,hl⟩ := project_surjective (inclusion T ht)
  have hd : project d = project (f*l) := by
    rw [map_mul,hl,← h,G.map_project]
  have hb : equiv (pull (d.val 0) q) (encode (P+T)) := by
    apply (pull_project hd q).trans
    rw [G'.val_mul,Pi.mul_apply,pull_mul]
    exact (hq.pull_by _).trans (pull_inclusion T ht l hl P)
  constructor
  · intro hh
    have eq := encode_unique ((ha.symm.trans (hh.pull_by _)).trans hb)
    rw [eq,add_sub_cancel_left]
  intro ht'
  have eq : P+T=U := by rw [ht',add_comm,sub_add_cancel]
  rw [eq] at hb
  exact (ha.trans hb.symm).pull_cancel (d.isUnit_det 0)

end TwoMarked.Orbit.Cover
