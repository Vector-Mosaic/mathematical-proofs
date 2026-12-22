import OrbitSignAction

/-! Count the stabilizer in the effective fourfold action. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K]

theorem frame_bijective {B V : Mat K} (hb : B.det ≠ 0) (hd : V.det = 1) :
    Function.Bijective (inFrame B V) := by
  have hv : IsUnit V.det := hd.symm ▸ isUnit_one
  have hm : IsUnit (B*V).det := by rw [det_mul,hd,mul_one]; exact isUnit_iff_ne_zero.mpr hb
  let f := fun X => (B*V)⁻¹ * (X * V)
  have hl : Function.LeftInverse f (inFrame B V) := by
    intro X
    dsimp only [f,inFrame]
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ hv,Matrix.nonsing_inv_mul_cancel_left _ _ hm]
  have hr : Function.RightInverse f (inFrame B V) := by
    intro X
    dsimp only [f,inFrame]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hm, Matrix.mul_nonsing_inv_cancel_right _ _ hv]
  exact ⟨hl.injective,hr.surjective⟩

theorem signs_faithful {B V : Mat K} {g f : G K} {s : Fin 4 → K}
    (hb : B.det ≠ 0) (hd : V.det = 1) (hg : signsAct B V s g) (hf : signsAct B V s f) :
    g = f := by
  apply Subtype.ext
  apply Equiv.ext
  intro X
  change g • X = f • X
  obtain ⟨Y,rfl⟩ := (frame_bijective hb hd).2 X
  rw [hg,hf]

variable [CharZero K]

theorem sign_injective : Function.Injective (sign K) := by
  intro a b
  cases a <;> cases b <;> norm_num [sign]

theorem code_injective {B V : Mat K} {g : G K} {p q : Bool × Bool}
    (hb : B.det ≠ 0) (hd : V.det = 1)
    (hp : signsAct B V (codes K p) g) (hq : signsAct B V (codes K q) g) : p = q := by
  have eq (i : Fin 4) : codes K p i = codes K q i := by
    let X : Mat K := Matrix.single 0 i 1
    have h := (frame_bijective hb hd).1 ((hp X).symm.trans (hq X))
    have he : ∀ r, codes K r 0 = 1 := fun _ => rfl
    simpa only [mul_diagonal,diagonal_mul,he,X,single_apply_same,one_mul] using
      congrArg (fun Y : Mat K => Y 0 i) h
  exact Prod.ext (sign_injective (eq 1)) (sign_injective (eq 2))

theorem signs_equivalence [IsAlgClosed K] {B V : Mat K} {e : Fin 4 → K}
    (hb : B.det ≠ 0) (hv : Vᵀ*J*V = 1) (hd : V.det = 1)
    (he : gram B * V = V * diagonal e) (hi : Function.Injective e) :
    ∃ f : (Bool × Bool) ≃ MulAction.stabilizer (G K) B,
      ∀ p, signsAct B V (codes K p) (f p).val := by
  have h (p : Bool × Bool) :
      ∃ g : MulAction.stabilizer (G K) B, signsAct B V (codes K p) g.val := by
    obtain ⟨hs,ht⟩ := codes_valid (K := K) p
    obtain ⟨g,hg,hg'⟩ := signs_occurs hb hv hd he hs ht
    exact ⟨⟨g,hg⟩,hg'⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro p q hpq
    exact code_injective hb hd (hf p) (by rw [hpq]; exact hf q)
  have hsur : Function.Surjective f := by
    intro g
    obtain ⟨s,hs,ht,ha⟩ := raw_signs hv hd he hi (g := g.val) g.property
    obtain ⟨p,hp⟩ := signs_codes hs ht ha
    exact ⟨p,Subtype.ext (signs_faithful hb hd (hf p) hp)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsur⟩, hf⟩

variable [IsAlgClosed K]

theorem stabilizer_card {B : Mat K} (hb : B.det ≠ 0) (hs : (gram B).charpoly.Separable) :
    Nat.card (MulAction.stabilizer (G K) B) = 4 := by
  obtain ⟨e,hi,hr⟩ := root_order (gram B) hs
  obtain ⟨V,hv,hd,he⟩ := normalized_frame B e hi hr
  obtain ⟨f,_⟩ := signs_equivalence hb hv hd he hi
  rw [← Nat.card_congr f]
  simp [Nat.card_eq_fintype_card]

/-- Geometric transitivity and cardinality together on the exact regular locus. -/
theorem geometric_orbit {B : Mat K} {a b r s : K} (hd : (weier a b r s).Δ ≠ 0)
    (hr : r + 2*s ≠ 0) (hb : label B = (a,b,r,s)) :
    (∃ g : G K, g • B0 a b r s = B) ∧ Nat.card (MulAction.stabilizer (G K) B) = 4 := by
  obtain ⟨hh,hg⟩ := fiber_eq.mp hb
  refine ⟨(smooth_fiber hd hr).mp hb,stabilizer_card (hh ▸ hr) ?_⟩
  rw [hg]
  exact quartic_separable a b r s hd

end TwoMarked.Orbit
