import OrbitStabilizer
import OrbitTorsion

/-! Bijection from geometric two-torsion to the stabilizer, with a concrete
test on the first projective projection. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K] {a b r s : K}

def inclusion (T : (weier a b r s).toAffine.Point) (ht : T + T = 0) : G K :=
  (realizes_exists ht).choose

theorem inclusion_realizes (T : (weier a b r s).toAffine.Point) (ht : T + T = 0) :
    realizes T (inclusion T ht) :=
  (realizes_exists ht).choose_spec

theorem inclusion_zero (a b r s : K) (ht : (0 : (weier a b r s).toAffine.Point) + 0 = 0) :
    inclusion (0 : (weier a b r s).toAffine.Point) ht = 1 := by
  rcases inclusion_realizes (0 : (weier a b r s).toAffine.Point) ht with
    ⟨_,h⟩ | ⟨x,y,h,h',_⟩
  · exact h
  cases h'

theorem inclusion_some {x y : K} (h : (weier a b r s).toAffine.Nonsingular x y)
    (ht : Point.some x y h + Point.some x y h = 0) :
    shiftAt (B0 a b r s) x (derivAt a r s x y) (inclusion (Point.some x y h) ht) := by
  rcases inclusion_realizes (Point.some x y h) ht with
    ⟨h',_⟩ | ⟨z,w,hzw,h',_,he⟩
  · cases h'
  cases h'
  exact he

variable [CharZero K]

theorem inclusion_injective (T U : (weier a b r s).toAffine.Point)
    (ht : T+T=0) (hu : U+U=0) : inclusion T ht = inclusion U hu → T = U := by
  intro he
  exact (inclusion_realizes T ht).unique (he.symm ▸ inclusion_realizes U hu)

variable [IsAlgClosed K]

theorem inclusion_stabilizer (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    (g : G K) : g • B0 a b r s = B0 a b r s ↔
      ∃ T : (weier a b r s).toAffine.Point, ∃ ht : T+T=0, inclusion T ht = g := by
  constructor
  · intro hg
    let W := MulAction.stabilizer (G K) (B0 a b r s)
    let f : {T : (weier a b r s).toAffine.Point // T + T = 0} → W :=
      fun T => ⟨inclusion T.val T.property,(inclusion_realizes T.val T.property).fixes⟩
    have hW : Nat.card W = 4 := (geometric_orbit hd hr (label_B0 a b r s)).2
    have : Finite W := Nat.finite_of_card_ne_zero (by rw [hW]; decide)
    have hf : Function.Injective f := fun T U he => Subtype.ext
      (inclusion_injective T.val U.val T.property U.property (congrArg Subtype.val he))
    have h := (Nat.bijective_iff_injective_and_card f).mpr ⟨hf,(two_card hd).trans hW.symm⟩
    obtain ⟨T,hT⟩ := h.2 ⟨g,hg⟩
    exact ⟨T.val,T.property,congrArg Subtype.val hT⟩
  · rintro ⟨T,ht,rfl⟩
    exact (inclusion_realizes T ht).fixes

theorem realizes.eq_inclusion (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    {T : (weier a b r s).toAffine.Point} {g : G K} (h : realizes T g)
    (ht : T+T=0) : g = inclusion T ht := by
  obtain ⟨U,hu,rfl⟩ := (inclusion_stabilizer hd hr g).mp h.fixes
  have he := h.unique (inclusion_realizes U hu)
  subst U
  rfl

theorem inclusion_detect (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    {x y : K} (h : (weier a b r s).toAffine.Nonsingular x y)
    (ht : Point.some x y h + Point.some x y h = 0)
    {g : G K} (hg : g • B0 a b r s = B0 a b r s) (hx : atInfinity g x) :
    g = inclusion (Point.some x y h) ht := by
  obtain ⟨T,hT,rfl⟩ := (inclusion_stabilizer hd hr g).mp hg
  rcases T with _|⟨z,w,hzw⟩
  · exact False.elim (hx.ne_one (inclusion_zero _ _ _ _ hT))
  have he := hx.unique (inclusion_some hzw hT).infinity
  subst z
  have h1 := ht
  have h2 := hT
  rw [← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq] at h1 h2
  have H := h1.2
  have J := h2.2
  dsimp [negY] at H J
  have hy : y = w := by linear_combination (H-J)/2
  subst w
  rfl

end TwoMarked.Orbit
