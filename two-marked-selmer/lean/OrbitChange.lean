import OrbitInclusion

/-! Naturality of the torsion inclusion under coefficient extension. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit

theorem map_B0 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b r s : R) :
    f.mapMatrix (B0 a b r s) = B0 (f a) (f b) (f r) (f s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B0]

variable {K L : Type} [Field K] [Field L] {a b r s : K} {w x y z : L}

theorem atInfinity.map {g : G K} {u : K} (f : K →+* L) (h : atInfinity g u) :
    atInfinity (G.map f g) (f u) := by
  obtain ⟨d,rfl,hd,he⟩ := h
  refine ⟨G'.map f d, (G.map_project f d).symm, ?_, ?_⟩
  · exact (map_ne_zero f).mpr hd
  · change f (d.val 0 1 1) = f u * f (d.val 0 1 0)
    rw [he,map_mul]

theorem inclusion_map [CharZero L] [IsAlgClosed L]
    (f : K →+* L) (hd : (weier w x y z).Δ ≠ 0) (hr : y + 2*z ≠ 0)
    (hb : f.mapMatrix (B0 a b r s) = B0 w x y z)
    (F : (weier a b r s).toAffine.Point →+ (weier w x y z).toAffine.Point)
    (hf : ∀ u v, ∀ H : (weier a b r s).toAffine.Nonsingular u v,
        ∃ H' : (weier w x y z).toAffine.Nonsingular (f u) (f v),
        F (Point.some u v H) = Point.some (f u) (f v) H')
    (T : (weier a b r s).toAffine.Point) (hT : T+T=0) (hF : F T+F T=0) :
    G.map f (inclusion T hT) = inclusion (F T) hF := by
  have hs : G.map f (inclusion T hT) • B0 w x y z = B0 w x y z := by
    rw [← hb,← G.map_smul,(inclusion_realizes T hT).fixes]
  rcases T with _ | ⟨u,v,H⟩
  · change G.map f (inclusion (0 : (weier a b r s).toAffine.Point) hT) = _
    rw [inclusion_zero,map_one]
    exact (realizes.eq_inclusion hd hr (Or.inl ⟨F.map_zero,rfl⟩) hF)
  obtain ⟨H',he⟩ := hf u v H
  have hx := (inclusion_some H hT).infinity.map f
  generalize F (Point.some u v H) = A at hF he ⊢
  subst A
  exact inclusion_detect hd hr H' hF hs hx

end TwoMarked.Orbit
