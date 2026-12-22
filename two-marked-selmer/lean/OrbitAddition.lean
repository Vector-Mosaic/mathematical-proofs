import OrbitInclusion

/-! A zero-preserving bijection between elementary abelian groups of
order four respects addition. We prove both laws here. -/
open Matrix hiding J
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Orbit
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {a b r s : K}

omit [CharZero K] in
theorem stabilizer_involution {B : Mat K} (hb : B.det ≠ 0) (hs : (gram B).charpoly.Separable)
    {g : G K} (hg : g • B = B) : g * g = 1 := by
  obtain ⟨e,hi,hr⟩ := root_order (gram B) hs
  obtain ⟨V,hv,hd,he⟩ := normalized_frame B e hi hr
  obtain ⟨s,ht,_,ha⟩ := raw_signs hv hd he hi hg
  have hh : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [← sq,ht,diagonal_one]
  apply Subtype.ext
  apply Equiv.ext
  intro X
  change (g * g) • X = X
  obtain ⟨Y,rfl⟩ := (frame_bijective hb hd).2 X
  rw [mul_smul,ha,ha,← Matrix.mul_assoc,← Matrix.mul_assoc,hh,one_mul,
    Matrix.mul_assoc,hh,mul_one]

theorem fourth_of_four {A : Type} (hc : Nat.card A = 4) (p q r u : A)
    (hp : p ≠ q) (hq : p ≠ r) (hr : q ≠ r)
    (hu : u ≠ p) (hv : u ≠ q) (hw : u ≠ r) (z : A)
    (hx : z ≠ p) (hy : z ≠ q) (hz : z ≠ r) : z = u := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at hc
  have he : ({u,p,q,r} : Finset A) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hc, Finset.card_insert_of_notMem (by simp [hu,hv,hw]),
      Finset.card_insert_of_notMem (by simp [hp,hq]),Finset.card_insert_of_notMem (by simp [hr])]
    simp
  have h : z ∈ ({u,p,q,r} : Finset A) := he.symm ▸ Finset.mem_univ z
  simpa [hx,hy,hz] using h

theorem inclusion_add (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    (T U : (weier a b r s).toAffine.Point) (ht : T+T=0) (hu : U+U=0) (htu : T+U+(T+U)=0) :
    inclusion (T+U) htu = inclusion T ht * inclusion U hu := by
  have hz : (0 : (weier a b r s).toAffine.Point) + 0 = 0 := zero_add _
  have he := inclusion_zero a b r s hz
  have hh := (inclusion_realizes T ht).fixes
  have hk := (inclusion_realizes U hu).fixes
  have ht2 : inclusion T ht * inclusion T ht = 1 := by
    apply stabilizer_involution _ _ hh
    · rw [det_B0]
      exact hr
    · rw [char_B0]
      exact quartic_separable a b r s hd
  by_cases hT : T = 0
  · subst T
    simp [he]
  by_cases hU : U = 0
  · subst U
    simp [he]
  by_cases h : T = U
  · subst U
    rw [ht2]
    exact (realizes.eq_inclusion hd hr (Or.inl ⟨ht,rfl⟩) htu).symm
  obtain ⟨S,hs,hs'⟩ := (inclusion_stabilizer hd hr (inclusion T ht * inclusion U hu)).mp
    (by rw [mul_smul,hk,hh])
  have hs0 : S ≠ 0 := by
    rintro rfl
    rw [he] at hs'
    exact h (inclusion_injective T U ht hu (mul_left_cancel (ht2.trans hs')))
  have hsT : S ≠ T := by
    rintro rfl
    exact hU (inclusion_injective U _ hu hz (mul_left_cancel
      (hs'.symm.trans (by rw [he,mul_one]))))
  have hsU : S ≠ U := by
    rintro rfl
    exact hT (inclusion_injective T _ ht hz (mul_right_cancel
      (hs'.symm.trans (by rw [he,one_mul]))))
  have h0 : T+U ≠ 0 := fun h0 => h (add_left_cancel (ht.trans h0.symm))
  have h1 : T+U ≠ T := fun h1 => hU (add_left_cancel (h1.trans (add_zero T).symm))
  have h2 : T+U ≠ U := fun h2 => hT (add_right_cancel (h2.trans (zero_add U).symm))
  have hx := fourth_of_four (two_card hd) ⟨0,hz⟩ ⟨T,ht⟩ ⟨U,hu⟩ ⟨S,hs⟩
    (fun he => hT (congrArg Subtype.val he.symm)) (fun he => hU (congrArg Subtype.val he.symm))
    (fun he => h (congrArg Subtype.val he)) (fun he => hs0 (congrArg Subtype.val he))
    (fun he => hsT (congrArg Subtype.val he)) (fun he => hsU (congrArg Subtype.val he))
    ⟨T+U,htu⟩ (fun he => h0 (congrArg Subtype.val he)) (fun he => h1 (congrArg Subtype.val he))
    (fun he => h2 (congrArg Subtype.val he))
  have eq : T + U = S := congrArg Subtype.val hx
  subst S
  exact hs'

end TwoMarked.Orbit
