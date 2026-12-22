import IncidenceGramSchurProjection

/-! # Polynomial bounds for the cleared Schur equations

All coefficients have a common polynomial bound on an integral box. We allow
the arguments of the forms to range over the same box, which also covers the
coordinate basis vectors. -/
noncomputable section
namespace TwoMarked.Incidence.Gram.Schur

def Bounded (R : ℕ) (u : Row) : Prop := ∀ i, |u i| ≤ (R : ℤ)

private lemma amul {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma aadd {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x + y| ≤ a + b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private lemma asub {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x - y| ≤ a + b :=
  (abs_sub _ _).trans (add_le_add hx hy)

private lemma asq {x a : ℤ} (hx : |x| ≤ a) : |x ^ 2| ≤ a ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

variable {R : ℕ} {u v w z t : Row} {lm : ℤ × ℤ}

private lemma enlarge (hR : 1 ≤ R) {a b : ℤ} {i j : ℕ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hij : i ≤ j) : a * (R : ℤ) ^ i ≤ b * (R : ℤ) ^ j :=
  mul_le_mul hab (pow_le_pow_right₀ (by exact_mod_cast hR) hij) (by positivity) (ha.trans hab)

theorem dot_bound (hu : Bounded R u) (hv : Bounded R v) :
    |dot u v| ≤ 4 * (R : ℤ)^2 := by
  refine (aadd (asub (asub (amul (hu 0) (hv 3)) (amul (hu 1) (hv 2)))
    (amul (hu 2) (hv 1))) (amul (hu 3) (hv 0))).trans_eq ?_
  ring

theorem delta_bound (hu : Bounded R u) (hv : Bounded R v) :
    |delta u v| ≤ 32 * (R : ℤ)^4 := by
  refine (asub (amul (dot_bound hu hu) (dot_bound hv hv)) (asq (dot_bound hu hv))).trans_eq ?_
  ring

theorem alpha_bound (hu : Bounded R u) (hv : Bounded R v) (hz : Bounded R z) :
    |alpha u v z| ≤ 32 * (R : ℤ)^4 := by
  refine (asub (amul (dot_bound hv hv) (dot_bound hz hu))
    (amul (dot_bound hu hv) (dot_bound hz hv))).trans_eq ?_
  ring

theorem gamma_bound (hu : Bounded R u) (hv : Bounded R v) (hz : Bounded R z) :
    |gamma u v z| ≤ 32 * (R : ℤ)^4 := by
  refine (asub (amul (dot_bound hu hu) (dot_bound hz hv))
    (amul (dot_bound hu hv) (dot_bound hz hu))).trans_eq ?_
  ring

theorem D0_bound (hu : Bounded R u) (hv : Bounded R v) (hz : Bounded R z) (ht : Bounded R t) :
    |D0 u v z t| ≤ 384 * (R : ℤ)^6 := by
  refine (asub (asub (amul (delta_bound hu hv) (dot_bound hz ht))
    (amul (alpha_bound hu hv hz) (dot_bound hu ht)))
    (amul (gamma_bound hu hv hz) (dot_bound hv ht))).trans_eq ?_
  ring

private lemma twice_gamma (hu : Bounded R u) (hv : Bounded R v) (hw : Bounded R w) :
    |2 * gamma u v w| ≤ 64 * (R : ℤ)^4 := by
  refine (amul (by decide : |(2:ℤ)| ≤ 2) (gamma_bound hu hv hw)).trans_eq ?_
  ring

private lemma root_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v)
    (hw : Bounded R w) {n : ℤ} (hn : Root u v w n) : |n| ≤ 1601 * (R : ℤ)^8 := by
  by_cases h : n = 0
  · rw [h, abs_zero]
    positivity
  have hp := Int.one_le_abs h
  have h1 : |dot u u * D0 u v w w| ≤ 1536 * (R : ℤ)^8 :=
    (amul (dot_bound hu hu) (D0_bound hu hv hw hw)).trans_eq (by ring)
  have h2 : |2 * gamma u v w| ≤ 65 * (R : ℤ)^8 :=
    (twice_gamma hu hv hw).trans (enlarge hR (by decide) (by decide) (by decide))
  apply le_of_mul_le_mul_right _ (abs_pos.mpr h)
  calc
    |n| * |n| = |dot u u * D0 u v w w - 2 * gamma u v w * n| := by
      rw [sub_eq_iff_eq_add.mpr hn.symm, abs_pow, sq]
    _ ≤ 1536 * (R : ℤ)^8 + 65 * (R : ℤ)^8 * |n| :=
      asub h1 (amul h2 le_rfl)
    _ ≤ 1536 * (R : ℤ)^8 * |n| + 65 * (R : ℤ)^8 * |n| :=
      add_le_add_left (le_mul_of_one_le_right (by positivity) hp) _
    _ = 1601 * (R : ℤ)^8 * |n| := by ring

theorem pairs_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v) (hw : Bounded R w)
    (hlm : lm ∈ pairs u v w) :
    |lm.1| ≤ 6404 * (R : ℤ)^10 ∧ |lm.2| ≤ 2563201 * (R : ℤ)^16 := by
  rcases pairs_cases hlm with ⟨n, hn, rfl⟩ | rfl
  · have h := root_bound hR hu hv hw hn
    exact ⟨(amul (dot_bound hu hu) h).trans_eq (by ring), (asq h).trans_eq (by ring)⟩
  · have h1 : |dot u u ^ 2| ≤ 16 * (R : ℤ)^4 := (asq (dot_bound hu hu)).trans_eq (by ring)
    have h2 : |2 * gamma u v w| ≤ 64 * (R : ℤ)^6 :=
      (twice_gamma hu hv hw).trans (enlarge hR (by decide) le_rfl (by decide))
    have h3 : |dot u u * (D0 u v w w - 2 * gamma u v w)| ≤ 1792 * (R : ℤ)^8 :=
      (amul (dot_bound hu hu) (asub (D0_bound hu hv hw hw) h2)).trans_eq (by ring)
    exact ⟨h1.trans (enlarge hR (by decide) (by decide) (by decide)),
      h3.trans (enlarge hR (by decide) (by decide) (by decide))⟩

private lemma D_sharp (hu : Bounded R u) (hv : Bounded R v) (hz : Bounded R z)
    (ht : Bounded R t) : |D u v z t| ≤ 6144 * (R : ℤ)^10 :=
  (amul (asq (dot_bound hu hu)) (D0_bound hu hv hz ht)).trans_eq (by ring)

theorem D_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v)
    (hz : Bounded R z) (ht : Bounded R t) : |D u v z t| ≤ 10^9 * (R : ℤ)^18 :=
  (D_sharp hu hv hz ht).trans (enlarge hR (by decide) (by decide) (by decide))

theorem C_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v) (hw : Bounded R w)
    (hlm : lm ∈ pairs u v w) (hz : Bounded R z) : |C u v w lm.1 z| ≤ 10^9 * (R : ℤ)^18 := by
  have h1 : |D u v w z| ≤ 6144 * (R : ℤ)^14 :=
    (D_sharp hu hv hw hz).trans (enlarge hR (by decide) le_rfl (by decide))
  have h2 : |C u v w lm.1 z| ≤ 211072 * (R : ℤ)^14 :=
    (asub h1 (amul (pairs_bound hR hu hv hw hlm).1 (gamma_bound hu hv hz))).trans_eq (by ring)
  exact h2.trans (enlarge hR (by decide) (by decide) (by decide))

theorem E_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v) (hw : Bounded R w)
    (hlm : lm ∈ pairs u v w) (hz : Bounded R z) : |E u v lm.1 z| ≤ 10^9 * (R : ℤ)^18 := by
  have h1 : |E u v lm.1 z| ≤ 409856 * (R : ℤ)^14 :=
    (amul (amul (by decide : |(2 : ℤ)| ≤ 2) (pairs_bound hR hu hv hw hlm).1)
      (alpha_bound hu hv hz)).trans_eq (by ring)
  exact h1.trans (enlarge hR (by decide) (by decide) (by decide))

theorem target_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v) (hw : Bounded R w)
    (hlm : lm ∈ pairs u v w) : |target u v w lm.1 lm.2| ≤ 10^9 * (R : ℤ)^18 := by
  obtain ⟨hl, hm⟩ := pairs_bound hR hu hv hw hlm
  have h1 : |-lm.1 * alpha u v w| ≤ 204928 * (R : ℤ)^14 :=
    (amul ((abs_neg _).trans_le hl) (alpha_bound hu hv hw)).trans_eq (by ring)
  have h2 : |-lm.1 * alpha u v w| ≤ 204928 * (R : ℤ)^18 :=
    h1.trans (enlarge hR (by decide) le_rfl (by decide))
  have h3 : |target u v w lm.1 lm.2| ≤ 10457732 * (R : ℤ)^18 :=
    (aadd h2 (amul hm (dot_bound hu hv))).trans_eq (by ring)
  exact h3.trans (enlarge hR (by decide) (by decide) le_rfl)

theorem offset_bound (hR : 1 ≤ R) (hu : Bounded R u) (hv : Bounded R v) (hw : Bounded R w)
    (hlm : lm ∈ pairs u v w) : |offset u v lm.2| ≤ 10^9 * (R : ℤ)^18 := by
  have hm := (pairs_bound hR hu hv hw hlm).2
  have h1 : |offset u v lm.2| ≤ 10252804 * (R : ℤ)^18 :=
    (amul ((abs_neg _).trans_le hm) (dot_bound hv hv)).trans_eq (by ring)
  exact h1.trans (enlarge hR (by decide) (by decide) le_rfl)

end TwoMarked.Incidence.Gram.Schur
