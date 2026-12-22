import OrbitCompose

/-! Exact kernel of the fourfold tensor action over any commutative ring. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
variable {K : Type} [CommRing K]

theorem pair_smul (a b : K) (A B : Small K) :
    pair (a • A) (b • B) = (a*b) • pair A B := by
  ext i j
  simp only [pair,of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem transform_smul (c : Fin 4 → K) (g : Fin 4 → Small K) (B : Mat K) :
    transform (fun i => c i • g i) B = (∏ i, c i) • transform g B := by
  simp only [transform, pair_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Fin.prod_univ_four, mul_assoc]
  congr 1
  ring

theorem matrix_unit (L R : Mat K) (i j k l : Fin 4) :
    (L * Matrix.single k l (1 : K) * Rᵀ) i j = L i k * R j l := by
  have aux (t : Fin 4) :
      (L * Matrix.single k l (1 : K)) i t = if l = t then L i k else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : l = t <;> simp [Matrix.single_apply,h]
  rw [Matrix.mul_apply]
  simp [aux]

theorem trivial_entries {g : Fin 4 → Small K} (h : ∀ B, transform g B = B)
    (x y : Fin 4 → Fin 2) :
    (∏ i, g i (x i) (y i)) = if x = y then 1 else 0 := by
  let m (x : Fin 4 → Fin 2) := coord (x 0,x 1)
  let n (x : Fin 4 → Fin 2) := coord (x 2,x 3)
  have hh := congrArg (fun B : Mat K => B (m x) (n x)) (h (Matrix.single (m y) (n y) 1))
  simp only [transform,matrix_unit, Matrix.single_apply] at hh
  have he (w : Fin 2 × Fin 2) : hi (coord w) = w.1 ∧ lo (coord w) = w.2 :=
    Prod.mk.inj (coord.symm_apply_apply w)
  have hm : (m y = m x ∧ n y = n x) ↔ x = y := by
    simp only [m,n,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    exact ⟨fun ⟨⟨h0,h1⟩,h2,h3⟩ => by
      funext i
      fin_cases i <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm,
      by rintro rfl; simp⟩
  rw [if_congr hm rfl rfl] at hh
  simpa only [pair,of_apply,m,n,(he _).1,(he _).2,Fin.prod_univ_four,mul_assoc] using hh

theorem transform_trivial_iff (g : Fin 4 → Small K) :
    (∀ B, transform g B = B) ↔
    ∃ c : Fin 4 → K, ∏ i, c i = 1 ∧ ∀ i, g i = c i • (1 : Small K) := by
  constructor
  · intro h
    let c := fun i => g i 0 0
    have hp : ∏ i, c i = 1 := by simpa [c] using trivial_entries h 0 0
    refine ⟨c,hp,?_⟩
    intro i
    ext a b
    let v (u : Fin 2) : Fin 4 → Fin 2 := Function.update 0 i u
    have hv : (v a = v b) ↔ a = b := ⟨fun he => by
      simpa [v] using congrFun he i, by rintro rfl; rfl⟩
    have ht := trivial_entries h (v a) (v b)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_congr hv rfl rfl] at ht
    have hi : (∏ j ∈ Finset.univ.erase i, g j (v a j) (v b j)) =
        ∏ j ∈ Finset.univ.erase i, c j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [v,c,Finset.ne_of_mem_erase hj]
    rw [hi] at ht
    simp only [v,Function.update_self] at ht
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← ht, mul_left_comm,
      Finset.mul_prod_erase _ _ (Finset.mem_univ i), hp, mul_one]
  · rintro ⟨c,hp,hg⟩ B
    rw [show g = fun i => c i • (1 : Fin 4 → Small K) i from funext hg,
      transform_smul, hp, one_smul, transform_one]

end TwoMarked.Orbit
