import IncidencePair

/-! # Ruling pencils with a fixed list of sample directions -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

def rowMatrix (B : Tensor) (i k l : Fin 4) (a b : Fin 2) :=
  axisMatrix B k l (update (fun _ => b) i a)

def sampleMatrix (B : Tensor) (i k l : Fin 4) (n : Fin 3) (b : Fin 2) : Pencil.Mat :=
  if n = 0 then rowMatrix B i k l 0 b else if n = 1 then rowMatrix B i k l 1 b else
    rowMatrix B i k l 0 b + rowMatrix B i k l 1 b

abbrev RulingIndex := Fin 4 × Fin 4 × Fin 4 × Fin 3

def rulingTest (B : Tensor) (z : RulingIndex) : ℤ :=
  let M := sampleMatrix B z.1 z.2.1 z.2.2.1 z.2.2.2
  Pencil.test (M 0) (M 1)

variable {B : Tensor} {r : ℝ}

theorem sampleBound (hb : ∀ n, |(B n : ℝ)| ≤ r) (i k l : Fin 4)
    (n : Fin 3) (b m s : Fin 2) : |(sampleMatrix B i k l n b m s : ℝ)| ≤ 2*r := by
  have h (a : Fin 2) : |(rowMatrix B i k l a b m s : ℝ)| ≤ r := hb _
  unfold sampleMatrix
  split
  · linarith [h 0, (abs_nonneg _).trans (h 0)]
  split
  · linarith [h 1, (abs_nonneg _).trans (h 1)]
  rw [Pi.add_apply,Pi.add_apply,Int.cast_add,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h 0) (h 1))

theorem rulingTest_size (hb : ∀ n, |(B n : ℝ)| ≤ r) (t : RulingIndex) :
    |(rulingTest B t:ℝ)| ≤ 32*(2*r)^4 :=
  Pencil.test_bound (sampleBound hb _ _ _ _ _) (sampleBound hb _ _ _ _ _)

variable {p : ℕ} [Fact p.Prime]

def sample (p : ℕ) (n : Fin 3) : Pt p :=
  if n = 0 then some 0 else if n = 1 then none else some 1

theorem sampleEval {i j k l : Fin 4} (hd : distinct i j k l)
    (B : Tensor) (n : Fin 3) (b : Fin 2) (t : Flag p) :
    cell B i j t (sample p n) (point b) =
    Pencil.bil (sampleMatrix B i k l n b) (vec t k) (vec t l) := by
  have h (a : Fin 2) : cell B i j t (point a) (point b) =
      Pencil.bil (rowMatrix B i k l a b) (vec t k) (vec t l) := by
    let w := update (fun _ => b) i a
    have h₁ : vertex (p:=p) w i = point a := by simp [w,point,vertex]
    have h₂ : vertex (p:=p) w j = point b := by simp [w,point,vertex,hd.1.symm]
    rw [← h₁,← h₂,cell_vertex hd]
    rfl
  unfold sampleMatrix sample
  split
  · exact h 0
  split
  · exact h 1
  have he := standard (B:=B) (update t j (point b)) i (some 1)
  change cell B i j t (some 1) (point b) =
    (line (p:=p) (some 1) 0:ZMod p)*cell B i j t (point 0) (point b) +
    (line (p:=p) (some 1) 1:ZMod p)*cell B i j t (point 1) (point b) at he
  rw [he,h,h]
  simp [line,Pencil.bil]
  ring

theorem choose_sample {u v : Flag p} {i : Fin 4} (hu : value B u ≠ 0)
    (hv : value B v ≠ 0) :
    ∃ n, value B (update u i (sample p n)) ≠ 0 ∧ value B (update v i (sample p n)) ≠ 0 := by
  have h (t : Flag p) (ht : value B t ≠ 0) (n m : Fin 3) (hnm : n ≠ m)
      (hn : value B (update t i (sample p n)) = 0) :
      value B (update t i (sample p m)) ≠ 0 := by
    intro hm
    have he : sample p n ≠ sample p m := by
      fin_cases n <;> fin_cases m <;> simp [sample] at *
    have hh := chart_two B t i _ _ he ((value_zero _ _).mp hn) ((value_zero _ _).mp hm) (t i)
    rw [update_eq_self] at hh
    exact ht ((value_zero _ _).mpr hh)
  by_cases h₀ : value B (update u i (sample p 0)) = 0
  · by_cases h₁ : value B (update v i (sample p 1)) = 0
    · exact ⟨2,h u hu 0 2 (by decide) h₀,h v hv 1 2 (by decide) h₁⟩
    exact ⟨1,h u hu 0 1 (by decide) h₀,h₁⟩
  by_cases h₁ : value B (update v i (sample p 0)) = 0
  · by_cases h₂ : value B (update u i (sample p 1)) = 0
    · exact ⟨2,h u hu 1 2 (by decide) h₂,h v hv 0 2 (by decide) h₁⟩
    exact ⟨1,h₂,h v hv 0 1 (by decide) h₁⟩
  exact ⟨0,h₀,h₁⟩

theorem cell_standard {i j : Fin 4} (hij : i ≠ j) (B : Tensor) (t : Flag p)
    (a b : Pt p) :
    cell B i j t a b =
      (line b 0:ZMod p)*cell B i j t a (point 0) + (line b 1:ZMod p)*cell B i j t a (point 1) := by
  unfold cell
  simp only [Function.update_comm hij.symm]
  exact standard _ _ _

theorem vanish_det {a c : Pt p → ZMod p}
    (ha : ∀ x, a x = (line x 0:ZMod p)*a (point 0) + (line x 1:ZMod p)*a (point 1))
    (hc : ∀ x, c x = (line x 0:ZMod p)*c (point 0) + (line x 1:ZMod p)*c (point 1))
    {x : Pt p} (hx : a x = 0) (hx' : c x = 0) :
    a (point 0)*c (point 1) = c (point 0)*a (point 1) := by
  rw [ha] at hx
  rw [hc] at hx'
  cases x <;> simp [line] at hx hx'
  · rw [hx,hx']; ring
  linear_combination c (point 1)*hx - a (point 1)*hx'

theorem nonzero_det {c d : Pt p → ZMod p}
    (hc : ∀ x, c x = (line x 0:ZMod p)*c (point 0) + (line x 1:ZMod p)*c (point 1))
    (hd : ∀ x, d x = (line x 0:ZMod p)*d (point 0) + (line x 1:ZMod p)*d (point 1))
    {x y : Pt p} (hx : c x = 0) (hx' : d x ≠ 0) (hy : c y ≠ 0) :
    c (point 0)*d (point 1) ≠ d (point 0)*c (point 1) := by
  intro h
  apply mul_ne_zero hy hx'
  have he : c y * d x = c x * d y := by
    rw [hc y,hc x,hd y,hd x]
    linear_combination ((line y 0:ZMod p)*line x 1-(line y 1:ZMod p)*line x 0)*h
  rw [he,hx,zero_mul]

theorem opposite_views {y : Flag p} (ha : Balanced y) (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    {i j k l : Fin 4} (hd : distinct i j k l)
    (hz : ∀ t : Flag p, (2 ≤ (univ.filter (fun j => j ≠ i ∧ t j = y j)).card) →
      value B t = 0) :
    ∃ w u : Flag p, w j = y j ∧ y k ≠ w k ∧ y l ≠ w l ∧
      u k = w k ∧ u l = y l ∧ value B w ≠ 0 ∧ value B u ≠ 0 := by
  obtain ⟨w,hw⟩ := live ha j hb hr hn
  obtain ⟨u,hu⟩ := live ha l hb hr hn
  let v := update w j (y j)
  let t := update u l (y l)
  have vj : v j = y j := update_self ..
  have tl : t l = y l := update_self ..
  have hz' (a b : Fin 4) (x : Flag p) (ha : a ≠ i) (hb : b ≠ i) (hab : a ≠ b)
      (h₁ : x a = y a) (h₂ : x b = y b) : value B x = 0 := by
    apply hz
    exact one_lt_card.mpr ⟨a,by simp [ha,h₁],b,by simp [hb,h₂],hab⟩
  have hk : y k ≠ v k := fun e => hw (hz' j k v hd.1.symm hd.2.1.symm hd.2.2.2.1 vj e.symm)
  have hl : y l ≠ v l := fun e => hw (hz' j l v hd.1.symm hd.2.2.1.symm hd.2.2.2.2.1 vj e.symm)
  refine ⟨v, update t k (v k),vj,hk,hl,update_self ..,?_,hw,?_⟩
  · rw [update_of_ne hd.2.2.2.2.2.symm,tl]
  intro he
  have he' := hz' k l (update t k (y k)) hd.2.1.symm hd.2.2.1.symm hd.2.2.2.2.2
    (update_self ..) (by rw [update_of_ne hd.2.2.2.2.2.symm,tl])
  have hh := chart_two B t k _ _ hk ((value_zero _ _).mp he') ((value_zero _ _).mp he) (t k)
  rw [update_eq_self] at hh
  exact hu ((value_zero _ _).mpr hh)

theorem ruling_primes {y z : Flag p} (ha : Balanced y) (h₂ : (2:ZMod p) ≠ 0)
    (hb : ∀ n, |(B n : ℝ)| ≤ r) (hr : 8*(2*r)^2 < ((p : ℝ)^((49 : ℝ)/100))^2)
    (hn : B ≠ 0) (hp : ruling B y z) :
    ∃ t : RulingIndex, (p:ℤ) ∣ rulingTest B t ∧ rulingTest B t ≠ 0 := by
  obtain ⟨i,_,hz⟩ := hp
  have he : ∃ j k l, distinct i j k l := by
    fin_cases i
    · exact ⟨1,2,3,by unfold distinct; decide⟩
    · exact ⟨0,2,3,by unfold distinct; decide⟩
    · exact ⟨0,1,3,by unfold distinct; decide⟩
    · exact ⟨0,1,2,by unfold distinct; decide⟩
  obtain ⟨j,k,l,hd⟩ := he
  obtain ⟨w,u,hwj,hwk,hwl,huk,hul,hw,hu⟩ :=
    opposite_views ha hb (by nlinarith) hn hd hz
  obtain ⟨n,hnw,hnu⟩ := choose_sample (i := i) hw hu
  let a := sample p n
  let v := update w k (y k)
  have hvk : v k = y k := update_self ..
  have hvl : v l = w l := by simp [v,hd.2.2.2.2.2.symm]
  let A := cell B i j v a
  let C := cell B i j u a
  let D := cell B i j w a
  have hA : A (y j) = 0 := by
    apply hz
    exact one_lt_card.mpr ⟨j,by simp [hd.1.symm],k,
      by simp [hd.2.1.symm,hd.2.2.2.1.symm,hvk],hd.2.2.2.1⟩
  have hC : C (y j) = 0 := by
    apply hz
    exact one_lt_card.mpr ⟨j,by simp [hd.1.symm],l,
      by simp [hd.2.2.1.symm,hd.2.2.2.2.1.symm,hul],hd.2.2.2.2.1⟩
  have hD : D (y j) ≠ 0 := by
    unfold D cell
    rw [← hwj,update_eq_self]
    exact hnw
  have hC' : C (u j) ≠ 0 := by
    unfold C cell
    rw [update_eq_self]
    exact hnu
  have ht := vanish_det (cell_standard hd.1 B v a) (cell_standard hd.1 B u a) hA hC
  have he := nonzero_det (cell_standard hd.1 B u a) (cell_standard hd.1 B w a) hC hD hC'
  unfold a at ht he
  simp only [sampleEval hd,vec,lift_line,hvk,hvl,huk,hul] at ht he
  have hbase (b : Fin 2) :
      Pencil.bil (sampleMatrix B i k l n b) (vec y k) (vec y l) = 0 := by
    rw [← sampleEval hd]
    apply hz
    exact one_lt_card.mpr ⟨k,by simp [hd.2.1.symm,hd.2.2.2.1.symm],l,
      by simp [hd.2.2.1.symm,hd.2.2.2.2.1.symm],hd.2.2.2.2.2⟩
  have h := Pencil.certificate h₂ ha k rfl (independent hwk) (independent hwl)
    (hbase 0) (hbase 1) ht he (sampleBound hb _ _ _ _ _) (sampleBound hb _ _ _ _ _) hr
  exact ⟨(i,k,l,n),h.1,h.2.1⟩

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.ruling_primes
