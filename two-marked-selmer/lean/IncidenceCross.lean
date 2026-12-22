import IncidenceLine

/-! Proportionality of the transverse forms from three projected points. -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

variable {p : ℕ}

/-- Coordinate-line interpolation inside a square, with three
projectively distinct diagonal points plus one off-diagonal point. -/
theorem squeeze {α : Type*} (F : α → α → Prop)
    (col : ∀ b a c, a ≠ c → F a b → F c b → ∀ d, F d b)
    (row : ∀ a b c, b ≠ c → F a b → F a c → ∀ d, F a d)
    {a b c d e f : α} (h₁ : F a b) (h₂ : F c d) (h₃ : F e f) (h₄ : F a d)
    (hac : a ≠ c) (hae : a ≠ e) (hbd : b ≠ d) (hdf : d ≠ f) :
    ∀ i j, F i j := by
  have u := row a b d hbd h₁ h₄
  have v := col d a c hac h₄ h₂
  have w := col f a e hae (u f) h₃
  exact fun i => row i d f hdf (v i) (w i)

variable [Fact p.Prime]

theorem cross_relation {α : Type*} (F G : α → α → ZMod p)
    (col : ∀ m n : ZMod p, ∀ b a c, a ≠ c → m*F a b = n*G a b → m*F c b = n*G c b →
      ∀ d, m*F d b = n*G d b)
    (row : ∀ m n : ZMod p, ∀ a b c, b ≠ c → m*F a b = n*G a b → m*F a c = n*G a c →
      ∀ d, m*F a d = n*G a d)
    {a b c d e f : α}
    (h₁ : F a b = 0 ∧ G a b = 0) (h₂ : F c d = 0 ∧ G c d = 0)
    (h₃ : F e f = 0 ∧ G e f = 0)
    (hac : a ≠ c) (hae : a ≠ e) (hbd : b ≠ d) (hdf : d ≠ f)
    (i j k l : α) : F i j * G k l = G i j * F k l := by
  have all (m n : ZMod p) (h : m*F a d = n*G a d) :=
    squeeze (fun u v => m*F u v = n*G u v) (col m n) (row m n)
      (by simp [h₁] : m*F a b = n*G a b)
      (by simp [h₂] : m*F c d = n*G c d)
      (by simp [h₃] : m*F e f = n*G e f) h hac hae hbd hdf
  by_cases h : G a d = 0
  · have hz := all 0 1 (by simp [h])
    have h₄ : G i j = 0 := by simpa using (hz i j).symm
    have h₅ : G k l = 0 := by simpa using (hz k l).symm
    rw [h₄,h₅,mul_zero,zero_mul]
  have hh := all (G a d) (F a d) (mul_comm _ _)
  apply mul_left_cancel₀ h
  linear_combination G k l * hh i j - G i j * hh k l

def cell (B : Tensor) (i j : Fin 4) (t : Flag p) (a b : Pt p) : ZMod p :=
  value B (update (update t j b) i a)

theorem column (B : Tensor) (i j : Fin 4) (u v : Flag p) (m n : ZMod p)
    (b a c : Pt p) (hac : a ≠ c)
    (h₁ : m*cell B i j u a b = n*cell B i j v a b)
    (h₂ : m*cell B i j u c b = n*cell B i j v c b)
    (d : Pt p) : m*cell B i j u d b = n*cell B i j v d b := by
  by_cases e : d = a
  · rwa [e]
  let r := ratio hac (Ne.symm e)
  unfold cell at *
  rw [expand r,expand r]
  linear_combination r.u*r.s*h₁ + r.u*h₂

theorem transverse (B : Tensor) {i j : Fin 4} (hij : i ≠ j)
    (u v : Flag p) (x y z : Flag p) (hi : y i ≠ z i) (hj : y j ≠ z j)
    (hxi : x i ≠ y i) (hxj : x j ≠ z j)
    (h : ∀ q ∈ ({x,y,z} : Finset (Flag p)), cell B i j u (q i) (q j) = 0 ∧
      cell B i j v (q i) (q j) = 0)
    (a b c d : Pt p) :
    cell B i j u a b * cell B i j v c d = cell B i j v a b * cell B i j u c d := by
  apply cross_relation _ _ (column B i j u v) _ (h y (by simp)) (h z (by simp))
    (h x (by simp)) hi hxi.symm hj hxj.symm
  intro m n s t r
  simpa only [cell,Function.update_comm hij] using column B j i u v m n s t r

theorem transverse_rows {B : Tensor} {x y z : Flag p}
    (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z) (ha : Balanced y)
    {r : ℝ} (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    {i j k l : Fin 4} (hd : distinct i j k l)
    (hi : y i ≠ z i) (hj : y j ≠ z j) (hk : y k = z k) (hl : y l = z l)
    (hxi : x i ≠ y i) (hxj : x j ≠ y j) (hxj' : x j ≠ z j)
    (u v : Flag p) (hu : u l = y l) (hv : v k = y k)
    (a b c d : Pt p) :
    cell B i j u a b * cell B i j v c d = cell B i j v a b * cell B i j u c d := by
  have one_side {k' l' : Fin 4} (hd' : distinct i j k' l') (hk' : y k' = z k')
      (hl' : y l' = z l') (t : Flag p) (ht : t l' = y l')
      (q : Flag p) (hq : q ∈ ({x,y,z} : Finset (Flag p))) :
      cell B i j t (q i) (q j) = 0 := by
    let w := update (update t j (q j)) i (q i)
    have wi : w i = q i := update_self ..
    have wj : w j = q j := by simp [w,hd'.1.symm]
    have wl : w l' = y l' := by simp [w,hd'.2.2.1.symm,hd'.2.2.2.2.1.symm,ht]
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact projected hx hy hz ha hb hr hn hd' hi hk' hl' hxi hxj w wi wj wl
    · exact varies hy hd'.1 hd'.2.2.1 hd'.2.2.2.2.1 wi wj wl
    exact varies hz hd'.1 hd'.2.2.1 hd'.2.2.2.2.1 wi wj (wl.trans hl')
  apply transverse B hd.1 u v x y z hi hj hxi hxj'
  intro q hq
  exact ⟨one_side hd hk hl u hu q hq,
    one_side (by unfold distinct at *; tauto) hl hk v hv q hq⟩

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.transverse_rows
