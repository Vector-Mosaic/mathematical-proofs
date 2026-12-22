import IncidenceParam

/-! # The eleven coefficients of the two-slot parametrization -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.GeometricSieve
open scoped Classical
noncomputable section

def pairMap (z : CastIndex) : PolynomialMap := fun n =>
  let i := z.1
  let j := z.2.1
  let k := z.2.2.1
  let l := z.2.2.2.1
  let e := z.2.2.2.2
  let a := index.symm n
  let u := variableAt (.inr (a i,a j,0))
  let w := variableAt (.inr (a i,a j,1))
  let m := variableAt (.inl 2)
  let c := second (e k) (a k) (variableAt (.inl 0))
  let d := second (e l) (a l) (variableAt (.inl 1))
  first (e k) (a k) * (d * (m * u)) + c * (first (e l) (a l) * u + d * w)

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {y : Flag p}

def table (B : Tensor) (i j : Fin 4) (t : Flag p) (a b : Fin 2) :=
  cell B i j t (point a) (point b)

theorem table_value {i j k l : Fin 4} (hd : distinct i j k l)
    (a : Corner) (t : Flag p) :
    table B i j t (a i) (a j) = value B (update (update (vertex a) k (t k)) l (t l)) := by
  rw [matrix_eval B hd.2.2.2.2.2]
  exact cell_vertex hd a t

theorem pair_formula {i j k l : Fin 4} (hd : distinct i j k l)
    {u v w : Flag p}
    (huk : u k = complement (y k)) (hul : u l = y l)
    (hvk : v k = y k) (hvl : v l = complement (y l))
    (hwk : w k = complement (y k)) (hwl : w l = complement (y l))
    (a : Corner) :
    (B (index a) : ZMod p) =
    first (orient (y k)) (a k) *
      (first (orient (y l)) (a l) * table B i j y (a i) (a j) +
       second (orient (y l)) (a l) (slope (y l)) * table B i j v (a i) (a j)) +
    second (orient (y k)) (a k) (slope (y k)) *
      (first (orient (y l)) (a l) * table B i j u (a i) (a j) +
       second (orient (y l)) (a l) (slope (y l)) * table B i j w (a i) (a j)) := by
  have ha : value B (vertex (p:=p) a) = B (index a) := by rw [value,eval_vertex]
  have he (b : Pt p) : update (vertex a) k b l = point (a l) := by
    rw [update_of_ne hd.2.2.2.2.2.symm]; rfl
  rw [← ha,decompose B _ k (a:=a k) rfl (y k),decompose B _ l (he (y k)) (y l),
    decompose B _ l (he (complement (y k))) (y l)]
  simp only [table_value hd,huk,hul,hvk,hvl,hwk,hwl]

theorem pair_image (ha : Balanced y) {r : ℝ}
    (hb : ∀ n, |(B n:ℝ)| ≤ r) (hr : 2*r^2 < ((p:ℝ)^((49:ℝ)/100))^2)
    (hn : B ≠ 0) (hp : pairCase B y) :
    ∃ z : CastIndex, onChart (pairMap z) 1 B p := by
  obtain ⟨i,j,k,l,hd,h₀,h₁⟩ := hp
  let u := update y k (complement (y k))
  let v := update y l (complement (y l))
  let w := update u l (complement (y l))
  have huk : u k = complement (y k) := update_self ..
  have hul : u l = y l := by simp [u,hd.2.2.2.2.2.symm]
  have hvk : v k = y k := by simp [v,hd.2.2.2.2.2]
  have hvl : v l = complement (y l) := update_self ..
  have hwk : w k = complement (y k) := by simp [w,hd.2.2.2.2.2,huk]
  have hwl : w l = complement (y l) := update_self ..
  have hvan (a b : Fin 2) : table B i j y a b = 0 := by
    apply h₀ <;> simp [hd.2.1.symm,hd.2.2.2.1.symm,hd.2.2.1.symm,hd.2.2.2.2.1.symm]
  obtain ⟨t,ht⟩ := live ha l hb hr hn
  let t' := update t l (y l)
  have he : value B (update t' k (complement (y k))) ≠ 0 := by
    intro hh
    have hh' := h₀ (update t' k (y k)) (update_self ..) (by simp [t',hd.2.2.2.2.2.symm])
    have hg := chart_two B t' k _ _ (opposite (y k))
      ((value_zero _ _).mp hh') ((value_zero _ _).mp hh) (t' k)
    rw [update_eq_self] at hg
    exact ht ((value_zero _ _).mpr hg)
  obtain ⟨a,ha'⟩ := cell_nonzero hd.1 _ he
  have hu : table B i j u (a i) (a j) ≠ 0 := by
    rw [table_value hd,matrix_eval _ hd.2.2.2.2.2,huk,hul]
    rw [cell_vertex hd] at ha'
    simpa only [lift_line,update_self,update_of_ne hd.2.2.2.2.2.symm,t'] using ha'
  let C := table B i j u
  let A := table B i j v
  let m := A (a i) (a j) / C (a i) (a j)
  have rel (c d : Fin 2) : table B i j v c d = m * table B i j u c d := by
    unfold m
    rw [div_mul_eq_mul_div, eq_div_iff hu, mul_comm]
    exact h₁ u v hul hvk _ _ _ _
  let e := fun j => orient (y j)
  let s := ![slope (y k),slope (y l),m]
  let q := fun a b : Fin 2 => ![table B i j u a b,table B i j w a b]
  refine ⟨(i,j,k,l,e),ZMod p,inferInstance,inferInstance,parameters s q,by simp,?_⟩
  intro n
  obtain ⟨b,rfl⟩ := index.surjective n
  rw [map_one,mul_one,pair_formula hd huk hul hvk hvl hwk hwl b,hvan,rel]
  simp only [pairMap,index.symm_apply_apply,map_mul,map_add,read_scalar,
    read_array,read_first,read_second]
  simp [s,q,e]

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.pair_image
