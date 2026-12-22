import IncidencePairMap

/-! # The eleven coefficients of the ruling parametrization -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.GeometricSieve
open scoped Classical
noncomputable section

def rulingMap (z : CastIndex) : PolynomialMap := fun n =>
  let i := z.1
  let j := z.2.1
  let k := z.2.2.1
  let l := z.2.2.2.1
  let e := z.2.2.2.2
  let a := index.symm n
  let m := second (e j) (a j) (variableAt (.inl 0))
  let v := second (e k) (a k) (variableAt (.inl 1))
  let w := second (e l) (a l) (variableAt (.inl 2))
  let g := fun b c => variableAt (.inr (a i,b,c))
  first (e j) (a j) * (v * (w * g 0 0)) +
    m * (first (e k) (a k) * (w * g 0 1) +
      v * (first (e l) (a l) * g 1 0 + w * g 1 1))

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {y z : Flag p}

def triple (B : Tensor) (j k l : Fin 4) (a : Fin 2) (u v w : Pt p) : ZMod p :=
  value B (update (update (update (fun _ => point a) j u) k v) l w)

theorem triple_eq {i j k l : Fin 4} (hd : distinct i j k l)
    (a : Corner) (u v w : Pt p) :
    value B (update (update (update (vertex a) j u) k v) l w) =
      triple B j k l (a i) u v w := by
  unfold triple
  congr 1
  funext m
  by_cases hmi : m = i
  · subst m; simp [hd.1,hd.2.1,hd.2.2.1]; rfl
  have hm := mem_erase.mpr (show m ≠ i ∧ m ∈ univ from ⟨hmi,mem_univ _⟩)
  rw [erase_three hd] at hm
  simp only [mem_insert,mem_singleton] at hm
  obtain ⟨_,_,_,hjk,hjl,hkl⟩ := hd
  rcases hm with rfl|rfl|rfl
  · simp [hjk,hjl]
  · simp [hkl]
  · simp

theorem triple_expansion {i j k l : Fin 4} (hd : distinct i j k l)
    (a : Corner) (y : Flag p) :
    let A := fun n => first (orient (y n)) (a n)
    let C := fun n => second (orient (y n)) (a n) (slope (y n))
    let t := triple B j k l (a i)
    let Y := fun n => complement (y n)
    (B (index a) : ZMod p) =
    A j * (A k * (A l * t (y j) (y k) (y l) + C l * t (y j) (y k) (Y l)) +
      C k * (A l * t (y j) (Y k) (y l) + C l * t (y j) (Y k) (Y l))) +
    C j * (A k * (A l * t (Y j) (y k) (y l) + C l * t (Y j) (y k) (Y l)) +
      C k * (A l * t (Y j) (Y k) (y l) + C l * t (Y j) (Y k) (Y l))) := by
  have ha : value B (vertex (p:=p) a) = B (index a) := by rw [value,eval_vertex]
  have he (b : Pt p) : update (vertex a) j b k = point (a k) := by
    rw [update_of_ne hd.2.2.2.1.symm]; rfl
  have hf (b c : Pt p) : update (update (vertex a) j b) k c l = point (a l) := by
    rw [update_of_ne hd.2.2.2.2.2.symm,update_of_ne hd.2.2.2.2.1.symm]; rfl
  rw [← ha,decompose B _ j (a:=a j) rfl (y j)]
  simp only [decompose B _ k (he _) (y k),decompose B _ l (hf _ _) (y l),triple_eq hd]

theorem ruling_image (hp : ruling B y z) :
    ∃ a : CastIndex, onChart (rulingMap a) 1 B p := by
  obtain ⟨i,_,hz⟩ := hp
  have he : ∃ j k l, distinct i j k l := by
    fin_cases i
    · exact ⟨1,2,3,by unfold distinct; decide⟩
    · exact ⟨0,2,3,by unfold distinct; decide⟩
    · exact ⟨0,1,3,by unfold distinct; decide⟩
    · exact ⟨0,1,2,by unfold distinct; decide⟩
  obtain ⟨j,k,l,hd⟩ := he
  let t := triple B j k l (p:=p)
  have hjk (a : Fin 2) (w : Pt p) : t a (y j) (y k) w = 0 := by
    apply hz
    exact one_lt_card.mpr ⟨j,by simp [hd.1.symm,hd.2.2.2.1,hd.2.2.2.2.1],
      k,by simp [hd.2.1.symm,hd.2.2.2.2.2],hd.2.2.2.1⟩
  have hjl (a : Fin 2) (w : Pt p) : t a (y j) w (y l) = 0 := by
    apply hz
    exact one_lt_card.mpr ⟨j,by simp [hd.1.symm,hd.2.2.2.1,hd.2.2.2.2.1],
      l,by simp [hd.2.2.1.symm],hd.2.2.2.2.1⟩
  have hkl (a : Fin 2) (w : Pt p) : t a w (y k) (y l) = 0 := by
    apply hz
    exact one_lt_card.mpr ⟨k,by simp [hd.2.1.symm,hd.2.2.2.2.2],
      l,by simp [hd.2.2.1.symm],hd.2.2.2.2.2⟩
  let e := fun j => orient (y j)
  let Y := fun n => complement (y n)
  let s := ![slope (y j),slope (y k),slope (y l)]
  let q := fun a : Fin 2 =>
    ![![t a (y j) (Y k) (Y l),t a (Y j) (y k) (Y l)],
      ![t a (Y j) (Y k) (y l),t a (Y j) (Y k) (Y l)]]
  refine ⟨(i,j,k,l,e),ZMod p,inferInstance,inferInstance,parameters s q,by simp,?_⟩
  intro n
  obtain ⟨b,rfl⟩ := index.surjective n
  rw [map_one,mul_one,triple_expansion hd b y]
  simp only [rulingMap,index.symm_apply_apply,map_mul,map_add,read_array,read_first,read_second]
  unfold t at hjk hjl hkl
  simp [s,q,e,t,Y,hjk,hjl,hkl]

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.ruling_image
