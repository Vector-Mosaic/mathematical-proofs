import QuarticTensor

/-! # Continuity of the four quartics on tensors over topological rings -/
noncomputable section
open Matrix Filter Topology
namespace TwoMarked.ContinuousQuartic

open QuarticGap Orbit

variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
variable {X : Type} [TopologicalSpace X]

structure ContinuousQ (f : X → Q K) : Prop where
  a : Continuous (fun x => (f x).a)
  b : Continuous (fun x => (f x).b)
  c : Continuous (fun x => (f x).c)
  d : Continuous (fun x => (f x).d)
  e : Continuous (fun x => (f x).e)

structure ContinuousQuad (f : X → Quad K) : Prop where
  a : Continuous (fun x => (f x).a)
  b : Continuous (fun x => (f x).b)
  c : Continuous (fun x => (f x).c)

lemma continuous_leftQuad (u v : K) :
    ContinuousQuad (fun B : Mat K => leftQuad B u v) := by
  have hs (x y : K) : Continuous (fun B : Mat K => (slice B x y u v).det) := by
    simp only [slice, unrow, Matrix.det_fin_two, Matrix.of_apply, Matrix.vecMul, dotProduct]
    fun_prop
  exact ⟨hs 1 0, ((hs 1 1).sub (hs 1 0)).sub (hs 0 1), hs 0 1⟩

lemma continuous_discrQuad {A B C : X → Quad K}
    (hA : ContinuousQuad A) (hB : ContinuousQuad B) (hC : ContinuousQuad C) :
    ContinuousQ (fun x => discrQuad (A x) (B x) (C x)) := by
  obtain ⟨_,_,_⟩ := hA
  obtain ⟨_,_,_⟩ := hB
  obtain ⟨_,_,_⟩ := hC
  constructor <;> simp only [discrQuad] <;> fun_prop

lemma continuous_firstQuartic : ContinuousQ (firstQuartic (K:=K)) := by
  have ha := continuous_leftQuad (1 : K) 0
  have hm := continuous_leftQuad (1 : K) 1
  have hc := continuous_leftQuad (0 : K) 1
  apply continuous_discrQuad ha _ hc
  exact ⟨(hm.a.sub ha.a).sub hc.a, (hm.b.sub ha.b).sub hc.b, (hm.c.sub ha.c).sub hc.c⟩

omit [CommRing K] [IsTopologicalRing K] in
lemma ContinuousQ.comp {Y : Type} [TopologicalSpace Y] {f : X → Q K} (hf : ContinuousQ f)
    {g : Y → X} (hg : Continuous g) : ContinuousQ (fun x => f (g x)) :=
  ⟨hf.a.comp hg,hf.b.comp hg,hf.c.comp hg,hf.d.comp hg,hf.e.comp hg⟩

lemma continuous_quarticOf (i : Fin 4) :
    ContinuousQ (fun B : Mat K => quarticOf B i) := by
  refine continuous_firstQuartic.comp (g := fun B => orient B i) ?_
  fin_cases i
  · exact continuous_id
  · change Continuous (fun B : Mat K => B.submatrix ![0,2,1,3] id)
    fun_prop
  · change Continuous (fun B : Mat K => Bᵀ)
    fun_prop
  · change Continuous (fun B : Mat K => (Bᵀ).submatrix ![0,2,1,3] id)
    fun_prop

lemma ContinuousQ.disc {f : X → Q K} (hf : ContinuousQ f) :
    Continuous (fun x => QuarticGap.disc (f x)) := by
  obtain ⟨_,_,_,_,_⟩ := hf
  unfold QuarticGap.disc
  fun_prop

end TwoMarked.ContinuousQuartic


