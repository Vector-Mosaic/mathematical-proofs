import MaskUniform
import TransferenceNodal
import Selection

/-!
# Choose small representatives once, before the prime is specified

We count rational classes. A class is discarded when **any** one of
its integral orbits is discarded. The number of lost classes cannot
exceed the number of discarded integral orbits. Thus one small
representative for every orbit of a retained class is available, in
particular for the one-prime neighbor of its chosen representative.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Mask
open Moving Glue Orbit Exhaust Selmer.Descent

variable {q P N : ℕ} [Fact q.Prime] {m : ℕ} {u : Coverage.Quad m}
    {x : Label} {a b : StrictPair} {o : IntegralOrbit}
    (hq : 101 ≤ q) (hu : Witnessed u)
    (ht : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q)

def tag (hq : 101 ≤ q) (a : StrictPair) : RationalOrbit :=
  if h : Frequency.residue q a.1 ∈ Witness.splitGood q then
    twiceOrbit ((splitStabilizer hq h).orbitEmbedding (split_local hq h) a.2)
  else rationalOrbit 0

include ht in
theorem tag_valid (ha : a ∈ allPairs hq (unitFamily u) N) : tag hq a ∈ genuine q a.1 := by
  obtain ⟨hx,hc⟩ := mem_sigma.mp ha
  have hs := ht _ _ hx
  rw [tag,dite_eq_left hs,← twice_iff]
  rw [classes,dite_eq_left hs] at hc
  obtain ⟨t,_,he⟩ := mem_image.mp hc
  rw [← he]
  exact (strictOrbits hq hs t).property

include ht in
theorem tag_inj (N : ℕ) :
    Set.InjOn (tag hq) (allPairs hq (unitFamily u) N) := by
  intro a ha b hb he
  have h₁ := tag_valid hq ht ha
  have h₂ := tag_valid hq ht hb
  rw [← he] at h₂
  have hL : a.1 = b.1 := by
    have h := ((show Everywhere q a.1 (tag hq a).out from h₁) 0).label.symm.trans
      ((show Everywhere q b.1 (tag hq a).out from h₂) 0).label
    simpa [Projection.scaled,dilate,Prod.ext_iff] using h
  obtain ⟨x,c⟩ := a
  obtain ⟨y,d⟩ := b
  change x = y at hL
  subst y
  have hs : Frequency.residue q x ∈ Witness.splitGood q :=
    ht _ _ (mem_sigma.mp ha).1
  simp only [tag,dite_eq_left hs] at he
  exact congrArg (Sigma.mk x) (((splitStabilizer hq hs).orbitEmbedding
    (split_local hq hs)).injective (twiceOrbit.injective he))

include ht hu in
theorem has_orbit (ha : a ∈ allPairs hq (unitFamily u) N) :
    ∃ o : IntegralOrbit, forget o = tag hq a :=
  (locallyIntegral_iff _).mp
    (represented (eligible hu (mem_sigma.mp ha).1) (tag_valid hq ht ha))

include ht hu in
theorem all_reps (ha : a ∈ allPairs hq (unitFamily u) N) (he : forget o = tag hq a) :
    (⟨a.1,o⟩ : Item) ∈ group q P (unitFamily u N) := by
  have hx := (mem_sigma.mp ha).1
  exact mem_group.mpr ⟨hx,(mem_W hx (eligible hu hx)).mpr
    (complete (he.symm ▸ tag_valid hq ht ha))⟩

/-- A selected index labels a specific integral orbit above a strict class. -/
def chosen (hq : 101 ≤ q) (a : StrictPair) : IntegralOrbit :=
  if h : ∃ o, forget o = tag hq a then h.choose else integralOrbit 0

include ht hu in
theorem chosen_tag (ha : a ∈ allPairs hq (unitFamily u) N) :
    forget (chosen hq a) = tag hq a := by
  have h := has_orbit hq hu ht ha
  simp only [chosen,dite_eq_left h]
  exact h.choose_spec

variable {A : ℕ → Finset StrictPair} {τ : ℝ}

opaque reduced (q N : ℕ) (u : Coverage.Quad m) :
    Shapes q 0 (unitFamily u N) (orbitScale constant N) :=
  shapes q 0 N (cut {u})

def avoid (q : ℕ) (u : Coverage.Quad m) (N : ℕ) (τ : ℝ) :=
  ((reduced q N u).discard τ N).image fun i => forget i.2

def keep (hq : 101 ≤ q) (u : Coverage.Quad m) (A : ℕ → Finset StrictPair)
    (τ : ℝ) (N : ℕ) := (A N).filter (fun a => tag hq a ∉ avoid q u N τ)

variable (hA : ∀ N, A N ⊆ allPairs hq (unitFamily u) N)

include hA ht in
theorem drop_bound (N : ℕ) : (A N \ keep hq u A τ N).card ≤
    ((reduced q N u).discard τ N).card := by
  apply le_trans _ (show (avoid q u N τ).card ≤ _ from card_image_le)
  rw [← card_image_of_injOn ((tag_inj hq ht N).mono
    (show ↑(A N \ keep hq u A τ N) ⊆ ↑(allPairs hq (unitFamily u) N) from
      fun _ h => hA N (Finset.mem_sdiff.mp h).1))]
  apply card_le_card
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp ha
  exact by_contra fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)

include hA ht hu in
theorem saved (ha : a ∈ keep hq u A τ N) (he : forget o = tag hq a) :
    (⟨a.1,o⟩ : Item) ∈ group q 0 (unitFamily u N) ∧
    (⟨a.1,o⟩ : Item) ∉ (reduced q N u).discard τ N := by
  obtain ⟨hk,hd⟩ := mem_filter.mp ha
  exact ⟨all_reps hq hu ht (hA N hk) he, fun h => hd (mem_image.mpr ⟨_,h,he⟩)⟩

def rep (hq : 101 ≤ q) (u : Coverage.Quad m) (N : ℕ) (a : StrictPair) : Mat ℤ :=
  (reduced q N u).B ⟨a.1,chosen hq a⟩

include hA ht hu in
theorem rep_orbit (ha : a ∈ keep hq u A τ N) :
    integralOrbit (rep hq u N a) = (chosen hq a) := by
  have he := chosen_tag hq hu ht (hA N (mem_filter.mp ha).1)
  apply Shapes.rep (reduced q N u) ⟨a.1,chosen hq a⟩
  exact (saved hq hu ht hA ha he).1
include hA ht hu in
theorem rep_class (ha : a ∈ keep hq u A τ N) :
    rationalOrbit (rationalize (rep hq u N a)) = tag hq a :=
  (congrArg forget (rep_orbit hq hu ht hA ha)).trans
    (chosen_tag hq hu ht (hA N (mem_filter.mp ha).1))

include hA ht hu in
theorem rep_label (ha : a ∈ keep hq u A τ N) :
    label (rationalize (rep hq u N a)) = Projection.scaled 4 a.1 :=
  (((genuine_iff (rep_class hq hu ht hA ha)).mp
    (tag_valid hq ht (hA N (mem_filter.mp ha).1))) 0).label

include hA ht hu in
theorem spared {p : ℕ} (ha : a ∈ keep hq u A τ N) (hp : square N a.1 p) :
    ¬exceptional (chosen hq a) p ∧ (p:ℤ)^2 ∣ Glue.D (rep hq u N a) := by
  have he := chosen_tag hq hu ht (hA N (mem_filter.mp ha).1)
  have hs := saved hq hu ht hA ha he
  constructor
  · intro hex
    exact hs.2 (mem_filter.mpr ⟨hs.1, Or.inr (Or.inr ⟨p,hp.1,hp.2.1,hex⟩)⟩)
  rw [int_disc (rep_label hq hu ht hA ha)]
  exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mp (by simpa using hp.2.2)) _

include hA ht hu in
theorem smooth_kept {p : ℕ} (ha : a ∈ keep hq u A τ N) (hp : square N a.1 p)
    (hl : 17 ≤ p) : ¬p ∣ (model a.1).c₄.natAbs := by
  let : Fact p.Prime := ⟨hp.1⟩
  apply nodal_cubic p hl _ (rep_label hq hu ht hA ha)
  obtain ⟨he,hD⟩ := spared hq hu ht hA ha hp
  by_contra hs
  apply he
  apply (exceptional_iff (rep_orbit hq hu ht hA ha) p).mpr
  refine ⟨?_,hs⟩
  rw [← SingularFlags.map_delta]
  obtain ⟨k,hk⟩ := hD
  change SingularFlags.delta (rep hq u N a) = _ at hk
  rw [hk,map_mul,map_pow,map_natCast,ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0),zero_mul]

include hA ht hu in
theorem second {p : ℕ} (ha : a ∈ keep hq u A τ N) (hp : square N a.1 p)
    (hN : 1 ≤ Flags.size N) (hτ : 0 ≤ τ) :
    ∃ (g : Fin 4 → Orbit.Small ℤ) (B' : Mat ℤ),
      (∀ i, |(g i).det| = p) ∧ transform g (rep hq u N a) = (p : ℤ)^2 • B' ∧
        (∀ i j, |(B' i j : ℝ)| ≤ radius constant τ N) := by
  obtain ⟨he,hD⟩ := spared hq hu ht hA ha hp
  obtain ⟨o,ho,ht'⟩ := opposite hp.1 (rep_orbit hq hu ht hA ha) hD he
  have hf := ho.trans (chosen_tag hq hu ht (hA N (mem_filter.mp ha).1))
  obtain ⟨h₁,h₂⟩ := saved hq hu ht hA ha hf
  let s := reduced q N u
  obtain ⟨g,hg,htg⟩ := ht' _ (s.rep ⟨a.1,o⟩ h₁)
  exact ⟨g,_,hg,htg,s.kept_bound h₁ hN hτ h₂⟩

include hA ht hu in
theorem selection_kept (hτ : 0 < τ) (hm : τ ≤ 0.000001) :
    ∃ s : Selection A constant τ, s.kept = keep hq u A τ := by
  refine ⟨⟨keep hq u A τ,Eventually.of_forall (fun _ => filter_subset _ _),
    ?_,rep hq u,?_,?_,?_,?_,?_⟩,rfl⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (Shapes.discard_small (fun N => reduced q N u) one_constant hτ hm)
    filter_upwards with N
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (drop_bound hq ht hA N (τ := τ))) (by positivity)
  · filter_upwards with N
    intro a ha b hb hh
    apply tag_inj hq ht N (hA N (mem_filter.mp ha).1) (hA N (mem_filter.mp hb).1)
    exact (rep_class hq hu ht hA ha).symm.trans
      ((rationalOrbit_eq.mpr hh).symm.trans (rep_class hq hu ht hA hb))
  · exact Eventually.of_forall fun _ _ h => rep_label hq hu ht hA h
  · filter_upwards [Flags.size_tends.eventually (eventually_ge_atTop 1)] with N hn
    intro a ha
    have ht' := chosen_tag hq hu ht (hA N (mem_filter.mp ha).1)
    have hs := saved hq hu ht hA ha ht'
    exact (reduced q N u).kept_bound hs.1 hn hτ.le hs.2
  · filter_upwards [eventually_ge_atTop (17^84 : ℕ)] with N hn
    intro a ha p hp
    apply smooth_kept hq hu ht hA ha hp
    exact le_of_not_gt fun h => hp.2.1.not_ge ((Nat.pow_le_pow_left h.le _).trans hn)
  · filter_upwards [Flags.size_tends.eventually (eventually_ge_atTop 1)] with N hn
    exact fun _ h _ hp => second hq hu ht hA h hp hn hτ.le

include hA ht hu in
theorem selection (hτ : 0 < τ) (hm : τ ≤ 0.000001) :
    Nonempty (Selection A constant τ) :=
  (selection_kept hq hu ht hA hτ hm).nonempty

#print axioms selection

end TwoMarked.Mask
