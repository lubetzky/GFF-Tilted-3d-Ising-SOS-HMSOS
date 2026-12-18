-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionRegrouping
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Transport both overlap regroupings and their complete observation lists -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {α β Face Face' : Type*}

/-- Overlap components commute with a map of complete states which preserves the
overlap relation on the states present in the history. This applies also to
maps from a patch-supported subtype into the whole history carrier. -/
theorem interfacePerturbedMixedComponents_map_of_overlap
    (e : α ↪ β) (Q₁ : α → Finset Face) (Q₂ : β → Finset Face') (S : Finset α)
    (h : ∀ a ∈ S, ∀ b ∈ S, Disjoint (Q₂ (e a)) (Q₂ (e b)) ↔ Disjoint (Q₁ a) (Q₁ b)) :
    mixedComponents Q₂ (S.map e) =
      (mixedComponents Q₁ S).map (Finset.mapEmbedding e).toEmbedding := by
  let v : ↥S ≃ ↥(S.map e) :=
    Equiv.ofBijective
      (fun a => ⟨e a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩) (by
        constructor
        · intro a b h
          exact Subtype.ext (e.injective (congrArg Subtype.val h))
        · intro b
          obtain ⟨a, ha, h⟩ := Finset.mem_map.mp b.2
          exact ⟨⟨a, ha⟩, Subtype.ext h⟩)
  let g : ((overlapGraph Q₁).induce (S : Set α)) ≃g
      ((overlapGraph Q₂).induce (S.map e : Set β)) :=
    { toEquiv := v
      map_rel_iff' := by
        intro a b
        change (e a.1 ≠ e b.1 ∧ ¬ Disjoint (Q₂ (e a.1)) (Q₂ (e b.1))) ↔
          (a.1 ≠ b.1 ∧ ¬ Disjoint (Q₁ a.1) (Q₁ b.1))
        rw [e.injective.ne_iff, h a.1 a.2 b.1 b.2] }
  have hc (C : ((overlapGraph Q₁).induce (S : Set α)).ConnectedComponent) :
      mixedComponent Q₂ (S.map e) (g.connectedComponentEquiv C) =
        (mixedComponent Q₁ S C).map e := by
    ext b
    rw [mem_mixedComponent]
    constructor
    · rintro ⟨hb, hCb⟩
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hb
      refine Finset.mem_map.mpr ⟨a, (mem_mixedComponent Q₁ S C a).mpr ⟨ha, ?_⟩, he⟩
      apply (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := g)).mp
      have hv : g (⟨a, ha⟩ : ↥S) = (⟨b, hb⟩ : ↥(S.map e)) := Subtype.ext he
      rw [hv]
      exact hCb
    · intro hB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hB
      obtain ⟨ha, hCa⟩ := (mem_mixedComponent Q₁ S C a).mp ha
      exact ⟨Finset.mem_map.mpr ⟨a, ha, rfl⟩,
        (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := g)).mpr hCa⟩
  ext B
  simp only [mem_mixedComponents, Finset.mem_map]
  constructor
  · rintro ⟨C, rfl⟩
    let D := g.connectedComponentEquiv.symm C
    exact ⟨mixedComponent Q₁ S D, ⟨D, rfl⟩, (hc D).symm.trans
      (congrArg (mixedComponent Q₂ (S.map e)) (g.connectedComponentEquiv.apply_symm_apply C))⟩
  · rintro ⟨_, ⟨D, rfl⟩, rfl⟩
    exact ⟨g.connectedComponentEquiv D, hc D⟩

/-- Both overlap partitions are transported simultaneously. If the visibility predicate
is preserved on the transported union patterns, filtering records exactly the same
complete group lists, with every original state carried by the same map. -/
theorem interfacePerturbedRegroupedObservation_map_of_overlap
    (e : α ↪ β) (Q₁ : α → Finset Face) (Q₂ : β → Finset Face')
    (enlarge₁ : Finset α → Finset Face) (enlarge₂ : Finset β → Finset Face')
    (visible₁ : Finset Face → Prop) (visible₂ : Finset Face' → Prop) (S : Finset α)
    (h₁ : ∀ a ∈ S, ∀ b ∈ S, Disjoint (Q₂ (e a)) (Q₂ (e b)) ↔ Disjoint (Q₁ a) (Q₁ b))
    (h₂ : ∀ A ∈ mixedComponents Q₁ S, ∀ B ∈ mixedComponents Q₁ S,
      Disjoint (enlarge₂ (A.map e)) (enlarge₂ (B.map e)) ↔
        Disjoint (enlarge₁ A) (enlarge₁ B))
    (hobs : ∀ G ∈ mixedComponents enlarge₁ (mixedComponents Q₁ S),
      visible₂ (mixedFamilyPattern enlarge₂ (G.map (Finset.mapEmbedding e).toEmbedding)) ↔
        visible₁ (mixedFamilyPattern enlarge₁ G)) :
    (mixedComponents enlarge₂ (mixedComponents Q₂ (S.map e))).filter
        (fun G => visible₂ (mixedFamilyPattern enlarge₂ G)) =
      ((mixedComponents enlarge₁ (mixedComponents Q₁ S)).filter
        (fun G => visible₁ (mixedFamilyPattern enlarge₁ G))).map
          (Finset.mapEmbedding (Finset.mapEmbedding e).toEmbedding).toEmbedding := by
  rw [interfacePerturbedMixedComponents_map_of_overlap e Q₁ Q₂ S h₁]
  rw [interfacePerturbedMixedComponents_map_of_overlap (Finset.mapEmbedding e).toEmbedding
    enlarge₁ enlarge₂ (mixedComponents Q₁ S) h₂]
  rw [Finset.filter_map]
  apply congrArg (Finset.map _)
  ext G
  simp only [Finset.mem_filter, Function.comp_apply]
  exact and_congr_right (hobs G)

/-- Cutoff predicate on a complete history after both overlap regroupings. -/
def interfacePerturbedRegroupedWindowContains (Q : α → Finset Face)
    (enlarge : Finset α → Finset Face) (W : Finset Face) (S : Finset α) : Prop :=
  ∀ G ∈ mixedComponents enlarge (mixedComponents Q S), mixedFamilyPattern enlarge G ⊆ W

/-- The final-window test can be performed before the second overlap
regrouping. Joining enlargement blocks neither adds nor removes tiles
from their union (§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedRegroupedWindowContains_iff_forall_enlargements
    (Q : α → Finset Face) (enlarge : Finset α → Finset Face)
    (W : Finset Face) (S : Finset α) :
    interfacePerturbedRegroupedWindowContains Q enlarge W S ↔
      ∀ D ∈ mixedComponents Q S, enlarge D ⊆ W := by
  let blocks := mixedComponents Q S
  have hall := mixedComponents_union enlarge blocks
  constructor
  · intro h D hD q hq
    have hD' : D ∈ (mixedComponents enlarge blocks).biUnion id := hall.symm ▸ hD
    obtain ⟨G, hG, hDG⟩ := Finset.mem_biUnion.mp hD'
    exact h G hG (Finset.mem_biUnion.mpr ⟨D, hDG, hq⟩)
  · intro h G hG q hq
    obtain ⟨D, hDG, hqD⟩ := Finset.mem_biUnion.mp hq
    have hD : D ∈ (mixedComponents enlarge blocks).biUnion id :=
      Finset.mem_biUnion.mpr ⟨G, hG, hDG⟩
    rw [hall] at hD
    exact h D hD hqD

/-- For a retained history, equality of the individual enlargement
patterns gives equality of the observed complete groups. Each group keeps
its transported base states, even when several enlargements overlap
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedRegroupedObservation_map_of_enlargements
    (a : α ↪ β) (Q₁ : α → Finset Face) (Q₂ : β → Finset Face)
    (enlarge₁ : Finset α → Finset Face) (enlarge₂ : Finset β → Finset Face)
    (W : Finset Face) (visible : Finset Face → Prop) (S : Finset α)
    (hS : interfacePerturbedRegroupedWindowContains Q₁ enlarge₁ W S)
    (hQ : ∀ d ∈ S, Q₂ (a d) = Q₁ d)
    (hW : ∀ D ∈ mixedComponents Q₁ S, enlarge₁ D ⊆ W → enlarge₂ (D.map a) = enlarge₁ D) :
    (mixedComponents enlarge₂ (mixedComponents Q₂ (S.map a))).filter
        (fun G => visible (mixedFamilyPattern enlarge₂ G)) =
      ((mixedComponents enlarge₁ (mixedComponents Q₁ S)).filter
        (fun G => visible (mixedFamilyPattern enlarge₁ G))).map
          (Finset.mapEmbedding (Finset.mapEmbedding a).toEmbedding).toEmbedding := by
  have hkeep := (interfacePerturbedRegroupedWindowContains_iff_forall_enlargements
    Q₁ enlarge₁ W S).mp hS
  have he D (hD : D ∈ mixedComponents Q₁ S) := hW D hD (hkeep D hD)
  apply interfacePerturbedRegroupedObservation_map_of_overlap
  · intro d hd e he'
    rw [hQ d hd, hQ e he']
  · intro A hA B hB
    rw [he A hA, he B hB]
  · intro G hG
    obtain ⟨C, rfl⟩ := (mem_mixedComponents _ _ _).mp hG
    have hsub := mixedComponent_subset enlarge₁ (mixedComponents Q₁ S) C
    apply Iff.of_eq
    apply congrArg visible
    ext x
    simp only [mixedFamilyPattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨D, hD, hx⟩
      obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hD
      exact ⟨E, hE, (he E (hsub hE)) ▸ hx⟩
    · rintro ⟨D, hD, hx⟩
      exact ⟨D.map a, Finset.mem_map.mpr ⟨D, hD, rfl⟩, (he D (hsub hD)).symm ▸ hx⟩

/-- The base transport restricts to the complete histories retained by a
window as soon as it preserves the containment test for each enlargement.
Entries of an enlargement outside the window are unnecessary for this
equivalence (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePerturbedRegroupedWindowEquiv_of_enlargementContainment
    {I J : Type*} (e : I ≃ J) (atoms₁ : I → Finset α) (atoms₂ : J → Finset β)
    (a : α ↪ β) (W : Finset Face) (Q₁ : α → Finset Face) (Q₂ : β → Finset Face)
    (enlarge₁ : Finset α → Finset Face) (enlarge₂ : Finset β → Finset Face)
    (ha : ∀ X, atoms₂ (e X) = (atoms₁ X).map a)
    (hQ : ∀ X, ∀ d ∈ atoms₁ X, Q₂ (a d) = Q₁ d)
    (hW : ∀ X, ∀ D ∈ mixedComponents Q₁ (atoms₁ X),
      enlarge₂ (D.map a) ⊆ W ↔ enlarge₁ D ⊆ W) :
    {X : I // interfacePerturbedRegroupedWindowContains Q₁ enlarge₁ W (atoms₁ X)} ≃
      {Y : J // interfacePerturbedRegroupedWindowContains Q₂ enlarge₂ W (atoms₂ Y)} := by
  apply Equiv.subtypeEquiv e
  intro X
  have hpart : mixedComponents Q₂ (atoms₂ (e X)) =
      (mixedComponents Q₁ (atoms₁ X)).map (Finset.mapEmbedding a).toEmbedding := by
    rw [ha X]
    exact interfacePerturbedMixedComponents_map_of_overlap a Q₁ Q₂ _ fun g hg h hh => by
      rw [hQ X g hg, hQ X h hh]
  simp only [interfacePerturbedRegroupedWindowContains_iff_forall_enlargements, hpart]
  constructor
  · intro h D hD
    obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hD
    exact (hW X E hE).mpr (h E hE)
  · intro h D hD
    exact (hW X D hD).mp (h (D.map a) (Finset.mem_map.mpr ⟨D, hD, rfl⟩))

/-- A base history equivalence restricts to an equivalence of entire regrouped histories
when the expanded patterns and witness enlargements are transported. This preserves the
window restriction applied to final groups, including groups merged from several atoms. -/
def interfacePerturbedRegroupedWindowEquiv_of_patternTransport
    {I J : Type*} (e : I ≃ J) (atoms₁ : I → Finset α) (atoms₂ : J → Finset β)
    (a : α ↪ β) (W : Finset Face) (Q₁ : α → Finset Face) (Q₂ : β → Finset Face)
    (enlarge₁ : Finset α → Finset Face) (enlarge₂ : Finset β → Finset Face)
    (ha : ∀ X, atoms₂ (e X) = (atoms₁ X).map a)
    (hQ : ∀ X, ∀ d ∈ atoms₁ X, Q₂ (a d) = Q₁ d)
    (hW : ∀ X, ∀ D ∈ mixedComponents Q₁ (atoms₁ X),
      enlarge₂ (D.map a) = enlarge₁ D) :
    {X : I // interfacePerturbedRegroupedWindowContains Q₁ enlarge₁ W (atoms₁ X)} ≃
      {Y : J // interfacePerturbedRegroupedWindowContains Q₂ enlarge₂ W (atoms₂ Y)} :=
  interfacePerturbedRegroupedWindowEquiv_of_enlargementContainment e atoms₁ atoms₂ a W
    Q₁ Q₂ enlarge₁ enlarge₂ ha hQ (fun X D hD => by rw [hW X D hD])

/-- Reindex the normalized restricted law jointly with its complete observed history
list. This isolates the normalization step from the geometric construction and the
equality of the anchored potential differences (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedObservedLaw_eq_of_weightPreservingEquiv
    {I J O : Type*} (e : I ≃ J) (w₁ : I → ENNReal) (w₂ : J → ENNReal)
    (obs₁ : I → O) (obs₂ : J → O)
    (h₁ : (∑' x, w₁ x) ≠ 0) (h₂ : (∑' y, w₂ y) ≠ 0)
    (hf₁ : (∑' x, w₁ x) ≠ ⊤) (hf₂ : (∑' y, w₂ y) ≠ ⊤)
    (hw : ∀ x, w₂ (e x) = w₁ x) (ho : ∀ x, obs₂ (e x) = obs₁ x) :
    (PMF.normalize w₁ h₁ hf₁).map obs₁ = (PMF.normalize w₂ h₂ hf₂).map obs₂ := by
  classical
  have hZ : (∑' x, w₁ x) = ∑' y, w₂ y := by
    rw [← e.tsum_eq w₂]
    exact tsum_congr (fun x => (hw x).symm)
  ext o
  simp only [PMF.map_apply, PMF.normalize_apply]
  rw [← e.tsum_eq (fun y => if o = obs₂ y then w₂ y * (∑' z, w₂ z)⁻¹ else 0)]
  simp_rw [hw, ho, hZ]

end
end TiltedIsing.Impl.Interface
