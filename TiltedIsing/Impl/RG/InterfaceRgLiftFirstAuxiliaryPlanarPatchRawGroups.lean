-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchDecorations
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarEnlargement

public import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.Lozenge.GeometryLatticeWitness

/-! # Raw group reindexing across aligned planar continuations -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set Relation TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising
open scoped Classical
noncomputable section

private theorem reindex_valid {F K : Type} (G : GasData F) (H : GasData K)
    (e : G.Comp ≃ H.Comp) (ℓ : G.Lab ≃ H.Lab) (d : ∀ m, G.Mk m ≃ H.Mk (ℓ m))
    (req : ∀ m k, H.req (ℓ m) (d m k) = (G.req m k).map e.toEmbedding)
    (compat : ∀ A B, H.compat (e A) (e B) ↔ G.compat A B) (c : G.Config) :
    let E := e.sumCongr (Equiv.sigmaCongr ℓ d)
    H.Valid (Finsupp.equivMapDomain E c) ↔ G.Valid c := by
  intro E
  let c' := Finsupp.equivMapDomain E c
  have comp (B : G.Comp) : c' (.inl (e B)) = c (.inl B) := by
    change c' (E (.inl B)) = _
    simp [c']
  have mark (m : Sigma G.Mk) : c' (.inr (Equiv.sigmaCongr ℓ d m)) = c (.inr m) := by
    change c' (E (.inr m)) = _
    simp [c']
  constructor
  · intro h
    refine ⟨fun B => comp B ▸ h.1 (e B), ?_, ?_⟩
    · intro A B hA hB hne
      apply (compat A B).mp
      exact h.2.1 _ _ (comp A ▸ hA) (comp B ▸ hB) (fun eq => hne (e.injective eq))
    · intro m hm B hB
      rcases m with ⟨x, k⟩
      have h := h.2.2 (Equiv.sigmaCongr ℓ d ⟨x, k⟩) (mark ⟨x, k⟩ ▸ hm) (e B)
      apply (comp B) ▸ h _
      change e B ∈ H.req (ℓ x) (d x k)
      rw [req x k]
      exact Finset.mem_map_of_mem e.toEmbedding hB
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro B
      obtain ⟨A, rfl⟩ := e.surjective B
      rw [comp]
      exact h.1 A
    · intro A B hA hB hne
      obtain ⟨A, rfl⟩ := e.surjective A
      obtain ⟨B, rfl⟩ := e.surjective B
      exact (compat A B).mpr (h.2.1 _ _ (comp A ▸ hA) (comp B ▸ hB) (fun eq => hne (congrArg e eq)))
    · intro m hm B hB
      obtain ⟨⟨x, k⟩, rfl⟩ := (Equiv.sigmaCongr ℓ d).surjective m
      change B ∈ H.req (ℓ x) (d x k) at hB
      rw [req x k] at hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      exact comp A ▸ h.2.2 ⟨x, k⟩ (mark ⟨x, k⟩ ▸ hm) A hA

private theorem reindex_isGroup {F K : Type} (G : GasData F) (H : GasData K)
    (E : G.Obj ≃ H.Obj) (ov : ∀ a b, H.ov (E a) (E b) ↔ G.ov a b) (c : G.Config) :
    IsGroup H.ov (Finsupp.equivMapDomain E c) ↔ IsGroup G.ov c := by
  let c' := Finsupp.equivMapDomain E c
  have hmem (a : G.Obj) : E a ∈ c'.support ↔ a ∈ c.support := by
    simp [c']
  have hz : c' ≠ 0 ↔ c ≠ 0 := by
    change Finsupp.equivCongrLeft E c ≠ Finsupp.equivCongrLeft E 0 ↔ c ≠ 0
    exact not_congr (Equiv.apply_eq_iff_eq _)
  have hr (a b : G.Obj) : SuppRel H.ov c' (E a) (E b) ↔ SuppRel G.ov c a b := by
    simp only [SuppRel, hmem, ov]
  refine ⟨fun h => ⟨hz.mp h.1, ?_⟩, fun h => ⟨hz.mpr h.1, ?_⟩⟩
  · intro a ha b hb
    have path := h.2 (E a) ((hmem a).mpr ha) (E b) ((hmem b).mpr hb)
    have step (x y : H.Obj) (hxy : SuppRel H.ov c' x y) :
        SuppRel G.ov c (E.symm x) (E.symm y) := (hr _ _).mp (by simpa using hxy)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using
      ReflTransGen.lift E.symm step _ _ path
  · intro a ha b hb
    obtain ⟨a, rfl⟩ := E.surjective a
    obtain ⟨b, rfl⟩ := E.surjective b
    exact ReflTransGen.lift E (fun x y => (hr x y).mpr) _ _ (h.2 a ((hmem a).mp ha) b ((hmem b).mp hb))

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (T : Finset (HexVertex × HexVertex))
variable (φ ψ : PlanarFootprintReference)
local notation "G" => auxiliaryLiftFirstPlanarWindowGas U φ T
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U ψ T

/-- Reindex the valid raw groups using the actual block, label, and
decoration equivalences and the retained slot equivalences. -/
theorem auxiliaryLiftFirst_planarWindowGas_rawGroups_of_objectEquiv
    (t : ℝ) (e : (G t).Comp ≃ (H t).Comp)
    (ℓ : (G t).Lab ≃ (H t).Lab)
    (d : ∀ m, (G t).Mk m ≃ (H t).Mk (ℓ m))
    (req : ∀ m k, (H t).req (ℓ m) (d m k) = ((G t).req m k).map e.toEmbedding)
    (hf : ∀ o, (H t).foot ((e.sumCongr (Equiv.sigmaCongr ℓ d)) o) = (G t).foot o)
    (hw : ∀ o l, (H t).objWeight ((e.sumCongr (Equiv.sigmaCongr ℓ d)) o) l = (G t).objWeight o l)
    (hc : ∀ o, auxiliaryLiftFirstPlanarObjectCost U ψ T ((e.sumCongr (Equiv.sigmaCongr ℓ d)) o) =
      auxiliaryLiftFirstPlanarObjectCost U φ T o)
    (owners : ∀ b L, ∃ S :
      (Σ o : AuxiliaryLiftFirstPlanarOwner b.val.val, AuxiliaryLiftFirstPlanarOwnerLongSlots b.val.val o L) ≃
      (Σ o : AuxiliaryLiftFirstPlanarOwner (e b).val.val,
        AuxiliaryLiftFirstPlanarOwnerLongSlots (e b).val.val o L),
      ∀ j, (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot (e b).val.val (S j).1 (S j).2.val =
        (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot b.val.val j.1 j.2.val) :
    let A := {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g}
    let B := {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g}
    ∃ e : A ≃ B, ∀ g, (H t).pattern (e g).val = (G t).pattern g.val ∧
      (H t).weight (e g).val = (G t).weight g.val ∧
      auxiliaryLiftFirstPlanarGasCost U ψ T (e g).val = auxiliaryLiftFirstPlanarGasCost U φ T g.val ∧
      ∀ L : ℕ, ∃ S : AuxiliaryLiftFirstPlanarLongSlots U T t g.val L ≃
        AuxiliaryLiftFirstPlanarLongSlots U T t (e g).val L,
        ∀ j, auxiliaryLiftFirstPlanarSlotTiles U T t (e g).val L (S j) =
          auxiliaryLiftFirstPlanarSlotTiles U T t g.val L j := by
  intro A B
  let E : (G t).Obj ≃ (H t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
  have compat (a b : (G t).Comp) : (H t).compat (e a) (e b) ↔ (G t).compat a b := by
    change Disjoint ((H t).foot (E (.inl a))) ((H t).foot (E (.inl b))) ↔
      Disjoint ((G t).foot (.inl a)) ((G t).foot (.inl b))
    rw [hf, hf]
  have overlap (a b : (G t).Obj) : (H t).ov (E a) (E b) ↔ (G t).ov a b := by
    unfold GasData.ov
    rw [hf, hf]
  have valid (g : (G t).Config) : (H t).Valid (g.equivMapDomain E) ↔ (G t).Valid g :=
    reindex_valid (G t) (H t) e ℓ d req compat g
  let D := (Finsupp.domCongr (M := ℕ) E).toEquiv
  let F : A ≃ B := D.subtypeEquiv (fun g =>
    and_congr (valid g).symm (reindex_isGroup (G t) (H t) E overlap g).symm)
  refine ⟨F, fun g => ⟨?_, ?_, ?_, ?_⟩⟩
  · change (H t).pattern (g.val.equivMapDomain E) = (G t).pattern g.val
    ext q
    simp only [GasData.pattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨o, ho, hq⟩
      obtain ⟨a, rfl⟩ := E.surjective o
      exact ⟨a, by simpa using ho, (hf a) ▸ hq⟩
    · rintro ⟨o, ho, hq⟩
      exact ⟨E o, by simpa using ho, (hf o).symm ▸ hq⟩
  · change (H t).weight (g.val.equivMapDomain E) = (G t).weight g.val
    simp only [GasData.weight, valid, Finsupp.prod_equivMapDomain]
    congr 1
    exact Finsupp.prod_congr (fun o _ => hw o (g.val o))

  · change (g.val.equivMapDomain E).sum
      (fun o k => (k : ℝ) * auxiliaryLiftFirstPlanarObjectCost U ψ T o) =
        g.val.sum (fun o k => (k : ℝ) * auxiliaryLiftFirstPlanarObjectCost U φ T o)
    rw [Finsupp.sum_equivMapDomain]
    exact Finset.sum_congr rfl fun o _ => congrArg (fun z : ℝ => (g.val o : ℝ) * z) (hc o)
  · intro L
    let Config := g.val.equivMapDomain E
    let B₁ := ↥(g.val.support.preimage Sum.inl Sum.inl_injective.injOn)
    let B₂ := ↥(Config.support.preimage Sum.inl Sum.inl_injective.injOn)
    let block : B₁ ≃ B₂ := e.subtypeEquiv (fun b => by
      simp only [Finset.mem_preimage]
      change Sum.inl b ∈ g.val.support ↔ E (.inl b) ∈ Config.support
      simp [Config])
    let fiber (b : B₁) :
        (Σ o : AuxiliaryLiftFirstPlanarOwner b.val.val.val,
          AuxiliaryLiftFirstPlanarOwnerLongSlots b.val.val.val o L) ≃
        (Σ o : AuxiliaryLiftFirstPlanarOwner (block b).val.val.val,
          AuxiliaryLiftFirstPlanarOwnerLongSlots (block b).val.val.val o L) :=
      (owners b.val L).choose
    refine ⟨Equiv.sigmaCongr block fiber, ?_⟩
    rintro ⟨b, j⟩
    exact (owners b.val L).choose_spec j

/-- Reindex the valid raw groups using the actual block, label, and
decoration equivalences and the retained slot equivalences. -/
theorem auxiliaryLiftFirst_planarWindowGas_rawGroups_of_translatedObjects
    (T' : Finset (HexVertex × HexVertex)) (v : HexCoord) (t : ℝ) (e : (G t).Comp ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).Comp)
    (ℓ : (G t).Lab ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).Lab)
    (d : ∀ m, (G t).Mk m ≃ (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).Mk (ℓ m))
    (req : ∀ m k, (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).req (ℓ m) (d m k) = ((G t).req m k).map e.toEmbedding)
    (hf : ∀ o, (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).foot ((e.sumCongr (Equiv.sigmaCongr ℓ d)) o) = translatedPattern v ((G t).foot o))
    (hw : ∀ o l, (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).objWeight ((e.sumCongr (Equiv.sigmaCongr ℓ d)) o) l = (G t).objWeight o l)
    (hc : ∀ o, auxiliaryLiftFirstPlanarObjectCost U ψ T' ((e.sumCongr (Equiv.sigmaCongr ℓ d)) o) =
      auxiliaryLiftFirstPlanarObjectCost U φ T o)
    (owners : ∀ b L, ∃ S :
      (Σ o : AuxiliaryLiftFirstPlanarOwner b.val.val, AuxiliaryLiftFirstPlanarOwnerLongSlots b.val.val o L) ≃
      (Σ o : AuxiliaryLiftFirstPlanarOwner (e b).val.val,
        AuxiliaryLiftFirstPlanarOwnerLongSlots (e b).val.val o L),
      ∀ j, (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot (e b).val.val (S j).1 (S j).2.val =
        translatedEdge v '' ((fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot b.val.val j.1 j.2.val)) :
    let A := {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g}
    let B := {g : (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).Config // (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).Valid g ∧ IsGroup (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).ov g}
    ∃ e : A ≃ B, ∀ g, (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).pattern (e g).val = translatedPattern v ((G t).pattern g.val) ∧
      (auxiliaryLiftFirstPlanarWindowGas U ψ T' t).weight (e g).val = (G t).weight g.val ∧
      auxiliaryLiftFirstPlanarGasCost U ψ T' (e g).val = auxiliaryLiftFirstPlanarGasCost U φ T g.val ∧
      ∀ L : ℕ, ∃ S : AuxiliaryLiftFirstPlanarLongSlots U T t g.val L ≃
        AuxiliaryLiftFirstPlanarLongSlots U T' t (e g).val L,
        ∀ j, auxiliaryLiftFirstPlanarSlotTiles U T' t (e g).val L (S j) =
          translatedEdge v '' auxiliaryLiftFirstPlanarSlotTiles U T t g.val L j := by
  intro A B
  let H₁ := auxiliaryLiftFirstPlanarWindowGas U ψ T' t
  have disj (A B : Finset (HexVertex × HexVertex)) :
      Disjoint (translatedPattern v A) (translatedPattern v B) ↔ Disjoint A B :=
    Finset.disjoint_map (edgeTranslationEquiv v).toEmbedding
  let E : (G t).Obj ≃ H₁.Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
  have compat (a b : (G t).Comp) : H₁.compat (e a) (e b) ↔ (G t).compat a b := by
    change Disjoint (H₁.foot (E (.inl a))) (H₁.foot (E (.inl b))) ↔
      Disjoint ((G t).foot (.inl a)) ((G t).foot (.inl b))
    rw [hf, hf, disj]
  have overlap (a b : (G t).Obj) : H₁.ov (E a) (E b) ↔ (G t).ov a b := by
    unfold GasData.ov
    rw [hf, hf, disj]
  have valid (g : (G t).Config) : H₁.Valid (g.equivMapDomain E) ↔ (G t).Valid g :=
    reindex_valid (G t) H₁ e ℓ d req compat g
  let D := (Finsupp.domCongr (M := ℕ) E).toEquiv
  let F : A ≃ B := D.subtypeEquiv (fun g =>
    and_congr (valid g).symm (reindex_isGroup (G t) H₁ E overlap g).symm)
  refine ⟨F, fun g => ⟨?_, ?_, ?_, ?_⟩⟩
  · change H₁.pattern (g.val.equivMapDomain E) = translatedPattern v ((G t).pattern g.val)
    ext q
    obtain ⟨p, rfl⟩ := (edgeTranslationEquiv v).surjective q
    change translatedEdge v p ∈ _ ↔ translatedEdge v p ∈ translatedPattern v ((G t).pattern g.val)
    rw [mem_translatedPattern]
    simp only [GasData.pattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨o, ho, hq⟩
      obtain ⟨a, rfl⟩ := E.surjective o
      rw [hf, mem_translatedPattern] at hq
      exact ⟨a, by simpa using ho, hq⟩
    · rintro ⟨o, ho, hq⟩
      refine ⟨E o, by simpa using ho, ?_⟩
      rw [hf, mem_translatedPattern]
      exact hq
  · change H₁.weight (g.val.equivMapDomain E) = (G t).weight g.val
    simp only [GasData.weight, valid, Finsupp.prod_equivMapDomain]
    congr 1
    exact Finsupp.prod_congr (fun o _ => hw o (g.val o))

  · change (g.val.equivMapDomain E).sum
      (fun o k => (k : ℝ) * auxiliaryLiftFirstPlanarObjectCost U ψ T' o) =
        g.val.sum (fun o k => (k : ℝ) * auxiliaryLiftFirstPlanarObjectCost U φ T o)
    rw [Finsupp.sum_equivMapDomain]
    exact Finset.sum_congr rfl fun o _ => congrArg (fun z : ℝ => (g.val o : ℝ) * z) (hc o)
  · intro L
    let Config := g.val.equivMapDomain E
    let B₁ := ↥(g.val.support.preimage Sum.inl Sum.inl_injective.injOn)
    let B₂ := ↥(Config.support.preimage Sum.inl Sum.inl_injective.injOn)
    let block : B₁ ≃ B₂ := e.subtypeEquiv (fun b => by
      simp only [Finset.mem_preimage]
      change Sum.inl b ∈ g.val.support ↔ E (.inl b) ∈ Config.support
      simp [Config])
    let fiber (b : B₁) :
        (Σ o : AuxiliaryLiftFirstPlanarOwner b.val.val.val,
          AuxiliaryLiftFirstPlanarOwnerLongSlots b.val.val.val o L) ≃
        (Σ o : AuxiliaryLiftFirstPlanarOwner (block b).val.val.val,
          AuxiliaryLiftFirstPlanarOwnerLongSlots (block b).val.val.val o L) :=
      (owners b.val L).choose
    refine ⟨Equiv.sigmaCongr block fiber, ?_⟩
    rintro ⟨b, j⟩
    exact (owners b.val L).choose_spec j

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- Actual valid raw groups on the two aligned planar continuations are
-- in one-to-one correspondence. Their exact raw patterns and signed
-- weights are read on the original finite tile window.
theorem auxiliaryLiftFirst_planarWindowGas_rawGroups_of_patch_agreement
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (agree : ∀ c, MeetsW (triangleSupport T : Set HexVertex) c → φ.spin c = ψ.spin c)
    (t : ℝ) :
    let A := {g : (G t).Config // (G t).Valid g ∧ IsGroup (G t).ov g}
    let B := {g : (H t).Config // (H t).Valid g ∧ IsGroup (H t).ov g}
    ∃ e : A ≃ B, ∀ g, (H t).pattern (e g).val = (G t).pattern g.val ∧
      (H t).weight (e g).val = (G t).weight g.val ∧
      auxiliaryLiftFirstPlanarGasCost U ψ T (e g).val = auxiliaryLiftFirstPlanarGasCost U φ T g.val ∧
      ∀ L : ℕ, ∃ S : AuxiliaryLiftFirstPlanarLongSlots U T t g.val L ≃
        AuxiliaryLiftFirstPlanarLongSlots U T t (e g).val L,
        ∀ j, auxiliaryLiftFirstPlanarSlotTiles U T t (e g).val L (S j) =
          auxiliaryLiftFirstPlanarSlotTiles U T t g.val L j := by
  obtain ⟨e, owners, ℓ, d, req, data⟩ :=
    auxiliaryLiftFirst_planarWindowGas_objects_of_patch_agreement U T φ ψ hφ hψ agree
  refine auxiliaryLiftFirst_planarWindowGas_rawGroups_of_objectEquiv U T φ ψ t e ℓ d req
    (data t).1 (data t).2.1 (data t).2.2 ?_
  intro b L
  obtain ⟨I, hI⟩ := owners b
  let slot (o : AuxiliaryLiftFirstPlanarOwner b.val.val) :
      AuxiliaryLiftFirstPlanarOwnerLongSlots b.val.val o L ≃
        AuxiliaryLiftFirstPlanarOwnerLongSlots (e b).val.val (I o) L :=
    Equiv.subtypeEquivRight (fun j => by
      change L ≤ (auxiliaryLiftFirstPlanarRetainedSlot b.val.val o j).ncard ↔
        L ≤ (auxiliaryLiftFirstPlanarRetainedSlot (e b).val.val (I o) j).ncard
      rw [hI])
  refine ⟨Equiv.sigmaCongr I slot, ?_⟩
  rintro ⟨o, j⟩
  change _ '' auxiliaryLiftFirstPlanarRetainedSlot (e b).val.val (I o) j.val =
    _ '' auxiliaryLiftFirstPlanarRetainedSlot b.val.val o j.val
  rw [hI]

end
end TiltedIsing.Impl.RG
