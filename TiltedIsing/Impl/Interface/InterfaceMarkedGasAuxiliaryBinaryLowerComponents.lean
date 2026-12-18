-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryLowerGraph

/-! # Actual lower components and their footprints under insertion -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

section Graph

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}

private theorem sumGraph_reachable_inl_iff {a b : A} :
    (G.sum H).Reachable (Sum.inl a) (Sum.inl b) ↔ G.Reachable a b := by
  refine ⟨?_, fun h => h.map SimpleGraph.Embedding.sumInl.toHom⟩
  rw [(G.sum H).reachable_iff_reflTransGen]
  have path (v : A ⊕ B) (h : Relation.ReflTransGen (G.sum H).Adj (Sum.inl a) v) :
      ∃ b, v = Sum.inl b ∧ G.Reachable a b := by
    induction h with
    | refl => exact ⟨a, rfl, .refl _⟩
    | @tail v w hp hw ih =>
      obtain ⟨d, rfl, hAd⟩ := ih
      cases w with
      | inl e =>
        exact ⟨e, rfl, hAd.trans (SimpleGraph.sum_adj_inl.mp hw).reachable⟩
      | inr e =>
        exact (SimpleGraph.not_adj_sum_inl_inr d e hw).elim
  intro h
  obtain ⟨c, hc, hAc⟩ := path _ h
  exact Sum.inl.inj hc ▸ hAc

private theorem sumGraph_reachable_inr_iff {a b : B} :
    (G.sum H).Reachable (Sum.inr a) (Sum.inr b) ↔ H.Reachable a b := by
  exact (SimpleGraph.Iso.reachable_iff (φ := SimpleGraph.Iso.sumComm)).symm.trans
    sumGraph_reachable_inl_iff

/-- A disjoint union of graphs has exactly the two original families of components. -/
def sumGraphComponentEquiv (G : SimpleGraph A) (H : SimpleGraph B) :
    (G.ConnectedComponent ⊕ H.ConnectedComponent) ≃ (G.sum H).ConnectedComponent :=
  Equiv.ofBijective
    (Sum.elim (SimpleGraph.ConnectedComponent.map SimpleGraph.Embedding.sumInl.toHom)
      (SimpleGraph.ConnectedComponent.map SimpleGraph.Embedding.sumInr.toHom))
    (by
      constructor
      · rintro (a | a) (b | b) h
        · revert h
          refine a.ind₂ (fun v w h => congrArg Sum.inl ?_) b
          apply SimpleGraph.ConnectedComponent.eq.mpr
          exact sumGraph_reachable_inl_iff.mp (SimpleGraph.ConnectedComponent.eq.mp h)
        · revert h
          refine a.ind (fun v => b.ind (fun w h => ?_))
          exact (SimpleGraph.not_reachable_sum_inl_inr v w (SimpleGraph.ConnectedComponent.eq.mp h)).elim
        · revert h
          refine a.ind (fun v => b.ind (fun w h => ?_))
          exact (SimpleGraph.not_reachable_sum_inl_inr w v (SimpleGraph.ConnectedComponent.eq.mp h.symm)).elim
        · revert h
          refine a.ind₂ (fun v w h => congrArg Sum.inr ?_) b
          apply SimpleGraph.ConnectedComponent.eq.mpr
          exact sumGraph_reachable_inr_iff.mp (SimpleGraph.ConnectedComponent.eq.mp h)
      · intro c
        refine c.ind ?_
        rintro (a | b)
        · exact ⟨Sum.inl (G.connectedComponentMk a), rfl⟩
        · exact ⟨Sum.inr (H.connectedComponentMk b), rfl⟩)

/-- The support of a left component consists exactly of its left vertices
mapped into the combined graph. -/
theorem sumGraphComponent_support_left {V : Type} {K : SimpleGraph V}
    (e : G.sum H ≃g K) (C : G.ConnectedComponent) :
    (e.connectedComponentEquiv (sumGraphComponentEquiv G H (.inl C))).supp =
      (fun a => e (.inl a)) '' C.supp := by
  refine C.ind ?_
  intro a
  ext q
  change (K.connectedComponentMk q = K.connectedComponentMk (e (.inl a))) ↔ _
  constructor
  · intro h
    let b := e.symm q
    have he : e b = q := e.apply_symm_apply q
    rw [← he, SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff] at h
    cases hb : b with
    | inl w =>
      rw [hb] at h he
      exact ⟨w, SimpleGraph.ConnectedComponent.eq.mpr (sumGraph_reachable_inl_iff.mp h), he⟩
    | inr w =>
      rw [hb] at h
      exact (SimpleGraph.not_reachable_sum_inl_inr a w h.symm).elim
  · rintro ⟨w, hw, rfl⟩
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff]
    exact sumGraph_reachable_inl_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp hw)

/-- The support of a right component consists exactly of its right vertices
mapped into the combined graph. -/
theorem sumGraphComponent_support_right {V : Type} {K : SimpleGraph V}
    (e : G.sum H ≃g K) (C : H.ConnectedComponent) :
    (e.connectedComponentEquiv (sumGraphComponentEquiv G H (.inr C))).supp =
      (fun a => e (.inr a)) '' C.supp := by
  refine C.ind ?_
  intro a
  ext q
  change (K.connectedComponentMk q = K.connectedComponentMk (e (.inr a))) ↔ _
  constructor
  · intro h
    let b := e.symm q
    have he : e b = q := e.apply_symm_apply q
    rw [← he, SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff] at h
    cases hb : b with
    | inl w =>
      rw [hb] at h
      exact (SimpleGraph.not_reachable_sum_inl_inr w a h).elim
    | inr w =>
      rw [hb] at h he
      exact ⟨w, SimpleGraph.ConnectedComponent.eq.mpr (sumGraph_reachable_inr_iff.mp h), he⟩
  · rintro ⟨w, hw, rfl⟩
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff]
    exact sumGraph_reachable_inr_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp hw)

end Graph

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "LX" => X.history.lower
local notation "LY" => Y.history.lower
local notation "LZ" => auxiliaryUnionTwoStepHistory X Y h hS

/-- The actual lower components of a merged auxiliary history, indexed by the two
original lower component families. -/
def auxiliaryUnionLowerComponentEquiv :
    ((cylHistoryOverlapGraph LX).ConnectedComponent ⊕
      (cylHistoryOverlapGraph LY).ConnectedComponent) ≃ (cylHistoryOverlapGraph LZ).ConnectedComponent :=
  (sumGraphComponentEquiv _ _).trans (auxiliaryUnionLowerGraphIso X Y h hS).connectedComponentEquiv

/-- Left inclusion of a lower component preserves its footprint under reassembly. -/
theorem auxiliaryUnionLowerComponent_footprint_left (C : (cylHistoryOverlapGraph LX).ConnectedComponent) :
    cylHistoryFootprint LZ (auxiliaryUnionLowerComponentEquiv X Y h hS (.inl C)) =
      cylHistoryFootprint LX C := by
  refine C.ind ?_
  intro a
  let e := auxiliaryUnionLowerGraphIso X Y h hS
  ext q
  simp only [cylHistoryFootprint, Set.mem_iUnion, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have he : auxiliaryUnionLowerComponentEquiv X Y h hS
      (.inl ((cylHistoryOverlapGraph LX).connectedComponentMk a)) =
      (cylHistoryOverlapGraph LZ).connectedComponentMk (e (.inl a)) := rfl
  rw [he]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, hq⟩
    let b := e.symm d
    have hdb : e b = d := e.apply_symm_apply d
    rw [← hdb, SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff] at hd
    cases hb : b with
    | inl w =>
      rw [hb] at hd hdb
      refine ⟨w, SimpleGraph.ConnectedComponent.eq.mpr (sumGraph_reachable_inl_iff.mp hd), ?_⟩
      rw [← hdb] at hq
      exact (auxiliaryUnionLowerDefectLeft_footprint X Y h hS w) ▸ hq
    | inr w =>
      rw [hb] at hd
      exact (SimpleGraph.not_reachable_sum_inl_inr a w hd.symm).elim
  · rintro ⟨d, hd, hq⟩
    refine ⟨e (.inl d), ?_, ?_⟩
    · rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff]
      exact sumGraph_reachable_inl_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp hd)
    · exact (auxiliaryUnionLowerDefectLeft_footprint X Y h hS d).symm ▸ hq

/-- Right inclusion of a lower component preserves its footprint under reassembly. -/
theorem auxiliaryUnionLowerComponent_footprint_right (C : (cylHistoryOverlapGraph LY).ConnectedComponent) :
    cylHistoryFootprint LZ (auxiliaryUnionLowerComponentEquiv X Y h hS (.inr C)) =
      cylHistoryFootprint LY C := by
  refine C.ind ?_
  intro a
  let e := auxiliaryUnionLowerGraphIso X Y h hS
  ext q
  simp only [cylHistoryFootprint, Set.mem_iUnion, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have he : auxiliaryUnionLowerComponentEquiv X Y h hS
      (.inr ((cylHistoryOverlapGraph LY).connectedComponentMk a)) =
      (cylHistoryOverlapGraph LZ).connectedComponentMk (e (.inr a)) := rfl
  rw [he]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, hq⟩
    let b := e.symm d
    have hdb : e b = d := e.apply_symm_apply d
    rw [← hdb, SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff] at hd
    cases hb : b with
    | inl w =>
      rw [hb] at hd
      exact (SimpleGraph.not_reachable_sum_inl_inr w a hd).elim
    | inr w =>
      rw [hb] at hd hdb
      refine ⟨w, SimpleGraph.ConnectedComponent.eq.mpr (sumGraph_reachable_inr_iff.mp hd), ?_⟩
      rw [← hdb] at hq
      exact (auxiliaryUnionLowerDefectRight_footprint X Y h hS w) ▸ hq
  · rintro ⟨d, hd, hq⟩
    refine ⟨e (.inr d), ?_, ?_⟩
    · rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.Iso.reachable_iff]
      exact sumGraph_reachable_inr_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp hd)
    · exact (auxiliaryUnionLowerDefectRight_footprint X Y h hS d).symm ▸ hq

end
end TiltedIsing.Impl.Interface
