-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ColumnAnchoring

/-! # Neighborhood columns retained by a base group

The reference-preservation part of the proof of Lemma 3.24 [`lem:interface-components`]. The argument uses
individual lower changes, so cancellation of the two lower displacements
does not invalidate it. This module does not assert admissibility of a
recomputed lower history or the full independent-deletion node.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The lower base object containing a specific lower defect (§3.3.3 [`sec:interface-components`]). This map uses the actual lower overlap component. -/
def interfaceLowerBaseObject (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface))
    (d : HistoryDefect h) : InterfaceBaseObject h F :=
  Sum.inl ((historyOverlapGraph h).connectedComponentMk d)

/-- Any lower defect changing a neighborhood column belongs to the
same base group as the vertical defect, even when the net height change
of that column is zero (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBaseGroup_lowerChange_mem
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) (δ : ↥F)
    (z : Square) (hz : z ∈ nbhd2 (axisSupportLift 2 δ.val.support))
    (d : HistoryDefect h) (hd : historyDefectChangesColumn h z d) :
    interfaceLowerBaseObject h F d ∈
      ((interfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ)).supp := by
  have hq := historyAssignedFootprint_subset_component h d
    (historyDefectChangesColumn_face_mem h z d hd)
  have hδ := interfaceBaseAssignedFootprint_columnFace h F δ z hz
  apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
  apply SimpleGraph.ConnectedComponent.sound
  exact (show (interfaceBaseOverlapGraph h F).Adj
    (interfaceLowerBaseObject h F d) (Sum.inr δ) from
      ⟨Sum.inl_ne_inr, columnReferenceFace φ.1 z, hq, hδ⟩).reachable

/-- A lower defect outside a retained vertical group agrees with its
own stage reference on every column of the vertical neighborhood
(the proof of Lemma 3.24 [`lem:interface-components`]). The two branches preserve the two actual stage
references, rather than comparing both defects with the final reference. -/
theorem interfaceBaseGroup_discardedColumn_eq
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 h.finalSurface)) (δ : ↥F)
    (d : HistoryDefect h)
    (hd : interfaceLowerBaseObject h F d ∉
      ((interfaceBaseOverlapGraph h F).connectedComponentMk (Sum.inr δ)).supp) :
    ∀ z ∈ nbhd2 (axisSupportLift 2 δ.val.support), ∀ k : ℤ,
      match d with
      | Sum.inl a => a.val.configuration (z.1, z.2, k) = φ.1 (z.1, z.2, k)
      | Sum.inr g => g.val.configuration (z.1, z.2, k) = h.intermediate (z.1, z.2, k) := by
  intro z hz k
  cases d with
  | inl a =>
    by_contra hn
    exact hd (interfaceBaseGroup_lowerChange_mem h F δ z hz (Sum.inl a) ⟨k, hn⟩)
  | inr g =>
    by_contra hn
    exact hd (interfaceBaseGroup_lowerChange_mem h F δ z hz (Sum.inr g) ⟨k, hn⟩)

/-- Deleting nonchanging family members preserves the patched spin.
This uses actual separated patches, not a postulated reconstruction map. -/
theorem combineAxisDefectSubfamily_eq_of_changesRetained
    {i : Fin 3} {τ : Cube → Bool}
    (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G)
    (hGF : G ⊆ F) (c : Cube)
    (hkeep : ∀ d ∈ F, d.configuration c ≠ τ c → d ∈ G) :
    combineAxisDefectFamily n Θ₁ Θ₂ i τ G hG c =
      combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c := by
  by_cases hchange : combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c = τ c
  · rw [hchange]
    by_contra hne
    obtain ⟨d, hd, hdc⟩ := patch_changed_spin_member G hG c hne
    exact (patch_changed_spin_of_member F hF d (hGF hd) c hdc) hchange
  · obtain ⟨d, hd, hdc⟩ := patch_changed_spin_member F hF c hchange
    have hs := d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hdc
    rw [combineAxisDefectFamily_eq_on_support G hG d (hkeep d hd hdc) c hs,
      combineAxisDefectFamily_eq_on_support F hF d hd c hs]

end TiltedIsing.Impl.Interface
