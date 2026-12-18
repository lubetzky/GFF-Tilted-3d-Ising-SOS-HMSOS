-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFootprintTranslation

/-! # The actual carried-overlap graph under translation

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Translation preserves shared carried faces, hence the
whole overlap decomposition rather than just its component cardinality.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Both kinds of history defects, translated in their own transverse quotient. -/
def sosLocalityHistoryShift_defectEquiv (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    HistoryDefect h ≃ HistoryDefect (sosLocalityHistoryShift v h) :=
  Equiv.sumCongr (sosLocalityHistoryShift_outerEquiv v h) (sosLocalityHistoryShift_innerEquiv v h)

/-- Each assigned footprint is the inverse-translated source footprint. -/
theorem sosLocalityHistoryShift_assignedFootprint (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (d : HistoryDefect h) :
    historyAssignedFootprint (sosLocalityHistoryShift v h) (sosLocalityHistoryShift_defectEquiv v h d) =
      sosLocalityFaceShift v ⁻¹' historyAssignedFootprint h d := by
  cases d with
  | inl a => exact sosLocalityHistoryShift_outerFootprint v h a
  | inr a => exact sosLocalityHistoryShift_carriedFootprint v h a

/-- Explicit isomorphism of the actual carried-footprint overlap graphs. -/
def sosLocalityHistoryShift_graphIso (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    historyOverlapGraph h ≃g historyOverlapGraph (sosLocalityHistoryShift v h) where
  toEquiv := sosLocalityHistoryShift_defectEquiv v h
  map_rel_iff' := by
    intro a b
    change (sosLocalityHistoryShift_defectEquiv v h a ≠ sosLocalityHistoryShift_defectEquiv v h b ∧
      (historyAssignedFootprint (sosLocalityHistoryShift v h) (sosLocalityHistoryShift_defectEquiv v h a) ∩
       historyAssignedFootprint (sosLocalityHistoryShift v h) (sosLocalityHistoryShift_defectEquiv v h b)).Nonempty) ↔
      (a ≠ b ∧ (historyAssignedFootprint h a ∩ historyAssignedFootprint h b).Nonempty)
    rw [(sosLocalityHistoryShift_defectEquiv v h).injective.ne_iff,
      sosLocalityHistoryShift_assignedFootprint, sosLocalityHistoryShift_assignedFootprint]
    constructor
    · rintro ⟨hne,q,hq⟩
      exact ⟨hne,sosLocalityFaceShift v q,hq⟩
    · rintro ⟨hne,q,hq⟩
      refine ⟨hne,(sosLocalityFaceShift v).symm q,?_⟩
      simpa only [Set.mem_inter_iff,Set.mem_preimage,Equiv.apply_symm_apply] using hq

/-- Component footprints are translated as sets of physical oriented faces. -/
theorem sosLocalityHistoryShift_componentFootprint (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (C : (historyOverlapGraph h).ConnectedComponent) :
    Interface.historyFootprint (sosLocalityHistoryShift v h)
        ((sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv C) =
      sosLocalityFaceShift v ⁻¹' Interface.historyFootprint h C := by
  let g := sosLocalityHistoryShift_graphIso v h
  ext q
  simp only [Interface.historyFootprint,Set.mem_preimage,Set.mem_iUnion]
  constructor
  · rintro ⟨d,hd,hq⟩
    let a := g.symm d
    have ha : a ∈ C.supp := by
      exact SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hd
    refine ⟨a,ha,?_⟩
    have he : sosLocalityHistoryShift_defectEquiv v h a = d := g.apply_symm_apply d
    rw [← he,sosLocalityHistoryShift_assignedFootprint] at hq
    exact hq
  · rintro ⟨d,hd,hq⟩
    refine ⟨g d,?_,?_⟩
    · exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hd
    · change q ∈ historyAssignedFootprint (sosLocalityHistoryShift v h)
        (sosLocalityHistoryShift_defectEquiv v h d)
      rw [sosLocalityHistoryShift_assignedFootprint]
      exact hq

/-- The geometric quotient plaquette is unchanged by diagonal lift ambiguity. -/
theorem sosLocalityHistoryShift_componentTiles (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (C : (historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles (sosLocalityHistoryShift (K,K,K) h)
        ((sosLocalityHistoryShift_graphIso (K,K,K) h).connectedComponentEquiv C) =
      sosStackCoverComponentPeriodicTiles h C := by
  apply Finset.coe_injective
  rw [sosSmallLocality_componentTiles_eq_faces,sosSmallLocality_componentTiles_eq_faces,
    sosLocalityHistoryShift_componentFootprint]
  ext t
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨sosLocalityFaceShift (K,K,K) q,hq,
      sosLocalityFacePeriodicTile_diagonalShift n Θ₁ Θ₂ K q⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(sosLocalityFaceShift (K,K,K)).symm q,?_,?_⟩
    · simpa only [Set.mem_inter_iff,Set.mem_preimage,Equiv.apply_symm_apply] using hq
    · have he := sosLocalityFacePeriodicTile_diagonalShift n Θ₁ Θ₂ K
        ((sosLocalityFaceShift (K,K,K)).symm q)
      simpa only [Equiv.apply_symm_apply] using he.symm

end
end TiltedIsing.Impl.Sos
end
