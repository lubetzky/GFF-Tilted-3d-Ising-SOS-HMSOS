-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberHistoryReference

/-! # Physical patch restrictions in the first-fiber gas

The proof of Proposition 3.25 [`prop:interface-positive-budget`] uses footprints read on the final reference while the
activities are read on the lower history's SOS reference. Both references
are retained in the definition; no equivalence of restrictions is assumed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Connected supports whose footprints on `σ` lie in the physical patch W
(the proof of Proposition 3.25 [`prop:interface-positive-budget`]), including wrapping and whole-quotient supports. -/
def physicalFirstBudgetSupports (Q : FiniteTransverseQuotient) (σ : Cube → Bool)
    (W : Set (QuotientOrientedFace Q)) : Finset (Finset (TransverseQuotientSites Q)) := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact (quotientBudgetSupports Q Finset.univ).filter fun D =>
    quotientOrientedFace Q '' thirdStageFootprint Q σ (D : Set _) ⊆ W

/-- Read the physical footprint test without unfolding the concrete
finite quotient enumeration at downstream applications. -/
theorem physicalFirstBudgetSupports_footprint (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (W : Set (QuotientOrientedFace Q))
    (D : Finset (TransverseQuotientSites Q))
    (hD : D ∈ physicalFirstBudgetSupports Q σ W) :
    quotientOrientedFace Q '' thirdStageFootprint Q σ (D : Set _) ⊆ W :=
  (Finset.mem_filter.mp hD).2

/-- Actual first-fiber activities on S, restricted by the assigned
physical footprints on σ (the proof of Proposition 3.25 [`prop:interface-positive-budget`]). -/
def physicalFirstBudgetSum (t : ℝ) (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (σ : Cube → Bool) (W : Set (QuotientOrientedFace Q)) :
    ENNReal :=
  ∑ F ∈ (physicalFirstBudgetSupports Q σ W).powerset.filter QuotientActualSupportsCompatible,
    ∏ D ∈ F, quotientDefectActivity t Q S (D : Set _)

/-- One-way footprint containment suffices for the comparison of the
actual compatible-family sums. This conditional helper is not a source node. -/
theorem physicalFirstBudgetSum_le_of_footprintContainment (t : ℝ)
    (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (σ : Cube → Bool) (W : Set (QuotientOrientedFace Q))
    (B : Finset (QuotientReferenceFace Q S))
    (hB : ∀ D ∈ physicalFirstBudgetSupports Q σ W,
      thirdStageQuotientFootprint Q S (D : Set _) ⊆ (fun q : QuotientReferenceFace Q S => q.val) '' (B : Set (QuotientReferenceFace Q S))) :
    physicalFirstBudgetSum t Q S σ W ≤ interfaceFirstBudgetSum t Q S B := by
  unfold physicalFirstBudgetSum interfaceFirstBudgetSum interfaceFirstBudgetFamilies
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro F hF
    obtain ⟨hsub,hcompat⟩ := Finset.mem_filter.mp hF
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hcompat⟩
    intro D hD
    have hD' := Finset.mem_powerset.mp hsub hD
    have hbase := (Finset.mem_filter.mp hD').1
    exact Finset.mem_filter.mpr ⟨hbase,hB D hD'⟩
  · intro F _ _
    exact bot_le

/-- Express a finite physical patch as a patch in the reference subtype. -/
def physicalReferencePatch (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (B : Finset (QuotientOrientedFace Q)) : Finset (QuotientReferenceFace Q S) :=
  B.subtype (fun q => q ∈ quotientOrientedReferenceFaces Q S)

/-- Passing to the reference subtype increases no plaquette count. -/
theorem physicalReferencePatch_card_le (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (B : Finset (QuotientOrientedFace Q)) :
    (physicalReferencePatch Q S B).card ≤ B.card := by
  rw [physicalReferencePatch,Finset.card_subtype]
  exact Finset.card_filter_le _ _

/-- Every face in B is retained when B is contained in the actual reference. -/
theorem physicalReferencePatch_image (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (B : Finset (QuotientOrientedFace Q))
    (hB : (B : Set _) ⊆ quotientOrientedReferenceFaces Q S) :
    (fun q : QuotientReferenceFace Q S => q.val) ''
      (physicalReferencePatch Q S B : Set (QuotientReferenceFace Q S)) =
      (B : Set (QuotientOrientedFace Q)) := by
  ext q
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact Finset.mem_subtype.mp hr
  · intro hq
    exact ⟨⟨q,hB hq⟩,Finset.mem_subtype.mpr hq,rfl⟩

end
end TiltedIsing.Impl.Interface
