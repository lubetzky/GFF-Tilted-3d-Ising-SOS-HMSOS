-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberUniformBudget

/-! # Support tests and nonnegative-series form of the physical gas

Eq. (3.24) [`eq:interface-first-budget`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. These generic forms keep concrete
quotient enumerations out of downstream footprint arguments.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- A nonempty connected support with its full physical footprint in W
belongs to the actual first-fiber budget carrier. -/
theorem interfaceFirstBudgetSupports_of_footprint
    (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferenceFace Q S))
    (D : Finset (TransverseQuotientSites Q)) (hne : D.Nonempty)
    (hc : ((quotientSupportGraph Q).induce (D : Set _)).Connected)
    (hf : thirdStageQuotientFootprint Q S (D : Set _) ⊆
      (fun q : QuotientReferenceFace Q S => q.val) '' (W : Set (QuotientReferenceFace Q S))) :
    D ∈ interfaceFirstBudgetSupports Q S W := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  apply Finset.mem_filter.mpr
  refine ⟨?_,hf⟩
  exact (mem_quotientBudgetSupports Q _ D).mpr ⟨Finset.subset_univ _,hne,hc⟩

/-- Construct the compatible-family test with its quotient explicit. -/
theorem interfaceFirstBudgetFamilies_of_supports (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S))
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hsub : F ⊆ interfaceFirstBudgetSupports Q S W)
    (hc : @QuotientActualSupportsCompatible Q F) :
    F ∈ interfaceFirstBudgetFamilies Q S W :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hc⟩

/-- The actual finite gas, written as a nonnegative series on all finite
support families, so a constrained coefficient can be compared termwise. -/
theorem interfaceFirstBudgetSum_eq_tsum (t : ℝ) (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientReferenceFace Q S)) :
    interfaceFirstBudgetSum t Q S W =
      ∑' F : Finset (Finset (TransverseQuotientSites Q)),
        if F ∈ interfaceFirstBudgetFamilies Q S W then
          ∏ D ∈ F, quotientDefectActivity t Q S (D : Set _) else 0 := by
  symm
  calc
    _ = ∑ F ∈ interfaceFirstBudgetFamilies Q S W,
        if F ∈ interfaceFirstBudgetFamilies Q S W then
          ∏ D ∈ F, quotientDefectActivity t Q S (D : Set _) else 0 := by
      apply tsum_eq_sum
      intro F hF
      exact if_neg hF
    _ = interfaceFirstBudgetSum t Q S W := by
      apply Finset.sum_congr rfl
      intro F hF
      exact if_pos hF

end
end TiltedIsing.Impl.Interface
