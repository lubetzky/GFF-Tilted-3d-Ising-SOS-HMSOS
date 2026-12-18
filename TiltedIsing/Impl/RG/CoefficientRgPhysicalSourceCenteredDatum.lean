-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredPivot
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredCumulant
import Mathlib.Tactic

/-! # The signed centered cumulant on the counted history carrier -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The signed centered cumulant is bounded by the same sum over compatible
histories used in the spatial estimate. The extraction cost is unchanged
and the Wick signs have modulus one (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem norm_renormalizedVertexCumulant_centered_le_wickHistories
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (phase : ℂ) :
    ‖phase * renormalizedVertexCumulant a C - renormalizedVertexCumulant a C'‖ ≤
      renormalizedExternalExtractionCost n *
        ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          ‖phase * sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val C -
            sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val C'‖ := by
  classical
  let B (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length) :=
    ‖phase * sourceShellHistoryValue S a.blackVertex a.whiteVertex h C -
      sourceShellHistoryValue S a.blackVertex a.whiteVertex h C'‖
  refine (norm_renormalizedVertexCumulant_centered_le_of_histories a heven C C' phase
    B (fun _ _ _ _ => le_rfl)).trans_eq ?_
  congr 1
  change (∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
      ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, B S h) =
    ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, B h.1.val h.2.val
  rw [Fintype.sum_sigma]
  refine (Finset.sum_coe_sort _ _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro S _
  exact (Finset.sum_coe_sort _ _).symm

end TiltedIsing.Impl.RG
