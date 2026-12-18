-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneVertex
import Mathlib.Tactic

/-! # The plane vertex factor against the retained history row, permutation sign included

The `physicalT3PlaneVertexFactor` of a production vertex `(f, π, (z, h))`, multiplied by the
input product of the children at the occurrences of `(z, α ∘ π, x ∘ π)`, is the labelled
allocation factor `((s+1)! · |word|!)⁻¹ · ∏ᵢ |subword word f i|!` times the signed alternating
history row `correctionAlternatingHistoryRow` of the datum, whose factor `(n!)⁻¹ · sign π` is the
output alternation. For the empty source word the allocation factor is `((s+1)!)⁻¹`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Normalization match: no discrepancy in sign, `n!`, `(s+1)!` or the datum normalization. -/
theorem physicalT3PlaneVertexFactor_mul_inputProduct_eq_alternatingRow {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × Pt))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (v : PhysicalT3ProductionVertex a word S) :
    physicalT3PlaneVertexFactor g v *
        jetKernelOneStepInputProduct a K
          (jetKernelOneStepOccurrences v.2.2.1.val (α ∘ v.2.1) (x ∘ v.2.1)) =
      (((((s+1).factorial : ℂ) * (word.length.factorial : ℂ))⁻¹ *
          ∏ i, ((subword word v.1 i).length.factorial : ℂ))) *
        correctionAlternatingHistoryRow a g K α x (v.2.1, v.2.2.1.val, v.2.2.2) := by
  unfold physicalT3PlaneVertexFactor physicalT3CutoffVertexFactor correctionAlternatingHistoryRow
    correctionRetainedHistoryRow
  ring

/-- At the empty source word the allocation factor is `((s+1)!)⁻¹`. -/
theorem physicalT3PlaneVertexFactor_mul_inputProduct_nil {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (S : Finset (Fin (q + q) → JetLeg × Pt))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (v : PhysicalT3ProductionVertex a [] S) :
    physicalT3PlaneVertexFactor g v *
        jetKernelOneStepInputProduct a K
          (jetKernelOneStepOccurrences v.2.2.1.val (α ∘ v.2.1) (x ∘ v.2.1)) =
      ((s+1).factorial : ℂ)⁻¹ *
        correctionAlternatingHistoryRow a g K α x (v.2.1, v.2.2.1.val, v.2.2.2) := by
  rw [physicalT3PlaneVertexFactor_mul_inputProduct_eq_alternatingRow]
  have hsub (i : Fin (s + 1)) : subword [] v.1 i = [] := by simp [subword]
  simp only [hsub, List.length_nil, Nat.factorial_zero, Nat.cast_one, mul_one,
    Finset.prod_const_one]

end TiltedIsing.Impl.RG.Packet3
