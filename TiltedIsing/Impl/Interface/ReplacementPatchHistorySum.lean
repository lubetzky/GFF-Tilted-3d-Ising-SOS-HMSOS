-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ReplacementPatchFirstFiber

/-! # Summing replacement-patch bounds over actual lower histories

See the proof of Proposition 3.25 [`prop:interface-positive-budget`]. The sums retain actual lower histories and their
actual excess; they are nonnegative extended-real sums. This module
proves the shifted-temperature comparison. Identification with the
component-coefficient sum and the SOS positive collection budget are
separate obligations.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.val}

/-- Actual lower histories with every carried footprint in the physical
reference patch W, as in the proof of Proposition 3.25 [`prop:interface-positive-budget`]. -/
def InterfaceLowerHistoriesIn
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :=
  {h : twoStepHistory n Θ₁ Θ₂ φ hφ //
    ∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ (W : Set _)}

/-- The literal lower-history weight sum in the proof of Proposition 3.25 [`prop:interface-positive-budget`]. -/
def interfaceLowerHistoryPatchSum (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) : ENNReal :=
  ∑' h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
    ENNReal.ofReal (Real.exp (-t * h.val.excess))

/-- The same lower histories with the allowed third-stage gas retained.
Its footprint test is read on the final reference φ; its actual activity
reference is the lower history's final SOS surface. -/
def interfaceLowerHistoryThirdStageSum (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) : ENNReal :=
  ∑' h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
    ENNReal.ofReal (Real.exp (-t * h.val.excess)) *
      physicalFirstBudgetSum t (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceLowerHistoryReference h.val) φ.val (W : Set _)

/-- The replacement-patch comparison after summing over actual lower
histories, the proof of Proposition 3.25 [`prop:interface-positive-budget`]. No lower SOS budget or coefficient identity
is assumed; this is the shifted-history-sum part of that source step. -/
theorem interfaceReplacementPatch_historySumComparison :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.val)
        (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.val →
      interfaceLowerHistoryThirdStageSum (φ := φ) (hφ := hφ) t W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) *
          interfaceLowerHistoryPatchSum (φ := φ) (hφ := hφ)
            (t - C * Real.exp (-t / 64)) W := by
  obtain ⟨C,t₀,hC,hbound⟩ := interfaceReplacementPatch_firstFiber
  refine ⟨C,t₀,hC,?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ W hWφ
  unfold interfaceLowerHistoryThirdStageSum interfaceLowerHistoryPatchSum
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro h
  apply (mul_le_mul_right (hbound t ht n Θ₁ Θ₂ φ hφ h.val W hWφ h.property) _).trans_eq
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end
end TiltedIsing.Impl.Interface
