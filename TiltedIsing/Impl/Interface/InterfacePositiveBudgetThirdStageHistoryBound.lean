-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetLowerHistoryBound
public import TiltedIsing.Impl.Interface.ReplacementPatchHistorySum

/-! # Uniform bound for the actual three-stage history sum

This composes the first-fiber replacement-patch comparison with the transported SOS
lower-history budget (the proof of Proposition 3.25 [`prop:interface-positive-budget`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped ENNReal
noncomputable section

/-- The shifted first-fiber and SOS bounds give one absolute exponential rate for the actual
three-stage history sum restricted by base-component footprints. The constants and threshold
precede all reference surfaces, periods and finite patches. -/
theorem interfaceLowerHistoryThirdStageSum_uniformBound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1)
        (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))),
      (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 →
      interfaceLowerHistoryThirdStageSum (φ := φ) (hφ := hφ) t W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) := by
  obtain ⟨C₁,t₁,hC₁,hcompare⟩ := interfaceReplacementPatch_historySumComparison
  obtain ⟨C₂,t₂,hC₂,hlower⟩ := interfaceLowerHistoryPatchSum_le_sosBudget
  let C : ℝ := C₁ + C₂ * Real.exp (C₁ / 64)
  let t₀ : ℝ := max t₁ (max (t₂ + C₁) 0)
  refine ⟨C,t₀,?_,?_⟩
  · dsimp [C]
    positivity
  · intro t ht n Θ₁ Θ₂ φ hφ W hW
    have ht₁ : t₁ ≤ t := le_trans (le_max_left _ _) ht
    have htInner : max (t₂ + C₁) 0 ≤ t :=
      le_trans (le_max_right t₁ (max (t₂ + C₁) 0)) ht
    have htNonneg : 0 ≤ t :=
      le_trans (le_max_right (t₂ + C₁) 0) htInner
    have hexp_le_one : Real.exp (-t / 64) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      linarith
    let δ : ℝ := C₁ * Real.exp (-t / 64)
    have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; positivity
    have hδ_le : δ ≤ C₁ := by
      dsimp [δ]
      calc
        C₁ * Real.exp (-t / 64) ≤ C₁ * 1 :=
          mul_le_mul_of_nonneg_left hexp_le_one hC₁.le
        _ = C₁ := by ring
    have htshift : t₂ ≤ t - δ := by
      have htLower : t₂ + C₁ ≤ t :=
        le_trans (le_max_left (t₂ + C₁) 0) htInner
      linarith
    have hshiftExp : Real.exp (-(t - δ) / 64) ≤
        Real.exp (C₁ / 64) * Real.exp (-t / 64) := by
      calc
        Real.exp (-(t - δ) / 64) ≤ Real.exp (C₁ / 64 + -t / 64) := by
          apply Real.exp_le_exp.mpr
          linarith
        _ = Real.exp (C₁ / 64) * Real.exp (-t / 64) := by rw [Real.exp_add]
    have hrate : C₁ * Real.exp (-t / 64) +
        C₂ * Real.exp (-(t - δ) / 64) ≤ C * Real.exp (-t / 64) := by
      calc
        _ ≤ C₁ * Real.exp (-t / 64) +
            C₂ * (Real.exp (C₁ / 64) * Real.exp (-t / 64)) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hshiftExp hC₂.le)
        _ = C * Real.exp (-t / 64) := by dsimp [C]; ring
    have hfirst := hcompare t ht₁ n Θ₁ Θ₂ φ hφ W hW
    have hsecond := hlower (t - δ) htshift n Θ₁ Θ₂ φ hφ W hW
    let A := ENNReal.ofReal (Real.exp (C₁ * Real.exp (-t / 64) * W.card))
    have hproduct : A * interfaceLowerHistoryPatchSum
        (φ := φ) (hφ := hφ) (t - δ) W ≤
        A * ENNReal.ofReal (Real.exp (C₂ * Real.exp (-(t - δ) / 64) * W.card)) :=
      mul_le_mul_of_nonneg_left hsecond bot_le
    calc
      interfaceLowerHistoryThirdStageSum (φ := φ) (hφ := hφ) t W ≤
          A *
            interfaceLowerHistoryPatchSum (φ := φ) (hφ := hφ) (t - δ) W := hfirst
      _ ≤ A *
            ENNReal.ofReal (Real.exp
              (C₂ * Real.exp (-(t - δ) / 64) * W.card)) := hproduct
      _ = ENNReal.ofReal (Real.exp
            ((C₁ * Real.exp (-t / 64) +
                C₂ * Real.exp (-(t - δ) / 64)) * W.card)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg W.card)

end
end TiltedIsing.Impl.Interface

end
