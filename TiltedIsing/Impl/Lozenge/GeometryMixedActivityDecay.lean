-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedBudgetBound

/-!
# Paying for good footprint mass with defect excess

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: minimum excess is two per support square. With
payRateB ≤ β/4, the β/2 activity pays exp(payRate|Pφ(D)|) for every good support.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- One summand in the good mass, retaining its source cutoff. -/
def mixedSupportGoodMass (φ : PlanarFootprintReference) (β : ℝ) (D : Finset Square) : ℝ :=
  if ((footprintStackPattern φ.spin D).card : ℝ) < historyBudget β * D.card
    then (footprintStackPattern φ.spin D).card else 0

theorem mixedSupportGoodMass_nonneg (φ : PlanarFootprintReference) (β : ℝ) (D : Finset Square) :
    0 ≤ mixedSupportGoodMass φ β D := by
  unfold mixedSupportGoodMass
  split_ifs <;> positivity

/-- The source excess comparison, before summing over E (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
theorem mixedSupportGoodMass_payment (φ : PlanarFootprintReference) (β payRate : ℝ)
    (hβ : 0 ≤ β) (hpayRate : 0 ≤ payRate) (hpay : payRate * historyBudget β ≤ β / 4)
    (D : Finset Square) (E : ℕ) (hE : 2 * D.card ≤ E) :
    payRate * mixedSupportGoodMass φ β D ≤ β / 2 * E := by
  have hc : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  have hEr : 2 * (D.card : ℝ) ≤ E := by exact_mod_cast hE
  unfold mixedSupportGoodMass
  split_ifs with hg
  · have hh := mul_le_mul_of_nonneg_left hg.le hpayRate
    have hp := mul_le_mul_of_nonneg_right hpay hc
    have hmin := mul_le_mul_of_nonneg_left hEr hβ
    nlinarith
  · simpa only [mul_zero] using
      (mul_nonneg (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg E))

/-- Actual HMSOS activities pay the extracted good-footprint factor
(the proof of Proposition 3.12 [`prop:mixed-envelopes`]). Forbidden small excess counts are proved zero. -/
theorem hmsosDefectActivity_goodMass_decay (φ : PlanarFootprintReference) (β payRate : ℝ)
    (hβ : 0 ≤ β) (hpayRate : 0 ≤ payRate) (hpay : payRate * historyBudget β ≤ β / 4)
    (D : Finset Square) (hD : IsPlanarDefectSupport D) :
    hmsosDefectActivity φ β D ≤
      ENNReal.ofReal (Real.exp (-payRate * mixedSupportGoodMass φ β D)) *
        hmsosDefectActivity φ (β / 2) D := by
  unfold hmsosDefectActivity
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro E
  by_cases hE : 2 * D.card ≤ E
  · have hp := mixedSupportGoodMass_payment φ β payRate hβ hpayRate hpay D E hE
    have he : Real.exp (-β * (E : ℝ)) ≤
        Real.exp (-payRate * mixedSupportGoodMass φ β D) * Real.exp (-(β / 2) * E) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    calc
      _ ≤ ((HMSOSOneStepPreimages (TiltedIsing.columnHeight φ.spin) D E).ncard : ENNReal) *
          ENNReal.ofReal (Real.exp (-payRate * mixedSupportGoodMass φ β D) *
            Real.exp (-(β / 2) * E)) := mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _
      _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]; ring
  · have hz := (correctCount (TiltedIsing.columnHeight φ.spin) D hD.1 hD.2).2 E
      (Or.inr (Nat.lt_of_not_ge hE))
    have hz' : (HMSOSOneStepPreimages (TiltedIsing.columnHeight φ.spin) D E).ncard = 0 := by
      have hl := hmsosOneStepPreimageCount_le (TiltedIsing.columnHeight φ.spin) D E
      omega
    simp only [hz',Nat.cast_zero,zero_mul,mul_zero,le_refl]

end
end TiltedIsing.Impl.Lozenge
