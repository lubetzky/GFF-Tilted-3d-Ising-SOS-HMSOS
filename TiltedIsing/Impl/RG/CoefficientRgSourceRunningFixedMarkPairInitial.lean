-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkIncoming
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
import Mathlib.Tactic

/-! # The two-source reserve at the incoming endpoint -/

public section

namespace TiltedIsing.Impl.RG

/-- The stronger first-step norm pays the scale-zero connecting weight
while retaining the weaker norm for propagation on later shells. -/
theorem sourceRGFixedMarkPairWordMass_le_of_doubledWeight
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ ρ Y : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let s := infraredScale D.shell j
    let R := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e))
    let weak := sourceRGFixedMarkWordRow D g H V w j κ ρ e
    let strong := sourceRGFixedMarkWordRow D g H V w j (2 * κ) ρ e
    Summable strong → (∑' z, strong z) ≤ Y →
    Summable weak ∧ (∑' z, weak z) ≤ Y * Real.exp (-R) := by
  intro s R weak strong hsStrong hStrong
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hweak (z : SourceRGFixedMarkWord) : 0 ≤ weak z := by
    dsimp only [weak, sourceRGFixedMarkWordRow, sourceRGFixedMarkWordWeight,
      sourceRGFixedMarkOutgoingWeight]
    positivity
  have hdom (z : SourceRGFixedMarkWord) : weak z * Real.exp R ≤ strong z := by
    let a := ρ ^ z.1.val * s ^ ((z.1.val : ℝ) / 2 - 1) *
      s ^ jetWordOrder (fun k => (z.2 k).1) / (z.1.val.factorial : ℝ)
    let c := ‖coefficientRgSourceTaylorReadout (fun t => sourceRGSourceFieldDifference D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) (F := E) j t z.1.val
      (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖
    let b (k : ℝ) := sourceRGFixedMarkOutgoingWeight k s (fun i => (z.2 i).2) (Subtype.val ∘ e)
    have he (k : ℝ) : sourceRGFixedMarkWordRow D g H V w j k ρ e z = a * c * b k := by
      unfold sourceRGFixedMarkWordRow sourceRGFixedMarkWordWeight a c b
      ring
    change sourceRGFixedMarkWordRow D g H V w j κ ρ e z * Real.exp R ≤
      sourceRGFixedMarkWordRow D g H V w j (2 * κ) ρ e z
    rw [he κ, he (2 * κ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by unfold a; positivity) (norm_nonneg _))
    exact sourceRGFixedMarkOutgoingWeight_mul_mergerReserve_le hκ hs.le _ _
  have hsum := hsStrong.of_nonneg_of_le
    (fun z => mul_nonneg (hweak z) (Real.exp_nonneg _)) hdom
  refine ⟨(summable_mul_right_iff (Real.exp_pos R).ne').mp hsum, ?_⟩
  have h := (hsum.tsum_le_tsum hdom hsStrong).trans hStrong
  rw [tsum_mul_right] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos R)]
  exact h

end TiltedIsing.Impl.RG

end
