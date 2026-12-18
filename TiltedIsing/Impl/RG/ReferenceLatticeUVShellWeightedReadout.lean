-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellCellBubble
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPairTail
import Mathlib.Tactic

/-! # Centered readout of the outer shell rectangle -/

public section
namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Centering the outer shell rectangle leaves the explicit difference of
zero-transfer bubbles. -/
theorem referenceLatticeTorusShellPair_outer_weighted_eq_centered_add_bubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (M : ℤ) (H N : ℕ) (hM : M ≤ 0) (hHN : H ≤ N)
    (ω : Bool)
    (hz : ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0)
    (v : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) → ℂ) (v₀ : ℂ)
    (hf : ∀ h j, Integrable (referenceLatticeTorusShellPair χ B h j ω ω)
      (referenceLatticePeriodQuotientMeasure B hB))
    (hv : ∀ h j, Integrable (fun x => v x * referenceLatticeTorusShellPair χ B h j ω ω x)
      (referenceLatticePeriodQuotientMeasure B hB)) :
    (∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
        ∫ x, v x * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) +
    (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
        ∫ x, v x * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) =
    (∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
        ∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) +
    (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
        ∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) +
    v₀ * (referenceLatticeTorusBubble χ B hB H ω 0 - referenceLatticeTorusBubble χ B hB N ω 0) := by
  have hc (h j : ℤ) :
      (∫ x, v x * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) =
      (∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) +
      v₀ * (∫ x, referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) := by
    simp_rw [sub_mul, integral_sub (hv h j) ((hf h j).const_mul v₀), integral_const_mul]
    ring
  simp_rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb := referenceLatticeTorusShellPair_outer_integrals_eq_bubble_sub χ B hB M H N hM hHN ω hz
  linear_combination v₀ * hb

/-- The weighted outer rectangle is controlled by its centered readout and
its zero-transfer bubble increment. -/
theorem referenceLatticeTorusShellPair_outer_weighted_bound
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (M : ℤ) (H N : ℕ) (hM : M ≤ 0) (hHN : H ≤ N)
    (ω : Bool)
    (hz : ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0)
    (v : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) → ℂ) (v₀ : ℂ)
    (hf : ∀ h j, Integrable (referenceLatticeTorusShellPair χ B h j ω ω)
      (referenceLatticePeriodQuotientMeasure B hB))
    (hv : ∀ h j, Integrable (fun x => v x * referenceLatticeTorusShellPair χ B h j ω ω x)
      (referenceLatticePeriodQuotientMeasure B hB)) :
    ‖(∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
        ∫ x, v x * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) +
    (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
        ∫ x, v x * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB)‖ ≤
    ‖(∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
        ∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB) +
    (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
        ∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ B h j ω ω x ∂referenceLatticePeriodQuotientMeasure B hB)‖ +
    ‖v₀‖ * ‖referenceLatticeTorusBubble χ B hB H ω 0 -
      referenceLatticeTorusBubble χ B hB N ω 0‖ := by
  rw [referenceLatticeTorusShellPair_outer_weighted_eq_centered_add_bubble
    χ B hB M H N hM hHN ω hz v v₀ hf hv]
  simpa only [norm_mul] using norm_add_le _ (v₀ *
    (referenceLatticeTorusBubble χ B hB H ω 0 - referenceLatticeTorusBubble χ B hB N ω 0))

end TiltedIsing.Impl.RG
