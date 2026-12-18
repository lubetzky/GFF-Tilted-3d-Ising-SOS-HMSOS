-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepTaylorCumulants
import Mathlib.Tactic

/-! # Passing an absolute cumulant bound to the source-marked norm

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The marked support and its exponential weight are
kept throughout the summation over original cumulant tuples.
-/

public section
open Classical
open scoped BigOperators ENNReal NNReal
namespace TiltedIsing.Impl.RG

/-- The absolute original-cumulant series with both kinds of spatial
root retained, the proof of Theorem 5.13 [`thm:bulk-first-step`]. This is a positive comparison quantity,
distinct from the complex effective kernel. -/
@[expose] noncomputable def firstBulkSourceMarkedAbsoluteSeries {I : Type*}
    (X : I → Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) : ℝ≥0∞ :=
  ⨆ x : FieldOccurrence, ∑' i : I, ∑' S : Finset FieldOccurrence, ∑' m : FirstBulkSourceMultiIndex,
    if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖X i S m‖*c.val^S.card*(ρ : ℝ)^firstBulkSourceDegree m*
        Real.exp (a.val*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0

/-- The actual summed complex kernel is bounded by the absolute
original tuple series, with all source locations and all Taylor
multiplicities retained. This includes the scalar marked terms. -/
theorem firstBulkSourceMarkedNorm_tsum_le {I : Type*}
    (X : I → Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) :
    firstBulkSourceMarkedNorm (fun S m => ∑' i, X i S m) a c ρ ≤
      firstBulkSourceMarkedAbsoluteSeries X a c ρ := by
  unfold firstBulkSourceMarkedNorm firstBulkSourceMarkedAbsoluteSeries
  apply iSup_mono
  intro x
  calc
    _ ≤ ∑' S : Finset FieldOccurrence, ∑' m : FirstBulkSourceMultiIndex, ∑' i : I,
        if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
          (‖X i S m‖*c.val^S.card*(ρ : ℝ)^firstBulkSourceDegree m*
            Real.exp (a.val*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro S
      apply ENNReal.tsum_le_tsum
      intro m
      by_cases hx : x ∈ firstBulkSourceMarkedSupport S m
      · simp only [hx,ite_true]
        let weight := c.val^S.card*(ρ : ℝ)^firstBulkSourceDegree m*
          Real.exp (a.val*anchoredTreeLength (firstBulkSourceMarkedSupport S m))
        have hw : 0 ≤ weight := by
          have hc : 0 ≤ c.val := c.property.le
          have hρ : 0 ≤ (ρ : ℝ) := ρ.property
          dsimp [weight]
          positivity
        have hnorm : ENNReal.ofReal ‖∑' i, X i S m‖ ≤
            ∑' i, ENNReal.ofReal ‖X i S m‖ := by
          simpa only [ofReal_norm] using (enorm_tsum_le_tsum_enorm (f := fun i => X i S m))
        have h := mul_le_mul_of_nonneg_right hnorm (show 0 ≤ ENNReal.ofReal weight from bot_le)
        rw [← ENNReal.tsum_mul_right] at h
        simpa only [← ENNReal.ofReal_mul (norm_nonneg _),weight,mul_assoc] using h
      · simp only [hx,ite_false,tsum_zero,le_refl]
    _ = _ := by
      let f := fun (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) (i : I) =>
        if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
          (‖X i S m‖*c.val^S.card*(ρ : ℝ)^firstBulkSourceDegree m*
            Real.exp (a.val*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0
      change (∑' S, ∑' m, ∑' i, f S m i) = ∑' i, ∑' S, ∑' m, f S m i
      calc
        _ = ∑' S, ∑' i, ∑' m, f S m i := by
          apply tsum_congr
          intro S
          exact ENNReal.tsum_comm
        _ = _ := ENNReal.tsum_comm

end TiltedIsing.Impl.RG
