-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExport
public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import TiltedIsing.Impl.RG.CriticalFlowCanonicalOrientationNormalization
import all TiltedIsing.Impl.RG.CriticalFlowPressureChart
import TiltedIsing.Impl.RG.CriticalFlowCofinalTori
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import Mathlib.Tactic

/-! # Transport of the common canonical normalization on cofinal slices -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Topology Transfer

/-- The deleted-determinant normalization uses the canonical number of
black sites and the real bulk exponent, including the original weight
gauge (canonical normalization bound). -/
theorem coefficientRgCanonicalSourceNormalization_eq_exp_volume
    (T : RGTorusShape) (D : FourierTorus → ℂ) (Δ : ℂ) :
    hmsosCanonicalSourceNormalization T D Δ =
      Real.exp (coefficientRgCanonicalVolume T * hmsosCanonicalBulkExponent D Δ) := by
  rw [hmsosCanonicalSourceNormalization, coefficientRgCanonicalVolume_eq_periodDet] <;> rfl

/-- Every sufficiently large admitted torus in a cofinal sequence has
the same positive partition function in the two comparisons. Taking
the pressure limit identifies the two real exponents for a general slice. -/
theorem coefficientRgCanonicalBulkExponent_eq_of_cofinal_normalization
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori)
    (hscale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    {N₁ N₂ : ℕ} {c₁ C₁ p₁ c₂ C₂ p₂ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂)
    (h₁ : HmsosTunedBulkNormalizationAt hb hξ w N₁ c₁ C₁ p₁)
    (h₂ : HmsosTunedBulkNormalizationAt hb hξ w N₂ c₂ C₂ p₂) :
    p₁ = p₂ := by
  let P (k : ℕ+) := hmsosFiniteCanonicalPressure (F.torusCoefficient β ξ (T k) (hT k))
    (coefficientRgLogLiquidCoordinates w)
  have hV := packetFiveVolume_tendsto F.shapeConstant_pos (fun k => F.bounded_shape _ (hT k)) hscale
  have hLimit {N : ℕ} {c C p : ℝ} (hc : 0 < c) (hC : 0 < C)
      (hn : HmsosTunedBulkNormalizationAt hb hξ w N c C p) :
      Tendsto P atTop (𝓝 (p - Real.log w.a)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hRate := hV.const_div_atTop (|Real.log c| + |Real.log C|)
    have hErr : ∀ᶠ k in atTop, ‖P k - (p - Real.log w.a)‖ ≤
        (|Real.log c| + |Real.log C|) / coefficientRgCanonicalVolume (T k) := by
      filter_upwards [hscale.eventually_ge_atTop N] with k hk
      exact Packet3.coefficientRgFinitePressure_error_le_of_bulkNormalization hb hξ (hT k)
        (rgTorusPerfectEdgeMatching_nonempty (T k)) w hc hC hk hn
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hErr hRate
  have hp := tendsto_nhds_unique (hLimit hc₁ hC₁ h₁) (hLimit hc₂ hC₂ h₂)
  linarith only [hp]

/-- The physical all-unit-twist inequality can use the normalization
of another zero-source calculation of the same canonical partition.
Both calculations must have two-sided control on a cofinal slice.
This transport identifies the real exponent in the estimate. -/
theorem Packet3.physicalT3SourceAt_of_cofinal_normalization
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori)
    (hscale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    (D₁ D₂ : FourierTorus → ℂ) (Δ₁ Δ₂ : ℂ)
    (S : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ)
    (R C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (H : ℝ)
    {N₁ N₂ : ℕ} {c₁ C₁ c₂ C₂ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂)
    (h₁ : HmsosTunedBulkNormalizationAt hb hξ w N₁ c₁ C₁ (hmsosCanonicalBulkExponent D₁ Δ₁))
    (h₂ : HmsosTunedBulkNormalizationAt hb hξ w N₂ c₂ C₂ (hmsosCanonicalBulkExponent D₂ Δ₂))
    (hs : Packet3.PhysicalT3SourceAt hb hξ w D₁ Δ₁ S R C N H) :
    Packet3.PhysicalT3SourceAt hb hξ w D₂ Δ₂ S R C N H := by
  have hp := coefficientRgCanonicalBulkExponent_eq_of_cofinal_normalization hb hξ w T hT
    hscale hc₁ hC₁ hc₂ hC₂ h₁ h₂
  intro E U hU hshape hsize A hA y hy hunit
  have hnorm : hmsosCanonicalSourceNormalization U D₂ Δ₂ =
      hmsosCanonicalSourceNormalization U D₁ Δ₁ := by
    rw [coefficientRgCanonicalSourceNormalization_eq_exp_volume,
      coefficientRgCanonicalSourceNormalization_eq_exp_volume, hp]
  rw [hnorm]
  exact hs E U hU hshape hsize A hA y hy hunit

end TiltedIsing.Impl.RG
