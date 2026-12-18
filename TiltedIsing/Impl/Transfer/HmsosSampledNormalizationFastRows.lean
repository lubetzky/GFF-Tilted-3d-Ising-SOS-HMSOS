-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels

/-! # Fast row bounds from the selected HMSOS first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- The actual fast kernel inherits the selected first step's common spatial
exponent and row mass. The tree weight in the first-step data also controls
the Fourier-image weight used by the ultraviolet comparison. The covariance
equality keeps this bound on the same compensated input (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosSampledNormalizationFirstStep.fastRows
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) (w : W)
    (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar) :
    let a := S.constants.rowExponent
    let g := dressedSourceFastSpatialMatrixElement (S.exactZero w).toFast y
    Summable (fun x => firstIntegrationSpatialWeight a x * ‖g x‖) ∧
      firstStepPlanarWeightedNorm a g ≤ S.constants.rowMass := by
  intro a g
  let D := S.family w
  have hle (x : HexCoord) : firstIntegrationSpatialWeight a x * ‖g x‖ ≤
      firstIntegrationTreeSpatialWeight a x * D.envelope x := by
    have hweight : firstIntegrationSpatialWeight a x ≤ firstIntegrationTreeSpatialWeight a x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) S.constants.rowExponent_pos.le)
    have hkernel : ‖g x‖ ≤ D.envelope x := by
      simpa only [D, g, S.covariance_eq] using D.ordinary_le y x
    exact mul_le_mul hweight hkernel (norm_nonneg _) (Real.exp_pos _).le
  have hsum := D.envelope_summable.of_nonneg_of_le
    (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg (g x))) hle
  exact ⟨hsum, (hsum.tsum_le_tsum hle D.envelope_summable).trans D.envelope_mass⟩

end TiltedIsing.Impl.Transfer
