-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteContinuous
public import TiltedIsing.Impl.RG.JetKernelTreeFullChart
import TiltedIsing.Impl.RG.JetKernelOneStepNormTransport
import TiltedIsing.Impl.RG.JetKernelPretrimComparison

/-! # The full pretrim chart and the trimming operator

The pretrim norm of eq. (5.13) [`eq:infrared-endpoint-norm`] retains the incoming spatial
scale and uses the outgoing engineering scale.
-/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Recoding the spatial coefficient gives the exact pretrim norm as
an existing full kernel norm. -/
theorem JetKernel.pretrimNorm_eq_normAt_sqrt_two
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) :
    K.pretrimNorm κ ρ s = K.normAt (Real.sqrt 2 * κ) ρ (s / 2) := by
  unfold JetKernel.pretrimNorm JetKernel.normAt
  apply tsum_congr
  intro n
  congr 1
  unfold JetKernel.pretrimDegreeNorm JetKernel.degreeNorm JetKernel.sectorNorm
  congr 1
  apply tsum_congr
  intro a
  congr 1
  funext z
  congr 1
  unfold jetPositionWeight
  congr 1
  let d := (jetPositionDiameter z.val : ℝ)
  have hd : 0 ≤ d := NNReal.coe_nonneg _
  have h : Real.sqrt (s * d) = Real.sqrt 2 * Real.sqrt (s / 2 * d) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  change κ * Real.sqrt (s * d) = Real.sqrt 2 * κ * Real.sqrt (s / 2 * d)
  rw [h]
  ring

/-- The full pretrim domain for the step out of `Q`. -/
@[expose] noncomputable def coefficientRgPretrimParameters
    (Q : JetKernelTreeNormParameters) : JetKernelTreeNormParameters :=
  { jetKernelHalfNormParameters Q with κ := Real.sqrt 2 * Q.κ }

/-- Sampling and subtraction are continuous linear from the full
pretrim domain to the ordinary next-scale irrelevant chart. -/
@[expose] noncomputable def coefficientRgPretrimTrim
    [JetSamplingKernel] (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (cR : ℝ) (hcR : 0 ≤ cR)
    (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
      ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s) :
    JetKernelTreeFullSpace p (coefficientRgPretrimParameters Q) →L[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) := by
  have hf (K : JetKernelTreeFullSpace p (coefficientRgPretrimParameters Q)) :
      K.val.pretrimNorm Q.κ Q.ρ Q.s < ⊤ := by
    rw [K.val.pretrimNorm_eq_normAt_sqrt_two Q.κ Q.ρ Q.s]
    exact K.property
  let L : JetKernelTreeFullSpace p (coefficientRgPretrimParameters Q) →ₗ[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
    { toFun := fun K => ⟨K.val.trim D k, K.val.trim_isIrrelevant D k,
        (htrim K.val).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf K))⟩
      map_add' := fun K V => by
        apply Subtype.ext
        exact JetKernel.trim_add_of_finiteAt
          (JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le Q.scale_pos.le (hf K))
          (JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le Q.scale_pos.le (hf V))
          hκ Q.rho_pos (half_pos Q.scale_pos) D k hd
      map_smul' := fun c K => by
        apply Subtype.ext
        exact JetKernel.trim_smul _ c D k }
  refine L.mkContinuous cR (fun K => ?_)
  change ((K.val.trim D k).normAt Q.κ Q.ρ (Q.s / 2)).toReal ≤
    cR * (K.val.normAt (Real.sqrt 2 * Q.κ) Q.ρ (Q.s / 2)).toReal
  rw [← K.val.pretrimNorm_eq_normAt_sqrt_two Q.κ Q.ρ Q.s,
    ← ENNReal.toReal_ofReal hcR, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf K).ne) (htrim K.val)

/-- The continuous trimming operator has the literal sampled value. -/
theorem coefficientRgPretrimTrim_val
    [JetSamplingKernel] (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (cR : ℝ) (hcR : 0 ≤ cR)
    (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
      ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)
    (K : JetKernelTreeFullSpace p (coefficientRgPretrimParameters Q)) :
    (coefficientRgPretrimTrim p Q hκ D k hd cR hcR htrim K).val = K.val.trim D k := rfl

end TiltedIsing.Impl.RG
