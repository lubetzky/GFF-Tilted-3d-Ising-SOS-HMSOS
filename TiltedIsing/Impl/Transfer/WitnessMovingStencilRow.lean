-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingTorusFourier
public import TiltedIsing.Impl.RG.TorusFirstTreesActualStencilRows
import Mathlib.Tactic

/-! # Uniform physical stencil rows of the matched fast covariance -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped ENNReal

/-- The same moving-family constants bound the symmetric contraction stencil
used by the rooted witness trees, in the physical quotient distance. -/
theorem witnessMovingStencilRow_le (F : DressedDispersionSourceFastFamily) :
    ∃ a G : ℝ, 0 < a ∧ 0 < G ∧
      ∀ (s : ℝ), 0 ≤ s → 2 * s ≤ a →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape) (y : Fin 3 → ℂ) (x : QuotientHexVertex (rgPeriodLattice T.basis)),
        (∑' q, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
          (witnessMovingFastQuotient F z y ∘ torusFirstStepModeQuotientEquiv T) x q) ≤
          ENNReal.ofReal G := by
  obtain ⟨a, M, ha, hM, hrow⟩ := witnessMovingFastPhysical_row_le F
  refine ⟨a, 24 * Real.exp (a * Real.sqrt 2) * M, ha, by positivity, ?_⟩
  intro s hs hsa z T y x
  let Γ := rgPeriodLattice T.basis
  let g := witnessMovingFastQuotient F z y ∘ torusFirstStepModeQuotientEquiv T
  have h := hrow z T y x
  rw [torusFirstTrees_kernelEdge_row_eq] at h
  unfold torusFirstTreesKernelDisplacementWeight at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at h
  change ENNReal.ofReal (firstStepTorusWeightedNorm Γ a g) ≤ ENNReal.ofReal M at h
  have hM' : firstStepTorusWeightedNorm Γ a g ≤ M :=
    (ENNReal.ofReal_le_ofReal_iff hM.le).mp h
  have hM'' : firstStepTorusWeightedNorm Γ (2 * s) g ≤ M := by
    apply le_trans _ hM'
    unfold firstStepTorusWeightedNorm
    apply Finset.sum_le_sum
    intro q _
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsa (Real.sqrt_nonneg _))) (norm_nonneg _)
  rw [ENNReal.tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (torusFirstTrees_stencilEdge_row_le Γ (2 * s) (by positivity) g x) bot_le).trans
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_ofNat (n := 12),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ firstStepTorusWeightedNorm Γ (2 * s) g := by
    unfold firstStepTorusWeightedNorm
    exact Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ = 24 * (Real.exp (2 * s * Real.sqrt 2) * firstStepTorusWeightedNorm Γ (2 * s) g) := by ring
    _ ≤ 24 * (Real.exp (a * Real.sqrt 2) * M) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsa (Real.sqrt_nonneg _)))
        hM'' hn (Real.exp_nonneg _)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
end
