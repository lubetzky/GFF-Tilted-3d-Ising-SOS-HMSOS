-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSectorPartition
public import TiltedIsing.Impl.RG.JetKernelTrimming
public import TiltedIsing.Impl.RG.JetKernelPretrimComparison
public import TiltedIsing.Impl.RG.JetKernelNormAlgebra
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
import Mathlib.Tactic

/-!
# Assembly of the trimming norm from disjoint input masses
 This module isolates the numerical finite-word
bound from the already constructed kernel and its complete norm.
The conditional assembly helper is not asserted as the trimming estimate.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Exact norm assembly: a bound on the actual ordered remainder
mass on the non-irrelevant input sectors yields the complete trimming
bound, without charging the retained sectors a second time. -/
theorem JetKernel.trim_normAt_le_of_remainder_mass_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (C : ENNReal) (hC : 1 ≤ C)
    (hrem :
      (∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        (((n + 2).factorial : ENNReal)⁻¹ *
          jetRelativeMass (K.trimRelativeCoefficients D k) κ (s / 2) (n + 1))) ≤
        C * K.nonIrrelevant.pretrimNorm κ ρ s) :
    (K.trim D k).normAt κ ρ (s / 2) ≤ C * K.pretrimNorm κ ρ s := by
  calc
    _ ≤ K.retainIrrelevant.normAt κ ρ (s / 2) +
        (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).normAt κ ρ (s / 2) :=
      JetKernel.add_normAt_le _ _ κ ρ (s / 2) (by positivity)
    _ ≤ K.retainIrrelevant.pretrimNorm κ ρ s +
        C * K.nonIrrelevant.pretrimNorm κ ρ s :=
      add_le_add (K.retainIrrelevant.normAt_half_le_pretrimNorm κ ρ s hκ hs)
        ((JetKernel.ofRelative_normAt_le p _ κ ρ (s / 2)).trans hrem)
    _ ≤ C * K.retainIrrelevant.pretrimNorm κ ρ s +
        C * K.nonIrrelevant.pretrimNorm κ ρ s := by
      apply add_le_add _ le_rfl
      simpa only [one_mul] using
        (mul_le_mul_left hC (K.retainIrrelevant.pretrimNorm κ ρ s))
    _ = _ := by rw [← mul_add, K.pretrimNorm_partition]

/-- The trimming estimate on already irrelevant sectors, with exactly constant one
and no sampling constant, even when the norm is infinite. -/
theorem JetKernel.IsIrrelevant.trim_normAt_half_le_pretrimNorm
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsIrrelevant)
    (D : InfraredShellData) (k : ℕ) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    (K.trim D k).normAt κ ρ (s / 2) ≤ K.pretrimNorm κ ρ s := by
  rw [hK.trim_eq D k]
  exact K.normAt_half_le_pretrimNorm κ ρ s hκ hs

end TiltedIsing.Impl.RG
