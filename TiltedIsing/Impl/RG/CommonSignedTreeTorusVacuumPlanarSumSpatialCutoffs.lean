-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSectionPairing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindow
import Mathlib.Tactic

/-! # The spatial cutoff difference is the native shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Weak51

/-- Adding the native shell to the correction before spatial
restriction gives the second unabsorbed cutoff, including on
derivative legs. This uses explicit linear Fourier summation on a
common finite mesh and the entrywise limit. -/
theorem vacuumPlanarSpatial_cutoffs_add_firstShell_of_support
    (O : AdaptedInfraredCutoffData) (R : ℝ) :
    let N := movingNativeChart O
    let C := vacuumPlanarSectionDiagonal O 0
    let H := adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0
    (∀ w, Continuous (C w)) → (∀ w, Continuous (H w)) →
    (∀ w q, C w q ≠ 0 → ‖q‖ ≤ R) → (∀ w q, H w q ≠ 0 → ‖q‖ ≤ R) →
    ∀ l r, (sourceRGShellPairing O C).value l r + (sourceRGShellPairing N H).value l r =
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 1)).value l r := by
  intro N C H hCc hHc hCs hHs l r
  have hs (w : Fin 2) (q : ℝ × ℝ) : C w q + H w q =
      vacuumPlanarSectionDiagonal O 1 w q :=
    vacuumPlanarSectionDiagonal_zero_add_firstShell O w q
  let K := fun w q => C w q + H w q
  have hK : K = vacuumPlanarSectionDiagonal O 1 := funext (fun w => funext (hs w))
  have hKc (w : Fin 2) : Continuous (K w) := (hCc w).add (hHc w)
  have hKs (w : Fin 2) (q : ℝ × ℝ) (h : K w q ≠ 0) : ‖q‖ ≤ R := by
    by_cases hc : C w q = 0
    · exact hHs w q (fun hH => h (by simp only [K, hc, hH, add_zero]))
    · exact hCs w q hc
  have hSum (h : ℝ) :
      (vacuumPlanarSectionPairing O.shell.p C R h).value l r +
        (vacuumPlanarSectionPairing N.shell.p H R h).value l r =
      (vacuumPlanarSectionPairing O.shell.p K R h).value l r := by
    simp only [vacuumPlanarSectionPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing]
    split_ifs
    · simp only [jetShellInverseDensity, K, mul_add, Finset.sum_add_distrib]
    · rw [add_zero]
  have h₁ := (vacuumPlanarSectionPairing_tendsto_of_support O C R hCc hCs l r).add
    (vacuumPlanarSectionPairing_tendsto_of_support N H R hHc hHs l r)
  have h₂ := vacuumPlanarSectionPairing_tendsto_of_support O K R hKc hKs l r
  exact (tendsto_nhds_unique (h₁.congr' (Eventually.of_forall hSum)) h₂).trans
    (congrArg (fun Q => (sourceRGShellPairing O Q).value l r) hK)

end TiltedIsing.Impl.RG.Packet3

