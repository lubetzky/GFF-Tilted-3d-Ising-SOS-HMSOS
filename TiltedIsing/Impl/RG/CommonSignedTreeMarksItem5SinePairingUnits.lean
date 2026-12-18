-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # The ordinary sine primitives in the paired field units -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A scalar in the pairing can be taken outside the complete signed
displacement sum. -/
theorem item5_sineWickCovariance_rescalePairing
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (a b : Option (Fin 2)) (l m : JetLeg × Pt) :
    sineWickCovariance (rescalePairing g ζ).value a b l m =
      ζ * sineWickCovariance g.value a b l m := by
  simp only [sineWickCovariance, rescalePairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Moving from the old pairing to the actual paired covariance scales
both ordinary budgets by the same scalar norm. The displacement radius
stays fixed, and the moved Gram slots stay on the same realization. -/
noncomputable def SineBranchShellControl.rescale {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ M : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ M) (ζ : ℂ) (hζ : ζ ≠ 0) :
    {T : SineBranchShellControl (rescalePairing g ζ) κ s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M //
      T.radius = S.radius} := by
  let T := rescalePairing_shellControl S.shell ζ ‖ζ‖ (norm_pos_iff.mpr hζ) le_rfl
  refine ⟨⟨T, S.radius, S.radius_nonneg, S.radius_le, ?_, ?_⟩, rfl⟩
  · let gramNorm := S.shell.normedGroup
    let gramInner := S.shell.innerSpace
    let d : ℂ := (Real.sqrt ‖ζ‖ : ℝ)
    let e := d⁻¹ * ζ
    change (∀ (l : JetLeg) (x y : Pt), ‖d • S.shell.left (l, x) - d • S.shell.left (l, y)‖ ≤
        S.radius * ‖jetShellSite x - jetShellSite y‖ * ‖d • S.shell.left (l, y)‖) ∧
      ∀ (l : JetLeg) (x y : Pt), ‖e • S.shell.right (l, x) - e • S.shell.right (l, y)‖ ≤
        S.radius * ‖jetShellSite x - jetShellSite y‖ * ‖e • S.shell.right (l, y)‖
    constructor
    · intro l x y
      rw [← smul_sub, norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (S.displacement.1 l x y) (norm_nonneg d)
    · intro l x y
      rw [← smul_sub, norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (S.displacement.2 l x y) (norm_nonneg e)
  · intro l m a b
    simp only [item5_sineWickCovariance_rescalePairing, norm_mul, mul_assoc, tsum_mul_left]
    refine ⟨(S.lines l m a b).1.mul_left ‖ζ‖, ?_⟩
    have h := mul_le_mul_of_nonneg_left (S.lines l m a b).2 (norm_nonneg ζ)
    convert h using 1
    ring

end TiltedIsing.Impl.RG.Packet3
