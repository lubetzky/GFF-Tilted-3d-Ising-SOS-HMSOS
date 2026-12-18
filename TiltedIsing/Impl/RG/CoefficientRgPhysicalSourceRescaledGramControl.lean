-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceTreeRows
import Mathlib.Tactic

/-! # Uniform Gram bounds for the rescaled centered history -/

public section

namespace TiltedIsing.Impl.RG

/-- A rescaled Gram vector has the same relative displacement estimate as
the original vector. Both terms use the identical jet label. -/
theorem sourceShellRescaledVector_relativeDisplacement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s R : ℝ) (A : JetLeg × (ℤ × ℤ) → E)
    (hD : ∀ (l : JetLeg) (x y : ℤ × ℤ),
      ‖A (l, x) - A (l, y)‖ ≤
        R * ‖jetShellSite x - jetShellSite y‖ * ‖A (l, y)‖) :
    let B := jetKernelOneStepRescaledVector s (fun l => l.1.2.order) A
    ∀ (l : JetLeg) (x y : ℤ × ℤ),
      ‖B (l, x) - B (l, y)‖ ≤
        R * ‖jetShellSite x - jetShellSite y‖ * ‖B (l, y)‖ := by
  intro B l x y
  dsimp only [B, jetKernelOneStepRescaledVector, Prod.fst]
  rw [← smul_sub, norm_smul, norm_smul, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hD l x y) (norm_nonneg _)

/-- The jet rescaling moves every derivative power into the child
coefficient. The Gram bound then has numerical scale parameter one and
constant `cΓ * s`. Changing the spatial exponent to `κ * √s` keeps exactly
the same line weight. The moment and area factors in the spatial sum still
use the original physical scale `s` (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelTreeShellControl.exists_rescaledGramControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hR : 0 ≤ R) (hD : S.HasDisplacementBound R) :
    ∃ G : JetKernelTreeShellControl (sourceRGRescaledPairing g s)
      (κ * Real.sqrt s) 1 (c₁ / s) (cΓ * s), G.HasDisplacementBound R := by
  let := S.normedGroup
  let := S.innerSpace
  let A := jetKernelOneStepRescaledVector s (fun l => l.1.2.order) S.left
  let B := jetKernelOneStepRescaledVector s (fun l => l.1.2.order) S.right
  obtain ⟨hg, ha, hb, _, _⟩ := S.rescaledGram_of_displacement hR hD
  have hweight (x : ℤ × ℤ) :
      jetKernelOneStepLineWeight (κ * Real.sqrt s) 1 x =
        jetKernelOneStepLineWeight κ s x := by
    rw [jetKernelOneStepLineWeight, jetKernelOneStepLineWeight, one_mul,
      Real.sqrt_mul S.scale_pos.le, mul_assoc]
  refine ⟨{
    gramSpace := S.gramSpace
    left := A
    right := B
    kappa_nonneg := mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _)
    scale_pos := zero_lt_one
    line_pos := div_pos S.line_pos S.scale_pos
    gram_pos := mul_pos S.gram_pos S.scale_pos
    gram := hg
    left_bound := fun l => by simpa only [mul_one, one_pow] using ha l
    right_bound := fun l => by simpa only [mul_one, one_pow] using hb l
    line_summable := fun l m => by simpa only [hweight, sourceRGRescaledPairing] using (S.rescaledLine_summable l m).1
    line_bound := fun l m => by
      simpa only [hweight, sourceRGRescaledPairing, one_pow, mul_one, div_one] using (S.rescaledLine_summable l m).2
  }, ?_⟩
  exact ⟨sourceShellRescaledVector_relativeDisplacement s R S.left hD.1,
    sourceShellRescaledVector_relativeDisplacement s R S.right hD.2⟩

end TiltedIsing.Impl.RG
