-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceJetTransport

/-! # Ordinary tree-row budgets in the two jet conventions -/

public section

namespace TiltedIsing.Impl.RG

/-- The primitive ordinary row bounds needed for the centered spatial sums.
The row uses the actual covariance and spatial exponent. This budget applies
both to the physical shell and to its pairing in rescaled jet coordinates. -/
structure SourceRGTreeRowControl
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ s c₁ : ℝ) : Prop where
  kappa_nonneg : 0 ≤ κ
  scale_pos : 0 < s
  line_pos : 0 < c₁
  line_summable : ∀ l m, Summable (fun x => ‖g.value (l, x) (m, 0)‖ *
    jetKernelOneStepLineWeight κ s x)
  line_bound : ∀ l m, (∑' x, ‖g.value (l, x) (m, 0)‖ *
    jetKernelOneStepLineWeight κ s x) ≤ c₁ / s

/-- At scale at most one, the physical covariance satisfies the ordinary
row budget by bounding the additional nonnegative jet powers by one. -/
theorem JetKernelTreeShellControl.sourceTreeRows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) :
    SourceRGTreeRowControl g κ s c₁ where
  kappa_nonneg := S.kappa_nonneg
  scale_pos := S.scale_pos
  line_pos := S.line_pos
  line_summable := S.line_summable
  line_bound l m := (S.line_bound l m).trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right S.line_pos.le (pow_le_one₀ S.scale_pos.le hs)) S.scale_pos.le)

/-- In rescaled jet coordinates, the ordinary row budget holds at the
same physical scale and with the same spatial exponent. -/
theorem JetKernelTreeShellControl.sourceRescaledTreeRows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) :
    SourceRGTreeRowControl (sourceRGRescaledPairing g s) κ s c₁ where
  kappa_nonneg := S.kappa_nonneg
  scale_pos := S.scale_pos
  line_pos := S.line_pos
  line_summable l m := (S.rescaledLine_summable l m).1
  line_bound l m := (S.rescaledLine_summable l m).2

end TiltedIsing.Impl.RG
