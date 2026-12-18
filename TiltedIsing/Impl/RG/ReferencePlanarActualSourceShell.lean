-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegrationGramAdapter
public import TiltedIsing.Impl.RG.JetKernelShellRealization

/-! # Actual adapted source shell bounds

The differentiated Gram and weighted line estimates for the dressed family
supply the source shell record at every scale, with common constants.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The actual adapted multipliers satisfy the source shell bounds uniformly
on the dressed parameter ball and at every scale. -/
theorem referencePlanar_actualSourceShell_bounds
    (F : DressedDispersionSourceFamilySmall) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j : ℕ,
        SourceRGShellBounds (F.adaptedShellData y) j κ c₁ cΓ
          (fun w => adaptedInfraredShellMultiplier (F.adaptedShellData y) j w) := by
  obtain ⟨κ, c₁, cΓ, hκ, h₁, hΓ, hcontrol⟩ :=
    dressedSourceRGShellPairing_treeControl F
  refine ⟨κ, c₁, cΓ, hκ, h₁, hΓ, ?_⟩
  intro y j
  refine ⟨⟨?_, hcontrol y j⟩, ?_⟩
  · intro w
    exact jetAdaptedShell_G3 (F.adaptedShellData y) j w
  · intro w n
    exact (adaptedInfraredShellMultiplier_contDiff (F.adaptedShellData y) j w).of_le (by simp)

/-- Shell control persists when the nonnegative spatial exponent is reduced. -/
theorem referencePlanar_shellControl_mono
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ κ' s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hκ' : 0 ≤ κ') (hκ : κ' ≤ κ) :
    Nonempty (JetKernelTreeShellControl g κ' s c₁ cΓ) := by
  have hw (x : ℤ × ℤ) : jetKernelOneStepLineWeight κ' s x ≤
      jetKernelOneStepLineWeight κ s x := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)
  have hpoint (l m : JetLeg) (x : ℤ × ℤ) :
      ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ' s x ≤
      ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x :=
    mul_le_mul_of_nonneg_left (hw x) (norm_nonneg _)
  refine ⟨{ S with
    kappa_nonneg := hκ'
    line_summable := ?_
    line_bound := ?_ }⟩
  · intro l m
    exact Summable.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _)
      (Real.exp_pos _).le) (hpoint l m) (S.line_summable l m)
  · intro l m
    exact ((Summable.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _)
        (Real.exp_pos _).le) (hpoint l m) (S.line_summable l m)).tsum_le_tsum
      (hpoint l m) (S.line_summable l m)).trans (S.line_bound l m)

end TiltedIsing.Impl.RG
