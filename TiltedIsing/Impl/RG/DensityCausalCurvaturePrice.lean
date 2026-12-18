-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCurvatureComparison
public import TiltedIsing.Impl.RG.RouteBOldUnitBounds

import all TiltedIsing.Impl.RG.RouteBPhysicalCovariance
import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterCausalShell
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.Packet7R1

/-- At a common real scalar history the old-unit pairing price is twice
the causal curvature scale, times the ratio needed to fit the normalized
curvature Gram bound into the ordinary reserve. -/
theorem packet8Density_relativePairing_of_causalCurvature
    (A : AdaptedInfraredCutoffData) (D : KernelChart) (hD : D.loc = .taylor)
    (hs : D.shell = A.shell) (hp : D.p = A.shell.p)
    (X Y : Item5PrescribedExpansion D) (z : ℕ → ℝ) (j : ℕ)
    {κ C Γ γ M : ℝ} (hC : 0 < C) (hΓ : 0 < Γ)
    (hz : ∀ t ≤ j, |z t| ≤ 1 / 4)
    (hHist : X.history = Y.history) (hRatio : (Y.history j).2 = (z j : ℂ)) :
    let Z := criticalCumulativeNormalization z
    let g (r : Bool) := criticalCausalShells (criticalHalfCutoff A)
      (criticalMatchingShell (criticalHalfCutoff A) (adaptedInfraredCutoff A 0) r) z Z r j
    let μ := infraredScale A.shell j / Z (j - 1)
    let Q := max 1 (γ / Γ)
    X.toPrimitive.paired j = hp.symm ▸ sourceRGShellPairing A (g true) →
    Y.toPrimitive.paired j = hp.symm ▸ sourceRGShellPairing A (g false) →
    SourceRGShellBounds A j κ C Γ (g true) →
    SourceRGShellBounds A j κ C γ (fun w q => (μ : ℂ)⁻¹ * (g false w q - g true w q)) →
    (0 ≤ 2 * (Q * μ) ∧ X.RelativePairing Y j κ C Γ M (2 * (Q * μ))) ∧
      2 * (Q * μ) ≤ (2 * Q * A.shell.dStar.val) * decay (1 / 8) ^ j := by
  intro Z g μ Q hX hY hShell hCurv
  obtain ⟨hμ, hDecay⟩ := coefficientRgCausalShell_curvatureFactor_le_geometric A.shell
    z Z rfl (fun _ => rfl) j hz
  have hQ : 1 ≤ Q := le_max_left _ _
  have hγ : γ ≤ Q * Γ := (div_le_iff₀ hΓ).mp (le_max_right _ _)
  have hPrice : 0 ≤ Q * μ := mul_nonneg (zero_le_one.trans hQ) hμ.le
  obtain ⟨hLine, hEntry⟩ := packet8RouteB_curvatureDifference_of_normalized
    hμ (g false) (g true) hShell hCurv
  have hSmallY : ‖(Y.history j).2‖ ≤ 1 / 2 := by
    rw [hRatio, Complex.norm_real, Real.norm_eq_abs]
    exact (hz j le_rfl).trans (by norm_num)
  have hSmallX : ‖(X.history j).2‖ ≤ 1 / 2 := by simpa only [hHist] using hSmallY
  obtain ⟨S⟩ := hShell.1.2
  have hS' : Nonempty (JetKernelTreeShellControl (X.toPrimitive.paired j) κ
      (infraredScale D.shell j) C Γ) := by
    rw [hs, hX]
    exact routeB_castPair_control hp.symm S
  obtain ⟨S'⟩ := hS'
  have hXv l m : (X.toPrimitive.paired j).value l m =
      (sourceRGShellPairing A (g true)).value l m := by rw [hX, routeB_castPair_value]
  have hYv l m : (Y.toPrimitive.paired j).value l m =
      (sourceRGShellPairing A (g false)).value l m := by rw [hY, routeB_castPair_value]
  have hScale : 0 < infraredScale A.shell j := by simpa only [hs] using S'.scale_pos
  refine ⟨⟨mul_nonneg (by norm_num) hPrice, ?_⟩, ?_⟩
  · have hLine' : μ * C ≤ Q * μ * C :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hμ.le hQ) hC.le
    have hEntry' : μ * γ ≤ Q * μ * Γ := by
      calc
        _ ≤ μ * (Q * Γ) := mul_le_mul_of_nonneg_left hγ hμ.le
        _ = _ := by ring
    have h := packet8RouteB_relativePairing_of_preparedDifference X Y hD j (M := M)
      (d := Q * μ) hSmallX hSmallY S' (by
        simp only [hs, hXv, hYv]
        intro l m
        refine ⟨(hLine l m).1, (hLine l m).2.trans ?_⟩
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLine' hScale.le)
          (pow_nonneg hScale.le _)) (by
        simp only [hs, hXv, hYv]
        intro l m
        exact (hEntry l m).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hEntry' hScale.le) (pow_nonneg hScale.le _)))
    simpa only [hHist, sub_self, norm_zero, mul_zero, add_zero] using h
  · have hBase : (2 / 3 : ℝ) ≤ decay (1 / 8) := by
      have h : (2 / 3 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
        apply (le_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 (by norm_num))).mpr
        norm_num
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      calc
        _ ≤ _ := h
        _ = decay (1 / 2) := by
          rw [decay, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc
      _ = (2 * Q) * μ := by ring
      _ ≤ (2 * Q) * (A.shell.dStar.val * (2 / 3 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left hDecay (mul_nonneg (by norm_num) (zero_le_one.trans hQ))
      _ = (2 * Q * A.shell.dStar.val) * (2 / 3 : ℝ) ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hBase j)
        (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hQ)) A.shell.dStar.property.le)

end TiltedIsing.Impl.RG.Packet3
