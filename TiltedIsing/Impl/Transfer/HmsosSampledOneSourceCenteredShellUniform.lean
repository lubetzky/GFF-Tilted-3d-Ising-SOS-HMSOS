-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticOutgoingCount
public import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelectedRowsUniform
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import Mathlib.Tactic

/-! # Common primitive shell estimates for the centered one-source chart -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff

/-- Choose a spatial exponent below the cap used by retained sampling.
The common Gram and selected-line bounds concern the same pairing and
precede the adapted chart and the shell index (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledCenteredSourceShell_uniform_of_jets
    {I A B κCap : ℝ} (hI : 0 < I) (hA : 0 < A) (hB : 0 < B) (hCap : 0 < κCap) :
    ∃ κ c₁ cΓ C : ℝ, 0 < κ ∧ κ ≤ κCap ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        ‖D.A.symm.toContinuousLinearMap‖ ≤ I → (D.shell.dStar : ℝ) ≤ 1 →
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        Nonempty (HmsosSampledCenteredSourceShell D j (sourceRGShellPairing D G)
          κ c₁ cΓ C (4 * I)) := by
  let R := 2 * max I 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨C, c, hC, hc, hspatial⟩ :=
    coefficientRgShellMultiplier_spatial_of_rescaledSupport R 1 A B hR one_pos hA hB
  obtain ⟨Coff, coff, hCoff, hcoff, hoff⟩ := sourceRGShellRescaledParentAxisRow_of_uniformJets hI.le hA hB
  let κ := min (c / 2) (min (coff / 2) κCap)
  have hκ : 0 < κ := lt_min (half_pos hc) (lt_min (half_pos hcoff) hCap)
  have hκCap : κ ≤ κCap := (min_le_right _ _).trans (min_le_right _ _)
  let mass := A * ((volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal + 1)
  let K := 4 * I + 1
  have hmass : 0 < mass := by dsimp [mass]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨κ, C, ((2 * Real.pi) ^ 2)⁻¹ * mass * K ^ 4, Coff, hκ, hκCap, hC,
    by positivity, hCoff, ?_⟩
  intro D j G hn hcut hG hsupp hjets
  have hsS := (infraredScale_le_dStar D.shell j).trans hcut
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hGc (w : Fin 2) : HasCompactSupport (G w) :=
    hasCompactSupport_of_support_adaptedAnnulus D j (hsupp w)
  have hzero (w : Fin 2) (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      G w q = 0 :=
    Function.notMem_support.mp (fun h => hq (hsupp w h))
  have hrad : adaptedRescaledSupportRadius D ≤ R := by
    exact mul_le_mul_of_nonneg_left (max_le_max hn le_rfl) (by norm_num)
  have hsup (w : Fin 2) :
      Function.support (shellRescaledMultiplier (G w) s) ⊆ Metric.closedBall 0 R :=
    (shellRescaledMultiplier_support_ball D j (hsupp w)).trans
      (Metric.closedBall_subset_closedBall hrad)
  have hmassG (w : Fin 2) : ∫ q, ‖G w q‖ ≤ mass * s := by
    rw [shellRescaledMultiplier_integral_norm (G w) s hs]
    have hb := infraredDirectionalJet_integral_le (shellRescaledMultiplier_contDiff (hG w) s)
      (1, 0) 0 (isCompact_closedBall (0 : ℝ × ℝ) R) (hsup w) A hA.le (fun q => by
        simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
          shellPartialYIterate] using hjets w q 0 0)
    change (∫ q, ‖shellRescaledMultiplier (G w) s q‖) ≤
      A * (volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal at hb
    rw [mul_comm mass s]
    apply mul_le_mul_of_nonneg_left (hb.trans ?_) hs.le
    dsimp [mass]
    exact mul_le_mul_of_nonneg_left (by linarith) hA.le
  have hline := sourceRGShellPairing_lineControl_of_spatial D j G hG hGc C c hC.le hc
    (fun w => hspatial s hs hsS (G w) (hG w) (hGc w) (hsup w) (hjets w))
  have hInv : 2 * ‖jetAdaptedMomentumInverse D‖ ≤ 4 * I := by
    have h := (jetAdaptedMomentumInverse_norm_le D).trans
      (mul_le_mul_of_nonneg_left hn (by norm_num))
    linarith
  have hKinv : 2 * ‖jetAdaptedMomentumInverse D‖ + 1 ≤ K := by dsimp only [K]; linarith
  obtain ⟨S, hD⟩ := sourceRGShellPairing_treeControlWithDisplacement_of_massLine D j G
    (fun w => (hG w).continuous) hGc hzero mass K (c / 2) C hmass hK
    (by positivity) hC hKinv hmassG hline
  refine ⟨⟨S.shrinkSpatialExponent hκ.le (min_le_left _ _), ?_, hInv, hCoff.le, ?_⟩⟩
  · exact S.hasDisplacementBound_shrinkSpatialExponent hκ.le (min_le_left _ _) hD
  · exact hoff D hn hcut j G hG hsupp hjets ((min_le_right _ _).trans (min_le_left _ _))

end TiltedIsing.Impl.RG
