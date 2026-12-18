-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalReality
import Mathlib.Tactic

/-! # The first shell and the momentum region after integration -/

public section
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- Before the first absorption, integrate the difference between the
upper matching cutoff and χ₀ in the original fields. -/
@[expose] noncomputable def criticalMatchingShell
    (D : AdaptedInfraredCutoffData) (upper : (ℝ × ℝ) → ℝ) (reference : Bool)
    (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  ((upper q - adaptedInfraredCutoff D 0 q : ℝ) : ℂ) /
    if reference then linearDispersion D.shell w q else localDispersion D.shell w q

/-- A real even matching cutoff gives both first shell symmetries. -/
theorem criticalMatchingShell_reflect
    (D : AdaptedInfraredCutoffData) (upper : (ℝ × ℝ) → ℝ) (hupper : ∀ q, upper (-q) = upper q)
    (reference : Bool) (w : Fin 2) (q : ℝ × ℝ) :
    criticalMatchingShell D upper reference (criticalFermiExchange w) (-q) =
      conj (criticalMatchingShell D upper reference w q) := by
  cases reference <;> simp [criticalMatchingShell, hupper, adaptedInfraredCutoff_even,
    criticalLinearDispersion_reflect, criticalLocalDispersion_reflect]

/-- The cutoff chart after the first dyadic shell. Reusing the same
dispersion and profile makes the indexing an exact dyadic shift. -/
@[expose] noncomputable def criticalHalfCutoff (D : AdaptedInfraredCutoffData) :
    AdaptedInfraredCutoffData :=
  { D with
    shell := { D.shell with
      dStar := ⟨D.shell.dStar.val / 2, half_pos D.shell.dStar.property⟩
      chart_radius := by linarith [D.shell.chart_radius, D.shell.dStar.property]
      dStar_small := fun w => by linarith [D.shell.dStar_small w, D.shell.dStar.property]
      zero_separation := by linarith [D.shell.zero_separation, D.shell.dStar.property] }
    adapted_chart_margin := by
      have h := D.adapted_chart_margin
      change 2 * (D.shell.dStar.val / 2) * ‖D.A.symm.toContinuousLinearMap‖ < _
      have hp := mul_nonneg D.shell.dStar.property.le (norm_nonneg D.A.symm.toContinuousLinearMap)
      nlinarith only [h, hp]
    adapted_separation_margin := by
      have h := D.adapted_separation_margin
      change 2 * (D.shell.dStar.val / 2) * ‖D.A.symm.toContinuousLinearMap‖ < _
      have hp := mul_nonneg D.shell.dStar.property.le (norm_nonneg D.A.symm.toContinuousLinearMap)
      nlinarith only [h, hp] }

/-- The rebased scale is exactly the next dyadic scale. -/
theorem criticalHalfCutoff_scale (D : AdaptedInfraredCutoffData) (j : ℕ) :
    infraredScale (criticalHalfCutoff D).shell j = infraredScale D.shell (j + 1) := by
  rw [infraredScale_succ]
  change (D.shell.dStar.val / 2) / (2 : ℝ) ^ j = (D.shell.dStar.val / (2 : ℝ) ^ j) / 2
  ring

/-- The change of the integration scale preserves the entire cutoff,
including its transition region. -/
theorem criticalHalfCutoff_cutoff (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredCutoff (criticalHalfCutoff D) j q = adaptedInfraredCutoff D (j + 1) q := by
  simp only [adaptedInfraredCutoff, criticalHalfCutoff_scale]
  rfl

/-- With an outer chart and its half-scale chart, the initial shell
is exactly the first bare shell of the outer chart. -/
theorem criticalMatchingShell_halfCutoff (D : AdaptedInfraredCutoffData)
    (reference : Bool) (w : Fin 2) (q : ℝ × ℝ) :
    criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) reference w q =
      ((adaptedInfraredShellCutoff D 0 q : ℝ) : ℂ) /
        if reference then linearDispersion D.shell w q else localDispersion D.shell w q := by
  rw [criticalMatchingShell, criticalHalfCutoff_cutoff]
  rfl

/-- In the outer chart, every successor shell uses the corresponding
ordinary shell annulus with the newly available scalar data. -/
theorem criticalAbsorbedShell_halfCutoff (D : AdaptedInfraredCutoffData)
    (j : ℕ) (Z z : ℝ) (reference : Bool) (w : Fin 2) (q : ℝ × ℝ) :
    criticalAbsorbedShell (criticalHalfCutoff D) j Z z reference w q =
      criticalAbsorbedShell D (j + 1) Z z reference w q := by
  simp only [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier,
    adaptedInfraredShellCutoff, criticalHalfCutoff_cutoff]
  rfl

/-- After integration at step j the remaining modes are in the region
of χ_j. The engineering units of the output are still those of j+1. -/
@[expose] noncomputable def sourceCausalIntegratedAction
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) (j : ℕ) : SourceRGAction D j :=
  Quotient.mk (sourceRGActionSetoid D j) (sourceRGIntegratedKernel D g H V₀ (j + 1))

/-- Localization on the causal output class with the engineering
factor belonging to the output history. -/
@[expose] noncomputable def sourceCausalActionLocalPart
    {D : AdaptedInfraredCutoffData} {j : ℕ} (U : SourceRGAction D j) : JetLocalCoefficients :=
  Quotient.liftOn U (fun K => K.localReadout (infraredScale D.shell (j + 1)))
    (fun _ _ => (sourceRGAction_localReadout_congr D j · _))

/-- The beta's local readout is the local part of the causally indexed
output class. Its momentum support index and engineering units differ
by one, so this does not change any coefficient in the beta. -/
theorem sourceCausalActionLocalPart_eq
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) (j : ℕ) :
    sourceCausalActionLocalPart (sourceCausalIntegratedAction D g H V₀ j) =
      (sourceRGIntegratedAction D g H V₀ (j + 1)).localPart := rfl

end TiltedIsing.Impl.RG
