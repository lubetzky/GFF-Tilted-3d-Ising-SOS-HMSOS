-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.CriticalFlowReferenceSamplingPairing
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationSampling
import Mathlib.Tactic

/-! # Spectral factors for complex reference histories -/

public section

open scoped ContDiff FourierTransform

namespace TiltedIsing.Impl.RG

private noncomputable def complexReferenceAbsorption
    (D : AdaptedInfraredCutoffData) (z : ℂ) (k : ℕ) (p : ReferenceSamplingPlane) : ℂ :=
  (1 + z) / (1 + z * (adaptedInfraredCutoff D k (referencePairCoordinates ((2 * Real.pi) • p)) : ℂ))

private theorem complexReferenceAbsorption_contDiff
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℂ) (k : ℕ) (hz : ‖z‖ < 1) :
    ContDiff ℝ ∞ (complexReferenceAbsorption D z k) := by
  have hq : ContDiff ℝ ∞ (fun p : ReferenceSamplingPlane =>
      referencePairCoordinates ((2 * Real.pi) • p)) :=
    referencePairCoordinates.toContinuousLinearMap.contDiff.comp (by fun_prop)
  have hc : ContDiff ℝ ∞ (adaptedInfraredCutoff D k) := by
    unfold adaptedInfraredCutoff
    exact D.shell.chi_gevreyTwo.1.comp (by fun_prop)
  let f (p : ReferenceSamplingPlane) : ℂ :=
    1 + z * (adaptedInfraredCutoff D k (referencePairCoordinates ((2 * Real.pi) • p)) : ℂ)
  have hd : ContDiff ℝ ∞ f :=
    contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hc.comp hq)))
  have hnz (p : ReferenceSamplingPlane) : f p ≠ 0 := by
    intro hp
    dsimp only [f] at hp
    have he : z * (adaptedInfraredCutoff D k
        (referencePairCoordinates ((2 * Real.pi) • p)) : ℂ) = -1 := by
      linear_combination hp
    have hcut : ‖(adaptedInfraredCutoff D k
        (referencePairCoordinates ((2 * Real.pi) • p)) : ℂ)‖ ≤ 1 := by
      rw [← referenceInnerCutoff_eq_adapted D hdet k p, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨(by norm_num : -(1 : ℝ) ≤ 0).trans (referenceChi_bounds _ _).1,
        (referenceChi_bounds _ _).2⟩
    have h := mul_le_of_le_one_right (norm_nonneg z) hcut
    rw [← norm_mul, he, norm_neg, norm_one] at h
    exact (not_le_of_gt hz) h
  have hnum : ContDiff ℝ ∞ (fun _ : ReferenceSamplingPlane => (1 : ℂ) + z) := contDiff_const
  change ContDiff ℝ ∞ (fun p => (1 + z) / f p)
  simp only [div_eq_mul_inv]
  exact hnum.mul (hd.fun_inv hnz)

/-- The actual complex reference shell in the outer-chart Poisson carrier.
Absorption multiplies the zero-history spectral factor by a smooth
function and preserves its momentum support (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
noncomputable def coefficientRgComplexReferenceSamplingFactor
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℂ) (w : Fin 2) (k : ℕ) (hz : ‖z k‖ < 1) :
    ReferenceCutoffFactor (D.cutoffConvention hdet) :=
  (criticalReferenceSamplingFactor D hdet (fun _ => 0) (fun _ => by norm_num) w k).withMultiplier
    (complexReferenceAbsorption D (z k) k) (complexReferenceAbsorption_contDiff D hdet (z k) k hz)

/-- The factor gives exactly the complex absorbed reference multiplier, in
cycles per unit of position (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferenceSamplingFactor_spectrum
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℂ) (w : Fin 2) (k : ℕ) (hz : ‖z k‖ < 1) (p : ReferenceSamplingPlane) :
    (coefficientRgComplexReferenceSamplingFactor D hdet z w k hz).spectrum (D.cutoffConvention hdet) p =
      criticalComplexShells D z true k w (referencePairCoordinates ((2 * Real.pi) • p)) := by
  let q := referencePairCoordinates ((2 * Real.pi) • p)
  unfold coefficientRgComplexReferenceSamplingFactor
  rw [ReferenceCutoffFactor.withMultiplier_spectrum]
  change complexReferenceAbsorption D (z k) k p *
    (criticalReferenceSamplingFactor D hdet (fun _ => 0) (fun _ => by norm_num) w k).multiplier
      (D.cutoffConvention hdet) p = _
  rw [criticalReferenceSamplingFactor_multiplier D hdet (fun _ => 0) rfl (fun _ => by norm_num),
    criticalCausalShells_eq_outer D (fun _ => 0) _ rfl rfl]
  change complexReferenceAbsorption D (z k) k p *
    jetWickAdaptedRunningMultiplier D k w (fun _ => 1 + (0 : ℝ) * _) _ _ true q =
      criticalComplexShells D z true k w q
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true,
    complexReferenceAbsorption, q, Complex.ofReal_zero, zero_mul, add_zero, one_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end TiltedIsing.Impl.RG
