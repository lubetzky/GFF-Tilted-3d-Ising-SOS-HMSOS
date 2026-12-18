-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
public import TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import Mathlib.Tactic

/-! # Antiperiodic signs on labelled native occurrences -/

public section

open scoped BigOperators
namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Derivative labels retain the same image character as the original
native occurrence. The label factors are evaluated at the same mode
before and after the shift. -/
theorem nativeOrdinaryOccurrenceJet_add_image
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (y : ℝ × ℝ) (n : ℤ × ℤ) :
    nativeOrdinaryOccurrenceJet c L T a β dirs (y + referenceUV_imageDisplacement T n) =
      referenceDensityTorusImageSign n • nativeOrdinaryOccurrenceJet c L T a β dirs y := by
  unfold nativeOrdinaryOccurrenceJet
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hphase :
      Complex.exp (referenceDensityTorusRawFourierPhase T k.1.val
        (if β.2 then y + referenceUV_imageDisplacement T n else
          -(y + referenceUV_imageDisplacement T n))) =
        referenceDensityTorusImageSign n *
          Complex.exp (referenceDensityTorusRawFourierPhase T k.1.val (if β.2 then y else -y)) := by
    by_cases hb : β.2
    · simpa only [hb, ite_true, referenceUV_imageDisplacement] using
        referenceTorus_rawPhase_add_image T hT k.1.val n y
    · have hneg : -referenceUV_imageDisplacement T n =
          referenceUV_imageDisplacement T (-n) := by
        simp [referenceUV_imageDisplacement]
      have hy : -(y + referenceUV_imageDisplacement T n) =
          -y + referenceUV_imageDisplacement T (-n) := by
        rw [← hneg]
        abel
      rw [ite_eq_right hb, ite_eq_right hb, hy]
      simpa only [referenceUV_imageDisplacement, referenceDensityTorusImageSign_neg] using
        referenceTorus_rawPhase_add_image T hT k.1.val (-n) (-y)
  rw [hphase]
  by_cases h : decide (k.2 = 1) = β.1
  · simp only [ite_eq_left h, smul_smul]
    congr 1
    ring
  · simp [h]

/-- Shifting the two contracted endpoints supplies a row sign and a
column sign in the actual covariance used by the labelled residual minor. -/
theorem nativeOrdinaryLabelledPlacementCovariance_add_images
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    (hT : 0 < packet7InitialRadius D/2*L) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (n m : Fin q → ℤ × ℤ) (i k : Fin q) :
    let T := packet7InitialRadius D/2*L
    nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (fun i => u i + referenceUV_imageDisplacement T (n i))
      (fun k => v k + referenceUV_imageDisplacement T (m k)) d e i k =
      referenceDensityTorusImageSign (n i) *
        nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e i k *
        referenceDensityTorusImageSign (m k) := by
  intro T
  dsimp only [T]
  unfold nativeOrdinaryLabelledPlacementCovariance
  simp only [Matrix.of_apply, nativeOrdinaryOccurrenceJet_add_image _ _ _ hT,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

end TiltedIsing.Impl.Reference.Packet7R1
