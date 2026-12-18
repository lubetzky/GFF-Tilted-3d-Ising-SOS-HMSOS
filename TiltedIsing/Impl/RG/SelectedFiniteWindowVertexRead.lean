-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceivingTestedSum
public import TiltedIsing.Impl.Reference.C3WardSpatialSource
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Signed coordinates of restored receiving words with source profiles -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Testing after signed Haar restoration commutes with a setwise
reconstruction whose pinned rows have finite total variation. -/
theorem receivingWord_hasSum_restoredIntegral_of_setwise
    {I : Type*} [Countable I] {f m : ℕ} (T : ℝ) [Fact (0 < T)]
    (row : I → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (v : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (row i).variation] [IsFiniteMeasure v.variation]
    (h : (∑' i, (row i).variation Set.univ) ≠ ⊤)
    (hs : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E))
    (F : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    HasSum (fun i => ∫ᵛ x, F x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (row i)])
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T v]) := by
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let P (p : ReferenceUVSquareTorus T × X) :=
    F (referenceUV_restoreLift T p) * referenceUV_liftSign (referenceUV_restoreLiftImages T p)
  have hP : Measurable P := (hF.comp (referenceUV_restoreLift_measurable T)).mul
    ((measurable_of_countable (referenceUV_liftSign (f := f) (q := m))).comp
      (referenceUV_restoreLiftImages_measurable T))
  have hBound (p : ReferenceUVSquareTorus T × X) : ‖P p‖ ≤ C := by
    have hSign : ‖referenceUV_liftSign (referenceUV_restoreLiftImages T p)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages T p))
    simpa only [P, norm_mul, hSign, mul_one] using hC (referenceUV_restoreLift T p)
  have hMeas : Measurable (fun x : X => ∫ t, P (t, x)) :=
    (hP.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hAvg (x : X) : ‖∫ t, P (t, x)‖ ≤ C * (volume : Measure (ReferenceUVSquareTorus T)).real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun t => hBound (t, x))
  simp_rw [referenceUV_restoreCoefficient_complexPair T _ F hF C hC]
  exact receivingWord_hasSum_integral_of_setwise row v h hs _ hMeas hAvg

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The finite exterior-coordinate read of a restored vertex retains its
ordered source profile factors. Summing the pinned pieces of a single
word commutes with this signed read, including on the receiving mask
by choosing the masked coordinate as the linear test. -/
theorem packet8_receivingVertex_hasSum_profileCoordinates
    {I : Type*} [Countable I] {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (ℝ × ℝ))
    (S : Fin m → Finset (ℤ × ℤ)) (J : Fin m → (ℤ × ℤ) → ℂ)
    (row : I → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (v : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (row i).variation] [IsFiniteMeasure v.variation]
    (h : (∑' i, (row i).variation Set.univ) ≠ ⊤)
    (hs : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E))
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let F (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a read β dirs (y ∘ Sum.inl) *
        ∏ l, packet7C3WardSpatialProfile T (S l) (J l) (referenceUV_toSquareTorus T (y (.inr l)))
    let pair (u : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :=
      ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T u]
    HasSum (fun i => pair (row i)) (pair v) ∧ Summable (fun i => ‖pair (row i)‖) := by
  classical
  intro F pair
  obtain ⟨hG, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read β dirs
  let P (l : Fin m) := packet7C3WardSpatialProfile T (S l) (J l)
  have hP (l : Fin m) : Continuous (P l) := packet7C3WardSpatialProfile_continuous T (S l) (J l)
  choose C hC using fun l => isCompact_univ.exists_bound_of_continuousOn (hP l).continuousOn
  have hProfiles (l : Fin m) : Measurable (fun y : (Fin f ⊕ Fin m) → ℝ × ℝ =>
      P l (referenceUV_toSquareTorus T (y (.inr l)))) :=
    ((hP l).measurable.comp (referenceUV_toSquareTorus_measurable T)).comp (measurable_pi_apply _)
  have hField : Measurable (fun y : (Fin f ⊕ Fin m) → ℝ × ℝ =>
      nativeOrdinaryLabelledRetainedRead c L T a read β dirs (y ∘ Sum.inl)) :=
    hG.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l))
  have hF : Measurable F :=
    hField.mul (Finset.measurable_prod Finset.univ fun l _ => hProfiles l)
  have hBound (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :
      ‖F y‖ ≤ max 0 B * ∏ l, max 0 (C l) := by
    dsimp only [F]
    rw [norm_mul, norm_prod]
    exact mul_le_mul (le_trans (hB _) (le_max_right _ _))
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ =>
        (hC l _ (Set.mem_univ _)).trans (le_max_right _ _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_left _ _)
  have hsum : HasSum (fun i => pair (row i)) (pair v) :=
    receivingWord_hasSum_restoredIntegral_of_setwise T row v h hs F hF hBound
  exact ⟨hsum, hsum.summable.norm⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
