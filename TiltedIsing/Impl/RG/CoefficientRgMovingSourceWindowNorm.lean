-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceWindowLimit
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceMarkedExhaustion
import Mathlib.Tactic

/-! # Combining the moving marked window bound with the zero-source kernel -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Topology
open scoped ENNReal

/-- The absolute rooted norm can be bounded separately at source
degree zero and positive source degree. At degree zero the geometric
support is exactly the ordinary field support (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstBulkSourceMarkedNorm_le_of_zero_and_positive
    (f : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) {B₀ B₁ : ℝ≥0∞}
    (h₀ : anchoredKernelNorm (fun S => f S 0) a c ≤ B₀)
    (h₁ : firstBulkSourceMarkedNorm (fun S m => if m = 0 then 0 else f S m) a c ρ ≤ B₁) :
    firstBulkSourceMarkedNorm f a c ρ ≤ B₀ + B₁ := by
  classical
  have hzero :
      firstBulkSourceMarkedNorm (fun S m => if m = 0 then f S 0 else 0) a c ρ =
        anchoredKernelNorm (fun S => f S 0) a c := by
    rw [← firstBulkSourceMarkedNorm_zero f a c]
    unfold firstBulkSourceMarkedNorm
    refine congrArg iSup (funext fun x => tsum_congr fun S => tsum_congr fun m => ?_)
    by_cases hm : m = 0
    · subst m; simp
    · have hd := Nat.ne_of_gt (firstBulkSourceDegree_pos hm)
      simp [hm, hd]
  rw [← hzero] at h₀
  unfold firstBulkSourceMarkedNorm at h₀ h₁ ⊢
  apply iSup_le
  intro x
  have hsplitTerm (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :
      (if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
        (‖f S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) =
      (if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
        (‖if m = 0 then f S 0 else 0‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) +
      (if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
        (‖if m = 0 then 0 else f S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) := by
    by_cases hm : m = 0
    · subst m; simp
    · simp [hm]
  simp only [hsplitTerm, ENNReal.tsum_add]
  exact add_le_add ((le_iSup _ x).trans h₀) ((le_iSup _ x).trans h₁)

/-- A uniform bound on finite input windows gives the positive-degree
part of the marked norm for the actual moving coefficient. The
ordinary anchored norm supplies its degree-zero part
(Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstStepBulkKernel_markedNorm_le_of_windowBounds
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) {R : ℝ} (hR : 0 < R)
    (hseries : ∀ J, MovingFirstStepSourceDoubleSummable Q K L T sites y R J)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) {B₀ B₁ : ℝ≥0∞}
    (hzero : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≤ B₀)
    (hwindow : ∀ᶠ W : Finset HexVertex in atTop,
      firstBulkSourceMarkedNorm (fun S m => movingFirstStepMarkedWindowCoefficient
        Q K L T sites y S m W) a c ρ ≤ B₁) :
    firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L T sites y) a c ρ ≤ B₀ + B₁ := by
  classical
  apply firstBulkSourceMarkedNorm_le_of_zero_and_positive _ a c
  · simpa only [movingFirstStepBulkKernel_zero_index] using hzero
  · refine firstBulkSourceMarkedNorm_le_of_coefficientwise_tendsto a c ρ B₁ hwindow ?_
    intro S m
    by_cases hm : m = 0
    · subst m
      simpa [movingFirstStepMarkedWindowCoefficient] using
        (tendsto_const_nhds (f := (atTop : Filter (Finset HexVertex))) (x := (0 : ℂ)))
    · simpa only [ite_eq_right hm] using
        movingFirstStepMarkedWindowCoefficient_tendsto_of_doubleSummable
          Q K L T sites y hR S m hm (hseries m.support)

end TiltedIsing.Impl.RG
