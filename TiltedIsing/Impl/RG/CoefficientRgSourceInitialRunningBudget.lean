-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningSampledAllocation
public import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialMass
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Initial marked Taylor budget for the running field recursion -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

/-- Reanchor a configuration at a different field, shifting its source offsets
along with its fermion positions. This preserves every relative displacement. -/
@[expose] def sourceRGReanchorFieldOffsets {I J L X : Type*} [AddCommGroup X]
    (i j : I) :
    ({x : I → L × X // (x i).2 = 0} × (J → X)) ≃
      ({x : I → L × X // (x j).2 = 0} × (J → X)) where
  toFun z := (⟨fun k => ((z.1.val k).1, (z.1.val k).2 - (z.1.val j).2), sub_self _⟩,
    fun k => z.2 k - (z.1.val j).2)
  invFun z := (⟨fun k => ((z.1.val k).1, (z.1.val k).2 - (z.1.val i).2), sub_self _⟩,
    fun k => z.2 k - (z.1.val i).2)
  left_inv z := by
    refine Prod.ext (Subtype.ext (funext fun k => Prod.ext rfl ?_)) (funext fun k => ?_)
    · change (z.1.val k).2 - (z.1.val j).2 - ((z.1.val i).2 - (z.1.val j).2) = _
      rw [z.1.property, zero_sub, sub_neg_eq_add, sub_add_cancel]
    · change z.2 k - (z.1.val j).2 - ((z.1.val i).2 - (z.1.val j).2) = _
      rw [z.1.property, zero_sub, sub_neg_eq_add, sub_add_cancel]
  right_inv z := by
    refine Prod.ext (Subtype.ext (funext fun k => Prod.ext rfl ?_)) (funext fun k => ?_)
    · change (z.1.val k).2 - (z.1.val i).2 - ((z.1.val j).2 - (z.1.val i).2) = _
      rw [z.1.property, zero_sub, sub_neg_eq_add, sub_add_cancel]
    · change z.2 k - (z.1.val i).2 - ((z.1.val j).2 - (z.1.val i).2) = _
      rw [z.1.property, zero_sub, sub_neg_eq_add, sub_add_cancel]

/-- At shell zero the actual marked input supplies the rooted child budget for
any choice of pivot or mask. The incoming degree budget excludes the field
word factorial, which is paid by the Gaussian datum normalization.
The complete marked spatial weight is retained (the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningMarkedChildMassBound_zero_of_markedNorm
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hscale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a.val)
    (hs₁ : infraredScale D.shell 0 ≤ 1) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let B := firstBulkSourceMarkedNorm w a c ρ
    B < ⊤ →
    SourceRGRunningMarkedChildMassBound D g H V w 0 κ
      (fun f m => sourceRGInitialMarkedChildBudget c ρ B f m / (f.factorial : ℝ)) := by
  classical
  intro w B hB f m hm pivot mask typ s row
  cases f with
  | zero => exact pivot.elim0
  | succ k =>
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let P (i : Fin (k + 1)) := {x : Fin (k + 1) → JetLeg × (ℤ × ℤ) // (x i).2 = 0}
    let Z := Fin m → ℤ × ℤ
    let E : (P pivot × Z) ≃ (P 0 × Z) := sourceRGReanchorFieldOffsets pivot 0
    let X {i : Fin (k + 1)} (z : P i × Z) :=
      Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (z.2 j))
    let v (u : Z) (j : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (u j), typ j)
    let G (z : P 0 × Z) :=
      ‖coefficientRgSourceTupleReadout
        (fun F A => coefficientRgFirstStepSourceField w D.shell.p (F := F) A (k + 1)
          (fun j => (z.1.val j).1) (fun j => (z.1.val j).2)) (v z.2)‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam (X z)))
    have hG : Summable G ∧ ∑' z, G z ≤ sourceRGInitialMarkedChildBudget c ρ B (k + 1) m :=
      coefficientRgFirstStepSourceField_fixedTypeChannelMass_le_of_markedNorm
        w a c ρ hρ hB D.shell.p k m typ κ s hκ hs.le hscale
    have hle (z : P pivot × Z) : row z ≤ G (E z) := by
      let α := fun j => (z.1.val j).1
      let x := fun j => (z.1.val j).2
      let t := -(x 0)
      have hshift (u : ℤ × ℤ) :
          selectedPatchFourierCoord (u + t) =
            selectedPatchFourierCoord u + selectedPatchFourierCoord t := by
        ext <;> simp [selectedPatchFourierCoord, add_comm]
      have hadd (u : ℤ × ℤ) : rgIntegerDisplacement (u + t) =
          rgIntegerDisplacement u + rgIntegerDisplacement t := by
        ext <;> simp [rgIntegerDisplacement, Int.cast_add]
      have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
        ext <;> simp [selectedPatchFourierCoord]
      have hX : X (E z) = (fun p => p + rgIntegerDisplacement t) '' X z := by
        dsimp only [X, E, sourceRGReanchorFieldOffsets, Equiv.coe_fn_mk]
        simp only [sub_eq_add_neg, ← show t = -(z.1.val 0).2 from rfl, hadd,
          Set.image_union, ← Set.range_comp]
        rfl
      have hdiam := (isometry_add_right (rgIntegerDisplacement t)).diam_image (X z)
      have htrans := norm_sourceRGMixedRunningChild_translate_of_analytic Q Kf L M sites y D g H V 0
        (fun _ => True) α x (v z.2) (selectedPatchFourierCoord t)
        (fun E u => sourceRGSourceFieldDifference_zeroScale_analyticAt_of_markedNorm
          D g H V w a c ρ hρ hB (F := E) (k + 1) α u)
      simp only [ht, sourceRGMixedRunningChild, hm, ite_false, ite_true,
        sourceRGSourceFieldDifference] at htrans
      have hGz : G (E z) =
          ‖coefficientRgSourceTupleReadout
            (fun F A => coefficientRgFirstStepSourceField w D.shell.p (F := F) A (k + 1) α x)
            (v z.2)‖ * Real.exp (κ * Real.sqrt (s * Metric.diam (X z))) := by
        dsimp only [G]
        rw [hX, hdiam]
        congr 1
        simpa only [E, sourceRGReanchorFieldOffsets, Equiv.coe_fn_mk, sub_eq_add_neg,
          v, hshift, t, x, α] using htrans
      rw [hGz]
      change ‖(s : ℂ) ^ jetWordOrder α *
        sourceRGMixedRunningChild D g H V w 0 mask α x (v z.2)‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam (X z))) ≤ _
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      simp only [sourceRGMixedRunningChild, hm, ite_false, sourceRGSourceFieldDifference]
      split_ifs
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs₁)
      · rw [mul_zero, norm_zero]
        exact norm_nonneg _
    have hS := (E.summable_iff.mpr hG.1).of_nonneg_of_le
      (fun z => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hle
    refine ⟨hS, (hS.tsum_le_tsum hle (E.summable_iff.mpr hG.1)).trans ?_⟩
    rw [E.tsum_eq G]
    convert hG.2 using 1
    exact mul_div_cancel₀ _ (by positivity : ((k + 1).factorial : ℝ) ≠ 0)

end TiltedIsing.Impl.RG

end
