-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootScalar
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
public import TiltedIsing.Impl.RG.FiniteWindowTestedJetTame
import TiltedIsing.Impl.RG.FiniteWindowStagedFactoring
import Mathlib.Tactic

/-! # The single-vertex contribution to the regular scalar root -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

/-- In the absence of ordinary vertices, the first scalar differential
is the free Gaussian scalar average of the localized direction. -/
theorem stagedCumulantTest_one_scalar_le_seminorm_of_prescribedRatio
    (w : Window) (z : ℂ) (j : ℕ) (H : ℝ) (hH : 20 * Real.sqrt stagedWordConst ≤ H)
    (hz : ‖z‖ ≤ 1/2) (Y : PreparedCoords w) (hY : Y ∈ PreparedTame w) :
    ‖stagedCumulantTestWithCovariance w (stagedShellCov w j z) ∅ 1 (fun _ => Y)‖ ≤ stagedSeminormOf w H j Y := by
  have hH₀ : 0 < H := (mul_pos (by norm_num) (Real.sqrt_pos.2 stagedWordConst_pos)).trans_le hH
  let L := stagedFreeStep w j (z)
  have hEq : stagedCumulantTestWithCovariance w (stagedShellCov w j z) ∅ 1 (fun _ => Y) = L (stagedLowModeProjection w Y) ∅ := by
    have hProj :
        stagedCumulantTestWithCovariance w (stagedShellCov w j z) ∅ 1 (fun _ => Y) =
          stagedCumulantTestWithCovariance w (stagedShellCov w j z) ∅ 1
            (fun _ => stagedLowModeProjection w Y) := by
      simp only [stagedCumulantTestWithCovariance_apply, staged_substitute_shell_proj w Y hY]
    rw [hProj, stagedCumulantTestWithCovariance_diag, stepLogCoefficient_one', stagedFreeStep_apply]
    rfl
  rw [hEq]
  have hTerm (a : StagedTerm w) : ‖L a.value ∅‖ₑ ≤ a.mass H j := by
    let D := ordinaryJetOrder a.dirs
    let q := a.f / 2
    have hq : 2*q = a.f := by obtain ⟨b, hb⟩ := a.even_f; dsimp only [q]; omega
    have hd : D ≤ 4*q := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun l _ => a.dirs_len l)
      have h₂ : D ≤ a.f * 2 := by simpa [D, ordinaryJetOrder] using h
      omega
    have hPrice := stagedContraction_real hH₀ (stagedScale_pos j) stagedCovConst_pos.le
      (z := 0) (by simp) q q D D le_rfl le_rfl hd
    have hSmall := stagedUnary_H0 stagedWordConst_pos hH
    have hPow : (16 * stagedCovConst / H^2)^q ≤ 1 := by
      rw [← one_pow q]
      have hc := stagedCovConst_pos
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_one (by positivity : 0 < H^2)).2
      rw [show 16 * stagedCovConst = stagedWordConst from rfl]
      linarith [stagedWordConst_pos]
    have hReal :
        (stagedCovConst * stagedScale j)^q * (2 * stagedScale j)^D ≤
          (H * Real.sqrt (stagedScale j))^a.f * (stagedScale j)^D := by
      refine (by simpa only [Nat.sub_self, Nat.mul_zero, pow_zero, mul_one, one_mul, norm_one, hq] using hPrice :
        _ ≤ (16 * stagedCovConst / H^2)^q * _).trans ?_
      exact mul_le_of_le_one_left
        (mul_nonneg (pow_nonneg (mul_nonneg hH₀.le (Real.sqrt_nonneg _)) _)
          (pow_nonneg (stagedScale_pos j).le _)) hPow
    exact (stagedFreeStep_value_scalar_le w j hz a).trans
      (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hReal) le_rfl))
  have hList (l : List (StagedTerm w)) :
      ‖L (stagedListValue l) ∅‖ₑ ≤ stagedListMass H j l := by
    induction l with
    | nil => simp [stagedListValue, stagedListMass]
    | cons a l ih =>
      simp only [stagedListValue, stagedListMass, List.map_cons, List.sum_cons, map_add, Pi.add_apply]
      exact (enorm_add_le _ _).trans (add_le_add (hTerm a) ih)
  have hExt : ‖L (stagedLowModeProjection w Y) ∅‖ₑ ≤
      stagedNuExt w H j (stagedLowModeProjection w Y) := by
    unfold stagedNuExt
    exact le_iInf fun l => le_iInf fun hl => by rw [← hl]; exact hList l
  have hFinite := packet9StagedPresentationSpans H w j Y
  have hReal := ENNReal.toReal_mono hFinite hExt
  simpa only [toReal_enorm, stagedSeminormOf_apply] using hReal

/-- In the absence of ordinary vertices, the first scalar differential
is the free Gaussian scalar average of the localized direction. -/
theorem stagedCumulantTest_one_scalar_le_seminorm
    (w : Window) (g : ℝ) (j : ℕ) (H : ℝ) (hH : 20 * Real.sqrt stagedWordConst ≤ H)
    (hz : ‖zAt w g j‖ ≤ 1/2) (Y : PreparedCoords w) (hY : Y ∈ PreparedTame w) :
    ‖stagedCumulantTest w g j ∅ 1 (fun _ => Y)‖ ≤ stagedSeminormOf w H j Y :=
  stagedCumulantTest_one_scalar_le_seminorm_of_prescribedRatio w (zAt w g j) j H hH hz Y hY

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
