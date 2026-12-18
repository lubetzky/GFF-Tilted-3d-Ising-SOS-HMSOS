-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteUnitSource
import Mathlib.Tactic

/-! # Unary ratio births from the prescribed expansion budgets -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

variable {D : KernelChart}

/-- The unary ratio contribution for a primitive switch of a fixed-edge unit. -/
theorem unitSourceWickUnary_ratio_env_of_admissible
    (X Y : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2)
    (j m J : ℕ) (hj : j ≤ J)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ κWide b bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hb : 0 < b)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hXY : X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J)
    {cap : ENNReal} :
    open Classical in
    let X₀ := X.toPrimitive.withUnitSource k e v w₀
    let Y₀ := Y.toPrimitive.withUnitSource k e v w₀
    let P := X₀.replaceBefore Y₀ j
    let Q := X₀.replaceBefore Y₀ (j + 1)
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let A := P.sourceWickAddresses Q j true
    Env (item5RelativeOccurrenceRow (P.addressRemainder j) (T.remainder P j m) F w κ b s s) cap →
    Env (fun u (i : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) =>
      if P.sourceWickMarkKind Q j true (i.1.atAnchor 0) i.2 = .child then
        item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s
          (infraredScale D.shell (j + 1)) u i
      else 0)
      (ENNReal.ofReal (18 * a j) *
        (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) *
          (4 * jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)) * cap)) := by
  classical
  intro X₀ Y₀ P Q T s A h
  have hOld : P.history j = X.history j := ite_eq_right (Nat.lt_irrefl j)
  have hNew : Q.history j = Y.history j := ite_eq_left (Nat.lt_succ_self j)
  have hPair : P.paired j = rescalePairing (X.oldPair j) (1 + (P.history j).2) := by
    rw [hOld]
    exact ite_eq_right (Nat.lt_irrefl j)
  obtain ⟨_, hzX, _, _, hShell⟩ := hX.2.2.2.2.2.2 j hj
  have hzY := (hY.2.2.2.2.2.2 j hj).2.1
  obtain ⟨hx, hmax⟩ := ratio_norm_bounds (hzX.trans hsmall)
  have hy := (ratio_norm_bounds (hzY.trans hsmall)).1
  have hζP : 1 + (P.history j).2 ≠ 0 := by
    rw [hOld]
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hx)
  have hbase : Nonempty (JetKernelTreeShellControl (X.oldPair j) κWide s c₁ cΓ) := by
    cases j with
    | zero =>
      cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hShell
    | succ j =>
      cases hloc : D.loc with
      | taylor => simpa only [KernelChart.item5ShellControl, hloc] using hShell
      | sine =>
        obtain ⟨S⟩ : Nonempty (SineBranchShellControl (X.oldPair (j + 1)) κWide
            (infraredScale D.shell (j + 1)) c₁ cΓ M) := by
          simpa only [KernelChart.item5ShellControl, hloc] using hShell
        have hTwo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        have hRoot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
          Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hTwo)
        have hWide := hκ.trans hκWide
        exact ⟨S.shell.lowerRate hWide (le_mul_of_one_le_right hWide hRoot)⟩
  obtain ⟨S⟩ := hbase
  let ζ : ℂ := 1 + (P.history j).2
  have hS : JetKernelTreeShellControl (P.paired j) κ s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) := by
    rw [hPair]
    exact rescalePairing_shellControl (S.lowerRate hκ hκWide) ζ ‖ζ‖
      (norm_pos_iff.mpr hζP) le_rfl
  have hroot : (25 / 18 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) := by
    apply Real.le_sqrt_of_sq_le
    change _ ≤ 2 * ‖1 + (P.history j).2‖
    rw [hOld]
    linarith
  have hroot' : 0 < Real.sqrt (2 * ‖ζ‖) := (by norm_num : (0 : ℝ) < 25 / 18).trans_le hroot
  have hinv : 1 / Real.sqrt (2 * ‖ζ‖) ≤ (18 / 25 : ℝ) := by
    apply (div_le_iff₀ hroot').2
    linarith
  have hres : (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b) ≤ 4 / 5 := by
    linarith
  have hRatio := Item5PrimitivePrefix.sourceWickUnary_ratio_env_of_shellControl
    X₀ Y₀ j m F w hκ hb
    (by change _ ≤ ‖1 + (P.history j).2‖; rw [hOld]; exact hx)
    (by change _ ≤ ‖1 + (Q.history j).2‖; rw [hNew]; exact hy)
    (by change ‖1 + (P.history j).2‖ ≤ _; rw [hOld]; exact hmax)
    hres hS h
  refine hRatio.of_le (fun _ _ => le_rfl) (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  change 18 * ‖(Q.history j).2 - (P.history j).2‖ ≤ 18 * a j
  rw [hOld, hNew, norm_sub_rev]
  have hAct := (hXY.2.2.2 j hj).2.1
  linarith [norm_nonneg ((X.history j).1 - (Y.history j).1), norm_nonneg (X.outgoing j - Y.outgoing j)]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
