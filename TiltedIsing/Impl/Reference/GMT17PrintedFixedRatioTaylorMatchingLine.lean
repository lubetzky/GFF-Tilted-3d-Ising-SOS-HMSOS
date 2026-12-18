-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSchedule
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSchedule
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentTaylorLine
import Mathlib.Tactic

/-! # The Taylor covariance at the matching shell and every positive shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- On the common radial profile the physical matching covariance is
the shell-zero Taylor line in native coordinates. The incoming ratio
is zero and the radial numerator is the difference of the two cutoffs
that define the initial matching shell. -/
theorem printedFixedRatioTaylorMatchingLine (D : AdaptedInfraredCutoffData)
    (ω : Fin 2) (p : ℝ × ℝ) :
    let A := physicalNativeShellChart D
    let c := 3 * D.shell.dStar.val / Real.pi
    let q := A.A.symm (c • p)
    let a := (if ω = 0 then Complex.I else -Complex.I) * (c : ℂ)
    a * criticalMatchingShell (criticalHalfCutoff A) (adaptedInfraredCutoff A 0) true ω q =
      taylorLine 0 0 (ω == 0) p := by
  intro A c q a
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos
  have ha : a ≠ 0 :=
    mul_ne_zero (by split_ifs <;> simp [Complex.I_ne_zero]) (Complex.ofReal_ne_zero.mpr hc.ne')
  have hDisp : linearDispersion (criticalHalfCutoff A).shell ω q =
      a * dirac (ω == 0) p := preparedParentTaylorLinear_eq_dirac D ω p c
  have hOut : adaptedInfraredCutoff A 0 q = GMT17NativeShell.cutoff 0 p :=
    preparedParentTaylorNativeCutoff_eq D 0 p
  have hIn : adaptedInfraredCutoff (criticalHalfCutoff A) 0 q = GMT17NativeShell.cutoff 1 p :=
    (criticalHalfCutoff_cutoff A 0 q).trans (preparedParentTaylorNativeCutoff_eq D 1 p)
  unfold criticalMatchingShell
  simp only [ite_true, hOut, hIn, hDisp]
  rw [← mul_div_assoc, mul_div_mul_left _ _ ha]
  simp only [taylorLine, dressed, add_zero, zero_mul, mul_one, div_one]
  rfl

/-- With the actual causal shell indices, one dilation and chirality
phase work from the radial matching shell through every inner shell.
The only scalar divisor used in the positive-shell reduction is the
cumulative normalization of the already supplied guarded prefix. -/
theorem printedFixedRatioTaylorCausalLine (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ)
    (hguard : ∀ k ≤ j, 1 + z k ≠ 0) (ω : Fin 2) (p : ℝ × ℝ) :
    let A := physicalNativeShellChart D
    let d := criticalHalfCutoff A
    let c := 3 * D.shell.dStar.val / Real.pi
    let q := A.A.symm (c • p)
    let a := (if ω = 0 then Complex.I else -Complex.I) * (c : ℂ)
    let initial := criticalMatchingShell d (adaptedInfraredCutoff A 0) true
    a * criticalCausalShells d initial z (criticalCumulativeNormalization z) true j ω q =
      taylorLine j (z j : ℂ) (ω == 0) p := by
  intro A d c q a initial
  cases j with
  | zero =>
    rw [hz, Complex.ofReal_zero]
    exact printedFixedRatioTaylorMatchingLine D ω p
  | succ j =>
    have hZ (k : ℕ) (hk : k ≤ j) : criticalCumulativeNormalization z k ≠ 0 := by
      induction k with
      | zero => exact one_ne_zero
      | succ k ih =>
        exact mul_ne_zero (ih (Nat.le_of_succ_le hk)) (hguard _ (Nat.le_succ_of_le hk))
    exact preparedParentTaylorNativeLine_eq D j (criticalCumulativeNormalization z j)
      (z (j + 1)) (hZ j le_rfl) ω p

/-- The physical Taylor line expressed in cell variables, including its
site offset and the cell Jacobian. At zero this is the folded radial
matching line. -/
@[expose] noncomputable def printedFixedRatioFoldedCausalTaylorMultiplier
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (j : ℕ)
    (ω : Fin 2) (q : ℝ × ℝ) : ℂ :=
  let A := physicalNativeShellChart D
  let d := criticalHalfCutoff A
  let p := -chartCellMomentum q
  let c := 3 * D.shell.dStar.val / Real.pi
  let a := (if ω = 0 then Complex.I else -Complex.I) * (c : ℂ)
  let initial := criticalMatchingShell d (adaptedInfraredCutoff A 0) true
  Complex.exp ((p.1 : ℂ) * Complex.I) / 2 *
    (a * criticalCausalShells d initial z (criticalCumulativeNormalization z) true j ω (A.A.symm (c • p)))

/-- The complete jet pairing at a positive observation shell of the
folded line cut is obtained by folding the physical causal multiplier
at that same shell and at that same prescribed incoming ratio. -/
theorem printedFixedRatioFoldedLine_eq_causalTaylorPair
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData)
    (w z : ℕ → ℝ) (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96) :
    printedFixedRatioFoldedLine E w z j 1 =
      printedFoldedPairing (printedFixedRatioFoldedCausalTaylorMultiplier D z j) := by
  have hZ (k : ℕ) (hk : k ≤ j) : 1 + z k ≠ 0 := by
    have h := (abs_le.mp (hguard k hk)).1
    intro he
    linarith only [h, he]
  have hsmall : ‖(z j : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hguard j le_rfl).trans (by norm_num)
  let H := preparedParentCellFiniteHistory (fun i : Fin (j + 1) => (w i, z i))
  change ((chartTwoStartUnitCandidate E).pair H).perturb
    (printedFoldedPairing (printedFoldedLineDefect j (z j))) 1 = _
  have hlast : KernelChart.z H = (z j : ℂ) := rfl
  have h := printedFoldedTaylorPair_eq_perturb E hj H (hlast.symm ▸ hsmall)
  dsimp only at h
  rw [hlast] at h
  refine h.trans (congrArg printedFoldedPairing ?_)
  funext ω q
  exact congrArg (fun g : ℂ =>
      (Complex.exp (((-chartCellMomentum q).1 : ℝ) * Complex.I) / 2) * g)
    (printedFixedRatioTaylorCausalLine D z hz j hZ ω (-chartCellMomentum q)).symm

end TiltedIsing.Impl.Reference.GMT17Printed
