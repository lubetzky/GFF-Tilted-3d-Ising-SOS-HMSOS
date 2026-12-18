-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumPair
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
import Mathlib.Tactic

/-! # The scale-resolved native vacuum pair readout -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Filter Lozenge
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The earlier merger envelope controls the one-child vacuum sector.
The current-shell vacuum merger contributes directly. Summing both
gives the same scale-resolved convolution on the actual readout. -/
theorem shellSource_pair_of_runningWordEnvelope
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint Cmark R B : ℝ}
    (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ j (l z : JetLeg × (ℤ × ℤ)), ‖(sourceRGPairing T.native T.shells j).value l z‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - z.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + z.1.2.order)))
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ) :
    let q := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    let s := infraredScale T.native.shell
    let U (j : ℕ) := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let spatial (j : ℕ) (e : Fin 2 → CoefficientRgEdge) :=
      Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s j * coefficientRgEdgeTupleDiameter e)))
    let word {m : ℕ} (j : ℕ) (e' : Fin m → CoefficientRgEdge) := T.runningSourceWordRow j κ ρ e'
    let vacuum (j : ℕ) (E : Finset CoefficientRgEdge) := T.shellSource (E := E) j
    let C := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * R
    (∀ j, (U j).FiniteAt κ ρ (s j) ∧ (Cint / Cgram) * ((U j).normAt κ ρ (s j)).toReal ≤ 1 / 4) →
    (∀ j E n α x, AnalyticAt ℂ (fun u => T.runningSourceInput j E u n α x) 0) →
    (∀ j {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge,
      Summable (word j e') ∧ s j * (∑' z, word j e' z) ≤ Cmark * q ^ j * R ^ m) →
    (∀ j (E : Finset CoefficientRgEdge) (e : Fin 2 → E), coefficientRgSourceTaylorReadout (vacuum j E) e =
      ∑' u, coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
        T.sourceField j A u) e) →
    C ^ 2 ≤ B →
    ∀ (X : (Fin 2 → CoefficientRgEdge) → ℕ → ℝ),
      (∀ e j, 0 ≤ X e j) →
      (∀ e (σ : Equiv.Perm (Fin 2)) j, X (e ∘ σ) j = X e j) →
      (∀ e, X e 0 ≤ B * spatial 0 e) →
      (∀ e j, X e (j + 1) ≤ q * X e j + B * q ^ (2 * j) * spatial j e) →
      (∀ e j, s j * (∑' z, word j e z) ≤ X e j) →
      ∀ j (e : Fin 2 → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (vacuum j) e‖ ≤
        (8 * (B + B / q) + B) * ∑ k ∈ Finset.range (j + 1),
          q ^ (j - k) * q ^ (2 * k) * spatial k e := by
  intro q s U spatial word vacuum C hU hAnalytic hWord hReadout hC X hX hPerm hInit hStep hMass
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  intro j e
  let E := coefficientRgSourceTupleSupport e
  let eT (i : Fin 2) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let Y (j : ℕ) := ‖coefficientRgSourceTaylorReadout (vacuum j E) eT‖
  have hY (j : ℕ) : Y j ≤ 8 * X e j + B * q ^ (2 * j) * spatial j e := by
    have hs := (G j).scale_pos
    have hpair (σ : Equiv.Perm (Fin 2)) : (∑' z, word j (e ∘ σ) z) ≤ X e j / s j := by
      apply (le_div_iff₀ hs).mpr
      rw [mul_comm, ← hPerm e σ j]
      exact hMass (e ∘ σ) j
    have hCarry := T.runningVacuumCarry_sum_le_of_pairWordBudget j σ hσ hMarkedNorm hρ hCpoint (G j) (hpoint j) (hU j).1 hDegree (hU j).2 eT
      (div_nonneg (hX e j) hs.le) (hAnalytic j) (fun hm t => (hWord j hm t).1) hpair
    have hFresh := T.runningVacuumCurrentMerger_of_wordBudget j σ hσ hMarkedNorm hρ hCpoint (G j) (hpoint j) (hU j).1 hDegree (hU j).2 eT
      hCmark hR (hAnalytic j) (fun hm t => by
        simpa only [two_rpow_neg_three_mul_div_four_eq, q] using hWord j hm t)
    dsimp only at hCarry hFresh
    refine (T.shellPairReadout_le_of_vacuumSectors j eT (hReadout j E eT)
      hCarry hFresh).trans ?_
    change 8 * (s j * (X e j / s j)) + C ^ 2 * q ^ (2 * j) * spatial j e ≤ _
    rw [mul_div_cancel₀ (X e j) hs.ne']
    exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (pow_nonneg hq.le _)) (show 0 ≤ spatial j e from Real.exp_nonneg _)) _
  exact sourceRGTwoSourceMerger_readout_le_of_step hq hB (by norm_num) (X e) (fun k => spatial k e)
    Y (fun _ => Real.exp_nonneg _) (hInit e) (hStep e) hY j

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
