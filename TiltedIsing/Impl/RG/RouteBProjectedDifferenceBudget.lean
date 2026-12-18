-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget
public import TiltedIsing.Impl.RG.RouteBProjectedSourceDifference
import TiltedIsing.Impl.RG.RouteBPositiveRelativePairing
import TiltedIsing.Impl.RG.RouteBInitialRelativePairing
import TiltedIsing.Impl.RG.RouteBMatchedBudget

/-! # Matched difference budget for the projected physical run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Lozenge Packet3
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem relativePairing_decay_of_admissible_and_positiveShells
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (hD : D.loc = .taylor)
    {κ b ρ Cend Cz Cs c₁ cΓ δ a A L : ℝ}
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (ha : 0 < a)
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0)
    (hY : Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0)
    (μ : ℕ → ℝ) (hμ : ∀ j, 0 < j → μ j ≤ A * (2/3 : ℝ)^j)
    (hZ : ∀ j, ‖(X.history j).2 - (Y.history j).2‖ ≤ L * decay (1/32)^j)
    (hPos : ∀ j, 0 < j → X.RelativePairing Y j κ c₁ cΓ 1
      (2 * (μ j + (8/a) * ‖(Y.history j).2 - (X.history j).2‖) +
        4 * ‖(X.history j).2 - (Y.history j).2‖)) :
    ∀ j, X.RelativePairing Y j κ c₁ cΓ 1
      ((2 * max 1 A + (16/a + 4) * L) * decay (1/32)^j) := by
  let m : ℕ → ℝ := fun j => if j = 0 then 1 else μ j
  refine packet8RouteB_relativePairing_decay_of_curvature_and_ratio X Y h₁ hΓ ha
    (zero_le_one.trans (le_max_left _ _)) m ?_ hZ ?_
  · intro j
    cases j with
    | zero => simpa [m] using (le_max_left (1 : ℝ) A)
    | succ j =>
      rw [show m (j+1) = μ (j+1) by simp [m]]
      exact (hμ _ (Nat.zero_lt_succ j)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro j
    cases j with
    | zero =>
      obtain ⟨SX⟩ : Nonempty (JetKernelTreeShellControl (X.oldPair 0) κ
          (infraredScale D.shell 0) c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hD] using (hX.2.2.2.2.2.2 0 le_rfl).2.2.2.2
      obtain ⟨SY⟩ : Nonempty (JetKernelTreeShellControl (Y.oldPair 0) κ
          (infraredScale D.shell 0) c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hD] using (hY.2.2.2.2.2.2 0 le_rfl).2.2.2.2
      simpa only [m, ite_eq_left rfl, hX.1, hY.1, sub_self, norm_zero, mul_zero, add_zero, mul_one]
        using packet8RouteB_relativePairing_zero_of_shellControls X Y hD (M := 1) SX SY
    | succ j =>
      simpa only [m, ite_eq_right (Nat.succ_ne_zero j)] using hPos _ (Nat.zero_lt_succ j)

/-- The restored reference and projected physical runs satisfy the H₅
difference budget at the common admissibility prices once their signed
ordinary histories and normalized positive-shell curvature are controlled. -/
theorem packet8RouteBProjected_differenceAt_of_admissible_and_curvature
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {T : Packet8NativeTrajectoryAt hb hx w d} (hT : T.IsMatched)
    {C r σ : ℝ} {N : Packet8NativeSelectedMemberAt ν T} {J : Packet8StoppedReferenceAt T.native r σ}
    (hr : 0 < r) (S : Packet8NativeSelectedDensityAt N
      (packet7C3ReferenceDensityHistory T.native J.inverse r hr J.field_pos) C)
    (hg : |J.inverse T.quarticLimit| < r) (bWide : ℝ) (V : RouteBReferenceOrders) (hfin)
    {ell κ b ρ Cend Cz Cs c₁ cΓ δ a A H : ℝ}
    (hEll : 0 ≤ ell) (hb₀ : 0 ≤ b) (hδ : 0 ≤ δ) (hEnd : 0 ≤ Cend) (hCs : 0 ≤ Cs)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (ha : 0 < a) (ha₁ : a < 1) (hH : 0 ≤ H)
    (μ : ℕ → ℝ) (hμ : ∀ j, 0 < j → 0 < μ j ∧ μ j ≤ A * (2/3 : ℝ)^j) :
    let g := J.inverse T.quarticLimit
    let X := (routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
      (routeBOrientedTaylorRun (movingNativeChart T.outer) bWide g S.c V hfin)).routeBScale ell
    let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
    X.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
    Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ 1 δ 0 0 →
    (∀ j, ‖(X.history j).1 - (Y.history j).1‖ + ‖(X.history j).2 - (Y.history j).2‖ +
      ‖X.outgoing j - Y.outgoing j‖ ≤ H * decay (1/32)^j) →
    (∀ j, 0 < j → ∀ z : ℂ, ‖z‖ ≤ a → SourceRGShellBounds T.native j κ c₁ cΓ
      (criticalComplexShells T.native (fun _ => z) true j)) →
    (∀ j, 0 < j → ‖(X.history j).2‖ ≤ a / 4 ∧ ‖(Y.history j).2‖ ≤ a / 4) →
    (∀ j, 0 < j → SourceRGShellBounds T.native j κ c₁ cΓ (fun w q => (μ j : ℂ)⁻¹ *
      (T.shells j w q - criticalComplexShells T.native (fun _ => (Y.history j).2) true j w q))) →
    ∃ K, Packet8RouteBDifferenceAt X Y c₁ cΓ ρ κ b K := by
  intro g X Y hX hY hHist hShell hRatio hCurv
  have hZ (j : ℕ) : ‖(X.history j).2 - (Y.history j).2‖ ≤ H * decay (1/32)^j := by
    have h := hHist j
    linarith only [h, norm_nonneg ((X.history j).1 - (Y.history j).1),
      norm_nonneg (X.outgoing j - Y.outgoing j)]
  have hCov := relativePairing_decay_of_admissible_and_positiveShells X Y rfl
    h₁ hΓ ha hX hY μ (fun j hj => (hμ j hj).2) hZ
    (fun j hj => packet8RouteB_relativePairing_positive_of_curvature_and_ratio T hT
      bWide g S.c V hfin j hj ha ha₁ (hμ j hj).1
      (hShell j hj) (hRatio j hj).1 (hRatio j hj).2 (hCurv j hj))
  have hSource := packet8RouteBProjected_source_difference_of_density hr S hg
    bWide V hfin hEll hCs (fun e v => by
      have h := (hX.2.2.2.2.2.2 0 le_rfl).2.2.2.1 e v v
      simpa only [zero_mul, Real.rpow_zero, mul_one] using h)
  have hG : 0 ≤ 2 * max 1 A + (16 / a + 4) * H := by
    have hA : 0 ≤ max 1 A := zero_le_one.trans (le_max_left _ _)
    positivity
  exact packet8RouteB_differenceBudget_of_matchedBounds X Y hb₀ hδ hEnd h₁ hΓ hH
    (hCs.trans (le_max_left _ _)) hG hX hY hHist hSource hCov

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
