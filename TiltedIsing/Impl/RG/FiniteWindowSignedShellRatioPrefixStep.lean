-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioNextOrdinary
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioFieldMass
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import Mathlib.Tactic

/-! # One prefix step of the ordinary cost at a prescribed ratio sequence -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Along a ratio sequence with small ordinary cost on the first `k + 1` prepared shells, the
integrated vacua of those shells are nonzero and the next prepared shell has ordinary cost at
most sixteen times the threshold plus the kinetic reserve. The thresholds precede the chart,
period, source amplitude and ratios. -/
theorem packet9SignedShell_prefixStep_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ κ₀ Γ : ℝ, 0 < t₀ ∧ 0 < κ₀ ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) {m : ℕ} (F : Fourier m)
        (a : Fin m → ℂ) (k : ℕ) (L : ℝ) (hL : 0 < L) (zz : ℕ → ℂ) (κ H t : ℝ),
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let w : Window := ⟨D, L, hL, 0⟩
      let U (l : ℕ) : PreparedCoords w := fun S => (basis _).coord S
        (gmt20NativeShellInput Q c L (zz l)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g zz F l L a))
      (∀ l ≤ k, ‖zz l‖ ≤ 1/2) → ‖zz (k+1)‖ ≤ 1/9 → 1 ≤ stagedScale k * L →
      0 ≤ κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ H → 0 < t → t ≤ t₀ →
      (∀ l ≤ k, stagedOrdinaryNuExt w H κ l (U l) ≤ ENNReal.ofReal t) →
      (∀ l ≤ k, scalarPart (integrate (Q.shellCovariance c L l (zz l))
        (gmt20NativeShellInput Q c L (zz l)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g zz F l L a))) ≠ 0) ∧
      stagedOrdinaryNuExt w H κ (k+1) (U (k+1)) ≤ ENNReal.ofReal (16 * t + 8 * H ^ 2) := by
  obtain ⟨t₀, κ₀, Γ, ht₀, hκ₀, hΓ, hNext⟩ := packet9SignedShell_nextOrdinaryCost_le_of_ordinaryCap P
  refine ⟨t₀, κ₀, Γ, ht₀, hκ₀, hΓ, ?_⟩
  intro i g m F a k L hL zz κ H t D Q c w U hz hζ hSide hκ hκ₀' hH ht htt hCost
  have hTame (l : ℕ) (hl : l ≤ k) : U l ∈ PreparedTame w :=
    preparedTame_of_stagedOrdinaryNuExt_lt_top w H κ l (U l)
      ((hCost l hl).trans_lt ENNReal.ofReal_lt_top)
  have hScale (l : ℕ) (hl : l ≤ k) : 1 ≤ stagedScale l * L := by
    refine hSide.trans (mul_le_mul_of_nonneg_right ?_ hL.le)
    unfold stagedScale
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hl)
  refine ⟨fun l hl => ?_, ?_⟩
  · have h := (hNext i L hL 0 l (zz l) 0 (hz l hl) (by simp) (hScale l hl) κ hκ hκ₀' H hH t ht htt
      (U l) (hTame l hl) (hCost l hl)).1
    rwa [show packet9ShellOfCoordinates (U l) = _ from ofCoordinates_coord _] at h
  · have h := (hNext i L hL 0 k (zz k) (zz (k+1)) (hz k le_rfl) hζ (hScale k le_rfl) κ hκ hκ₀' H
      hH t ht htt (U k) (hTame k le_rfl) (hCost k le_rfl)).2
    rw [show packet9ShellOfCoordinates (U k) = _ from ofCoordinates_coord _] at h
    exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
