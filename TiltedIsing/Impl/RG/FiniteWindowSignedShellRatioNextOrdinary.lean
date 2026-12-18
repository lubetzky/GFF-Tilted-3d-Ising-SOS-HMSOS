-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryStep
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioNextPreparation
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioVacuum
import Mathlib.Tactic

/-! # The ordinary cost of the next prepared shell at a prescribed ratio -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- A small ordinary input at a prescribed ratio has a nonzero integrated vacuum, and
the next prepared shell input has an ordinary cost bounded by sixteen times the incoming
cost plus the kinetic reserve. The thresholds precede the chart, period, shell and ratios. -/
theorem packet9SignedShell_nextOrdinaryCost_le_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ κ₀ Γ : ℝ, 0 < t₀ ∧ 0 < κ₀ ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (L : ℝ) (hL : 0 < L) (N k : ℕ)
        (z ζ : ℂ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      let C := (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) L k z
      ‖z‖ ≤ 1/2 → ‖ζ‖ ≤ 1/9 → 1 ≤ stagedScale k * L →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → ∀ H : ℝ, 16 * Real.sqrt Γ ≤ H →
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ X : PreparedCoords w, X ∈ PreparedTame w →
      stagedOrdinaryNuExt w H κ k X ≤ ENNReal.ofReal t →
      scalarPart (integrate C (packet9ShellOfCoordinates X)) ≠ 0 ∧
      stagedOrdinaryNuExt w H κ (k+1) (fun S => (basis _).coord S
        (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) L ζ
          (logNormalized (integrate C (packet9ShellOfCoordinates X))))) ≤
        ENNReal.ofReal (16 * t + 8 * H ^ 2) := by
  obtain ⟨κ₀, A, Γ₁, hκ₀, hA, hΓ₁, hStep⟩ := stagedNormalizedStep_ordinaryCost_le_of_prescribedRatio P
  obtain ⟨Γ₂, t₁, hΓ₂, -, ht₁, hSum⟩ := packet9SignedShell_vacuumLog_summable_atRatio_of_ordinaryCap P
  obtain ⟨Γ₃, t₂, hΓ₃, -, ht₂, hVac⟩ := packet9SignedShell_vacuum_ne_zero_atRatio_of_ordinaryCap P
  have hA' : 0 < A := zero_lt_one.trans_le hA
  refine ⟨min (min t₁ t₂) (1 / (4 * A)), κ₀, max Γ₁ (max Γ₂ Γ₃),
    lt_min (lt_min ht₁ ht₂) (by positivity), hκ₀, hΓ₁.trans (le_max_left _ _), ?_⟩
  intro i L hL N k z ζ w C hz hζ hSide κ hκ hκ₀' H hH t ht htt X hX hCost
  have hHs (Γ' : ℝ) (h : Γ' ≤ max Γ₁ (max Γ₂ Γ₃)) : 16 * Real.sqrt Γ' ≤ H :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans hH
  have hH₁ := hHs Γ₁ (le_max_left _ _)
  have hH₂ := hHs Γ₂ ((le_max_left _ _).trans (le_max_right _ _))
  have hH₃ := hHs Γ₃ ((le_max_right _ _).trans (le_max_right _ _))
  have ht₁' : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₂' : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht₃ : 2 * A * t ≤ 1/2 := by
    have h := htt.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hVacZ := hVac i L hL N k z hz hSide H κ hH₃ hκ X hX
    (hCost.trans (ENNReal.ofReal_le_ofReal ht₂'))
  have hSumZ := hSum i L hL N k z hz hSide H κ hH₂ hκ X hX
    (hCost.trans (ENNReal.ofReal_le_ofReal ht₁'))
  refine ⟨hVacZ, ?_⟩
  have hd : ‖(1 + ζ)⁻¹‖ ≤ 9/8 := by
    rw [norm_inv]
    have h1 : 8/9 ≤ ‖1 + ζ‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-ζ)
      rw [norm_neg, sub_neg_eq_add, norm_one] at h
      linarith
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hS := hStep i z (1 + ζ)⁻¹ k L hL N hz hd hSide κ hκ hκ₀' H hH₁ t ht ht₃ X hX hCost
    hSumZ hVacZ
  have hP := packet9SignedShell_preparedCost_le_of_dividedCost w H κ (k+1) ζ
    (hζ.trans (by norm_num)) (logNormalized (integrate C (packet9ShellOfCoordinates X)))
  refine hP.trans ((add_le_add hS le_rfl).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
