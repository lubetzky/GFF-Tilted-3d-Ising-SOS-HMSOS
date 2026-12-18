-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFRescaledInput
import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # Exact complete-word normalization of quotient site coefficients -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The unrescaled original word coefficient in the quotient Fourier
gauge. The ordered-word factorial belongs to the contraction. -/
noncomputable def finiteVolumeBBFPhysicalInput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (u : FiniteVolumeJetChart Γ) (n : ℕ) (b : Fin (n + 2) → Bool)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) : ℂ :=
  let y := fun j => x j.succ - x 0
  if jetKernelOneStepWordColorMask b α then
    finiteVolumeJetChartDecode Γ κ ρ s u n α y *
      ∏ j, finiteVolumeBBFLegGauge Γ twist (α j.succ).1 (y j)
  else 0

/-- Unit Gram input coordinates are obtained from the actual site input
by exactly the complete-word engineering factor and derivative powers. -/
theorem finiteVolumeBBFRescaledInput_eq_scaled_physical
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : FiniteVolumeJetChart Γ) (n : ℕ) (heven : Even (n + 2))
    (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    finiteVolumeBBFRescaledInput Γ twist κ s u n b α x =
      ((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ) *
        (s : ℂ) ^ jetWordOrder α * finiteVolumeBBFPhysicalInput Γ twist κ ρ s u n b α x := by
  let f := n + 2
  let y := fun j : Fin (n + 1) => x j.succ - x 0
  let W := finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 y)
  let P : ℝ := ρ ^ f * (Real.sqrt s) ^ f
  let i : FiniteVolumeJetIndex Γ := ⟨n, α, y⟩
  have hW : W ≠ 0 := (Real.exp_pos _).ne'
  have hnorm : ‖(P : ℂ)‖ = P := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    dsimp [P]
    positivity
  have hpow := jetKernelOneStep_input_engineering f heven ρ s hρ hs
  rw [show ((ρ ^ f * (Real.sqrt s) ^ f : ℝ) : ℂ) = (P : ℂ) from rfl, hnorm] at hpow
  have hpow' : (s ^ 2)⁻¹ * P = ρ ^ f * s ^ (((n : ℝ) + 2) / 2 - 2) := by
    simpa only [f, Nat.cast_add, Nat.cast_ofNat] using hpow
  have hfac : (f.factorial : ℝ) ≠ 0 := by positivity
  have hweight : (s ^ 2 * (f.factorial : ℝ) / W) *
      finiteVolumeJetChartWeight Γ κ ρ s i = P * s ^ jetWordOrder α := by
    unfold finiteVolumeJetChartWeight
    change (s ^ 2 * (f.factorial : ℝ) / W) *
      ((ρ ^ f * s ^ (((n : ℝ) + 2) / 2 - 2) / (f.factorial : ℝ)) *
        (s ^ jetWordOrder α * W)) = _
    rw [← hpow']
    field_simp
  have hweight' :
      (((s ^ 2 * (f.factorial : ℝ) / W : ℝ) : ℂ)) *
        (finiteVolumeJetChartWeight Γ κ ρ s i : ℂ) =
        (P : ℂ) * (s : ℂ) ^ jetWordOrder α := by exact_mod_cast hweight
  have hw : (finiteVolumeJetChartWeight Γ κ ρ s i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs i).ne'
  simp only [finiteVolumeBBFRescaledInput, finiteVolumeBBFPhysicalInput,
    finiteVolumeJetChartDecode]
  split_ifs
  · rw [show (P : ℂ) * (s : ℂ) ^ jetWordOrder α = _ from hweight'.symm]
    let G := ∏ j, finiteVolumeBBFLegGauge Γ twist (α j.succ).1 (y j)
    let A : ℂ := ((s ^ 2 * (f.factorial : ℝ) / W : ℝ) : ℂ)
    let w : ℂ := finiteVolumeJetChartWeight Γ κ ρ s i
    change A * u i * G = (A * w) * (u i / w * G)
    field_simp [show w ≠ 0 from hw]
  · simp

end TiltedIsing.Impl.RG
