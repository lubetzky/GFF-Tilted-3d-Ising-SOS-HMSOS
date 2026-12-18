-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingShellHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation

/-! # Field rescaling on the actual shifted-grid shell history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

/-- Reexpress the actual stopped history with the absorbed multiplier on
the shifted grid and the common field change in the two Wick substitutions. The quadratic
insertions and the initial polynomial are the same on both sides. -/
theorem lastMode_gridShellHistory_rescale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {d : ℕ} (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (t : ℕ → ℂ)
    (A : ℕ → Algebra d) (X : Algebra d) (j : ℕ) :
    witnessUnnormalizedShellHistory
      (fun k => finiteVolumeBBFGridCovariance Γ τ grid (fun w q => (t k) ^ 2 * g k w q))
      (fun _ => LinearMap.id) (fun k => t k • LinearMap.id) A X (j + 1) =
      finiteVolumeShellMoment (finiteVolumeBBFGridCovariance Γ τ grid (g j))
          (t j • LinearMap.id) (t j • LinearMap.id)
          (witnessUnnormalizedShellHistory
            (fun k => finiteVolumeBBFGridCovariance Γ τ grid (fun w q => (t k) ^ 2 * g k w q))
            (fun _ => LinearMap.id) (fun k => t k • LinearMap.id) A X j *
            IsNilpotent.exp (A j)) := by
  have hC : finiteVolumeBBFGridCovariance Γ τ grid (fun w q => (t j) ^ 2 * g j w q) =
      (t j) ^ 2 • finiteVolumeBBFGridCovariance Γ τ grid (g j) := by
    rw [finiteVolumeBBFGridCovariance, finiteVolumeBBFGridCovariance, ← Matrix.diagonal_smul]
    rfl
  rw [witnessUnnormalizedShellHistory, hC, ← lastMode_shellMoment_eq_scaledNoiseCovariance]

end TiltedIsing.Impl.Transfer
