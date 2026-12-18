-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Diagonal-to-physical coordinate matrix

Formalization of `eq:physical-coordinate-matrix`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

abbrev CoordinateMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- The three face densities `(θ₁, θ₂, 1)/(1+θ₁+θ₂)` from
`eq:physical-coordinate-matrix`. -/
noncomputable def physicalFaceDensities (θ₁ θ₂ : ℝ) : Fin 3 → ℝ :=
  ![θ₁ / (1 + θ₁ + θ₂), θ₂ / (1 + θ₁ + θ₂), 1 / (1 + θ₁ + θ₂)]

/-- The matrix `A = I - e αᵀ`, where `α=(ρ₁,ρ₂)ᵀ` and `e=(1,1)ᵀ`,
from `eq:physical-coordinate-matrix`. -/
noncomputable def physicalCoordinateMatrix (θ₁ θ₂ : ℝ) : CoordinateMatrix :=
  Matrix.of fun i j => (if i = j then 1 else 0) - physicalFaceDensities θ₁ θ₂ j.castSucc

/-- For positive slopes, the matrix `A = I-eαᵀ` has determinant `ρ₃>0`
(`eq:physical-coordinate-matrix`). -/
theorem physical_coordinate_matrix (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    Matrix.det (physicalCoordinateMatrix θ₁ θ₂) = physicalFaceDensities θ₁ θ₂ 2 ∧
      0 < physicalFaceDensities θ₁ θ₂ 2 := by
  have hden : 0 < 1 + θ₁ + θ₂ := by linarith
  constructor
  · rw [Matrix.det_fin_two]
    simp [physicalCoordinateMatrix, physicalFaceDensities]
    field_simp
    <;> ring
  · change 0 < (1 : ℝ) / (1 + θ₁ + θ₂)
    exact div_pos (by norm_num) hden

end TiltedIsing.Impl.Transfer

end
