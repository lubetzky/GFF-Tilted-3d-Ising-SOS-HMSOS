-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
import Mathlib.Tactic

/-!
# The adapted coordinate change of the infrared data as a matrix

`AdaptedInfraredCutoffData` records the source's adapted coordinate change
(§5.4.1 [`sec:infrared-scales`]) as a continuous linear equivalence `A` of `ℝ²` with
`L₊(q) = (Aq)₁ + i(Aq)₂` and `L₋ = -conj L₊`. The GMT20 bridge
(`ReferenceLatticeGMT20Bridge.lean`) takes `A` as a real `2 × 2` matrix. This file links the two:
the matrix `referenceLatticeAdaptedMatrix D` of `D.A` in the standard basis acts as `D.A`
(`referenceLatticeAdaptedMatrix_apply`), is invertible, GMT20's symbols built from it are the
source's linear dispersions (`linearDispersion_eq_referenceLatticeGMT20Dispersion`), and the
source's adapted cutoff `χ(Aq/s_j)` (`adaptedInfraredCutoff`) is GMT20's cutoff `χ̄_{-j}` with the
source profile `χ̄(r) = χ(√Δ r/s₀)` whenever `Δ = det A > 0`
(`adaptedInfraredCutoff_eq_referenceLatticeGMT20Cutoff`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The matrix of the adapted coordinate change `D.A` in the standard basis of `ℝ²`. -/
noncomputable def referenceLatticeAdaptedMatrix (D : AdaptedInfraredCutoffData) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(D.A (1, 0)).1, (D.A (0, 1)).1; (D.A (1, 0)).2, (D.A (0, 1)).2]

/-- The matrix of a continuous linear map of `ℝ²` in the standard basis. -/
noncomputable def referenceLatticeMatrixOfLinear (f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(f (1, 0)).1, (f (0, 1)).1; (f (1, 0)).2, (f (0, 1)).2]

theorem referenceLatticeMatrixOfLinear_apply (f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (q : ℝ × ℝ) :
    referenceLatticeMatrixApply (referenceLatticeMatrixOfLinear f) q = f q := by
  have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_rhs => rw [hq]
  rw [map_add, map_smul, map_smul]
  simp only [referenceLatticeMatrixApply, referenceLatticeMatrixOfLinear, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  ext <;> simp [mul_comm]

theorem referenceLatticeAdaptedMatrix_eq (D : AdaptedInfraredCutoffData) :
    referenceLatticeAdaptedMatrix D =
      referenceLatticeMatrixOfLinear D.A.toContinuousLinearMap := rfl

/-- The adapted matrix acts as the adapted coordinate change. -/
theorem referenceLatticeAdaptedMatrix_apply (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    referenceLatticeMatrixApply (referenceLatticeAdaptedMatrix D) q = D.A q := by
  rw [referenceLatticeAdaptedMatrix_eq, referenceLatticeMatrixOfLinear_apply]
  rfl

/-- Two matrices with the same action on `ℝ²` are equal. -/
theorem referenceLatticeMatrix_ext {M M' : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ v, referenceLatticeMatrixApply M v = referenceLatticeMatrixApply M' v) : M = M' := by
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  simp only [referenceLatticeMatrixApply, mul_one, mul_zero, add_zero, zero_add,
    Prod.mk.injEq] at h1 h2
  ext i j
  fin_cases i <;> fin_cases j
  · exact h1.1
  · exact h2.1
  · exact h1.2
  · exact h2.2

/-- The adapted matrix is invertible. -/
theorem referenceLatticeAdaptedMatrix_det_ne_zero (D : AdaptedInfraredCutoffData) :
    (referenceLatticeAdaptedMatrix D).det ≠ 0 := by
  have hmul : referenceLatticeAdaptedMatrix D *
      referenceLatticeMatrixOfLinear D.A.symm.toContinuousLinearMap = 1 := by
    apply referenceLatticeMatrix_ext
    intro v
    rw [← referenceLatticeMatrixApply_mul, referenceLatticeMatrixOfLinear_apply,
      referenceLatticeAdaptedMatrix_apply, referenceLatticeMatrixApply_one]
    exact D.A.apply_symm_apply v
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

/-- The source's flavor `0` is GMT20's `+` flavor and flavor `1` is the `-` flavor. -/
def referenceLatticeFlavorChirality (flavor : Fin 2) : Bool := flavor = 0

/-- `L₊ = D̄₊`: the source's linear dispersion of flavor `0` is GMT20's `+` symbol built from the
adapted matrix (§5.4.1 [`sec:infrared-scales`]). -/
theorem linearDispersion_zero_eq_referenceLatticeGMT20Dispersion (D : AdaptedInfraredCutoffData)
    (q : ℝ × ℝ) :
    linearDispersion D.shell 0 q =
      referenceLatticeGMT20Dispersion (referenceLatticeAdaptedMatrix D) true q := by
  rw [referenceLatticeGMT20Dispersion_true, referenceLatticeAdaptedMatrix_apply,
    D.linear_plus_coordinates]
  rfl

/-- `L₋ = D̄₋`: the source's linear dispersion of flavor `1` is GMT20's `-` symbol. -/
theorem linearDispersion_one_eq_referenceLatticeGMT20Dispersion (D : AdaptedInfraredCutoffData)
    (q : ℝ × ℝ) :
    linearDispersion D.shell 1 q =
      referenceLatticeGMT20Dispersion (referenceLatticeAdaptedMatrix D) false q := by
  rw [D.linear_minus_reflection, referenceLatticeGMT20Dispersion_false,
    linearDispersion_zero_eq_referenceLatticeGMT20Dispersion]
  rfl

/-- Both flavors: `L_flavor = D̄_ω` with `ω = (flavor = 0)`. -/
theorem linearDispersion_eq_referenceLatticeGMT20Dispersion (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) (q : ℝ × ℝ) :
    linearDispersion D.shell flavor q =
      referenceLatticeGMT20Dispersion (referenceLatticeAdaptedMatrix D)
        (referenceLatticeFlavorChirality flavor) q := by
  fin_cases flavor
  · exact linearDispersion_zero_eq_referenceLatticeGMT20Dispersion D q
  · exact linearDispersion_one_eq_referenceLatticeGMT20Dispersion D q

/-- `|L₊(q)| = |Aq|`, read through the adapted matrix. -/
theorem norm_linearDispersion_zero_eq_matrix (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    ‖linearDispersion D.shell 0 q‖ =
      momentumNorm (referenceLatticeMatrixApply (referenceLatticeAdaptedMatrix D) q) := by
  rw [referenceLatticeAdaptedMatrix_apply, D.linear_plus_norm]

/-- **The source's adapted cutoff is GMT20's cutoff (§5.4.1 [`sec:infrared-scales`]).** If `Δ = det A > 0`, then
`χ(Aq/s_j) = χ̄_{-j}(q)` for GMT20's cutoff built from the adapted matrix and the source profile
`χ̄(r) = χ(√Δ r/s₀)`, `s₀ = D.shell.dStar`. -/
theorem adaptedInfraredCutoff_eq_referenceLatticeGMT20Cutoff (D : AdaptedInfraredCutoffData)
    (hA : 0 < (referenceLatticeAdaptedMatrix D).det) (j : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredCutoff D j q =
      referenceLatticeGMT20Cutoff (referenceLatticeAdaptedMatrix D)
        (referenceLatticeGMT20Profile (referenceLatticeAdaptedMatrix D) D.shell.chi
          D.shell.dStar.1) (-(j : ℤ)) q := by
  rw [referenceLatticeGMT20Cutoff_sourceProfile hA D.shell.chi D.shell.chi_radial
    D.shell.dStar.2 (j : ℤ) q, adaptedInfraredCutoff, map_smul,
    referenceLatticeAdaptedMatrix_apply]
  congr 2
  rw [infraredScale, zpow_neg, zpow_natCast, div_eq_mul_inv]

end TiltedIsing.Impl.RG
