-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSlow
import Mathlib.Tactic

/-! # Inverse charge transform of the native local quadratic

For a black–white ordered coefficient, summing the two diagonal
Majorana rows gives a factor one half under the inverse charge
transform. The ordered (2!) conversion cancels that half.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The inverse coefficients from each native Majorana into the
doubled charge basis, with the native index first and the chart index second. -/
noncomputable def chartMajoranaInverseEntry (γ α : Fin 4) : ℂ :=
  star (chartMajoranaEntry α γ) / 2

/-- The concrete two-by-two changes of basis in the two chiralities
invert each other, with the prescribed four-leg ordering. -/
theorem chartMajoranaInverseEntry_mul :
    (Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ) *
        (Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α) = 1 ∧
    (Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α) *
        (Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ) = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, chartMajoranaEntry,
      chartMajoranaInverseEntry, infraredLabelFlavor, Complex.star_def, Complex.I_sq,
      Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

private theorem chartKineticRestored_label_eq {K : PlaneKernel} (h : PlaneKineticForm K)
    (γ δ : Fin 4) (hc : plusChirality γ = plusChirality δ) (x : Position) :
    planeKineticKernel K ![(0, γ), (x, γ)] * (fermiPhase γ 0 * fermiPhase γ x) =
      planeKineticKernel K ![(0, δ), (x, δ)] * (fermiPhase δ 0 * fermiPhase δ x) := by
  have hp (α : Fin 4) : fermiPhase α 0 * fermiPhase α x ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  simp only [planeKineticKernel, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    sub_zero]
  rw [div_mul_cancel₀ _ (hp γ), div_mul_cancel₀ _ (hp δ),
    (h.2 γ).1, (h.2 γ).2, (h.2 δ).1, (h.2 δ).2, hc]

/-- The ordered folded row is exactly the phased native kinetic
coefficient transformed by the inverse charge matrix, including the
degree-two factorial. The mixed Majorana color rows are zero in the
native kinetic kernel. -/
theorem chartCellKineticRow_inverse_transport_of_kineticForm {K : PlaneKernel}
    (h : PlaneKineticForm K) (ω : Fin 2) (r : Position) :
    let x := chartCellSite 1 r
    (2 : ℂ) * (∑ γ : Fin 4,
      (planeKineticKernel K ![(0, γ), (x, γ)] * (fermiPhase γ 0 * fermiPhase γ x)) *
        (chartMajoranaInverseEntry γ (jetBlackLabel ω) *
          chartMajoranaInverseEntry γ (jetWhiteLabel ω))) =
      chartCellKineticRow ω (planeRatio K) r := by
  let x := chartCellSite 1 r
  let c (γ : Fin 4) :=
    planeKineticKernel K ![(0, γ), (x, γ)] * (fermiPhase γ 0 * fermiPhase γ x)
  have h₂ : c 2 = c 0 := chartKineticRestored_label_eq h 2 0 (by decide) x
  have h₃ : c 3 = c 1 := chartKineticRestored_label_eq h 3 1 (by decide) x
  change 2 * (∑ γ : Fin 4, c γ *
    (chartMajoranaInverseEntry γ (jetBlackLabel ω) *
      chartMajoranaInverseEntry γ (jetWhiteLabel ω))) = _
  calc
    _ = c (chartFirstMajorana ω) := by
      rw [Fin.sum_univ_four, h₂, h₃]
      fin_cases ω <;>
        norm_num [chartMajoranaInverseEntry, chartMajoranaEntry, chartFirstMajorana, Fin.castLE,
          jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, Complex.star_def,
          Complex.I_mul_I, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
    _ = _ := chartCellKineticRow_eq_of_kineticForm h ω r

/-- Dividing the actual folded first jet by the chart kinetic unit
recovers the relative native ratio. -/
theorem chartCellKinetic_ratio (z : ℂ) :
    deriv (fun t : ℝ => chartCellKineticSymbol 0 z (t • jetMomentumBasis 0)) 0 /
      chartCellUnit 0 0 = z := by
  rw [(chartCellKineticSymbol_hasDerivAt 0 0 z).deriv, mul_div_cancel_right₀ _ chartCellUnit_ne]

end TiltedIsing.Impl.Reference.GMT17Native
