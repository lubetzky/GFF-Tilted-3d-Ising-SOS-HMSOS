-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarTest
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # Absolute summability of the signed periodic scalar tests -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The unit-modulus periodic phase costs only the common Haar
factor. A finite total variation budget therefore gives the absolute
summability needed in both the full scalar sum and its arity fibres. -/
theorem finiteWindowScalarMode_summable_norm_of_variation
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) (q : ℤ × ℤ)
    (hMass : (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j U o).variation univ) ≠ ⊤) :
    let s := packet7InitialRadius w.D / 2
    let F (x : Pos 0 2) := Complex.exp (Complex.I *
      (dot (packet7C3WardPeriodicMode w.L q) (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
    Summable (fun o => ‖(s : ℂ)^2 * ∫ᵛ x, F x
      ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U o]‖) := by
  intro s F
  let μ := selectedP180FiniteWindowOccurrenceTerm w g j U
  have hF (x : Pos 0 2) : ‖F x‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    change ENNReal.ofReal ‖Complex.exp (Complex.I *
      (dot (packet7C3WardPeriodicMode w.L q) (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))‖ ≤ 1
    rw [Complex.norm_exp_I_mul_ofReal, ENNReal.ofReal_one]
  have h (o) :
      ‖(s : ℂ)^2 * ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ o]‖ₑ ≤
        ‖(s : ℂ)^2‖ₑ * (μ o).variation univ := by
    rw [enorm_mul]
    apply mul_le_mul' le_rfl
    have H := VectorMeasure.enorm_integral_le_of_enorm_le_const
      (μ := μ o) (f := F) (B := ContinuousLinearMap.mul ℝ ℂ) (Eventually.of_forall hF)
    simpa only [ContinuousLinearMap.opENorm_mul, one_mul] using H
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top enorm_ne_top hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
