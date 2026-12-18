-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumSignedTable
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkReadout
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Diagonal evaluation of field-free Taylor rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal NNReal

/-- A joint source power series that vanishes at zero evaluates along
the amplitude line by its positive scalar Taylor orders. The amplitude
may lie anywhere strictly inside the joint power series ball. -/
theorem hmsosSampledVacuum_diagonalTaylor_hasSum
    {E : Finset CoefficientRgEdge} {f : CoefficientRgFiniteSource E → ℂ}
    {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 R) (hzero : f 0 = 0)
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ₑ < R) :
    let row (a : ℂ) := f (a • A)
    HasSum (hmsosSampledVacuum_diagonalTaylor row) (row 1) ∧
      ∀ m, hmsosSampledVacuum_diagonalTaylor row m =
        coefficientRgSourceTaylorSum (m + 1) (coefficientRgSourceTaylorReadout f) A := by
  intro row
  let line : ℂ →L[ℂ] CoefficientRgFiniteSource E :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight A
  have hLine (a : ℂ) : line a = a • A := rfl
  have hNorm : ‖line‖ₑ = ‖A‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ContinuousLinearMap.norm_smulRight_apply]
    simp
  have hp' : HasFPowerSeriesOnBall f p (line 0) R := by simpa only [map_zero] using hp
  have hRow := hp'.compContinuousLinearMap
  have hOne : (1 : ℂ) ∈ Metric.eball 0 (R / ‖line‖ₑ) := by
    simp only [Metric.mem_eball, edist_zero_right, enorm_one, hNorm]
    exact ENNReal.lt_div_iff_mul_lt (by simp) (by simp) |>.2 (by simpa using hA)
  have hLineOne (n : ℕ) : (line ∘ fun _ : Fin n => (1 : ℂ)) = fun _ => A := by
    funext i
    simp only [Function.comp_apply, hLine, one_smul]
  have hFac (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hCoeff (n : ℕ) :
      ((n.factorial : ℂ)⁻¹) * iteratedDeriv n row 0 = p n (fun _ => A) := by
    have h := hRow.factorial_smul (1 : ℂ) n
    have hRowEq : f ∘ line = row := funext fun a => congrArg f (hLine a)
    rw [hRowEq, ← iteratedDeriv_eq_iteratedFDeriv] at h
    simp only [FormalMultilinearSeries.compContinuousLinearMap_apply,
      hLineOne, nsmul_eq_mul] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ (hFac n), one_mul]
  constructor
  · have hs : HasSum (fun n => p n (fun _ => A)) (row 1) := by
      simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,
        hLineOne, hLine, one_smul,
        zero_add, Function.comp_apply, row] using hRow.hasSum hOne
    rw [← hasSum_nat_add_iff' 1] at hs
    simp only [Finset.sum_range_one, hp.coeff_zero, hzero, sub_zero] at hs
    exact hs.congr_fun fun m => hCoeff (m + 1)
  · intro m
    rw [hmsosSampledVacuum_diagonalTaylor, hCoeff,
      coefficientRgSourceTaylorSum_eq_diagonalDerivative, ← hp.factorial_smul]
    simp only [nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (hFac (m + 1)), one_mul]

/-- The diagonal normalization of a labelled Taylor coefficient depends
only on the analytic germ at zero. -/
theorem hmsosSampledVacuum_diagonalTaylor_eq_sourceTaylorSum
    {E : Finset CoefficientRgEdge} {f : CoefficientRgFiniteSource E → ℂ}
    (hf : AnalyticAt ℂ f 0) (A : CoefficientRgFiniteSource E) (m : ℕ) :
    hmsosSampledVacuum_diagonalTaylor (fun a : ℂ => f (a • A)) m =
      coefficientRgSourceTaylorSum (m + 1) (coefficientRgSourceTaylorReadout f) A := by
  obtain ⟨p, R, hp⟩ := hf
  let line : ℂ →L[ℂ] CoefficientRgFiniteSource E :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight A
  have hp' : HasFPowerSeriesOnBall f p (line 0) R := by simpa only [map_zero] using hp
  have hRow := hp'.compContinuousLinearMap
  let n := m + 1
  have hLineOne : (line ∘ fun _ : Fin n => (1 : ℂ)) = fun _ => A := by
    funext i
    exact one_smul ℂ A
  have hComp : f ∘ line = fun a : ℂ => f (a • A) := rfl
  have hFactorial := hRow.factorial_smul (1 : ℂ) n
  rw [hComp, ← iteratedDeriv_eq_iteratedFDeriv] at hFactorial
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply, hLineOne] at hFactorial
  unfold hmsosSampledVacuum_diagonalTaylor
  rw [coefficientRgSourceTaylorSum_eq_diagonalDerivative, ← hp.factorial_smul]
  exact congrArg ((n.factorial : ℂ)⁻¹ * ·) hFactorial.symm

/-- Restriction to a single retained colour preserves the packed
absolute Taylor sum and the evaluation on the amplitude line.
The coefficient is also the sum of the original position coefficients. -/
theorem hmsosSampledVacuum_colourTaylor_of_weightedBasis
    {I J : Type*} {E : Finset CoefficientRgEdge}
    (f : I → CoefficientRgFiniteSource E → ℂ) (ι : J → I) (hι : Function.Injective ι)
    {R : ℝ≥0} (hR : 0 < R)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 (R : ℝ)))
    (hz : ∀ i, f i 0 = 0)
    (hMass : Summable fun a : I × ℕ =>
      (∑ e : Fin a.2 → E, ‖coefficientRgSourceTaylorReadout (f a.1) e‖) * (R : ℝ) ^ a.2)
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ < (R : ℝ)) :
    let row (a : ℂ) := ∑' z, f (ι z) (a • A)
    Summable (fun z => ‖f (ι z) A‖) ∧
      HasSum (hmsosSampledVacuum_diagonalTaylor row) (row 1) ∧
      ∀ m, hmsosSampledVacuum_diagonalTaylor row m =
        ∑ e : Fin (m + 1) → E, (∏ i, A (e i)) *
          ∑' z, coefficientRgSourceTaylorReadout (f (ι z)) e := by
  intro row
  let g (z : J) := f (ι z)
  let total (a : CoefficientRgFiniteSource E) := ∑' z, g z a
  have hSub := hMass.comp_injective (Function.Injective.prodMap hι Function.injective_id)
  obtain ⟨p, hp, hAbs, _⟩ :=
    coefficientRgSource_hasPowerSeries_tsum_of_weightedBasis g hR (fun z => hf (ι z)) hSub
  have hA' : ‖A‖ₑ < (R : ℝ≥0∞) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hR) |>.2 hA
  have hZero : total 0 = 0 := by simp only [total, g, hz, tsum_zero]
  obtain ⟨hSum, hCoe⟩ := hmsosSampledVacuum_diagonalTaylor_hasSum hp hZero A hA'
  refine ⟨hAbs A (by simpa only [Metric.mem_ball, dist_zero_right] using hA), hSum, ?_⟩
  intro m
  rw [hCoe m, coefficientRgSourceTaylorSum]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_comm, coefficientRgSourceTaylorReadout_tsum_of_weightedBasis g hR (fun z => hf (ι z)) hSub e]

end TiltedIsing.Impl.Transfer

end
