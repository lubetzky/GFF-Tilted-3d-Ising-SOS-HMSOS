-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeCutoffKernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Sampling at real Taylor points

Step 1 of the proof of Proposition 5.12 [`st:first-external`]; §5.4.1 [`sec:infrared-scales`]. The sampling
kernel is used at a real interpolation point. This module reconstructs
the shifted cutoff symbol by its absolutely convergent Fourier series;
no leg is projected in a tree recursion.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Fourier reconstruction for any smooth symbol vanishing on the chart faces. -/
theorem jetSmoothSymbol_latticeSeries (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ)) *
        UnitAddTorus.mFourier y
          ![(q.1 / (2 * Real.pi) : UnitAddCircle), (q.2 / (2 * Real.pi) : UnitAddCircle)])
      (f q) := by
  let g := infraredUnitChart f
  have hg : ContDiff ℝ ∞ g := hf.comp (by fun_prop [infraredUnitChart])
  have hs := renormalizedSmoothChart_coefficients_summable g hg hz
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨infraredCentralTorusLift g, infraredCentralTorusLift_continuous hg.continuous hz⟩
  let x : Fin 2 → ℝ := ![q.1 / (2 * Real.pi), q.2 / (2 * Real.pi)]
  have hx : ∀ i, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro i
    have ha : |if i = 0 then q.1 else q.2| ≤ Real.pi := by
      split_ifs
      · exact (norm_fst_le q).trans hq
      · exact (norm_snd_le q).trans hq
    have he : x i = (if i = 0 then q.1 else q.2) / (2 * Real.pi) := by
      fin_cases i <;> simp [x]
    rw [he, Set.mem_Icc, ← abs_le, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    linarith
  have hh := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs
    (fun i => (x i : UnitAddCircle))
  have hv : F (fun i => (x i : UnitAddCircle)) = f q := by
    rw [show F (fun i => (x i : UnitAddCircle)) = g x from
      infraredCentralTorusLift_coe g hz x hx]
    dsimp [g, infraredUnitChart, x]
    congr 1
    ext <;> field_simp
  rw [hv] at hh
  change HasSum (fun y => UnitAddTorus.mFourierCoeff
    (infraredCentralTorusLift (infraredUnitChart f)) y *
      UnitAddTorus.mFourier y (fun i => (x i : UnitAddCircle))) _ at hh
  simp_rw [infraredUnitChart_fourierCoeff f hz] at hh
  convert hh using 1
  funext y
  congr 2
  funext i
  fin_cases i <;> rfl

/-- Multiplication of the symbol by a real-position phase translates its
continuous inverse transform, before any absolute value is taken. -/
theorem jetInverseFourier_phase_shift (f : ℝ × ℝ → ℂ) (z u : ℝ × ℝ) :
    shellInverseFourierInterpolation
      (fun q => f q * Complex.exp (Complex.I * (momentumPairing q z : ℂ))) u =
      shellInverseFourierInterpolation f (z + u) := by
  unfold shellInverseFourierInterpolation
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [momentumPairing, Prod.fst_add, Prod.snd_add, mul_add,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Real-offset sampling for every plane wave in the low chart. The
sampling kernel is exactly the inverse transform of the chosen cutoff. -/
theorem jetSampling_planeWave (D : InfraredShellData) (h : ℕ) (z q : ℝ × ℝ)
    (hq : ‖q‖ ≤ Real.pi) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
        (z - ((y 0 : ℝ), (y 1 : ℝ))) *
        UnitAddTorus.mFourier y
          ![(q.1 / (2 * Real.pi) : UnitAddCircle), (q.2 / (2 * Real.pi) : UnitAddCircle)])
      (renormalizedExternalCutoff D h q *
        Complex.exp (Complex.I * (momentumPairing q z : ℂ))) := by
  let f : ℝ × ℝ → ℂ := fun q => renormalizedExternalCutoff D h q *
    Complex.exp (Complex.I * (momentumPairing q z : ℂ))
  have hp : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (momentumPairing q z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const))
  have hf : ContDiff ℝ ∞ f :=
    (renormalizedExternalCutoff_contDiff D h).mul (contDiff_const.mul hp).cexp
  have hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0 := by
    intro x hx
    change infraredUnitChart (renormalizedExternalCutoff D h) x * _ = 0
    rw [renormalizedExternalCutoff_chart_boundary_zero D h x hx, zero_mul]
  have hh := jetSmoothSymbol_latticeSeries f hf hz q hq
  simp_rw [f, jetInverseFourier_phase_shift] at hh
  simpa only [sub_eq_add_neg, Prod.neg_mk] using hh

end TiltedIsing.Impl.RG
