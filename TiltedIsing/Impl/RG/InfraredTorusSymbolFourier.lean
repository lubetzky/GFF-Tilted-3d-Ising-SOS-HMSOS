-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeReconstruction
import Mathlib.Tactic

/-! # Reconstructing the actual shell symbol at nonzero momenta

The Fourier identification needed by the proof of Corollary 5.35 [`cor:infrared-torus`]. This extends the
zero-momentum reconstruction to every momentum in the Brillouin square.
-/

public section
open MeasureTheory Set
open scoped FourierTransform
namespace TiltedIsing.Impl.RG

/-- Fourier inversion for a continuous chart symbol with absolutely
summable lattice inverse transform, in the source normalization. -/
theorem infraredSymbol_lattice_fourier
    (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (hs : Summable (fun z : ℤ × ℤ =>
      shellInverseFourierInterpolation f (z.1, z.2)))
    (p : ℝ × ℝ) (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
    (∑' z : ℤ × ℤ, shellInverseFourierInterpolation f (z.1, z.2) *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = f p := by
  let F := infraredUnitChart f
  have hF : Continuous F := hf.comp (by fun_prop)
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
  have heq (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (infraredCentralTorusLift F) n =
        shellInverseFourierInterpolation f ((e n).1, (e n).2) := by
    rw [infraredUnitChart_fourierCoeff _ hz]
    simp [e, finTwoArrowEquiv]
  have hsum : Summable (UnitAddTorus.mFourierCoeff (infraredCentralTorusLift F)) := by
    have he : UnitAddTorus.mFourierCoeff (infraredCentralTorusLift F) =
        fun n => shellInverseFourierInterpolation f ((e n).1, (e n).2) := funext heq
    rw [he]
    exact (e.summable_iff).2 hs
  let P : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨_, infraredCentralTorusLift_continuous hF hz⟩
  let u : Fin 2 → ℝ := ![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)]
  have hu : ∀ i, u i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    all_goals
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        linarith [(abs_le.mp hp.1).1, (abs_le.mp hp.2).1]
      · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
        linarith [(abs_le.mp hp.1).2, (abs_le.mp hp.2).2]
  have h := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := P) hsum (fun i => (u i : UnitAddCircle))).tsum_eq
  have hval : P (fun i => (u i : UnitAddCircle)) = f p := by
    change infraredCentralTorusLift F (fun i => (u i : UnitAddCircle)) = _
    rw [infraredCentralTorusLift_coe F hz u hu]
    dsimp [F, infraredUnitChart, u]
    congr 1 <;> field_simp
  rw [hval] at h
  have hphase (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourier n (fun i => (u i : UnitAddCircle)) =
        Complex.exp (-Complex.I * (momentumPairing p ((e n).1, (e n).2) : ℂ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      fourier_coe_apply, div_one, Complex.ofReal_one]
    rw [← Complex.exp_add]
    congr 1
    simp [u, e, finTwoArrowEquiv, momentumPairing]
    field_simp
    <;> ring
  change (∑' n, UnitAddTorus.mFourierCoeff (infraredCentralTorusLift F) n •
    UnitAddTorus.mFourier n (fun i => (u i : UnitAddCircle))) = f p at h
  simp only [heq, hphase, smul_eq_mul] at h
  rw [← e.tsum_eq (fun z : ℤ × ℤ => shellInverseFourierInterpolation f (z.1, z.2) *
    Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ)))]
  convert h using 1

/-- The lattice Fourier series of the actual infrared covariance is its
actual shell multiplier throughout the Brillouin square. -/
theorem shellCovariance_lattice_fourier (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (p : ℝ × ℝ)
    (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
    (∑' z : ℤ × ℤ, shellCovariance D j flavor z *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
        shellMultiplier D j flavor p := by
  have he (z : ℤ × ℤ) :
      shellInverseFourierInterpolation (shellMultiplier D j flavor) (z.1, z.2) =
        shellCovariance D j flavor z :=
    shellCovarianceInterpolation_at_lattice D j flavor z
  have hs : Summable (fun z : ℤ × ℤ =>
      shellInverseFourierInterpolation (shellMultiplier D j flavor) (z.1, z.2)) := by
    simp_rw [he]
    exact shellCovariance_summable D j flavor
  simpa only [he] using
    infraredSymbol_lattice_fourier _ (shellMultiplier_contDiff D j flavor).continuous
      (shellMultiplier_unitChart_boundary_zero D j flavor) hs p hp

end TiltedIsing.Impl.RG
