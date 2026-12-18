-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusInfraredBudgets
import Mathlib.Tactic

/-! # Empty infrared shells do not change the reference coefficients (O2)

On the torus of side `L` the shells at scales `k` with `L 2^k ≤ 2` vanish identically
(`referenceDensityShellCutoff_eq_zero_of_small`). Hence integrating them changes nothing:
the coefficient family with lowest scale `h` and `d + n` shells equals the family with
lowest scale `h + d` and `n` shells when `L 2^{h+d} ≤ 2`. At the infrared index
`h = j_L - 1` of the consumer (`referenceDensityTorusIRScaleIndex`) this removes the three
shells `j_L, j_L + 1, j_L + 2` (`referenceUV_torusCoefficient_irScale_eq`).

## Statement
* `referenceUV_spatialBand_eq_of_emptyShells`, `referenceUV_torusCoefficient_eq_of_emptyShells`:
  helpers (consequence of the definition of the shells, the antiperiodic momenta `(2π/L)(ℤ² + (1/2, 1/2))`). Premise `L * 2^(h+d) ≤ 2`; no
  constant.
* `referenceUV_torusCoefficient_irScale_eq`: for `L > 0`, `h = j_L - 1` and `n ≥ 3`, the
  coefficient at `(h, n)` equals the one at `(h + 3, n - 3)`, at the same carrier `M`.
  Premises `0 < L`, `3 ≤ n`; no constant.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The band above `h` with `d + n` shells equals the band above `h + d` with `n` shells
when the `d` lowest shells lie below the first antiperiodic momentum. -/
theorem referenceUV_spatialBand_eq_of_emptyShells (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (d n : ℕ) (hd : L * (2 : ℝ)^(h + d) ≤ 2) (ω : Bool) (x : ℝ × ℝ) :
    referenceUV_spatialBand L hL M h (d + n) ω x =
      referenceUV_spatialBand L hL M (h + d) n ω x := by
  unfold referenceUV_spatialBand
  rw [Finset.sum_range_add]
  have hz : ∑ j ∈ Finset.range d,
      referenceDensityFiniteTorusShellKernel L hL M (h + 1 + (j : ℤ)) ω x = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply referenceDensityFiniteTorusShellKernel_eq_zero_of_small
    calc L * (2 : ℝ)^(h + 1 + (j : ℤ)) ≤ L * (2 : ℝ)^(h + d) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hL.le
      _ ≤ 2 := hd
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  push_cast
  ring

/-- Integrating empty infrared shells leaves every actual coefficient measure unchanged. -/
theorem referenceUV_torusCoefficient_eq_of_emptyShells
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (d n : ℕ)
    (hd : L * (2 : ℝ)^(h + d) ≤ 2) (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h (d + n) j =
      referenceUV_torusCoefficient (r := r) L hL v χ α M (h + d) n j := by
  have hband (ω : Bool) (x : ℝ × ℝ) :=
    referenceUV_spatialBand_eq_of_emptyShells L hL M h d n hd ω x
  have hCov {p : ℕ} (c e : Fin p → Bool) (x y : Fin p → ℝ × ℝ) :
      referenceUV_torusOccurrenceCovariance L hL M h (d + n) c e x y =
      referenceUV_torusOccurrenceCovariance L hL M (h + d) n c e x y := by
    ext i k
    simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, hband]
  have hLog
      (a : ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
        (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (r+q))) :
      a.logDensity L hL M h (d + n) = a.logDensity L hL M (h + d) n := by
    funext x
    unfold ReferenceUVSelectedCoefficient.logDensity
    rw [hCov]
  simp only [referenceUV_torusCoefficient, referenceUV_symmetrizeCoefficient,
    referenceUV_torusOrderedCoefficient, referenceUV_anchoredCoefficient,
    ReferenceUVSelectedCoefficient.anchoredLog, hLog]

/-- At the consumer's infrared index `h = j_L - 1` the three lowest shells are empty. -/
theorem referenceUV_torusCoefficient_irScale_eq
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (n : ℕ) (hn : 3 ≤ n)
    (j : Fin f ⊕ Fin q) :
    let h := referenceDensityTorusIRScaleIndex L - 1
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusCoefficient (r := r) L hL v χ α M (h + 3) (n - 3) j := by
  intro h
  have hd : L * (2 : ℝ)^(h + ((3 : ℕ) : ℤ)) ≤ 2 := by
    have he : h + ((3 : ℕ) : ℤ) = Int.floor (Real.logb 2 L⁻¹) + 1 := by
      simp only [h, referenceDensityTorusIRScaleIndex]; push_cast; ring
    rw [he, zpow_add_one₀ (by norm_num)]
    have hfl : (2 : ℝ)^(Int.floor (Real.logb 2 L⁻¹)) ≤ L⁻¹ := by
      calc (2 : ℝ)^(Int.floor (Real.logb 2 L⁻¹))
          ≤ (2 : ℝ)^(Real.logb 2 L⁻¹) := by
            rw [← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
        _ = L⁻¹ := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have := mul_le_mul_of_nonneg_left hfl hL.le
    rw [mul_inv_cancel₀ hL.ne'] at this
    nlinarith
  have H := referenceUV_torusCoefficient_eq_of_emptyShells (r := r) L hL v χ α M h 3 (n - 3)
    hd j
  rwa [show 3 + (n - 3) = n by omega] at H

end TiltedIsing.Impl.RG
