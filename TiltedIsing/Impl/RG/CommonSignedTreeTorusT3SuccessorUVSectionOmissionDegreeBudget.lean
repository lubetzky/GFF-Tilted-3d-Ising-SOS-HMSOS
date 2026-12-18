-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberOmissionProfiles
import Mathlib.Tactic

/-! # Summation of the connected-degree omission budget -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A geometric majorant for the connected-degree fibers sums to the explicit degree factor
used by the selected omission profiles. The exponential comparison can be instantiated by the
long-history or exceptional reserve estimate. -/
theorem uvSectionNativeOmission_degreeBudget_of_geometricMajorant
    {ρ sc A t K δ reserve target q : ℝ}
    (hρ : 0 < ρ) (hsc : 0 < sc) (hA : 0 ≤ A) (ht : 0 < t)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hreserve : Real.exp (-reserve) ≤ Real.exp (-target))
    (hq : q = (ρ * Real.sqrt sc) * (A / t)) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hMajorant : ∀ n, B n ≤ K * δ * (A / t)^(n+2)) :
    (∑' n : ℕ, ENNReal.ofReal
      (ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) * Real.exp (-reserve) *
        (((n+2 : ℕ) : ℝ) * B n))) ≤
      ENNReal.ofReal
        ((K * sc⁻¹^2 * (q^2 * (2-q) / (1-q)^2)) * δ * Real.exp (-target)) := by
  have hgeom :
      ∑' n : ℕ, ((n+2 : ℕ) : ℝ) * q^(n+2) = q^2 * (2-q) / (1-q)^2 :=
    uvSectionNativeOmission_degreeGeometricFactor hq0 hq1
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hGeom := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hGeom0 := hasSum_geometric_of_lt_one hq0 hq1
  have hShift : HasSum (fun n : ℕ => ((n+2 : ℕ) : ℝ) * q^n)
      (q / (1-q)^2 + 2 * (1-q)⁻¹) := by
    convert hGeom.add (hGeom0.mul_left 2) using 1 <;> simp [add_mul]
  have hSeries : HasSum (fun n : ℕ => ((n+2 : ℕ) : ℝ) * q^(n+2))
      (q^2 * (q / (1-q)^2 + 2 * (1-q)⁻¹)) := by
    convert hShift.mul_left (q^2) using 1
    funext n
    rw [pow_add]
    ring
  have hsum : Summable (fun n : ℕ => ((n+2 : ℕ) : ℝ) * q^(n+2)) := hSeries.summable
  have hscPow (n : ℕ) : sc^(((n+2 : ℕ) : ℝ)/2-2) =
      (Real.sqrt sc)^(n+2) / sc^2 := by
    rw [Real.rpow_sub hsc (((n+2 : ℕ) : ℝ)/2) 2,
      Real.rpow_div_two_eq_sqrt ((n+2 : ℕ) : ℝ) hsc.le]
    rw [Real.rpow_natCast (Real.sqrt sc) (n+2)]
    exact congrArg (fun y : ℝ => (Real.sqrt sc)^(n+2) / y)
      (Real.rpow_natCast sc 2)
  have hFactor (n : ℕ) :
      ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) * (A/t)^(n+2) =
        sc⁻¹^2 * q^(n+2) := by
    rw [hscPow n, hq, mul_pow, mul_pow, div_pow]
    field_simp [ne_of_gt hsc, ne_of_gt ht]
  have hCoeff : 0 ≤ K * δ * sc⁻¹^2 * Real.exp (-target) := by positivity
  have hDegreeNonneg (n : ℕ) : 0 ≤ ((n+2 : ℕ) : ℝ) := by positivity
  have hTerm (n : ℕ) :
      ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) * Real.exp (-reserve) *
          (((n+2 : ℕ) : ℝ) * B n) ≤
        (K * δ * sc⁻¹^2 * Real.exp (-target)) *
          (((n+2 : ℕ) : ℝ) * q^(n+2)) := by
    have hleft : 0 ≤ ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) := by positivity
    have hright : 0 ≤ ((n+2 : ℕ) : ℝ) * B n :=
      mul_nonneg (hDegreeNonneg n) (hB n)
    have hright' : ((n+2 : ℕ) : ℝ) * B n ≤
        ((n+2 : ℕ) : ℝ) * (K * δ * (A/t)^(n+2)) :=
      mul_le_mul_of_nonneg_left (hMajorant n) (hDegreeNonneg n)
    have hdecay :
        ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) * Real.exp (-reserve) ≤
          ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) * Real.exp (-target) :=
      mul_le_mul_of_nonneg_left hreserve hleft
    calc
      _ ≤ (ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) * Real.exp (-target)) *
          (((n+2 : ℕ) : ℝ) * B n) :=
        mul_le_mul_of_nonneg_right hdecay hright
      _ ≤ (ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2) * Real.exp (-target)) *
          (((n+2 : ℕ) : ℝ) * (K * δ * (A/t)^(n+2))) :=
        mul_le_mul_of_nonneg_left hright' (by positivity)
      _ = (K * δ * sc⁻¹^2 * Real.exp (-target)) *
          (((n+2 : ℕ) : ℝ) * q^(n+2)) := by
        calc
          _ = ((ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2)) * (A/t)^(n+2)) *
              (Real.exp (-target) * (((n+2 : ℕ) : ℝ) * (K * δ))) := by ring
          _ = (sc⁻¹^2 * q^(n+2)) *
              (Real.exp (-target) * (((n+2 : ℕ) : ℝ) * (K * δ))) := by
                rw [hFactor n]
          _ = _ := by ring

  let G := q^2 * (2-q) / (1-q)^2
  let C₀ := K * δ * sc⁻¹^2 * Real.exp (-target)
  have hsumENN :
      (∑' n : ℕ, ENNReal.ofReal (C₀ * (((n+2 : ℕ) : ℝ) * q^(n+2)))) =
        ENNReal.ofReal (C₀ * G) := by
    have hseriesENN :
        (∑' n : ℕ, ENNReal.ofReal (((n+2 : ℕ) : ℝ) * q^(n+2))) =
          ENNReal.ofReal G := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (hDegreeNonneg n) (pow_nonneg hq0 _)) hsum, hgeom]
    calc
      _ = ∑' n : ℕ, ENNReal.ofReal C₀ *
          ENNReal.ofReal (((n+2 : ℕ) : ℝ) * q^(n+2)) := by
        apply tsum_congr
        intro n
        rw [ENNReal.ofReal_mul hCoeff]
      _ = ENNReal.ofReal C₀ *
          ∑' n : ℕ, ENNReal.ofReal (((n+2 : ℕ) : ℝ) * q^(n+2)) :=
        ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal G := by rw [hseriesENN]
      _ = ENNReal.ofReal (C₀ * G) := (ENNReal.ofReal_mul hCoeff).symm
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal
        (C₀ *
          (((n+2 : ℕ) : ℝ) * q^(n+2))) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact ENNReal.ofReal_le_ofReal (hTerm n)
    _ = ENNReal.ofReal (C₀ * G) := hsumENN
    _ = ENNReal.ofReal
        ((K * sc⁻¹^2 * (q^2 * (2-q) / (1-q)^2)) * δ * Real.exp (-target)) := by
      congr 1
      ring

end TiltedIsing.Impl.RG.Packet3
