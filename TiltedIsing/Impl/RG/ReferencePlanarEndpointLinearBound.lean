-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointHalfDisc
import Mathlib.Tactic

/-! # Linear coupling reserve for the planar endpoint -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The explicit endpoint majorant is linear in the normalized coupling on
half of the coupling disc, provided the degree series has a half-unit reserve. -/
theorem referencePlanar_endpoint_majorant_linear
    (cS κ s : ℝ) (Bt t a : ℝ≥0∞) (ht : t ≤ 1 / 2) (ha : a ≤ 1 / 2) :
    ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κ^4) *
      (ENNReal.ofReal (s^(-2 : ℝ)) *
        ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * t *
          (1 - t)⁻¹ * (1 - a)⁻¹))) ≤
    (ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κ^4) *
      (ENNReal.ofReal (s^(-2 : ℝ)) *
        ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * 4)))) * t := by
  have h := referencePlanar_two_geometric_factors_le t a ht ha
  have h' := mul_le_mul' (le_refl (Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹)) h
  have h'' := mul_le_mul' (le_refl (ENNReal.ofReal (s^(-2 : ℝ)))) h'
  have h''' := mul_le_mul' (le_refl (ENNReal.ofReal (2+48/κ^4))) h''
  have h'''' := mul_le_mul' (le_refl (ENNReal.ofReal (3*cS))) h'''
  simpa only [mul_assoc] using h''''

end TiltedIsing.Impl.RG
