-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedShell
import Mathlib.Tactic

/-! # Reading a fixed coupling series out of the joint scale norm -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Extract a fixed field and source degree from the joint norm.
The order series may be extracted before any convergence is known. -/
theorem referenceUV_uvJointMass_degreeSeries_le
    (γ ζ : ℝ≥0∞) (mass : ℕ → ℕ → ℕ → ℝ≥0∞) (q f : ℕ) :
    (∑' r, γ^r * ζ^q * mass r q f) ≤ referenceUV_uvJointMass γ ζ mass := by
  apply ENNReal.tsum_le_tsum
  intro r
  exact (ENNReal.le_tsum (f := fun i => γ^r*ζ^q*mass r q i) f).trans
    (ENNReal.le_tsum (f := fun j => ∑' i, γ^r*ζ^j*mass r j i) q)

/-- If the sector is irrelevant, the same extraction is available
directly from the irrelevant norm. -/
theorem referenceUV_uvIrrelevantJointMass_degreeSeries_le
    (γ ζ : ℝ≥0∞) (mass : ℕ → ℕ → ℕ → ℝ≥0∞) (q f : ℕ)
    (hirr : referenceUV_uvIrrelevantPair q f) :
    (∑' r, γ^r * ζ^q * mass r q f) ≤ referenceUV_uvIrrelevantJointMass γ ζ mass := by
  unfold referenceUV_uvIrrelevantJointMass
  simpa only [if_pos hirr] using referenceUV_uvJointMass_degreeSeries_le γ ζ
    (fun r q f => if referenceUV_uvIrrelevantPair q f then mass r q f else 0) q f

/-- The extractable raw series is multiplied by precisely the field,
source, and common scale normalization factors. -/
theorem referenceUV_uvIrrelevantJointMass_scaledDegreeSeries_le
    (γ ζ τ A : ℝ≥0∞) (mass K : ℕ → ℕ → ℕ → ℝ≥0∞) (q f : ℕ)
    (hirr : referenceUV_uvIrrelevantPair q f) (hm : ∀ r, mass r q f = A * K r q f) :
    (τ * ζ^q * A) * (∑' r, γ^r * K r q f) ≤
      τ * referenceUV_uvIrrelevantJointMass γ ζ mass := by
  have H := referenceUV_uvIrrelevantJointMass_degreeSeries_le γ ζ mass q f hirr
  simp_rw [hm] at H
  have he (r : ℕ) : γ^r*ζ^q*(A*K r q f) = (ζ^q*A)*(γ^r*K r q f) := by ac_rfl
  simp_rw [he] at H
  rw [ENNReal.tsum_mul_left] at H
  rw [mul_assoc τ (ζ^q), mul_assoc]
  exact mul_le_mul' le_rfl H

end TiltedIsing.Impl.RG
