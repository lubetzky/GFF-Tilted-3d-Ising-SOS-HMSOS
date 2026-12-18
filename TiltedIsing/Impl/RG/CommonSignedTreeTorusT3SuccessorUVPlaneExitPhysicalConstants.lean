-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalRateGauge
import Mathlib.Tactic

/-! # The constants of the plane-exit cap, as caps on the member scale

With the jet scale `s_J = s/2` of the native chart (`uvPlaneExit_infraredScale_zero_member`), the
four constants hypotheses of `uvPlaneExit_canonicalCell_coeffMass_le_of_rate_gauged` reduce to one
smallness cap on the member scale `s` and one choice of the spatial exponent `c`:

* `hrad` holds at the radius `uvPlaneExitRadius pr M` with equality;
* `hgcold` holds at that radius iff `s <= pr^2 / (1024 * Cg * (128 * e * max 1 extBound)^2)`;
* `hext` and `hrowexp` hold if `kappa * sqrt 2 + c <= rate * sqrt 2`, given the lower bounds
  `rate * sqrt s <= externalExponent, rowExponent` of the selector with exponents.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The smallness cap on the member scale `s` that makes the Gram condition hold at the jet scale
`s/2`. -/
@[expose] noncomputable def uvPlaneExitScaleCap (pr Cg extBound : ℝ) : ℝ :=
  pr ^ 2 / (1024 * Cg * (128 * Real.exp 1 * max 1 extBound) ^ 2)

theorem uvPlaneExitScaleCap_pos {pr Cg extBound : ℝ} (hpr : 0 < pr) (hCg : 0 < Cg) :
    0 < uvPlaneExitScaleCap pr Cg extBound := by
  unfold uvPlaneExitScaleCap
  have : 0 < max 1 extBound := lt_of_lt_of_le one_pos (le_max_left _ _)
  positivity

/-- **`hgcold` from the scale cap.** -/
theorem uvPlaneExit_hgcold_of_scaleCap {pr M Mb Cg s : ℝ} (hpr : 0 < pr) (hM : M ≤ Mb)
    (hCg : 0 < Cg) (hs : 0 < s) (hcap : s ≤ uvPlaneExitScaleCap pr Cg Mb) :
    1024 * Cg * (s / 2) ≤ uvPlaneExitRadius pr M ^ 2 / 2 := by
  apply uvPlaneExitRadius_hgcold hpr hM hCg (by positivity)
  unfold uvPlaneExitScaleCap at hcap
  have hm : 0 < max 1 Mb := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hX : 0 < 1024 * Cg * (128 * Real.exp 1 * max 1 Mb) ^ 2 := by positivity
  rw [le_div_iff₀ hX] at hcap
  nlinarith [hcap]

/-- **`hext` / `hrowexp` at the jet scale `s/2`.** -/
theorem uvPlaneExit_exponent_of_rate {κ c rate s E : ℝ} (hs : 0 ≤ s)
    (hrate : κ * Real.sqrt 2 + c ≤ rate * Real.sqrt 2) (hE : rate * Real.sqrt s ≤ E) :
    (κ * Real.sqrt 2 + c) * Real.sqrt (s / 2) ≤ E := by
  refine le_trans ?_ hE
  have h2 : Real.sqrt 2 * Real.sqrt (s / 2) = Real.sqrt s := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  calc (κ * Real.sqrt 2 + c) * Real.sqrt (s / 2)
      ≤ (rate * Real.sqrt 2) * Real.sqrt (s / 2) :=
        mul_le_mul_of_nonneg_right hrate (Real.sqrt_nonneg _)
    _ = rate * (Real.sqrt 2 * Real.sqrt (s / 2)) := by ring
    _ = rate * Real.sqrt s := by rw [h2]

/-- The spatial exponent `c` of the exit can be chosen with `kappa * sqrt 2 + c <= rate * sqrt 2`
and `kappa + 2 * c <= kappaCap`, whenever `kappa <= rate / 16` and `kappa <= kappaCap / 2`. -/
theorem uvPlaneExit_exponent_choice {rate κCap κ : ℝ} (hrate : 0 < rate) (hκCap : 0 < κCap)
    (hκ1 : κ ≤ rate / 16) (hκ2 : κ ≤ κCap / 2) (hκ0 : 0 ≤ κ) :
    ∃ c : ℝ, 0 < c ∧ κ * Real.sqrt 2 + c ≤ rate * Real.sqrt 2 ∧ κ + 2 * c ≤ κCap := by
  refine ⟨min (rate / 2) (κCap / 4), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have h2 : min (rate / 2) (κCap / 4) ≤ rate / 2 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hκ1 (Real.sqrt_nonneg 2), mul_nonneg hrate.le
      (sub_nonneg.mpr h1)]
  · have h2 : min (rate / 2) (κCap / 4) ≤ κCap / 4 := min_le_right _ _
    linarith

end TiltedIsing.Impl.RG.Packet3
