-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # One choice of coupling radius and comparison allowance -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- A single compact subdisc pays the pointwise plane budget, the
ordinary activity cap, and the connected reserve. The discrepancy
allowance also pays the single forcing allowance of the convolution. -/
theorem nativePosition_forcingDisc_choice
    (A θ cT d cap : ℝ) (hA : 0 ≤ A) (hθ : 0 < θ) (hcT : 0 ≤ cT)
    (hd : 0 < d) (hcap : 0 < cap) :
    ∃ r a : ℝ, 0 < r ∧ r < d ∧ 0 < a ∧ A*r ≤ a ∧ a ≤ cap ∧
      a ≤ 1/(8*θ) ∧ a+a+a ≤ 1/(2*θ) ∧ 320*cT*θ*(a+a+a) ≤ 1/25 := by
  let a := min cap (min (1/(8*θ)) (1/(24000*(cT+1)*(θ+1))))
  have ha : 0 < a := lt_min hcap (lt_min (by positivity) (by positivity))
  let r := min (d/2) (a/(A+1))
  have hr : 0 < r := lt_min (half_pos hd) (by positivity)
  have hrd : r < d := (min_le_left ..).trans_lt (half_lt_self hd)
  have hAr : A*r ≤ a := by
    calc
      _ ≤ (A+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ ≤ (A+1)*(a/(A+1)) := mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
      _ = a := by field_simp
  have haθ : a ≤ 1/(8*θ) := (min_le_right ..).trans (min_le_left ..)
  have hTri : a+a+a ≤ 1/(2*θ) := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*θ)).mp haθ
    apply (le_div_iff₀ (by positivity : 0 < 2*θ)).mpr
    linarith
  have hC : 320*cT*θ*(a+a+a) ≤ 1/25 := by
    have haC : a ≤ 1/(24000*(cT+1)*(θ+1)) := (min_le_right ..).trans (min_le_right ..)
    have h := (le_div_iff₀ (by positivity : 0 < 24000*(cT+1)*(θ+1))).mp haC
    calc
      _ = 960*(cT*θ)*a := by ring
      _ ≤ 960*((cT+1)*(θ+1))*a := by gcongr <;> linarith
      _ ≤ _ := by nlinarith
  exact ⟨r, a, hr, hrd, ha, hAr, min_le_left .., haθ, hTri, hC⟩

end TiltedIsing.Impl.Reference.Packet7R1
