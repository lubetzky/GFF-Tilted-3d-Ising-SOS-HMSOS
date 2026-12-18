-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Sampling ceilings at the selected scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The endpoint rate fits both sampling ceilings after scaling by the
square root of the selected infrared scale. -/
theorem routeB_scaledSamplingCaps (p s u c η : ℝ) (hs : 0 < s) (hs1 : s / 2 ≤ 1)
    (hu : 0 < u) (hc : 24*u ≤ min c (η / Real.sqrt (max 1 (4*p)))) :
    let σ := s / 2
    let L := max 1 (8*p/s)
    let τ := 6*u*Real.sqrt σ
    0 < τ ∧ τ ≤ min (c * Real.sqrt (min s 1) / 4) (η / Real.sqrt L) ∧
      ∀ κ : ℝ, κ ≤ u → 12*κ*Real.sqrt σ ≤ 2*τ := by
  intro σ L τ
  have hσ := half_pos hs
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  have hT : 0 < max 1 (4*p) := zero_lt_one.trans_le (le_max_left ..)
  have hprod : L * σ ≤ max 1 (4*p) := by
    dsimp only [L,σ]
    rw [max_mul_of_nonneg _ _ hσ.le, one_mul, div_mul_div_comm,
      mul_comm s (2:ℝ), mul_div_mul_right _ _ hs.ne']
    exact max_le (hs1.trans (le_max_left ..))
      (by linarith [le_max_right (1:ℝ) (4*p)])
  obtain ⟨hr,hη⟩ := le_min_iff.mp hc
  refine ⟨by unfold τ σ; positivity, le_min ?_ ?_, ?_⟩
  · have hmin : σ ≤ min s 1 := le_min (half_le_self hs.le) hs1
    have h := mul_le_mul hr (Real.sqrt_le_sqrt hmin)
      (Real.sqrt_nonneg _) (by linarith : 0 ≤ c)
    unfold τ
    linarith only [h]
  · apply (le_div_iff₀ (Real.sqrt_pos.mpr hL)).mpr
    calc
      τ * Real.sqrt L = 6*u * Real.sqrt (L * σ) := by
        rw [Real.sqrt_mul hL.le]; unfold τ; ring
      _ ≤ 24*u * Real.sqrt (max 1 (4*p)) :=
        mul_le_mul (by linarith) (Real.sqrt_le_sqrt hprod)
          (Real.sqrt_nonneg _) (by positivity)
      _ ≤ η := (le_div_iff₀ (Real.sqrt_pos.mpr hT)).mp hη
  · intro κ hk
    unfold τ
    linarith only [mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg σ)]

end TiltedIsing.Impl.RG.Packet3
