-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBOrdinaryEndpointFixedRate
public import TiltedIsing.Impl.RG.RouteBEndpointRateSampling
public import TiltedIsing.Impl.RG.RouteBScaledSamplingCaps

public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Reference Packet3

/-- The preselected rate meets both ordinary endpoint sampling reserves. -/
theorem packet8RouteBEndpointRate_ordinaryGuards (sp : P188.Pos) (s η : ℝ)
    (hs : 0 < s) (hs1 : s / 2 ≤ 1) (hη : 0 < η)
    (hηrate : 24 * (packet8RouteBEndpointRate sp).val ≤ η / Real.sqrt (max 1 (4*sp.val))) :
    let u := (packet8RouteBEndpointRate sp).val
    let σ := s / 2
    let τ := 6*u*Real.sqrt σ
    let f := @packet7C3PhaseFree_endpointMark_normAt_le_of_variation coefficientRgReferenceSampler
    let j := @routeB_ordinaryTrim_joinedNormAt_le_variation coefficientRgReferenceSampler
    u ≤ f.choose_spec.choose ∧
    u * Real.sqrt σ ≤ f.choose_spec.choose_spec.choose_spec.choose * Real.sqrt σ / 4 ∧
    Real.sqrt (max 1 (max 1 (4*sp.val) / σ)) * (u * Real.sqrt σ) ≤ η ∧
    τ ≤ j.choose_spec.choose * Real.sqrt σ / 4 ∧
    u * Real.sqrt σ ≤ 2*τ ∧
    Real.sqrt (max 1 (8*sp.val/s)) * τ ≤ η := by
  intro u σ τ f j
  have hu : 0 < u := (packet8RouteBEndpointRate sp).property
  have hσ : 0 < σ := half_pos hs
  have hT : 0 < max 1 (4*sp.val) := zero_lt_one.trans_le (le_max_left ..)
  have hb : 24*u ≤ min f.choose_spec.choose (min f.choose_spec.choose_spec.choose_spec.choose j.choose_spec.choose) := by
    dsimp [u, f, j, packet8RouteBEndpointRate]
    have hx (x : ℝ) : 24 * (x / 24) = x := by ring
    rw [hx]
    exact le_min (min_le_left ..) (le_min ((min_le_right ..).trans (min_le_left ..))
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  obtain ⟨hc, hc0, hj⟩ := le_min_iff.mp hb |>.imp_right le_min_iff.mp
  have hη' : 24*u*Real.sqrt (max 1 (4*sp.val)) ≤ η :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hT)).mp hηrate
  have hprod : max 1 (max 1 (4*sp.val) / σ) * σ ≤ max 1 (4*sp.val) := by
    rw [max_mul_of_nonneg _ _ hσ.le, one_mul, div_mul_cancel₀ _ hσ.ne']
    exact max_le (hs1.trans (le_max_left ..)) le_rfl
  have hw : Real.sqrt (max 1 (max 1 (4*sp.val) / σ)) * (u * Real.sqrt σ) ≤ η := by
    calc
      _ = u * Real.sqrt (max 1 (max 1 (4*sp.val) / σ) * σ) := by
        rw [Real.sqrt_mul (zero_le_one.trans (le_max_left ..))]; ring
      _ ≤ u * Real.sqrt (max 1 (4*sp.val)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) hu.le
      _ ≤ η := by nlinarith [Real.sqrt_nonneg (max 1 (4*sp.val))]
  have hcj : 24*u ≤ min j.choose_spec.choose (η / Real.sqrt (max 1 (4*sp.val))) :=
    le_min hj hηrate
  obtain ⟨hτ, ht, hr⟩ := routeB_scaledSamplingCaps sp.val s u j.choose_spec.choose η hs hs1 hu hcj
  have ht' := le_min_iff.mp ht
  have htη : Real.sqrt (max 1 (8*sp.val/s)) * τ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_left ..)))).mp ht'.2
  have hlocal : u * Real.sqrt σ ≤ f.choose_spec.choose_spec.choose_spec.choose * Real.sqrt σ / 4 := by
    have h := mul_le_mul_of_nonneg_right hc0 (Real.sqrt_nonneg σ)
    linarith
  have hjoined : τ ≤ j.choose_spec.choose * Real.sqrt σ / 4 := by
    have h := mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg σ)
    dsimp [τ]
    linarith
  refine ⟨by linarith, hlocal, hw, hjoined, ?_, htη⟩
  dsimp [τ]
  nlinarith [Real.sqrt_nonneg σ]

end TiltedIsing.Impl.RG.Weak51
