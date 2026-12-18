-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticBounds
import Mathlib.Tactic

/-! # The selected-mode curvature ratio -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- Statement for the size of the ratio in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The displacements are the shortest representatives of the
actual nearest shifted-grid modes. The ratio uses the dressed curvature and
the linear symbol from the same matched setup. At an exact zero its value
is the removable value zero. The bound is uniform in the matched parameter,
the two zeros, and the character, including a singular character. -/
theorem witnessLastMode_curvatureRatio_le_of_nearest
    (F : DressedDispersionSourceExactZeroFamily) (H : ℝ) (hH : 0 < H) :
    ∃ A > 0, ∃ N₀ : ℕ,
      ∀ (y : DressedSourceParameter F.s₀.1 F.bStar) (T : RGTorusShape),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        ∀ (θ : ℝ × ℝ) (k : FourierTorus) (plus : Bool),
          let P := F.physicalSetup y
          let p := if plus then physicalDispersionPlusCenter P else physicalDispersionMinusCenter P
          IsNearestRgMomentum (rgKasteleynModeBasis T.basis) θ (rgFourierProjection p) k →
          ∀ (q : ℝ × ℝ), rgFourierProjection (p + q) = k →
            ‖q‖ = dist k (rgFourierProjection p) →
          ∀ Z : ℂ,
            let L := if plus then physicalDispersionLinearPlus P q else physicalDispersionLinearMinus P q
            let R := physicalDressedDispersion P (p + q) - L
            ‖R / (Z * L)‖ ≤ A * ‖Z⁻¹‖ / (T.scale : ℝ) := by
  obtain ⟨r, c, hr, hc, hlo⟩ := rgDressedFourierDispersion_localLower F
  obtain ⟨C, t, hC, ht, hTaylor⟩ := F.toSmall.plus_uniformQuadraticRemainder
  let B := 2 * Real.pi * H
  have hB : 0 < B := by dsimp [B]; positivity
  let b := min r (min (t / Real.sqrt 2) (c / (4 * C)))
  have hb : 0 < b := lt_min hr (lt_min (by positivity) (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / b)
  refine ⟨(4 * C / c) * B, by positivity, N₀, ?_⟩
  intro y T hshape hNT θ k plus P p hk q hproj hq Z L R
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hshape' : rgTorusShapeNorm (rgKasteleynModeTorus T) ≤ H :=
    (rgKasteleynModeTorus_shapeNorm T).trans_le hshape
  obtain ⟨m, hm, hnear⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
    hshape' θ (rgFourierProjection p)
  have hqnear : ‖q‖ ≤ B / N := by
    rw [hq]
    have hnear' : dist m (rgFourierProjection p) ≤ (2 * Real.pi) * (H / N) := hnear
    exact (hk.2 m hm).trans (by simpa only [B, mul_div_assoc] using hnear')
  have hNN : (N₀ : ℝ) ≤ N := by
    change (N₀ : ℝ) ≤ ((T.scale : ℕ) : ℝ)
    exact_mod_cast hNT
  have hsmall : ‖q‖ < b := by
    refine hqnear.trans_lt ((div_lt_iff₀ hN).mpr ?_)
    linarith [(div_lt_iff₀ hb).mp (hN₀.trans_le hNN)]
  have hrq : ‖q‖ < r := hsmall.trans_le (min_le_left _ _)
  have htq : momentumNorm q < t := by
    refine (momentumNorm_le_sqrt_two_mul_productNorm q).trans_lt ?_
    have h := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _) : b ≤ t / Real.sqrt 2)
    simpa only [mul_comm ‖q‖] using (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mp h
  have hR : ‖R‖ ≤ 2 * C * ‖q‖^2 := by
    have hTaylor' : ‖R‖ ≤ C * momentumNorm q ^ 2 := by
      cases plus
      · exact witnessDressedMinusTaylor_bound F.toSmall C t hTaylor y q htq
      · change ‖physicalDressedDispersion P (physicalDispersionPlusCenter P + q) -
          physicalDispersionLinearPlus P q‖ ≤ _
        rw [← physicalDispersionLinearPlusCLM_apply]
        exact hTaylor y q htq
    refine hTaylor'.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (momentumNorm_nonneg _) (momentumNorm_le_sqrt_two_mul_productNorm _) 2)
      hC.le).trans (le_of_eq ?_))
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hp : rgFourierProjection p = rgFourierProjection (physicalDispersionPlusCenter P) ∨
      rgFourierProjection p = rgFourierProjection (physicalDispersionMinusCenter P) := by
    cases plus <;> simp [p]
  have hD := hlo y k (rgFourierProjection p) hp (hq ▸ hrq)
  rw [← hq, ← hproj, rgDressedFourierDispersion_projection] at hD
  have hRsmall : ‖R‖ ≤ (c / 2) * ‖q‖ := by
    refine hR.trans ?_
    have h := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _) : b ≤ c / (4 * C))
    have h' := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp h
    nlinarith [mul_nonneg (show 0 ≤ c - ‖q‖ * (4 * C) by linarith) (norm_nonneg q)]
  have hL : (c / 2) * ‖q‖ ≤ ‖L‖ := by
    have htri := norm_add_le R L
    rw [show R + L = physicalDressedDispersion P (p + q) from sub_add_cancel _ _] at htri
    linarith
  have hwave : ‖R / (Z * L)‖ = ‖R / L‖ * ‖Z⁻¹‖ := by
    rw [norm_div, norm_mul, norm_div, norm_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hwave]
  have hratio : ‖R / L‖ ≤ (4 * C / c) * ‖q‖ := by
    by_cases hz : ‖q‖ = 0
    · have hRzero : ‖R‖ = 0 := le_antisymm (by simpa [hz] using hR) (norm_nonneg _)
      simp [hRzero, hz]
    · have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hLpos : 0 < ‖L‖ := (mul_pos (by positivity) hqpos).trans_le hL
      rw [norm_div, div_le_iff₀ hLpos]
      calc
        ‖R‖ ≤ 2 * C * ‖q‖^2 := hR
        _ = ((4 * C / c) * ‖q‖) * ((c / 2) * ‖q‖) := by field_simp <;> ring
        _ ≤ ((4 * C / c) * ‖q‖) * ‖L‖ := mul_le_mul_of_nonneg_left hL (by positivity)
  calc
    _ ≤ ((4 * C / c) * ‖q‖) * ‖Z⁻¹‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
    _ ≤ ((4 * C / c) * (B / N)) * ‖Z⁻¹‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqnear (by positivity)) (norm_nonneg _)
    _ = _ := by dsimp only [N]; ring

end TiltedIsing.Impl.Transfer
