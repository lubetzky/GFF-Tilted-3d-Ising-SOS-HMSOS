-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import Mathlib.Tactic

/-! # Common UV and winding constants at the first-step scale -/

public section

namespace TiltedIsing.Impl.RG

/-- Choose the activity exponent, incoming spatial rate and incoming amplitude after
the compact UV and trim constants. The activity bound already obtained at the
first step is preserved when its exponent is decreased. The common outer
scale is `MP₀.s₀`, so the constants in the comparison precede the choice of
chart and member (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgSampledPhysicalConstants_of_producerRates
    (MP₀ : CoefficientRgMatchedFlowParameters)
    {H cstar trimRate a cB BB bB Cuv cUV Buv bUV η : ℝ}
    (hH : 0 < H) (hcstar : 0 < cstar) (htrim : 0 < trimRate)
    (ha : 0 < a) (hcB : 0 < cB) (hBB : 0 ≤ BB) (hbB : 0 < bB)
    (hCuv : 0 ≤ Cuv) (hcUV : 0 < cUV) (hBuv : 0 ≤ Buv) (hbUV : 0 < bUV)
    (hη : 0 < η) :
    ∃ (cd : ℝ) (hcd : 0 < cd) (uvRate B : ℝ),
      let MP := { MP₀ with cd := cd, cd_pos := hcd }
      let s := MP.s₀.val
      let aExceptional := 2 * η * min cstar (18 * H)⁻¹
      0 < uvRate ∧ 0 < B ∧
      MP.cd < trimRate ∧
      MP.cd ≤ min bB (min cUV bUV) ∧
      uvRate ≤ min (min cB a / Real.sqrt (6 * H * s)) (aExceptional / Real.sqrt s) ∧
      (s ^ 2)⁻¹ * (BB + Cuv + Buv) ≤ B * MP.Cd ∧
      ∀ β : ℝ, 0 ≤ β →
        coefficientRgMovingScale MP₀.Cd MP₀.cd β ≤ coefficientRgMovingScale MP.Cd MP.cd β := by
  let s := MP₀.s₀.val
  have hs : 0 < s := MP₀.s₀.property
  let aExceptional := 2 * η * min cstar (18 * H)⁻¹
  have hExceptional : 0 < aExceptional :=
    mul_pos (by positivity) (lt_min hcstar (by positivity))
  let cap := min MP₀.cd (min trimRate (min bB (min cUV bUV)))
  have hcap : 0 < cap := lt_min MP₀.cd_pos (lt_min htrim (lt_min hbB (lt_min hcUV hbUV)))
  let uvRate := min (min cB a / Real.sqrt (6 * H * s)) (aExceptional / Real.sqrt s)
  have huv : 0 < uvRate := lt_min
    (div_pos (lt_min hcB ha) (Real.sqrt_pos.2 (by positivity)))
    (div_pos hExceptional (Real.sqrt_pos.2 hs))
  let B := ((s ^ 2)⁻¹ * (BB + Cuv + Buv) + 1) / MP₀.Cd
  have hB : 0 < B := div_pos (by positivity) MP₀.Cd_pos
  refine ⟨cap / 2, half_pos hcap, uvRate, B, huv, hB, ?_, ?_, le_rfl, ?_, ?_⟩
  · exact (half_lt_self hcap).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · exact (half_le_self hcap.le).trans ((min_le_right _ _).trans (min_le_right _ _))
  · change (s ^ 2)⁻¹ * (BB + Cuv + Buv) ≤ B * MP₀.Cd
    dsimp only [B]
    rw [div_mul_cancel₀ _ MP₀.Cd_pos.ne']
    exact le_add_of_nonneg_right zero_le_one
  · intro β hβ
    have hcd : cap / 2 ≤ MP₀.cd := (half_le_self hcap.le).trans (min_le_left _ _)
    unfold coefficientRgMovingScale
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hcd) (Real.rpow_nonneg hβ _))) MP₀.Cd_pos.le

end TiltedIsing.Impl.RG
