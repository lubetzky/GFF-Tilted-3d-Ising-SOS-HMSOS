-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledCost
public import TiltedIsing.Impl.RG.Elementary

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The ordinary and sourced chart errors pay the carried scalar cost at
the same dyadic rate as the regular scalar comparison. -/
theorem s8Stopped_carriedScalarCost_le_dyadic
    (D : InfraredShellData) (j : ℕ) (N : ℝ)
    {M B Bbulk rate rateBulk integral sourceError bulkError planar actual : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hBbulk : 0 ≤ Bbulk)
    (hRate : 0 ≤ rate) (hRates : rate ≤ rateBulk)
    (hInt : 0 ≤ integral) (hPlanar : 0 ≤ planar) (hActual : 0 ≤ actual) :
    let s := infraredScale D j
    let decay := Real.exp (-rate * Real.sqrt (N * s))
    let growth := (7 / 3 : ℝ) ^ j
    sourceError ≤ growth * (B * decay) →
    bulkError ≤ Bbulk * Real.exp (-rateBulk * Real.sqrt (N * s)) →
    planar ≤ growth * M → actual ≤ planar + sourceError →
    4 * (s ^ 2 * sourceError + integral * bulkError * (s ^ 2 * (actual + planar))) ≤
      (4 * infraredScale D 0 ^ 2 * (B + integral * Bbulk * (2 * M + B))) *
        dyadicSourceTerm (1 / 2) rate (N * D.dStar.val) j := by
  intro s decay growth hSource hBulkError hP hV
  let A := infraredScale D 0 ^ 2
  let w := (2 : ℝ) ^ (-(j : ℝ) / 2)
  have hDecay : 0 ≤ decay := (Real.exp_pos _).le
  have hDecay₁ : decay ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate) (Real.sqrt_nonneg _))
  have hDE : Real.exp (-rateBulk * Real.sqrt (N * s)) ≤ decay :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hRates) (Real.sqrt_nonneg _))
  have hBulk' := hBulkError.trans (mul_le_mul_of_nonneg_left hDE hBbulk)
  have hMass : s ^ 2 * growth ≤ A * w := infraredScale_sq_mul_nativeSourceGrowth_le D j
  have hSource' : s ^ 2 * sourceError ≤ (A * w) * (B * decay) :=
    (mul_le_mul_of_nonneg_left hSource (sq_nonneg s)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMass (mul_nonneg hB hDecay))
  have hG : 0 ≤ growth := by dsimp only [growth]; positivity
  have hBoth : actual + planar ≤ growth * (2 * M + B) := by
    have hErr : sourceError ≤ growth * B :=
      hSource.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hB hDecay₁) hG)
    rw [mul_add, mul_comm (2 : ℝ) M, ← mul_assoc, mul_two]
    linarith only [hP, hV, hErr]
  have hPair : s ^ 2 * (actual + planar) ≤ (A * w) * (2 * M + B) :=
    (mul_le_mul_of_nonneg_left hBoth (sq_nonneg s)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMass (by positivity))
  have hTerm : dyadicSourceTerm (1 / 2) rate (N * D.dStar.val) j = w * decay := by
    have hs : s = D.dStar.val * dyadicScale j := by
      rw [show s = infraredScale D j from rfl, infraredScale, dyadicScale_eq_rpow,
        Real.rpow_neg zero_le_two, Real.rpow_natCast, div_eq_mul_inv]
    rw [dyadicSourceTerm, dyadicWeight_eq_rpow, show -((1 / 2 : ℝ) * (j : ℝ)) =
      -(j : ℝ) / 2 by ring]
    change w * Real.exp (-rate * Real.sqrt (dyadicScale j * (N * D.dStar.val))) = w * decay
    dsimp only [decay]
    rw [hs, show dyadicScale j * (N * D.dStar.val) = N * (D.dStar.val * dyadicScale j) by ring]
  have hOrd : integral * bulkError * (s ^ 2 * (actual + planar)) ≤
      (integral * (Bbulk * decay)) * ((A * w) * (2 * M + B)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hBulk' hInt) hPair
      (mul_nonneg (sq_nonneg s) (add_nonneg hActual hPlanar))
      (mul_nonneg hInt (mul_nonneg hBbulk hDecay))
  rw [hTerm]
  change _ ≤ (4 * A * (B + integral * Bbulk * (2 * M + B))) * (w * decay)
  calc
    _ ≤ 4 * ((A * w) * (B * decay) + (integral * (Bbulk * decay)) * ((A * w) * (2 * M + B))) :=
      mul_le_mul_of_nonneg_left (add_le_add hSource' hOrd) (by norm_num)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3

end
