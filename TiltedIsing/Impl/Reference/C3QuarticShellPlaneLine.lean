-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumLine
import all TiltedIsing.Impl.Reference.GMT17NativePlaneImageTail
import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimate
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # The plane comparison for the outgoing line of the ordinary restart -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- A position line carries the exact antiperiodic character for every
signed period displacement of either of its incident slots. -/
theorem packet7C3WardVacuumPosition_add_image
    (P : GMT20Parameters) (c L : ℝ) (hL : 0 < L) (j : ℕ) (z : ℂ) (w : ℤˣ)
    (x : ℝ × ℝ) (a : ℤ × ℤ) :
    packet7C3WardVacuumPosition P c L j z w (x + referenceUV_imageDisplacement L a) =
      referenceDensityTorusImageSign a * packet7C3WardVacuumPosition P c L j z w x := by
  have hPhase (k : ℤ × ℤ) (y : ℝ × ℝ) :
      Complex.I * (momentumPairing (adaptedMode L k) y : ℂ) =
        referenceDensityTorusRawFourierPhase L k (-y) := by
    have hMode : referenceDensityShellMomentum L k = adaptedMode L k := rfl
    simp only [referenceDensityTorusRawFourierPhase, hMode, momentumPairing,
      Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  have hNeg : -(x + referenceUV_imageDisplacement L a) =
      -x + (L * (((-a).1 : ℤ) : ℝ), L * (((-a).2 : ℤ) : ℝ)) := by
    simp only [referenceUV_imageDisplacement, neg_add, Prod.neg_mk, Prod.fst_neg,
      Prod.snd_neg, Int.cast_neg, mul_neg]
  unfold packet7C3WardVacuumPosition
  simp_rw [hPhase, hNeg, referenceTorus_rawPhase_add_image L hL,
    referenceDensityTorusImageSign_neg]
  simp only [mul_left_comm (packet7C3WardVacuumMultiplier P c j z w _),
    ← Finset.mul_sum]
  ring

/-- At each fixed depth the signed outgoing line tends to its plane
counterpart on centered separations. The comparison holds to every
polynomial order and uniformly on the whole closed kinetic-ratio disc. -/
theorem packet7C3WardVacuumPosition_sub_plane_le
    (G : AdaptedInfraredCutoffData) (c : ℝ) (hc : 0 < c) (j d : ℕ) :
    let P := packet7C3Parameters G
    ∃ C ≥ 0, ∀ (L : ℝ), 2 ≤ L → ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
      ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖x‖ ≤ L/2 →
        ‖packet7C3WardVacuumPosition P c L j z w x -
          shellInverseFourierInterpolation (packet7C3WardVacuumMultiplier P c j z w) x‖ ≤
            C / (1+L/2)^d := by
  intro P
  let s := c / (2 * (2 : ℝ)^j)
  have hs : 0 < s := by dsimp only [s]; positivity
  obtain ⟨D,a,hD,ha,H⟩ := packet7C3WardVacuumMultiplier_inverse_fourier_decay
  let b := a * Real.sqrt s
  have hb : 0 < b := mul_pos ha (Real.sqrt_pos.2 hs)
  obtain ⟨K,hK,hPoly⟩ := renormalizedSpatialWeight_le_stretched b hb (d+4)
  let M := D * s / P.sqrtDisc
  have hM : 0 ≤ M := by dsimp only [M]; exact div_nonneg (mul_nonneg hD.le hs.le) P.sqrtDisc_pos.le
  have hDecay (z : ℂ) (hz : ‖z‖ ≤ 1/2) (w : ℤˣ) (y : ℝ × ℝ) :
      ‖shellInverseFourierInterpolation (packet7C3WardVacuumMultiplier P c j z w) y‖ *
        (1 + ‖y‖)^(d+4) ≤ M*K := by
    have he : Real.exp (-a * Real.sqrt (s * momentumNorm y)) ≤
        Real.exp (-(b * Real.sqrt ‖y‖)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ = -(b * Real.sqrt (momentumNorm y)) := by
          rw [Real.sqrt_mul hs.le]
          dsimp only [b]
          ring
        _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (momentumProductNorm_le y)) (mul_nonneg ha.le (Real.sqrt_nonneg s)))
    have h := H G c hc j z hz w y
    dsimp only at h
    calc
      _ ≤ (M * Real.exp (-(b * Real.sqrt ‖y‖))) * (K * Real.exp (b * Real.sqrt ‖y‖)) :=
        mul_le_mul ((show _ ≤ M * _ from h).trans (mul_le_mul_of_nonneg_left he hM))
          (hPoly ‖y‖ (norm_nonneg y)) (by positivity) (by positivity)
      _ = M*K := by
        rw [Real.exp_neg, show M * (Real.exp (b * Real.sqrt ‖y‖))⁻¹ *
          (K * Real.exp (b * Real.sqrt ‖y‖)) =
          M*K * ((Real.exp (b * Real.sqrt ‖y‖))⁻¹ * Real.exp (b * Real.sqrt ‖y‖)) by ring,
          inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  refine ⟨M*K * (∑' k : ℤ, latticeWeight (k : ℝ))^2,
    mul_nonneg (mul_nonneg hM hK.le) (sq_nonneg _), ?_⟩
  intro L hL z hz w x hx
  have hLp : 0 < L := zero_lt_two.trans_le hL
  have hx₁ := (norm_fst_le x).trans hx
  have hx₂ := (norm_snd_le x).trans hx
  rw [packet7C3WardVacuumPosition_eq_image G c hc L hLp j z hz w x]
  exact GMT17Native.image_series_sub_le (mul_nonneg hM hK.le) hL d (hDecay z hz w) x
    (by simpa only [Real.norm_eq_abs] using hx₁) (by simpa only [Real.norm_eq_abs] using hx₂)

end TiltedIsing.Impl.Reference
