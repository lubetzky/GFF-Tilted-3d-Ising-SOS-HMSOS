-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelForm
import Mathlib.Tactic

/-!
# Summability consequences of the jet norm

(C4); eq. (5.13) [`eq:infrared-endpoint-norm`]. These results discharge
the pinned absolute-convergence premises of the form from the norm,
without adding an envelope certificate to the history.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Finite dimensionless norm controls every degree, since its
dimensional coefficient is strictly positive. -/
theorem JetKernel.FiniteAt.degreeNorm_lt_top {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (h : K.FiniteAt κ ρ s)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ) : K.degreeNorm κ s n < ⊤ := by
  have ht : ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      K.degreeNorm κ s n < ⊤ :=
    lt_of_le_of_lt (by
      unfold JetKernel.normAt
      exact ENNReal.le_tsum (f := fun j : ℕ =>
        ENNReal.ofReal (ρ ^ (j + 2) * s ^ ((j + 2 : ℝ) / 2 - 2)) *
          K.degreeNorm κ s j) n) h
  exact ENNReal.lt_top_of_mul_ne_top_right ht.ne (by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (mul_pos (pow_pos hρ _) (Real.rpow_pos_of_pos hs _)))

/-- Every individual derivative/field sector has finite weighted mass. -/
theorem JetKernel.FiniteAt.sectorNorm_lt_top {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (h : K.FiniteAt κ ρ s)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    K.sectorNorm κ s (n + 1) a < ⊤ := by
  have hd := h.degreeNorm_lt_top hρ hs n
  have hsum : (∑' b : Fin (n + 2) → JetLeg, K.sectorNorm κ s (n + 1) b) < ⊤ := by
    apply ENNReal.lt_top_of_mul_ne_top_right hd.ne
    exact ENNReal.inv_ne_zero.mpr (by simp)
  exact lt_of_le_of_lt (ENNReal.le_tsum a) hsum

/-- The actual weighted position series is summable in ℝ, as a
consequence of the extended nonnegative norm bound. -/
theorem JetKernel.FiniteAt.weighted_summable {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (h : K.FiniteAt κ ρ s)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun z : RGAnchoredPositionTuple (n + 1) =>
      ‖K.value (n + 2) a z.val‖ *
        (s ^ jetWordOrder a * jetPositionWeight κ s z.val)) := by
  have ht := h.sectorNorm_lt_top hρ hs n a
  rw [K.sectorNorm_eq_at κ s (n + 1) a 0] at ht
  have hh := ENNReal.summable_toReal ht.ne
  have hp (z : RGAnchoredPositionTuple (n + 1)) : 0 ≤
      ‖K.value (n + 2) a z.val‖ *
        (s ^ jetWordOrder a * jetPositionWeight κ s z.val) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le)
  simp only [add_zero] at hh
  simpa only [ENNReal.toReal_ofReal (hp _)] using hh

/-- In particular the unweighted pinned kernel series converges, which
is the input required by the full unpinned form pairing. -/
theorem JetKernel.FiniteAt.pinned_summable {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (h : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖K.value (n + 2) a z.val‖) := by
  have hw := h.weighted_summable hρ hs n a
  have hb : Summable (fun z : RGAnchoredPositionTuple (n + 1) =>
      ‖K.value (n + 2) a z.val‖ * s ^ jetWordOrder a) := by
    apply hw.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs.le _))
    intro z
    have he : 1 ≤ jetPositionWeight κ s z.val := by
      apply Real.one_le_exp
      exact mul_nonneg hκ (Real.sqrt_nonneg _)
    calc
      _ ≤ (‖K.value (n + 2) a z.val‖ * s ^ jetWordOrder a) *
          jetPositionWeight κ s z.val := le_mul_of_one_le_right
            (mul_nonneg (norm_nonneg _) (pow_nonneg hs.le _)) he
      _ = _ := by ring
  have hh := hb.mul_right (s ^ jetWordOrder a)⁻¹
  simpa only [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), mul_one] using hh

end TiltedIsing.Impl.RG
