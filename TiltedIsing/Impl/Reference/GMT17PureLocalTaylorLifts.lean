-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingTransport
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-!
# Short Taylor displacements on the antiperiodic torus

Choosing the shortest displacement for Taylor interpolation requires
retaining the sign of the corresponding period shift. This is the
finite-volume carrier of the spatial moments.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

private theorem periodPhase {L : ℝ} (hL : L ≠ 0) (n z : ℤ × ℤ) :
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L n)
      (L * (z.1 : ℝ), L * (z.2 : ℝ)) : ℂ)) = imageSign z := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have h : Complex.I * (momentumPairing (adaptedMode L n)
      (L * (z.1 : ℝ), L * (z.2 : ℝ)) : ℂ) =
      ((n.1 * z.1 + n.2 * z.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((z.1 + z.2 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    simp only [momentumPairing, adaptedMode]
    push_cast
    field_simp
    <;> ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite, imageSign]

/-- Moving either color of field by a period supplies the same
antiperiodic sign. -/
theorem signedProbePhase_add_period {L : ℝ} (hL : L ≠ 0) (plus : Bool)
    (n z : ℤ × ℤ) (x : ℝ × ℝ) :
    signedProbePhase plus (adaptedMode L n) (x + (L * (z.1 : ℝ), L * (z.2 : ℝ))) =
      imageSign z * signedProbePhase plus (adaptedMode L n) x := by
  let q := adaptedMode L n
  let y : ℝ × ℝ := (L * (z.1 : ℝ), L * (z.2 : ℝ))
  have h₁ : signedProbePhase true q (x + y) = signedProbePhase true q x * signedProbePhase true q y := by
    simp only [signedProbePhase, ite_true, ← Complex.exp_add, momentumPairing,
      Prod.fst_add, Prod.snd_add, Complex.ofReal_add, Complex.ofReal_mul]
    congr 1
    ring
  have h₂ (v : ℝ × ℝ) : signedProbePhase false q v = (signedProbePhase true q v)⁻¹ := by
    simp only [signedProbePhase, ite_true, Bool.false_eq_true, ite_false, ← Complex.exp_neg,
      momentumPairing, Prod.fst_neg, Prod.snd_neg, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg]
    congr 1
    ring
  have hy : signedProbePhase true q y = imageSign z := periodPhase hL n z
  have hz : (imageSign z)⁻¹ = imageSign z := by
    unfold imageSign
    split_ifs <;> simp
  change signedProbePhase plus q (x + y) = _
  cases plus
  · rw [h₂, h₁, hy, mul_inv_rev, hz, ← h₂]
  · rw [h₁, hy, mul_comm]

/-- A nearest antiperiodic lift realizes the circle distance. -/
theorem circDist_eq_abs_sub_round {L : ℝ} (hL : 0 < L) (x : ℝ) :
    circDist L x = |x - L * (round (x / L) : ℝ)| := by
  apply le_antisymm (circDist_le L x _)
  unfold circDist
  apply le_ciInf
  intro n
  have h (a : ℤ) : |x - L * (a : ℝ)| = L * |x / L - (a : ℝ)| := by
    rw [show x - L * (a : ℝ) = L * (x / L - (a : ℝ)) by field_simp,
      abs_mul, abs_of_pos hL]
  rw [h, h]
  exact mul_le_mul_of_nonneg_left (round_le (x / L) n) hL.le

end TiltedIsing.Impl.Reference.GMT20Parameters
