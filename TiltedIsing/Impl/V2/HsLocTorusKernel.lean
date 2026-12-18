-- Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
-- Modifications copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.
-- Released under Apache 2.0 license as described in the file LICENSE of the source repository.
-- Ported from https://github.com/amelieloher/hoermander-rothschild-stein @ f589d78,
-- Hormander/B/WeightEstimates.lean (Apache-2.0).
-- Adapted to the pinned Mathlib and modified for this formalization.
module

import all TiltedIsing.Impl.V2.LocalFieldFourier
import all TiltedIsing.Impl.V2.HsLocTorusFourier
import TiltedIsing.Impl.Height.HeightTestSummable
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace TiltedIsing.V2

noncomputable section

/-- The squared-bracket comparison in `Hormander.B.peetreWeight`, for positive powers. -/
private theorem bracketSq_le_mul (x y : Plane) :
    1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖x - y‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
  have hnorm : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hnorm_sq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsum_sq : (‖x - y‖ + ‖y‖) ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x - y‖ - ‖y‖)]
  nlinarith [mul_nonneg (sq_nonneg (‖x - y‖)) (sq_nonneg (‖y‖))]

private def synthesisWeight (s : ℝ) (ξ : Plane) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (-s / 2)

private def synthesisKernel (s : ℝ) (j : ℕ) (θ : 𝓢(Plane, ℂ)) (ξ : Plane) (m : ℤ × ℤ) : ℂ :=
  (((period j ^ 2)⁻¹ * synthesisWeight s ξ * (modeWeight s m)⁻¹ : ℝ) : ℂ) *
    (𝓕 θ) (ξ - windowFrequency (period j) m)

private def synthesisEnvelope (z : Plane) : ℝ := ((1 + ‖z‖) ^ 4)⁻¹

private theorem windowFrequency_norm_sq {L : ℝ} (hL : 0 < L) (m : ℤ × ℤ) :
    L ^ 2 * ‖windowFrequency L m‖ ^ 2 = (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := by
  unfold windowFrequency
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  field_simp

private theorem norm_synthesisKernel_le (s : ℝ) (hs : 0 < s) (j : ℕ) (θ : 𝓢(Plane, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ m, ‖synthesisKernel s j θ ξ m‖ ≤
      C * synthesisEnvelope (ξ - windowFrequency (period j) m) := by
  let L := period j
  have hL := period_pos j
  have hL1 : 1 ≤ L := by
    dsimp [L, period]
    have : 0 ≤ (j : ℝ) := by positivity
    linarith
  let A : ℝ := (2 * L ^ 2) ^ (s / 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (s + 4)
  let B : ℝ := 2 ^ n * ((Finset.Iic (n, 0)).sup
    (fun i : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ i.1 i.2)) (𝓕 θ)
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨(L ^ 2)⁻¹ * A * (B + 1), by positivity, fun ξ m ↦ ?_⟩
  let p := windowFrequency L m
  let t := ξ - p
  let u : ℝ := 1 + ‖t‖
  have hu : 1 ≤ u := by norm_num [u, norm_nonneg]
  have hscale : 1 + (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 ≤ L ^ 2 * (1 + ‖p‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hL1 2
    rw [one_pow] at hsq
    nlinarith [windowFrequency_norm_sq hL m]
  have hbase : (1 + (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / (1 + ‖ξ‖ ^ 2) ≤
      2 * L ^ 2 * u ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hpeetre := bracketSq_le_mul p ξ
    rw [norm_sub_rev] at hpeetre
    have hdecay : 1 + ‖t‖ ^ 2 ≤ u ^ 2 := by dsimp [u]; nlinarith [norm_nonneg t]
    calc
      _ ≤ L ^ 2 * (1 + ‖p‖ ^ 2) := hscale
      _ ≤ L ^ 2 * (2 * (1 + ‖t‖ ^ 2) * (1 + ‖ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hpeetre (sq_nonneg _)
      _ ≤ L ^ 2 * (2 * u ^ 2 * (1 + ‖ξ‖ ^ 2)) := by gcongr
      _ = _ := by ring
  have hratio : synthesisWeight s ξ * (modeWeight s m)⁻¹ ≤ A * u ^ s := by
    unfold synthesisWeight modeWeight A
    calc
      _ = ((1 + (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) / (1 + ‖ξ‖ ^ 2)) ^ (s / 2) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          show -s / 2 = -(s / 2) by ring, Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity), inv_inv, mul_comm]
        exact (div_eq_mul_inv _ _).symm
      _ ≤ (2 * L ^ 2 * u ^ 2) ^ (s / 2) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast u 2,
          ← Real.rpow_mul (by positivity)]
        rw [show ((2 : ℕ) : ℝ) * (s / 2) = s by push_cast; ring]
  have hθ : u ^ n * ‖(𝓕 θ) t‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) le_rfl le_rfl (𝓕 θ) t)
  have hθ' : u ^ s * ‖(𝓕 θ) t‖ ≤ (B + 1) * (u ^ 4)⁻¹ := by
    have hp : u ^ (s + 4) ≤ u ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hu hn.le
    have hm := (mul_le_mul_of_nonneg_right hp (norm_nonneg ((𝓕 θ) t))).trans
      (show u ^ (n : ℝ) * ‖(𝓕 θ) t‖ ≤ B + 1 by rw [Real.rpow_natCast]; linarith)
    rw [Real.rpow_add (by positivity), show u ^ (4 : ℝ) = u ^ (4 : ℕ) from
      Real.rpow_natCast u 4] at hm
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith only [hm]
  unfold synthesisKernel synthesisEnvelope
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    unfold synthesisWeight modeWeight
    positivity)]
  change (L ^ 2)⁻¹ * synthesisWeight s ξ * (modeWeight s m)⁻¹ * ‖(𝓕 θ) t‖ ≤ _
  calc
    _ = (L ^ 2)⁻¹ * (synthesisWeight s ξ * (modeWeight s m)⁻¹) * ‖(𝓕 θ) t‖ := by ring
    _ ≤ (L ^ 2)⁻¹ * (A * u ^ s) * ‖(𝓕 θ) t‖ := by gcongr
    _ = ((L ^ 2)⁻¹ * A) * (u ^ s * ‖(𝓕 θ) t‖) := by ring
    _ ≤ ((L ^ 2)⁻¹ * A) * ((B + 1) * (u ^ 4)⁻¹) := by gcongr
    _ = _ := by ring

private theorem synthesisEnvelope_row (j : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ (t : Finset (ℤ × ℤ)),
      ∑ m ∈ t, synthesisEnvelope (ξ - windowFrequency (period j) m) ≤ R := by
  let L := period j
  have hL : 0 < L := period_pos j
  let q : ℤ → ℝ := fun n ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹
  let Q : (ℤ × ℤ) → ℝ := fun m ↦ q m.1 * q m.2
  have hq : Summable q := TiltedIsing.Impl.Height.summable_inv_one_add_abs_sq
  have hq0 (n : ℤ) : 0 ≤ q n := by dsimp [q]; positivity
  have hQ : Summable Q := hq.mul_of_nonneg hq hq0 hq0
  have hQ0 (m : ℤ × ℤ) : 0 ≤ Q m := mul_nonneg (hq0 _) (hq0 _)
  refine ⟨(L + 2) ^ 4 * ∑' m, Q m, mul_nonneg (by positivity) (tsum_nonneg hQ0), ?_⟩
  intro ξ t
  let shift : ℤ × ℤ := (⌊L * ξ 0⌋, ⌊L * ξ 1⌋)
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight shift
  have hcoord (m : ℤ × ℤ) (n : ℤ) (i : Fin 2)
      (hi : windowFrequency L m i = -L⁻¹ * (n : ℝ)) :
      1 + |((n + ⌊L * ξ i⌋ : ℤ) : ℝ)| ≤
        (L + 2) * (1 + ‖ξ - windowFrequency L m‖) := by
    let z := ξ - windowFrequency L m
    have hfloor : |L * ξ i - (⌊L * ξ i⌋ : ℤ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (L * ξ i)]
    have hz : ((n + ⌊L * ξ i⌋ : ℤ) : ℝ) = L * z i - (L * ξ i - (⌊L * ξ i⌋ : ℤ)) := by
      have hz' : L * z i = L * ξ i + (n : ℝ) := by
        dsimp [z]
        rw [hi]
        field_simp
        ring
      rw [hz', Int.cast_add]
      ring
    have hnorm : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
    rw [hz]
    calc
      _ ≤ 1 + (|L * z i| + |L * ξ i - (⌊L * ξ i⌋ : ℤ)|) := by
        gcongr
        exact abs_sub _ _
      _ ≤ 1 + (L * ‖z‖ + 1) := by rw [abs_mul, abs_of_pos hL]; gcongr
      _ ≤ _ := by nlinarith [norm_nonneg z, mul_nonneg hL.le (norm_nonneg z)]
  have hcompare (m : ℤ × ℤ) :
      synthesisEnvelope (ξ - windowFrequency L m) ≤ (L + 2) ^ 4 * Q (e m) := by
    have h0 := hcoord m m.1 0 (by simp [windowFrequency, smul_eq_mul])
    have h1 := hcoord m m.2 1 (by simp [windowFrequency, smul_eq_mul])
    let w := 1 + ‖ξ - windowFrequency L m‖
    have hh : (1 + |((m.1 + shift.1 : ℤ) : ℝ)|) ^ 2 *
        (1 + |((m.2 + shift.2 : ℤ) : ℝ)|) ^ 2 ≤ (L + 2) ^ 4 * w ^ 4 := by
      calc
        _ ≤ ((L + 2) * w) ^ 2 * ((L + 2) * w) ^ 2 := by gcongr
        _ = _ := by ring
    change (w ^ 4)⁻¹ ≤ (L + 2) ^ 4 * (_ * _)
    rw [← mul_inv_rev, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    apply (inv_mul_le_iff₀ (by positivity : 0 < w ^ 4)).mpr
    change (1 + |((m.2 + shift.2 : ℤ) : ℝ)|) ^ 2 *
      (1 + |((m.1 + shift.1 : ℤ) : ℝ)|) ^ 2 ≤ w ^ 4 * (L + 2) ^ 4
    rw [mul_comm (w ^ 4), mul_comm ((1 + |((m.2 + shift.2 : ℤ) : ℝ)|) ^ 2)]
    exact hh
  calc
    _ ≤ ∑ m ∈ t, (L + 2) ^ 4 * Q (e m) := Finset.sum_le_sum fun m _ ↦ hcompare m
    _ = (L + 2) ^ 4 * ∑ m ∈ t, Q (e m) := (Finset.mul_sum ..).symm
    _ ≤ (L + 2) ^ 4 * ∑' m, Q (e m) :=
      mul_le_mul_of_nonneg_left ((e.summable_iff.mpr hQ).sum_le_tsum _ fun m _ ↦ hQ0 _) (by positivity)
    _ = _ := by rw [e.tsum_eq Q]

private theorem synthesisKernel_row_col (s : ℝ) (hs : 0 < s) (j : ℕ) (θ : 𝓢(Plane, ℂ)) :
    ∃ R D : ℝ, 0 ≤ R ∧ 0 ≤ D ∧
      (∀ ξ (t : Finset (ℤ × ℤ)), ∑ m ∈ t, ‖synthesisKernel s j θ ξ m‖ ≤ R) ∧
      (∀ m, (∫⁻ ξ, ENNReal.ofReal ‖synthesisKernel s j θ ξ m‖) ≤ ENNReal.ofReal D) := by
  obtain ⟨C, hC, hbound⟩ := norm_synthesisKernel_le s hs j θ
  obtain ⟨R, hR, hrow⟩ := synthesisEnvelope_row j
  have hEnv0 (z : Plane) : 0 ≤ synthesisEnvelope z := by unfold synthesisEnvelope; positivity
  have hEnv : Integrable synthesisEnvelope := by
    convert (integrable_one_add_norm (E := Plane) (μ := volume) (r := 4) (by norm_num)) using 1
    ext z
    unfold synthesisEnvelope
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖z‖), show (4 : ℝ) = (4 : ℕ) by norm_num,
      Real.rpow_natCast]
  refine ⟨C * R, C * ∫ ξ, synthesisEnvelope ξ, mul_nonneg hC.le hR,
    mul_nonneg hC.le (integral_nonneg hEnv0), ?_, ?_⟩
  · intro ξ t
    calc
      _ ≤ ∑ m ∈ t, C * synthesisEnvelope (ξ - windowFrequency (period j) m) :=
        Finset.sum_le_sum fun m _ ↦ hbound ξ m
      _ = C * ∑ m ∈ t, synthesisEnvelope (ξ - windowFrequency (period j) m) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow ξ t) hC.le
  · intro m
    let p := windowFrequency (period j) m
    refine (lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal (hbound ξ m)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hEnv.comp_sub_right p).const_mul C)
      (.of_forall fun ξ ↦ mul_nonneg hC.le (hEnv0 _)),
      integral_const_mul, integral_sub_right_eq_self]

end

end TiltedIsing.V2
