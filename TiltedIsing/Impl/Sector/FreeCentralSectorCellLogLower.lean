-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGridCounting

import TiltedIsing.Impl.Transfer.FreeWeightUniformRemainder
import Mathlib.MeasureTheory.Integral.Prod

/-! # Uniform lower bound on the average logarithm in a cell near a node -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped Classical

noncomputable section

private abbrev intervalMeasure : Measure ℝ :=
  volume.restrict (Ioc (-Real.pi) Real.pi)

private theorem intervalMeasure_real_univ : intervalMeasure.real univ = 2 * Real.pi := by
  simp [Measure.real, Real.volume_Ioc, show Real.pi - -Real.pi = 2 * Real.pi by ring,
    Real.pi_pos.le]

/-- Logs of uniformly bounded translations of the first angular coordinate
have a common lower bound on the fixed offset square. -/
private theorem translatedLog_square_lower (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, |d| ≤ A →
      Integrable (fun u : ℝ × ℝ => Real.log (u.1 + d)) (intervalMeasure.prod intervalMeasure) ∧
      -(2 * Real.pi) * C ≤
        ∫ u, Real.log (u.1 + d) ∂(intervalMeasure.prod intervalMeasure) := by
  let L := Real.pi + A
  let C := ∫ x in Ioc (-L) L, |Real.log x|
  have hi : IntegrableOn (fun x => |Real.log x|) (Ioc (-L) L) :=
    intervalIntegral.intervalIntegrable_log'.1.abs
  refine ⟨C, integral_nonneg fun _ => abs_nonneg _, ?_⟩
  intro d hd
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hπd : -Real.pi + d ≤ Real.pi + d := add_le_add hπ le_rfl
  have hint : Integrable (fun x => Real.log (x + d)) intervalMeasure :=
    ((IntervalIntegrable.comp_add_right_iff (f := Real.log)).mpr intervalIntegral.intervalIntegrable_log').1
  have : IsFiniteMeasure intervalMeasure := by
    refine ⟨?_⟩
    simp [Real.volume_Ioc]
  refine ⟨hint.comp_fst _, ?_⟩
  have hsub : Ioc (-Real.pi + d) (Real.pi + d) ⊆ Ioc (-L) L := by
    obtain ⟨hl, hh⟩ := abs_le.mp hd
    intro x hx
    exact ⟨by dsimp [L]; linarith [hx.1],
      by dsimp [L]; linarith [hx.2]⟩
  have hbound : -C ≤ ∫ x, Real.log (x + d) ∂intervalMeasure := by
    change -C ≤ ∫ x in Ioc (-Real.pi) Real.pi, Real.log (x + d)
    rw [← intervalIntegral.integral_of_le hπ, intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le hπd]
    have hnorm :=
      norm_integral_le_integral_norm
        (μ := volume.restrict (Ioc (-Real.pi + d) (Real.pi + d))) (f := Real.log)
    have hmono := setIntegral_mono_set hi
      (Filter.Eventually.of_forall fun x => abs_nonneg (Real.log x)) (Filter.Eventually.of_forall hsub)
    have h := hnorm.trans (by simpa only [Real.norm_eq_abs] using hmono)
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using h)).1
  have hp := integral_prod_mul (μ := intervalMeasure) (ν := intervalMeasure)
    (fun x => Real.log (x + d)) (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul, intervalMeasure_real_univ] at hp
  rw [hp]
  simpa only [neg_mul, mul_neg, mul_comm] using mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ 2 * Real.pi)

private theorem freeSectorPeriodCoordinates_shift (T : RGTorusShape) (u : ℝ × ℝ) :
    freeSectorPeriodCoordinates T (freeSectorReciprocalShift T u) = u := by
  let B := T.basis
  apply Prod.ext
  · change (B.a : ℝ) * (B.i₁₁ * u.1 + B.i₂₁ * u.2) -
      (B.c : ℝ) * -(B.i₁₂ * u.1 + B.i₂₂ * u.2) = u.1
    linear_combination u.1 * B.right₁₁ + u.2 * B.right₂₁
  · change (B.b : ℝ) * (B.i₁₁ * u.1 + B.i₂₁ * u.2) -
      (B.d : ℝ) * -(B.i₁₂ * u.1 + B.i₂₂ * u.2) = u.2
    linear_combination u.1 * B.right₁₂ + u.2 * B.right₂₂

private theorem freeSectorMomentumPoint_add (k v : ℝ × ℝ) :
    freeSectorMomentumPoint (k + v) = freeSectorMomentumPoint k * freeSectorMomentumPoint v :=
  Prod.ext (Circle.exp_add _ _) (Circle.exp_add _ _)

private theorem freeSector_log_near_bound {c n d R : ℝ} (hc : 0 < c) (hn : 0 < n)
    (h : c * |d| / n ≤ R) (hd : d ≠ 0) :
    Real.log c - Real.log n + Real.log d ≤ Real.log R := by
  have ha := abs_pos.mpr hd
  calc
    _ = Real.log (c * |d| / n) := by
      rw [Real.log_div (mul_pos hc ha).ne' hn.ne', Real.log_mul hc.ne' ha.ne', Real.log_abs]
      ring
    _ ≤ _ := Real.log_le_log (by positivity) h

/-- Statement — the integral bound on near cells in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`].
The same constant works for both nodes and every center at the specified
inverse-scale distance. The pulled-back linear lower bound suffices in one
coordinate, since the one-dimensional logarithm is locally integrable. -/
theorem freeSectorCellLogMean_lower_near (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) →
      rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ (θ : Circle × Circle)
      (z : Circle × Circle), z ∈ freeSectorNearGrid T ρ θ H → -Real.log (T.scale : ℝ) - C ≤ freeSectorCellLogMean T ρ z := by
  let G := max 1 H
  let r := 4 * G * Real.pi
  have hG : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨b, c, hb, hc, hlower⟩ := Transfer.freeDispersion_uniform_local_lower K hK
  obtain ⟨C, hC, hlog⟩ := translatedLog_square_lower (2 * G * r)
  let a := c / (2 * G)
  have ha : 0 < a := by dsimp [a]; positivity
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt 2 * (r + 2 * G * Real.pi) / b)
  refine ⟨|Real.log a| + C / P, by positivity, N₀, ?_⟩
  intro T hN hshape ρ hρ θ z hz
  let n : ℝ := T.scale
  have hn : 0 < n := by
    change 0 < (T.scale : ℝ)
    exact_mod_cast T.scale.pos
  obtain ⟨hzG, positive, k, hk, hkd⟩ := Finset.mem_filter.mp hz
  let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
  let d := (freeSectorPeriodCoordinates T (k - p)).1
  change ‖k - p‖ ≤ r / n at hkd
  have hd : |d| ≤ 2 * G * r := by
    calc
      _ ≤ ‖freeSectorPeriodCoordinates T (k - p)‖ := norm_fst_le _
      _ ≤ 2 * G * n * ‖k - p‖ := freeSectorPeriodCoordinates_norm_le T H hshape _
      _ ≤ 2 * G * n * (r / n) := mul_le_mul_of_nonneg_left hkd (by positivity)
      _ = _ := by field_simp
  obtain ⟨hlogint, hlogintegral⟩ := hlog d hd
  let f := fun u : ℝ × ℝ => freeSectorLogSymbol ρ (freeSectorReciprocalCellPoint T z u)
  have hf : Integrable f (intervalMeasure.prod intervalMeasure) := by
    rw [Measure.prod_restrict]
    exact freeSectorLogSymbol_cell_integrable T hzG
  have hp : ∀ᵐ u ∂intervalMeasure.prod intervalMeasure, u.1 + d ≠ 0 := by
    have hs : MeasurableSet {u : ℝ × ℝ | u.1 + d ≠ 0} :=
      ((measurable_fst.add_const d) (measurableSet_singleton 0)).compl
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (-d))] with x hx
    exact Filter.Eventually.of_forall fun _ h => hx (by linarith)
  have hsq : ∀ᵐ u ∂intervalMeasure.prod intervalMeasure, u ∈ freeSectorPrincipalSquare := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hle : ∀ᵐ u ∂intervalMeasure.prod intervalMeasure,
      Real.log a - Real.log n + Real.log (u.1 + d) ≤ f u := by
    filter_upwards [hp, hsq] with u hu hmem
    let v := freeSectorReciprocalShift T u
    let q := k - p + v
    have hv : ‖v‖ ≤ 2 * G * Real.pi / n :=
      (freeSectorReciprocalShift_norm_of_mem T H hshape hmem).trans
        (div_le_div_of_nonneg_right
          (by gcongr; exact le_max_right 1 H) hn.le)
    have hq : momentumNorm q < b := by
      have hn' : (N₀ : ℝ) ≤ n := by
        change (N₀ : ℝ) ≤ (T.scale : ℝ)
        exact_mod_cast hN
      have hsmall : Real.sqrt 2 * (r + 2 * G * Real.pi) / n < b := by
        apply (div_lt_iff₀ hn).mpr
        simpa only [mul_comm n b] using (div_lt_iff₀ hb).mp (hN₀.trans_le hn')
      calc
        _ ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm _
        _ ≤ Real.sqrt 2 * (r / n + 2 * G * Real.pi / n) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hkd hv)) (Real.sqrt_nonneg _)
        _ < _ := by rwa [← add_div, ← mul_div_assoc]
    have hsym : c * momentumNorm q ≤ ‖freeDispersion (freeWeights ρ) (p + q)‖ := by
      cases positive
      · have hneg : momentumNorm (-q) = momentumNorm q := by simp [momentumNorm]
        have hh := hlower ρ hρ (-q) (hneg ▸ hq)
        have he : freeFermiMomentum ρ + -q = -(p + q) := by simp [p]; abel
        rw [hneg, he, Transfer.freeDispersion_neg] at hh
        simpa using hh
      · exact hlower ρ hρ q hq
    have hzq : freeSectorReciprocalCellPoint T z u = freeSectorMomentumPoint (p + q) := by
      rw [freeSectorReciprocalCellPoint, ← hk, ← freeSectorMomentumPoint_add]
      congr 1
      dsimp [q, v]
      abel
    have hcoord : (freeSectorPeriodCoordinates T q).1 = u.1 + d := by
      simp [q, v, d, freeSectorPeriodCoordinates_shift, add_comm]
    have hqcoord : |u.1 + d| ≤ 2 * G * n * momentumNorm q := by
      rw [← hcoord]
      exact (norm_fst_le (freeSectorPeriodCoordinates T q)).trans
        ((freeSectorPeriodCoordinates_norm_le T H hshape q).trans
          (mul_le_mul_of_nonneg_left (momentumProductNorm_le q) (by positivity)))
    have hnorm : a * |u.1 + d| / n ≤ ‖freeDispersion (freeWeights ρ) (p + q)‖ := by
      calc
        _ ≤ a * (2 * G * n * momentumNorm q) / n := by gcongr
        _ = c * momentumNorm q := by dsimp [a]; field_simp
        _ ≤ _ := hsym
    simpa only [f, freeSectorLogSymbol, hzq, freeSectorGridSymbol_momentumPoint] using
      freeSector_log_near_bound ha hn hnorm hu
  have hi := integral_mono_ae ((integrable_const (Real.log a - Real.log n)).add hlogint) hf hle
  have hm : (intervalMeasure.prod intervalMeasure).real univ = P ^ 2 := by
    unfold Measure.real
    rw [← (Set.univ_prod_univ : (univ : Set ℝ) ×ˢ univ = univ), Measure.prod_prod, ENNReal.toReal_mul]
    change intervalMeasure.real univ * intervalMeasure.real univ = P ^ 2
    rw [intervalMeasure_real_univ, sq]
  change (∫ u, Real.log a - Real.log n + Real.log (u.1 + d)
    ∂(intervalMeasure.prod intervalMeasure)) ≤ _ at hi
  rw [integral_add (integrable_const _) hlogint, integral_const, smul_eq_mul, hm] at hi
  have hM : freeSectorCellLogMean T ρ z = (P ^ 2)⁻¹ * ∫ u, f u ∂(intervalMeasure.prod intervalMeasure) := by
    rw [Measure.prod_restrict]
    rfl
  rw [hM]
  have hP₂ : 0 < P ^ 2 := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ hP₂]
  have hlogabs : -|Real.log a| ≤ Real.log a := neg_abs_le _
  have hlogabs' := mul_le_mul_of_nonneg_left hlogabs hP₂.le
  change -P * C ≤ _ at hlogintegral
  calc
    _ = P ^ 2 * (-|Real.log a| - Real.log n) - P * C := by field_simp; ring
    _ ≤ _ := by linarith

end

end TiltedIsing.Impl.RG

end
