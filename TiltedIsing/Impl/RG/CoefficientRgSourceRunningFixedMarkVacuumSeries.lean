-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkAllScales
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumArity
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumMass
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import Mathlib.Tactic

/-! # Analyticity and pointwise decay of the physical running vacuum -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-tuple field norm produces the analytic vacuum shells and
their uniform pointwise Taylor estimates. One shell scale from the
vacuum root absorbs the permitted field growth. The support radius
uses only the indexed field radius and the common scalar constants. -/
theorem sourceRGSourceOnlyScaleTerm_series_and_pointwise_of_fixedMarkField
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι C₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ)
    {R B growth : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hg : 0 ≤ growth)
    (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E) :
    let s := infraredScale D.shell
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let C := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * (s 0 * B)) * R⁻¹
    let c := κ / Real.sqrt 2
    let r₀ (E : Finset CoefficientRgEdge) := min (radius E : ℝ) (1 / (2 * C * ((E.card : ℝ) + 1)))
    let U (j : ℕ) := sourceRGSourceFreeInput D g H V j
    let S (j : ℕ) (E : Finset CoefficientRgEdge) := sourceRGSourceOnlyScaleTerm D g H V
      (F := E) (coefficientRgFirstStepSourceField w D.shell.p) j
    (∀ j, (U j).FiniteAt κ ρ (s j) ∧ (Cint / Cgram) * ((U j).normAt κ ρ (s j)).toReal ≤ 1 / 4) →
    (∀ j (E : Finset CoefficientRgEdge) n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D g H V
        (coefficientRgFirstStepSourceField w D.shell.p) j t n a x) p 0 (radius E)) →
    (∀ j {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (e : Fin m → E),
      let row := sourceRGFixedMarkWordRow D g H V w j κ ρ e
      Summable row ∧ (∑' z, row z) * R ^ m ≤ growth ^ j * B) →
    0 < C ∧ 0 < c ∧ (∀ E, 0 < r₀ E) ∧
    (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (S j E) p 0 (ENNReal.ofReal (r₀ E))) ∧
    (∀ j (E : Finset CoefficientRgEdge) (m : ℕ) (e : Fin m → E), coefficientRgSourceTaylorReadout (S j E) e =
      ∑' u, coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm D g H V
        (coefficientRgFirstStepSourceField w D.shell.p) j A u) e) ∧
    ∀ (j m : ℕ) (e : Fin m → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (S j) e‖ ≤
      C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        Real.exp (-c * Real.sqrt (s j * coefficientRgEdgeTupleDiameter e)) := by
  intro s w C c r₀ U S hU hSeries hWord
  let Cm := s 0 * B
  have hs₀ : 0 < s 0 := (G 0).scale_pos
  have hCm : 0 ≤ Cm := mul_nonneg hs₀.le hB
  have hC : 0 < C := mul_pos
    (mul_pos (mul_pos (by norm_num) (one_pos.trans_le (le_max_left _ _)))
      (one_pos.trans_le (le_max_left _ _))) (inv_pos.mpr hR)
  have hr₀ (E : Finset CoefficientRgEdge) : 0 < r₀ E :=
    lt_min (by exact_mod_cast hr E) (by positivity)
  have hq : growth / 2 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have he : (2 : ℝ) ^ (1 / 4 : ℝ) / 2 = (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num), Real.rpow_one]
    exact (div_le_div_of_nonneg_right hg' (by norm_num)).trans_eq he
  have hDamp (j : ℕ) : s j * growth ^ j ≤ s 0 * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) := by
    rw [two_rpow_neg_three_mul_div_four_eq]
    calc
      _ = s 0 * (growth / 2) ^ j := by simp only [s, infraredScale, pow_zero, div_one, div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) hs₀.le
  have hAnalytic (j : ℕ) (E : Finset CoefficientRgEdge) (n : ℕ)
      (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      AnalyticOnNhd ℂ (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D g H V
        (coefficientRgFirstStepSourceField w D.shell.p) j t n a x) (Metric.ball 0 (r₀ E)) := by
    obtain ⟨p, hp⟩ := hSeries j E n a x
    intro A hA
    apply hp.analyticAt_of_mem
    rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal]
    exact (Metric.mem_ball.mp hA).trans_le (min_le_left _ _)
  have hAt (j : ℕ) (E : Finset CoefficientRgEdge) :
      (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (S j E) p 0 (ENNReal.ofReal (r₀ E))) ∧
      (∀ (m : ℕ) (e : Fin m → E), coefficientRgSourceTaylorReadout (S j E) e =
        ∑' u, coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm D g H V
          (coefficientRgFirstStepSourceField w D.shell.p) j A u) e) ∧
      ∀ (m : ℕ) (e : Fin m → E), ‖coefficientRgSourceTaylorReadout (S j E) e‖ ≤
        C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
          Real.exp (-c * Real.sqrt (s j * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e))) := by
    let b (l : ℕ) := growth ^ j * B * (R⁻¹) ^ l
    have hb (l : ℕ) : 0 ≤ b l := by unfold b; positivity
    let cap (f l : ℕ) := s j * b l / (ρ * Real.sqrt (s j)) ^ f
    have hcap (f l : ℕ) : 0 ≤ cap f l :=
      div_nonneg (mul_nonneg (G j).scale_pos.le (hb l))
        (pow_nonneg (mul_nonneg hρ.le (Real.sqrt_nonneg _)) _)
    have hW {l : ℕ} (hl : l ≠ 0) (e' : Fin l → CoefficientRgEdge) :
        let T := coefficientRgSourceTupleSupport e'
        let eT (i : Fin l) : T := ⟨e' i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        let row := sourceRGFixedMarkWordRow D g H V w j κ ρ eT
        Summable row ∧ ∑' z, row z ≤ b l := by
      let T := coefficientRgSourceTupleSupport e'
      let eT (i : Fin l) : T := ⟨e' i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have hh := hWord j hl T eT
      refine ⟨hh.1, ((le_div_iff₀ (pow_pos hR l)).mpr hh.2).trans_eq ?_⟩
      unfold b
      rw [div_eq_mul_inv, inv_pow]
    obtain ⟨hBudget, hCaps⟩ := sourceRGFixedMarkVacuum_degreeCap_of_wordBound
      D g H V w j κ hρ (fun l _ => b l) (fun hl e' => hW hl e')
    let Bfix (f l : ℕ) (e' : Fin l → CoefficientRgEdge) :=
      if l = 0 then 0 else
        (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ
          (f := f) (fun _ => True) e' z) / (f.factorial : ℝ)
    have hBudget' : SourceRGRunningFixedMarkBudget D g H V w j κ Bfix := by
      intro f l e' hf hl
      simpa only [Bfix, hl, ite_false] using hBudget f l e' hf hl
    have hCaps' (f l : ℕ) (e' : Fin l → CoefficientRgEdge) (hf : 2 ≤ f) : Bfix f l e' ≤ cap f l := by
      by_cases hl : l = 0
      · simpa only [Bfix, hl, ite_true] using hcap f 0
      · simpa only [Bfix, hl, ite_false] using hCaps f l e' hf hl
    have hDegree' (l : ℕ) (_ : l ≠ 0) :
        let a (n : ℕ) := (8 * Real.sqrt (Cgram * s j)) ^ (n + 2) * cap (n + 2) l
        Summable a ∧ ∑' n, a n ≤ Cm * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) * (R⁻¹) ^ l := by
      intro a
      have h := sourceRGFixedMarkVacuum_degreeCap_sum (G j).scale_pos hρ (G j).gram_pos.le hDegree (hb l)
      refine ⟨h.1, h.2.trans ?_⟩
      unfold b Cm
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hDamp j) hB) (pow_nonneg (inv_nonneg.mpr hR.le) l) using 1 <;> ring
    have hPacking : C * (E.card : ℝ) * r₀ E ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      have hpos : 0 < 2 * C * ((E.card : ℝ) + 1) := by positivity
      rw [mul_one_div]
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [hC.le]
    have hOrd : 4 * Real.sqrt Cgram ≤ ρ :=
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)).trans hDegree
    have h := sourceRGSourceOnlyScaleTerm_taylor_of_fixedMarkBudgets Q Kf L M sites y
      D g H V j hρ hCpoint (G j) (hpoint j) (hU j).1 cap hcap Bfix hOrd
      hCm (inv_pos.mpr hR) hDegree' (hU j).2 hCaps' E (hr₀ E)
      (fun E n a x => hAnalytic j E n a x 0 (Metric.mem_ball_self (hr₀ E))) hBudget'
      (hAnalytic j E) hPacking
    simpa only [C, c, neg_mul] using h
  refine ⟨hC, div_pos hκ (by positivity), hr₀, fun j E => (hAt j E).1, fun j E => (hAt j E).2.1, ?_⟩
  intro j m e
  let T := coefficientRgSourceTupleSupport e
  let eT (i : Fin m) : T := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact (hAt j T).2.2 m eT

end TiltedIsing.Impl.RG

end
