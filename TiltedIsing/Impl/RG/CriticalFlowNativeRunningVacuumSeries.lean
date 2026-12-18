-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumArity
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumMass
import Mathlib.Tactic

/-! # Analyticity and fixed-tuple bounds for the native vacuum shells -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The fixed-tuple word mass bounds each marked degree of the actual
native input. The factor of the shell scale converts the field norm to the
vacuum norm (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningVacuum_degreeCap_of_wordBound (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (b : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ) :
    let s := infraredScale T.native.shell j
    let B (f m : ℕ) (e : Fin m → CoefficientRgEdge) :=
      if m = 0 then 0 else (∑' z, T.runningSourceFixedRow j κ (n := f) (fun _ => True) e z) /
        (f.factorial : ℝ)
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧ (∑' z, T.runningSourceWordRow j κ ρ e z) ≤ b m e) →
    T.RunningVacuumFixedMarkBudget j κ B ∧
      ∀ f m (e : Fin m → CoefficientRgEdge), 2 ≤ f → m ≠ 0 →
        B f m e ≤ s * b m e / (ρ * Real.sqrt s) ^ f := by
  intro s B hWord
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  constructor
  · intro f m e hf hm
    obtain ⟨h, _⟩ := T.runningSourceFixedWordMass_eq_degreeRows j κ hρ e
    have hsum := (h.mp (hWord hm e).1).1 ⟨f, hf⟩
    refine ⟨hsum, ?_⟩
    change (∑' z, T.runningSourceFixedRow j κ (n := f) (fun _ => True) e z) ≤ (f.factorial : ℝ) * B f m e
    simp only [B, hm, ite_false]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (show (f.factorial : ℝ) ≠ 0 by positivity)]
  · intro f m e hf hm
    obtain ⟨h, hEq⟩ := T.runningSourceFixedWordMass_eq_degreeRows j κ hρ e
    let mass (n : {n : ℕ // 2 ≤ n}) := s⁻¹ * ρ ^ n.val * (Real.sqrt s) ^ n.val *
      ((∑' z, T.runningSourceFixedRow j κ (n := n.val) (fun _ => True) e z) / (n.val.factorial : ℝ))
    have hmSum : Summable mass := (h.mp (hWord hm e).1).2
    have hMass (n : {n : ℕ // 2 ≤ n}) : 0 ≤ mass n := by
      dsimp only [mass]
      exact mul_nonneg (by positivity)
        (div_nonneg (tsum_nonneg (T.runningSourceFixedRow_nonneg j κ (fun _ => True) e)) (by positivity))
    have hle := ((hmSum.le_tsum ⟨f, hf⟩ (fun n _ => hMass n)).trans_eq
      (hEq (hWord hm e).1).symm).trans (hWord hm e).2
    apply (le_div_iff₀ (pow_pos (mul_pos hρ (Real.sqrt_pos.mpr hs)) _)).mpr
    have hscaled := mul_le_mul_of_nonneg_left hle hs.le
    change s * mass ⟨f, hf⟩ ≤ s * b m e at hscaled
    have hunits : s * mass ⟨f, hf⟩ = B f m e * (ρ * Real.sqrt s) ^ f := by
      dsimp only [mass, B]
      simp only [hm, ite_false, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_pow]
      ring
    exact hunits ▸ hscaled

/-- The fixed-tuple field norm produces the analytic vacuum shells and
their uniform pointwise Taylor estimates. One shell scale from the
vacuum root absorbs the permitted field growth. The support radius
uses only the indexed field radius and the common scalar constants. -/
theorem shellSource_series_and_pointwise_of_runningWordBudget
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ)
    {R B growth : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hg : 0 ≤ growth)
    (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E) :
    let s := infraredScale T.native.shell
    let C := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * (s 0 * B)) * R⁻¹
    let c := κ / Real.sqrt 2
    let r₀ (E : Finset CoefficientRgEdge) := min (radius E : ℝ) (1 / (2 * C * ((E.card : ℝ) + 1)))
    let U (j : ℕ) := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let S (j : ℕ) (E : Finset CoefficientRgEdge) := T.shellSource (E := E) j
    (∀ j, (U j).FiniteAt κ ρ (s j) ∧ (Cint / Cgram) * ((U j).normAt κ ρ (s j)).toReal ≤ 1 / 4) →
    (∀ j (E : Finset CoefficientRgEdge) n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j t n a x) p 0 (radius E)) →
    (∀ j {m : ℕ}, m ≠ 0 → ∀ (e : Fin m → CoefficientRgEdge),
      let row := T.runningSourceWordRow j κ ρ e
      Summable row ∧ (∑' z, row z) * R ^ m ≤ growth ^ j * B) →
    0 < C ∧ 0 < c ∧ (∀ E, 0 < r₀ E) ∧
    (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (S j E) p 0 (ENNReal.ofReal (r₀ E))) ∧
    (∀ j (E : Finset CoefficientRgEdge) (m : ℕ) (e : Fin m → E), coefficientRgSourceTaylorReadout (S j E) e =
      ∑' u, coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
        T.sourceField j A u) e) ∧
    ∀ (j m : ℕ) (e : Fin m → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (S j) e‖ ≤
      C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        Real.exp (-c * Real.sqrt (s j * coefficientRgEdgeTupleDiameter e)) := by
  intro s C c r₀ U S hU hSeries hWord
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
      AnalyticOnNhd ℂ (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j t n a x) (Metric.ball 0 (r₀ E)) := by
    obtain ⟨p, hp⟩ := hSeries j E n a x
    intro A hA
    apply hp.analyticAt_of_mem
    rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal]
    exact (Metric.mem_ball.mp hA).trans_le (min_le_left _ _)
  have hAt (j : ℕ) (E : Finset CoefficientRgEdge) :
      (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (S j E) p 0 (ENNReal.ofReal (r₀ E))) ∧
      (∀ (m : ℕ) (e : Fin m → E), coefficientRgSourceTaylorReadout (S j E) e =
        ∑' u, coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
          T.sourceField j A u) e) ∧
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
        Summable (T.runningSourceWordRow j κ ρ e') ∧
          (∑' z, T.runningSourceWordRow j κ ρ e' z) ≤ b l := by
      have hh := hWord j hl e'
      refine ⟨hh.1, ((le_div_iff₀ (pow_pos hR l)).mpr hh.2).trans_eq ?_⟩
      unfold b
      rw [div_eq_mul_inv, inv_pow]
    obtain ⟨hBudget, hCaps⟩ := T.runningVacuum_degreeCap_of_wordBound j κ hρ (fun l _ => b l)
      (fun hl e' => hW hl e')
    let Bfix (f l : ℕ) (e' : Fin l → CoefficientRgEdge) :=
      if l = 0 then 0 else (∑' z, T.runningSourceFixedRow j κ
        (n := f) (fun _ => True) e' z) / (f.factorial : ℝ)
    have hBudget' : T.RunningVacuumFixedMarkBudget j κ Bfix := hBudget
    have hCaps' (f l : ℕ) (e' : Fin l → CoefficientRgEdge) (hf : 2 ≤ f) : Bfix f l e' ≤ cap f l := by
      by_cases hl : l = 0
      · simpa only [Bfix, hl, ite_true] using hcap f 0
      · exact hCaps f l e' hf hl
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
    have h := T.shellSource_taylor_of_fixedMarkBudgets j σ hσ hMarked hρ hCpoint (G j) (hpoint j) (hU j).1 cap hcap Bfix hOrd
      hCm (inv_pos.mpr hR) hDegree' (hU j).2 hCaps' E (hr₀ E)
      (fun E n a x => analyticAt_const.fun_add
        (hAnalytic j E n a x 0 (Metric.mem_ball_self (hr₀ E)))) hBudget'
      (hAnalytic j E) hPacking
    simpa only [C, c, neg_mul] using h
  refine ⟨hC, div_pos hκ (by positivity), hr₀, fun j E => (hAt j E).1, fun j E => (hAt j E).2.1, ?_⟩
  intro j m e
  let T := coefficientRgSourceTupleSupport e
  let eT (i : Fin m) : T := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact (hAt j T).2.2 m eT

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
