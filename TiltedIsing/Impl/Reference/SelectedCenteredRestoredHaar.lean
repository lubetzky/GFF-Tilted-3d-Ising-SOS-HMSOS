-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPencilBounds
public import TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import TiltedIsing.Impl.Reference.ContinuumTorusLine
import TiltedIsing.Impl.Reference.C3WardShellMass
import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Haar line mass in the length units of the selected C.3 restart -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters

private theorem lintegral_restrict_square_rescale (L : ℝ) {t : ℝ} (ht : 0 < t)
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (t*L/2), F (t⁻¹ • y)) =
      ENNReal.ofReal (t^2) * ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L/2), F x := by
  let S := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let U := Metric.closedBall (0 : ℝ × ℝ) (t*L/2)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hpre : (fun y : ℝ × ℝ => t⁻¹ • y) ⁻¹' S = U := by
    ext y
    simp only [mem_preimage, S, U, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    rw [inv_mul_le_iff₀ ht, mul_div_assoc]
  calc
    _ = ∫⁻ x, F x ∂((volume.restrict U).map (fun y => t⁻¹ • y)) := by
      rw [lintegral_map hF (measurable_const_smul _)]
    _ = ∫⁻ x, F x ∂(ENNReal.ofReal (t^2) • volume.restrict S) := by
      rw [← hpre, ← Measure.restrict_map (measurable_const_smul _) hS,
        Measure.map_addHaar_smul _ (inv_ne_zero ht.ne'), Measure.restrict_smul]
      have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
      simp [hd, ← inv_pow, abs_of_nonneg (sq_nonneg t)]
    _ = _ := lintegral_smul_measure _ _

private theorem continuous_torusProbeKernel (c L : ℝ) (m : ℝ × ℝ → ℂ) :
    Continuous (torusProbeKernel c L m) := by
  unfold torusProbeKernel
  apply continuous_const.mul
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (momentumPairingCLM (adaptedMode L n)).continuous)))

/-- A restored line can be evaluated at the central representative of
its displacement when taking its norm. The signed line still depends
on the original lift. -/
theorem nativeCenteredRestoredSample_norm_cellLift {d L : ℝ} (hd : 0 < d) (hL : 0 < L)
    [Fact (0 < d*L)] (m : ℝ × ℝ → ℂ) (y : ℝ × ℝ) :
    ‖torusProbeKernel (2*d) L m
      (d⁻¹ • referenceUV_squareCellLift (d*L) (referenceUV_toSquareTorus (d*L) y))‖ =
      ‖torusProbeKernel (2*d) L m (d⁻¹ • y)‖ := by
  let M (q : ℝ × ℝ) := (d : ℂ) * m (d • q)
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hval (u : ℝ × ℝ) : torusProbeKernel (2*d) L m (d⁻¹ • u) =
      (d : ℂ) * torusProbeKernel 2 (d*L) M u := by
    rw [torusProbeKernel_dilate d L hd hL, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]
  simp only [hval, norm_mul]
  have hn : ‖torusProbeKernel 2 (d*L) M
      (referenceUV_squareCellLift (d*L) (referenceUV_toSquareTorus (d*L) y))‖ =
        ‖torusProbeKernel 2 (d*L) M y‖ :=
    packet7C3_sampledLine_norm_cellLift 2 (d*L) (mul_pos hd hL) M y
  rw [hn]

/-- The full centered-pencil line obtained by contracting restored
ordinary probes has weighted Haar mass at most `B/r` in the restored
length units. The same cutoff, ratio and finite contact phase enter the
pointwise contraction and the Haar estimate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredRestoredLine_haarMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ κ₀ : ℝ, 0 < B ∧ 0 < κ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w a : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (η : ℝ),
        0 ≤ η → η ≤ κ₀ →
        let G := packet7C3SelectedChart P i
        let Q := packet7C3Parameters G
        let c := packet7InitialRadius G
        let d := c/2
        let T := d*L
        let r := ((2 : ℝ)^j)⁻¹
        let z := nativeStepRatio G g j
        let F := Q.shellMultiplier c j z a
        let p₀ := adaptedMode L (0,0)
        let M p := F p ^ 2 * (sourceBilinearPhase p p x - sourceBilinearPhase p₀ p₀ x)
        let m p := F p + τ * (if a = w then M p else 0)
        let K y := -(Q.sqrtDisc : ℂ) / (d : ℂ) * torusProbeKernel c L m (d⁻¹ • y)
        ‖z‖ ≤ 1/2 → ‖p₀‖ ≤ c*r →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        ∀ [Fact (0 < T)],
        (∫⁻ p : ReferenceUVSquareTorus T,
          ENNReal.ofReal (referenceUV_steinerEdgeWeight η
            (r • referenceUV_squareCellLift T p) 0) *
            ‖K (referenceUV_squareCellLift T p)‖ₑ) ≤ ENNReal.ofReal (B/r) := by
  obtain ⟨B₁, κ₁, hB₁, hκ₁, H₁⟩ :=
    packet7C3SelectedChart_absorbedPlanarShell_weightedMass (W := W) (support := support) (b := b) (s := s)
  obtain ⟨B₂, Γ, κ, hB₂, hΓ, hκ, H₂⟩ := selectedCenteredCovariancePerturbation_shellBudget P
  let κ₀ := min κ₁ (κ/4)
  let C := 1+b*s.val
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)
  refine ⟨C*(B₁+B₂), κ, κ₀, by positivity, hκ, lt_min hκ₁ (by positivity), ?_⟩
  intro i g w a L hL j x τ η hη hη₀ G Q c d T r z F p₀ M m K hz hp hτ _
  have hwidth := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hd : 0 < d := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).1.trans_le hwidth.1
  have hc : 0 < c := by dsimp [d] at hd; linarith
  have hr : 0 < r := by dsimp [r]; positivity
  letI originalPeriodPositive : Fact (0 < L) := ⟨hL⟩
  have hΔ := Q.sqrtDisc_pos
  have hDstar : G.shell.dStar.val = s.val/2 :=
    congrArg (fun a => a.val/2) (P.chart i.1 i.2).1
  have hdEq : d = s.val/(2*Q.sqrtDisc) := by
    dsimp only [d, c, packet7InitialRadius]
    rw [hDstar, ← packet7C3_discriminant_eq]
    change 2 * (s.val/2) / Q.sqrtDisc / 2 = _
    ring
  have hdisc : Q.sqrtDisc ≤ 2*C := by
    have hh : s.val / (4*C) ≤ s.val / (2*Q.sqrtDisc) := hdEq ▸ hwidth.1
    have hp := (div_le_div_iff₀ (show 0 < 4*C by positivity) (show 0 < 2*Q.sqrtDisc by positivity)).mp hh
    apply (mul_le_mul_iff_right₀ s.property).mp
    nlinarith only [hp]
  let σ := r*d
  have hσ : 0 ≤ σ := by positivity
  have hσle : σ ≤ c*r := by dsimp only [σ, d]; nlinarith [mul_nonneg hc.le hr.le]
  let weight (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight η (σ • y) 0)
  let cell := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  have hWeight : Measurable weight := by
    unfold weight referenceUV_steinerEdgeWeight
    fun_prop
  have hfirst : (∫⁻ y in cell, weight y * ‖torusProbeKernel c L F y‖ₑ) ≤
      ENNReal.ofReal (B₁/(c*r)) := by
    have H := absorbedTorusShell_weightedMass_le_planar Q hc hL j
      (hz.trans_lt (by norm_num)) a (t := σ) hη
    let O (y : ℝ × ℝ) := weight y * ‖torusProbeKernel c L F y‖ₑ
    have hW : Measurable O := hWeight.mul (continuous_torusProbeKernel c L F).enorm.measurable
    change (∫⁻ y, O (referenceUV_squareCellLift L y)) ≤ _ at H
    rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hW] at H
    change (∫⁻ y in cell, weight y * ‖torusProbeKernel c L F y‖ₑ) ≤ _ at H
    exact H.trans (H₁ P i j z hz a η σ hη (hη₀.trans (min_le_left _ _)) hσ hσle).1
  have hmark : (∫⁻ y in cell, weight y * ‖τ * torusProbeKernel c L M y‖ₑ) ≤
      ENNReal.ofReal (B₂/(c*r)) :=
    (H₂ i g j a hL x η σ τ hη (hη₀.trans (min_le_right _ _)) hσ hz hσle hp hτ).1
  have hline (y : ℝ × ℝ) : torusProbeKernel c L m y =
      torusProbeKernel c L F y + (if a = w then τ * torusProbeKernel c L M y else 0) := by
    by_cases ha : a = w
    · simp only [torusProbeKernel, m, ha, ite_true, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    · simp [m, ha]
  let E (y : ℝ × ℝ) := weight y * ‖torusProbeKernel c L m y‖ₑ
  have hE : Measurable E := hWeight.mul (continuous_torusProbeKernel c L m).enorm.measurable
  have hmass : (∫⁻ y in cell, E y) ≤ ENNReal.ofReal ((B₁+B₂)/(c*r)) := by
    calc
      _ ≤ ∫⁻ y in cell, weight y * ‖torusProbeKernel c L F y‖ₑ +
            weight y * ‖τ*torusProbeKernel c L M y‖ₑ := by
        apply lintegral_mono
        intro y
        change weight y * ‖torusProbeKernel c L m y‖ₑ ≤ _
        rw [hline]
        split_ifs
        · simpa [mul_add] using mul_le_mul' (le_refl (weight y))
            (enorm_add_le (torusProbeKernel c L F y) (τ*torusProbeKernel c L M y))
        · rw [add_zero]; exact le_self_add
      _ = (∫⁻ y in cell, weight y * ‖torusProbeKernel c L F y‖ₑ) +
            (∫⁻ y in cell, weight y * ‖τ*torusProbeKernel c L M y‖ₑ) :=
        lintegral_add_left (f := fun y => weight y * ‖torusProbeKernel c L F y‖ₑ)
          (hWeight.mul (continuous_torusProbeKernel c L F).enorm.measurable) _
      _ ≤ _ := (add_le_add hfirst hmark).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div])
  have hscale (y : ℝ × ℝ) : σ • (d⁻¹ • y) = r • y := by
    rw [smul_smul, show σ*d⁻¹ = r by dsimp [σ]; field_simp [hd.ne']]
  let D (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight η (r • y) 0) * ‖K y‖ₑ
  have hD (y : ℝ × ℝ) : D y = ENNReal.ofReal (Q.sqrtDisc/d) * E (d⁻¹ • y) := by
    unfold D K E weight
    rw [hscale, enorm_mul, ← ofReal_norm, norm_div, norm_neg, Complex.norm_of_nonneg hΔ.le,
      Complex.norm_of_nonneg hd.le]
    ac_rfl
  have hDm : Measurable D := by
    rw [funext hD]
    exact measurable_const.mul (hE.comp (measurable_const_smul _))
  change (∫⁻ p, D (referenceUV_squareCellLift T p)) ≤ _
  rw [(referenceUV_squareCellLift_preserving T).lintegral_comp hDm]
  change (∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (d*L/2), D y) ≤ _
  simp_rw [hD]
  have hEm : Measurable (fun y : ℝ × ℝ => E (d⁻¹ • y)) :=
    hE.comp (measurable_const_smul _)
  rw [lintegral_const_mul _ hEm, lintegral_restrict_square_rescale L hd E hE]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmass)).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg d), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : Q.sqrtDisc/d * (d^2 * ((B₁+B₂)/(c*r))) =
      (Q.sqrtDisc/2) * ((B₁+B₂)/r) := by
    dsimp only [d]
    field_simp [hc.ne', hr.ne']
  rw [he]
  exact (mul_le_mul_of_nonneg_right (show Q.sqrtDisc/2 ≤ C by linarith) (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.Packet7R1
