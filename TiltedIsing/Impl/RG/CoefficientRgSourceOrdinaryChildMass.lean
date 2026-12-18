-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.JetKernelOneStepInputMass
import TiltedIsing.Impl.RG.JetKernelNormAlgebra
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Pinned ordinary child mass in the sampled source contraction -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ENNReal NNReal

/-- The field-only diameter in a source allocation is bounded by the jet
norm's diameter, in the same lattice metric. -/
private theorem sourceOrdinary_diam_le {n : ℕ} (x : Fin n → ℤ × ℤ) :
    Metric.diam (Set.range fun j => rgIntegerDisplacement (x j)) ≤
      (jetPositionDiameter x : ℝ) := by
  apply Metric.diam_le_of_forall_dist_le (NNReal.coe_nonneg _)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [dist_eq_norm, show rgIntegerDisplacement (x i) - rgIntegerDisplacement (x j) =
      rgIntegerDisplacement (x i - x j) by ext <;> simp [rgIntegerDisplacement, Int.cast_sub]]
  exact_mod_cast (Finset.le_sup (s := Finset.univ) (f := fun ij : Fin n × Fin n =>
    ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖₊) (b := (i, j)) (Finset.mem_univ _))

/-- The sampled ordinary input is the sum of the local polynomial and
the trim of the untrimmed output. -/
theorem sourceRGSampledSourceFreeInput_normAt_le_of_trim_and_local
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hTrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      ((coefficientRgSampledIntegratedKernel D g H V j).trim D.shell j).normAt
        κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal B)
    (hν : ∀ w, ‖(H.localCoefficients j).nu w‖ ≤ L)
    (hSlope : ∀ w a, ‖(H.localCoefficients j).slope w a‖ ≤ L)
    (hQuartic : ‖(H.localCoefficients j).quartic‖ ≤ L) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ (infraredScale D.shell j) ≤
      ENNReal.ofReal (B + (6 * ρ ^ 2 + ρ ^ 4) * L) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hLoc : (JetKernel.localize D.shell.p s (H.localCoefficients j)).normAt κ ρ s ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * L) :=
    JetKernel.localize_normAt_le_of_coefficients_le _ κ ρ s hs _ L hL hν hSlope hQuartic
  rw [sourceRGSampledSourceFreeInput_eq_add_trim, add_comm B,
    ENNReal.ofReal_add (by positivity) hB]
  exact (JetKernel.add_normAt_le _ _ κ ρ s hs.le).trans (add_le_add hLoc hTrim)

/-- The pinned child mass retains the actual norm in its word color
sector. Summing those sectors recovers the degree norm without an
additional combinatorial factor (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem JetKernel.FiniteAt.maskedDegree_pinnedSourceMass_le
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hFinite : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (pivot : Fin (n + 2)) (mask : (Fin (n + 2) → JetLeg) → Prop) :
    let f (y : {y : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pivot).2 = 0}) :=
      let α := fun i => (y.val i).1
      let x := fun i => (y.val i).2
      ‖if mask α then (K.rescaleJets s).value (n + 2) α x else 0‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range fun i => rgIntegerDisplacement (x i))))
    Summable f ∧ ∑' y, f y ≤ (n + 2).factorial * (K.maskedDegreeNorm κ s n mask).toReal := by
  intro f
  let F (y : {y : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pivot).2 = 0}) :=
    jetPositionWeight κ s (fun i => (y.val i).2) *
      ‖if mask (fun i => (y.val i).1) then
        (K.rescaleJets s).value (n + 2) (fun i => (y.val i).1) (fun i => (y.val i).2) else 0‖
  have hF : Summable F ∧ (∑' y, F y) = (n + 2).factorial *
      (K.maskedDegreeNorm κ s n mask).toReal := by
    have h := hFinite.masked_joint_summable_and_eq hρ hs n pivot ((s ^ 2 : ℝ) : ℂ) mask
    dsimp only at h
    have hpow : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hs.ne')
    have he (y : {y : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pivot).2 = 0}) :
        ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun i => (y.val i).2)) *
          ‖if mask (fun i => (y.val i).1) then ((s ^ 2 : ℝ) : ℂ) *
            (K.rescaleJets s).value (n + 2) (fun i => (y.val i).1) (fun i => (y.val i).2)
            else 0‖ = F y := by
      dsimp only [F]
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
        rw [show ∀ u v : ℝ, (s ^ 2)⁻¹ * u * (s ^ 2 * v) = ((s ^ 2)⁻¹ * s ^ 2) * (u * v)
          from fun _ _ => by ring, hpow, one_mul]
      · simp
    simpa only [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s),
      hpow, one_mul] using h
  have hfun (y) : f y ≤ F y := by
    dsimp only [f, F, jetPositionWeight]
    rw [mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sourceOrdinary_diam_le _) hs.le)) hκ)
  have hsum := hF.1.of_nonneg_of_le
    (fun y => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hfun
  exact ⟨hsum, (hsum.tsum_le_tsum hfun hF.1).trans_eq hF.2⟩

/-- The local coefficients in the actual sampled input inherit the
matched history bounds. The same constant works at all scales, with the
same moving rate that appears in membership (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.localCoefficients_le_of_uniformBounds
    {D : AdaptedInfraredCutoffData} {κ ρ C rDecay : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    (hC : 0 ≤ C) (hr : 0 ≤ rDecay) (hCausal : O.FlowIsCausal)
    (hUniform : O.UniformBounds C rDecay) (j : ℕ) :
    (∀ w, ‖(O.prescribedHistory.localCoefficients j).nu w‖ ≤ 2 * C * O.dBeta) ∧
    (∀ w a, ‖(O.prescribedHistory.localCoefficients j).slope w a‖ ≤ 2 * C * O.dBeta) ∧
    ‖(O.prescribedHistory.localCoefficients j).quartic‖ ≤ 2 * C * O.dBeta := by
  obtain ⟨t, x, _, _, _, hHistory, _, _, _, hPrescribed, _⟩ := hCausal
  let H := sourceCriticalHistoryOfCoordinates t x
  have hCD := mul_nonneg hC O.dBeta_pos.le
  have hD : ((2 : ℝ) ^ (-rDecay)) ^ j ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hr))
  have hj := (hUniform.2.1 j).trans (mul_le_of_le_one_right hCD hD)
  have hQ : criticalFlowQuadraticCoefficientNorm (O.flow.history.q j) ≤ C * O.dBeta :=
    le_trans (by
      linarith [abs_nonneg (O.flow.history.lambda (j + 1) - O.flow.history.lambda j),
        abs_nonneg (O.flow.history.lambda j - O.flow.lambdaLimit)]) hj
  have hLambdaDiff : |O.flow.history.lambda j - O.flow.lambdaLimit| ≤ C * O.dBeta := by
    have hq : 0 ≤ criticalFlowQuadraticCoefficientNorm (O.flow.history.q j) :=
      (norm_nonneg _).trans (le_max_left _ _)
    linarith [abs_nonneg (O.flow.history.lambda (j + 1) - O.flow.history.lambda j)]
  have hLambda : |O.flow.history.lambda j| ≤ 2 * C * O.dBeta := calc
    _ = |(O.flow.history.lambda j - O.flow.lambdaLimit) + O.flow.lambdaLimit| := by
      rw [sub_add_cancel]
    _ ≤ |O.flow.history.lambda j - O.flow.lambdaLimit| + |O.flow.lambdaLimit| := abs_add_le _ _
    _ ≤ _ := by linarith [hUniform.2.2.1]
  have hNu (w : Fin 2) : ‖((O.flow.history.q j).1 w)‖ ≤ C * O.dBeta :=
    (norm_le_pi_norm _ w).trans ((le_max_left _ _).trans hQ)
  have hSlope (w a : Fin 2) : ‖((O.flow.history.q j).2 (w, a))‖ ≤ C * O.dBeta :=
    (norm_le_pi_norm _ (w, a)).trans ((le_max_right _ _).trans hQ)
  rw [hHistory] at hNu hSlope hLambda
  rw [hPrescribed]
  refine ⟨fun w => ?_, fun w a => (hSlope w a).trans (by linarith), ?_⟩
  · change ‖(H.q j).1 w / 2‖ ≤ _
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact ((div_le_self (norm_nonneg _) (by norm_num)).trans (hNu w)).trans (by linarith)
  · change ‖(H.lambda j : ℂ)‖ ≤ _
    simpa [Complex.norm_real, Real.norm_eq_abs] using hLambda

end TiltedIsing.Impl.RG
