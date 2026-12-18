-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionKernel
import TiltedIsing.Impl.RG.FirstIntegrationExternalProfiles
import TiltedIsing.Impl.RG.FirstIntegrationSymbolGevrey
import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
import TiltedIsing.Impl.RG.RenormalizedTreeRealShiftShell
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticMass
import Mathlib.Tactic

/-! # Weighted norm of the localized folded projection -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Set
open scoped ContDiff ENNReal Topology

private noncomputable def projectionCoordinate (i : Fin 2) : Momentum →L[ℝ] ℝ :=
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  if i = 0 then (-1 / 2 : ℝ) • (F + G) else (-1 / 2 : ℝ) • (F - G)

private theorem projectionCoordinate_apply (q : Momentum) :
    (projectionCoordinate 0 q, projectionCoordinate 1 q) = chartCellMomentum (-q) := by
  change ((-1 / 2) * (q.1 + q.2), (-1 / 2) * (q.1 - q.2)) =
    ((-q.1 + -q.2) / 2, (-q.1 - -q.2) / 2)
  congr 1 <;> ring

private theorem projectionCoordinate_norm_le (i : Fin 2) : ‖projectionCoordinate i‖ ≤ 1 := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF : ‖F‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  have hG : ‖G‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  by_cases h : i = 0
  · change ‖(if i = 0 then (-1 / 2 : ℝ) • (F + G) else _)‖ ≤ 1
    rw [ite_eq_left h, norm_smul]
    have h₂ := (norm_add_le F G).trans (add_le_add hF hG)
    norm_num
    linarith
  · change ‖(if i = 0 then (-1 / 2 : ℝ) • (F + G) else _)‖ ≤ 1
    rw [ite_eq_right h, norm_smul]
    have h₂ := (norm_sub_le F G).trans (add_le_add hF hG)
    norm_num
    linarith

private noncomputable def projectionRescaled (d : ℝ) (X Y : ℂ) (q : Momentum) : ℂ :=
  (infraredExternalCutoffProfile q : ℂ) *
    (Complex.exp (((d * projectionCoordinate 0 q : ℝ) : ℂ) * Complex.I) *
      (X * (innerDefectCubic d (projectionCoordinate 0 q) : ℂ) +
        Y * (innerDefectCubic d (projectionCoordinate 1 q) : ℂ)))

private theorem projectionRescaled_support (d : ℝ) (X Y : ℂ) :
    Function.support (projectionRescaled d X Y) ⊆ Metric.closedBall (0 : Momentum) 2 := by
  intro q hq
  apply infraredExternalCutoffProfile_support
  exact fun h => hq (show projectionRescaled d X Y q = 0 from by simp [projectionRescaled, h])

private theorem projectionRescaled_jets :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ X Y : ℂ, ‖X‖ + ‖Y‖ ≤ 1 →
        ContDiff ℝ ∞ (projectionRescaled d X Y) ∧
          ∀ q, InnerDefectJetBound (projectionRescaled d X Y) q A B := by
  obtain ⟨hχ, A, B, hA, hB, Hχ⟩ :=
    isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo
  let C := max 2 B
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨A * 27, 2 * C, by positivity, by positivity, ?_⟩
  intro d hd hd₁ X Y hXY
  let χ (q : Momentum) : ℂ := infraredExternalCutoffProfile q
  let L (i : Fin 2) := projectionCoordinate i
  let A₁ : Momentum →L[ℝ] ℂ :=
    (d : ℂ) • (Complex.I • (Complex.ofRealCLM.comp (L 0)))
  let E (q : Momentum) := Complex.exp (A₁ q)
  let F (i : Fin 2) (q : Momentum) := (innerDefectCubic d (L i q) : ℂ)
  have hPhase (q : Momentum) : A₁ q = ((d * L 0 q : ℝ) : ℂ) * Complex.I := by
    change (d : ℂ) * (Complex.I * (L 0 q : ℂ)) = _
    push_cast
    ring
  have hEq : projectionRescaled d X Y = fun q => χ q * (E q * (X * F 0 q + Y * F 1 q)) := by
    funext q
    simp only [projectionRescaled, χ, E, hPhase, L, F]
  have hRe (q : Momentum) : (A₁ q).re = 0 := by rw [hPhase]; simp [Complex.mul_re]
  have hAN : ‖A₁‖ ≤ 1 := by
    have hComp := ContinuousLinearMap.opNorm_comp_le Complex.ofRealCLM (L 0)
    rw [Complex.ofRealCLM_norm, one_mul] at hComp
    calc
      ‖A₁‖ = d * ‖Complex.ofRealCLM.comp (L 0)‖ := by
        simp [A₁, norm_smul, abs_of_nonneg hd.le]
      _ ≤ 1 * 1 := mul_le_mul hd₁ (hComp.trans (projectionCoordinate_norm_le 0))
        (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hE : ContDiff ℝ ∞ E := (firstIntegration_phase_isGevreyTwo A₁ hRe).1
  have hF (i : Fin 2) : ContDiff ℝ ∞ (F i) :=
    Complex.ofRealCLM.contDiff.comp ((innerDefectCubic_smooth d).comp (L i).contDiff)
  have hM : ContDiff ℝ ∞ (fun q => X * F 0 q + Y * F 1 q) :=
    (contDiff_const.mul (hF 0)).add (contDiff_const.mul (hF 1))
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact hχ.mul (hE.mul hM)
  · intro q
    by_cases hq : q ∈ Metric.closedBall (0 : Momentum) 2
    · have hq' : ‖q‖ ≤ 3 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hq
        exact hq.trans (by norm_num)
      have HF (i : Fin 2) : InnerDefectJetBound (F i) q 27 1 :=
        innerDefect_coordJets (innerDefectCubic_smooth d)
          (fun n _ h => innerDefectCubic_deriv_le hd hd₁ h n) (L i) (projectionCoordinate_norm_le i) hq'
      have hJ : InnerDefectJetBound (fun q => X * F 0 q + Y * F 1 q) q (‖X‖ * 27 + ‖Y‖ * 27) 1 :=
        ((HF 0).const_mul (hF 0) X).add ((HF 1).const_mul (hF 1) Y)
          (contDiff_const.mul (hF 0)) (contDiff_const.mul (hF 1))
      have hJ' : InnerDefectJetBound (fun q => X * F 0 q + Y * F 1 q) q 27 1 :=
        hJ.mono (by positivity) zero_le_one (by nlinarith only [hXY]) le_rfl
      have hEj : InnerDefectJetBound E q 1 1 := by
        intro a b
        refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hE.contDiffOn q (mem_univ q) a b).trans ?_
        refine ((firstIntegration_phase_iteratedFDeriv_bound A₁ hRe (a + b) q).trans
          (pow_le_one₀ (norm_nonneg _) hAN)).trans ?_
        simp only [one_pow, mul_one, one_mul]
        exact one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (a + b))
      have hK : InnerDefectJetBound (fun q => E q * (X * F 0 q + Y * F 1 q)) q 27 C := by
        have h := hEj.mul isOpen_univ (mem_univ q) hE.contDiffOn hM.contDiffOn
          zero_le_one (by norm_num) zero_le_one hJ'
        exact h.mono (by norm_num) (by norm_num) (by norm_num) (show 2 * 1 ≤ C by rw [mul_one]; exact le_max_left _ _)
      have hχj : InnerDefectJetBound χ q A B := fun a b =>
        (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hχ.contDiffOn q (mem_univ q) a b).trans (Hχ _ q)
      rw [hEq]
      exact (hχj.mono hA.le hB.le le_rfl (le_max_right _ _)).mul isOpen_univ (mem_univ q)
        hχ.contDiffOn (hE.mul hM).contDiffOn hA.le (by norm_num) hC.le hK
    · intro a b
      have h : projectionRescaled d X Y =ᶠ[𝓝 q] (fun _ => 0) := by
        have hq' : q ∈ (Metric.closedBall (0 : Momentum) 2)ᶜ := hq
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq'] with p hp
        exact Function.notMem_support.mp (fun h => hp (projectionRescaled_support d X Y h))
      rw [innerDefect_jetBound_zero_of_eventuallyEq h, norm_zero]
      positivity

/-- The actual localized projection marker has a uniform pointwise
inverse-Fourier bound with the cubic gain before spatial summation. -/
theorem preparedParentProjectionMultiplier_inverse_bound :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ (c v₀ v₁ : ℂ) (x : Momentum),
        ‖shellInverseFourierInterpolation (preparedParentProjectionMultiplier d c v₀ v₁) x‖ ≤
          A * d ^ 5 * (‖v₀ + v₁ - Complex.I * c‖ + ‖v₀ - v₁‖) *
            Real.exp (-a * Real.sqrt (d * momentumNorm x)) := by
  obtain ⟨A, B, hA, hB, H⟩ := projectionRescaled_jets
  let I := {i : ℝ × ℂ × ℂ // 0 < i.1 ∧ i.1 ≤ 1 ∧ ‖i.2.1‖ + ‖i.2.2‖ ≤ 1}
  let F (i : I) := projectionRescaled i.val.1 i.val.2.1 i.val.2.2
  have HF (i : I) := H i.val.1 i.property.1 i.property.2.1
    i.val.2.1 i.val.2.2 i.property.2.2
  obtain ⟨C, a, hC, ha, Hdec⟩ := firstIntegrationRescaledSymbol_decay F
    (fun i => (HF i).1) (fun i => projectionRescaled_support _ _ _) hA hB
    (fun i q b c => (HF i).2 q b c)
  refine ⟨C, a, hC, ha, ?_⟩
  intro d hd hd₁ c v₀ v₁ x
  let X := v₀ + v₁ - Complex.I * c
  let Y := v₀ - v₁
  let n := ‖X‖ + ‖Y‖
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  by_cases h : n = 0
  · have hXY : X = 0 ∧ Y = 0 := by
      dsimp only [n] at h
      constructor <;> apply norm_eq_zero.mp <;> linarith [norm_nonneg X, norm_nonneg Y]
    have hzero : preparedParentProjectionMultiplier d c v₀ v₁ = fun _ => 0 := by
      funext q
      change jetCircularSamplingCutoff d (-q) * (_ * (X * _ + Y * _)) = 0
      simp [hXY.1, hXY.2]
    rw [hzero, shellInverseFourierInterpolation]
    simp
    positivity
  have hn' := lt_of_le_of_ne hn (Ne.symm h)
  let U := X / (n : ℂ)
  let V := Y / (n : ℂ)
  have hUV : ‖U‖ + ‖V‖ ≤ 1 := by
    simp only [U, V, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn,
      ← add_div, show ‖X‖ + ‖Y‖ = n by rfl, div_self hn'.ne', le_rfl]
  let i : I := ⟨(d, U, V), hd, hd₁, hUV⟩
  have hG : preparedParentProjectionMultiplier d c v₀ v₁ =
      fun q => (n : ℂ) * firstIntegrationRescaledSymbol (F i) d 3 0 q := by
    funext q
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have hn₀ : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn'.ne'
    let p := chartCellMomentum (-q)
    have hp : (projectionCoordinate 0 (d⁻¹ • q), projectionCoordinate 1 (d⁻¹ • q)) =
        d⁻¹ • p := by
      rw [projectionCoordinate_apply]
      unfold p chartCellMomentum
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have h₀ : d * projectionCoordinate 0 (d⁻¹ • q) = p.1 := by
      have he := congrArg Prod.fst hp
      change projectionCoordinate 0 (d⁻¹ • q) = d⁻¹ * p.1 at he
      rw [he, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    have h₁ : d * projectionCoordinate 1 (d⁻¹ • q) = p.2 := by
      have he := congrArg Prod.snd hp
      change projectionCoordinate 1 (d⁻¹ • q) = d⁻¹ * p.2 at he
      rw [he, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    dsimp only [p] at h₀ h₁
    simp only [preparedParentProjectionMultiplier, preparedParentFoldedProjectionSymbol,
      firstIntegrationRescaledSymbol, sub_zero, F, i, projectionRescaled, innerDefectCubic, h₀, h₁,
      jetCircularSamplingCutoff, smul_neg, infraredExternalCutoffProfile_even]
    change _ * (_ * (X * _ + Y * _)) = _
    set phase : ℂ := Complex.exp (((chartCellMomentum (-q)).1 : ℂ) * Complex.I)
    dsimp only [U, V]
    push_cast
    field_simp [hd', hn₀]
  rw [hG, shellInverseFourierInterpolation_const_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (Hdec i d hd 3 0 x) hn).trans_eq (by norm_num; ring)

private theorem projectionMultiplier_weighted_row :
    ∃ cap C : ℝ, 0 < cap ∧ 0 < C ∧
      ∀ (d s κ : ℝ), 0 < d → d ≤ 1 → 0 ≤ s → s ≤ d → 0 ≤ κ → κ ≤ cap →
      ∀ c v₀ v₁ : ℂ,
        (∑' x : Position, ENNReal.ofReal (jetPositionWeight κ s ![0, x]) *
          ‖shellInverseFourierInterpolation (preparedParentProjectionMultiplier d c v₀ v₁)
              (-rgIntegerDisplacement x)‖ₑ) ≤
          ENNReal.ofReal (C * d ^ 3 * (‖v₀ + v₁ - Complex.I * c‖ + ‖v₀ - v₁‖)) := by
  obtain ⟨A, a, hA, ha, H⟩ := preparedParentProjectionMultiplier_inverse_bound
  obtain ⟨B, hB, HB⟩ := renormalizedRealShift_decay_sum (a / 2) 1 (half_pos ha) zero_lt_one
  refine ⟨a / 2, A * B, half_pos ha, mul_pos hA hB, ?_⟩
  intro d s κ hd hd₁ hs hsd hκ hcap c v₀ v₁
  let W := ‖v₀ + v₁ - Complex.I * c‖ + ‖v₀ - v₁‖
  let M := A * d ^ 5 * W
  have hM : 0 ≤ M := by dsimp only [M, W]; positivity
  let F (x : Position) := Real.exp (-(a / 2) * Real.sqrt (d * momentumNorm (rgIntegerDisplacement x)))
  have hF : Summable F ∧ (∑' x, F x) ≤ B / d ^ 2 := by
    simpa [F, rgIntegerDisplacement] using HB d hd hd₁ 0
  calc
    _ ≤ ∑' x : Position, ENNReal.ofReal (M * F x) := by
      apply ENNReal.tsum_le_tsum
      intro x
      rw [← ofReal_norm, ← ENNReal.ofReal_mul
        (show 0 ≤ jetPositionWeight κ s ![0, x] from Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      let r := Real.sqrt (d * momentumNorm (rgIntegerDisplacement x))
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hweight : jetPositionWeight κ s ![0, x] ≤ Real.exp (κ * r) := by
        unfold jetPositionWeight
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hκ
        apply Real.sqrt_le_sqrt
        exact ((mul_le_mul_of_nonneg_left (diameter_pair x) hs).trans
          (mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs)).trans
            (mul_le_mul_of_nonneg_right hsd (by unfold momentumNorm; positivity))
      have hFourier := H d hd hd₁ c v₀ v₁ (-rgIntegerDisplacement x)
      have hNeg : momentumNorm (-rgIntegerDisplacement x) = momentumNorm (rgIntegerDisplacement x) := by
        unfold momentumNorm
        simp only [Prod.fst_neg, Prod.snd_neg, neg_sq]
      rw [hNeg] at hFourier
      calc
        _ ≤ Real.exp (κ * r) * (M * Real.exp (-a * r)) :=
          mul_le_mul hweight hFourier (norm_nonneg _) (Real.exp_nonneg _)
        _ = M * (Real.exp (κ * r) * Real.exp (-a * r)) := by ring
        _ = M * Real.exp ((κ - a) * r) := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ M * F x := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hcap hr])) hM
    _ = ENNReal.ofReal (∑' x : Position, M * F x) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hM (Real.exp_nonneg _))
        (hF.1.mul_left M)).symm
    _ ≤ _ := by
      rw [tsum_mul_left]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hF.2 hM).trans_eq ?_)
      dsimp only [M, W]
      field_simp [hd.ne'] <;> ring

/-- At every receiver after shell one the localized two-leg difference
has a quadratic gain in the original birth radius, at fixed degree
reserve and with the jets read on the very same raw input. -/
theorem preparedParentProjectionKernel_normAt_le (D : InfraredShellData) :
    ∃ cap C : ℝ, 0 < cap ∧ 0 < C ∧
      ∀ (l : ℕ), 2 ≤ l → ∀ (κ b : ℝ), 0 ≤ κ → κ ≤ cap →
      ∀ K : JetKernel chartCellFermi,
        let s := infraredScale D l
        (preparedParentProjectionKernel D l K).normAt κ b s ≤
          ENNReal.ofReal (C * b ^ 2 * radius l ^ 2 * ((K.localReadout s).magnitude : ℝ)) := by
  obtain ⟨cap, C, hc, hC, H⟩ := projectionMultiplier_weighted_row
  let A := max (2 * D.dStar.val) (Real.sqrt 2 * (2 * Real.pi / 3))
  have hA : 0 < A := (mul_pos (by norm_num : (0 : ℝ) < 2) D.dStar.property).trans_le (le_max_left _ _)
  let B := 2 * C * (A ^ 3 / D.dStar.val) * (4 + D.dStar.val)
  have hStarPos := D.dStar.property
  refine ⟨cap, B, hc, by dsimp only [B]; positivity, ?_⟩
  intro l hl κ b hκ hk K s
  let d := chartCellSamplingRadius D l
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hd : 0 < d := chartCellSamplingRadius_pos D l
  have hsd : s ≤ d := (by linarith only [hs] : s ≤ 2 * s).trans (le_max_left _ _)
  have hd₁ : d ≤ 1 := by
    have hp : (4 : ℝ) ≤ 2 ^ l := by
      exact (show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hl
    have hrt : Real.sqrt 2 < 3 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hStar := D.chart_radius
    have hPi := Real.pi_lt_four
    unfold d chartCellSamplingRadius
    rw [max_eq_left (show 1 ≤ l by omega)]
    apply max_le
    · change 2 * (D.dStar.val / (2 : ℝ) ^ l) ≤ 1
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hp, hStar, hPi]
    · apply (div_le_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right hrt.le (by positivity : 0 ≤ 2 * Real.pi / 3)
      nlinarith only [h, hp, hPi]
  have hdScale : d = A * radius l := by
    unfold d chartCellSamplingRadius infraredScale radius A
    rw [max_eq_left (show 1 ≤ l by omega), ← mul_div_assoc, max_div_div_right (by positivity)]
    rw [div_eq_mul_inv]
  have hsScale : s = D.dStar.val * radius l := by unfold s infraredScale radius; rw [div_eq_mul_inv]
  have hr : 0 < radius l := innerDefect_radius_pos l
  let v := K.localReadout s
  let m := (v.magnitude : ℝ)
  have hm : 0 ≤ m := NNReal.coe_nonneg _
  let c (w : Fin 2) := (s : ℂ) * v.nu w
  let X (w : Fin 2) := v.slope w 0 + v.slope w 1 - Complex.I * c w
  let Y (w : Fin 2) := v.slope w 0 - v.slope w 1
  have hν (w : Fin 2) : ‖v.nu w‖ ≤ m := by
    exact_mod_cast (Finset.le_sup (f := fun w => ‖v.nu w‖₊) (Finset.mem_univ w)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hv (w i : Fin 2) : ‖v.slope w i‖ ≤ m := by
    exact_mod_cast (Finset.le_sup (f := fun wi : Fin 2 × Fin 2 => ‖v.slope wi.1 wi.2‖₊)
      (Finset.mem_univ (w, i))).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hXY (w : Fin 2) : ‖X w‖ + ‖Y w‖ ≤ (4 + D.dStar.val) * m := by
    have ha := (norm_sub_le (v.slope w 0 + v.slope w 1) (Complex.I * c w)).trans
      (add_le_add (norm_add_le _ _) (le_of_eq (by rw [norm_mul, Complex.norm_I, one_mul])))
    have hb := norm_sub_le (v.slope w 0) (v.slope w 1)
    have hcw : ‖c w‖ ≤ D.dStar.val * m := by
      dsimp only [c]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      exact mul_le_mul (infraredScale_le_dStar D l) (hν w) (norm_nonneg _) D.dStar.property.le
    dsimp only [X, Y]
    nlinarith only [ha, hb, hcw, hv w 0, hv w 1]
  unfold preparedParentProjectionKernel
  refine (preparedParentQuadraticRow_normAt_le _ κ b s hs).trans ?_
  have hrow (w : Fin 2) :=
    (H d s κ hd hd₁ hs.le hsd hκ hk (c w) (v.slope w 0) (v.slope w 1)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hXY w) (by positivity : 0 ≤ C * d ^ 3)))
  refine (mul_le_mul_right (Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal (C * d ^ 3 * ((4 + D.dStar.val) * m))) (fun w _ => hrow w)) _).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Fin.sum_univ_two,
    ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal _ = ENNReal.ofReal (B * b ^ 2 * radius l ^ 2 * m)
  congr 1
  rw [hdScale, hsScale]
  dsimp only [B]
  field_simp [D.dStar.property.ne', hr.ne'] <;> ring

end TiltedIsing.Impl.Reference.GMT17Printed
