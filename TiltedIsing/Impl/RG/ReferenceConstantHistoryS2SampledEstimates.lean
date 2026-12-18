-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2TerminalVariation
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2FlatDerivatives
public import TiltedIsing.Impl.RG.CoefficientRgComplexBetaCauchy
import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import Mathlib.Tactic

/-! # Weighted two-history estimates for the sampled forcing -/

public section

open Set Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Weighted size and two-history difference at a fixed incoming physical scale
(§5.4.2 [`sec:critical-flow`]). The forcing is a parameter so that the same bounds apply
before and after adding the terminal flat reference beta. -/
@[expose] noncomputable def CriticalSampledTwoHistoryBounds
    (B : SourceCriticalHistory → ℕ → JetFlowLocalVector) (s ε ρ δ C : ℝ) : Prop :=
  (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖B H j‖)) ≤
      ENNReal.ofReal (C * (δ + ε * (ρ + s) + ε ^ 2))) ∧
  ∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
    SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
    H.lambda 0 = H'.lambda 0 →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖B H j - B H' j‖)) ≤
      ENNReal.ofReal (C * (ε + s + δ / ε)) * sourceCriticalHistoryDistance H H'

/-- The terminal flat contribution in the quartic coordinate of the
sampled forcing (§5.4.2 [`sec:critical-flow`]). -/
@[expose] noncomputable def criticalSampledTerminalFlat
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (j : ℕ) :
    JetFlowLocalVector :=
  (0, 0, (normalizedPureReferenceBeta D (fun _ => H.lambda j) j : ℂ))

/-- The terminal-flat residual has the weighted size and difference bounds
of §5.4.2 [`sec:critical-flow`]. The complex bound and Cauchy direction are on the
sampled ordinary and reference outputs. The nonconstant reference
contribution uses the terminal telescope (§5.4.2 [`sec:critical-flow`]). -/
theorem criticalSampledResidual_twoHistory_of_complexBound
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (B : SourceCriticalHistory → ℕ → JetFlowLocalVector)
    {ε ρ δ A M : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hvariation :
      let v := fun (H : SourceCriticalHistory) j => normalizedPureReferenceBeta D H.lambda j -
        normalizedPureReferenceBeta D (fun _ => H.lambda j) j
      (∀ H, SourceCriticalHistorySmall H ε ρ → ∀ j,
        criticalFlowHistoryWeight j * |v H j| ≤ M * ε * ρ) ∧
      (∀ H H', SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
        H.lambda 0 = H'.lambda 0 → ∀ j,
        criticalFlowHistoryWeight j * |v H' j - v H j| ≤
          M * ε * (sourceCriticalHistoryDistance H H').toReal)) :
      let Q := coefficientRgComplexHistoryOfReal
      let N := sourceCriticalComplexNonreferenceBeta D V
      (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ → ∀ j,
        B H j = N (Q H) j + (0, 0, (normalizedPureReferenceBeta D H.lambda j : ℂ))) →
      (∀ U : SourceCriticalComplexHistory, U.InDomain (2 * ε) → ∀ j,
        ‖N U j‖ ≤ A * (δ + (2 * ε) ^ 2 + 2 * ε * D.shell.dStar.val) * criticalHistoryDecay ^ j) →
      (∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
        SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
        H.lambda 0 = H'.lambda 0 →
        let r := (sourceCriticalHistoryDistance H H').toReal
        0 < r → ∀ j, ∀ c ∈ segment ℝ (0 : ℂ) 1,
          DiffContOnCl ℂ (fun z => N (coefficientRgComplexHistoryLine (Q H) (Q H') z) j)
            (ball c (ε / (r + criticalFlowHistoryDecayConstant * r)))) →
      CriticalSampledTwoHistoryBounds (fun H j => B H j - criticalSampledTerminalFlat D H j)
        (infraredScale (criticalHalfCutoff D).shell 0) ε ρ δ
        (4 * A * (1 + criticalFlowHistoryDecayConstant) + M) := by
  intro Q N hreal hcomplex hAnalytic
  let d := criticalHalfCutoff D
  let c := criticalFlowHistoryDecayConstant
  let s := infraredScale d.shell 0
  let K := 4 * A * (1 + c) + M
  let v (H : SourceCriticalHistory) j := normalizedPureReferenceBeta D H.lambda j -
    normalizedPureReferenceBeta D (fun _ => H.lambda j) j
  let R (H : SourceCriticalHistory) j := B H j - criticalSampledTerminalFlat D H j
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hs : 0 ≤ s := (div_pos d.shell.dStar.property (by positivity)).le
  have hsD : D.shell.dStar.val = 2 * s := by
    dsimp only [s, d]
    rw [criticalHalfCutoff_scale, infraredScale_succ]
    simp [infraredScale]
    ring
  have hweight (j : ℕ) := (criticalFlowHistoryWeight_positive j).le
  have hdecay (j : ℕ) : criticalFlowHistoryWeight j * criticalHistoryDecay ^ j = 1 :=
    criticalFlowHistoryWeight_mul_ratio j
  obtain ⟨hsize, hdiff⟩ := hvariation
  let J (x : ℝ) : JetFlowLocalVector := (0, 0, (x : ℂ))
  have hJ (x : ℝ) : ‖J x‖ = |x| := by
    simp only [J, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs,
      max_eq_right (abs_nonneg x)]
  have hJsub (x y : ℝ) : J x - J y = J (x - y) := by simp [J]
  have hR {H} (hHr : SourceCriticalHistoryReal H) (hH : SourceCriticalHistorySmall H ε ρ) (j : ℕ) :
      R H j = N (Q H) j + J (v H j) := by
    change B H j - J (normalizedPureReferenceBeta D (fun _ => H.lambda j) j) = _
    rw [hreal H hHr hH j, add_sub_assoc, hJsub]
  constructor
  · intro H hHr hH
    apply iSup_le
    intro j
    apply ENNReal.ofReal_le_ofReal
    change criticalFlowHistoryWeight j * ‖R H j‖ ≤ K * _
    have hdom := coefficientRgComplexHistoryOfReal_inDomain_of_small hρ hH
    have hdom' : (Q H).InDomain (2 * ε) :=
      ⟨fun k => (hdom.1 k).trans (by linarith), fun k => (hdom.2 k).trans (by linarith)⟩
    have hN : criticalFlowHistoryWeight j * ‖N (Q H) j‖ ≤
        A * (δ + (2 * ε) ^ 2 + 2 * ε * D.shell.dStar.val) :=
      (mul_le_mul_of_nonneg_left (hcomplex _ hdom' j) (hweight j)).trans_eq
        (by rw [mul_left_comm, hdecay, mul_one])
    have hN' : δ + (2 * ε) ^ 2 + 2 * ε * D.shell.dStar.val ≤
        4 * (δ + ε * (ρ + s) + ε ^ 2) := by
      rw [hsD]
      nlinarith [mul_nonneg hε.le hρ]
    have hv : ε * ρ ≤ δ + ε * (ρ + s) + ε ^ 2 := by
      nlinarith [mul_nonneg hε.le hs, sq_nonneg ε]
    rw [hR hHr hH]
    calc
      _ ≤ criticalFlowHistoryWeight j * ‖N (Q H) j‖ +
          criticalFlowHistoryWeight j * |v H j| := by
        rw [← hJ, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hweight j)
      _ ≤ A * (δ + (2 * ε) ^ 2 + 2 * ε * D.shell.dStar.val) + M * ε * ρ :=
        add_le_add hN (hsize H hH j)
      _ ≤ K * (δ + ε * (ρ + s) + ε ^ 2) := by
        dsimp only [K]
        nlinarith only [mul_le_mul_of_nonneg_left hN' hA, mul_le_mul_of_nonneg_left hv hM,
          mul_nonneg (a := 4 * A * c) (by positivity)
            (show 0 ≤ δ + ε * (ρ + s) + ε ^ 2 by positivity)]
  · intro H H' hHr hHr' hH hH' h₀
    apply iSup_le
    intro j
    change ENNReal.ofReal (criticalFlowHistoryWeight j * ‖R H j - R H' j‖) ≤
      ENNReal.ofReal (K * (ε + s + δ / ε)) * sourceCriticalHistoryDistance H H'
    let r := (sourceCriticalHistoryDistance H H').toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    obtain ⟨hrfinite, hq, hl⟩ := coefficientRgComplexHistoryOfReal_direction_of_small hρ hH hH' h₀
    have hnonneg : 0 ≤ K * (ε + s + δ / ε) := by positivity
    rw [← ENNReal.ofReal_toReal hrfinite.ne, ← ENNReal.ofReal_mul hnonneg]
    apply ENNReal.ofReal_le_ofReal
    have hN : criticalFlowHistoryWeight j * ‖N (Q H') j - N (Q H) j‖ ≤
        A * (δ / ε + 4 * ε + 2 * D.shell.dStar.val) * (r + c * r) := by
      rcases eq_or_lt_of_le hr with hzero | hpos
      · have hEq : Q H' = Q H := by
          cases h₁ : Q H'
          cases h₂ : Q H
          rw [SourceCriticalComplexHistory.mk.injEq]
          refine ⟨funext fun k => sub_eq_zero.mp (norm_eq_zero.mp ?_),
            funext fun k => sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
          · have hi := hq k
            change criticalFlowHistoryWeight k * ‖(Q H').q k - (Q H).q k‖ ≤ r at hi
            rw [← hzero, h₁, h₂] at hi
            exact le_antisymm (nonpos_of_mul_nonpos_right hi (criticalFlowHistoryWeight_positive k))
              (norm_nonneg _)
          · have hi := hl k
            change ‖(Q H').lambda k - (Q H).lambda k‖ ≤ c * r at hi
            rw [← hzero, mul_zero, h₁, h₂] at hi
            exact le_antisymm hi (norm_nonneg _)
        simp [hEq, ← hzero]
      · have hCauchy := coefficientRgComplexNonreferenceBeta_twoHistory_of_complexBound
          D V (Q H) (Q H') j hε hr (mul_nonneg hc hr)
          (add_pos_of_pos_of_nonneg hpos (mul_nonneg hc hr))
          (coefficientRgComplexHistoryOfReal_inDomain_of_small hρ hH)
          (coefficientRgComplexHistoryOfReal_inDomain_of_small hρ hH')
          hq hl (hAnalytic H H' hHr hHr' hH hH' h₀ hpos j) (fun U hU => hcomplex U hU j)
        exact (mul_le_mul_of_nonneg_left hCauchy (hweight j)).trans_eq
          (by rw [mul_left_comm, hdecay, mul_one])
    rw [norm_sub_rev, hR hHr hH, hR hHr' hH', add_sub_add_comm, hJsub]
    have hN' : δ / ε + 4 * ε + 2 * D.shell.dStar.val ≤ 4 * (ε + s + δ / ε) := by
      rw [hsD]
      linarith [div_nonneg hδ hε.le]
    have hv : ε ≤ ε + s + δ / ε := by linarith [div_nonneg hδ hε.le]
    calc
      _ ≤ criticalFlowHistoryWeight j * ‖N (Q H') j - N (Q H) j‖ +
          criticalFlowHistoryWeight j * |v H' j - v H j| := by
        rw [← hJ, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hweight j)
      _ ≤ A * (δ / ε + 4 * ε + 2 * D.shell.dStar.val) * (r + c * r) + M * ε * r :=
        add_le_add hN (hdiff H H' hH hH' h₀ j)
      _ ≤ K * (ε + s + δ / ε) * r :=
        (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN' hA) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hM) hr)).trans_eq
          (by dsimp only [K]; ring)

private theorem sampledHistoryWeight_mul_decay_le_one (a : ℝ)
    (ha : criticalHistoryExponent ≤ a) (j : ℕ) :
    criticalFlowHistoryWeight j * (2 : ℝ) ^ (-a * j) ≤ 1 := by
  unfold criticalFlowHistoryWeight
  rw [← Real.rpow_natCast (2 ^ criticalHistoryExponent) j,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_zero (2 : ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  linarith

/-- Restore the terminal reference contribution using the S2 bound and its
real difference estimate (§5.4.2 [`sec:critical-flow`]). -/
theorem criticalSampledTwoHistory_of_residual_and_flatBounds
    (D : AdaptedInfraredCutoffData) (B : SourceCriticalHistory → ℕ → JetFlowLocalVector)
    {ε ρ δ A Cs Cd : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd)
    (hflat : ∀ t : ℝ, |t| ≤ ε → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤
        Cs * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j))
    (hdiff : ∀ j t t', |t| ≤ ε → |t'| ≤ ε →
      |normalizedPureReferenceBeta D (fun _ => t) j -
          normalizedPureReferenceBeta D (fun _ => t') j| ≤
        Cd * ε * |t - t'| * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j))
    (hres : CriticalSampledTwoHistoryBounds
      (fun H j => B H j - criticalSampledTerminalFlat D H j)
      (infraredScale (criticalHalfCutoff D).shell 0) ε ρ δ A) :
    CriticalSampledTwoHistoryBounds B (infraredScale (criticalHalfCutoff D).shell 0) ε ρ δ
      (A + max Cs (Cd * criticalFlowHistoryDecayConstant)) := by
  let d := criticalHalfCutoff D
  let size := δ + ε * (ρ + infraredScale d.shell 0) + ε ^ 2
  let lip := ε + infraredScale d.shell 0 + δ / ε
  let f := fun j t => normalizedPureReferenceBeta D (fun _ => t) j
  let Q := criticalSampledTerminalFlat D
  let R := fun H j => B H j - Q H j
  let c := criticalFlowHistoryDecayConstant
  let C := max Cs (Cd * c)
  have hC : 0 ≤ C := hCs.trans (le_max_left _ _)
  have hs : 0 ≤ infraredScale d.shell 0 := (div_pos d.shell.dStar.property (by positivity)).le
  have hsq : ε ^ 2 ≤ size := le_add_of_nonneg_left (by positivity)
  have hlip : ε ≤ lip := (le_add_of_nonneg_right hs).trans
    (le_add_of_nonneg_right (div_nonneg hδ hε.le))
  have hw (j : ℕ) : 0 ≤ criticalFlowHistoryWeight j := by unfold criticalFlowHistoryWeight; positivity
  have hsplit (H : SourceCriticalHistory) (j : ℕ) : B H j = R H j + Q H j :=
    (sub_add_cancel (B H j) (Q H j)).symm
  constructor
  · intro H hreal hsmall
    apply iSup_le
    intro j
    apply ENNReal.ofReal_le_ofReal
    have hQ : ‖Q H j‖ = |f j (H.lambda j)| := by
      simp [Q, f, criticalSampledTerminalFlat, Prod.norm_def, Complex.norm_real]
    have hf := hflat (H.lambda j) (hsmall.1 j) j
    change |f j (H.lambda j)| ≤ _ at hf
    change criticalFlowHistoryWeight j * ‖B H j‖ ≤ (A + C) * size
    calc
      _ ≤ criticalFlowHistoryWeight j * (‖R H j‖ + ‖Q H j‖) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j)
      _ ≤ A * size + C * size := by
        rw [mul_add]
        apply add_le_add
        · have hh := (le_iSup (fun i => ENNReal.ofReal (criticalFlowHistoryWeight i * ‖R H i‖)) j).trans
            (hres.1 H hreal hsmall)
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A * size)).mp hh
        · rw [hQ]
          calc
            _ ≤ criticalFlowHistoryWeight j * (Cs * |H.lambda j| ^ 2 *
                (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) := mul_le_mul_of_nonneg_left hf (hw j)
            _ = (Cs * |H.lambda j| ^ 2) *
                (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) := by ring
            _ ≤ Cs * |H.lambda j| ^ 2 := mul_le_of_le_one_right (by positivity)
              (sampledHistoryWeight_mul_decay_le_one _ (by norm_num [criticalHistoryExponent]) j)
            _ ≤ C * size :=
              mul_le_mul (le_max_left _ _) ((pow_le_pow_left₀ (abs_nonneg _) (hsmall.1 j) 2).trans hsq)
                (sq_nonneg _) hC
      _ = _ := by ring
  · intro H H' hreal hreal' hsmall hsmall' h₀
    apply iSup_le
    intro j
    change ENNReal.ofReal (criticalFlowHistoryWeight j * ‖B H j - B H' j‖) ≤
      ENNReal.ofReal ((A + C) * lip) * sourceCriticalHistoryDistance H H'
    have hQ : ‖Q H j - Q H' j‖ = |f j (H.lambda j) - f j (H'.lambda j)| := by
      simp [Q, f, criticalSampledTerminalFlat, Prod.norm_def, ← Complex.ofReal_sub, Complex.norm_real]
    have hf := hdiff j (H.lambda j) (H'.lambda j) (hsmall.1 j) (hsmall'.1 j)
    change |f j (H.lambda j) - f j (H'.lambda j)| ≤ _ at hf
    have hQ' : criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖ ≤
        (Cd * ε) * |H.lambda j - H'.lambda j| := by
      rw [hQ]
      calc
        _ ≤ criticalFlowHistoryWeight j * _ := mul_le_mul_of_nonneg_left hf (hw j)
        _ = (Cd * ε * |H.lambda j - H'.lambda j|) *
            (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (sampledHistoryWeight_mul_decay_le_one _ (by norm_num [criticalHistoryExponent]) j)
    obtain ⟨hd, _, hl⟩ := coefficientRgComplexHistoryOfReal_direction_of_small hρ hsmall hsmall' h₀
    have hterminal : ENNReal.ofReal |H.lambda j - H'.lambda j| ≤
        ENNReal.ofReal c * sourceCriticalHistoryDistance H H' := by
      have h := hl j
      change ‖(H'.lambda j : ℂ) - (H.lambda j : ℂ)‖ ≤
        c * (sourceCriticalHistoryDistance H H').toReal at h
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
      rw [← ENNReal.ofReal_toReal hd.ne, ← ENNReal.ofReal_mul
        (show 0 ≤ c from inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le))]
      exact ENNReal.ofReal_le_ofReal h
    have hQdist : ENNReal.ofReal (criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖) ≤
        ENNReal.ofReal (C * lip) * sourceCriticalHistoryDistance H H' := by
      refine (ENNReal.ofReal_le_ofReal hQ').trans ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Cd * ε)]
      refine (mul_le_mul_right hterminal _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cd * ε)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      calc
        Cd * ε * c = (Cd * c) * ε := by ring
        _ ≤ C * lip := mul_le_mul (le_max_right _ _) hlip hε.le hC
    have he : B H j - B H' j = (R H j - R H' j) + (Q H j - Q H' j) := by
      rw [hsplit H, hsplit H']
      abel
    calc
      _ ≤ ENNReal.ofReal (criticalFlowHistoryWeight j * ‖R H j - R H' j‖) +
          ENNReal.ofReal (criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (hw j) (norm_nonneg _))
          (mul_nonneg (hw j) (norm_nonneg _)), ← mul_add, he]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j))
      _ ≤ ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H' +
          ENNReal.ofReal (C * lip) * sourceCriticalHistoryDistance H H' :=
        add_le_add ((le_iSup (fun i => ENNReal.ofReal
          (criticalFlowHistoryWeight i * ‖R H i - R H' i‖)) j).trans
            (hres.2 H H' hreal hreal' hsmall hsmall' h₀)) hQdist
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC (hε.le.trans hlip)),
          ← add_mul]

end TiltedIsing.Impl.RG
