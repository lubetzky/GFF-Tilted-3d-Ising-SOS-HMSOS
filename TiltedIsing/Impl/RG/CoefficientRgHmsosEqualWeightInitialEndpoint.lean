-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexInitialEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightNonreferenceBeta
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
import Mathlib.Tactic

/-! # The physical initial endpoint estimate at common calculus constants -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped ENNReal

private theorem complexEndpoint_magnitude_le
    (H : SourceCriticalComplexHistory) (i : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hH : H.InDomain e) :
    ((⟨fun w => (H.q i).1 w / 2, (H.q i).2, H.lambda i⟩ :
      JetLocalCoefficients).magnitude : ℝ) ≤ e := by
  have hbase : 1 ≤ (2 : ℝ) ^ criticalHistoryExponent := Real.one_le_rpow (by norm_num)
    (by norm_num [criticalHistoryExponent])
  have hwt : 1 ≤ criticalFlowHistoryWeight i := one_le_pow₀ hbase
  have hq : ‖H.q i‖ ≤ e := calc
    ‖H.q i‖ = 1 * ‖H.q i‖ := (one_mul _).symm
    _ ≤ criticalFlowHistoryWeight i * ‖H.q i‖ := mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
    _ ≤ e := hH.1 i
  let E : NNReal := ⟨e, he⟩
  change _ ≤ E.val
  apply NNReal.coe_le_coe.mpr
  unfold JetLocalCoefficients.magnitude
  apply max_le
  · apply max_le
    · apply Finset.sup_le
      intro w _
      change ‖(H.q i).1 w / 2‖ ≤ e
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hw : ‖(H.q i).1 w‖ ≤ ‖H.q i‖ := (norm_le_pi_norm _ _).trans (le_max_left _ _)
      linarith
    · apply Finset.sup_le
      intro wa _
      change ‖(H.q i).2 wa.1 wa.2‖ ≤ e
      exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans ((le_max_right _ _).trans hq))
  · exact hH.2 i

/-- The initial-endpoint comparison on the physical equal-weight chart
requires only the initial trimmed norm bound. The ordinary shell
control and the common complex scalar ratios are supplied by the same
chart (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem hmsosEqualWeight_initialEndpoint_le_of_trimBound
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights))
    (κmax : {u : ℝ // 0 < u} := ⟨1, one_pos⟩) :
    ∃ (C : JetFlowConstants) (S r : ℝ), 0 < S ∧ 0 < r ∧ C.κ ≤ κmax.val ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          ∀ (V : JetKernel D.shell.p) (H : SourceCriticalComplexHistory) (e δ : ℝ),
            0 ≤ e → e ≤ r → 0 ≤ δ → δ ≤ C.ε₀ → H.InDomain e →
            (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt
              C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
            ∀ j,
              let z := criticalComplexScalarHistory D H.lambda
              ‖criticalComplexOutputReadout D H V z false j -
                criticalComplexOutputReadout D H (JetKernel.zero D.shell.p) z false j‖ ≤
                  C.calculusMemoryConstant * (δ * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j) := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨α, S, κ₀, c₁, Γ, _, r₀, B, hα, hS, hκ₀, hc₁, hΓ, _, hr₀, hB, hchart⟩ :=
    hmsosEqualWeight_smallOuterComplexShells_of_witness W
  obtain ⟨κ₁, hκ₁, hchoose⟩ := jetFlow_choose_calculus_constants
  let κ := min κ₀ (min κ₁ κmax.val)
  obtain ⟨C, hκ, hc, hG, bounds⟩ := hchoose
    ⟨κ, lt_min hκ₀ (lt_min hκ₁ κmax.property)⟩
    ((min_le_right _ _).trans (min_le_left _ _)) c₁ Γ hc₁ hΓ
  have hκmax : C.κ ≤ κmax.val := by
    rw [hκ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let b := min α C.ε₀
  let r := min (min r₀ C.ε₀) (Real.sqrt (b / B))
  have hb₀ : 0 < b := lt_min hα C.epsilon_pos
  refine ⟨C, S, r, hS, lt_min (lt_min hr₀ C.epsilon_pos) (Real.sqrt_pos.mpr (div_pos hb₀ hB)),
    hκmax, bounds, ?_⟩
  intro c A hW hb hs y D P hscale hsymbol hmap hchi V H e δ he her hδ hδC hH hV j z
  obtain ⟨hscalar, hshell⟩ := hchart A hW hb hs y D hscale hsymbol hmap hchi
  have heC : e ≤ C.ε₀ := her.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hz i : ‖z i‖ ≤ b := by
    refine (hscalar H.lambda e he (her.trans ((min_le_left _ _).trans (min_le_left _ _))) hH.2 i).trans ?_
    have hh := pow_le_pow_left₀ he (her.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (div_nonneg hb₀.le hB.le)] at hh
    exact (mul_le_mul_of_nonneg_left hh hB.le).trans_eq (by field_simp)
  have hκ' : C.κ ≤ κ₀ := by rw [hκ]; exact min_le_left _ _
  have hS' i (_ : i ≤ j) : JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z false i))
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ := by
    rw [hc, hG]
    let T := Classical.choice (hshell z (fun k => (hz k).trans (min_le_left _ _)) i).1.1.2
    exact Classical.choice (coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le hκ')
  have hn := coefficientRgComplexInitialEndpoint_le_of_sampledBounds C bounds D V H z j
    hδ hδC hV (fun i _ => (complexEndpoint_magnitude_le H i e he hH).trans heC)
    (fun i _ => (hz i).trans (min_le_right _ _)) hS'
  have hdec : jetFlowDecay ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [← mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hdec j)
    (mul_nonneg (jetFlowConstants_calculusMemoryConstant_bounds C).1.le hδ))

/-- On the physical equal-weight chart, the sampled nonreference beta
estimate follows from one initial norm and the residual quadratic and
reference-symbol comparisons. The same normalization is used throughout
(Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem hmsosEqualWeight_nonreferenceBeta_le_of_trimBound_and_residualBounds
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights))
    (Cq : ℝ := 0) (κmax : {u : ℝ // 0 < u} := ⟨1, one_pos⟩) :
    ∃ (K : JetFlowConstants) (S r C B : ℝ), 0 < S ∧ 0 < r ∧ 0 < C ∧ 0 < B ∧ K.κ ≤ κmax.val ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler K ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          ∀ (V : JetKernel D.shell.p) (H : SourceCriticalComplexHistory) (e δ : ℝ),
            0 ≤ e → e ≤ r → 0 ≤ δ → δ ≤ K.ε₀ → H.InDomain e →
            (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt
              K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) →
            CoefficientRgComplexBetaResidualBoundsAt D H e (max K.calculusMemoryConstant Cq) →
            ∀ j, let a := (2 : ℝ) ^ (-(3 / 4 : ℝ))
              ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
                C * (δ * a ^ j + e * ∑ k ∈ Finset.range (j + 1),
                  a ^ (j - k) * (‖H.q k‖ + A.s.val * (2 / 3 : ℝ) ^ k)) + B * e ^ 2 * ‖H.q j‖ := by
  obtain ⟨K, S₀, r₀, hS₀, hr₀, hκ, hcalculus, hinit⟩ :=
    hmsosEqualWeight_initialEndpoint_le_of_trimBound W κmax
  obtain ⟨S₁, r₁, C, B, hS₁, hr₁, hC, hB, hbeta⟩ :=
    hmsosEqualWeight_nonreferenceBeta_le_of_endpointBounds W (max K.calculusMemoryConstant Cq)
  refine ⟨K, min S₀ S₁, min r₀ r₁, C, B, lt_min hS₀ hS₁, lt_min hr₀ hr₁, hC, hB, hκ, hcalculus, ?_⟩
  intro c A hW hb hs y D P hscale hsymbol hmap hchi V H e δ he her hδ hδK hH hV hR
  exact hbeta A hW hb (hs.trans (min_le_right _ _)) y D hscale hsymbol hmap hchi V H e δ he
    (her.trans (min_le_right _ _)) hδ hH.2
    ⟨hR, fun j => (hinit A hW hb (hs.trans (min_le_left _ _)) y D hscale hsymbol hmap hchi
      V H e δ he (her.trans (min_le_left _ _)) hδ hδK hH hV j).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg hδ (pow_nonneg (Real.rpow_nonneg (by norm_num) _) j)))⟩

private theorem curvatureRatio_le_historyDecay : (2 / 3 : ℝ) ≤ criticalHistoryDecay := by
  have h : criticalHistoryDecay = (1 / 2 : ℝ) ^ (8 : ℝ)⁻¹ := by
    unfold criticalHistoryDecay criticalHistoryExponent
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h, Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 8)]
  norm_num [← Real.rpow_natCast]

/-- The complex nonreference bound with a common history radius on the
equal-weight chart. The curvature and initial short-memory estimates
are summed in the same dyadic weight used in the two-history argument
(§5.4.2 [`sec:critical-flow`]). -/
theorem hmsosEqualWeight_nonreferenceBeta_decay_of_trimBound_and_residualBounds
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights))
    (Cq : ℝ := 0) (κmax : {u : ℝ // 0 < u} := ⟨1, one_pos⟩) :
    ∃ (K : JetFlowConstants) (S r C : ℝ), 0 < S ∧ 0 < r ∧ 0 < C ∧ K.κ ≤ κmax.val ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler K ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          ∀ (V : JetKernel D.shell.p) (H : SourceCriticalComplexHistory) (e δ : ℝ),
            0 ≤ e → e ≤ r → 0 ≤ δ → δ ≤ K.ε₀ → H.InDomain e →
            (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt
              K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) →
            CoefficientRgComplexBetaResidualBoundsAt D H e (max K.calculusMemoryConstant Cq) →
            ∀ j, ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
              C * (δ + e ^ 2 + e * A.s.val) * criticalHistoryDecay ^ j := by
  obtain ⟨K, S, r, C₀, B, hS, hr, hC, hB, hκ, hcalculus, hβ⟩ :=
    hmsosEqualWeight_nonreferenceBeta_le_of_trimBound_and_residualBounds W Cq κmax
  let a : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let b := criticalHistoryDecay
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hab : a < b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by norm_num [criticalHistoryExponent] : -(3 / 4 : ℝ) < -criticalHistoryExponent)
  let C := C₀ + C₀ * (1 + 1) * (1 - a / b)⁻¹ + B * 1
  have hgap : 0 < 1 - a / b := sub_pos.mpr ((div_lt_one hb).mpr hab)
  have hC' : 0 < C := by dsimp only [C]; positivity
  refine ⟨K, S, min r 1, C, hS, lt_min hr zero_lt_one, hC', hκ, hcalculus, ?_⟩
  intro c A hW hA hs y D P hscale hsymbol hmap hchi V H e δ he her hδ hδK hH hV hR
  have hu k : ‖H.q k‖ ≤ 1 * e * b ^ k := by
    change _ ≤ 1 * e * criticalHistoryDecay ^ k
    rw [one_mul, criticalHistoryDecay_pow, ← div_eq_mul_inv]
    have hw : 0 < criticalFlowHistoryWeight k := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
    exact (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hH.1 k)
  let d k := A.s.val * (2 / 3 : ℝ) ^ k
  have hd k : d k ≤ A.s.val * b ^ k := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) curvatureRatio_le_historyDecay k) A.s.property.le
  exact criticalBeta_complexBound_of_comparison (sourceCriticalComplexNonreferenceBeta D V H)
    (fun k => ‖H.q k‖) d a b 1 e δ A.s.val C₀ B
    (Real.rpow_nonneg (by norm_num) _) hb hab (by norm_num) he (her.trans (min_le_right _ _))
    hδ A.s.property.le hC.le hB.le hu hd
    (hβ A hW hA hs y D hscale hsymbol hmap hchi V H e δ he
      (her.trans (min_le_left _ _)) hδ hδK hH hV hR)

end TiltedIsing.Impl.RG
