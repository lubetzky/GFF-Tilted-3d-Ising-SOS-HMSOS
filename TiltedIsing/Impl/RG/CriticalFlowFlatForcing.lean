-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowBackwardTails
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2SampledRestriction
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import TiltedIsing.Impl.RG.CriticalFlowPhysicalEstimate
import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import Mathlib.Tactic

/-! # Sharp forcing at the flat trial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- The common prescribed ratios and the three linear subtractions cancel
from a change of the initial endpoint. The mass component is converted to
the half-chart units of the sampled forcing. -/
private theorem packetFour_force_sub_eq_endpointChange
    (D : AdaptedInfraredCutoffData) (V U : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (hz : ∀ k, criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ)) k =
      ((criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)).z k : ℂ))
    (j : ℕ) :
    let Q := coefficientRgComplexHistoryOfReal H
    let z := criticalComplexScalarHistory D Q.lambda
    jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) -
      jetFlowLocalEncode (sourceSampledCausalCriticalBeta D U H j) =
      criticalComplexHalfChart (criticalComplexOutputReadout D Q V z false j -
        criticalComplexOutputReadout D Q U z false j) := by
  intro Q z
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  have hZ : z = fun k => (R.z k : ℂ) := funext hz
  let ζ k := 1 + (R.z (k + 1) : ℂ)
  let P := sourceCriticalPrescribedHistory H ζ
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
    R.z R.Z false
  let W (K : JetKernel D.shell.p) :=
    coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P) K (j + 1)
  let W' (K : JetKernel D.shell.p) :=
    (criticalComplexCanonicalUnrescaled D Q K (fun k => (R.z k : ℂ)) false j).normalize (ζ j)
  have hW (K) : W' K = W K :=
    criticalComplexSampledOutput_eq_of_realRatios D K H R.z R.z_zero j
  let s := infraredScale D.shell (j + 1)
  let sh := infraredScale Dh.shell (j + 1)
  have hs : sh = s / 2 := by
    dsimp only [sh, s, Dh]
    rw [criticalHalfCutoff_scale, infraredScale_succ D.shell (j + 1)]
  let inner (K : JetKernel D.shell.p) :=
    let B := K.localReadout sh
    jetFlowLocalEncode ⟨fun w => B.nu w - 2 * (P.localCoefficients j).nu w,
      fun w i => B.slope w i - (P.localCoefficients j).slope w i -
        (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ j,
      B.quartic - (P.localCoefficients j).quartic⟩
  let outer (K : JetKernel D.shell.p) := jetFlowLocalEncode (K.localReadout s)
  rw [hZ]
  change inner (W V) - inner (W U) = criticalComplexHalfChart (outer (W' V) - outer (W' U))
  rw [← hW V, ← hW U]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext w
    simp only [inner, outer, hs, jetFlowLocalEncode, Prod.fst_sub, Pi.sub_apply,
      criticalComplexHalfChart, Pi.smul_apply, smul_eq_mul, criticalComplexLocalReadout_halfScale_mass]
    ring
  · funext w a
    simp only [inner, outer, jetFlowLocalEncode, criticalComplexHalfChart, Prod.snd_sub,
      Prod.fst_sub, Pi.sub_apply, JetKernel.localReadout]
    ring
  · simp only [inner, outer, jetFlowLocalEncode, criticalComplexHalfChart, Prod.snd_sub,
      JetKernel.localReadout]
    ring

/-- Changing the endpoint contributes its short-memory size; evaluating the
remaining force at the actual flat amplitude gives the other two terms.
All constants precede the endpoint and the shell (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_sharpFlatForcing_of_trajectoryComparison
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) :
    ∃ S e₀ C κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < C ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (V : JetKernel D.shell.p) (e δ t : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ →
          δ ≤ e ^ 2 → |t| ≤ e →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          ∀ j, criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
            (sourceSampledCausalCriticalBeta D V (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤
             C * (δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2) := by
  obtain ⟨S₁, e₁, _, K, hS₁, he₁, _, hκ, hEndpoint⟩ :=
    physicalPacketFour_endpointForcing_on_member support hsupport κmax
  obtain ⟨S₂, e₂, _, hS₂, he₂, _, hRatio⟩ :=
    criticalReference_admissible_on_packetOneMember support hsupport
  obtain ⟨S₃, e₃, L, hS₃, he₃, hL, κ', ρ', hκ', hκ'max, hρ', hTwo⟩ :=
    physicalPacketFour_realTwoHistory_of_flatReference support hsupport κmax
      (physicalPacketFour_flatReferenceCancellation_of_trajectoryComparison support hsupport hTrajectory)
  let α := (3 * K.cS)⁻¹
  have hα : 0 < α := by dsimp only [α]; positivity [K.cS_pos]
  let e₄ := Real.sqrt (K.ε₀ / α)
  have he₄ : 0 < e₄ := Real.sqrt_pos.mpr (div_pos K.epsilon_pos hα)
  let C₀ := 2 * K.calculusMemoryConstant * α
  have hMem : 0 ≤ K.calculusMemoryConstant := (jetFlowConstants_calculusMemoryConstant_bounds K).1.le
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨min S₁ (min S₂ S₃), min e₁ (min e₂ (min e₃ e₄)), C₀ + 2 * L,
    K.κ, K.ρ, lt_min hS₁ (lt_min hS₂ hS₃), lt_min he₁ (lt_min he₂ (lt_min he₃ he₄)),
    add_pos_of_nonneg_of_pos hC₀ (mul_pos two_pos hL), K.κ_pos, hκ, K.rho_ge_one, ?_⟩
  intro W s b P hs i y D V e δ t he he₀ hδ hδe ht hTrim j
  simp only [le_min_iff] at hs he₀
  obtain ⟨hs₁, hs₂, hs₃⟩ := hs
  obtain ⟨he₁', he₂', he₃', he₄'⟩ := he₀
  let H := sourceCriticalHistoryOfCoordinates t 0
  let Q := coefficientRgComplexHistoryOfReal H
  let z := criticalComplexScalarHistory D Q.lambda
  let U := JetKernel.zero D.shell.p
  have hM : |t| + criticalFlowHistoryDecayConstant * ‖(0 : SourceCriticalCoordinates).2.2‖ ≤ e := by
    simpa using ht
  obtain ⟨hz, _, _⟩ := hRatio W s b P hs₂ i y t e 0 he he₂' hM
  have hH : SourceCriticalHistorySmall H e 0 :=
    sourceCriticalHistorySmall_of_coordinates le_rfl he.le (by simpa using ht) 0 (by simp)
  have hQ := coefficientRgComplexHistoryOfReal_inDomain_of_small le_rfl hH
  have hδK : α * δ ≤ K.ε₀ := by
    have h := pow_le_pow_left₀ he.le he₄' 2
    rw [show e₄ ^ 2 = K.ε₀ / α from Real.sq_sqrt (div_nonneg K.epsilon_pos.le hα.le)] at h
    calc
      _ ≤ α * (K.ε₀ / α) := mul_le_mul_of_nonneg_left (hδe.trans h) hα.le
      _ = _ := by field_simp
  have hTrim' : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * (α * δ)) := by
    convert hTrim using 2
    rw [← mul_assoc, show 3 * K.cS * α = 1 from mul_inv_cancel₀
      (mul_pos (by norm_num) K.cS_pos).ne', one_mul]
  have hEndpoint' := (hEndpoint W s b P hs₁ i y V Q z e (α * δ) he.le he₁'
    (mul_nonneg hα.le hδ) hδK hQ (fun k => (hz k).2.2.1.le) hTrim' j).1
  have hZerotrim :
      @JetKernel.trim (jetF54SamplingKernel D) _ U D.shell 0 = U :=
    @JetKernel.trim_eq_zero_of_onsite_quadratic_zeroJets (jetF54SamplingKernel D) _
      U (fun _ _ _ _ => rfl) (fun _ _ _ h => (h rfl).elim) D.shell 0
  have hAtZero : ∀ v : ℝ, 0 < v → v ≤ e → SourceCausalCriticalTwoHistory D U v 0 0 (2 * L) := by
    intro v hv hve
    have hb := hTwo W s b P hs₃ i y U v 0 hv (hve.trans he₃') le_rfl (sq_nonneg v)
      (by rw [hZerotrim, JetKernel.zero_normAt, ENNReal.ofReal_zero])
    have widen {H' : SourceCriticalHistory} (hH' : SourceCriticalHistorySmall H' v 0) :
        SourceCriticalHistorySmall H' v v :=
      ⟨hH'.1, hH'.2.1.trans (ENNReal.ofReal_le_ofReal hv.le),
        hH'.2.2.1.trans hv.le, le_rfl⟩
    let u := infraredScale (criticalHalfCutoff D).shell 0
    have hu : 0 ≤ u := (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
    refine ⟨fun H' hR hS => (hb.1 H' hR (widen hS)).trans ?_, ?_⟩
    · apply ENNReal.ofReal_le_ofReal
      change L * (0 + v * (v + u) + v ^ 2) ≤ 2 * L * (0 + v * (0 + u) + v ^ 2)
      calc
        _ ≤ L * (2 * (0 + v * (0 + u) + v ^ 2)) :=
          mul_le_mul_of_nonneg_left (by
            have h := mul_nonneg hv.le hu
            nlinarith only [h]) hL.le
        _ = _ := by ring
    · intro H' H'' hR hR' hS hS' hEq
      apply (hb.2 H' H'' hR hR' (widen hS) (widen hS') hEq).trans
      have hf : L * (v + u + 0 / v) ≤ 2 * L * (v + u + 0 / v) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hf) (sourceCriticalHistoryDistance H' H'')
  have hFlat := sourceCriticalFlatZeroEndpoint_le_of_uniformTwoHistory
    D he (mul_pos two_pos hL) ht hAtZero j
  have hScale : jetFlowDecay ≤ criticalTailRatio := by
    unfold jetFlowDecay criticalTailRatio criticalHistoryExponent
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hP := pow_le_pow_left₀ (show 0 ≤ jetFlowDecay from Real.rpow_nonneg (by norm_num) _) hScale j
  let K₁ := jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j)
  let K₂ := jetFlowLocalEncode (sourceSampledCausalCriticalBeta D U H j)
  have hSub : ‖K₁ - K₂‖ ≤ C₀ * δ * criticalTailRatio ^ j := by
    rw [show K₁ - K₂ = _ from packetFour_force_sub_eq_endpointChange D V U H
      (fun k => (hz k).1) j]
    let X := criticalComplexOutputReadout D Q V z false j - criticalComplexOutputReadout D Q U z false j
    have hHalf : ‖criticalComplexHalfChart X‖ ≤ 2 * ‖X‖ := by
      change max ‖(2 : ℂ) • X.1‖ ‖X.2‖ ≤ 2 * ‖X‖
      refine max_le ?_ ((norm_snd_le X).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)))
      calc
        _ ≤ ‖(2 : ℂ)‖ * ‖X.1‖ := norm_smul_le _ _
        _ = 2 * ‖X.1‖ := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_fst_le X) (by norm_num)
    apply hHalf.trans
    calc
      _ ≤ 2 * (K.calculusMemoryConstant * (α * δ) * jetFlowDecay ^ j) :=
        mul_le_mul_of_nonneg_left hEndpoint' (by norm_num)
      _ = C₀ * δ * jetFlowDecay ^ j := by dsimp only [C₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (mul_nonneg hC₀ hδ)
  have hw := (criticalFlowHistoryWeight_positive j).le
  have hTriangle : ‖K₁‖ ≤ ‖K₁ - K₂‖ + ‖K₂‖ := norm_le_norm_sub_add _ _
  calc
    _ ≤ criticalFlowHistoryWeight j * (‖K₁ - K₂‖ + ‖K₂‖) :=
      mul_le_mul_of_nonneg_left hTriangle hw
    _ ≤ C₀ * δ + (2 * L) * (infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2) := by
      rw [mul_add]
      refine add_le_add ?_ hFlat
      have h := mul_le_mul_of_nonneg_left hSub hw
      rwa [mul_left_comm, criticalFlowHistoryWeight_mul_ratio, mul_one] at h
    _ ≤ _ := by
      have hNonneg : 0 ≤ infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2 :=
        add_nonneg (mul_nonneg (div_pos (criticalHalfCutoff D).shell.dStar.property
          (by positivity)).le (abs_nonneg _)) (sq_nonneg _)
      have h₁ := mul_nonneg hC₀ hNonneg
      have h₂ := mul_nonneg (mul_nonneg two_pos.le hL.le) hδ
      nlinarith only [h₁, h₂]

end TiltedIsing.Impl.RG.Packet3
