-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowResizedTwoHistory
public import TiltedIsing.Impl.RG.CriticalFlowPairedHistory
import TiltedIsing.Impl.RG.CriticalFlowReference
import all TiltedIsing.Impl.RG.CriticalFlowFlatForcing
import Mathlib.Tactic

/-! # The fixed point and sharp estimate on resized native charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal Topology

/-- The physical native reference admits the ratios of every real trial with
small weighted quartic increments. Constants precede the packet member
and the depth. The trial uses the quartic reconstructed from its free
increment coordinate (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem criticalReference_admissible_on_resizes
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (t ε : ℝ) (x : SourceCriticalCoordinates),
          0 < ε → ε ≤ r →
          let M := |t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖
          M ≤ ε →
          let H := sourceCriticalHistoryOfCoordinates t x
          let z := criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ))
          let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
          (∀ k, z k = (R.z k : ℂ) ∧ ‖z k‖ ≤ C * M ^ 2 ∧
            ‖z k‖ < ε ∧ ‖z k‖ < 1 / 96 ∧ 1 + z k ≠ 0) ∧
          (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ C * M ^ 2 := by
  obtain ⟨S, m, K, hS, hm, _, hChart⟩ := packetFour_referenceShellBounds_on_resizes support hsupport
  let Charts := {D : AdaptedInfraredCutoffData //
    m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
    ∀ (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds D k K.κ K.c₁ K.cΓ (criticalComplexShells D z true k)}
  obtain ⟨r, C, hr, hC, hAdmit⟩ :=
    criticalReference_admissible_of_shellBounds (Subtype.val : Charts → AdaptedInfraredCutoffData)
      K.κ_pos K.c₁_pos K.cΓ_pos hm (fun D => D.property.1) (fun D => D.property.2)
  refine ⟨S, r, C, hS, hr, hC, ?_⟩
  intro W s b P hs i y base cut hcut D t ε x hε hεr M hM
  let a : Charts := ⟨D, hChart W s b P hs i y cut hcut⟩
  have hDecay : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hM₀ : 0 ≤ M := add_nonneg (abs_nonneg t) (mul_nonneg hDecay (norm_nonneg _))
  exact hAdmit a (sourceCriticalHistoryOfCoordinates t x).lambda ε M hε hεr hM₀ hM
    (criticalHistoryQuartic_abs_le t x.2.2)

/-- Choose the contraction and reference admissibility radii before the
 member and depth. The backward-tail solution on each native chart
has the prescribed real quartic and is unique in the same weighted ball.
The last norm inequality transfers the forcing on the flat input to this
same solution (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_backwardTails_on_resizes_of_proposition10
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support)
    (κmax : {x : ℝ // 0 < x}) (hPrinted : GMT17Proposition10Input) :
    ∃ S e₀ c C κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < c ∧ 0 < C ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (V : JetKernel D.shell.p), V.PhysicalReal →
          ∀ (e δ t : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 → |t| ≤ c * e →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          let B := sourceSampledCausalCriticalBeta D V
          ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ c * e ∧
            SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
            SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
            (∀ x' : SourceCriticalCoordinates, ‖x'‖ ≤ c * e →
              SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
              SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x') → x' = x) ∧
            (let H := sourceCriticalHistoryOfCoordinates t x
             let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
             let z := criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ))
             (∀ k, z k = (R.z k : ℂ) ∧ ‖z k‖ ≤ C * (|t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖) ^ 2 ∧
               ‖z k‖ < e ∧ ‖z k‖ < 1 / 96 ∧ 1 + z k ≠ 0) ∧
             (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ C * (|t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖) ^ 2) ∧
            ∀ M : ℝ, (∀ j, criticalFlowHistoryWeight j *
                ‖jetFlowLocalEncode (B (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤ M) →
              ‖x‖ ≤ 2 * (criticalTailConstant * M) := by
  obtain ⟨S₁, e₁, L, hS₁, he₁, hL, κ, ρ, hκ, hκmax, hρ, hTwo⟩ :=
    physicalPacketFour_realTwoHistory_on_resizes_of_proposition10 E support hsupport κmax hPrinted
  obtain ⟨c, hc, S₂, hS₂, e₂, he₂, _, hThreshold⟩ :=
    sourceCriticalFlow_thresholds_from_force_constant (show 0 < 2 * L by positivity)
  obtain ⟨S₃, e₃, C, hS₃, he₃, hC, hRatios⟩ :=
    criticalReference_admissible_on_resizes support hsupport
  refine ⟨min S₁ (min S₂ S₃), min e₁ (min e₂ e₃), c, C, κ, ρ,
    lt_min hS₁ (lt_min hS₂ hS₃), lt_min he₁ (lt_min he₂ he₃),
    hc, hC, hκ, hκmax, hρ, ?_⟩
  intro W s b P hs i y base cut hcut D V hV e δ t he he₀ hδ hδe ht hTrim B
  simp only [le_min_iff] at hs he₀
  obtain ⟨hs₁, hs₂, hs₃⟩ := hs
  obtain ⟨he₁', he₂', he₃'⟩ := he₀
  let u := infraredScale (criticalHalfCutoff D).shell 0
  have hu : u = cut.val / 2 := by
    rw [show u = _ from criticalHalfCutoff_scale D 0, infraredScale_succ]
    change cut.val / (2 : ℝ) ^ (0 : ℕ) / 2 = _
    rw [pow_zero, div_one]
  have hu₀ : 0 ≤ u := by rw [hu]; positivity [cut.property]
  have hcut' : cut.val ≤ s.val := by
    refine hcut.trans ?_
    change (P.O i y).shell.dStar.val / 2 ≤ s.val
    have hOuter : (P.O i y).shell.dStar = s := (P.chart i y).1
    rw [hOuter]
    linarith only [s.property]
  have hus : u ≤ S₂ := by rw [hu]; linarith only [hcut'.trans hs₂, cut.property]
  obtain ⟨hr, hre, ht', hsize, hlip⟩ := hThreshold u e δ t
    hu₀ hus he he₂' hδ hδe ht
  have hTwo' := hTwo W s b P hs₁ i y cut hcut V e δ he he₁' hδ hδe hTrim
  have widen {H : SourceCriticalHistory} (hH : SourceCriticalHistorySmall H e (c * e)) :
      SourceCriticalHistorySmall H e e :=
    ⟨hH.1, hH.2.1.trans (ENNReal.ofReal_le_ofReal hre), hH.2.2.1.trans hre, le_rfl⟩
  have hSmall : SourceCausalCriticalTwoHistory D V e (c * e) δ (2 * L) := by
    refine ⟨fun H hReal hH => (hTwo'.1 H hReal (widen hH)).trans ?_, ?_⟩
    · apply ENNReal.ofReal_le_ofReal
      change L * (δ + e * (e + u) + e ^ 2) ≤ 2 * L * (δ + e * (c * e + u) + e ^ 2)
      have h₁ := mul_nonneg he.le hu₀
      have h₂ := mul_nonneg he.le hr
      have h₃ : δ + e * (e + u) + e ^ 2 ≤ 2 * (δ + e * (c * e + u) + e ^ 2) := by
        nlinarith only [hδ, h₁, h₂]
      calc
        _ ≤ L * (2 * (δ + e * (c * e + u) + e ^ 2)) :=
          mul_le_mul_of_nonneg_left h₃ hL.le
        _ = _ := by ring
    · intro H H' hReal hReal' hH hH' hInitial
      refine (hTwo'.2 H H' hReal hReal' (widen hH) (widen hH') hInitial).trans ?_
      have hf : L * (e + u + δ / e) ≤ 2 * L * (e + u + δ / e) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hf) (sourceCriticalHistoryDistance H H')
  obtain ⟨x, hx, hxReal, hxStep, hUnique, hForce⟩ :=
    sourceCriticalFlow_existsUnique_of_twoHistory D V hV he hr hre (by positivity) hδ ht'
      hSmall hsize hlip
  have hDecay : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hM : |t| + criticalFlowHistoryDecayConstant * ‖x.2.2‖ ≤ e :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (((le_max_right _ _).trans (le_max_right _ _)).trans hx) hDecay)).trans ht'
  obtain ⟨hz, hZ, hRatio⟩ := hRatios W s b P hs₃ i y cut hcut t e x he he₃' hM
  exact ⟨x, hx, hxReal, hxStep, hUnique, ⟨hz, hZ, hRatio⟩, hForce⟩

/-- Changing the endpoint contributes its short-memory size; evaluating the
remaining force at the actual flat amplitude gives the other two terms.
All constants precede the endpoint and the shell (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_sharpFlatForcing_on_resizes_of_proposition10
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support)
    (κmax : {x : ℝ // 0 < x}) (hPrinted : GMT17Proposition10Input) :
    ∃ S e₀ C κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < C ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (V : JetKernel D.shell.p) (e δ t : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ →
          δ ≤ e ^ 2 → |t| ≤ e →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          ∀ j, criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
            (sourceSampledCausalCriticalBeta D V (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤
             C * (δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2) := by
  obtain ⟨S₁, e₁, _, K, hS₁, he₁, _, hκ, hEndpoint⟩ :=
    physicalPacketFour_endpointForcing_on_resizes support hsupport κmax
  obtain ⟨S₂, e₂, _, hS₂, he₂, _, hRatio⟩ :=
    criticalReference_admissible_on_resizes support hsupport
  obtain ⟨S₃, e₃, L, hS₃, he₃, hL, κ', ρ', hκ', hκ'max, hρ', hTwo⟩ :=
    physicalPacketFour_realTwoHistory_on_resizes_of_proposition10 E support hsupport κmax hPrinted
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
  intro W s b P hs i y base cut hcut D V e δ t he he₀ hδ hδe ht hTrim j
  simp only [le_min_iff] at hs he₀
  obtain ⟨hs₁, hs₂, hs₃⟩ := hs
  obtain ⟨he₁', he₂', he₃', he₄'⟩ := he₀
  let H := sourceCriticalHistoryOfCoordinates t 0
  let Q := coefficientRgComplexHistoryOfReal H
  let z := criticalComplexScalarHistory D Q.lambda
  let U := JetKernel.zero D.shell.p
  have hM : |t| + criticalFlowHistoryDecayConstant * ‖(0 : SourceCriticalCoordinates).2.2‖ ≤ e := by
    simpa using ht
  obtain ⟨hz, _, _⟩ := hRatio W s b P hs₂ i y cut hcut t e 0 he he₂' hM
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
  have hEndpoint' := (hEndpoint W s b P hs₁ i y cut hcut V Q z e (α * δ) he.le he₁'
    (mul_nonneg hα.le hδ) hδK hQ (fun k => (hz k).2.2.1.le) hTrim' j).1
  have hZerotrim :
      @JetKernel.trim (jetF54SamplingKernel D) _ U D.shell 0 = U :=
    @JetKernel.trim_eq_zero_of_onsite_quadratic_zeroJets (jetF54SamplingKernel D) _
      U (fun _ _ _ _ => rfl) (fun _ _ _ h => (h rfl).elim) D.shell 0
  have hAtZero : ∀ v : ℝ, 0 < v → v ≤ e → SourceCausalCriticalTwoHistory D U v 0 0 (2 * L) := by
    intro v hv hve
    have hb := hTwo W s b P hs₃ i y cut hcut U v 0 hv (hve.trans he₃') le_rfl (sq_nonneg v)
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

private theorem packetFour_resizedTrimNorm_le_of_weights_le {p : Fin 2 → ℝ × ℝ}
    (V : JetKernel p) {s κ κ' ρ ρ' : ℝ} (hs : 0 ≤ s)
    (hκ : κ ≤ κ') (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') :
    V.normAt κ ρ s ≤ V.normAt κ' ρ' s := by
  refine (V.normAt_le_of_spatialWeight_le (ρ := ρ) hs hκ).trans ?_
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro n
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρ' _) (Real.rpow_nonneg hs _))) le_rfl

/-- On each supplied native chart the real paired history is determined
by the backward tails. Its mass, slope, and quartic-increment coordinates
have the sharp flat-forcing size. The same history gives the limiting
quartic and the all-depth reference ratios (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]).
The projected endpoint budget is on the actual trim of the supplied
endpoint; the scale, activity and norm constants precede the member. -/
theorem physicalPacketFour_pairedHistory_on_resizes_of_proposition10
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support)
    (κmax : {x : ℝ // 0 < x}) (hPrinted : GMT17Proposition10Input) :
    ∃ S e₀ c C κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < c ∧ 0 < C ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (V : JetKernel D.shell.p), V.PhysicalReal →
          ∀ (e δ t : ℝ), 0 < e → e ≤ e₀ → 0 ≤ δ → δ ≤ e ^ 2 → |t| ≤ c * e →
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          let B := sourceSampledCausalCriticalBeta D V
          let a := δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2
          ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ c * e ∧ ‖x‖ ≤ C * a ∧
            SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
            SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
            (∀ x' : SourceCriticalCoordinates, ‖x'‖ ≤ c * e →
              SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
              SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x') → x' = x) ∧
            (∃ l : ℝ, Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
              Tendsto (criticalHistoryQuartic t x.2.2) atTop (𝓝 l) ∧
              (∀ j, ‖criticalHistoryQuadratic x j‖ +
                |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| +
                |criticalHistoryQuartic t x.2.2 j - l| ≤ C * a * criticalTailRatio ^ j) ∧
              |l - t| ≤ C * a) ∧
            (let H := sourceCriticalHistoryOfCoordinates t x
             let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
             let z := criticalComplexScalarHistory D (fun k => (H.lambda k : ℂ))
             (∀ k, z k = (R.z k : ℂ) ∧ ‖z k‖ ≤ C * (|t| + a) ^ 2 ∧
               ‖z k‖ < e ∧ ‖z k‖ < 1 / 96 ∧ 1 + z k ≠ 0) ∧
             (∀ k, 0 < R.Z k) ∧ ∀ k, |R.Z (k + 1) / R.Z k - 1| ≤ C * (|t| + a) ^ 2) := by
  obtain ⟨S₁, e₁, c, R, κ₁, ρ₁, hS₁, he₁, hc, hR, hκ₁, hκ₁max, hρ₁, hTail⟩ :=
    physicalPacketFour_backwardTails_on_resizes_of_proposition10 E support hsupport κmax hPrinted
  obtain ⟨S₂, e₂, L, κ₂, ρ₂, hS₂, he₂, hL, hκ₂, hκ₂max, hρ₂, hFlat⟩ :=
    physicalPacketFour_sharpFlatForcing_on_resizes_of_proposition10 E support hsupport κmax hPrinted
  let r := max 1 c
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  let d := criticalFlowHistoryDecayConstant
  let A := 2 * (criticalTailConstant * L)
  let q := max 1 (d * A)
  let C := max ((2 + d) * A) (R * q ^ 2)
  have hd : 0 ≤ d := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hA : 0 < A := mul_pos two_pos (mul_pos
    (zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))) hL)
  have hC : 0 < C := (mul_pos (by linarith) hA).trans_le (le_max_left _ _)
  refine ⟨min S₁ S₂, min e₁ (e₂ / r), c, C, max κ₁ κ₂, max ρ₁ ρ₂,
    lt_min hS₁ hS₂, lt_min he₁ (div_pos he₂ hr),
    hc, hC, hκ₁.trans_le (le_max_left _ _), max_le hκ₁max hκ₂max,
    hρ₁.trans (le_max_left _ _), ?_⟩
  intro W s b P hs i y base cut hcut D V hV e δ t he he₀ hδ hδe ht hTrim B a
  let u := infraredScale D.shell 0
  let T := @JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0
  have hu : 0 ≤ u := (div_pos D.shell.dStar.property (by positivity)).le
  have hTrim₁ := (packetFour_resizedTrimNorm_le_of_weights_le T hu
    (le_max_left κ₁ κ₂) (zero_le_one.trans hρ₁) (le_max_left ρ₁ ρ₂)).trans hTrim
  have hTrim₂ := (packetFour_resizedTrimNorm_le_of_weights_le T hu
    (le_max_right κ₁ κ₂) (zero_le_one.trans hρ₂) (le_max_right ρ₁ ρ₂)).trans hTrim
  obtain ⟨x, hx, hxReal, hxStep, hUnique, ⟨hz, hZ, hRatio⟩, hxForce⟩ :=
    hTail W s b P (hs.trans (min_le_left _ _)) i y cut hcut V hV
      e δ t he (he₀.trans (min_le_left _ _)) hδ hδe ht hTrim₁
  have ht' : |t| ≤ r * e := ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  have he' : e ≤ r * e := le_mul_of_one_le_left he.le (le_max_left _ _)
  have he₂' : r * e ≤ e₂ := by
    rw [mul_comm]
    exact (le_div_iff₀ hr).mp (he₀.trans (min_le_right _ _))
  have hxM : ‖x‖ ≤ A * a := by
    calc
      _ ≤ 2 * (criticalTailConstant * (L * a)) :=
        hxForce (L * a) (hFlat W s b P (hs.trans (min_le_right _ _)) i y cut hcut V
          (r * e) δ t (mul_pos hr he) he₂' hδ
          (hδe.trans (pow_le_pow_left₀ he.le he' 2)) ht' hTrim₂)
      _ = _ := by dsimp only [A]; ring
  obtain ⟨hQ, hQuartic, hDecay, hLimit⟩ := criticalHistory_decay_estimate_of_weighted_bound t x hxM
  have ha : 0 ≤ a := add_nonneg (add_nonneg hδ
    (mul_nonneg (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
      (abs_nonneg _))) (sq_nonneg _)
  have hA_C : A ≤ C :=
    (le_mul_of_one_le_left hA.le (by linarith)).trans (le_max_left _ _)
  have hd_C : d * A ≤ C :=
    (mul_le_mul_of_nonneg_right (by linarith : d ≤ 2 + d) hA.le).trans (le_max_left _ _)
  let M := |t| + d * ‖x.2.2‖
  have hM : M ≤ q * (|t| + a) := by
    have hm : ‖x.2.2‖ ≤ A * a :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hxM
    calc
      M ≤ |t| + (d * A) * a := by
        dsimp only [M]
        rw [mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hd)
      _ ≤ q * |t| + q * a := add_le_add
        (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
      _ = _ := by ring
  have hRatioBound : R * M ^ 2 ≤ C * (|t| + a) ^ 2 := by
    calc
      _ ≤ R * (q * (|t| + a)) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (mul_nonneg hd (norm_nonneg _))) hM 2) hR.le
      _ = (R * q ^ 2) * (|t| + a) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  refine ⟨x, hx, hxM.trans (mul_le_mul_of_nonneg_right hA_C ha), hxReal, hxStep, hUnique,
    ⟨_, hQ, hQuartic, fun j => (hDecay j).trans ?_, hLimit.trans ?_⟩, ?_⟩
  · change (2 + d) * (A * a) * criticalTailRatio ^ j ≤ _
    rw [← mul_assoc (2 + d) A a]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha) (pow_nonneg criticalTailRatio_pos.le _)
  · change d * (A * a) ≤ _
    rw [← mul_assoc d A a]
    exact mul_le_mul_of_nonneg_right hd_C ha
  · exact ⟨fun k => ⟨(hz k).1, (hz k).2.1.trans hRatioBound, (hz k).2.2⟩,
      hZ, fun k => (hRatio k).trans hRatioBound⟩

end TiltedIsing.Impl.RG.Packet3
