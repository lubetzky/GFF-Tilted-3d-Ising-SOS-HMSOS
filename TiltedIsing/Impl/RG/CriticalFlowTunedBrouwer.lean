-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowSelectedQuarticBound
import all TiltedIsing.Impl.RG.CriticalFlowColdMatching
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import Mathlib.Tactic

/-! # Brouwer matching along the prescribed-zero weight curve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal ComplexConjugate

private theorem packetFive_match_of_finitePrefix_of_selfMap
    (hBrouwer : BrouwerFixedPointInput)
    {R r : ℝ} (hR : 0 < R) :
    let K := {v : PhysicalChartParameter | physicalChartParameterNorm v ≤ R}
    ∀ (D : K → AdaptedInfraredCutoffData) (V : ∀ v : K, JetKernel (D v).shell.p) (x : K → SourceCriticalCoordinates),
    let L (v : K) := (V v).localReadout (infraredScale (criticalHalfCutoff (D v)).shell 0)
    let t (v : K) := (L v).quartic.re
    let B (v : K) := sourceSampledCausalCriticalBeta (D v) (V v)
    let H (v : K) := sourceCriticalHistoryOfCoordinates (t v) (x v)
    let q (v : K) := criticalPlusQuadratic ((H v).q 0)
    let p (v : K) := criticalPlusQuadratic ((L v).nu, fun wa => (L v).slope wa.1 wa.2)
    let Φ (v : K) := v.val + packetFourMatchingParameter (q v - p v)
    (∀ v, (V v).PhysicalReal) →
    (∀ v, ‖x v‖ ≤ r ∧ SourceCriticalHistoryReal (H v) ∧ SourceCriticalForwardStep (B v) (H v) ∧
      ∀ z : SourceCriticalCoordinates, ‖z‖ ≤ r →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates (t v) z) →
        SourceCriticalForwardStep (B v) (sourceCriticalHistoryOfCoordinates (t v) z) → z = x v) →
    Continuous (fun v => jetFlowLocalEncode (L v)) →
    (∀ j, Continuous (fun w : K × CoefficientRgHistoryCoordinateBall r =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (B w.1
        (sourceCriticalHistoryOfCoordinates (t w.1) (coefficientRgHistoryOfCoordinateBall w.2)) j)))) →
    (∀ v, physicalChartParameterNorm (Φ v) ≤ R) →
    ∃ v : K, SourceCriticalHistoryReal (H v) ∧ SourceCriticalForwardStep (B v) (H v) ∧
      (L v) = (sourceCriticalPrescribedHistory (H v) (fun k =>
        1 + ((criticalCausalNormalization (criticalCanonicalNormalizationJet (D v) (H v).lambda)).z
          (k + 1) : ℂ))).localCoefficients 0 := by
  classical
  intro K D V x L t B H q p Φ hV hSolve hL hCont hSize
  have hq₀ := coefficientRgTunedQuadratic_continuous_of_betaContinuity t B x
    (fun v => (hSolve v).1) (fun v => (hSolve v).2.1) (fun v => (hSolve v).2.2.1)
    (fun v => (hSolve v).2.2.2) hCont 0
  have hq : Continuous q := by
    exact ((continuous_apply 0).comp hq₀.fst).prodMk
      (((continuous_apply (0, 0)).comp hq₀.snd).prodMk ((continuous_apply (0, 1)).comp hq₀.snd))
  have hp : Continuous p := by
    have hν : Continuous fun v => (L v).nu 0 := (continuous_apply (0 : Fin 2)).comp hL.fst
    have hv (a : Fin 2) : Continuous fun v => (L v).slope 0 a :=
      (continuous_apply a).comp ((continuous_apply (0 : Fin 2)).comp hL.snd.fst)
    exact hν.prodMk ((hv 0).prodMk (hv 1))
  have hΦ : Continuous Φ :=
    continuous_subtype_val.add (((hq.sub hp).fst.div_const 4).prodMk (hq.sub hp).snd)
  let F (v : PhysicalChartParameter) := if h : v ∈ K then Φ ⟨v, h⟩ else 0
  have hF : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply hΦ.congr
    intro v
    change Φ v = F v.val
    simp only [F, dite_eq_left v.property]
  have hMaps : Set.MapsTo F K K := by
    intro v hv
    change (if h : v ∈ K then Φ ⟨v, h⟩ else 0) ∈ K
    rw [dite_eq_left hv]
    exact hSize ⟨v, hv⟩
  obtain ⟨v, hv, hfix⟩ := matchedBulkFlowChartBrouwer_of_input hBrouwer R F hR hF hMaps
  let z : K := ⟨v, hv⟩
  have he : F v = Φ z := dite_eq_left hv
  have hΦz : Φ z = v := he.symm.trans hfix
  change v + packetFourMatchingParameter (q z - p z) = v at hΦz
  have hzero : packetFourMatchingParameter (q z - p z) = 0 := by
    apply add_left_cancel (a := v)
    simpa only [add_zero] using hΦz
  have h₁ : (q z).1 = (p z).1 := by
    have h := congrArg Prod.fst hzero
    change ((q z).1 - (p z).1) / 4 = 0 at h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))
  have h₂ : (q z).2 = (p z).2 :=
    sub_eq_zero.mp (congrArg Prod.snd hzero)
  have hqp : q z = p z := Prod.ext h₁ h₂
  obtain ⟨_, hr, hstep, _⟩ := hSolve z
  refine ⟨z, hr, hstep, ?_⟩
  have hreal : CriticalLocalCoefficientsReal (L z) :=
    (hV z).localReadout _
  have hSwap : criticalFermiExchange 0 = 1 := by decide
  have hν₀ : ((H z).q 0).1 0 = (L z).nu 0 := congrArg Prod.fst hqp
  have hv₀ (a : Fin 2) : ((H z).q 0).2 (0, a) = (L z).slope 0 a := by
    fin_cases a
    · exact congrArg (fun f : PhysicalChartParameter => f.2.1) hqp
    · exact congrArg (fun f : PhysicalChartParameter => f.2.2) hqp
  have hν : (L z).nu = ((H z).q 0).1 := by
    funext w
    fin_cases w
    · exact hν₀.symm
    · change (L z).nu 1 = ((H z).q 0).1 1
      simpa only [hSwap] using (hreal.1 0).trans
        ((congrArg conj hν₀.symm).trans (hr.1 0 0).symm)
  have hslope : (L z).slope = fun w a => ((H z).q 0).2 (w, a) := by
    funext w a
    fin_cases w
    · exact (hv₀ a).symm
    · change (L z).slope 1 a = ((H z).q 0).2 (1, a)
      simpa only [hSwap] using (hreal.2.1 0 a).trans
        ((congrArg (fun u : ℂ => -conj u) (hv₀ a).symm).trans (hr.2 0 0 a).symm)
  have hquartic : (L z).quartic = ((H z).lambda 0 : ℂ) := by
    have hi := congrArg Complex.im hreal.2.2
    simp only [Complex.conj_im] at hi
    change (L z).quartic = (criticalHistoryQuartic (t z) (x z).2.2 0 : ℂ)
    rw [criticalHistoryQuartic_zero]
    have him : (L z).quartic.im = 0 := by linarith
    exact Complex.ext (by simp [t]) (by simpa only [Complex.ofReal_im] using him)
  change L z = ⟨((H z).q 0).1, fun w a => ((H z).q 0).2 (w, a), (H z).lambda 0⟩
  rw [← hν, ← hslope, ← hquartic]

/-- Given joint continuity along the trial curve, the size bound
applies pointwise and Brouwer matches the weight and endpoint together. The
curve is evaluated at each trial parameter, including the final fixed point
(the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_coldTunedMatch_of_trajectoryComparison_and_trialContinuity
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) (hBrouwer : BrouwerFixedPointInput) :
    ∃ S e₀ c κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < c ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
    ∀ A : ℝ, 0 < A → ∃ M L₀ : ℝ, 0 < M ∧ 0 < L₀ ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    s.val ≤ S → ∀ (e d : ℝ),
    0 < e → e ≤ e₀ → 0 < d → d ≤ 1 → A * d ≤ min (c * e) (e ^ 2) →
    ∀ (hChart : M * d ≤ b * s.val),
    let K := {v : PhysicalChartParameter | physicalChartParameterNorm v ≤ M * d}
    let y (v : K) : DressedSourceParameter s.val b := ⟨v.val, v.property.trans hChart⟩
    ∀ (weight : DressedSourceParameter s.val b → W.weights),
    let D (v : K) := physicalNativeShellChart (movingNativeChart (P.O (weight (y v)) (y v)))
    ∀ (V : ∀ v : K, JetKernel (D v).shell.p),
    let L (v : K) := (V v).localReadout (infraredScale (criticalHalfCutoff (D v)).shell 0)
    let t (v : K) := (L v).quartic.re
    let B (v : K) := sourceSampledCausalCriticalBeta (D v) (V v)
    let p (v : K) := criticalPlusQuadratic ((L v).nu, fun wa => (L v).slope wa.1 wa.2)
    (∀ v, (V v).PhysicalReal ∧
      (@JetKernel.trim (jetF54SamplingKernel (D v)) _ (V v) (D v).shell 0).normAt
        κ ρ (infraredScale (D v).shell 0) ≤ ENNReal.ofReal (A * d) ∧
      |t v| ≤ A * d ∧ ‖packetFourMatchingParameter (p v) - v.val‖ ≤ A * d) →
    Continuous (fun v => jetFlowLocalEncode (L v)) →
    (∀ j, Continuous (fun u : K × CoefficientRgHistoryCoordinateBall (c * e) =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (B u.1
        (sourceCriticalHistoryOfCoordinates (t u.1) (coefficientRgHistoryOfCoordinateBall u.2)) j)))) →
    ∃ (v : K) (x : SourceCriticalCoordinates),
      let H := sourceCriticalHistoryOfCoordinates (t v) x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D v) H.lambda)
      let z := criticalComplexScalarHistory (D v) (fun j => (H.lambda j : ℂ))
      ‖x‖ ≤ L₀*d ∧ ‖x‖ ≤ c * e ∧ SourceCriticalHistoryReal H ∧ SourceCriticalForwardStep (B v) H ∧
      L v = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 ∧
      (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
      ∀ j, 0 < R.Z j := by
  classical
  obtain ⟨S, e₀, c, C, κ, ρ, hS, he₀, hc, hC, hκ, hκmax, hρ, hTail⟩ :=
    physicalPacketFour_pairedHistory_of_trajectoryComparison support hsupport κmax hTrajectory
  refine ⟨min S 1, e₀, c, κ, ρ, lt_min hS one_pos, he₀, hc, hκ, hκmax, hρ, ?_⟩
  intro A hA
  let L₀ := C * (2 * A + A ^ 2)
  let M := 3 * (L₀ + A) + 1
  have hM : 0 < M := by dsimp only [M, L₀]; positivity
  have hL₀ : 0 < L₀ := by dsimp only [L₀]; positivity
  refine ⟨M, L₀, hM, hL₀, ?_⟩
  intro W s b P hs e d he he₀' hd hd₁ hdSmall hChart K y weight D V L t B p hData hL hCont
  let a (v : K) := A*d + infraredScale (criticalHalfCutoff (D v)).shell 0 * |t v| + (t v)^2
  have hSmall (v : K) :=
    hTail W s b P (hs.trans (min_le_left _ _)) (weight (y v)) (y v) (V v) (hData v).1
      e (A * d) (t v) he he₀' (mul_nonneg hA.le hd.le) (hdSmall.trans (min_le_right _ _))
      ((hData v).2.2.1.trans (hdSmall.trans (min_le_left _ _))) (hData v).2.1
  choose x hx using hSmall
  have hxnorm (v : K) : ‖x v‖ ≤ L₀ * d := by
    have hScale : infraredScale (criticalHalfCutoff (D v)).shell 0 = s.val / 4 := by
      rw [criticalHalfCutoff_scale, infraredScale_succ]
      change (P.O (weight (y v)) (y v)).shell.dStar.val / 2 / (2 : ℝ)^0 / 2 = _
      have hu : (P.O (weight (y v)) (y v)).shell.dStar = s := (P.chart (weight (y v)) (y v)).1
      rw [hu, pow_zero, div_one]
      ring
    have hScale₁ : infraredScale (criticalHalfCutoff (D v)).shell 0 ≤ 1 := by
      rw [hScale]
      linarith [hs.trans (min_le_right S 1)]
    have ht := (hData v).2.2.1
    have hq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, mul_pow] at hq
    have hdSq : d ^ 2 ≤ d := by
      simpa only [pow_two] using mul_le_of_le_one_left hd.le hd₁
    have hSq : (t v)^2 ≤ A^2 * d := hq.trans
      (mul_le_mul_of_nonneg_left hdSq (sq_nonneg A))
    have ha : a v ≤ (2 * A + A^2) * d := by
      dsimp only [a]
      calc
        _ ≤ A*d + |t v| + (t v)^2 := add_le_add
          (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hScale₁)) le_rfl
        _ ≤ A*d + A*d + A^2*d := add_le_add (add_le_add le_rfl ht) hSq
        _ = _ := by ring
    exact (hx v).2.1.trans ((mul_le_mul_of_nonneg_left ha hC.le).trans_eq (by dsimp only [L₀]; ring))
  let q (v : K) := criticalPlusQuadratic (criticalHistoryQuadratic (x v) 0)
  have hΦ (v : K) :
      physicalChartParameterNorm (v.val + packetFourMatchingParameter (q v - p v)) ≤ M*d := by
    have heq : v.val + packetFourMatchingParameter (q v - p v) =
        packetFourMatchingParameter (q v) - (packetFourMatchingParameter (p v) - v.val) := by
      apply Prod.ext
      · simp only [packetFourMatchingParameter, Prod.fst_add, Prod.fst_sub, sub_div]
        abel
      · simp only [packetFourMatchingParameter, Prod.snd_add, Prod.snd_sub]
        abel
    rw [heq]
    have hq₀ : ‖criticalHistoryQuadratic (x v) 0‖ ≤ ‖x v‖ := by
      simpa only [pow_zero, one_mul] using criticalHistoryQuadratic_le (x v) 0
    have hq := (packetFour_scaledPlus_norm_le (criticalHistoryQuadratic (x v) 0)).trans
      (hq₀.trans (hxnorm v))
    calc
      _ ≤ 3 * ‖packetFourMatchingParameter (q v) - (packetFourMatchingParameter (p v) - v.val)‖ :=
        packetFour_chartNorm_le_three_norm _
      _ ≤ 3 * (L₀ * d + A * d) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hq (hData v).2.2.2)) (by norm_num)
      _ ≤ M * d := by dsimp only [M]; nlinarith only [hd.le]
  obtain ⟨v, hr, hf, hi⟩ := packetFive_match_of_finitePrefix_of_selfMap
    hBrouwer (mul_pos hM hd) D V x (fun v => (hData v).1) (fun v =>
      ⟨(hx v).1, (hx v).2.2.1, (hx v).2.2.2.1, (hx v).2.2.2.2.1⟩) hL hCont hΦ
  have hAdm := (hx v).2.2.2.2.2.2
  exact ⟨v, x v, hxnorm v, (hx v).1, hr, hf, hi,
    fun j => ⟨(hAdm.1 j).1, (hAdm.1 j).2.2⟩, hAdm.2.1⟩

end TiltedIsing.Impl.RG.Packet3
