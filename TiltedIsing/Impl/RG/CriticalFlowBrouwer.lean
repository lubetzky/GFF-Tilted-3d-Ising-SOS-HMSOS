-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPairedHistory
public import TiltedIsing.Impl.RG.MatchedBulkFlowFixedPoint
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightTunedContinuity
import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import Mathlib.Tactic

/-! # Brouwer matching at the selected native point -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ComplexConjugate

/-- The physical mass is expressed in the original compensation units
when solving for the moving parameter. The selected native cutoff is at
half the outer scale and the causal mass at a further half scale. -/
@[expose] noncomputable def packetFourMatchingParameter
    (q : PhysicalChartParameter) : PhysicalChartParameter := (q.1 / 4, q.2)

/-- On the cold parameter ball, finite-shell joint continuity and the
matching-map size bound suffice for a single physical matching point.
Continuity of the tuned initial jet uses the closed graph on the compact
product of the coordinate balls (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The physical
matching uses the Brouwer input. -/
theorem physicalPacketFour_match_of_finitePrefix_of_selfMap
    (hBrouwer : BrouwerFixedPointInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b R r : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (hR : 0 < R) (hChart : R ≤ b * s.val) :
    let K := {v : PhysicalChartParameter | physicalChartParameterNorm v ≤ R}
    let y (v : K) : DressedSourceParameter s.val b := ⟨v.val, v.property.trans hChart⟩
    let D (v : K) := physicalNativeShellChart (movingNativeChart (P.O i (y v)))
    ∀ (V : ∀ v : K, JetKernel (D v).shell.p) (x : K → SourceCriticalCoordinates),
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
  intro K y D V x L t B H q p Φ hV hSolve hL hCont hSize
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

end TiltedIsing.Impl.RG.Packet3
