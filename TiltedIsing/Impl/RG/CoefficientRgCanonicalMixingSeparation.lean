-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsTuning
import TiltedIsing.Impl.Transfer.PeriodicPositiveDensityLaw
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! # Separation of distinct canonical mixing laws -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory Filter Topology
open Dimers (translatePlaneMatching)
open scoped ENNReal

/-- A measurable event invariant modulo the law under all lattice shifts
has probability zero or one under event mixing. -/
theorem coefficientRgMeasure_event_zero_or_one_of_mixing
    (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L)
    (E : Set PlaneHoneycombMatching) (hE : MeasurableSet E)
    (hinv : ∀ z : HexCoord, translatePlaneMatching z ⁻¹' E =ᵐ[L.measure] E) :
    L.measure E = 0 ∨ L.measure E = 1 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have heq (z : HexCoord) : L.measure.real (E ∩ translatePlaneMatching z ⁻¹' E) =
      L.measure.real E := by
    have he : E ∩ translatePlaneMatching z ⁻¹' E =ᵐ[L.measure] E := by
      filter_upwards [hinv z] with M hM
      apply propext
      change (M ∈ E ∧ M ∈ translatePlaneMatching z ⁻¹' E) ↔ M ∈ E
      change (M ∈ translatePlaneMatching z ⁻¹' E) = (M ∈ E) at hM
      rw [hM, and_self]
    exact congrArg ENNReal.toReal (measure_congr he)
  have ht : Tendsto (fun _ : HexCoord => L.measure.real E) cofinite
      (𝓝 (L.measure.real E * L.measure.real E)) :=
    (hmix E E hE hE).congr fun z => heq z
  have hr := tendsto_nhds_unique tendsto_const_nhds ht
  have hreal : L.measure.real E = 0 ∨ L.measure.real E = 1 := by
    have hmul : L.measure.real E * (L.measure.real E - 1) = 0 := by nlinarith
    exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
  rcases hreal with h0 | h1
  · left
    exact (measureReal_eq_zero_iff (measure_ne_top L.measure E)).mp h0
  · right
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp (by simpa only [measureReal_def, ENNReal.toReal_one] using h1)

/-- Distinct stationary mixing matching laws have a separating measurable
event. Use the Radon–Nikodym derivative with respect to their average:
its superlevel set above one is shift invariant modulo both laws, and the
positive derivative excess forces its two probabilities to be different
(the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalMixing_separatingEvent_of_ne
    (L R : StationaryErgodicLozengeLaw)
    (hL : HmsosMixingLozengeLaw L) (hR : HmsosMixingLozengeLaw R)
    (hne : L.measure ≠ R.measure) :
    ∃ E : Set PlaneHoneycombMatching, MeasurableSet E ∧ L.measure E = 1 ∧ R.measure E = 0 := by
  letI : IsProbabilityMeasure L.measure := L.probability
  letI : IsProbabilityMeasure R.measure := R.probability
  let ρ : Measure PlaneHoneycombMatching := (2 : ℝ≥0∞)⁻¹ • (L.measure + R.measure)
  have hρ (E : Set PlaneHoneycombMatching) : ρ E = (2 : ℝ≥0∞)⁻¹ * (L.measure E + R.measure E) := by
    simp [ρ, mul_add]
  have htwo : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hhalf : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := by rwa [mul_comm]
  letI : IsProbabilityMeasure ρ := ⟨by
    rw [hρ, measure_univ, measure_univ, one_add_one_eq_two]
    exact hhalf⟩
  have hzero {E} (h : ρ E = 0) : L.measure E = 0 ∧ R.measure E = 0 := by
    rw [hρ, mul_eq_zero] at h
    have hs := h.resolve_left (by simp)
    exact ⟨le_antisymm (hs ▸ le_self_add) bot_le, le_antisymm (hs ▸ le_add_self) bot_le⟩
  have hLρ : L.measure ≪ ρ := fun _ h => (hzero h).1
  have hRρ : R.measure ≪ ρ := fun _ h => (hzero h).2
  have hpres (S : StationaryErgodicLozengeLaw) (z : HexCoord) :
      MeasurePreserving (translatePlaneMatching z) S.measure S.measure := by
    refine ⟨measurable_translatePlaneMatching z, ?_⟩
    ext E hE
    rw [Measure.map_apply (measurable_translatePlaneMatching z) hE]
    simpa only [neg_neg] using S.stationary_set (-z) E hE
  have hpresρ (z : HexCoord) : MeasurePreserving (translatePlaneMatching z) ρ ρ := by
    refine ⟨measurable_translatePlaneMatching z, ?_⟩
    ext E hE
    rw [Measure.map_apply (measurable_translatePlaneMatching z) hE, hρ, hρ,
      (hpres L z).measure_preimage hE.nullMeasurableSet,
      (hpres R z).measure_preimage hE.nullMeasurableSet]
  let E := {M | 1 < L.measure.rnDeriv ρ M}
  have hE : MeasurableSet E := (Measure.measurable_rnDeriv _ _) measurableSet_Ioi
  have hinv (z : HexCoord) : translatePlaneMatching z ⁻¹' E =ᵐ[ρ] E := by
    filter_upwards [(hpres L z).rnDeriv_comp_aeEq (hpresρ z)] with M hM
    change (1 < L.measure.rnDeriv ρ (translatePlaneMatching z M)) = (1 < L.measure.rnDeriv ρ M)
    change L.measure.rnDeriv ρ (translatePlaneMatching z M) = L.measure.rnDeriv ρ M at hM
    rw [hM]
  have hpos : 0 < ρ E := by
    by_contra! hn
    have ha : L.measure.rnDeriv ρ ≤ᵐ[ρ] 1 := by
      have hz : ρ E = 0 := le_antisymm hn bot_le
      exact (ae_iff.mpr (by simpa [E, not_le] using hz))
    have hEq := Measure.eq_of_le_of_isProbabilityMeasure ((Measure.rnDeriv_le_one_iff_le hLρ).mp ha)
    have hsum : L.measure + R.measure = L.measure + L.measure := by
      calc
        _ = (2 : ℝ≥0∞) • ρ := by
          change _ = (2 : ℝ≥0∞) • ((2 : ℝ≥0∞)⁻¹ • (L.measure + R.measure))
          rw [smul_smul, htwo, one_smul]
        _ = _ := by rw [← hEq]; norm_num [two_smul]
    apply hne
    ext A hA
    have hpoint := congrArg (fun μ : Measure PlaneHoneycombMatching => μ A) hsum
    simp only [Measure.add_apply] at hpoint
    exact ((ENNReal.add_right_inj (measure_ne_top L.measure A)).mp hpoint).symm
  have hlt : ρ E < L.measure E := by
    rw [← setLIntegral_one, ← Measure.setLIntegral_rnDeriv hLρ E]
    apply setLIntegral_strict_mono hE hpos.ne' (Measure.measurable_rnDeriv _ _)
    · rw [setLIntegral_one]
      exact measure_ne_top _ _
    · exact Eventually.of_forall fun M hM => hM
  have hzL := coefficientRgMeasure_event_zero_or_one_of_mixing L hL E hE
    (fun z => hLρ.ae_le (hinv z))
  have hzR := coefficientRgMeasure_event_zero_or_one_of_mixing R hR E hE
    (fun z => hRρ.ae_le (hinv z))
  refine ⟨E, hE, ?_, ?_⟩
  · exact hzL.resolve_left (fun hz => by rw [hz] at hlt; exact (not_lt_of_ge bot_le) hlt)
  · refine hzR.resolve_right fun h1 => ?_
    have h1L := hzL.resolve_left (fun hz => by rw [hz] at hlt; exact (not_lt_of_ge bot_le) hlt)
    rw [hρ, h1L, h1, one_add_one_eq_two, hhalf] at hlt
    exact (lt_irrefl _ hlt)

/-! ## Statement

The source separates distinct laws by tests on large windows. This
step obtains a separating measurable event using their stationarity and
mixing on the same plane matching space. To contradict the window
affinity bound, approximate this event under the sum of the two laws
by a finite orientation cylinder event.
-/

end TiltedIsing.Impl.RG
