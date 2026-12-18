-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTrimLiftTail
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # Agreement of Taylor segments on the common lift -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem finiteVariation_taylorJetMeasure
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (U : VectorMeasure X ℂ) [IsFiniteMeasure U.variation]
    (u : X → E) (hu : Measurable u) (a : X → ℝ) (ha : Integrable a U.variation)
    (hma : Measurable a) :
    IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k U u a).variation := by
  constructor
  have h := referencePlanar_p115_taylorJetMeasure_weightedVariation_le k U u hu a hma
      (fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ _ _ => le_rfl)
  simp only [lintegral_one, mul_one] at h
  exact h.trans_lt (hasFiniteIntegral_iff_enorm.mp ha.hasFiniteIntegral)

private theorem taylorJetMeasure_congr_ae
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (U : VectorMeasure X ℂ) [IsFiniteMeasure U.variation]
    (u v : X → E) (a b : X → ℝ) (hu : Measurable u) (hv : Measurable v)
    (ha : Measurable a) (hb : Measurable b) (hI : Integrable a U.variation)
    (hU : u =ᵐ[U.variation] v) (hM : a =ᵐ[U.variation] b) :
    referencePlanar_p115_taylorJetMeasure k U u a = referencePlanar_p115_taylorJetMeasure k U v b := by
  have hJ : Integrable b U.variation := hI.congr hM
  letI := finiteVariation_taylorJetMeasure k U u hu a hI ha
  letI := finiteVariation_taylorJetMeasure k U v hv b hJ hb
  ext S hS : 1
  let G := S.indicator (fun _ : E => (1 : ℂ))
  have hG : Measurable G := measurable_const.indicator hS
  have hB (y : E) : ‖G y‖ ≤ 1 := by
    classical
    by_cases hy : y ∈ S <;> simp [G, hy]
  have hPair := (referencePlanar_p115_taylorJetMeasure_pair k U u hu a ha hI G hG 1 hB).trans
    ((VectorMeasure.integral_congr_ae (hU.and hM |>.mono fun x hx => by simp only [hx.1, hx.2])).trans
      (referencePlanar_p115_taylorJetMeasure_pair k U v hv b hb hJ G hG 1 hB).symm)
  simpa only [G, VectorMeasure.integral_indicator hS, VectorMeasure.setIntegral_const,
    ContinuousLinearMap.mul_apply', one_mul] using hPair

/-- Restricting the incoming measure to positions where the torus lift
agrees with the plane and has positive image sign gives exactly the same
signed first-order branch in both charts. -/
theorem nativePositionFirstTrim_restrict_eq_plane
    {f m : ℕ} (T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (hr : 0 < r) (pin : Fin f ⊕ Fin m)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (i : Fin f × Fin 2) :
    let geometry := nativePositionTrimGeometryT T r hr
    let u := geometry.firstLift pin
    let v := referenceUV_reanchor pin
    let S := {x | u x = v x ∧ referenceUV_liftSign
      (fun j => referenceUV_liftImageIndex T (x j - x pin) (u x j)) = 1}
    let V := U.restrict S
    Integrable (fun x => (![(v x (.inl i.1)).1, (v x (.inl i.1)).2] : Fin 2 → ℝ) i.2) V.variation →
    nativePositionFirstTaylorRow u (geometry.firstSigned pin V) i =
      nativePositionFirstTaylorRow v V i := by
  intro geometry u v S V hI
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let C := {x : X | referenceUV_liftSign
    (fun j => referenceUV_liftImageIndex T (x j - x pin) (u x j)) = 1}
  have hu : Measurable u := (exists_nativeJet_scaledCoherentLift T r hr pin).choose_spec.1
  have hv : Measurable v := referenceUV_reanchor_measurable pin
  have hC : MeasurableSet C := by
    apply MeasurableSet.preimage (measurableSet_singleton (1 : ℂ))
    exact (measurable_of_countable referenceUV_liftSign).comp
      (Measurable.of_eval fun j => (referenceUV_liftImageIndex_measurable T).comp
        (((measurable_pi_apply j).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply j).comp hu)))
  have hS : MeasurableSet S := (measurableSet_eq_fun hu hv).inter hC
  have hSC : S ⊆ C := fun _ hx => hx.2
  have hSigned : geometry.firstSigned pin V = V := by
    change (U.restrict S).restrict C - (U.restrict S).restrict Cᶜ = U.restrict S
    rw [VectorMeasure.restrict_restrict U hC hS, VectorMeasure.restrict_restrict U hC.compl hS]
    rw [inter_eq_right.mpr hSC, disjoint_compl_left.mono_right hSC |>.inter_eq,
      VectorMeasure.restrict_empty, sub_zero]
  rw [hSigned]
  let moment (k : X → X) (x : X) :=
    (![(k x (.inl i.1)).1, (k x (.inl i.1)).2] : Fin 2 → ℝ) i.2
  have hm (k : X → X) (hk : Measurable k) : Measurable (moment k) := by
    have h := (measurable_pi_apply (Sum.inl i.1 : Fin f ⊕ Fin m)).comp hk
    obtain ⟨j, n⟩ := i
    fin_cases n
    · exact h.fst
    · exact h.snd
  haveI : IsFiniteMeasure V.variation := by
    dsimp only [V]
    rw [VectorMeasure.variation_restrict hS]
    infer_instance
  have hEq : v =ᵐ[V.variation] u := by
    rw [show V = U.restrict S from rfl, VectorMeasure.variation_restrict hS]
    exact (ae_restrict_mem hS).mono fun _ hx => hx.1.symm
  exact (taylorJetMeasure_congr_ae 0 V v u (moment v) (moment u) hv hu (hm v hv) (hm u hu)
    hI hEq (hEq.mono fun _ h => by simp only [moment, h])).symm

end TiltedIsing.Impl.Reference.Packet7R1
