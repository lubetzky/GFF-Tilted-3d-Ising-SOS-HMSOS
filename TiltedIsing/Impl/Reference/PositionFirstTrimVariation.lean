-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTrimLiftAgreement
import TiltedIsing.Impl.Reference.LabelledTrimDifference
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import Mathlib.Tactic

/-! # The first-order trim in the ordinary and marked volume comparisons -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- On a fixed plane input, the first-order torus branch and the first-order
plane branch approach one another in the outgoing weighted variation. -/
theorem nativePositionFirstTrim_weightedVariation_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f m : ℕ}
    (T : ι → Set.Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (pin : Fin f ⊕ Fin m)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation) < ⊤)
    (b : Fin f × Fin 2) :
    Tendsto (fun i =>
      have : Fact (0 < (T i).val) := ⟨(T i).property⟩
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      have : Fact (0 < (r/2)*(T i).val) := ⟨mul_pos (half_pos hr) (T i).property⟩
      let G := nativePositionTrimGeometryT (T i).val r hr
      let A := nativePositionFirstTaylorRow (G.firstLift pin) (G.firstSigned pin U) b
      let B := nativePositionFirstTaylorRow (referenceUV_reanchor pin) U b
      ∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*(T i).val) κ ((r/2) • x)
        ∂(A - B).variation) l (𝓝 0) := by
  classical
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  let u (i : ι) : X → X :=
    have : Fact (0 < (T i).val) := ⟨(T i).property⟩
    have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
    (nativePositionTrimGeometryT (T i).val r hr).firstLift pin
  let v := referenceUV_reanchor (G := ℝ × ℝ) pin
  let S (i : ι) := {x : X | u i x = v x ∧ referenceUV_liftSign
    (fun j => referenceUV_liftImageIndex (T i).val (x j - x pin) (u i x j)) = 1}
  let W (x : X) := referencePlanar_steinerWeight κ (r • x)
  let C := ENNReal.ofReal (r⁻¹ * (2880 / (κ/2)^6 * Real.exp (2*κ)))
  have hTail : Tendsto (fun i => ∫⁻ x in (S i)ᶜ, W x ∂U.variation) l (𝓝 0) := by
    exact nativePositionFirstTrim_disagreement_mass_tendsto T hT r κ hr pin U hU
  have hUpper : Tendsto (fun i => (C+C) * ∫⁻ x in (S i)ᶜ, W x ∂U.variation) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hTail
      (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le) ?_
  intro i
  let t := (T i).val
  have ht : 0 < t := (T i).property
  letI : Fact (0 < t) := ⟨ht⟩
  letI : Fact (0 < r*t) := ⟨mul_pos hr ht⟩
  letI : Fact (0 < (r/2)*t) := ⟨mul_pos (half_pos hr) ht⟩
  let G := nativePositionTrimGeometryT t r hr
  let A (ξ : VectorMeasure X ℂ) := nativePositionFirstTaylorRow (u i) (G.firstSigned pin ξ) b
  let B (ξ : VectorMeasure X ℂ) := nativePositionFirstTaylorRow v ξ b
  let Win (x : X) := referenceUV_torusSteinerWeight (r*t) κ (r • x)
  let Wout (x : X) := referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x)
  have hu : Measurable (u i) := (exists_nativeJet_scaledCoherentLift t r hr pin).choose_spec.1
  have hv : Measurable v := referenceUV_reanchor_measurable pin
  have hS : MeasurableSet (S i) := by
    refine (measurableSet_eq_fun hu hv).inter ?_
    apply MeasurableSet.preimage (measurableSet_singleton (1 : ℂ))
    exact (measurable_of_countable referenceUV_liftSign).comp
      (Measurable.of_eval fun j => (referenceUV_liftImageIndex_measurable t).comp
        (((measurable_pi_apply j).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply j).comp hu)))
  let V := U.restrict (S i)
  let Z := U.restrict (S i)ᶜ
  haveI : IsFiniteMeasure V.variation := by
    dsimp only [V]; rw [VectorMeasure.variation_restrict hS]; infer_instance
  haveI : IsFiniteMeasure Z.variation := by
    dsimp only [Z]; rw [VectorMeasure.variation_restrict hS.compl]; infer_instance
  have hVle : V.variation ≤ U.variation := by
    rw [show V = U.restrict (S i) from rfl, VectorMeasure.variation_restrict hS]
    exact Measure.restrict_le_self
  have hWin (x : X) : Win x ≤ W x :=
    referencePlanar_torusSteinerWeight_le_planar (r*t) κ hκ.le (r • x)
  have hwV : (∫⁻ x, Win x ∂V.variation) < ⊤ :=
    (lintegral_mono' hVle hWin).trans_lt hU
  have hwU : (∫⁻ x, Win x ∂U.variation) < ⊤ := (lintegral_mono hWin).trans_lt hU
  let d (x : X) := (![(v x (.inl b.1)).1, (v x (.inl b.1)).2] : Fin 2 → ℝ) b.2
  have hd : Measurable d := by
    have h := (measurable_pi_apply (Sum.inl b.1 : Fin f ⊕ Fin m)).comp hv
    obtain ⟨_, j⟩ := b
    fin_cases j
    · exact h.fst
    · exact h.snd
  have hD (x : X) : ‖d x‖ₑ ≤ C * W x := by
    have hd' : ‖d x‖ ≤ ‖v x (.inl b.1)‖ := by
      obtain ⟨_, j⟩ := b
      fin_cases j
      · exact norm_fst_le _
      · exact norm_snd_le _
    have h1 := referencePlanar_steinerWeight_one_le κ hκ.le ((r/2) • v x)
    have h2 := nativePositionPlaneDisplacement_weight_le r κ hr hκ pin (.inl b.1) 1 x
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hd').trans
      ((le_mul_of_one_le_right' h1).trans (by norm_num [C, W, v, Nat.factorial_succ] at h2 ⊢; exact h2))
  have hInt : Integrable d U.variation := by
    use hd.aestronglyMeasurable
    rw [hasFiniteIntegral_iff_enorm]
    have hW : Measurable W :=
      (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul r)
    refine (lintegral_mono hD).trans_lt ?_
    rw [lintegral_const_mul _ hW]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU
  have hIntV := hInt.mono_measure hVle
  have hEq : A V = B V := nativePositionFirstTrim_restrict_eq_plane t r hr pin U b hIntV
  have hZ : U - V = Z := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (VectorMeasure.restrict_add_restrict_compl (v := U) hS).symm
  obtain ⟨_, J, _, hRows, _, hBound, hDiff, _⟩ :=
    exists_nativeJetSquareFirstTrimBranches 0 0 t r κ hr hκ pin
  have hJ (ξ : VectorMeasure X ℂ) : J ξ b = A ξ := congrFun (hRows ξ).2 b
  have hA : A U - A V = A Z := by
    rw [← hJ, ← hJ, ← (hDiff U V hwU hwV b).1, hZ, hJ]
  have hB : B U - B V = B Z := by
    unfold B nativePositionFirstTaylorRow
    rw [← nativeLabelledTaylorJetMeasure_sub 0 U V v hv d hd hInt hIntV, hZ]
  have hDifference : A U - B U = A Z - B Z := by
    rw [← hA, ← hB, hEq]
    abel
  have hTZ : (∫⁻ x, Wout x ∂(A Z).variation) ≤ C * ∫⁻ x in (S i)ᶜ, W x ∂U.variation := by
    rw [← hJ]
    refine (hBound Z b).trans (mul_le_mul' le_rfl ?_)
    change (∫⁻ x, Win x ∂Z.variation) ≤ _
    rw [show Z = U.restrict (S i)ᶜ from rfl, VectorMeasure.variation_restrict hS.compl]
    exact lintegral_mono hWin
  have hPZ : (∫⁻ x, Wout x ∂(B Z).variation) ≤ C * ∫⁻ x in (S i)ᶜ, W x ∂U.variation := by
    refine (lintegral_mono (fun x =>
      referencePlanar_torusSteinerWeight_le_planar ((r/2)*t) κ hκ.le ((r/2) • x))).trans ?_
    have h := nativePositionFirstTaylorRowP_weight_le r κ hr hκ pin Z b
    rw [show Z = U.restrict (S i)ᶜ from rfl, VectorMeasure.variation_restrict hS.compl] at h
    exact h
  change (∫⁻ x, Wout x ∂(A U - B U).variation) ≤
    (C+C) * ∫⁻ x in (S i)ᶜ, W x ∂U.variation
  rw [hDifference, add_mul]
  refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
  rw [lintegral_add_measure]
  exact add_le_add hTZ hPZ

/-- Incoming weighted variation convergence survives the first Taylor
trim. Both sides use the outgoing spatial radius. -/
theorem nativePositionFirstTrim_weightedVariation_tendsto_of_input
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f m : ℕ}
    (T : ι → Set.Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (pin : Fin f ⊕ Fin m)
    (U : ι → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [IsFiniteMeasure V.variation]
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂V.variation) < ⊤)
    (hU : ∀ᶠ i in l,
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (r*(T i).val) κ (r • x) ∂(U i).variation) < ⊤)
    (hLim : Tendsto (fun i =>
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (r*(T i).val) κ (r • x)
        ∂(U i - V).variation) l (𝓝 0))
    (b : Fin f × Fin 2) :
    Tendsto (fun i =>
      have : Fact (0 < (T i).val) := ⟨(T i).property⟩
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      have : Fact (0 < (r/2)*(T i).val) := ⟨mul_pos (half_pos hr) (T i).property⟩
      let G := nativePositionTrimGeometryT (T i).val r hr
      let A := nativePositionFirstTaylorRow (G.firstLift pin) (G.firstSigned pin (U i)) b
      let B := nativePositionFirstTaylorRow (referenceUV_reanchor pin) V b
      ∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*(T i).val) κ ((r/2) • x)
        ∂(A - B).variation) l (𝓝 0) := by
  let C := ENNReal.ofReal (r⁻¹ * (2880 / (κ/2)^6 * Real.exp (2*κ)))
  have hE := ENNReal.Tendsto.const_mul (a := C) hLim (Or.inr ENNReal.ofReal_ne_top)
  have hGeom := nativePositionFirstTrim_weightedVariation_tendsto T hT r κ hr hκ pin V hV b
  have hUpper := hE.add hGeom
  simp only [mul_zero, zero_add] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hU] with i hUi
  let t := (T i).val
  letI : Fact (0 < t) := ⟨(T i).property⟩
  letI : Fact (0 < r*t) := ⟨mul_pos hr (T i).property⟩
  letI : Fact (0 < (r/2)*t) := ⟨mul_pos (half_pos hr) (T i).property⟩
  let : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  let G := nativePositionTrimGeometryT t r hr
  let A ξ := nativePositionFirstTaylorRow (G.firstLift pin) (G.firstSigned pin ξ) b
  let B := nativePositionFirstTaylorRow (referenceUV_reanchor pin) V b
  let W (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x)
  have hV' : (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂V.variation) < ⊤ :=
    (lintegral_mono (fun x => referencePlanar_torusSteinerWeight_le_planar (r*t) κ hκ.le (r • x))).trans_lt hV
  obtain ⟨_, J, _, hRows, _, _, hDiff, _⟩ :=
    exists_nativeJetSquareFirstTrimBranches 0 0 t r κ hr hκ pin
  have hb (ξ) : J ξ b = A ξ := congrFun (hRows ξ).2 b
  have hBound := (hDiff (U i) V hUi hV' b).2
  rw [hb, hb] at hBound
  change (∫⁻ x, W x ∂(A (U i) - B).variation) ≤
    C * (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U i - V).variation) +
      ∫⁻ x, W x ∂(A V - B).variation
  rw [show A (U i) - B = (A (U i) - A V) + (A V - B) by abel]
  refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
  rw [lintegral_add_measure]
  exact add_le_add hBound le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
