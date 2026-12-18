-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.WardCoherentLiftWinding
public import TiltedIsing.Impl.Reference.PositionUniformTrimVariation
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.Reference.LabelledTrimDifference
import Mathlib.Tactic

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The coherent Taylor trim and plane Taylor trim of the same measure
differ only on a quantitative Steiner tail, with the common first-jet
scale cost paid by the stronger planar moment. -/
theorem wardFirstTrim_sameInput_winding_le
    {f m : ℕ} (pin : Fin f ⊕ Fin m) (t r κ κ' : ℝ)
    [Fact (0 < t)] [Fact (0 < r*t)] [Fact (0 < (r/2)*t)]
    (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ < κ')
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation]
    (hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) < ⊤)
    (b : Fin f × Fin 2) :
    let G := nativePositionTrimGeometryT t r hr
    let A := nativePositionFirstTaylorRow (G.firstLift pin) (G.firstSigned pin V) b
    let P := nativePositionFirstTaylorRow (referenceUV_reanchor pin) V b
    let C := ENNReal.ofReal (r⁻¹ * (2880 / (κ/2)^6 * Real.exp (2*κ)))
    let B := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (r*t/2)-1)))
    (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x) ∂(A-P).variation) ≤
      (C+C) * (B * ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) := by
  classical
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  let U := V
  let W (x : X) := referencePlanar_steinerWeight κ (r • x)
  let W' (x : X) := referencePlanar_steinerWeight κ' (r • x)
  let B := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (r*t/2)-1)))
  let C := ENNReal.ofReal (r⁻¹ * (2880 / (κ/2)^6 * Real.exp (2*κ)))
  have hU : (∫⁻ x, W x ∂U.variation) < ⊤ :=
    (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le
      (r • x)).trans_lt hStrong
  have ht : 0 < t := Fact.out
  let G := nativePositionTrimGeometryT t r hr
  let u := G.firstLift pin
  let v := referenceUV_reanchor (G := ℝ × ℝ) pin
  let S := {x : X | u x = v x ∧ referenceUV_liftSign
    (fun j => referenceUV_liftImageIndex t (x j - x pin) (u x j)) = 1}
  let A (ξ : VectorMeasure X ℂ) := nativePositionFirstTaylorRow u (G.firstSigned pin ξ) b
  let P (ξ : VectorMeasure X ℂ) := nativePositionFirstTaylorRow v ξ b
  let Win (x : X) := referenceUV_torusSteinerWeight (r*t) κ (r • x)
  let Wout (x : X) := referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x)
  have hu : Measurable u := (exists_nativeJet_scaledCoherentLift t r hr pin).choose_spec.1
  have hv : Measurable v := referenceUV_reanchor_measurable pin
  have hS : MeasurableSet S := by
    refine (measurableSet_eq_fun hu hv).inter ?_
    apply MeasurableSet.preimage (measurableSet_singleton (1 : ℂ))
    exact (measurable_of_countable referenceUV_liftSign).comp
      (Measurable.of_eval fun j => (referenceUV_liftImageIndex_measurable t).comp
        (((measurable_pi_apply j).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply j).comp hu)))
  let V := U.restrict S
  let Z := U.restrict Sᶜ
  haveI : IsFiniteMeasure V.variation := by
    dsimp only [V]; rw [VectorMeasure.variation_restrict hS]; infer_instance
  haveI : IsFiniteMeasure Z.variation := by
    dsimp only [Z]; rw [VectorMeasure.variation_restrict hS.compl]; infer_instance
  have hVle : V.variation ≤ U.variation := by
    rw [show V = U.restrict S from rfl, VectorMeasure.variation_restrict hS]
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
  have hEq : A V = P V := nativePositionFirstTrim_restrict_eq_plane t r hr pin U b hIntV
  have hZ : U - V = Z := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (VectorMeasure.restrict_add_restrict_compl (v := U) hS).symm
  obtain ⟨_, J, _, hRows, _, hBound, hDiff, _⟩ :=
    exists_nativeJetSquareFirstTrimBranches 0 0 t r κ hr hκ pin
  have hJ (ξ : VectorMeasure X ℂ) : J ξ b = A ξ := congrFun (hRows ξ).2 b
  have hA : A U - A V = A Z := by
    rw [← hJ, ← hJ, ← (hDiff U V hwU hwV b).1, hZ, hJ]
  have hB : P U - P V = P Z := by
    unfold P nativePositionFirstTaylorRow
    rw [← nativeLabelledTaylorJetMeasure_sub 0 U V v hv d hd hInt hIntV, hZ]
  have hDifference : A U - P U = A Z - P Z := by
    rw [← hA, ← hB, hEq]
    abel
  have hTZ : (∫⁻ x, Wout x ∂(A Z).variation) ≤ C * ∫⁻ x in Sᶜ, W x ∂U.variation := by
    rw [← hJ]
    refine (hBound Z b).trans (mul_le_mul' le_rfl ?_)
    change (∫⁻ x, Win x ∂Z.variation) ≤ _
    rw [show Z = U.restrict Sᶜ from rfl, VectorMeasure.variation_restrict hS.compl]
    exact lintegral_mono hWin
  have hPZ : (∫⁻ x, Wout x ∂(P Z).variation) ≤ C * ∫⁻ x in Sᶜ, W x ∂U.variation := by
    refine (lintegral_mono (fun x =>
      referencePlanar_torusSteinerWeight_le_planar ((r/2)*t) κ hκ.le ((r/2) • x))).trans ?_
    have h := nativePositionFirstTaylorRowP_weight_le r κ hr hκ pin Z b
    rw [show Z = U.restrict Sᶜ from rfl, VectorMeasure.variation_restrict hS.compl] at h
    exact h
  change (∫⁻ x, Wout x ∂(A U - P U).variation) ≤ (C+C) * (B * ∫⁻ x, W' x ∂U.variation)
  have hDiff : (∫⁻ x, Wout x ∂(A U - P U).variation) ≤ (C+C)*(∫⁻ x in Sᶜ, W x ∂U.variation) := by
    rw [hDifference, add_mul]
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add hTZ hPZ
  have hTail : (∫⁻ x in Sᶜ, W x ∂U.variation) ≤ B*(∫⁻ x, W' x ∂U.variation) := by
    have hPoint (x : X) (hx : x ∈ Sᶜ) : W x ≤ B*W' x := by
      obtain ⟨_, hp, hq, hl⟩ := (exists_nativeJet_scaledCoherentLift t r hr pin).choose_spec
      have hBad : u x ≠ v x ∨ (referenceUV_liftSign
          (fun j => referenceUV_liftImageIndex t (x j-x pin) (u x j))) ≠ 1 := by
        simpa only [S, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] using hx
      have hLen := wardScaledCoherentLift_steinerLength_le_of_change pin t r hr x (u x)
        (hp x) (hq x) (hl x) hBad
      unfold W W' B referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm (Real.exp _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hLen (show 0 ≤ 2*(κ'-κ) by linarith)]
    refine (setLIntegral_mono' hS.compl hPoint).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
    have hMeas : Measurable W' :=
      (referencePlanar_steinerWeight_measurable κ').comp (measurable_const_smul r)
    rw [lintegral_const_mul _ hMeas]
  exact hDiff.trans (mul_le_mul' le_rfl hTail)

/-- The first Taylor branch transports the signed input defect and
adds the same-input winding cost of the plane row. -/
theorem wardFirstTrim_winding_le
    {f m : ℕ} (pin : Fin f ⊕ Fin m) (t r κ κ' : ℝ)
    [Fact (0 < t)] [Fact (0 < r*t)] [Fact (0 < (r/2)*t)]
    (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ < κ')
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂U.variation) < ⊤)
    (hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) < ⊤)
    (b : Fin f × Fin 2) :
    let G := nativePositionTrimGeometryT t r hr
    let A (ξ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :=
      nativePositionFirstTaylorRow (G.firstLift pin) (G.firstSigned pin ξ) b
    let P := nativePositionFirstTaylorRow (referenceUV_reanchor pin) V b
    let C := ENNReal.ofReal (r⁻¹ * (2880 / (κ/2)^6 * Real.exp (2*κ)))
    let B := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (r*t/2)-1)))
    (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x) ∂(A U-P).variation) ≤
      C * (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U-V).variation) +
        (C+C) * (B * ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) := by
  intro G A P C B
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  have hV : (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂V.variation) < ⊤ :=
    (lintegral_mono fun x => (referencePlanar_torusSteinerWeight_le_planar (r*t) κ hκ.le (r • x)).trans
      (referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le (r • x))).trans_lt hStrong
  obtain ⟨_, J, _, hRows, _, _, hDiff, _⟩ :=
    exists_nativeJetSquareFirstTrimBranches 0 0 t r κ hr hκ pin
  have hJ (ξ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : J ξ b = A ξ :=
    congrFun (hRows ξ).2 b
  have hStep := (hDiff U V hU hV b).2
  rw [hJ U, hJ V] at hStep
  rw [show A U - P = (A U - A V) + (A V - P) by abel]
  refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
  rw [lintegral_add_measure]
  exact add_le_add hStep (wardFirstTrim_sameInput_winding_le pin t r κ κ' hr hκ hκ' V hStrong b)

end TiltedIsing.Impl.RG.Weak51.WardMerger
