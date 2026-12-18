-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingPlaneFourier
import TiltedIsing.Impl.Reference.PlaneMarkedTrimComplexScale
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import Mathlib.Tactic.FunProp

/-! # Preparation of the ordinary exterior Taylor read -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem receiverLocal_scale_add_dirac
    {f : ℕ} (D : AdaptedInfraredCutoffData)
    (d : Fin f → List (Fin 2)) (U : VM f 0) (c k : ℂ) (p : Slots f 0 → Plane)
    (hm : ∀ a b, Integrable (fun x : Pos f 0 => ‖x a - x b‖) U.variation) :
    receiverLocal D d (c • U + VectorMeasure.dirac 0 k) p =
      c * receiverLocal D d U p + receiverLocal D d (VectorMeasure.dirac 0 k) p := by
  simp only [receiverLocal]
  unfold planeTrimLocal
  split_ifs
  · simp [smul_eq_mul]
  · simp [smul_eq_mul]
    ring
  · rename_i h
    have hf : 1 < f := by omega
    simp only [planeFirstMoment, dite_eq_left hf]
    let a : Slots f 0 := .inl ⟨0, by omega⟩
    let b : Slots f 0 := .inl ⟨1, hf⟩
    let P := packet7C3Parameters D
    let hs := packet7C3PositionScale_pos D
    let F (x : Pos f 0) := planeLinePairing P hs (p b) (x b - x a)
    have hF : Measurable F := by
      apply Continuous.measurable
      dsimp [F]
      simp only [planeLinePairing_apply]
      fun_prop
    have hI : U.Integrable F := by
      refine ((hm b a).const_mul (‖planeLinePairing P hs (p b) (planeUnit 0)‖ +
        ‖planeLinePairing P hs (p b) (planeUnit 1)‖)).mono' hF.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x => norm_planeLinePairing_le P hs (p b) (x b - x a)
    have hScaled : (c • U).Integrable F := by
      change Integrable F (c • U).variation
      rw [VectorMeasure.variation_smul]
      exact hI.smul_measure_nnreal
    have hDirac : (VectorMeasure.dirac 0 k).Integrable F := by
      change Integrable F (VectorMeasure.dirac 0 k).variation
      rw [VectorMeasure.variation_dirac]
      exact (integrable_dirac (by simp : ‖F 0‖ₑ < ⊤)).smul_measure_nnreal
    let : IsFiniteMeasure U.variation := complexMeasure_isFiniteMeasure_variation U
    have hAdd := VectorMeasure.integral_add_vectorMeasure
      (B := ContinuousLinearMap.mul ℝ ℂ) hScaled hDirac
    have hScale := vectorIntegral_smul_complexMeasure U c F hF hI
    dsimp only [F, P, hs, a, b] at hAdd hScale
    rw [hAdd, hScale]
    simp [smul_eq_mul]
    ring
  · simp

/-- The fixed-word ordinary Taylor polynomial scales with the outgoing divisor
and receives the signed kinetic atom in the degree-two fibre. -/
theorem packet9RouteB_preparedReceiverLocal_eq
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V : SelectedPlaneWords)
    {f : ℕ} (β : ReceiverLegs f) (col : Fin 0 → Fin 3) (p : Slots f 0 → Plane)
    (hm : ∀ a b, Integrable (fun x : Pos f 0 => ‖x a - x b‖) (V f 0 β col).variation) :
    receiverLocal D (selectedPlaneDirections ∘ β) (prepared D g j V f 0 β col) p =
      (nativeDivisor D g j)⁻¹ ^ (f/2) *
        receiverLocal D (selectedPlaneDirections ∘ β) (V f 0 β col) p +
      receiverLocal D (selectedPlaneDirections ∘ β)
        (selectedP180KineticSubtraction D g j f 0 β col) p := by
  classical
  let K := selectedP180KineticSubtraction D g j f 0 β col
  have hPrep : prepared D g j V f 0 β col =
      (nativeDivisor D g j)⁻¹ ^ (f/2) • V f 0 β col + K := by
    simp [K, selectedP180KineticSubtraction, prepared, nativeDivisor_eq_one_add_stepRatio, sub_eq_add_neg]
  have hK : ∃ k : ℂ, K = VectorMeasure.dirac 0 k := by
    rcases f with _ | _ | _ | f
    · exact ⟨0, by simp [K, selectedP180KineticSubtraction, prepared]⟩
    · exact ⟨0, by simp [K, selectedP180KineticSubtraction, prepared]⟩
    · simp only [K, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub]
      refine ⟨-(∑ a : Fin 2, if
        (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
          selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a]
        then nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (β 0).1.1 a)
        else 0), ?_⟩
      ext E hE
      by_cases h0 : (0 : Pos 2 0) ∈ E
      · simp [VectorMeasure.dirac_apply_of_mem hE h0]
      · simp [VectorMeasure.dirac_apply_of_notMem h0]
    · exact ⟨0, by simp [K, selectedP180KineticSubtraction, prepared]⟩
  obtain ⟨k,hk⟩ := hK
  change _ = _ + receiverLocal D _ K p
  rw [hPrep, hk]
  exact receiverLocal_scale_add_dirac D _ _ _ _ _ hm

private theorem kinetic_receiverLeaf_eq_local
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {f : ℕ}
    (β : ReceiverLegs f) (col : Fin 0 → Fin 3) (p : Slots f 0 → Plane) :
    let K := selectedP180KineticSubtraction D g j f 0 β col
    receiverLeaf D K (selectedPlaneDirections ∘ β) p =
      receiverLocal D (selectedPlaneDirections ∘ β) K p := by
  classical
  intro K
  by_cases hf : f = 2
  · subst f
    let C (a : Fin 2) : Prop :=
      (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
        selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a]
    let t := ∑ a : Fin 2, if C a then
      nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (β 0).1.1 a) else 0
    have hK : K = VectorMeasure.dirac 0 (-t) := by
      simp only [K, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub]
      change -VectorMeasure.dirac 0 t = VectorMeasure.dirac 0 (-t)
      ext E hE
      by_cases h0 : (0 : Pos 2 0) ∈ E
      · simp [VectorMeasure.dirac_apply_of_mem hE h0]
      · simp [VectorMeasure.dirac_apply_of_notMem h0]
    by_cases ht : t = 0
    · rw [hK, ht]
      simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, receiverLocal, planeTrimLocal,
        planeFirstMoment]
    · obtain ⟨a, ha⟩ : ∃ a, C a := by
        by_contra! h
        exact ht (Finset.sum_eq_zero fun a _ => ite_eq_right (h a))
      have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 1 := by
        simp [ordinaryJetOrder, Fin.sum_univ_two, ha.2.1, ha.2.2]
      rw [hK]
      simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, planeLeafPhase,
        planeLinePairing_apply, receiverLocal, planeTrimLocal, hOrder, ContinuousLinearMap.mul_apply']
  · have hK : K = 0 := by
      rcases f with _ | _ | _ | f
      all_goals first | exact (hf rfl).elim | simp [K, selectedP180KineticSubtraction, prepared]
    rw [hK]
    simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, receiverLocal, planeTrimLocal,
      planeFirstMoment]

/-- Preparation scales the exterior remainder by the outgoing field divisor.
The kinetic subtraction contributes only to the local action. -/
theorem packet9RouteB_preparedExteriorRemainder_eq
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V : SelectedPlaneWords)
    {f : ℕ} (col : Fin 0 → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane)
    (hm : ∀ (β : ReceiverLegs f) a b,
      Integrable (fun x : Pos f 0 => ‖x a - x b‖) (V f 0 β col).variation) :
    receiverAction D (prepared D g j V) col α p -
        receiverLocalAction D (prepared D g j V) col α p =
      (nativeDivisor D g j)⁻¹ ^ (f/2) *
        (receiverAction D V col α p - receiverLocalAction D V col α p) := by
  classical
  have hRead (β : ReceiverLegs f) (q : Slots f 0 → Plane) :
      receiverLeaf D (prepared D g j V f 0 β col) (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) (prepared D g j V f 0 β col) q =
      (nativeDivisor D g j)⁻¹ ^ (f/2) *
        (receiverLeaf D (V f 0 β col) (selectedPlaneDirections ∘ β) q -
          receiverLocal D (selectedPlaneDirections ∘ β) (V f 0 β col) q) := by
    let : IsFiniteMeasure (V f 0 β col).variation := complexMeasure_isFiniteMeasure_variation _
    rw [packet9RouteBReference_preparedPlaneLeaf_eq, packet9RouteB_preparedReceiverLocal_eq _ _ _ _ _ _ _ (hm β),
      kinetic_receiverLeaf_eq_local D g j β col q, nativeDivisor_eq_one_add_stepRatio]
    ring
  unfold receiverAction receiverLocalAction receiverAlt
  simp only [← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hRead]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
