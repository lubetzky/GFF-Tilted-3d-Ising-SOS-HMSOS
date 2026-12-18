-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceProjectedFourier
import TiltedIsing.Impl.RG.RouteBReferenceMixedReciprocal
import TiltedIsing.Impl.RG.RenormalizedTreePhysicalLocalization
import Mathlib.Tactic

/-! # Reciprocal support of the exterior-projected Route B UV rows -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

private theorem mixedSample_hasSum_zero_of_reciprocal
    (G : AdaptedInfraredCutoffData) (f m : ℕ) (hf : 2 ≤ f)
    (b : ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ)
    (hrec : InfraredReciprocalMomentum (∑ i, q i)) (hne : (∑ i, q i) ≠ 0)
    (hq : ∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius G f m hf b i)
    (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure W.variation]
    (hpin : ∀ᵐ x ∂W.variation, x (.inl ⟨0, by omega⟩) = 0) :
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      routeBReferenceMixedSample G f m hf b W y.val *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) 0 := by
  let R (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ nativeUVC3LatticeSlots f m hf
  let U := W.map R
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let E (x : Fin (f+m-1+1) → ℝ × ℝ) := e ∘ x
  let ν := U.map E
  have : IsFiniteMeasure U.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  have hU : ∀ᵐ x ∂U.variation, x 0 = 0 := by
    refine ae_mono VectorMeasure.variation_map_le
      ((ae_map_iff hR.aemeasurable ((measurable_pi_apply 0) (measurableSet_singleton 0))).mpr ?_)
    simpa only [R, Function.comp_apply, nativeUVC3LatticeSlots_zero, Set.mem_singleton_iff]
      using hpin
  let d := routeBReferenceSlotRadius G f m hf b
  have hroot : d 0 = jetEnlargedSamplingRadius G 0 := by
    simp [d, routeBReferenceSlotRadius, nativeUVC3LatticeSlots_zero]
  obtain ⟨hF54, hF54π⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0
  have hd (i) : 0 < d i := by
    cases h : nativeUVC3LatticeSlots f m hf i <;>
      simp [d, routeBReferenceSlotRadius, h, hF54, hb]
  have hdπ (i) : 2 * d i < Real.pi := by
    cases h : nativeUVC3LatticeSlots f m hf i <;>
      simp [d, routeBReferenceSlotRadius, h, hF54π, hbπ]
  exact routeB_sampling_pinned_hasSum_zero_of_reciprocal G 0 (f+m-1) d hd hdπ hroot
    q (hq 0) (fun i => (hq i.succ).trans (by linarith [hdπ i.succ, hd i.succ]))
    hrec hne ν (referencePlanar_positionMap_pin e 0 U hU)

private theorem repin_hasSum_of_reciprocal {n : ℕ} (π : Equiv.Perm (Fin (n+1)))
    (q : Fin (n+1) → ℝ × ℝ) (hq : InfraredReciprocalMomentum (∑ i, q i))
    (K : RGAnchoredPositionTuple n → ℂ)
    (h : HasSum (fun y : RGAnchoredPositionTuple n =>
      K y * ∏ i, o4WardSamplingPhase (q (π i)) (rgIntegerDisplacement (y.val i))) 0) :
    HasSum (fun y : RGAnchoredPositionTuple n => K (jetRelativePermute π y) *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) 0 := by
  have ht (y : RGAnchoredPositionTuple n) :
      (∏ i, o4WardSamplingPhase (q (π i))
        (rgIntegerDisplacement ((jetRelativePermute π y).val i))) =
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)) := by
    have hpos (i) : rgIntegerDisplacement ((jetRelativePermute π y).val i) =
        rgIntegerDisplacement (-y.val (π 0)) + rgIntegerDisplacement (y.val (π i)) := by
      change rgIntegerDisplacement (y.val (π i) - y.val (π 0)) = _
      rw [sub_eq_neg_add, referencePlanar_rgIntegerDisplacement_add]
    simp only [hpos]
    have hchar : o4WardSamplingPhase (∑ i, q i) (rgIntegerDisplacement (-y.val (π 0))) = 1 :=
      infraredReciprocal_character_eq_one hq _
    rw [o4WardSamplingPhase_prod_translate (fun i => q (π i)), Equiv.sum_comp π q,
      hchar, one_mul]
    exact Equiv.prod_comp π (fun i => o4WardSamplingPhase (q i)
      (rgIntegerDisplacement (y.val i)))
  have H := (jetRelativePermute π).hasSum_iff.mpr h
  change HasSum (fun y => K (jetRelativePermute π y) *
    ∏ i, o4WardSamplingPhase (q (π i))
      (rgIntegerDisplacement ((jetRelativePermute π y).val i))) 0 at H
  simpa only [ht] using H

/-- The signed field average of the mixed UV endpoint has zero Fourier
mass in each nonzero reciprocal sector on the joint field/source band. -/
theorem routeBReferenceUVSample_mixed_projected_hasSum_zero_of_reciprocal
    (G : AdaptedInfraredCutoffData) (g : ℝ)
    (V : RouteBReferenceOrders) (f m : ℕ) (hf : 2 ≤ f)
    (α : Fin f → Bool × Bool) (weight : (Fin m → Bool) → ℂ)
    (hfin : ∀ (π : Equiv.Perm (Fin f)) χ,
      (∑' r, (((g : ℂ) / (packet7C3Parameters G).discriminant)^r •
        V f m hf χ (α ∘ π) r).variation Set.univ) ≠ ⊤)
    (hp : ∀ (π : Equiv.Perm (Fin f)) χ r,
      ∀ᵐ x ∂(V f m hf χ (α ∘ π) r).variation, x (.inl ⟨0, by omega⟩) = 0)
    (b : ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ)
    (hrec : InfraredReciprocalMomentum (∑ i, q i)) (hne : (∑ i, q i) ≠ 0)
    (hq : ∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius G f m hf b i) :
    let W (π : Equiv.Perm (Fin f)) (χ : Fin m → Bool) :=
      routeBReferenceUVMeasure G g V f m hf χ (α ∘ π) (hfin π χ)
    let p := routeBReferenceFieldPerm (m := m) hf
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * routeBReferenceMixedSample G f m hf b (W π χ)
          (jetRelativePermute (p π) y).val) *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) 0 := by
  classical
  intro W p
  let P (y : RGAnchoredPositionTuple (f+m-1)) :=
    ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
  have hrow (π : Equiv.Perm (Fin f)) (χ : Fin m → Bool) :
      HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
        routeBReferenceMixedSample G f m hf b (W π χ) (jetRelativePermute (p π) y).val *
          P y) 0 := by
    have hr (i) : routeBReferenceSlotRadius G f m hf b (p π i) =
        routeBReferenceSlotRadius G f m hf b i := by
      simp only [p, routeBReferenceSlotRadius, routeBReferenceFieldPerm, Equiv.trans_apply,
        Equiv.apply_symm_apply]
      cases nativeUVC3LatticeSlots f m hf i <;> rfl
    have hsum := Equiv.sum_comp (p π) q
    obtain ⟨hW, hpin⟩ := routeBReferenceUVMeasure_finite_and_pinned G g V f m hf χ (α ∘ π)
      (hfin π χ) (hp π χ)
    let : IsFiniteMeasure (W π χ).variation := hW
    exact repin_hasSum_of_reciprocal (p π) q hrec
      (fun y => routeBReferenceMixedSample G f m hf b (W π χ) y.val)
      (mixedSample_hasSum_zero_of_reciprocal G f m hf b hb hbπ
        (q ∘ p π) (hsum ▸ hrec) (hsum ▸ hne) (fun i => hr i ▸ hq (p π i)) (W π χ) hpin)
  have hcolor (π : Equiv.Perm (Fin f)) :
      HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
        (∑ χ, weight χ * routeBReferenceMixedSample G f m hf b (W π χ)
          (jetRelativePermute (p π) y).val) * P y) 0 := by
    simpa only [mul_zero, Finset.sum_const_zero, ← mul_assoc, ← Finset.sum_mul] using
      (hasSum_sum (s := Finset.univ) fun χ _ => (hrow π χ).mul_left (weight χ))
  simpa only [mul_zero, Finset.sum_const_zero, ← mul_assoc, ← Finset.sum_mul, P] using
    (hasSum_sum (s := Finset.univ) fun π _ => (hcolor π).mul_left
      (Equiv.Perm.sign π : ℂ)).mul_left (f.factorial : ℂ)⁻¹

end TiltedIsing.Impl.RG.Packet3
