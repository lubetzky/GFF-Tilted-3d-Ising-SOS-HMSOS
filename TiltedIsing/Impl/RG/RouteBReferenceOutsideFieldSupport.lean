-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceProjectedFourier

/-! # Support of the mixed field and source Fourier sample -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

/-- The mixed sample vanishes when a conserving Fourier word puts one
slot outside its sampling cutoff. The tail momenta stay in the principal
Fourier cell so that the slot multiplier is evaluated at that momentum. -/
theorem routeBReferenceMixedSample_hasSum_zero_of_cutoff
    (G : AdaptedInfraredCutoffData) (f m : ℕ) (hf : 2 ≤ f)
    (b : ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure W.variation]
    (hpin : ∀ᵐ x ∂W.variation, x (.inl ⟨0, by omega⟩) = 0)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hsum : ∑ i, q i = 0) (hq : ∀ i, ‖q i‖ ≤ Real.pi)
    (i : Fin (f+m-1+1))
    (hi : jetCircularSamplingCutoff (routeBReferenceSlotRadius G f m hf b i) (q i) = 0) :
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      routeBReferenceMixedSample G f m hf b W y.val *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) 0 := by
  let R (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ nativeUVC3LatticeSlots f m hf
  let U := W.map R
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let ν := U.map (fun x => e ∘ x)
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
  have hd (j) : 0 < d j := by
    cases h : nativeUVC3LatticeSlots f m hf j <;>
      simp [d, routeBReferenceSlotRadius, h, hF54, hb]
  have hdπ (j) : 2 * d j < Real.pi := by
    cases h : nativeUVC3LatticeSlots f m hf j <;>
      simp [d, routeBReferenceSlotRadius, h, hF54π, hbπ]
  obtain ⟨hF, hread⟩ := routeB_sampling_pinned_fourier G 0 (f+m-1) d hd hdπ hroot q
    (fun j => hq j.succ) hsum ν (referencePlanar_positionMap_pin e 0 U hU)
  have hprod : (∏ j, jetCircularSamplingCutoff (d j) (q j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hprod, zero_mul] at hread
  exact hread ▸ hF.hasSum

/-- Exterior averaging preserves the vanishing outside a slot cutoff.
The field permutation moves the rejected momentum and its field slot
together. -/
theorem routeBReferenceUVSample_mixed_projected_hasSum_zero_of_cutoff
    (G : AdaptedInfraredCutoffData) (g : ℝ)
    (V : RouteBReferenceOrders) (f m : ℕ) (hf : 2 ≤ f)
    (α : Fin f → Bool × Bool) (weight : (Fin m → Bool) → ℂ)
    (hfin : ∀ (π : Equiv.Perm (Fin f)) χ,
      (∑' r, (((g : ℂ) / (packet7C3Parameters G).discriminant)^r •
        V f m hf χ (α ∘ π) r).variation Set.univ) ≠ ⊤)
    (hp : ∀ (π : Equiv.Perm (Fin f)) χ r,
      ∀ᵐ x ∂(V f m hf χ (α ∘ π) r).variation, x (.inl ⟨0, by omega⟩) = 0)
    (b : ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hsum : ∑ i, q i = 0) (hq : ∀ i, ‖q i‖ ≤ Real.pi)
    (i : Fin (f+m-1+1))
    (hi : jetCircularSamplingCutoff (routeBReferenceSlotRadius G f m hf b i) (q i) = 0) :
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
  let K (π : Equiv.Perm (Fin f)) (y : RGAnchoredPositionTuple (f+m-1)) : ℂ :=
    ∑ χ, weight χ * routeBReferenceMixedSample G f m hf b (W π χ) y.val
  have hlabel (π : Equiv.Perm (Fin f)) (χ : Fin m → Bool) :
      HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
        routeBReferenceMixedSample G f m hf b (W π χ) y.val *
          ∏ j, o4WardSamplingPhase (q (p π j)) (rgIntegerDisplacement (y.val j))) 0 := by
    obtain ⟨hW, hpin⟩ :=
      routeBReferenceUVMeasure_finite_and_pinned G g V f m hf χ (α ∘ π) (hfin π χ) (hp π χ)
    letI : IsFiniteMeasure (W π χ).variation := hW
    have hr (j) : routeBReferenceSlotRadius G f m hf b (p π j) =
        routeBReferenceSlotRadius G f m hf b j := by
      simp only [p, routeBReferenceSlotRadius, routeBReferenceFieldPerm, Equiv.trans_apply,
        Equiv.apply_symm_apply]
      cases nativeUVC3LatticeSlots f m hf j <;> rfl
    let j := (p π).symm i
    have hj : p π j = i := (p π).apply_symm_apply i
    have hcut : jetCircularSamplingCutoff (routeBReferenceSlotRadius G f m hf b j)
        ((q ∘ p π) j) = 0 := by
      rw [← hr j, Function.comp_apply, hj]
      exact hi
    exact routeBReferenceMixedSample_hasSum_zero_of_cutoff G f m hf b hb hbπ (W π χ)
      hpin (q ∘ p π) ((Equiv.sum_comp (p π) q).trans hsum) (fun j => hq (p π j)) j hcut
  have hsumLabel (π : Equiv.Perm (Fin f)) :
      HasSum (fun y => K π y *
        ∏ j, o4WardSamplingPhase (q (p π j)) (rgIntegerDisplacement (y.val j))) 0 := by
    have H := hasSum_sum (s := (Finset.univ : Finset (Fin m → Bool)))
      (fun χ _ => (hlabel π χ).mul_left (weight χ))
    simpa only [← mul_assoc, ← Finset.sum_mul, mul_zero, Finset.sum_const_zero, K] using H
  simpa only [mul_zero, Finset.sum_const_zero] using
    routeB_hasSum_exterior_test p q hsum K (fun _ => 0) hsumLabel

end TiltedIsing.Impl.RG.Packet3
