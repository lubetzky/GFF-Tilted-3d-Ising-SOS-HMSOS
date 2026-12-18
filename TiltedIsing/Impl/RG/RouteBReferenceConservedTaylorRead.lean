-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimLeaf
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedLeafDirections
import TiltedIsing.Impl.RG.RouteBReferenceCompactMarkedMeasure
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryOccurrenceMass
import Mathlib.Tactic

/-! # Conserved Taylor read under an occurrence permutation -/

public section

open Filter MeasureTheory Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem planePairing_displacement_eq_sum
    (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (q : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane) (hq : ∑ a, q a = 0)
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    planeLinePairing P hs (q (.inl 1)) (x (.inl 1) - x (.inl 0)) =
      ∑ a, planeLinePairing P hs (q a) (x a) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hq ⊢
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hq ⊢
  have hneg : q (.inl 0) = -q (.inl 1) := eq_neg_of_add_eq_zero_left hq
  rw [hneg]
  simp [planeLinePairing_apply, inner_sub_right]
  ring

/-- On conserved momenta, the local Taylor polynomial of a reanchored
ordinary occurrence agrees with that of its parent cut with permuted
momenta. The moment assumption is on the cut before reanchoring. -/
theorem packet9RouteB_ordinaryTaylor_eq_of_reanchor_permutation
    {f : ℕ} (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (pin : Fin f ⊕ Fin 0) (π : Equiv.Perm (Fin f)) (dirs : Fin f → List (Fin 2))
    (q : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hq : ∑ a, q a = 0)
    (V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hMoment : ∀ a b, Integrable (fun x => ‖x a - x b‖) V.variation) :
    let e := Equiv.sumCongr π (Equiv.refl (Fin 0))
    planeTrimLocal P hs (dirs ∘ π) (V.map (fun x => referenceUV_reanchor pin (x ∘ e))) q =
      planeTrimLocal P hs dirs V (q ∘ e.symm) := by
  classical
  intro e
  let u (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := x ∘ e
  let re (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := referenceUV_reanchor pin (u x)
  have hu : Measurable u := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hRe : Measurable re := (referenceUV_reanchor_measurable pin).comp hu
  have hMass : (V.map re) univ = V univ := by
    rw [VectorMeasure.map_apply _ hRe MeasurableSet.univ, Set.preimage_univ]
  have hOrder : ordinaryJetOrder (dirs ∘ π) = ordinaryJetOrder dirs :=
    Equiv.sum_comp π (fun k => (dirs k).length)
  change planeTrimLocal P hs (dirs ∘ π) (V.map re) q = _
  simp only [planeTrimLocal, hOrder, hMass]
  split_ifs with h4 hSlope hQuad
  · rfl
  · congr 1
    exact Fintype.prod_equiv π _ _ (fun k => by simp [e])
  · obtain ⟨rfl,_⟩ := hQuad
    congr 1
    simp only [planeFirstMoment, dite_eq_left (show 1 < 2 by decide)]
    let F (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
      planeLinePairing P hs (q (.inl 1)) (x (.inl 1) - x (.inl 0))
    have hF : Measurable F := by
      apply Continuous.measurable
      dsimp [F]
      simp only [planeLinePairing_apply]
      fun_prop
    have hDisplacement (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
        re x (.inl 1) - re x (.inl 0) = u x (.inl 1) - u x (.inl 0) := by
      simp only [re, referenceUV_reanchor]
      abel
    have hInt : V.Integrable (F ∘ re) := by
      let C := ‖planeLinePairing P hs (q (.inl 1)) (planeUnit 0)‖ +
        ‖planeLinePairing P hs (q (.inl 1)) (planeUnit 1)‖
      refine ((hMoment (e (.inl 1)) (e (.inl 0))).const_mul C).mono'
        (hF.comp hRe).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simpa only [F, Function.comp_apply, hDisplacement, u] using
        norm_planeLinePairing_le P hs (q (.inl 1)) (u x (.inl 1) - u x (.inl 0))
    change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; V.map re]) = _
    rw [VectorMeasure.integral_map hRe hF.aestronglyMeasurable hInt]
    congr 1
    funext x
    have hq' : ∑ a, (q ∘ e.symm) a = 0 := (Equiv.sum_comp e.symm q).trans hq
    change planeLinePairing P hs (q (.inl 1)) (re x (.inl 1) - re x (.inl 0)) =
      planeLinePairing P hs ((q ∘ e.symm) (.inl 1)) (x (.inl 1) - x (.inl 0))
    rw [hDisplacement, planePairing_displacement_eq_sum P hs q hq (u x),
      planePairing_displacement_eq_sum P hs (q ∘ e.symm) hq' x]
    exact Fintype.sum_equiv e _ _ (fun i => by simp [u])
  · rfl

/-- The full Taylor-subtracted receiver read ignores reanchoring at
conserved momenta and reads the parent cut at the permuted tuple. A
scalar already attached to the measure is carried through this identity. -/
theorem packet9RouteB_ordinaryRemainder_eq_of_reanchor_permutation
    {f : ℕ} (D : AdaptedInfraredCutoffData) (pin : Fin f ⊕ Fin 0) (π : Equiv.Perm (Fin f))
    (dirs : Fin f → List (Fin 2)) (q : Slots f 0 → ReferenceSamplingPlane) (hq : ∑ a, q a = 0)
    (V : VM f 0) [IsFiniteMeasure V.variation]
    (hMoment : ∀ a b, Integrable (fun x => ‖x a - x b‖) V.variation) :
    let e := Equiv.sumCongr π (Equiv.refl (Fin 0))
    let U := V.map (fun x => referenceUV_reanchor pin (x ∘ e))
    receiverLeaf D U (dirs ∘ π) q - receiverLocal D (dirs ∘ π) U q =
      receiverLeaf D V dirs (q ∘ e.symm) - receiverLocal D dirs V (q ∘ e.symm) := by
  intro e U
  let P := packet7C3Parameters D
  let hs := packet7C3PositionScale_pos D
  have hLocal : receiverLocal D (dirs ∘ π) U q = receiverLocal D dirs V (q ∘ e.symm) :=
    packet9RouteB_ordinaryTaylor_eq_of_reanchor_permutation P hs pin π dirs q hq V hMoment
  rw [hLocal]
  congr 1
  unfold receiverLeaf planeLeafSymbolTerm
  have hRead := planeLeafReadout_signed_reanchoredPerm P hs V e pin 1 q hq
  simp only [one_smul, Complex.ofReal_one, one_mul] at hRead
  rw [show planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0)
    P hs U q = _ from hRead]
  congr 1
  exact Fintype.prod_equiv π _ _ (fun k => by simp [e])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
