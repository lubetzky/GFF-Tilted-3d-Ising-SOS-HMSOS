-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
import TiltedIsing.Impl.Reference.W4B1OrdinarySector
import Mathlib.Tactic

/-! # Configuration-space projection and the ordinary plane receiver -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 PlaneContract

private theorem projectedPlaneLeaf (D : AdaptedInfraredCutoffData) {f n : ℕ}
    (β : Fin f → SelectedPlaneLeg) (π : Equiv.Perm (Fin f))
    (M : VectorMeasure (Pos f n) ℂ) (p : Slots f n → Plane) :
    let e := Equiv.sumCongr π (Equiv.refl (Fin n))
    let E : Pos f n ≃ᵐ Pos f n := MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) e
    let β' l : SelectedPlaneLeg := (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)
    receiverLeaf D (M.map E) (selectedPlaneDirections ∘ β) p =
      receiverLeaf D M (selectedPlaneDirections ∘ β') (p ∘ e) := by
  intro e E β'
  unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
  rw [VectorMeasure.integral_map_equiv]
  congr 1
  · exact (Equiv.prod_comp π (fun i => planeDerivFactor (packet7C3Parameters D)
      (packet7C3PositionScale_pos D) (p (.inl i)) (selectedPlaneDirections (β i)))).symm
  · apply congrArg (fun F : Pos f n → ℂ =>
      ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; M])
    funext x
    unfold planeLeafPhase
    refine (Fintype.prod_equiv e _ _ ?_).symm
    intro l
    have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ × ℝ) x l
    change Complex.exp (planeLinePairing _ _ (p (e l)) (x l)) =
      Complex.exp (planeLinePairing _ _ (p (e l)) (E x (e l)))
    rw [h]

private theorem receiverAlt_selectedJets {f n : ℕ}
    (γ : Fin f → Bool × Bool) (p : Slots f n → Plane)
    (T : ReceiverLegs f → (Slots f n → Plane) → ℂ) :
    receiverAlt γ p T =
      ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
        ∑ δ : Fin f → JetMultiIndex,
          T (fun l => (γ (π l), δ (π l))) (p ∘ Equiv.sumCongr π (Equiv.refl (Fin n))) := by
  unfold receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg (fun z : ℂ => (π.sign : ℂ) * z) ?_
  let E : (Fin f → JetMultiIndex) ≃ {β : ReceiverLegs f // (fun k => (β k).1) = γ ∘ π} := {
    toFun δ := ⟨fun l => (γ (π l), δ (π l)), rfl⟩
    invFun β l := (β.val (π.symm l)).2
    left_inv δ := by funext l; simp
    right_inv β := by
      apply Subtype.ext
      funext l
      exact Prod.ext (congrFun β.property l).symm (by simp) }
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  exact (Equiv.sum_comp E (fun β =>
    T β.val (p ∘ Equiv.sumCongr π (Equiv.refl (Fin n))))).symm

/-- Summing derivative assignments after projecting the incoming
measures gives the signed exterior receiver divided by the field
factorial. The labels on the unprojected receiver use the complementary
colour bit. -/
theorem packet9RouteBReference_projectedSeedLeaf_eq_receiverAction
    (D : AdaptedInfraredCutoffData) {f n : ℕ} (B : SelectedPlaneWords)
    (col : Fin n → Fin 3) (χ τ : Fin f → Bool) (p : Slots f n → Plane)
    (hB : ∀ β : ReceiverLegs f, IsFiniteMeasure (B f n β col).variation) :
    let U (β : ReceiverLegs f) :=
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    (∑ δ : Fin f → JetMultiIndex,
      let β := fun l => ((χ l, τ l), δ l)
      receiverLeaf D (U β) (selectedPlaneDirections ∘ β) p) =
      (f.factorial : ℂ)⁻¹ * receiverAction D B col (fun l => (χ l, !τ l)) p := by
  intro U
  let β (δ : Fin f → JetMultiIndex) : ReceiverLegs f := fun l => ((χ l, τ l), δ l)
  let β' (π : Equiv.Perm (Fin f)) (δ : Fin f → JetMultiIndex) : ReceiverLegs f :=
    fun l => ((χ (π l), !τ (π l)), δ (π l))
  let e (π : Equiv.Perm (Fin f)) := Equiv.sumCongr π (Equiv.refl (Fin n))
  let E (π : Equiv.Perm (Fin f)) : Pos f n ≃ᵐ Pos f n :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) (e π)
  let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => n) (v := 0)
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) p
  have hF : Measurable F := measurable_planeLeafPhase _ _ _
  have hNorm (x) : ‖F x‖ ≤ 1 :=
    (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => n) (v := 0)
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) p x).le
  have hCoordinates (π) : (fun x : Pos f n => x ∘ Sum.map π.symm id) = E π := by
    funext x l
    have h := MeasurableEquiv.piCongrLeft_apply_apply (e π) (β := fun _ => ℝ × ℝ) x ((e π).symm l)
    rw [(e π).apply_symm_apply] at h
    exact (h.trans (by cases l <;> rfl)).symm
  have hRead (δ : Fin f → JetMultiIndex) :
      receiverLeaf D (U (β δ)) (selectedPlaneDirections ∘ β δ) p =
        ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) *
          receiverLeaf D (B f n (β' π δ) col) (selectedPlaneDirections ∘ β' π δ) (p ∘ e π) := by
    let M (π : Equiv.Perm (Fin f)) := (B f n (β' π δ) col).map (E π)
    have hM (π) : IsFiniteMeasure (M π).variation := by
      let := hB (β' π δ)
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    have hUse : U (β δ) = ∑ π, ((π.sign : ℂ) / (f.factorial : ℂ)) • M π := by
      unfold U
      apply Finset.sum_congr rfl
      intro π _
      rw [hCoordinates π]
    have hEach (π : Equiv.Perm (Fin f)) :
        receiverLeaf D (M π) (selectedPlaneDirections ∘ β δ) p =
          receiverLeaf D (B f n (β' π δ) col) (selectedPlaneDirections ∘ β' π δ) (p ∘ e π) :=
      projectedPlaneLeaf D (β δ) π (B f n (β' π δ) col) p
    rw [hUse]
    simp_rw [← hEach]
    unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
    rw [VectorMeasure.integral_finsetSum_vectorMeasure, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro π _
      let := hM π
      rw [integral_complex_smul_vectorMeasure _ _ _ hF hNorm]
      ring
    · intro π _
      let := hM π
      have : IsFiniteMeasure (((π.sign : ℂ) / (f.factorial : ℂ)) • M π).variation := by
        rw [VectorMeasure.variation_smul]
        infer_instance
      exact Integrable.of_bound (C := 1) hF.aestronglyMeasurable
        (Filter.Eventually.of_forall hNorm)
  change (∑ δ, receiverLeaf D (U (β δ)) (selectedPlaneDirections ∘ β δ) p) = _
  simp_rw [hRead]
  rw [Finset.sum_comm]
  unfold receiverAction
  rw [receiverAlt_selectedJets, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [β', e, ← Finset.mul_sum, div_eq_mul_inv]
  ring

/-- The ordinary prepared kinetic correction is already supported on
first derivative Dirac contacts, so taking its local readout preserves
the full plane symbol. -/
theorem packet9RouteBReference_seedKinetic_action_eq_local
    (D : AdaptedInfraredCutoffData) (g : ℝ) (γ : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) :
    receiverAction D (selectedP180KineticSubtraction D g 0) Fin.elim0 γ p =
      receiverLocalAction D (selectedP180KineticSubtraction D g 0) Fin.elim0 γ p := by
  classical
  let B := selectedP180KineticSubtraction D g 0
  have hLeaf (β : ReceiverLegs 2) (p' : Slots 2 0 → Plane) :
      receiverLeaf D (B 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p' =
        receiverLocal D (selectedPlaneDirections ∘ β) (B 2 0 β Fin.elim0) p' := by
    let C (a : Fin 2) : Prop :=
      (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
        selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a]
    let t := ∑ a : Fin 2, if C a then
      nativePositionKineticContacts D g 0 0 (nativePositionKineticLabel (β 0).1.1 a) else 0
    have hB : B 2 0 β Fin.elim0 = -VectorMeasure.dirac 0 t := by
      simp only [B, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub]
      rfl
    by_cases ht : t = 0
    · rw [hB, ht]
      simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, receiverLocal, planeTrimLocal,
        planeFirstMoment]
    · have hC : ∃ a, C a := by
        by_contra! h
        exact ht (Finset.sum_eq_zero fun a _ => ite_eq_right (h a))
      obtain ⟨a, ha⟩ := hC
      have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 1 := by
        simp [ordinaryJetOrder, Fin.sum_univ_two, ha.2.1, ha.2.2]
      have hPin : -(VectorMeasure.dirac (0 : Pos 2 0) t) = VectorMeasure.dirac 0 (-t) := by
        ext E hE
        by_cases h0 : (0 : Pos 2 0) ∈ E
        · simp [VectorMeasure.dirac_apply_of_mem hE h0]
        · simp [VectorMeasure.dirac_apply_of_notMem h0]
      rw [hB, hPin]
      simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout, planeLeafPhase,
        planeLinePairing_apply, receiverLocal, planeTrimLocal, hOrder, ContinuousLinearMap.mul_apply']
  unfold receiverAction receiverLocalAction
  apply congrArg (receiverAlt γ p)
  funext β p'
  exact hLeaf β p'

/-- The prepared quadratic receiver is the sum of the normalized UV
receiver and the local kinetic subtraction at the same momenta. -/
theorem packet9RouteBReference_seedPrepared_receiverAction
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (γ : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) :
    let N : SelectedPlaneWords := fun f n β col =>
      (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) •
        packet9RouteBReferencePlaneSeed D g c V hfin f n β col
    receiverAction D (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)) Fin.elim0 γ p =
      receiverAction D N Fin.elim0 γ p +
        receiverLocalAction D (selectedP180KineticSubtraction D g 0) Fin.elim0 γ p := by
  classical
  intro N
  rw [← packet9RouteBReference_seedKinetic_action_eq_local]
  let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
  let K := selectedP180KineticSubtraction D g 0
  have hB (β : ReceiverLegs 2) :
      B 2 0 β Fin.elim0 = N 2 0 β Fin.elim0 + K 2 0 β Fin.elim0 := by
    simp [B, N, K, selectedP180KineticSubtraction, prepared, sub_eq_add_neg]
  have hLeaf (β : ReceiverLegs 2) (p' : Slots 2 0 → Plane) :
      receiverLeaf D (B 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p' =
        receiverLeaf D (N 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p' +
          receiverLeaf D (K 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p' := by
    let F := planeLeafPhase (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) p'
    have hF : Measurable F := measurable_planeLeafPhase _ _ _
    have hNorm (x) : ‖F x‖ ≤ 1 :=
      (norm_planeLeafPhase (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
        (packet7C3Parameters D) (packet7C3PositionScale_pos D) p' x).le
    have : IsFiniteMeasure (N 2 0 β Fin.elim0).variation := by
      let := packet9RouteBReferencePlaneSeed_finite D g c V hfin 2 0 β Fin.elim0
      simp only [N, VectorMeasure.variation_smul]
      infer_instance
    have : IsFiniteMeasure (K 2 0 β Fin.elim0).variation := by
      simp only [K, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub,
        VectorMeasure.variation_neg]
      infer_instance
    rw [hB]
    unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
    rw [VectorMeasure.integral_add_vectorMeasure, mul_add]
    all_goals
      exact Integrable.of_bound (C := 1) hF.aestronglyMeasurable
        (Filter.Eventually.of_forall hNorm)
  change receiverAction D B Fin.elim0 γ p = _ + receiverAction D K Fin.elim0 γ p
  simp only [receiverAction, receiverAlt, hLeaf, mul_add, Finset.sum_add_distrib]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
