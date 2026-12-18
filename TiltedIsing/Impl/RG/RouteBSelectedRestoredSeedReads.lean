-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMatchedSeedActions
public import TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection

/-! # Signed shell-zero reads on the same restored state -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- In the one-mark sector above degree two, the Taylor polynomial and
the prescribed contact both vanish. This applies also to the positive-depth
tables generated on the same state. -/
theorem routeB_oneMarkReceiverAction_of_high_degree
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : State) (hκ : 0 < κ) (hMass : incomingMass D g κ V)
    (j f : ℕ) (he : Even f) (hf : 2 < f) (col : Fin 1 → Fin 3)
    (α : Fin f → Bool × Bool) (p : Slots f 1 → Plane) (hp : ∑ a, p a = 0) :
    receiverAction D (receiverWords D g c j (V j)) col α p =
      receiverAction D (prepared D g j (V j)) col α p := by
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 3 := ⟨f - 3, by omega⟩
  have hpos : 0 < k+3 := by omega
  have hm : 1 ≤ 2 := by decide
  have hMass' := receiverActionMassInputs_of_incomingMass D g κ V hκ hMass
  refine receiverAction_of_contacts he hpos hm D g c j (V j) col α p hp
    (hMass'.1 j _ 1 he hpos hm col) (hMass'.2 j _ 1 he hpos hm col) ?_
  simp [receiverAction, receiverLocalAction, receiverAlt, receiverLocal, receiverContact,
    receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]

private theorem restoredQuadraticPreparedAction_add_kinetic
    (D : AdaptedInfraredCutoffData) (g : ℝ) (v : SelectedPlaneWords)
    (hFinite : ∀ β : ReceiverLegs 2, IsFiniteMeasure (prepared D g 0 v 2 0 β Fin.elim0).variation)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) :
    let N : SelectedPlaneWords := fun f m β col =>
      (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) • v f m β col
    receiverAction D (prepared D g 0 v) Fin.elim0 α p =
      receiverAction D N Fin.elim0 α p +
        receiverLocalAction D (selectedP180KineticSubtraction D g 0) Fin.elim0 α p := by
  intro N
  rw [← packet9RouteBReference_seedKinetic_action_eq_local]
  let B := prepared D g 0 v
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
    haveI : IsFiniteMeasure (B 2 0 β Fin.elim0).variation := hFinite β
    haveI : IsFiniteMeasure (K 2 0 β Fin.elim0).variation := by
      simp only [K, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub,
        VectorMeasure.variation_neg]
      infer_instance
    haveI : IsFiniteMeasure (N 2 0 β Fin.elim0).variation := by
      have h := congrArg (fun μ : VM 2 0 => μ - K 2 0 β Fin.elim0) (hB β)
      rw [add_sub_cancel_right] at h
      rw [← h]
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    rw [hB]
    unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
    rw [VectorMeasure.integral_add_vectorMeasure, mul_add]
    all_goals
      exact Integrable.of_bound (C := 1) hF.aestronglyMeasurable
        (Filter.Eventually.of_forall hNorm)
  change receiverAction D B Fin.elim0 α p = _ + receiverAction D K Fin.elim0 α p
  simp only [receiverAction, receiverAlt, hLeaf, mul_add, Finset.sum_add_distrib]

/-- At depth zero the same restored seed supplies the signed ordinary action
with its kinetic correction and both marked actions. Field alternation
leaves the ordered colour slots in place. -/
theorem routeB_restoredSeedReads_of_incomingMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (g : ℝ), ‖(g : ℂ)‖ < δ →
        ∀ (c : Fin 3 → Bool → ℂ) (κ L₀ : ℝ) (V : State),
          let D := packet7C3SelectedChart P i
          0 < κ → vacuumRatio D g L₀ → RestoredSeed D g c (V 0) → incomingMass D g κ V →
          let N : SelectedPlaneWords := fun f m β col =>
            (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) • V 0 f m β col
          (∀ (β : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ),
            (∀ l, momentumNorm (D.A (q l)) < 2 * infraredScale D.shell 0) →
            (∑ l, infraredPhysicalMomenta D.shell.p β q l) = 0 →
            let α := planeColourOfLabel D ∘ β
            let p := planeRetainedMomenta β q
            let a := (packet7C3SeedPhysicalFactor D 2 : ℂ)
            a * receiverAction D (prepared D g 0 (V 0)) Fin.elim0 α p =
              a * receiverAction D N Fin.elim0 α p +
              ∑ w : ℤˣ, a * planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors
                (fun _ _ => []) (nativeCenteredZeroMeasure (nativeStepRatio D g 0)
                  ((g : ℂ) / (packet7C3Parameters D).discriminant) (selectedOrdinaryUVOrders P i)
                  (kineticSeedMeasure D (nativeStepRatio D g 0))) 2 (.inr w) β q) ∧
          (∀ f, Even f → 0 < f → ∀ (col : Fin 1 → Fin 3) (α : Fin f → Bool × Bool)
            (p : Slots f 1 → Plane), (∑ l, p l) = 0 →
            receiverAction D (receiverWords D g c 0 (V 0)) col α p =
              receiverAction D (prepared D g 0 (V 0)) col α p) ∧
          (∀ f, Even f → 0 < f → ∀ (col : Colour) (α : Fin f → Bool × Bool)
            (p : Slots f 2 → Plane), (∑ l, p l) = 0 →
            receiverAction D (receiverWords D g c 0 (V 0)) col α p =
              receiverAction D (prepared D g 0 (V 0)) col α p) := by
  obtain ⟨δ, hδ, hOne⟩ := q9MarkedReceiverAction_of_incomingMass_selectedDisc P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg c κ L₀ V D hκ hRatio hSeed hMass N
  refine ⟨?_, ?_, ?_⟩
  · intro β q hq hCons α p a
    have hAdd := restoredQuadraticPreparedAction_add_kinetic D g (V 0)
      (fun γ => (hMass 0 2 0 even_two (by decide) (by decide) γ Fin.elim0).1) α p
    rw [hAdd, mul_add]
    exact congrArg (a * receiverAction D N Fin.elim0 α p + ·)
      (selectedP180OrdinaryKineticContact_eq_P7 D g (selectedOrdinaryUVOrders P i) β q hq hCons)
  · intro f he hf col α p hp
    by_cases h : f = 2
    · subst f
      exact hOne i c col p g hg L₀ hRatio V hSeed κ hκ hMass α hp
    · have h₂ : 2 ≤ f := by obtain ⟨k, hk⟩ := he; omega
      exact routeB_oneMarkReceiverAction_of_high_degree D g κ c V hκ hMass 0 f he
        (lt_of_le_of_ne h₂ (Ne.symm h)) col α p hp
  · exact receiverAction_twoMarks_of_incomingMass D g κ c V hκ hMass 0

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
