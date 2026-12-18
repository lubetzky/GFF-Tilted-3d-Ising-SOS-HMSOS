-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarSeedAveragedLeaves
public import TiltedIsing.Impl.RG.RouteBSelectedQuadraticContactCharge
public import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import all TiltedIsing.Impl.RG.RouteBSelectedScalarSeedAveragedLeaves
import all TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import TiltedIsing.Impl.Reference.PlaneTrimLabel

/-! # The prepared table at depth `J` as a normalized table plus the kinetic subtraction

The prepared table at depth `J` is the normalized table plus `selectedP180KineticSubtraction`, which
vanishes except at two fields and no sources. At every pair `(f, n)` the leaves and the exterior
actions are additive accordingly; the kinetic action is unchanged by reversing the two field
charges (the depth-`J` version of `packet9RouteBReference_seedKinetic_action_eq_local` and of the
reversal `routeB_quadraticKineticContact_reverseCharge`). -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

theorem receiverLeaf_add' {f m : ℕ} (D : AdaptedInfraredCutoffData) (U K : VM f m)
    (d : Fin f → List (Fin 2)) (p : Slots f m → Plane) :
    receiverLeaf D (U + K) d p = receiverLeaf D U d p + receiverLeaf D K d p := by
  let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
    (packet7C3Parameters D) (packet7C3PositionScale_pos D) p
  have hF : Measurable F := measurable_planeLeafPhase _ _ _
  have hNorm (x) : ‖F x‖ ≤ 1 :=
    (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) p x).le
  haveI : IsFiniteMeasure U.variation := complexMeasure_isFiniteMeasure_variation U
  haveI : IsFiniteMeasure K.variation := complexMeasure_isFiniteMeasure_variation K
  unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
  rw [VectorMeasure.integral_add_vectorMeasure, mul_add]
  all_goals
    exact Integrable.of_bound (C := 1) hF.aestronglyMeasurable
      (Filter.Eventually.of_forall hNorm)

theorem receiverLeaf_smul' {f m : ℕ} (D : AdaptedInfraredCutoffData) (a : ℂ) (U : VM f m)
    (d : Fin f → List (Fin 2)) (p : Slots f m → Plane) :
    receiverLeaf D (a • U) d p = a * receiverLeaf D U d p := by
  let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
    (packet7C3Parameters D) (packet7C3PositionScale_pos D) p
  have hF : Measurable F := measurable_planeLeafPhase _ _ _
  have hNorm (x) : ‖F x‖ ≤ 1 :=
    (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) p x).le
  haveI : IsFiniteMeasure U.variation := complexMeasure_isFiniteMeasure_variation U
  unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
  rw [integral_complex_smul_vectorMeasure _ _ _ hF hNorm]
  ring

theorem receiverLeaf_zero' {f m : ℕ} (D : AdaptedInfraredCutoffData)
    (d : Fin f → List (Fin 2)) (p : Slots f m → Plane) :
    receiverLeaf D (0 : VM f m) d p = 0 := by
  simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]

/-- The prepared table is the normalized table plus the kinetic subtraction. -/
theorem prepared_eq_add (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ) (V : SelectedPlaneWords)
    (f n : ℕ) (β : ReceiverLegs f) (col : Fin n → Fin 3) :
    prepared D g J V f n β col =
      ((1 + nativeStepRatio D g J)⁻¹ ^ (f / 2) : ℂ) • V f n β col +
        selectedP180KineticSubtraction D g J f n β col := by
  unfold selectedP180KineticSubtraction prepared
  split <;> simp [sub_eq_add_neg]

/-- The ordered leaf of the prepared table. -/
theorem routeBOrderedSeedLeaf_prepared (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ)
    (V : SelectedPlaneWords) {f n : ℕ} (col : Fin n → Fin 3) (α : Fin f → Bool × Bool)
    (p : Slots f n → Plane) :
    routeBOrderedSeedLeaf D (prepared D g J V) col α p =
      ((1 + nativeStepRatio D g J)⁻¹ ^ (f / 2) : ℂ) * routeBOrderedSeedLeaf D V col α p +
        routeBOrderedSeedLeaf D (selectedP180KineticSubtraction D g J) col α p := by
  unfold routeBOrderedSeedLeaf
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp only [prepared_eq_add, receiverLeaf_add', receiverLeaf_smul']

/-- The exterior action of the prepared table. -/
theorem receiverAction_prepared (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ)
    (V : SelectedPlaneWords) {f n : ℕ} (col : Fin n → Fin 3) (α : Fin f → Bool × Bool)
    (p : Slots f n → Plane) :
    receiverAction D (prepared D g J V) col α p =
      ((1 + nativeStepRatio D g J)⁻¹ ^ (f / 2) : ℂ) * receiverAction D V col α p +
        receiverAction D (selectedP180KineticSubtraction D g J) col α p := by
  rw [scalarSeed_action_eq_signedOrdered, scalarSeed_action_eq_signedOrdered,
    scalarSeed_action_eq_signedOrdered, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [routeBOrderedSeedLeaf_prepared]
  ring

/-- The kinetic subtraction vanishes away from two fields and no sources. -/
theorem selectedP180KineticSubtraction_eq_zero (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ)
    {f n : ℕ} (h : ¬ (f = 2 ∧ n = 0)) (β : ReceiverLegs f) (col : Fin n → Fin 3) :
    selectedP180KineticSubtraction D g J f n β col = 0 := by
  unfold selectedP180KineticSubtraction prepared
  split
  · exact absurd ⟨rfl, rfl⟩ h
  · simp

/-- The ordinary prepared kinetic correction is supported on first-derivative Dirac contacts, so
taking its local readout preserves the full plane symbol (all depths). -/
theorem selectedP180KineticSubtraction_action_eq_local
    (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ) (γ : Fin 2 → Bool × Bool)
    (p : Slots 2 0 → Plane) :
    receiverAction D (selectedP180KineticSubtraction D g J) Fin.elim0 γ p =
      receiverLocalAction D (selectedP180KineticSubtraction D g J) Fin.elim0 γ p := by
  classical
  let B := selectedP180KineticSubtraction D g J
  have hLeaf (β : ReceiverLegs 2) (p' : Slots 2 0 → Plane) :
      receiverLeaf D (B 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p' =
        receiverLocal D (selectedPlaneDirections ∘ β) (B 2 0 β Fin.elim0) p' := by
    let C (a : Fin 2) : Prop :=
      (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
        selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a]
    let t := ∑ a : Fin 2, if C a then
      nativePositionKineticContacts D g J 0 (nativePositionKineticLabel (β 0).1.1 a) else 0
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

/-- The kinetic action vanishes away from two fields and no sources. -/
theorem receiverAction_kinetic_eq_zero (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ)
    {f n : ℕ} (h : ¬ (f = 2 ∧ n = 0)) (col : Fin n → Fin 3) (γ : Fin f → Bool × Bool)
    (p : Slots f n → Plane) :
    receiverAction D (selectedP180KineticSubtraction D g J) col γ p = 0 := by
  unfold receiverAction receiverAlt
  refine Finset.sum_eq_zero fun π _ => ?_
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => ?_)
  dsimp only
  rw [selectedP180KineticSubtraction_eq_zero D g J h, receiverLeaf_zero']
  simp

/-- The kinetic action is unchanged by reversing the charges of the legs. -/
theorem receiverAction_kinetic_flip (D : AdaptedInfraredCutoffData) (g : ℝ) (J : ℕ)
    {f n : ℕ} (col : Fin n → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f n → Plane)
    (hp : ∑ a, p a = 0) :
    receiverAction D (selectedP180KineticSubtraction D g J) col
        (fun i => ((α i).1, !(α i).2)) p =
      receiverAction D (selectedP180KineticSubtraction D g J) col α p := by
  classical
  by_cases h : f = 2 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hcol : col = Fin.elim0 := Subsingleton.elim _ _
    subst hcol
    rw [selectedP180KineticSubtraction_action_eq_local, selectedP180KineticSubtraction_action_eq_local]
    exact routeB_quadraticKineticContact_reverseCharge D g J α p hp
  · rw [receiverAction_kinetic_eq_zero D g J h, receiverAction_kinetic_eq_zero D g J h]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
