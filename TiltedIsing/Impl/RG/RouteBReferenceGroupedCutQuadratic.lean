-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedCutQuartic
public import TiltedIsing.Impl.RG.RouteBReferenceExteriorQuadratic
public import TiltedIsing.Impl.RG.RouteBReferenceNativeCarryLocal
import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import TiltedIsing.Impl.Reference.PlanePrescribedDilation

/-! # Conserved local reads of grouped ordinary quadratic cuts -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem quadraticRead_of_degree_eq {f : ℕ} (h : f = 2)
    (D : AdaptedInfraredCutoffData) (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane)
    (hμ : ∑ k, μ k = 0) (β : ReceiverLegs f) (A : VM f 0)
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 dirs)
    (hNeutral : PlaneFlavourNeutral D (Prod.fst ∘ β) ∨ A = 0)
    (hm : ∀ k l, Integrable (fun x : Pos f 0 => ‖x k - x l‖) A.variation) :
    receiverAlt (cast (congrArg (fun n => Fin n → Bool × Bool) h.symm) α)
      (cast (congrArg (fun n => Slots n 0 → Plane) h.symm) μ)
      (fun γ p => if γ = β then receiverLocal D dirs A p else 0) =
      ∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP
          (Prod.fst ∘ β) 1 A (.inl q) *
        (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
          ((if q.1 = α ∘ π then (1 : ℂ) else 0) *
            ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              (μ (.inl (π k))) (nativePositionQuadraticContactDirs q.2 k))) := by
  subst f
  obtain hflav | hzero := hNeutral
  · have hDistinct : (β 0).1 ≠ (β 1).1 := by
      obtain hc | hr := nativePositionNeutralQuadraticColors_canonical_or_reversed D (Prod.fst ∘ β) hflav
      · have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        change (β 0).1 = _ at h0
        change (β 1).1 = _ at h1
        rw [h0, h1]
        intro he
        have hSide := congrArg Prod.snd he
        simp [nativePositionLocalPairColors] at hSide
      · intro he
        change nativePositionLocalColorIndex (β 1).1 < nativePositionLocalColorIndex (β 0).1 at hr
        rw [he] at hr
        exact (Nat.lt_irrefl _ hr)
    simpa only [cast_eq, inv_one, one_mul] using
      packet9RouteB_exterior_quadraticContacts D 1 trim A β hDistinct α μ hμ (hm (.inl 1) (.inl 0))
  · subst A
    have hzero (q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) :
        nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP
          (Prod.fst ∘ β) 1 0 (.inl q) = 0 := by
      have hdeg : nativePositionLocalWordLabels.degree 0 (.inl q) = 2 := rfl
      unfold nativePositionContactAmplitude
      simp only [hdeg, dite_true, inv_one, one_pow, one_mul]
      cases trim <;> simp [NativePositionTrim.contactAmplitudes, nativePositionTrimFirstContact,
        nativePositionTrimGeometryP, nativePositionQuadraticContact, nativePositionQuadraticSlopeContact]
    have hLocal (p : Slots 2 0 → Plane) :
        receiverLocal D dirs 0 p = 0 := by
      simp [receiverLocal, planeTrimLocal, planeFirstMoment]
    simp [receiverAlt, hzero, hLocal]

/-- A neutral degree-two grouped cut reads as its signed bare and slope
contacts. A nonneutral cut is covered when its measure vanishes. -/
theorem packet9RouteB_ordinaryCutLocal_eq_quadraticContacts
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (q : Σ r, FiniteWindowGroupedCutIndex r)
    (h : (finiteWindowGroupedCut q.2.1 q.2.2).degree = 2)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane) (hμ : ∑ k, μ k = 0) :
    let K := finiteWindowGroupedCut q.2.1 q.2.2
    let A := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2
    (PlaneFlavourNeutral D K.colors ∨ A = 0) →
    (∀ k l, Integrable (fun x : Pos K.degree 0 => ‖x k - x l‖) A.variation) →
    packet9RouteB_ordinaryCutLocal D g j U q
      (cast (congrArg (fun n => Fin n → Bool × Bool) h.symm) α)
      (cast (congrArg (fun n => Slots n 0 → Plane) h.symm) μ) =
      ∑ label : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U (.inl label) q *
        (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
          ((if label.1 = α ∘ π then (1 : ℂ) else 0) *
            ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              (μ (.inl (π k))) (nativePositionQuadraticContactDirs label.2 k))) := by
  intro K A hNeutral hm
  let dirs (i : Fin (q.1+1)) := selectedPlaneDirections ∘ (q.2.1 i).2
  let β : ReceiverLegs K.degree := fun l =>
    let a := K.pick (.inr (.inr l))
    (q.2.1 a.1).2 a.2
  have hG : nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j) =
      nativePositionShellGeometryP D g j := rfl
  have hSrc : (Fin.elim0 : Fin 0 → Σ _ : Fin (q.1+1), Fin 0) = noSource q.1 :=
    Subsingleton.elim _ _
  have hA : A = K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource q.1)
      (fun i => U (q.2.1 i).1.val 0 (q.2.1 i).2 Fin.elim0) (fun _ => 1)
      ((q.1+1 : ℕ) : ℂ)⁻¹ := by
    unfold A finiteWindowGroupedOrdinaryCutAt
    rw [hSrc, Nat.cast_add, Nat.cast_one]
  unfold packet9RouteB_ordinaryCutLocal finiteWindowGroupedPlaneOrdinaryContact
  dsimp only
  rw [hG, ← hA]
  exact quadraticRead_of_degree_eq h D α μ hμ β A
    (K.trim dirs (nativePositionSourceDegree_le 0)) hNeutral hm

/-- The retained native carry read has the same quadratic contact
expansion with its original derivative lists. -/
theorem packet9RouteB_retainedCutLocal_eq_quadraticContacts
    {f : ℕ} (D : AdaptedInfraredCutoffData) (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane)
    (hμ : ∑ k, μ k = 0) (β : ReceiverLegs f) {dirs : Fin f → List (Fin 2)} (A : VM f 0)
    (trim : NativePositionTrim f 0 dirs)
    (hNeutral : PlaneFlavourNeutral D (Prod.fst ∘ β) ∨ A = 0)
    (hm : ∀ k l, Integrable (fun x : Pos f 0 => ‖x k - x l‖) A.variation) :
    packet9RouteB_retainedCutLocal D α μ β dirs A =
      ∑ l : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP
          (Prod.fst ∘ β) 1 A (.inl l) *
        (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
          ((if l.1 = α ∘ π then (1 : ℂ) else 0) *
            ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              (μ (.inl (π k))) (nativePositionQuadraticContactDirs l.2 k))) := by
  unfold packet9RouteB_retainedCutLocal
  split
  · rename_i h
    exact quadraticRead_of_degree_eq h D α μ hμ β A trim hNeutral hm
  · rename_i h
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    have hZero : nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP
        (Prod.fst ∘ β) 1 A (.inl l) = 0 := by
      unfold nativePositionContactAmplitude
      exact dite_eq_right h
    rw [hZero, zero_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
