-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedCutRemainder
import TiltedIsing.Impl.RG.RouteBReferenceConservedCutMass

/-! # Summing the conserved ordinary remainder over native cuts -/

public section

open Set MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The alternating Taylor-subtracted Fourier read of one ordinary grouped cut. -/
@[expose] noncomputable def packet9RouteB_ordinaryCutRemainder (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (q : Σ r, FiniteWindowGroupedCutIndex r)
    (α : Fin (finiteWindowGroupedCut q.2.1 q.2.2).degree → Bool × Bool)
    (μ : Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0 → Plane) : ℂ :=
  let K := finiteWindowGroupedCut q.2.1 q.2.2
  let p := q.2.1
  let dirs (i : Fin (q.1+1)) := selectedPlaneDirections ∘ (p i).2
  let V (i : Fin (q.1+1)) := U (p i).1.val 0 (p i).2 Fin.elim0
  let β (l : Fin K.degree) : SelectedPlaneLeg :=
    let a := K.pick (.inr (.inr l)); (p a.1).2 a.2
  let A := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource q.1) V
    (fun _ => 1) ((q.1+1 : ℕ) : ℂ)⁻¹
  receiverAlt α μ (fun γ k => if γ = β then
    receiverLeaf D A (selectedPlaneDirections ∘ β) k -
      receiverLocal D (selectedPlaneDirections ∘ β) A k else 0)

private theorem generatedCutTerm_eq_orderedRead
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (hf : 0 < f) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (q : {q : Σ r, FiniteWindowGroupedCutIndex r // (finiteWindowGroupedCut q.2.1 q.2.2).degree = f}) :
    let K := finiteWindowGroupedCut q.val.2.1 q.val.2.2
    let Occ := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
    let row (x : Occ) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
    let e := packet9RouteB_ordinaryCutEquiv_outgoingFibres f hf
    let term (π : Equiv.Perm (Fin K.degree)) : ℂ :=
      let x := e ⟨q,π⟩
      let A : VM f 0 := cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.2.property) (row x.2.val)
      receiverAlt α μ (fun γ k => if γ = x.1 then
        receiverLeaf D A (selectedPlaneDirections ∘ γ) k -
          receiverLocal D (selectedPlaneDirections ∘ γ) A k else 0)
    let p := q.val.2.1
    let α' := cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α
    let μ' := cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ
    let β (l : Fin K.degree) : SelectedPlaneLeg :=
      let a := K.pick (.inr (.inr l)); (p a.1).2 a.2
    let d (π : Equiv.Perm (Fin K.degree)) := finiteWindowRetainedShape
      (fun i => (p i).1.property.1) (fun i => (p i).1.property.2) (fun i => (p i).2) K
      (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (q.val.1+1)))
      (finiteWindowAllocationSlots_strictMono _) π
    ∀ π,
      term π = receiverAlt α' μ' (fun γ k => if γ = β ∘ π then
        let A := selectedPlaneOccurrenceRow (d π) D g j U Fin.elim0 (.inl ⟨0,K.degree_pos⟩)
        receiverLeaf D A (selectedPlaneDirections ∘ γ) k -
          receiverLocal D (selectedPlaneDirections ∘ γ) A k else 0) := by
  obtain ⟨q,hq⟩ := q
  change (finiteWindowGroupedCut q.2.1 q.2.2).degree = f at hq
  subst f
  intro K Occ row e term p α' μ' β d π
  have h := packet9RouteB_ordinaryCutEquiv_outgoingFibres_apply q π
  change e ⟨⟨q,rfl⟩,π⟩ = _ at h
  unfold term
  rw [h]
  change receiverAlt α μ _ = receiverAlt α μ _
  apply congrArg (receiverAlt α μ)
  funext γ k
  change (if γ = β ∘ π then _ else 0) = _
  by_cases he : γ = β ∘ π
  · simp only [ite_eq_left he, row, d, p, K, cast_eq]
  · simp only [ite_eq_right he]

/-- The signed setwise sum of the generated ordinary state gives the
conserved exterior Fourier remainder summed over the original cuts. -/
theorem packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ a : ℝ), 0 < κ → κ ≤ κ₀ → 0 < a →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (U : SelectedPlaneWords) (v : ∀ q : SectorWord 0, VM q.1 0)
        {f : ℕ} (_hf : 0 < f) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane),
      (∑ a, μ a) = 0 →
      let Occ := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
      let word (x : Occ) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
      let occurrence (x : Occ) : VM (word x).1 0 :=
        selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
      (∀ p : SelectedScalarInputWord, (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂(U p.1.val 0 p.2 Fin.elim0).variation) < ⊤) →
      nativeJetPlaneFamilyMass (fun x : Occ => (word x).1) κ a R R
        (fun x => selectedPlaneDirections ∘ (word x).2.1) occurrence < ⊤ →
      (∀ q E, MeasurableSet E → HasSum (fun x : word ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (occurrence x.val)) E)
        (v q E)) →
      HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r // (finiteWindowGroupedCut q.2.1 q.2.2).degree = f} =>
        packet9RouteB_ordinaryCutRemainder D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
        (receiverAlt α μ (fun β q =>
          let A := v ⟨f,β,Fin.elim0⟩
          receiverLeaf D A (selectedPlaneDirections ∘ β) q -
            receiverLocal D (selectedPlaneDirections ∘ β) A q)) := by
  obtain ⟨κ₀,hκ₀,H⟩ := packet9RouteB_ordinaryOccurrence_remainder_eq_cut_of_inputMass P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ a hκ hCap ha D R hz U v f hf α μ hμ Occ word occurrence hIn hOut hSet
  let read (β : ReceiverLegs f) (A : VM f 0) (q : Slots f 0 → Plane) :=
    receiverLeaf D A (selectedPlaneDirections ∘ β) q -
      receiverLocal D (selectedPlaneDirections ∘ β) A q
  let Q := {q : Σ r, FiniteWindowGroupedCutIndex r // (finiteWindowGroupedCut q.2.1 q.2.2).degree = f}
  let K (q : Q) := finiteWindowGroupedCut q.val.2.1 q.val.2.2
  let e := packet9RouteB_ordinaryCutEquiv_outgoingFibres f hf
  let raw (q : Q) (π : Equiv.Perm (Fin (K q).degree)) : ℂ :=
    let x := e ⟨q,π⟩
    let A : VM f 0 := cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.2.property) (occurrence x.2.val)
    receiverAlt α μ (fun β u => if β = x.1 then read β A u else 0)
  have h : HasSum (fun q : Q => ∑ π, raw q π)
      (receiverAlt α μ (fun β => read β (v ⟨f,β,Fin.elim0⟩))) :=
    packet9RouteB_generatedOrdinary_hasSum_groupedCutRemainder
      D g j U κ a hκ ha v hf α μ hOut hSet
  refine h.congr_fun ?_
  intro q
  let K₀ := K q
  let p := q.val.2.1
  let α' := cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α
  let μ' := cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ
  have hμ' : ∑ a, μ' a = 0 := by
    clear h raw e read hSet hOut
    obtain ⟨q,hq⟩ := q
    change (finiteWindowGroupedCut q.2.1 q.2.2).degree = f at hq
    subst f
    exact hμ
  have h₀ := H i g j κ hκ.le hCap hz p K₀ U α' μ' hμ' (fun k => hIn (p k))
  change _ = packet9RouteB_ordinaryCutRemainder D g j U q.val α' μ' at h₀
  rw [← h₀]
  refine Finset.sum_congr rfl fun π _ => ?_
  exact (generatedCutTerm_eq_orderedRead D g j U hf α μ q π).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
