-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryDegreeOccurrence
public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedOccurrenceWords
import TiltedIsing.Impl.RG.RouteBReferenceGeneratedExteriorRemainder
import all TiltedIsing.Impl.RG.RouteBReferenceGeneratedPreparedSuccessor

/-! # Fixed-degree exchange between outgoing fibres and ordinary cuts -/

public section

open Set
open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The fixed-degree ordinary cut enumeration followed by selection
of its outgoing coefficient fibre. -/
noncomputable def packet9RouteB_ordinaryCutEquiv_outgoingFibres (f : ℕ) (hf : 0 < f) :
    (Σ q : {q : Σ r, FiniteWindowGroupedCutIndex r //
      (finiteWindowGroupedCut q.2.1 q.2.2).degree = f},
      Equiv.Perm (Fin (finiteWindowGroupedCut q.val.2.1 q.val.2.2).degree)) ≃
      (Σ β : ReceiverLegs f, {x : (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0 //
        (⟨x.2.1.val,x.2.2.1,x.1⟩ : SectorWord 0) = ⟨f,β,Fin.elim0⟩}) :=
  (packet9RouteB_ordinaryCutOccurrenceEquiv_atDegree f hf).trans
    (Equiv.sigmaCongrRight (fun β => generatedOccurrenceFibreEquiv hf β Fin.elim0))

/-- At a cut's own output degree, its outgoing fibre member retains the
actual ordered occurrence shape. -/
theorem packet9RouteB_ordinaryCutEquiv_outgoingFibres_apply
    (q : Σ r, FiniteWindowGroupedCutIndex r)
    (π : Equiv.Perm (Fin (finiteWindowGroupedCut q.2.1 q.2.2).degree)) :
    let K := finiteWindowGroupedCut q.2.1 q.2.2
    let d := finiteWindowRetainedShape
      (fun i => (q.2.1 i).1.property.1) (fun i => (q.2.1 i).1.property.2) (fun i => (q.2.1 i).2) K
      (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (q.1+1)))
      (finiteWindowAllocationSlots_strictMono _) π
    packet9RouteB_ordinaryCutEquiv_outgoingFibres K.degree K.degree_pos ⟨⟨q,rfl⟩,π⟩ =
      ⟨_, ⟨(Fin.elim0,⟨⟨K.degree,K.degree_pos⟩,_,d⟩),rfl⟩⟩ := by
  intro K d
  unfold packet9RouteB_ordinaryCutEquiv_outgoingFibres
  rw [Equiv.trans_apply, packet9RouteB_ordinaryCutOccurrenceEquiv_atDegree_apply q π]
  rfl

/-- Reindex a signed sum over the actual outgoing ordinary coefficient
fibres as a signed sum over grouped cuts at the tested field degree.
Each cut sums the finite family of its ordered shapes. -/
theorem packet9RouteB_groupedCut_hasSum_of_outgoingFibres {f : ℕ} (hf : 0 < f)
    (term : (Σ β : ReceiverLegs f, {x : (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0 //
      (⟨x.2.1.val,x.2.2.1,x.1⟩ : SectorWord 0) = ⟨f,β,Fin.elim0⟩}) → ℂ) {v : ℂ}
    (h : HasSum term v) :
    let Q := {q : Σ r, FiniteWindowGroupedCutIndex r // (finiteWindowGroupedCut q.2.1 q.2.2).degree = f}
    let K (q : Q) := finiteWindowGroupedCut q.val.2.1 q.val.2.2
    let e := packet9RouteB_ordinaryCutEquiv_outgoingFibres f hf
    HasSum (fun q : Q => ∑ π : Equiv.Perm (Fin (K q).degree), term (e ⟨q,π⟩)) v := by
  intro Q K e
  have hs : HasSum (term ∘ e) v := e.hasSum_iff.mpr h
  exact hs.sigma fun q => hasSum_fintype (fun π : Equiv.Perm (Fin (K q).degree) => term (e ⟨q,π⟩))

/-- The generated ordinary exterior remainder has the sum over native
cuts at the tested field degree, with the ordered shapes read using the
same outgoing fibres as the setwise recurrence. -/
theorem packet9RouteB_generatedOrdinary_hasSum_groupedCutRemainder
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (v : ∀ q : SectorWord 0, VM q.1 0) {f : ℕ} (hf : 0 < f)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) :
    let I := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
    let p (x : I) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
    let row (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
    let R := ((2 : ℝ)^j)⁻¹
    let word (β : ReceiverLegs f) : SectorWord 0 := ⟨f,β,Fin.elim0⟩
    let idx := Σ β : ReceiverLegs f, p ⁻¹' {word β}
    let coeff (x : idx) : VM f 0 :=
      cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.2.property) (row x.2.val)
    let read (β : ReceiverLegs f) (A : VM f 0) (q : Slots f 0 → Plane) :=
      receiverLeaf D A (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) A q
    let term (x : idx) := receiverAlt α μ (fun β q => if β = x.1 then read β (coeff x) q else 0)
    let Q := {q : Σ r, FiniteWindowGroupedCutIndex r // (finiteWindowGroupedCut q.2.1 q.2.2).degree = f}
    let K (q : Q) := finiteWindowGroupedCut q.val.2.1 q.val.2.2
    let e := packet9RouteB_ordinaryCutEquiv_outgoingFibres f hf
    nativeJetPlaneFamilyMass (fun x => (p x).1) κ a R R
      (fun x => selectedPlaneDirections ∘ (p x).2.1) row < ⊤ →
    (∀ q E, MeasurableSet E → HasSum (fun x : p ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (row x.val)) E) (v q E)) →
    HasSum (fun q : Q => ∑ π : Equiv.Perm (Fin (K q).degree), term (e ⟨q,π⟩))
      (receiverAlt α μ (fun β => read β (v (word β)))) := by
  intro I p row R word idx coeff read term Q K e hMass hSet
  exact packet9RouteB_groupedCut_hasSum_of_outgoingFibres hf term
    (packet9RouteB_generatedOrdinary_hasSum_exteriorRemainder D g j U κ a hκ ha v hf α μ hMass hSet)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
