-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedCutRemainder
public import TiltedIsing.Impl.RG.RouteBReferenceExteriorTaylorFibres

/-! # The generated ordinary Taylor polynomial on the cut fibres -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The actual generated table's ordinary Taylor polynomial is the local
read of the signed outgoing cut fibres. This uses the same cut and
retained permutations as the conserved remainder series. -/
theorem packet9RouteB_generatedOrdinary_hasSum_groupedCutLocal
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U V : SelectedPlaneWords)
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a) {f : ℕ} (hf : 0 < f)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) :
    let I := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
    let p (x : I) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
    let row (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
    let R := ((2 : ℝ)^j)⁻¹
    let word (β : ReceiverLegs f) : SectorWord 0 := ⟨f,β,Fin.elim0⟩
    let idx := Σ β : ReceiverLegs f, p ⁻¹' {word β}
    let coeff (x : idx) : VM f 0 :=
      cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.2.property) (row x.2.val)
    let term (x : idx) := receiverAlt α μ fun β q =>
      if β = x.1 then receiverLocal D (selectedPlaneDirections ∘ β) (coeff x) q else 0
    let Q := {q : Σ r, FiniteWindowGroupedCutIndex r // (finiteWindowGroupedCut q.2.1 q.2.2).degree = f}
    let K (q : Q) := finiteWindowGroupedCut q.val.2.1 q.val.2.2
    let e := packet9RouteB_ordinaryCutEquiv_outgoingFibres f hf
    nativeJetPlaneFamilyMass (fun x => (p x).1) κ a R R
      (fun x => selectedPlaneDirections ∘ (p x).2.1) row < ⊤ →
    (∀ q E, MeasurableSet E → HasSum (fun x : p ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (row x.val)) E)
      (V q.1 0 q.2.1 q.2.2 E)) →
    HasSum (fun q : Q => ∑ π : Equiv.Perm (Fin (K q).degree), term (e ⟨q,π⟩))
      (receiverLocalAction D V Fin.elim0 α μ) := by
  classical
  intro I p row R word idx coeff term Q K e hMass hSet
  have hR : 0 < R := by dsimp [R]; positivity
  let weight (q : SectorWord 0) := ENNReal.ofReal
    (a^q.1*(Real.sqrt R)^q.1*R^ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1)/R^2)
  let cost (x : I) := weight (p x) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(row x).variation
  have hfin : (∑' x, cost x) < ⊤ := hMass
  have hSpatial (q : SectorWord 0) :
      let C (t : p ⁻¹' {q}) : VM q.1 0 :=
        cast (congrArg (fun y : SectorWord 0 => VM y.1 0) t.property) (row t.val)
      (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(C t).variation) < ⊤ := by
    intro C
    let space (t : p ⁻¹' {q}) :=
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(C t).variation
    have hCost (t : p ⁻¹' {q}) : weight q * space t = cost t.val := by
      obtain ⟨t,ht⟩ := t
      change p t = q at ht
      subst q
      rfl
    have hSum : weight q * (∑' t, space t) < ⊤ := by
      rw [← ENNReal.tsum_mul_left]
      simp_rw [hCost]
      exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective cost).trans_lt hfin
    have hWeight : 0 < weight q := ENNReal.ofReal_pos.mpr (by positivity)
    exact ENNReal.lt_top_of_mul_ne_top_right hSum.ne hWeight.ne'
  have hTerms := packet9RouteB_ordinaryExteriorLocal_hasSum_of_setwise D V Fin.elim0 α μ R κ hR hκ
    (fun β (t : p ⁻¹' {word β}) => coeff ⟨β,t⟩) (fun β => hSpatial (word β)) (fun β => hSet (word β))
  have hTerms' : HasSum term (receiverLocalAction D V Fin.elim0 α μ) := by
    refine hTerms.congr_fun fun x => congrArg (receiverAlt α μ) ?_
    funext β q
    by_cases h : β = x.1 <;> simp [h]
  exact packet9RouteB_groupedCut_hasSum_of_outgoingFibres hf term hTerms'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
