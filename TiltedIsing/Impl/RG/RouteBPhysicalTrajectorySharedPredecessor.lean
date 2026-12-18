-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedIncomingCutRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedPreparedIterated
public import TiltedIsing.Impl.RG.RouteBSelectedMarkedGroupedRead
public import TiltedIsing.Impl.RG.FiniteWindowMarkedKeepFibre
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBReferenceJointHistoryGuards
import TiltedIsing.Impl.RG.RouteBReferenceReceivingPlaneFourier
import TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
import TiltedIsing.Impl.Reference.W4B1OrdinarySector
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import Mathlib.Tactic.Ring

/-! # The physical signed cut rows of a marked successor, for any number of marks

Item (a) of the physical-trajectory step: the physical signed cut rows (the `signed` predicate of
`packet9MarkedKeepFibre_period_of_pricedWords`, with the divisor `(1+z)^(-deg/2)` of the outgoing
ratio) with `m` ordered marks sum to the alternated action `receiverAction`, cut by cut equal to
`routeB_allocatedCutRemainder`.  This is the generalization of the two-mark case
`routeB_physicalTwoMarkIncoming_hasSum_of_signedRows` to arbitrary `m`. -/

public section

open Classical MeasureTheory Set
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The sector label of an allocated physical cut (retained legs, outgoing colours). -/
@[expose] noncomputable def routeBPhysicalCutLabel {m : ℕ} (col : Fin m → Fin 3)
    (p : RouteBAllocatedCut m) : SectorWord m :=
  let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs := K.directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
  ⟨K.degree, (fun k => (K.colors k, receiverJet (dirs k) (selectedPlaneDirections_length_le_two
    ((p.2.2.1 (K.pick (.inr (.inr k))).1).2 (K.pick (.inr (.inr k))).2)))), col⟩

/-- The raw physical plane cut of the allocated cut `p` at incoming ratio `z`. -/
@[expose] noncomputable def routeBPhysicalRawCutAtRatio (D : AdaptedInfraredCutoffData)
    (j : ℕ) (z : ℂ) {m : ℕ} (col : Fin m → Fin 3) (Y : SelectedPlaneWords)
    (p : RouteBAllocatedCut m) : VM (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree m :=
  (finiteWindowGroupedCut p.2.2.1 p.2.2.2).coefficient (nativePositionShellGeometryPAtRatio D j z) 0
    (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2) (finiteWindowAllocationSlots p.2.1)
    (fun k => Y (p.2.2.1 k).1.val (finiteWindowAllocationDegree p.2.1 k) (p.2.2.1 k).2
      (fun v => col ((finiteWindowAllocationSlots p.2.1).symm ⟨k,v⟩)))
    (fun _ => 1) (((p.1+1 : ℕ) : ℂ)⁻¹)

/-- The physical cuts with outgoing divisor reconstruct the words `v` fibrewise, setwise. -/
@[expose] def routeBPhysicalSignedRows {m : ℕ} (col : Fin m → Fin 3) (z : ℂ)
    (ν : ∀ p : RouteBAllocatedCut m, VM (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree m)
    (v : ∀ q : SectorWord m, VM q.1 m) : Prop :=
  ∀ q F, MeasurableSet F → HasSum (fun p : routeBPhysicalCutLabel col ⁻¹' {q} =>
    (cast (congrArg (fun q : SectorWord m => VM q.1 m) p.property)
      ((1+z)⁻¹^((routeBPhysicalCutLabel col p.val).1/2) • ν p.val)) F) (v q F)

private theorem receiverJet_selectedDirections' (a : SelectedPlaneLeg)
    (h : (selectedPlaneDirections a).length ≤ 2) :
    receiverJet (selectedPlaneDirections a) h = a.2 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [receiverJet, selectedPlaneDirections, List.count_replicate]

/-- Packing the surviving derivatives into the physical cut label retains the original legs. -/
theorem routeB_physicalCutLabel_eq_retainedLegs {m : ℕ} (col : Fin m → Fin 3)
    (p : RouteBAllocatedCut m) :
    (routeBPhysicalCutLabel col p).2.1 = fun l =>
      let a := (finiteWindowGroupedCut p.2.2.1 p.2.2.2).pick (.inr (.inr l))
      (p.2.2.1 a.1).2 a.2 := by
  funext l
  let b := (p.2.2.1 ((finiteWindowGroupedCut p.2.2.1 p.2.2.2).pick (.inr (.inr l))).1).2
    ((finiteWindowGroupedCut p.2.2.1 p.2.2.2).pick (.inr (.inr l))).2
  change (b.1, receiverJet (selectedPlaneDirections b) _) = b
  rw [receiverJet_selectedDirections']

/-- At the native ratio the physical raw cut is the generated cut coefficient. -/
theorem routeB_physicalRawCut_eq_nativeCoefficient
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (Y : SelectedPlaneWords)
    {m : ℕ} (col : Fin m → Fin 3) (p : RouteBAllocatedCut m) :
    let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let keep := finiteWindowAllocationSlots p.2.1
    routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col Y p =
      K.coefficient (nativePositionShellGeometryP D g j) 0
        (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2) keep
        (fun k => Y (p.2.2.1 k).1.val (finiteWindowAllocationDegree p.2.1 k) (p.2.2.1 k).2
          (fun v => col (keep.symm ⟨k,v⟩)))
        (fun _ => 1) (((p.1+1 : ℕ) : ℂ)⁻¹) := rfl

/-- Read a divided physical cut with the generated cut's source allocation; with at least two
marks the local Taylor subtraction vanishes. -/
theorem routeB_physicalCutRead_eq_allocatedCut
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (Y : SelectedPlaneWords)
    {n : ℕ} (col : Fin (n+2) → Fin 3) (p : RouteBAllocatedCut (n+2)) :
    let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
    let β : ReceiverLegs K.degree := (routeBPhysicalCutLabel col p).2.1
    let a := (1 + nativeStepRatio D g (j+1))⁻¹ ^ (K.degree / 2)
    let U := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col Y p
    ∀ (α : Fin K.degree → Bool × Bool) (μ : Slots K.degree (n+2) → Plane),
      receiverAlt α μ (fun γ k =>
        if γ = β then receiverLeaf D (a • U) (selectedPlaneDirections ∘ β) k else 0) =
      a * routeB_allocatedCutRemainder D g j Y p col α μ := by
  classical
  intro K β a U α μ
  have hβ := routeB_physicalCutLabel_eq_retainedLegs col p
  change β = _ at hβ
  have hU := routeB_physicalRawCut_eq_nativeCoefficient D g j Y col p
  change U = _ at hU
  let hFinite : IsFiniteMeasure U.variation := complexMeasure_isFiniteMeasure_variation U
  have hLeaf (k : Slots K.degree (n+2) → Plane) :
      receiverLeaf D (a • U) (selectedPlaneDirections ∘ β) k =
        a * receiverLeaf D U (selectedPlaneDirections ∘ β) k := by
    let P := packet7C3Parameters D
    let hs := packet7C3PositionScale_pos D
    let F := planeLeafPhase (r := 0) (f := fun _ => K.degree) (src := fun _ => n+2)
      (v := 0) P hs k
    have hF : Measurable F := measurable_planeLeafPhase
      (r := 0) (f := fun _ => K.degree) (src := fun _ => n+2) (v := 0) P hs k
    have hb (x : Pos K.degree (n+2)) : ‖F x‖ ≤ 1 :=
      (norm_planeLeafPhase (r := 0) (f := fun _ => K.degree) (src := fun _ => n+2)
        (v := 0) P hs k x).le
    let w := ∏ l : Fin K.degree, planeDerivFactor P hs (k (.inl l)) (selectedPlaneDirections (β l))
    change w * (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; a • U]) =
      a * (w * ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U])
    rw [integral_complex_smul_vectorMeasure U a F hF hb]
    ring
  simp only [routeB_allocatedCutRemainder, ← hU, ← hβ, receiverLocal, sub_zero]
  unfold receiverAlt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm a]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases hγ : γ = β
  · subst γ
    simp only [ite_true]
    rw [hLeaf]
    ring
  · simp [hγ]

@[expose] abbrev routeBCutOfDegree (m f : ℕ) :=
  {p : RouteBAllocatedCut m // (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree = f}

@[expose] noncomputable def routeBCutFieldLabel {m : ℕ} (col : Fin m → Fin 3) {f : ℕ}
    (p : routeBCutOfDegree m f) : ReceiverLegs f :=
  cast (congrArg ReceiverLegs p.property) (routeBPhysicalCutLabel col p.val).2.1

theorem routeBCutLabel_eq {m : ℕ} (col : Fin m → Fin 3) {f : ℕ}
    (p : RouteBAllocatedCut m) (h : (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree = f)
    (β : ReceiverLegs f) :
    routeBPhysicalCutLabel col p = ⟨f,β,col⟩ ↔ routeBCutFieldLabel col ⟨p,h⟩ = β := by
  subst f
  change (⟨(finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree,
    (routeBPhysicalCutLabel col p).2.1,col⟩ : SectorWord m) = ⟨_,β,col⟩ ↔ _
  change _ ↔ (routeBPhysicalCutLabel col p).2.1 = β
  refine ⟨fun h => congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2), ?_⟩
  intro h
  exact congrArg (fun b => (⟨(finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree,b,col⟩ :
    SectorWord m)) h

@[expose] noncomputable def routeBCutFibreEquiv {m : ℕ} (col : Fin m → Fin 3) (f : ℕ) (β : ReceiverLegs f) :
    {p : routeBCutOfDegree m f // routeBCutFieldLabel col p = β} ≃
      (routeBPhysicalCutLabel col ⁻¹' {⟨f,β,col⟩}) where
  toFun p := ⟨p.val.val, (routeBCutLabel_eq col p.val.val p.val.property β).mpr p.property⟩
  invFun p :=
    let h : (finiteWindowGroupedCut p.val.2.2.1 p.val.2.2.2).degree = f :=
      congrArg Sigma.fst (show routeBPhysicalCutLabel col p.val = ⟨f,β,col⟩ from p.property)
    ⟨⟨p.val,h⟩,(routeBCutLabel_eq col p.val h β).mp p.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The signed rows of the physical `n+2`-mark successor give the incoming action with the same
cut indices, colour order and outgoing divisor as the generated successor. -/
theorem routeB_physicalMarkedIncoming_hasSum_of_signedRows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j f n : ℕ) (Y Y' : SelectedPlaneWords)
    (col : Fin (n+2) → Fin 3) (α : Fin f → Bool × Bool) (μ : Slots f (n+2) → Plane) :
    let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col Y
    let z := nativeStepRatio D g (j+1)
    let tag (p : routeBCutOfDegree (n+2) f) : ReceiverLegs f := routeBCutFieldLabel col p
    let row (p : routeBCutOfDegree (n+2) f) : VM f (n+2) :=
      cast (congrArg (VM · (n+2)) p.property)
        ((1+z)⁻¹ ^ ((finiteWindowGroupedCut p.val.2.2.1 p.val.2.2.2).degree / 2) • raw p.val)
    (∀ β : ReceiverLegs f,
      (∑' p : {p // tag p = β}, (row p.val).variation univ) ≠ ⊤) →
    routeBPhysicalSignedRows col z raw (fun q => Y' q.1 (n+2) q.2.1 q.2.2) →
    HasSum (fun q : routeBCutOfDegree (n+2) f =>
      (1+z)⁻¹ ^ (f / 2) * routeB_allocatedCutRemainder D g j Y q.val col
        (cast (congrArg (fun d => Fin d → Bool × Bool) q.property.symm) α)
        (cast (congrArg (fun d => Slots d (n+2) → Plane) q.property.symm) μ))
      (receiverAction D Y' col α μ) := by
  intro raw z tag row hMass hSigned
  have hSet (β : ReceiverLegs f) E (hE : MeasurableSet E) :
      HasSum (fun p : {p // tag p = β} => row p.val E) (Y' f (n+2) β col E) := by
    have h := (routeBCutFibreEquiv col f β).hasSum_iff.mpr (hSigned ⟨f,β,col⟩ E hE)
    refine h.congr_fun fun p => ?_
    rfl
  have h := routeB_receiverAction_hasSum_of_signedCutFibres (I := routeBCutOfDegree (n+2) f) D Y' col
    tag row hMass hSet α μ
  refine h.congr_fun fun ⟨q,hq⟩ => ?_
  subst f
  exact (routeB_physicalCutRead_eq_allocatedCut D g j Y col q α μ).symm

private theorem preparedMarksAction_eq {f n : ℕ} (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (V : SelectedPlaneWords) (col : Fin (n+2) → Fin 3)
    (α : Fin f → Bool × Bool) (μ : Slots f (n+2) → Plane) :
    receiverAction D (prepared D g j V) col α μ =
      (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) * receiverAction D V col α μ := by
  let a := (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2)
  have hLeaf (β : ReceiverLegs f) (p : Slots f (n+2) → Plane) :
      receiverLeaf D (prepared D g j V f (n+2) β col) (selectedPlaneDirections ∘ β) p =
        a * receiverLeaf D (V f (n+2) β col) (selectedPlaneDirections ∘ β) p := by
    let : IsFiniteMeasure (V f (n+2) β col).variation :=
      complexMeasure_isFiniteMeasure_variation (V f (n+2) β col)
    have hK : selectedP180KineticSubtraction D g j f (n+2) β col = 0 := by
      rcases f with _ | _ | _ | f <;> simp [selectedP180KineticSubtraction, prepared]
    rw [packet9RouteBReference_preparedPlaneLeaf_eq, hK]
    simp [a, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
  unfold receiverAction receiverAlt
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm a]
  apply congrArg ((π.sign : ℂ) * ·)
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  dsimp only
  rw [hLeaf, mul_left_comm]

/-- On a shared predecessor, the physical signed successor with `n+2` marks and the generated
`n+2`-mark receiver have the same conserved action (item (a), all source degrees `s ≥ 2`). -/
theorem routeB_markedSuccessorAction_eq_of_sharedPredecessor
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ ρ : ℝ) (M n : ℕ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ → n + 2 ≤ M →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {f : ℕ} (hf : 0 < f) (U Y V : SelectedPlaneWords) (col : Fin (n+2) → Fin 3)
        (α : Fin f → Bool × Bool) (μ : Slots f (n+2) → Plane),
      (∑ a, μ a) = 0 →
      let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U
      let z := nativeStepRatio D g (j+1)
      (∀ β, (∑' p : (routeBPhysicalCutLabel col) ⁻¹' {⟨f, β, col⟩},
        ((1+z)⁻¹ ^ (((routeBPhysicalCutLabel col) p.val).1 / 2) • raw p.val).variation univ) ≠ ⊤) →
      routeBPhysicalSignedRows col z raw (fun q => Y q.1 (n+2) q.2.1 q.2.2) →
      let row (β : ReceiverLegs f) (d : SelectedPlaneShape (m := n+2) β) :=
        selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)
      (∀ k ≤ M, (∑' k', ∑' v : (Fin k' → SelectedPlaneLeg) × (Fin k → Fin 3),
        boundedSourceInputActivity M κ ρ 1 j U ⟨k',k,v⟩) < ⊤) →
      (∀ β, (∑' d, (row β d).variation univ) < ⊤) →
      (∀ β E, MeasurableSet E → HasSum (fun d => row β d E) (V f (n+2) β col E)) →
      receiverAction D Y col α μ = receiverAction D (prepared D g (j+1) V) col α μ := by
  obtain ⟨κ₀,hκ₀,H⟩ := routeB_generatedMarked_hasSum_conservedCuts_of_inputMass P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ ρ M n hκ hCap hρ hM D hz f hf U Y V col α μ hμ raw z hPrice hSigned
    row hDegree hMass hSet
  have hY := routeB_physicalMarkedIncoming_hasSum_of_signedRows D g j f n U Y col α μ ?_ hSigned
  · have hInput (k l : ℕ) (β : ReceiverLegs k) (c : Fin l → Fin 3)
        (hk : 0 < k) (he : Even k) (hl : l ≤ n + 1 + 1) :=
      packet9RouteB_jointDegreeSum_spatial_lt_top U κ ρ hρ j M k l hk he
        (hl.trans hM) (hDegree l (hl.trans hM)) β c
    have h := H i g j κ hκ hCap hz (m := n+1) hf U V col α μ hμ hInput hMass hSet
    rw [preparedMarksAction_eq]
    refine hY.unique ?_
    simpa only [receiverLocal, sub_zero, receiverAction] using h.mul_left
      ((1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2))
  · intro β
    let e := routeBCutFibreEquiv col f β
    have h := hPrice β
    rw [← e.tsum_eq (fun p => ((1+z)⁻¹ ^ ((routeBPhysicalCutLabel col p.val).1 / 2) • raw p.val).variation univ)] at h
    refine ne_top_of_le_ne_top h (le_of_eq ?_)
    apply tsum_congr
    rintro ⟨⟨p,hp⟩,hβ⟩
    subst f
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
