-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedCutExterior
import all TiltedIsing.Impl.RG.RouteBReferenceConservedCutExterior
import all TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage
import TiltedIsing.Impl.Reference.PlaneMassMoments

/-! # Local Taylor action of a conserved ordinary cut -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- At conserved momenta the ordered reanchored occurrences of one cut
recover its local exterior action, with their signed factorial weights. -/
theorem packet9RouteB_receiverAlt_conservedCutLocal
    {f : ℕ} (D : AdaptedInfraredCutoffData) (pin : Slots f 0)
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (p : Slots f 0 → Plane) (hp : ∑ a, p a = 0) (V : VM f 0)
    (hMoment : ∀ a b, Integrable (fun x => ‖x a - x b‖) V.variation) :
    let row (π : Equiv.Perm (Fin f)) :=
      ((π.sign : ℂ) / (f.factorial : ℂ)) •
        V.map (fun x => referenceUV_reanchor pin
          (x ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))))
    let read (γ : ReceiverLegs f) (W : VM f 0) (q : Slots f 0 → Plane) :=
      receiverLocal D (selectedPlaneDirections ∘ γ) W q
    (∑ π : Equiv.Perm (Fin f), receiverAlt α p
      (fun γ q => if γ = β ∘ π then read γ (row π) q else 0)) =
      receiverAlt α p (fun γ q => if γ = β then read β V q else 0) := by
  classical
  intro row read
  let e (π : Equiv.Perm (Fin f)) := Equiv.sumCongr π (Equiv.refl (Fin 0))
  let R := read β V
  refine Eq.trans ?_ (packet9RouteB_receiverAlt_signedOccurrenceAverage α β p R)
  refine Finset.sum_congr rfl fun π _ => ?_
  have hR (q : Slots f 0 → Plane) (hq : ∑ a, q a = 0) :
      read (β ∘ π) (row π) q = ((π.sign : ℂ) / (f.factorial : ℂ)) * R (q ∘ e π.symm) := by
    let W := V.map (fun x => referenceUV_reanchor pin (x ∘ e π))
    let a : ℝ := (π.sign : ℝ) / (f.factorial : ℝ)
    let dirs := selectedPlaneDirections ∘ β ∘ π
    let P := packet7C3Parameters D
    let hs := packet7C3PositionScale_pos D
    change receiverLocal D dirs (row π) q = _
    rw [show row π = a • W from (ordinaryOccurrenceScale_smul π W).symm]
    change planeTrimLocal P hs dirs (a • W) q = _
    rw [ordinaryTaylor_real_smul]
    have hLocal := packet9RouteB_ordinaryTaylor_eq_of_reanchor_permutation P hs
      pin π (selectedPlaneDirections ∘ β) q hq V hMoment
    change planeTrimLocal P hs dirs W q = R (q ∘ e π.symm) at hLocal
    rw [hLocal]
    push_cast [a]
    rfl
  unfold receiverAlt
  refine Finset.sum_congr rfl fun σ _ => congrArg ((σ.sign : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases hγ : γ = β ∘ π
  · subst γ
    simp only [ite_true]
    exact congrArg (_ * ·) (hR (p ∘ e σ) ((Equiv.sum_comp (e σ) p).trans hp))
  · simp only [ite_eq_right hγ]

/-- At the actual ordered Wick occurrences of one ordinary cut, the local
exterior read agrees with the local polynomial of the original cut at conserved
momenta. The history integrability guards are retained on both sides. -/
theorem packet9RouteB_ordinaryOccurrence_local_eq_cut
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord)
    (K : NativePositionRetainedSubset (fun i => (p i).1.val) (fun i => Prod.fst ∘ (p i).2))
    (U : SelectedPlaneWords) (κ : ℝ) (hκ : 0 ≤ κ) (α : Fin K.degree → Bool × Bool)
    (μ : Slots K.degree 0 → Plane) (hμ : ∑ a, μ a = 0) :
    let f (i : Fin (r+1)) := (p i).1.val
    let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ (p i).2
    let V (i : Fin (r+1)) := U (f i) 0 (p i).2 Fin.elim0
    let pin : Slots K.degree 0 := .inl ⟨0,K.degree_pos⟩
    let β (l : Fin K.degree) : SelectedPlaneLeg :=
      let a := K.pick (.inr (.inr l)); (p a.1).2 a.2
    let χ (i : Fin K.pairs) := ((p (K.pick (.inl i)).1).2 (K.pick (.inl i)).2).1.1
    let ψ (i : Fin K.pairs) := ((p (K.pick (.inr (.inl i))).1).2 (K.pick (.inr (.inl i))).2).1.1
    let d (π : Equiv.Perm (Fin K.degree)) := finiteWindowRetainedShape
      (fun i => (p i).1.property.1) (fun i => (p i).1.property.2) (fun i => (p i).2) K
      (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (r+1)))
      (finiteWindowAllocationSlots_strictMono _) π
    let A := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) V
      (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹
    let read (γ : ReceiverLegs K.degree) (W : VM K.degree 0) (q : Slots K.degree 0 → Plane) :=
      receiverLocal D (selectedPlaneDirections ∘ γ) W q
    (∀ i, IsFiniteMeasure (V i).variation) →
    (∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j K.occurrences K.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    (∀ π, ∀ H : JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily (d π)).blackVertex
        (selectedPlaneOccurrenceFamily (d π)).whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily (d π)) (d π).pick
          (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π)) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily (d π)) (d π).pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂A.variation) < ⊤ →
    (∑ π : Equiv.Perm (Fin K.degree), receiverAlt α μ
      (fun γ q => if γ = β ∘ π then read γ (selectedPlaneOccurrenceRow (d π) D g j U Fin.elim0 pin) q else 0)) =
      receiverAlt α μ (fun γ q => if γ = β then read β A q else 0) := by
  classical
  intro f dirs V pin β χ ψ d A read hV hBase hSorted hMass
  let : Nonempty (Slots K.degree 0) := ⟨pin⟩
  have hMoment := integrable_pair_norm_of_scaledSteinerMass κ ((2 : ℝ)^j)⁻¹ hκ
    (by positivity) A hMass
  refine Eq.trans ?_ (packet9RouteB_receiverAlt_conservedCutLocal D pin α β μ hμ A hMoment)
  refine Finset.sum_congr rfl fun π _ => ?_
  have h := packet9RouteB_ordinaryOccurrence_eq_reanchored_cut D g j hz p K U π hV hBase (hSorted π)
  have hRow : selectedPlaneOccurrenceRow (d π) D g j U Fin.elim0 pin =
      ((π.sign : ℂ) / (K.degree.factorial : ℂ)) •
        A.map (fun x => referenceUV_reanchor pin (x ∘ Equiv.sumCongr π (Equiv.refl (Fin 0)))) := h
  apply congrArg (receiverAlt α μ)
  funext γ q
  by_cases hg : γ = β ∘ π
  · simp only [ite_eq_left hg]
    exact congrArg (fun X => read γ X q) hRow
  · simp only [ite_eq_right hg]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
