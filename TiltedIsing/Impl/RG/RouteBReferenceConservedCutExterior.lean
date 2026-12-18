-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedTaylorRead
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryOccurrenceMass
import TiltedIsing.Impl.Reference.PlaneMassMoments
import TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage
import Mathlib.Tactic

/-! # Signed exterior Taylor read of the occurrence family of a fixed cut -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem ordinaryTaylor_real_smul
    {f : ℕ} (P : GMT20Parameters) {s : ℝ} (hs : 0 < s) (a : ℝ)
    (dirs : Fin f → List (Fin 2)) (V : VM f 0) (q : Slots f 0 → ReferenceSamplingPlane) :
    planeTrimLocal P hs dirs (a • V) q = (a : ℂ) * planeTrimLocal P hs dirs V q := by
  unfold planeTrimLocal
  split_ifs
  · simp [VectorMeasure.smul_apply, Complex.real_smul]
  · simp [VectorMeasure.smul_apply, Complex.real_smul, mul_left_comm]
  · unfold planeFirstMoment
    split_ifs <;>
      simp [VectorMeasure.smul_apply, VectorMeasure.integral_smul_vectorMeasure,
        Complex.real_smul, mul_add]
  · simp

/-- The Taylor-subtracted exterior action of all ordered occurrences of
one cut equals that of the cut at a conserved momentum tuple. The
ordered occurrences have the native reanchoring and the exterior signed
factorial. -/
theorem packet9RouteB_receiverAlt_conservedCutRemainder
    {f : ℕ} (D : AdaptedInfraredCutoffData) (pin : Slots f 0)
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (p : Slots f 0 → Plane) (hp : ∑ a, p a = 0) (V : VM f 0)
    [IsFiniteMeasure V.variation]
    (hMoment : ∀ a b, Integrable (fun x => ‖x a - x b‖) V.variation) :
    let row (π : Equiv.Perm (Fin f)) :=
      ((π.sign : ℝ) / (f.factorial : ℝ)) •
        V.map (fun x => referenceUV_reanchor pin
          (x ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))))
    let read (γ : ReceiverLegs f) (W : VM f 0) (q : Slots f 0 → Plane) :=
      receiverLeaf D W (selectedPlaneDirections ∘ γ) q -
        receiverLocal D (selectedPlaneDirections ∘ γ) W q
    (∑ π : Equiv.Perm (Fin f), receiverAlt α p
      (fun γ q => if γ = β ∘ π then read γ (row π) q else 0)) =
      receiverAlt α p (fun γ q => if γ = β then read β V q else 0) := by
  classical
  intro row read
  let e (π : Equiv.Perm (Fin f)) := Equiv.sumCongr π (Equiv.refl (Fin 0))
  let R (q : Slots f 0 → Plane) := read β V q
  refine Eq.trans ?_ (packet9RouteB_receiverAlt_signedOccurrenceAverage α β p R)
  refine Finset.sum_congr rfl fun π _ => ?_
  have hR (q : Slots f 0 → Plane) (hq : ∑ a, q a = 0) :
      read (β ∘ π) (row π) q = ((π.sign : ℂ) / (f.factorial : ℂ)) * R (q ∘ e π.symm) := by
    let W := V.map (fun x => referenceUV_reanchor pin (x ∘ e π))
    let a : ℝ := (π.sign : ℝ) / (f.factorial : ℝ)
    let dirs := selectedPlaneDirections ∘ β ∘ π
    let P := packet7C3Parameters D
    let hs := packet7C3PositionScale_pos D
    have hLeaf : receiverLeaf D (a • W) dirs q = (a : ℂ) * receiverLeaf D W dirs q := by
      unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
      rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
      ring
    have hLocal : receiverLocal D dirs (a • W) q = (a : ℂ) * receiverLocal D dirs W q :=
      ordinaryTaylor_real_smul P hs a dirs W q
    change receiverLeaf D (a • W) dirs q - receiverLocal D dirs (a • W) q = _
    rw [hLeaf, hLocal, ← mul_sub]
    have hRem := packet9RouteB_ordinaryRemainder_eq_of_reanchor_permutation
      D pin π (selectedPlaneDirections ∘ β) q hq V hMoment
    change receiverLeaf D W dirs q - receiverLocal D dirs W q = R (q ∘ e π.symm) at hRem
    rw [hRem]
    push_cast [a]
    rfl
  unfold receiverAlt
  refine Finset.sum_congr rfl fun σ _ => congrArg ((σ.sign : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases hf : γ = β ∘ π
  · subst γ
    simp only [ite_true]
    exact congrArg (_ * ·) (hR (p ∘ e σ) ((Equiv.sum_comp (e σ) p).trans hp))
  · simp only [ite_eq_right hf]

private theorem ordinaryOccurrenceScale_smul {f : ℕ} (π : Equiv.Perm (Fin f)) (W : VM f 0) :
    ((π.sign : ℝ) / (f.factorial : ℝ)) • W =
      ((π.sign : ℂ) / (f.factorial : ℂ)) • W := by
  ext E hE
  simp [Complex.real_smul]

/-- Across the actual ordered shapes of one ordinary Wick cut, the
alternating Fourier remainder agrees with the cut remainder on conserved
momenta. The history integrals are those of the cut and its sorted shapes. -/
theorem packet9RouteB_ordinaryOccurrence_remainder_eq_cut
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
      receiverLeaf D W (selectedPlaneDirections ∘ γ) q - receiverLocal D (selectedPlaneDirections ∘ γ) W q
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
  have : IsFiniteMeasure A.variation :=
    ⟨variation_univ_lt_top_of_scaledSteinerMass κ ((2 : ℝ)^j)⁻¹ hκ A hMass⟩
  have hMoment := integrable_pair_norm_of_scaledSteinerMass κ ((2 : ℝ)^j)⁻¹ hκ
    (by positivity) A hMass
  refine Eq.trans ?_ (packet9RouteB_receiverAlt_conservedCutRemainder D pin α β μ hμ A hMoment)
  refine Finset.sum_congr rfl fun π _ => ?_
  have h := packet9RouteB_ordinaryOccurrence_eq_reanchored_cut D g j hz p K U π hV hBase (hSorted π)
  have hRow : selectedPlaneOccurrenceRow (d π) D g j U Fin.elim0 pin =
      ((π.sign : ℂ) / (K.degree.factorial : ℂ)) •
        A.map (fun x => referenceUV_reanchor pin (x ∘ Equiv.sumCongr π (Equiv.refl (Fin 0)))) := h
  apply congrArg (receiverAlt α μ)
  funext γ q
  by_cases hg : γ = β ∘ π
  · simp only [ite_eq_left hg]
    exact congrArg (fun X => read γ X q) (hRow.trans (ordinaryOccurrenceScale_smul π _).symm)
  · simp only [ite_eq_right hg]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
