-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedOrderedMatching
public import TiltedIsing.Impl.RG.RouteBReferenceConservedOrderedLeaf
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral

/-! # A neutral fixed-word receiver on the two presentations of a Wick matching -/

public section

open scoped BigOperators
open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- A matching whose colours agree with the fixed neutral incoming words contributes the
same receiver loop when read through the original lattice datum or the reversed plane cut. -/
theorem routeB_orderedRetainedReceiverLoop_eq
    (D : AdaptedInfraredCutoffData) {r q f Q F m : ℕ} (hq : q = Q) (hf : f = F)
    {d src : Fin (r+1) → ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (B : GaussianOccurrenceFamily (Fin (r+1)) (Q+Q+F))
    (pick : Fin Q ⊕ (Fin Q ⊕ Fin F) ≃ Σ v, Fin (d v+2))
    (hwords : ∀ v, B.words v = List.ofFn (fun l => slotEnum Q F (pick.symm ⟨v,l⟩)))
    (π : ∀ v, Equiv.Perm (Fin (A.words v).length)) (hd : ∀ v, (A.words v).length = d v+2)
    (slot : Fin m ≃ Σ v, Fin (src v)) (b w σ : Equiv.Perm (Fin Q)) (p : Equiv.Perm (Fin F))
    (hA : HEq (permuteWords A π) (exchangedFamily (relabelledFamily B b w p)))
    (hc : (diracWickContractionGraph B.blackVertex B.whiteVertex σ).reachableSetoid = ⊤)
    (ω : Fin Q → Fin 2) (α : Fin F → Fin 4) (u : Fin F → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (line : Fin 2 → ReferenceSamplingPlane → ℂ)
    (U : SelectedPlaneWords) (β : ∀ v, ReceiverLegs (d v+2)) (col : Fin m → Fin 3)
    (hN : ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ β v)) :
    let B' := exchangedFamily (relabelledFamily B b w p)
    let pick' := exchangedPick (relabelPick pick b w p)
    let τ := ((wickRelabel b w).symm σ)⁻¹
    let ω' := ω ∘ (σ.trans b.symm).symm
    let τ₀ := (finCongr hq).symm.permCongr τ
    let ω₀ := ω' ∘ finCongr hq
    let α₀ := (α ∘ p) ∘ finCongr hf
    let u₀ := (u ∘ p) ∘ finCongr hf
    let κ : Fin F ⊕ Fin m → ReferenceSamplingPlane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l))
    let a := retainedCharge (retainedVertex pick slot) κ
    let extra (v : Fin (r+1)) := referenceWickCenterMomentum (∑ l, if (slot l).1 = v then η l else 0)
    let read (v : Fin (r+1)) := receiverLeaf D
      (U (d v+2) (src v) (β v) (fun l => col (slot.symm ⟨v,l⟩))) (selectedPlaneDirections ∘ β v)
    (∀ v, (Prod.fst ∘ β v) = fun l => (routeBRetainedMatchingLegs D σ ω
      (planeColourOfLabel D ∘ α) (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,l⟩)).1) →
    ∃ (h₀ : (diracWickContractionGraph A.blackVertex A.whiteVertex τ₀).reachableSetoid = ⊤)
      (h₁ : (diracWickContractionGraph B'.blackVertex B'.whiteVertex τ).reachableSetoid = ⊤),
      let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex τ₀ h₀
      let H := diracWickConnectedIncidence 0 B'.blackVertex B'.whiteVertex τ h₁
      (∫ k : {i : Fin q // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        let mm := G.routeMomenta (A.wickCenterCharges τ₀ D.shell.p ω₀ α₀ u₀ + extra) k
        (∏ i, line (ω₀ i) (mm i)) * ∏ v,
          let s (l : Fin (d v+2)) := A.routedSlotsEquiv d hd ⟨v,wordPosPerm π d hd v l⟩
          let lab := routedSlotLabels τ₀ ω₀ α₀ ∘ s
          let mom := routedSlotMomenta τ₀ (referenceWickAngularMomentum ∘ mm) u₀ ∘ s
          read v (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (lab l) • mom l))
            (fun l => referenceWickCenterMomentum (η (slot.symm ⟨v,l⟩))))) =
      ∫ k : {i : Fin Q // i ∉ Set.range H.parentLine} → ReferenceSamplingPlane,
        let mm := H.routeMomenta a k
        (∏ i, line (ω' i) (mm i)) * ∏ v,
          read v (planeLegMomentum pick' slot τ mm
            (κ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))) v) := by
  intro B' pick' τ ω' τ₀ ω₀ α₀ u₀ κ a extra read hMatch
  let leaf (v : Fin (r+1)) (lab : Fin (d v+2) → Fin 4) (mom : Fin (d v+2) → ℝ × ℝ) :=
    let e := wordPosPerm π d hd v
    read v (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (lab (e l)) • mom (e l)))
      (fun l => referenceWickCenterMomentum (η (slot.symm ⟨v,l⟩))))
  have hNeutral (v : Fin (r+1)) :
      ∑ l, referenceFlavorCharge
        (routedSlotLabels τ ω' (α ∘ p) (slotEnum Q F (pick'.symm ⟨v,l⟩))) = 0 := by
    have h := (routeB_orderedRetainedReceiverLeaf_eq D pick slot b w σ p ω α u η
      (fun _ => 0) v (Equiv.refl _) U (β v) col).1.mpr (hMatch v)
    have hv (l : Fin (d v+2)) : (β v l).1 =
        planeColourOfLabel D (routedSlotLabels τ ω' (α ∘ p) (slotEnum Q F (pick'.symm ⟨v,l⟩))) :=
      congrFun h l
    have hn := hN v
    unfold PlaneFlavourNeutral at hn
    simpa only [Function.comp_apply, hv, labelOfColour_planeColourOfLabel] using hn
  obtain ⟨h₀,h₁,hLoop⟩ := routeB_orderedLoop_eq_retainedMatching hq hf d A B pick hwords π hd slot
    b w σ p hA hc ω α u η D.shell.p line leaf hNeutral
  refine ⟨h₀,h₁,hLoop.trans ?_⟩
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  let H := diracWickConnectedIncidence 0 B'.blackVertex B'.whiteVertex τ h₁
  let mm := H.routeMomenta a k
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold leaf
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  funext l
  rcases l with l | l
  · exact (planeLegMomentum_inl_eq pick' slot τ ω' (α ∘ p) (u ∘ p) mm
      (referenceWickAngularMomentum ∘ mm) (fun e => (referenceWickCenterMomentum_angular (mm e)).symm)
      (κ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))) (fun _ => rfl) v l).symm
  · have hi (k : Fin m) : slot k = ⟨v,l⟩ ↔ k = slot.symm ⟨v,l⟩ := slot.eq_symm_apply.symm
    change _ = ∑ k, if slot k = ⟨v,l⟩ then referenceWickCenterMomentum (η k) else 0
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
