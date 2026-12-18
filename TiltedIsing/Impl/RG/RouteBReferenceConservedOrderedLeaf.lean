-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedChildCoordinates

/-! # The fixed child word in the reversed retained loop -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The fixed child word contributes the same tested leaf on the lattice and plane
readouts of a reversed matching. The field permutation restores the plane word
order, while each source momentum is still evaluated at its original source ordinal. -/
theorem routeB_orderedRetainedReceiverLeaf_eq
    (D : AdaptedInfraredCutoffData) {r q f m : ℕ} {d src : Fin (r+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ i, Fin (d i))
    (slot : Fin m ≃ Σ i, Fin (src i)) (b w σ : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin f))
    (ω : Fin q → Fin 2) (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (mm : Fin q → ReferenceSamplingPlane) (v : Fin (r+1)) (π : Equiv.Perm (Fin (d v)))
    (B : SelectedPlaneWords) (β : ReceiverLegs (d v)) (col : Fin m → Fin 3) :
    let pick' := exchangedPick (relabelPick pick b w p)
    let τ := ((wickRelabel b w).symm σ)⁻¹
    let ω' := ω ∘ (σ.trans b.symm).symm
    let i (l : Fin (d v)) := slotEnum q f (pick'.symm ⟨v,π l⟩)
    let lab := routedSlotLabels τ ω' (α ∘ p) ∘ i
    let mom := routedSlotMomenta τ (referenceWickAngularMomentum ∘ mm) (u ∘ p) ∘ i
    let κ : Fin f ⊕ Fin m → ReferenceSamplingPlane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α (p l)) • u (p l)))
      (fun l => referenceWickCenterMomentum (η l))
    let read := receiverLeaf D (B (d v) (src v) β (fun l => col (slot.symm ⟨v,l⟩)))
      (selectedPlaneDirections ∘ β)
    let μ : Fin (d v) ⊕ Fin (src v) → ReferenceSamplingPlane :=
      Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (lab l) • mom l))
        (fun l => referenceWickCenterMomentum (η (slot.symm ⟨v,l⟩)))
    let γ (l : Fin (d v)) := (routeBRetainedMatchingLegs D σ ω (planeColourOfLabel D ∘ α)
      (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,l⟩)).1
    (((fun l => (β (π l)).1) = planeColourOfLabel D ∘ lab) ↔ (Prod.fst ∘ β) = γ) ∧
    read (μ ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin (src v)))) =
      read (planeLegMomentum pick' slot τ mm κ v) := by
  classical
  intro pick' τ ω' i lab mom κ read μ γ
  have hLab (l : Fin (d v)) : planeColourOfLabel D (lab l) = γ (π l) := by
    have h := routeB_retainedMatchingLegs_eq_routedSlotLabels D b w σ p ω α
      (fun _ => JetMultiIndex.zero) (pick'.symm ⟨v,π l⟩)
    have hPick : ((blockExchange q f).trans (blockPerm b w p)) (pick'.symm ⟨v,π l⟩) =
        pick.symm ⟨v,π l⟩ := by
      apply pick.injective
      change pick' (pick'.symm ⟨v,π l⟩) = pick (pick.symm ⟨v,π l⟩)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simpa only [lab, i, τ, ω', γ, Function.comp_apply, hPick] using h
  have hGuard : ((fun l => (β (π l)).1) = planeColourOfLabel D ∘ lab) ↔ (Prod.fst ∘ β) = γ := by
    constructor
    · intro h
      funext l
      have hl := congrFun h (π.symm l)
      simpa only [Function.comp_apply, hLab, Equiv.apply_symm_apply] using hl
    · intro h
      funext l
      simpa only [Function.comp_apply, hLab] using congrFun h (π l)
  have hMom : μ ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin (src v))) =
      planeLegMomentum pick' slot τ mm κ v := by
    funext l
    rcases l with l | l
    · have h := planeLegMomentum_inl_eq pick' slot τ ω' (α ∘ p) (u ∘ p) mm
        (referenceWickAngularMomentum ∘ mm)
        (fun e => (referenceWickCenterMomentum_angular (mm e)).symm) κ (fun _ => rfl) v l
      change μ (.inl (π.symm l)) = _
      simpa only [Function.comp_apply, μ, lab, mom, i,
        Sum.elim_inl, Equiv.apply_symm_apply] using h.symm
    · have hIdx (k : Fin m) : slot k = ⟨v,l⟩ ↔ k = slot.symm ⟨v,l⟩ := slot.eq_symm_apply.symm
      change _ = ∑ k, if slot k = ⟨v,l⟩ then referenceWickCenterMomentum (η k) else 0
      simp only [hIdx, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
  exact ⟨hGuard, congrArg read hMom⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
