-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedSourceOrdinals
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedMatchingLabels
public import TiltedIsing.Impl.Reference.PlaneLatticeDictionary
import Mathlib.Tactic

/-! # The ordered field and source momenta at a retained child -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Read the transported lattice word at the permuted child ordinals of the exchanged plane cut.
Both coordinate arrays use the original source occurrence allocated at that child ordinal. -/
theorem routeB_retainedChildCoordinates
    (D : AdaptedInfraredCutoffData)
    {r q f m : ℕ} {d src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (pick : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ i, Fin (d i))
    (slot : Fin m ≃ Σ i, Fin (src i)) (hSlot : ∀ i, StrictMono (fun l => slot.symm ⟨i,l⟩))
    (b w σ : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin f))
    (ω : Fin q → Fin 2) (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (δ : Fin q ⊕ (Fin q ⊕ Fin f) → JetMultiIndex) (mm : Fin q → ReferenceSamplingPlane)
    (v : Fin (r+1)) (hv : d v = (A.words v).length) (π : Equiv.Perm (Fin (d v))) :
    let pick' := exchangedPick (relabelPick pick b w p)
    let τ := ((wickRelabel b w).symm σ)⁻¹
    let ω' := ω ∘ (σ.trans b.symm).symm
    let α' := α ∘ p
    let u' := u ∘ p
    let label := routedSlotLabels τ ω' α'
    let momentum := routedSlotMomenta τ (referenceWickAngularMomentum ∘ mm) u'
    let κ : Fin f ⊕ Fin m → ReferenceSamplingPlane :=
      Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α' l) • u' l))
        (fun l => referenceWickCenterMomentum (η l))
    let owner (l : Fin m) := (slot l).1
    (∀ k : Fin (d v), (A.words v).get (Fin.cast hv k) = slotEnum q f (pick'.symm ⟨v,π k⟩)) →
    ∃ h : src v = (item5AllocationSlots owner v).length,
      (∀ k : Fin (d v),
        let i := (A.words v).get (Fin.cast hv k)
        (routeBRetainedMatchingLegs D σ ω (planeColourOfLabel D ∘ α) δ (pick.symm ⟨v,π k⟩)).1 =
          planeColourOfLabel D (label i) ∧
        planeLegMomentum pick' slot τ mm κ v (.inl (π k)) =
          referenceWickCenterMomentum (jetLabelSign (label i) • momentum i)) ∧
      ∀ k : Fin (src v), planeLegMomentum pick' slot τ mm κ v (.inr k) =
        referenceWickCenterMomentum (η (item5AllocationSlotsEquiv owner v (Fin.cast h k)).val) := by
  intro pick' τ ω' α' u' label momentum κ owner hWord
  obtain ⟨h,hOrdinal⟩ := routeB_retainedSourceOrdinals slot hSlot v
  refine ⟨h, ?_, ?_⟩
  · intro k i
    rw [show i = slotEnum q f (pick'.symm ⟨v,π k⟩) from hWord k]
    constructor
    · have h := routeB_retainedMatchingLegs_eq_routedSlotLabels D b w σ p ω α δ
        (pick'.symm ⟨v,π k⟩)
      have hPick : ((blockExchange q f).trans (blockPerm b w p))
          (pick'.symm ⟨v,π k⟩) = pick.symm ⟨v,π k⟩ := by
        apply pick.injective
        change pick' (pick'.symm ⟨v,π k⟩) = pick (pick.symm ⟨v,π k⟩)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simpa only [hPick] using h.symm
    · exact planeLegMomentum_inl_eq pick' slot τ ω' α' u' mm
        (referenceWickAngularMomentum ∘ mm)
        (fun l => (referenceWickCenterMomentum_angular (mm l)).symm) κ (fun _ => rfl) v (π k)
  · intro k
    have hIdx (l : Fin m) : slot l = ⟨v,k⟩ ↔ l = slot.symm ⟨v,k⟩ := slot.eq_symm_apply.symm
    change (∑ l, if slot l = ⟨v,k⟩ then referenceWickCenterMomentum (η l) else 0) = _
    simp only [hIdx, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hOrdinal k]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
