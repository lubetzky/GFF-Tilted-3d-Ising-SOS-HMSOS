-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchingLabels
public import TiltedIsing.Impl.RG.RouteBReferenceScalarSlotTransport

/-! # Local coordinates of a matched incoming word in the two loop integrals -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Relabelled plane and sampled incoming words have the same jet labels
and the same plane momenta at every field ordinal. -/
theorem vacuumMatchedChildFieldCoordinates
    (D : AdaptedInfraredCutoffData) {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w σ : Equiv.Perm (Fin s.q)) (ω : Fin s.q → Fin 2)
    (δ : Fin s.q ⊕ (Fin s.q ⊕ Fin 0) → JetMultiIndex)
    (p : Fin s.q → ReferenceSamplingPlane) (η : Fin m → ReferenceSamplingPlane) (v : Fin (s.r+1)) :
    let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
    let pick := relabelPick s.pick b w (Equiv.refl _)
    let t := referenceWickAngularMomentum ∘ p
    let β := routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4)
    let ℓ := routedSlotMomenta σ t (Fin.elim0 : Fin 0 → ℝ × ℝ)
    let κ := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) η
    ∃ h : s.fields v = (A.words v).length, ∀ k : Fin (s.fields v),
      let i := (A.words v).get (Fin.cast h k)
      vacuumMatchingLegs D σ ω δ (pick.symm ⟨v,k⟩) =
        routeBVacuumJetLegEquiv D (β i, δ ((slotEnum s.q 0).symm i)) ∧
      planeLegMomentum pick s.sourceSlots σ p κ v (.inl k) =
        referenceWickCenterMomentum (jetLabelSign (β i) • ℓ i) := by
  intro A pick t β ℓ κ
  have hw : A.words v = List.ofFn (fun k : Fin (s.fields v) =>
      slotEnum s.q 0 (pick.symm ⟨v,k⟩)) :=
    relabelledFamily_words _ s.pick (routeBSelectedPlaneFamily_words s) b w (Equiv.refl _) v
  have h : s.fields v = (A.words v).length := by rw [hw, List.length_ofFn]
  refine ⟨h, fun k => ?_⟩
  have hg : (A.words v).get (Fin.cast h k) = slotEnum s.q 0 (pick.symm ⟨v,k⟩) := by
    have he := congrArg (fun l : List (Fin (s.q+s.q+0)) => l[k.val]?) hw
    have hk : k.val < (A.words v).length := (Fin.cast h k).isLt
    simpa only [List.getElem?_eq_getElem hk, List.getElem?_ofFn, k.isLt, dite_true,
      Option.some.injEq, List.get_eq_getElem, Fin.val_cast] using he
  simp only [hg, Equiv.symm_apply_apply]
  refine ⟨vacuumMatchingLegs_eq_routedSlotLabels D σ ω δ _, ?_⟩
  exact planeLegMomentum_inl_eq pick s.sourceSlots σ ω Fin.elim0 Fin.elim0 p t
    (fun l => (referenceWickCenterMomentum_angular (p l)).symm) κ (fun l => l.elim0) v k

/-- The source-colour list and the source frequencies use the very same
ordered allocation slots on both sides of the vacuum comparison. -/
theorem vacuumMatchedChildSourceOrdinals
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (v : Fin (s.r+1)) :
    let owner (l : Fin m) := (s.sourceSlots l).1
    ∃ h : s.sources v = (item5AllocationSlots owner v).length,
      ∀ k : Fin (s.sources v),
        s.sourceSlots.symm ⟨v,k⟩ = (item5AllocationSlotsEquiv owner v (Fin.cast h k)).val := by
  classical
  intro owner
  obtain ⟨h, _⟩ := packet9RouteB_vacuumSourceMomentum_eq_allocated s (Equiv.refl _)
    (fun _ => 0) (fun _ => 0) v
  refine ⟨h, fun k => ?_⟩
  let l := s.sourceSlots.symm ⟨v,k⟩
  let η (i : Fin m) : ReferenceSamplingPlane := if i = l then
    referenceLatticePoint (fun _ => 1) else 0
  obtain ⟨h', hη⟩ := packet9RouteB_vacuumSourceMomentum_eq_allocated s (Equiv.refl _)
    (fun _ => 0) η v
  have hSlot (i : Fin m) : s.sourceSlots i = ⟨v,k⟩ ↔ i = l :=
    s.sourceSlots.eq_symm_apply.symm
  have he := hη k
  simp only [planeLegMomentum, Sum.elim_inr, hSlot, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  change l = _
  by_contra hn
  have hn' : (item5AllocationSlotsEquiv owner v (Fin.cast h' k)).val ≠ l := Ne.symm hn
  change η l = η (item5AllocationSlotsEquiv owner v (Fin.cast h' k)).val at he
  have hzero : referenceLatticePoint (fun _ => 1) = (0 : ReferenceSamplingPlane) := by
    simpa only [η, if_pos rfl, if_neg hn'] using he
  have hcoord := congrArg (fun x : ReferenceSamplingPlane => x.ofLp 0) hzero
  norm_num [referenceLatticePoint] at hcoord

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
