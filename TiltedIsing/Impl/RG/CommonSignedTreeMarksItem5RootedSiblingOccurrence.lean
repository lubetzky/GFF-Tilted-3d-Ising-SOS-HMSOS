-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchOccurrenceMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass

/-! # Local and recursive occurrences of an untouched rooted branch child -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)

/-- Reindex an untouched sibling on the actual rooted label into its local
request and the earlier occurrence at its own source pin. The ordered
telescope selects the new side exactly when the sibling precedes the
marked child. The equivalence works for every segment and tag weight. -/
theorem item5_rootedBranch_inheritedSiblingOccurrence_equiv
    {r q n m o f j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent)
    (k i : Fin (r + 1)) (hik : i ≠ k)
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = f + 2)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (T : Item5RelativeOccurrenceTransport (if i < k then new else old)) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inl k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let s := item5RootedBranchChildRequest a pivot owner u z x i
    let ζ := if c i = .regular ∧ mask i s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    let L := (Item5CenteredState.localState D).childPart H Γ s.word (c i) a mask i
      (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
    let A := addressList old new marked none (v.childRequests (D := D) H H Γ Γ mask l y i)
    let P := if i < k then new else old
    let rslot := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
    let E := item5RootedBranchInheritedSourceEquiv a pivot owner i ho hn P T u z x
    ∃ e : Unit ⊕ (P (rslot.atAnchor 0)).Ix ≃ A.Ix,
      ∀ (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (W : ENNReal) (t : Unit ⊕ (P (rslot.atAnchor 0)).Ix),
        trimOccurrenceMass A F w W (e t) = t.elim
          (trimOccurrenceMass (Item5AddressFamily.single L) F w W)
          (fun a => ‖ζ‖ₑ * trimOccurrenceMass (P s) F w W (E a)) := by
  intro p v l y s ζ L A P rslot E
  let req := if i < k then newRemainder s ζ else oldRemainder s ζ
  let R := [localTerm L, req]
  let B (k : Fin 2) := addressFamily old new marked none (R.get k)
  have hreq : v.childRequests (D := D) H H Γ Γ mask l y i = R := by
    have hfull := item5_rootedBranch_inheritedChildRequests (D := D) pivot owner u z x h c k i H Γ mask
    simpa only [ite_eq_right hik] using hfull
  have hget : R.get 1 = req := rfl
  have hscale : B 1 = (P s).scale ζ := by
    change addressFamily old new marked none (R.get 1) = _
    rw [hget]
    by_cases hi : i < k <;>
      simp only [req, P, hi, ite_true, ite_false, addressFamily]
  let E₀ : (P (rslot.atAnchor 0)).Ix ≃ ((P s).scale ζ).Ix := E
  let E₁ : (P (rslot.atAnchor 0)).Ix ≃ (B 1).Ix :=
    E₀.trans (Equiv.cast (congrArg Item5AddressFamily.Ix hscale.symm))
  let split : Unit ⊕ (B 1).Ix ≃ (Σ p : Fin 2, (B p).Ix) :=
    { toFun := fun t => t.elim (fun a => ⟨0, a⟩) (fun a => ⟨1, a⟩)
      invFun := fun t => Fin.cases (motive := fun p => (B p).Ix → _) Sum.inl
        (fun p => (Subsingleton.elim p 0).symm ▸ Sum.inr) t.1 t.2
      left_inv := by
        intro v
        cases v <;> rfl
      right_inv := by
        rintro ⟨p, a⟩
        refine Fin.cases ?_ ?_ p a
        · intro a
          rfl
        · intro t
          have ht : t = 0 := Subsingleton.elim _ _
          subst t
          intro a
          rfl }
  let back : (addressList old new marked none R).Ix ≃ A.Ix :=
    Equiv.cast (congrArg (fun R => (addressList old new marked none R).Ix) hreq.symm)
  refine ⟨((Equiv.sumCongr (Equiv.refl Unit) E₁).trans split).trans back, ?_⟩
  intro F w W t
  let v' := split ((Equiv.sumCongr (Equiv.refl Unit) E₁) t)
  have hcast : trimOccurrenceMass A F w W (back v') =
      trimOccurrenceMass (addressList old new marked none R) F w W v' :=
    (Item5CenteredAddress.occurrenceMass_cast
      (congrArg (addressList old new marked none) hreq.symm) F w W v').symm
  refine hcast.trans ((Item5CenteredAddress.bindUniv_occurrenceMass B F w W v').trans ?_)
  cases t with
  | inl a => rfl
  | inr a =>
    change trimOccurrenceMass (B 1) F w W (E₁ a) = _
    exact (Item5CenteredAddress.occurrenceMass_cast hscale.symm F w W (E a)).symm.trans
      (Item5CenteredAddress.scale_occurrenceMass (P s) ζ F w W (E a))

end TiltedIsing.Impl.RG.Packet3
