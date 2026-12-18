-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchRequests
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedSourceEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveEnvelopeTarget

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence

/-! # The distinguished recursive occurrence in a rooted branch -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5RemainderSlot (trimOccurrenceMass)
open Item5CenteredAddress (unaryInheritedRequests unaryInheritedMarkedIndex)

/-- Restore the allocated positive child's occurrence from its own source
pin. The input index depends only on this child's relative configuration,
even when the parent placement and absolute first-source anchor move. -/
noncomputable def item5RootedBranchInheritedSourceEquiv {r N m o n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = n + 2)
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (u : Pt) (z : (k : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner k)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) :
    (A ((item5BranchChildSourceSlot a pivot owner i ho hn (z i)).atAnchor 0)).Ix ≃
      (A (item5RootedBranchChildRequest a pivot owner u z x i)).Ix := by
  let v := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
  let y := item5BranchChildSourceAnchor owner i ho (z i).2
    (item5BranchAbsolutePivot u z x i)
  have h : item5RootedBranchChildRequest a pivot owner u z x i = v.atAnchor y :=
    (item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot a pivot owner i ho hn u z x)
  exact (T o y v).trans (Equiv.cast (congrArg (fun s => (A s).Ix) h.symm))

/-- On the actual rooted branch label, the distinguished child contributes
only its marked recursive request. Restoring that predecessor uses its own
source pin and preserves its cutoff and tag weights. -/
theorem item5_rootedBranch_inheritedSourceOccurrence_embed
    {r q n m o f j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (ho : (item5AllocationSlots owner k).length = o + 1)
    (hn : (a.words k).length = f + 2)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (T : Item5RelativeOccurrenceTransport marked)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inl k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let s := item5RootedBranchChildRequest a pivot owner u z x k
    let ζ := if c k = .regular ∧ mask k s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    let req := v.childRequests (D := D) H H Γ Γ mask l y k
    let A := Item5ChildRequest.addressList old new marked none
    let rslot := item5BranchChildSourceSlot a pivot owner k ho hn (z k)
    let E := item5RootedBranchInheritedSourceEquiv a pivot owner k ho hn marked T u z x
    ∃ embed : (marked (rslot.atAnchor 0)).Ix ↪ (A req).Ix,
      (∀ t, trimOccurrenceMass (A req) F w W (embed t) =
        ‖ζ‖ₑ * trimOccurrenceMass (marked s) F w W (E t)) ∧
      ∀ i, i ∉ Set.range embed → trimOccurrenceMass (A req) F w W i = 0 := by
  intro p v l y s ζ req A rslot E
  have hreq : req = unaryInheritedRequests s ζ := by
    have hrequests := item5_rootedBranch_inheritedChildRequests (D := D) pivot owner u z x h c k k H Γ mask
    simpa only [ite_true] using hrequests
  let castRequest : (A req).Ix ≃ (A (unaryInheritedRequests s ζ)).Ix :=
    Equiv.cast (congrArg (fun R => (A R).Ix) hreq)
  let selected := unaryInheritedMarkedIndex old new marked s ζ
  have hselected : Function.Injective selected := by
    intro v₁ v₂ h
    exact eq_of_heq (Sigma.mk.inj h).2
  let embed : (marked (rslot.atAnchor 0)).Ix ↪ (A req).Ix :=
    ⟨fun t => castRequest.symm (selected (E t)),
      castRequest.symm.injective.comp (hselected.comp E.injective)⟩
  have hmass (i : (A req).Ix) : trimOccurrenceMass (A req) F w W i =
      trimOccurrenceMass (A (unaryInheritedRequests s ζ)) F w W (castRequest i) :=
    Item5CenteredAddress.occurrenceMass_cast (congrArg A hreq) F w W i
  refine ⟨embed, ?_, ?_⟩
  · intro t
    rcases Item5CenteredAddress.unaryInheritedRequests_mass_cases old new marked s ζ F w W
      (selected (E t)) with hz | ⟨t', ht', ht⟩
    · exact (hz.2 ⟨E t, rfl⟩).elim
    · have hsame := hselected ht'
      have hcast : castRequest (embed t) = selected (E t) := castRequest.apply_symm_apply _
      rw [hmass, hcast, ht, ← hsame]
  · intro i hi
    rcases Item5CenteredAddress.unaryInheritedRequests_mass_cases old new marked s ζ F w W
      (castRequest i) with hz | ⟨t, ht, _⟩
    · exact (hmass i).trans hz.1
    · apply (hi ⟨E.symm t, ?_⟩).elim
      change castRequest.symm (selected (E (E.symm t))) = i
      change castRequest i = selected t at ht
      rw [E.apply_symm_apply, ← ht, castRequest.symm_apply_apply]

end TiltedIsing.Impl.RG.Packet3
