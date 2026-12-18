-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptySibling

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestCurrent
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence

/-! # The selected empty allocation in the original inherited branch -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5CenteredAddress (unaryInheritedRequests unaryInheritedMarkedIndex)
open Item5RemainderSlot (trimOccurrenceMass)

private theorem markedSlot_empty_mass {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) {s : Item5RemainderSlot} (hs : s.word = []) (u : Pt)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (W : ENNReal) :
    let A := X.addressRemainderChange Y j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ∀ i : (A s).Ix,
      trimOccurrenceMass (A (s.translateSources u)) F w W
        (X.translateRemainderChange Y u j s i) = trimOccurrenceMass (A s) F w W i := by
  rcases s with ⟨e, n, l, x⟩
  change e = [] at hs
  subst e
  exact X.translateRemainderChange_ordinary_mass Y j u F τ keep W l x

/-- The selected empty child uses the original marked occurrence and
keeps its mass under the parent shift. The two inactive requests have
zero mass before and after transport. -/
theorem emptyMarked_trimOccurrenceMass_eq_zeroAnchor_of_current
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hi : item5AllocationSlots v.2.1 k = [])
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (W : ENNReal) (u : Pt)
    (a : (rootedRequestFamily X Y j d pivot v 0 k).Ix) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    trimOccurrenceMass (rootedRequestFamily X Y j d pivot v u k) F w W
      (rootedRequestEquiv X Y j d pivot v u k a) =
        trimOccurrenceMass (rootedRequestFamily X Y j d pivot v 0 k) F w W a := by
  intro w
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let A := X.addressRemainderChange Y j
  let S := rootedChildSlot d pivot v k
  let H : Hist j := fun k => X.history k.val
  let ζ := rootedSiblingFactor H d pivot v k
  let R t := rootedRequest X Y j d pivot v t k
  let I (R : Option ℕ × List Item5ChildRequest) :=
    Item5ChildRequest.addressList old new A R.1 R.2
  have hs : (S 0).word = [] := by
    change ((item5AllocationSlots v.2.1 k).map (v.2.2.2.2.1 k).2).map _ = []
    rw [hi, List.map_nil, List.map_nil]
  have hslot : (S 0).translateSources u = S u :=
    item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 k u
  have ht (t : Pt) : R t = (none, unaryInheritedRequests (S t) (ζ t)) :=
    rootedRequest_eq_inheritedMarked_of_current X Y j d pivot v t k hk hh hΓ
  let e t := Equiv.cast (congrArg (fun q => (I q).Ix) (ht t))
  let idx t := unaryInheritedMarkedIndex old new A (S t) (ζ t)
  let embed t (i : (A (S t)).Ix) := (e t).symm (idx t i)
  let T := X.translateRemainderChange Y u j (S 0)
  let E := T.trans (Equiv.cast (congrArg (fun p => (A p).Ix) hslot))
  have hmove (i : (A (S 0)).Ix) :
      rootedRequestEquiv X Y j d pivot v u k (embed 0 i) = embed u (E i) :=
    translateInheritedMark_of_tables (X.translateRemainder u j) (Y.translateRemainder u j)
      (X.translateRemainderChange Y u j) (rootedRequest_translated X Y j d pivot v u k)
      hslot (ht 0) (ht u) i (E i) ((cast_heq _ (T i)).symm)
  have hcases (t : Pt) (x : (I (R t)).Ix) :
      (trimOccurrenceMass (I (R t)) F w W x = 0 ∧ x ∉ Set.range (embed t)) ∨
        ∃ i : (A (S t)).Ix, x = embed t i ∧ trimOccurrenceMass (I (R t)) F w W x =
          ‖ζ t‖ₑ * trimOccurrenceMass (A (S t)) F w W i := by
    have hm := Item5CenteredAddress.occurrenceMass_cast (congrArg I (ht t)) F w W x
    rcases Item5CenteredAddress.unaryInheritedRequests_mass_cases old new A (S t) (ζ t) F w W (e t x) with h | h
    · refine Or.inl ⟨hm.trans h.1, ?_⟩
      rintro ⟨i, rfl⟩
      exact h.2 ⟨i, ((e t).apply_symm_apply _).symm⟩
    · obtain ⟨i, hi, hi'⟩ := h
      exact Or.inr ⟨i, ((e t).symm_apply_apply x).symm.trans (congrArg (e t).symm hi), hm.trans hi'⟩
  rcases hcases 0 a with hz | hn
  · rcases hcases u (rootedRequestEquiv X Y j d pivot v u k a) with hz' | hn'
    · exact hz'.1.trans hz.1.symm
    · obtain ⟨i, hi, _⟩ := hn'
      exact (hz.2 ⟨E.symm i, (rootedRequestEquiv X Y j d pivot v u k).injective
        ((hmove (E.symm i)).trans (by rw [E.apply_symm_apply, ← hi]))⟩).elim
  · obtain ⟨i, rfl, hm⟩ := hn
    rw [hmove i, hm]
    have hout := hcases u (embed u (E i))
    rcases hout with hz | hout
    · exact (hz.2 ⟨E i, rfl⟩).elim
    · obtain ⟨x, hx, hx'⟩ := hout
      have he : E i = x := by
        have hidx : idx u (E i) = idx u x := (e u).symm.injective hx
        exact eq_of_heq (Sigma.mk.inj hidx).2
      have hζ : ζ u = ζ 0 := rootedSiblingFactor_eq_zeroAnchor H d pivot v k u
      rw [hx', ← he, hζ]
      have hcast := Item5CenteredAddress.occurrenceMass_cast (congrArg A hslot) F w W (T i)
      exact congrArg (‖ζ 0‖ₑ * ·) (hcast.symm.trans (markedSlot_empty_mass X Y j hs u F τ keep W i))

/-- The selected empty child, including its joined spatial cover, is
measured by its occurrence at parent anchor zero. -/
theorem rootedRequestMass_emptyMarked_eq_zeroAnchor_of_current
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hi : item5AllocationSlots v.2.1 k = [])
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt)
    (a : (rootedRequestFamily X Y j d pivot v 0 k).Ix) :
    rootedRequestMass X Y j d pivot v F κ τ k keep u a =
      rootedRequestMass X Y j d pivot v F κ τ k keep 0 a := by
  apply rootedRequestMass_eq_zeroAnchor_of_empty X Y j d pivot v k hi F κ τ keep u a
  exact (emptyMarked_trimOccurrenceMass_eq_zeroAnchor_of_current X Y j d pivot v k
    hk hh hΓ hi F τ keep 1 u a).trans (emptyMarked_trimOccurrenceMass_eq_zeroAnchor_of_current
      X Y j d pivot v k hk hh hΓ hi F τ keep 1 0 a).symm

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
