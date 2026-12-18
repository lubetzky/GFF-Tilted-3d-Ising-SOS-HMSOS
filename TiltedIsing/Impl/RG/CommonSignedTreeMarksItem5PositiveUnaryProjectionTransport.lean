-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrenceMap

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryChildTransport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestLift

/-! # Restore the unary predecessor under the actual child equivalence -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5ChildRequest

/-- The partial inherited-child projection commutes with restoration of
the absolute source anchor. The original child equivalence preserves
both the selected third request and the two zero requests. -/
theorem unaryOccurrenceProjection_translate_of_specs
    {D : KernelChart} {j q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e) (t : Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (hk : addr.2.2.2.2 = .inl 0)
    (s : Item5RemainderSlot) (ζ ζ' : ℂ)
    (ha : addr.childRequests (D := D) H H Γ Γ mask l x 0 = unaryInheritedRequests s ζ)
    (hb : ((translateWord t) addr).childRequests (D := D) H H Γ Γ mask l (fun k => x k + t) 0 =
      unaryInheritedRequests (s.translateSources t) ζ') :
    let A := addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked
    let a' := (translateWord t) addr
    let A' := a'.addressChildren (D := D) H H Γ Γ mask g g l (fun k => x k + t) old new marked
    ∀ (out : A.Ix → Option (marked s).Ix)
      (out' : A'.Ix → Option (marked (s.translateSources t)).Ix),
      (∀ v i, out v = some i ↔ HEq (v 0) (unaryInheritedMarkedIndex old new marked s ζ i)) →
      (∀ v i, out' v = some i ↔
        HEq (v 0) (unaryInheritedMarkedIndex old new marked (s.translateSources t) ζ' i)) →
      ∀ v, out' (addr.translateChildAddresses (D := D) t H H Γ Γ mask g g l x ho hn hm v) =
        (out v).map (hm s) := by
  intro A a' A' out out' hOut hOut'
  let T : A.Ix ≃ A'.Ix := addr.translateChildAddresses (D := D) t H H Γ Γ mask g g l x ho hn hm
  let R (xs : List Item5ChildRequest) := (addressList old new marked none xs).Ix
  have hmove (v : A.Ix) (i : (marked s).Ix) (hi : out v = some i) :
      out' (T v) = some (hm s i) := by
    let b := unaryInheritedMarkedIndex old new marked s ζ i
    let b' := unaryInheritedMarkedIndex old new marked (s.translateSources t) ζ' (hm s i)
    have hcast : HEq ((Equiv.cast (congrArg R ha)).symm b) b := cast_heq (congrArg R ha).symm b
    have hcast' : HEq ((Equiv.cast (congrArg R hb)).symm b') b' := cast_heq (congrArg R hb).symm b'
    have hv := ((hOut v i).mp hi).trans hcast.symm
    have hT := addr.translateChildAddresses_unary_marked_apply (D := D) t H H Γ Γ mask g g l x
      ho hn hm hk s ζ ζ' ha hb v i hv
    exact (hOut' (T v) (hm s i)).mpr (hT.trans hcast')
  intro v
  change out' (T v) = (out v).map (hm s)
  cases hv : out v with
  | some i => exact hmove v i hv
  | none =>
    cases ht : out' (T v) with
    | none => rfl
    | some i' =>
      let i := (hm s).symm i'
      have hi : hm s i = i' := (hm s).apply_symm_apply i'
      obtain ⟨v₀, hv₀, _⟩ := addr.existsUnique_unaryChild_marked_request (D := D) H H Γ Γ
        mask g g l x old new marked hk s ζ ha i
      have hv₀' := (hOut v₀ i).mpr hv₀
      have hmoved : out' (T v₀) = some i' := (hmove v₀ i hv₀').trans (congrArg some hi)
      have hk' : a'.2.2.2.2 = .inl 0 := hk
      obtain ⟨u, _, hu⟩ := a'.existsUnique_unaryChild_marked_request (D := D) H H Γ Γ
        mask g g l (fun k => x k + t) old new marked hk' (s.translateSources t) ζ' hb i'
      have hv_eq : T v = T v₀ :=
        (hu (T v) ((hOut' (T v) i').mp ht)).trans
          (hu (T v₀) ((hOut' (T v₀) i').mp hmoved)).symm
      have he : v = v₀ := T.injective hv_eq
      rw [he, hv₀'] at hv
      cases hv

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
