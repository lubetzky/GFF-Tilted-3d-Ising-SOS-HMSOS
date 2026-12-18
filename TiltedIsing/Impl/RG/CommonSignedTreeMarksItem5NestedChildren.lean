-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressWindows

/-! # Nested cutoff selection for the complete ordinary and sourced children -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily

theorem Item5ChildRequest.nested_addressList
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : ∀ s, (old s).Nested) (hn : ∀ s, (new s).Nested) (hm : ∀ s, (marked s).Nested)
    (site : Option ℕ) (requests : List Item5ChildRequest) :
    (addressList old new marked site requests).Nested := by
  apply nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl)
  intro i
  cases site <;> cases requests.get i <;>
    first
    | exact nested_single _
    | exact (nested_single _).atOrdinaryEndpoint _
    | exact (ho _).scale _
    | exact (hn _).scale _
    | exact (hm _).scale _

section Children

variable {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
  {e : SourceWord} {D : KernelChart} {j : ℕ}

theorem Item5CenteredAddress.nested_addressChildren (addr : Item5CenteredAddress a e)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : ∀ s, (old s).Nested) (hn : ∀ s, (new s).Nested) (hm : ∀ s, (marked s).Nested) :
    (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).Nested :=
  Nested.withWickLinks
    ((nested_product _ fun _ => Item5ChildRequest.nested_addressList ho hn hm _ _).scale _) _

theorem Item5CenteredUnmarkedAddress.nested_addressChildren (addr : Item5CenteredUnmarkedAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {earlier : Item5RemainderSlot → Item5AddressFamily} (he : ∀ s, (earlier s).Nested) :
    (addr.addressChildren (D := D) H Γ mask g l x earlier).Nested :=
  ((nested_product _ fun _ => Item5ChildRequest.nested_addressList he
    (fun _ => nested_single 0) (fun _ => nested_single 0) _ _).scale _).withWickLinks _

end Children

end TiltedIsing.Impl.RG.Packet3
