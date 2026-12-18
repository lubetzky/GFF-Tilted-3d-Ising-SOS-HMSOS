-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedAddressMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChannel

/-! # The original tag on an unchanged complete Wick row -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

/-- A tag on an untouched product can be paid at any child that
contains the selected endpoint. The complete signed Wick coefficient
and its spatial links are extracted once. -/
theorem cutoffMass_tagged_le {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (τ : ℝ)
    (tags : Set (Option ℕ)) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let links := item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z)
    let A (i : Fin (r + 1)) :=
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] then some j else none
      Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0) site
        (addr.childRequests (D := D) H Γ mask l x i)
    let w := Item5AddressFamily.allSegmentsWeight D τ
    (addr.addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F
        (w (fun ts => ∃ u ∈ ts, u ∈ tags)) ≤
      w (fun _ => True) [] links [] * ‖addr.wickFactor (D := D) H Γ mask g l x‖ₑ *
        ∑ k, ∏ i, (A i).cutoffMass F (w (fun ts => i = k → ∃ u ∈ ts, u ∈ tags)) := by
  intro z links A w
  rw [addressChildren, Item5AddressFamily.cutoffMass_withWickLinks_allSegments,
    Item5AddressFamily.cutoffMass_scale, ← mul_assoc]
  exact mul_le_mul_right (Item5AddressFamily.cutoffMass_product_tagged_le D τ tags A F) _

/-- The unchanged empty-word row uses the same complete signed channel
as the inherited row. The choice of a child in the inherited row
affects its request and leaves this Wick factor intact. -/
theorem wickFactor_eq_ordinaryInherited {D : KernelChart}
    {r q n j : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    let marked : Item5CenteredAddress a [] :=
      ⟨addr.1, addr.2.1, addr.2.2.1, addr.2.2.2, .inl i⟩
    addr.wickFactor (D := D) H Γ mask g l x =
      marked.wickFactor (D := D) H H Γ Γ mask g g l x := by
  intro marked
  rw [marked.wickFactor_ordinary_inherited_eq_channel H H Γ Γ mask g g l x i rfl]
  simp [wickFactor, marked, subword]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress
