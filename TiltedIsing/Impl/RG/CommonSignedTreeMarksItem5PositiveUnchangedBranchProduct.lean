-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchSeries

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchOccurrenceUntagged

/-! # Factor the original untouched column after the complete Wick evaluation -/

@[expose] public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- One child's untouched request list, with its current local endpoint
tag precisely when that child was allocated no sources. -/
noncomputable def requestFamily (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (earlier : Item5RemainderSlot → Item5AddressFamily)
    (i : Fin (r + 1)) : Item5AddressFamily :=
  Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0)
    (if j ≠ 0 ∧ subword e addr.1 i = [] then some j else none)
    (addr.childRequests (D := D) H Γ mask l x i)

/-- The untouched complete signed Wick factor multiplies a product of
actual child requests. A tag on any child suffices for the tagged product
bound, using that child's tagged mass. Each current segment is charged
once before applying the two product estimates. -/
theorem trimOccurrenceMass_branch_products (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (τ : ℝ)
    (W : ENNReal) (tags : Set (Option ℕ)) :
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let links := item5WickLinks j addr.2.1.2.val (Prod.snd ∘ z)
    let K := addr.wickFactor (D := D) H Γ mask g l x
    let A := addr.requestFamily (D := D) H Γ mask l x earlier
    let C := addr.addressChildren (D := D) H Γ mask g l x earlier
    ∀ i : (k : Fin (r + 1)) → (A k).Ix,
      trimOccurrenceMass C F (w all) W i =
        W * (w all [] links [] * ‖K‖ₑ * ∏ k, trimOccurrenceMass (A k) F (w all) 1 (i k)) ∧
      trimOccurrenceMass C F (w tagged) W i ≤
        W * (w all [] links [] * ‖K‖ₑ *
          ∑ p, ∏ k, trimOccurrenceMass (A k) F (w (fun ts => k = p → tagged ts)) 1 (i k)) := by
  intro all tagged w z links K A C i
  have h (keep : List (Option ℕ) → Prop) :
      trimOccurrenceMass C F (w keep) W i =
        W * (w all [] links [] * ‖K‖ₑ * trimOccurrenceMass (.product A) F (w keep) 1 i) :=
    Item5AddressFamily.trimOccurrenceMass_withWickLinks_scale D τ keep links K (.product A) F W i
  constructor
  · rw [h all, trimOccurrenceMass_product_all_eq]
  · rw [h tagged]
    exact mul_le_mul_right (mul_le_mul_right
      (Item5AddressFamily.trimOccurrenceMass_product_tagged_le D τ tags A F i) _) _

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress
