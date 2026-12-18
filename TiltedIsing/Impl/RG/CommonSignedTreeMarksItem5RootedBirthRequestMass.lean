-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchOccurrenceMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedAddressMass

/-! # The rooted request mass of a covariance birth -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)

private theorem tsum_trimOccurrenceMass_eq (A : Item5AddressFamily)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    (∑' i : A.Ix, trimOccurrenceMass A F w W i) = W * A.cutoffMass F w := by
  have hzero (i : A.Ix) (hi : i ∉ A.select F) : trimOccurrenceMass A F w W i = 0 :=
    ite_eq_right hi
  rw [tsum_eq_sum (s := A.select F) hzero]
  rw [Item5AddressFamily.cutoffMass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left hi

/-- Both covariance marks read the same new-side child requests. A
positively allocated child contributes its local coefficient at the
actual source edge and the sum of the actual restored earlier occurrences.
The latter sum uses the relative predecessor envelope with its original
cutoff and tag, at the child's own first-source anchor. -/
theorem item5_rootedBranch_covarianceSource_cutoffMass_eq_relative
    {r q n m o f j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (k : Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = f + 2)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (T : Item5RelativeOccurrenceTransport new) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inr k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let S := item5RootedBranchChildRequest a pivot owner u z x i
    let ζ := if c i = .regular ∧ mask i S.legs then (1 + KernelChart.z H')⁻¹ ^ (S.degree / 2) else 0
    let L := (Item5CenteredState.localState D).childPart H' Γ' S.word (c i) a mask i
      (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
    let req := v.childRequests (D := D) H H' Γ Γ' mask l y i
    let V := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
    let anchor := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
    let W := V.weight κ b s t anchor
    W * (addressList old new marked none req).cutoffMass F w =
      W * (Item5AddressFamily.single L).cutoffMass F w +
        ‖ζ‖ₑ * ∑' v : (new (V.atAnchor 0)).Ix,
          item5RelativeOccurrenceRow new (T o) F w κ b s t anchor ⟨V, v⟩ := by
  intro p v l y S ζ L req V anchor W
  let R : List Item5ChildRequest := [.localTerm L, .newRemainder S ζ]
  have hreq : req = R :=
    item5_rootedBranch_covarianceChildRequests (D := D) pivot owner u z x h c i k H H' Γ Γ' mask
  let B (i : Fin 2) := addressFamily old new marked none (R.get i)
  have hsplit : (addressList old new marked none req).cutoffMass F w =
      (Item5AddressFamily.single L).cutoffMass F w +
        ‖ζ‖ₑ * (new S).cutoffMass F w := by
    rw [hreq, addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ i : Fin 2, (B i).cutoffMass F w) = _
    have h₀ : B 0 = Item5AddressFamily.single L := rfl
    have h₁ : B 1 = (new S).scale ζ := rfl
    rw [Fin.sum_univ_two, h₀, h₁, Item5AddressFamily.cutoffMass_scale]
  let E := item5RootedBranchInheritedSourceEquiv a pivot owner i ho hn new T u z x
  have hrest : W * (new S).cutoffMass F w =
      ∑' v : (new (V.atAnchor 0)).Ix,
        item5RelativeOccurrenceRow new (T o) F w κ b s t anchor ⟨V, v⟩ := by
    rw [← tsum_trimOccurrenceMass_eq]
    rw [← E.tsum_eq]
    exact tsum_congr fun v =>
      item5RootedBranchInheritedSourceEquiv_mass_eq a pivot owner i ho hn new T u z x F w κ b s t v
  rw [hsplit, mul_add, mul_left_comm W, hrest]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5RemainderSlot (trimOccurrenceMass)

/-- At each complete branch label, the finite parent gate and every child
cutoff are compatible with embeddings of the relative request carriers.
All child tag providers remain in the sum. The comparison applies to both
inherited and covariance marks, with the signed Wick channel evaluated
before inserting its modulus. -/
theorem cutoffMass_gated_sourceBranch_le_of_requestEmbeddings
    {D : KernelChart} {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tags : Set (Option ℕ))
    (I : Fin (r + 1) → Type) :
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let h := addr.2.1
    let A (i : Fin (r + 1)) :=
      let selected : Bool := match addr.2.2.2.2 with
        | .inl k => decide (i = k)
        | .inr _ => false
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none
      Item5ChildRequest.addressList old new marked site
        (addr.childRequests (D := D) H H' Γ Γ' mask l x i)
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let P := addr ∈ Item5CenteredAddress.window ((F.1.lattice j).internalAt x q)
      (Item5CenteredState.selection D j)
    let selectedTag (ts : List (Option ℕ)) := ∃ u ∈ ts, u ∈ tags
    ∀ embed : (k i : Fin (r + 1)) → I i ↪ (A i).Ix,
      (∀ k i (v : (A i).Ix), v ∉ Set.range (embed k i) →
        trimOccurrenceMass (A i) F (w (fun ts => i = k → selectedTag ts)) 1 v = 0) →
      (if P then
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
          (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).cutoffMass
            F (w selectedTag)
      else 0) ≤
      (‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
        ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ z) k).1
          (wickLineSites h.2.val (Prod.snd ∘ z) k).2))) *
        ∑ k, ∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) *
          ∑' v : I i, trimOccurrenceMass (A i) F (w (fun ts => i = k → selectedTag ts)) 1 (embed k i v) := by
  intro s z h A w P selectedTag embed hembed
  have hreindex (k i : Fin (r + 1)) :
      (A i).cutoffMass F (w (fun ts => i = k → selectedTag ts)) =
        ∑' v : I i, trimOccurrenceMass (A i) F (w (fun ts => i = k → selectedTag ts)) 1 (embed k i v) := by
    let keep (ts : List (Option ℕ)) := i = k → selectedTag ts
    let f := trimOccurrenceMass (A i) F (w keep) 1
    have hs : Function.support f ⊆ Set.range (embed k i) :=
      fun v hv => Classical.byContradiction fun hn => hv (hembed k i v hn)
    have he := (embed k i).injective.tsum_eq hs
    change (A i).cutoffMass F (w keep) = ∑' v, f (embed k i v)
    rw [he, tsum_trimOccurrenceMass_eq, one_mul]
  split_ifs with hp
  · have hpoint := addr.cutoffMass_sourceBranch_tagged_le (D := D) H H' Γ Γ' mask g g' l x
      old new marked F hκ τ tags
    dsimp only at hpoint
    change _ ≤ (‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
        ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ z) k).1
          (wickLineSites h.2.val (Prod.snd ∘ z) k).2))) *
        ∑ k, ∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) *
            (A i).cutoffMass F (w (fun ts => i = k → selectedTag ts)) at hpoint
    simp only [hreindex] at hpoint
    exact hpoint
  · exact zero_le

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
