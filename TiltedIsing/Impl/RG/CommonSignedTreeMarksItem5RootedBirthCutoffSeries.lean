-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthAllocated
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedCutoffSeries

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthChildCutoff

/-! # Sum the original child-marked birth columns over ordered allocations -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- On the original cutoff, the complete child-marked branch at a
positive primitive birth is bounded by the allocated predecessor
series. The selected birth and the provider of the interaction tag
are separate indices. -/
theorem sourceWickBranch_childBirth_env_of_predecessorRows
    {D : KernelChart} {m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M Cs Cd : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (pred : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal) :
    let t := j + 1
    let X := P.replaceBefore Q t
    let Y := P.replaceBefore Q (t + 1)
    let s := infraredScale D.shell t
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :=
      (item5AllocationSlots owner i).length
    let B r owner k tag i := ∑ c ∈ Item5InputComponent.all,
      birthChildComponentCap X Y j F κ τ b (M * s) Cs Cd M (keep tag) k i c
        (l r owner i) (pred r owner k tag i)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    ‖(K (Fin.last t)).1‖ ≤ 1 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    D.item5ShellControl t (X.paired t) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    (∀ e v w, ‖X.source t e v w‖ ≤ Cs) →
    (∀ e v w, ‖Y.source t e v w‖ ≤ Cs) →
    (∀ e v w, ‖Y.source t e v w - X.source t e v w‖ ≤ Cd) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s < ⊤) →
    (∀ r owner k tag i, 0 < l r owner i → pred r owner k tag i < ⊤) →
    (∀ r owner k tag o, l r owner k = o + 1 →
      Env (item5RelativeOccurrenceRow (X.addressRemainder t)
        (D.item5PositiveAddressTransport.remainder X t o) F (w tag) κ b s s) (pred r owner k tag k)) →
    (∀ r owner k tag i o, l r owner i = o + 1 → i ≠ k →
      Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder t) (Y.addressRemainder t) (decide (i < k)))
        (siblingRelativeTransport X Y t (decide (i < k)) o) F (w tag) κ b s s) (pred r owner k tag i)) →
    ∀ tag,
      let A := X.sourceWickAddresses Y t false
      Env (fun u (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) =>
        if X.sourceWickMarkKind Y t false (a.1.atAnchor 0) a.2 = .child then
          item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y t false m)
            F (w tag) κ b s (infraredScale D.shell (t + 1)) u a else 0)
        (inheritedBranchSeries word hw (c₁ / cΓ) tag B) := by
  intro t X Y s H K ζ ξ keep w l B hlo hhi hlo' hhi' hK hreserve hg hCs hCs' hCd hOrd hFinite hSel hSib tag A
  let W r (owner : Fin (m + 1) → Fin (r + 2)) :=
    ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (c₁ / cΓ) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
  let C r owner (c : Fin (r + 2) → Item5InputComponent) k tag i :=
    birthChildComponentCap X Y j F κ τ b (M * s) Cs Cd M (keep tag) k i (c i)
      (l r owner i) (pred r owner k tag i)
  let product (r : ℕ) (a : Bool → Fin (r + 2) → ENNReal) :=
    if tag then ∑ p, ∏ i, a (i == p) i else ∏ i, a false i
  let cap r owner c k := W r owner * product r (C r owner c k)
  have hcaps : ∀ r owner c k,
      Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := t)
        (pivot := pivot r) (owner := owner) (c := c) (k := k) F κ τ b (keep tag)) (cap r owner c k) := by
    intro r owner c k
    have h := birthFixedAllocation_env_of_predecessorRows P Q j word hw (pivot r) owner c k F tags
      hκ hτ hb hc₁ hcΓ hM (pred r owner k) hlo hhi hlo' hhi' hK hreserve hg hCs hCs' hCd hOrd
      (hFinite r owner k) (hSel r owner k) (hSib r owner k)
    cases tag
    · exact h.1
    · exact h.2
  refine (sourceWickBranch_child_env_of_grouped X Y t m pivot F κ τ b (keep tag) cap hcaps).of_le
    (fun _ _ => le_rfl) (le_of_eq ?_)
  unfold inheritedBranchSeries
  apply tsum_congr
  intro r
  apply tsum_congr
  intro owner
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro k
  have hprod (f : Fin (r + 2) → Bool) :
      (∑' c : Fin (r + 2) → Item5InputComponent, ∏ i, C r owner c k (f i) i) =
        ∏ i, B r owner k (f i) i :=
    inheritedChildLabelCap_tsum_componentProduct
      (fun a i c => birthChildComponentCap X Y j F κ τ b (M * s) Cs Cd M (keep a) k i c
        (l r owner i) (pred r owner k a i)) f
  change (∑' c, W r owner * product r (C r owner c k)) = W r owner * product r (B r owner k)
  rw [ENNReal.tsum_mul_left]
  congr 1
  cases tag
  · exact hprod (fun _ => false)
  · change (∑' c, ∑ p, ∏ i, C r owner c k (i == p) i) = ∑ p, ∏ i, B r owner k (i == p) i
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact Finset.sum_congr rfl fun p _ => hprod (fun i => i == p)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
