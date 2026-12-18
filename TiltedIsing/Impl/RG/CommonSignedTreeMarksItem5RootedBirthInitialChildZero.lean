-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthChildCutoff

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyRequestEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestTable
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestProduct
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialMass
import Mathlib.Tactic

/-! # The selected child of a shell-zero primitive birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

private theorem rootedRequestMass_initialBirthChild_eq_zero {D : KernelChart} {r m : ℕ}
    (P Q : Item5PrimitivePrefix D) (hP : (P.history 0).2 = 0) (hQ : (Q.history 0).2 = 0)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hc : v.2.2.2.1.1 k = .regular)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt) :
    let X := P.replaceBefore Q 0
    let Y := P.replaceBefore Q 1
    ∀ a, rootedRequestMass X Y 0 d pivot v F κ τ k keep u a = 0 := by
  intro X Y a
  let H : Hist 0 := fun i => X.history i.val
  let K : Hist 0 := fun i => Y.history i.val
  let S := rootedChildSlot d pivot v k u
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  have hz : KernelChart.z H = 0 := hP
  have hz' : KernelChart.z K = 0 := hQ
  have hlocal (G : Hist 0) (hG : KernelChart.z G = 0) Γ :
      rootedSiblingLocal D G Γ d pivot v k u = 0 := by
    unfold rootedSiblingLocal
    rw [hc]
    exact item5_localChild_zero D G hG Γ _ _ _ _ _
  have hratio : rootedSiblingFactor K d pivot v k u = rootedSiblingFactor H d pivot v k u := by
    simp only [rootedSiblingFactor, hz, hz']
  let child := X.addressRemainderChange Y 0
  have hchild : (child S).cutoffMass F w = 0 := by
    have hz (p : (child S).Ix) : (child S).coefficient p = 0 :=
      P.coefficient_addressRemainderChange_eq_zero_at_birth Q 0 S p
    simp only [Item5AddressFamily.cutoffMass, hz, enorm_zero, zero_mul, Finset.sum_const_zero]
  have hreq : (rootedRequestFamily X Y 0 d pivot v u k).cutoffMass F w = 0 := by
    let old := X.addressRemainder 0
    let new := Y.addressRemainder 0
    let requests : List Item5ChildRequest :=
      [.localTerm 0, .oldRemainder S 0, .markedRemainder S (rootedSiblingFactor K d pivot v k u)]
    have htable : rootedRequest X Y 0 d pivot v u k = (none, requests) := by
      have h := rootedRequest_eq_birthChild X Y 0 d pivot v u k hk
      change _ = (none, [Item5ChildRequest.localTerm (rootedSiblingLocal D K (Y.source 0) d pivot v k u -
        rootedSiblingLocal D H (X.source 0) d pivot v k u),
        Item5ChildRequest.oldRemainder S (rootedSiblingFactor K d pivot v k u - rootedSiblingFactor H d pivot v k u),
        Item5ChildRequest.markedRemainder S (rootedSiblingFactor K d pivot v k u)]) at h
      have hchange : rootedSiblingFactor K d pivot v k u - rootedSiblingFactor H d pivot v k u = 0 :=
        sub_eq_zero.mpr hratio
      rwa [hlocal K hz', hlocal H hz, sub_self, hchange] at h
    unfold rootedRequestFamily
    rw [htable, addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ i : Fin 3, (addressFamily old new child none (requests.get i)).cutoffMass F w) = 0
    have h₀ : requests.get 0 = .localTerm 0 := rfl
    have h₁ : requests.get 1 = .oldRemainder S 0 := rfl
    have h₂ : requests.get 2 = .markedRemainder S (rootedSiblingFactor K d pivot v k u) := rfl
    have hsingle : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
      simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
    simp only [Fin.sum_univ_three, h₀, h₁, h₂, addressFamily, Item5AddressFamily.cutoffMass_scale,
      hsingle, hchild, enorm_zero, zero_mul, mul_zero, add_zero]
  have hsum : (∑' i, rootedRequestMass X Y 0 d pivot v F κ τ k keep u i) = 0 := by
    rw [rootedRequestMass_tsum_eq_cutoffMass, hreq, mul_zero]
  exact le_antisymm ((ENNReal.le_tsum a).trans_eq hsum) zero_le

/-- After the endpoint is switched, a primitive birth at zero has no
selected-child contribution. The initial evaluator has no prepared
local for any word, and the incoming field factors on the two sides
are one. This holds on the original cutoff with either tag choice. -/
theorem sourceWickBranch_initialBirthChild_env_zero {D : KernelChart}
    (P Q : Item5PrimitivePrefix D) (hP : (P.history 0).2 = 0) (hQ : (Q.history 0).2 = 0)
    (m : ℕ) (F : Item5Cutoff) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (τ : ℝ)
    (tags : Set (Option ℕ)) (tag : Bool) :
    let X := P.replaceBefore Q 0
    let Y := P.replaceBefore Q 1
    let A := X.sourceWickAddresses Y 0 false
    let keep (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    Env (fun u (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) =>
      if X.sourceWickMarkKind Y 0 false (a.1.atAnchor 0) a.2 = .child then
        item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y 0 false m)
          F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b
          (infraredScale D.shell 0) (infraredScale D.shell 1) u a else 0) 0 := by
  intro X Y A keep
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let s := infraredScale D.shell 0
  let t := infraredScale D.shell 1
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  refine (sourceWickBranch_child_env_of_grouped X Y 0 m pivot F κ τ b keep
    (fun _ _ _ _ => 0) ?_).of_le (fun _ _ => le_rfl) (by simp only [tsum_zero, le_refl])
  intro r owner c k
  refine ⟨fun _ => 0, ?_, by simp only [tsum_zero, le_refl]⟩
  rintro u ⟨d, π, h, z, x, a⟩
  let v : Item5BranchRootedLabel d.family m (pivot r d) := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
  let v₀ := (rootedEquiv (u := 0) (pivot r d)).symm v
  let row (keep : List (Option ℕ) → Prop) :=
    item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y 0 false m)
      F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s t u (originalColumn X Y 0 d v₀ a)
  change row keep ≤ 0
  by_cases hc : c k = .regular
  · let z₀ := cast (childFamily_Ix_eq_rootedRequest X Y 0 d (pivot r d) v 0) a
    let mass i keep := rootedRequestMass X Y 0 d (pivot r d) v F κ τ i keep u (z₀ i)
    let factor := rootedBranchFactor X Y 0 d (pivot r d) v κ b t τ u
    have hzero (keep : List (Option ℕ) → Prop) : mass k keep = 0 :=
      rootedRequestMass_initialBirthChild_eq_zero P Q hP hQ d (pivot r d) v k rfl hc F κ τ keep u _
    have h := originalColumn_row_le_rootedRequest_products X Y 0 d (pivot r d) v u F hκ hb ht τ tags a
    have hp (pred : Fin (r + 2) → List (Option ℕ) → Prop) : (∏ i, mass i (pred i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (hzero _)
    cases tag
    · have he : keep = (fun _ => True) := by funext ts; simp [keep]
      rw [he]
      have hrow : row (fun _ => True) ≤ factor * ∏ i, mass i (fun _ => True) := h.1
      rwa [hp, mul_zero] at hrow
    · have he : keep = (fun ts => ∃ k ∈ ts, k ∈ tags) := by funext ts; simp [keep]
      rw [he]
      have hrow : row (fun ts => ∃ k ∈ ts, k ∈ tags) ≤
          factor * ∑ p : Fin (r + 2), ∏ i, mass i (fun ts => i = p → ∃ k ∈ ts, k ∈ tags) := h.2
      simpa only [hp, Finset.sum_const_zero, mul_zero] using hrow
  · have hbad : ¬ ∀ i, c i ∈ Item5CenteredState.selection D 0
        ((item5AllocationSlots owner i).map (z i).2) := by
      intro hh
      exact hc (by simpa [Item5CenteredState.selection] using hh k)
    exact (originalColumn_row_eq_zero_of_unselectedComponent X Y 0 d (pivot r d) v
      hbad F w κ b s t u a).le

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
