-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport

import Mathlib.Tactic

/-! # Universal endpoint restriction on an actual ordinary branch -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily

private theorem Item5AddressFamily.HasOrdinaryEndpoint.withWickLinks
    {A : Item5AddressFamily} {F : Item5Cutoff} (h : A.HasOrdinaryEndpoint F)
    (links : List Item5WickLink) : (A.withWickLinks links).HasOrdinaryEndpoint F :=
  fun i hi hz => h i hi hz

namespace Item5CenteredAddress

/-- An ordinary branch with at least two children has a sibling of
the selected mark. A nonzero coefficient from that sibling contains
an untouched ordinary endpoint, including in the recursive case. -/
theorem ordinaryBranch_hasEndpoint
    {D : KernelChart} {j r q n : ℕ} (hj : j ≠ 0) (hr : 0 < r)
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredAddress a []) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (X Y : Item5PrimitivePrefix D) (hX₀ : (X.history 0).2 = 0)
    (hY₀ : (Y.history 0).2 = 0) (F : Item5Cutoff) :
    (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x
      (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)).HasOrdinaryEndpoint F := by
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let marked := X.addressRemainderChange Y j
  let i₀ : Fin (r + 1) := 0
  let i₁ : Fin (r + 1) := ⟨1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, addr.2.2.2.2 ≠ Sum.inl i := by
    by_cases h : addr.2.2.2.2 = Sum.inl i₀
    · refine ⟨i₁, ?_⟩
      rw [h]
      intro he
      have hval := congrArg Fin.val (Sum.inl.inj he)
      exact Nat.zero_ne_one (by simpa [i₀, i₁] using hval)
    · exact ⟨i₀, h⟩
  have hsw : subword [] addr.1 i = [] := by simp [subword]
  have hword : (addr.childSlot l x i).word = [] := by simp [childSlot, subword]
  have hLocal (c : ℂ) :
      (Item5ChildRequest.addressFamily old new marked (some j) (.localTerm c)).HasOrdinaryEndpoint F :=
    hasOrdinaryEndpoint_atOrdinaryEndpoint _ F _
  have hOld (z : ℂ) :
      (Item5ChildRequest.addressFamily old new marked (some j)
        (.oldRemainder (addr.childSlot l x i) z)).HasOrdinaryEndpoint F :=
    (X.addressRemainder_ordinary_hasEndpoint hX₀ j _ hword F).scale z
  have hNew (z : ℂ) :
      (Item5ChildRequest.addressFamily old new marked (some j)
        (.newRemainder (addr.childSlot l x i) z)).HasOrdinaryEndpoint F :=
    (Y.addressRemainder_ordinary_hasEndpoint hY₀ j _ hword F).scale z
  rw [addressChildren]
  apply HasOrdinaryEndpoint.withWickLinks
  apply HasOrdinaryEndpoint.scale
  refine hasOrdinaryEndpoint_product_of_child _ F i ?_
  dsimp only
  cases hMark : addr.2.2.2.2 with
  | inl k =>
    have hik : i ≠ k := fun he => hi (he.symm ▸ hMark)
    simp only [hik, decide_false, hsw, eq_self, and_true, ite_eq_left hj]
    apply item5_addressList_hasEndpoint_of_requests
    intro request hrequest
    unfold childRequests at hrequest
    simp only [hMark, hik, ite_false] at hrequest
    by_cases hlt : i < k
    · simp only [hlt, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hrequest
      rcases hrequest with rfl | rfl
      · exact hLocal _
      · exact hNew _
    · simp only [hlt, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hrequest
      rcases hrequest with rfl | rfl
      · exact hLocal _
      · exact hOld _
  | inr k =>
    simp only [hsw, eq_self, and_true, ite_eq_left hj]
    apply item5_addressList_hasEndpoint_of_requests
    intro request hrequest
    unfold childRequests at hrequest
    simp only [hMark, List.mem_cons, List.not_mem_nil, or_false] at hrequest
    rcases hrequest with rfl | rfl
    · exact hLocal _
    · exact hNew _

end Item5CenteredAddress

namespace Item5PrimitivePrefix

/-- Testing for an untouched ordinary endpoint among all tags leaves
the unrestricted inherited branch mass unchanged at every arity. -/
theorem ordinaryWickMarkMassAtArity_eq_universalTag {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ) (hj : j ≠ 0)
    (hX₀ : (X.history 0).2 = 0) (hY₀ : (Y.history 0).2 = 0) (κ b τ : ℝ) :
    X.ordinaryWickMarkMassAtArity Y F j r κ b τ (fun _ => True) =
      X.ordinaryWickMarkMassAtArity Y F j r κ b τ
        (fun ts => ∃ u ∈ ts, u ∈ (Set.univ : Set (Option ℕ))) := by
  unfold ordinaryWickMarkMassAtArity
  dsimp only
  apply congrArg (fun A => Item5OrdinaryRow.mass A κ b (infraredScale D.shell j)
    (infraredScale D.shell (j + 1)))
  funext v
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hS := (Finset.mem_filter.mp hi).2
  have ha : 0 < i.1.siblings := by omega
  refine cutoffMass_eq_universalTag_of_endpoint ?_ D τ
  exact i.2.ordinaryBranch_hasEndpoint hj ha
    (fun u => X.history u.val) (fun u => Y.history u.val) (X.source j) (Y.source j)
    i.1.datum.mask _ _ _ _ X Y hX₀ hY₀ F

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
