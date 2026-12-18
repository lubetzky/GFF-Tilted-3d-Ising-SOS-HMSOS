-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily

/-- A positive-shell covariance mark on a branching singleton has an
untouched ordinary child. On the actual cutoff addresses this child
either carries a current-shell endpoint or inherits an earlier one. -/
theorem Item5CenteredAddress.hasOrdinaryEndpoint_of_singleton_covariance
    {D : KernelChart} {j r q n : ℕ} (hj : j ≠ 0) (hr : 0 < r)
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {e : CoefficientRgEdge} (addr : Item5CenteredAddress a [e])
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (q - addr.2.1.1.val.toList.length) × Fin (q - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k)
    (old marked : Item5RemainderSlot → Item5AddressFamily)
    (Y : Item5PrimitivePrefix D) (hz : (Y.history 0).2 = 0) (F : Item5Cutoff) :
    (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x
      old (Y.addressRemainder j) marked).HasOrdinaryEndpoint F := by
  classical
  let i : Fin (r + 1) := if addr.1 0 = 0 then ⟨1, by omega⟩ else 0
  have hi : addr.1 0 ≠ i := by
    by_cases h : addr.1 0 = 0
    · simp [i, h, Fin.ext_iff]
    · simp [i, h]
  have hWord : subword [e] addr.1 i = [] := by
    simp [subword, List.ofFn_succ, hi]
  have hSlot : (addr.childSlot l x i).word = [] := hWord
  have hLinks (links : List Item5WickLink) (A : Item5AddressFamily) :
      (A.withWickLinks links).HasOrdinaryEndpoint F ↔ A.HasOrdinaryEndpoint F := Iff.rfl
  simp only [Item5CenteredAddress.addressChildren, hLinks]
  apply HasOrdinaryEndpoint.scale
  apply hasOrdinaryEndpoint_product_of_child _ _ i
  simp only [hk, hWord, hj, ne_eq, not_false_eq_true, and_self, ite_true]
  apply item5_addressList_hasEndpoint_of_requests
  intro request hRequest
  simp only [Item5CenteredAddress.childRequests, hk, List.mem_cons, List.not_mem_nil,
    or_false] at hRequest
  rcases hRequest with rfl | rfl
  · exact hasOrdinaryEndpoint_atOrdinaryEndpoint _ F _
  · exact (Y.addressRemainder_ordinary_hasEndpoint hz j _ hSlot F).scale _

/-- A supported address family has zero signed sum on the complement of
the universal ordinary-endpoint selection, on every common cutoff. -/
theorem Item5AddressFamily.sum_untagged_eq_zero_of_hasOrdinaryEndpoint
    {A : Item5AddressFamily} {F : Item5Cutoff} (h : A.HasOrdinaryEndpoint F) :
    open Classical in
    (∑ i ∈ (A.select F).filter (fun i => ¬∃ u, u ∈ A.ordinaryEndpoints i), A.coefficient i) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hsel, hnot⟩ := Finset.mem_filter.mp hi
  by_contra hz
  obtain ⟨u, hu, _⟩ := h i hsel hz
  exact hnot ⟨u, hu⟩

end TiltedIsing.Impl.RG.Packet3
