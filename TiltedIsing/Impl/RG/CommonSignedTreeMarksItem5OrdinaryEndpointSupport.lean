-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchWindow

import Mathlib.Tactic

/-! # Ordinary endpoint support on the actual finite cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5AddressFamily

/-- Each nonzero selected coefficient has an untouched ordinary endpoint. -/
@[expose] def HasOrdinaryEndpoint (A : Item5AddressFamily) (F : Item5Cutoff) : Prop :=
  ∀ i ∈ A.select F, A.coefficient i ≠ 0 → ∃ u ∈ A.ordinaryEndpoints i, u ∈ (Set.univ : Set (Option ℕ))

theorem HasOrdinaryEndpoint.scale {A : Item5AddressFamily} {F : Item5Cutoff}
    (h : A.HasOrdinaryEndpoint F) (z : ℂ) : (A.scale z).HasOrdinaryEndpoint F := by
  intro i hi hz
  exact h i hi (fun hzero => hz (show z * A.coefficient i = 0 by rw [hzero, mul_zero]))

private theorem HasOrdinaryEndpoint.bind {I : Type} (W : Item5Cutoff → Finset I)
    (A : I → Item5AddressFamily) (F : Item5Cutoff)
    (h : ∀ i ∈ W F, (A i).HasOrdinaryEndpoint F) :
    (bind W A).HasOrdinaryEndpoint F := by
  intro ⟨i, x⟩ hx hx₀
  obtain ⟨hi, hx⟩ := Finset.mem_sigma.mp hx
  exact h i hi x hx hx₀

theorem hasOrdinaryEndpoint_atOrdinaryEndpoint (A : Item5AddressFamily)
    (F : Item5Cutoff) (s : Option ℕ) : (A.atOrdinaryEndpoint s).HasOrdinaryEndpoint F :=
  fun _ _ _ => ⟨s, List.mem_cons_self, Set.mem_univ _⟩

theorem hasOrdinaryEndpoint_product_of_child {I : Type} [Fintype I]
    (A : I → Item5AddressFamily) (F : Item5Cutoff) (k : I)
    (h : (A k).HasOrdinaryEndpoint F) : (product A).HasOrdinaryEndpoint F := by
  intro i hi hzero
  have hk : (A k).coefficient (i k) ≠ 0 := by
    intro hz
    exact hzero (Finset.prod_eq_zero (Finset.mem_univ k) hz)
  obtain ⟨u, hu, ht⟩ := h (i k) ((Fintype.mem_piFinset.mp hi) k) hk
  refine ⟨u, ?_, ht⟩
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, by simp, rfl⟩, hu⟩

/-- Universal endpoint restriction agrees with the unrestricted mass
when each nonzero cutoff address contains an untouched ordinary endpoint. -/
theorem cutoffMass_eq_universalTag_of_endpoint {A : Item5AddressFamily} {F : Item5Cutoff}
    (h : A.HasOrdinaryEndpoint F) (D : KernelChart) (τ : ℝ) :
    A.cutoffMass F (allSegmentsWeight D τ (fun _ => True)) =
      A.cutoffMass F (allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ (Set.univ : Set (Option ℕ)))) := by
  unfold cutoffMass
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : A.coefficient i = 0
  · simp only [hz, enorm_zero, zero_mul]
  · simp only [allSegmentsWeight, h i hi hz, ite_true]

end Item5AddressFamily

open Item5AddressFamily

private theorem item5_prepared_local_ordinary_zero (D : KernelChart) (H : Hist 0)
    (hz : KernelChart.z H = 0) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (Item5CenteredState.localState D).prepared H Γ [] n l x = 0 := by
  change (D.input H (JetKernel.zero D.p)).value n l x = 0
  have hk : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    cases hD : D.loc <;>
      simp [KernelChart.kin, KernelChart.embed, hD, JetKernel.localize, JetKernel.add,
        JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, JetKernel.smul,
        JetKernel.zero]
  simp [KernelChart.input, hz, hk, JetKernel.add, JetKernel.normalize, JetKernel.zero]

private theorem item5_localChild_ordinary_zero (D : KernelChart) (H : Hist 0)
    (hz : KernelChart.z H = 0) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) :
    (Item5CenteredState.localState D).childPart H Γ [] .regular a mask i z (.inr ()) = 0 := by
  simp only [Item5CenteredState.childPart, Item5CenteredState.component, ne_eq, not_true_eq_false,
    and_false, false_and, ite_false, item5CenteredChild, item5_prepared_local_ordinary_zero D H hz, ite_self]

theorem item5_addressList_hasEndpoint_of_requests
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (site : Option ℕ) (requests : List Item5ChildRequest)
    (h : ∀ request ∈ requests, (request.addressFamily old new marked site).HasOrdinaryEndpoint F) :
    (Item5ChildRequest.addressList old new marked site requests).HasOrdinaryEndpoint F := by
  apply HasOrdinaryEndpoint.bind
  intro i _
  exact h _ (List.get_mem _ i)

private theorem item5_ordinary_unmarkedChild_hasEndpoint
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (hEarlier : ∀ s, s.word = [] → (earlier s).HasOrdinaryEndpoint F)
    (hz : ∀ h : j = 0, KernelChart.z (h ▸ H : Hist 0) = 0)
    (hc : j = 0 → addr.2.2.2 i (Finset.mem_univ i) = .regular) :
    let site := if j ≠ 0 ∧ subword [] addr.1 i = [] then some j else none
    (Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0) site
      (addr.childRequests (D := D) H Γ mask l x i)).HasOrdinaryEndpoint F := by
  intro site
  have hword : (addr.childSlot l x i).word = [] := by simp [Item5CenteredUnmarkedAddress.childSlot, subword]
  apply item5_addressList_hasEndpoint_of_requests
  intro request hr
  simp only [Item5CenteredUnmarkedAddress.childRequests, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · by_cases hj : j = 0
    · subst j
      simp only [site, ne_eq, not_true_eq_false, false_and, ite_false,
        Item5ChildRequest.addressFamily, hword, hc rfl, item5_localChild_ordinary_zero D H (hz rfl)]
      intro _ _ h
      exact (h rfl).elim
    · have hs : site = some j := by simp [site, hj, subword]
      rw [hs]
      exact hasOrdinaryEndpoint_atOrdinaryEndpoint _ F _
  · cases site <;> exact (hEarlier _ hword).scale _

private theorem item5_ordinary_unmarkedWick_hasEndpoint
    {D : KernelChart} {j r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredUnmarkedAddress a []) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (hEarlier : ∀ s, s.word = [] → (earlier s).HasOrdinaryEndpoint F)
    (hz : ∀ h : j = 0, KernelChart.z (h ▸ H : Hist 0) = 0)
    (hc : ∀ i, j = 0 → addr.2.2.2 i (Finset.mem_univ i) = .regular) :
    (addr.addressChildren (D := D) H Γ mask g l x earlier).HasOrdinaryEndpoint F := by
  let A i := Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0)
    (if j ≠ 0 ∧ subword [] addr.1 i = [] then some j else none)
    (addr.childRequests (D := D) H Γ mask l x i)
  have h := hasOrdinaryEndpoint_product_of_child A F 0
    (item5_ordinary_unmarkedChild_hasEndpoint addr H Γ mask l x 0 earlier F hEarlier hz (hc 0))
  exact h.scale _

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem addressField_ordinary_hasEndpoint (X : Item5PrimitivePrefix D) (hz : (X.history 0).2 = 0) (j : ℕ)
    (s : Item5RemainderSlot) (hs : s.word = []) (F : Item5Cutoff)
    (earlier : Item5RemainderSlot → Item5AddressFamily)
    (hEarlier : ∀ u, u.word = [] → (earlier u).HasOrdinaryEndpoint F) :
    (X.addressField j s earlier).HasOrdinaryEndpoint F := by
  rcases s with ⟨e, n, l, x⟩
  change e = [] at hs
  subst e
  rw [addressField]
  apply HasOrdinaryEndpoint.bind
  intro k _
  cases k with
  | false =>
    rw [Item5CarryPart.addressFamily]
    apply HasOrdinaryEndpoint.bind
    intro k _
    rcases k with _ | _
    · exact (hEarlier _ rfl).scale _
    · cases j with
      | zero =>
        simp only [ne_eq, not_true_eq_false, and_false, ite_false]
        intro _ _ hz₀
        exact (hz₀ (item5_prepared_local_ordinary_zero D
          (fun i : Fin 1 => X.history i.val) hz (X.source 0) n l x)).elim
      | succ j =>
        exact hasOrdinaryEndpoint_atOrdinaryEndpoint _ F _
  | true =>
    rw [addressFieldRows]
    apply HasOrdinaryEndpoint.bind
    intro π _
    apply HasOrdinaryEndpoint.scale
    apply HasOrdinaryEndpoint.bind
    cases n <;> intro i hi <;>
      apply item5_ordinary_unmarkedWick_hasEndpoint _ _ _ _ _ _ _ _ F hEarlier
    all_goals
      first
      | intro hj
        subst j
        exact hz
      | intro k hj
        subst j
        have hw := (Finset.mem_sigma.mp hi).2
        have hC := (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hw).2).2).2
        exact Finset.mem_singleton.mp (by
          simpa only [Item5CenteredState.selection, ne_eq, not_true_eq_false, false_and, and_false,
            ite_false] using Finset.mem_pi.mp hC k (Finset.mem_univ k))

/-- A nonzero unchanged ordinary remainder retains an ordinary
endpoint at its original shell on the same common cutoff. -/
theorem addressRemainder_ordinary_hasEndpoint (X : Item5PrimitivePrefix D)
    (hz : (X.history 0).2 = 0)
    (j : ℕ) (s : Item5RemainderSlot) (hs : s.word = []) (F : Item5Cutoff) :
    (X.addressRemainder j s).HasOrdinaryEndpoint F := by
  induction j generalizing s with
  | zero =>
    rw [addressRemainder, ite_eq_left hs]
    exact hasOrdinaryEndpoint_atOrdinaryEndpoint _ F _
  | succ j ih =>
    rw [addressRemainder]
    apply HasOrdinaryEndpoint.bind
    intro i _
    apply HasOrdinaryEndpoint.scale
    apply X.addressField_ordinary_hasEndpoint hz _ _ _ F _ (fun u hu => ih u hu)
    rcases s with ⟨e, n, l, x⟩
    change e = [] at hs
    subst e
    rcases i with _ | _ <;> rfl

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
