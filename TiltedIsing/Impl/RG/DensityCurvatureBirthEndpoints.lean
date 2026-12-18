-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCurvatureUnarySupport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceRequest
import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroCentered
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimGeometry
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Item5AddressFamily

private theorem branchingSingleton_hasOrdinaryEndpoint
    {D : KernelChart} {j r q n : ℕ} (hr : 0 < r)
    {e : CoefficientRgEdge} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredUnmarkedAddress a [e]) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (hOrd : ∀ s, s.word = [] → (earlier s).HasOrdinaryEndpoint F)
    (hz : ∀ h : j = 0, KernelChart.z (h ▸ H : Hist 0) = 0)
    (hc : ∀ i, j = 0 → addr.2.2.2 i (Finset.mem_univ i) = .regular) :
    (addr.addressChildren (D := D) H Γ mask g l x earlier).HasOrdinaryEndpoint F := by
  classical
  let i : Fin (r + 1) := if addr.1 0 = 0 then ⟨1, by omega⟩ else 0
  have hi : addr.1 0 ≠ i := by
    by_cases h : addr.1 0 = 0
    · simp [i, h, Fin.ext_iff]
    · simp [i, h]
  have hWord : subword [e] addr.1 i = [] := by simp [subword, List.ofFn_succ, hi]
  have hSlot : (addr.childSlot l x i).word = [] := hWord
  let site := if j ≠ 0 ∧ subword [e] addr.1 i = [] then some j else none
  have h : (Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0)
      site (addr.childRequests (D := D) H Γ mask l x i)).HasOrdinaryEndpoint F := by
    apply item5_addressList_hasEndpoint_of_requests
    intro request hRequest
    simp only [Item5CenteredUnmarkedAddress.childRequests, List.mem_cons, List.not_mem_nil,
      or_false] at hRequest
    rcases hRequest with rfl | rfl
    · by_cases hj : j = 0
      · subst j
        simp only [site, ne_eq, not_true_eq_false, false_and, ite_false,
          Item5ChildRequest.addressFamily, hSlot, hc i rfl, item5_localChild_ordinary_zero D H (hz rfl)]
        intro _ _ h
        exact (h rfl).elim
      · rw [show site = some j by simp [site, hWord, hj]]
        exact hasOrdinaryEndpoint_atOrdinaryEndpoint _ F _
    · cases site <;> exact (hOrd _ hSlot).scale _
  change ((Item5AddressFamily.scale _ (.product _)).withWickLinks _).HasOrdinaryEndpoint F
  exact (hasOrdinaryEndpoint_product_of_child _ F i h).scale _

private theorem unarySingleton_hasOrdinaryEndpoint
    {D : KernelChart} {j : ℕ} {e : CoefficientRgEdge}
    (d : JetKernelOneStepCanonicalSelfIndex)
    (addr : Item5CenteredUnmarkedAddress d.datum.family [e]) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (hc : addr.2.2.2 0 (Finset.mem_univ 0) = .regular)
    (hEarlier : ∀ s, s.word = [e] → s.degree ≠ 2 → (earlier s).HasOrdinaryEndpoint F) :
    (addr.addressChildren (D := D) H Γ d.datum.mask g l x earlier).HasOrdinaryEndpoint F := by
  classical
  let s := addr.childSlot l x 0
  have hw : s.word = [e] := by
    change subword [e] addr.1 0 = [e]
    simp [subword, List.ofFn_succ, show addr.1 0 = 0 from Fin.ext (by have h := (addr.1 0).isLt; omega)]
  have hn : s.degree ≠ 2 := by
    have htot := d.datum.total_degree
    simp only [Fin.sum_univ_one] at htot
    change d.1 + 2 = d.datum.pairs + d.datum.pairs + d.datum.external at htot
    have hs : s.degree = d.1 + 2 := d.datum.length 0
    have hq : 0 < d.datum.pairs := d.pairs_pos
    have hret : 2 ≤ d.datum.external := d.datum.nonconstant
    omega
  have h : (Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0)
      none (addr.childRequests (D := D) H Γ d.datum.mask l x 0)).HasOrdinaryEndpoint F := by
    apply item5_addressList_hasEndpoint_of_requests
    intro request hr
    simp only [Item5CenteredUnmarkedAddress.childRequests, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · have hL := Item5CenteredAddress.localPrepared_eq_zero_at_contracted_degree (D := D) H Γ s.word
        (by rw [hw]; simp) hn s.legs s.positions
      let z := jetKernelOneStepOccurrences addr.2.2.1 l x
      have hpart := @Item5CenteredState.childPart_local_regular D j 0 d.datum.pairs d.datum.external
        H Γ s.word (by rw [hw]; simp) d.datum.family d.datum.mask 0 z
      have hzero : (Item5CenteredState.localState D).childPart H Γ s.word
          (addr.2.2.2 0 (Finset.mem_univ 0)) d.datum.family d.datum.mask 0 z (.inr ()) = 0 := by
        rw [hc]
        refine hpart.trans ?_
        change (if d.datum.mask 0 s.legs then
          (Item5CenteredState.localState D).prepared H Γ s.word s.degree s.legs s.positions else 0) = 0
        rw [hL, ite_self]
      intro _ _ h
      exact (h hzero).elim
    · exact (hEarlier s hw hn).scale _
  change ((Item5AddressFamily.scale _ (.product _)).withWickLinks _).HasOrdinaryEndpoint F
  have hp : (if j ≠ 0 ∧ subword [e] addr.1 0 = [] then some j else none) = none := by
    have hw' : subword [e] addr.1 0 = [e] := hw
    simp [hw']
  refine (hasOrdinaryEndpoint_product_of_child _ F 0 ?_).scale _
  rw [hp]
  exact h

private theorem Item5PrimitivePrefix.addressFieldRows_singleton_hasOrdinaryEndpoint
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0) (j : ℕ)
    (e : CoefficientRgEdge) (s : Item5RemainderSlot) (hs : s.word = [e])
    (F : Item5Cutoff)
    (hEarlier : ∀ u, u.word = [e] → u.degree ≠ 2 → (B.addressRemainder j u).HasOrdinaryEndpoint F) :
    (B.addressFieldRows j s (B.addressRemainder j)).HasOrdinaryEndpoint F := by
  classical
  rcases s with ⟨word, n, l, x⟩
  change word = [e] at hs
  subst word
  rw [addressFieldRows]
  apply HasOrdinaryEndpoint.bind
  intro π _
  apply HasOrdinaryEndpoint.scale
  simp only [Item5RemainderSlot.exteriorProbe]
  apply HasOrdinaryEndpoint.bind
  rintro ⟨d, addr⟩ hi
  have hW := (Finset.mem_sigma.mp hi).2
  have hC := (Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hW).2).2).2
  have hMem i := Finset.mem_pi.mp hC i (Finset.mem_univ i)
  rcases d with ⟨d, hd⟩ | ⟨r, ⟨d, hd⟩⟩
  · apply unarySingleton_hasOrdinaryEndpoint d addr _ _ _ _ _ _ F _ hEarlier
    have hw : subword [e] addr.1 0 = [e] := by
      have hval : (addr.1 0).val < 1 := (addr.1 0).isLt
      have hzero : addr.1 0 = 0 := Fin.ext (by change (addr.1 0).val = 0; omega)
      simp [subword, List.ofFn_succ, hzero]
    have hMem₀ := hMem 0
    change _ ∈ Item5CenteredState.selection D j (subword [e] addr.1 0) at hMem₀
    rw [Item5CenteredState.selection, hw, ite_eq_right (by simp)] at hMem₀
    exact Finset.mem_singleton.mp hMem₀
  · apply branchingSingleton_hasOrdinaryEndpoint (r := r + 1) (by omega) addr _ _ _ _ _ _ _ F
    · exact fun u hu => B.addressRemainder_ordinary_hasEndpoint hz j u hu F
    · intro hj
      subst j
      exact hz
    · intro i hj
      subst j
      exact Finset.mem_singleton.mp (by simpa [Item5CenteredState.selection] using hMem i)

private theorem Item5PrimitivePrefix.addressField_scaled_singleton_hasOrdinaryEndpoint
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0) (j : ℕ)
    (e : CoefficientRgEdge) (s : Item5RemainderSlot) (hs : s.word = [e]) (c : ℂ)
    (F : Item5Cutoff)
    (hEarlier : ∀ u, u.word = [e] → u.degree ≠ 2 → (B.addressRemainder j u).HasOrdinaryEndpoint F)
    (hCarry : ((B.addressRemainder j s).scale c).HasOrdinaryEndpoint F)
    (hLocal : c * (Item5CenteredState.localState D).prepared (fun i : Fin (j + 1) => B.history i.val)
      (B.source j) s.word s.degree s.legs s.positions = 0) :
    ((B.addressField j s (B.addressRemainder j)).scale c).HasOrdinaryEndpoint F := by
  classical
  rcases s with ⟨word, n, l, x⟩
  change word = [e] at hs
  subst word
  let s : Item5RemainderSlot := ⟨[e], n, l, x⟩
  intro ⟨b, v⟩ hv hn
  obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hv
  cases b with
  | true =>
    exact ((B.addressFieldRows_singleton_hasOrdinaryEndpoint hz j e s rfl F hEarlier).scale c) v hv hn
  | false =>
    rcases v with ⟨_ | _, v⟩
    · obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hv
      apply hCarry v hv
      intro h
      apply hn
      change c * (((1 + KernelChart.z (fun i : Fin (j + 1) => B.history i.val))⁻¹ ^
        (s.degree / 2)) * (B.addressRemainder j s).coefficient v) = 0
      change c * (B.addressRemainder j s).coefficient v = 0 at h
      rw [mul_left_comm, h, mul_zero]
    · exact (hn hLocal).elim

/-- Every nonzero coefficient of the prescribed singleton unit after
its first trim has an ordinary endpoint. The direct insertion is killed
at each trim probe, and the untrimmed unary row needs at least four input fields. -/
theorem Item5PrimitivePrefix.withUnitSource_addressRemainder_hasOrdinaryEndpoint
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) (F : Item5Cutoff) :
    ∀ j, 0 < j → ∀ s, s.word = [e] →
      ((B.withUnitSource k e v w).addressRemainder j s).HasOrdinaryEndpoint F := by
  classical
  let U := B.withUnitSource k e v w
  let γ (f : CoefficientRgEdge) (a b : Fin 2) : ℂ :=
    if f = e ∧ a = v ∧ b = w then 1 else 0
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro s hs
    rcases s with ⟨word, n, l, x⟩
    change word = [e] at hs
    subst word
    change (U.addressRemainder 1 ⟨[e], n, l, x⟩).HasOrdinaryEndpoint F
    rw [addressRemainder]
    apply HasOrdinaryEndpoint.bind
    intro i hi
    let p := Item5SourceTrimAddress.probe D 1 (e, []) n l x i
    have hw : p.slot.word = [e] :=
      Item5SourceTrimAddress.probe_word_of_mem D 1 (e, []) n l x i _ hi
    change ((U.addressField 0 p.slot (U.addressRemainder 0)).scale p.weight).HasOrdinaryEndpoint F
    apply U.addressField_scaled_singleton_hasOrdinaryEndpoint hz 0 e p.slot hw p.weight F
    · rintro ⟨u, m, a, y⟩ hu hm
      change u = [e] at hu
      subst u
      rw [addressRemainder, ite_eq_right (List.cons_ne_nil _ _)]
      intro _ _ h
      apply (h _).elim
      change U.initial (e, []) m a y = 0
      by_cases hk : k = 0 <;> simp [U, withUnitSource, hk, sourceLocal, liftBilinear, sourceRGRawSector, show m ≠ 2 from hm]
    · have hread : p.weight * p.slot.read ⟨U.ordinary, U.initial⟩ = 0 := by
        have hRead (q : Item5RemainderSlot) (hq : q.word = [e]) :
            q.read ⟨U.ordinary, U.initial⟩ =
              if k = 0 then sourceLocal e (γ e) q.degree q.legs q.positions else 0 := by
          rcases q with ⟨word, m, a, y⟩
          change word = [e] at hq
          subst word
          change U.initial (e, []) m a y = _
          by_cases hk : k = 0 <;> simp [U, withUnitSource, hk, γ]
        rw [hRead _ hw]
        by_cases hk : k = 0
        · rw [ite_eq_left hk]
          exact Item5SourceTrimAddress.probe_eval_singletonLocal_eq_zero D 1 e (γ e) n l x _ i hi
        · rw [ite_eq_right hk, mul_zero]
      rw [addressRemainder, ite_eq_right (by rw [hw]; simp)]
      intro _ _ h
      exact (h hread).elim
    · rw [hw, Item5CenteredState.prepared_singleton_localState, ite_eq_left rfl]
      exact mul_zero _
  | succ j hj ih =>
    intro s hs
    rcases s with ⟨word, n, l, x⟩
    change word = [e] at hs
    subst word
    change (U.addressRemainder (j + 1) ⟨[e], n, l, x⟩).HasOrdinaryEndpoint F
    rw [addressRemainder]
    apply HasOrdinaryEndpoint.bind
    intro i hi
    let p := Item5SourceTrimAddress.probe D (j + 1) (e, []) n l x i
    have hw : p.slot.word = [e] :=
      Item5SourceTrimAddress.probe_word_of_mem D (j + 1) (e, []) n l x i _ hi
    change ((U.addressField j p.slot (U.addressRemainder j)).scale p.weight).HasOrdinaryEndpoint F
    apply U.addressField_scaled_singleton_hasOrdinaryEndpoint hz j e p.slot hw p.weight F
    · exact fun u hu _ => ih u hu
    · exact (ih _ hw).scale _
    · rw [hw, Item5CenteredState.prepared_singleton_localState, ite_eq_right (by omega : j ≠ 0)]
      exact Item5SourceTrimAddress.probe_eval_singletonLocal_eq_zero D (j + 1) e
        (U.source j e) n l x _ i hi

end TiltedIsing.Impl.RG.Packet3
