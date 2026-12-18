-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildSum

import TiltedIsing.Impl.RG.RouteBRecurrenceFreshOrdinaryInput
import TiltedIsing.Impl.RG.RouteBRecurrenceFreshAllocatedInput
import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildArity
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedArity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import Mathlib.Tactic

/-! # The finite-cutoff fresh child branch in the two-cap recurrence -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The child-marked branch at the current switch uses the unmarked
full-word cap and the strict subword caps. The bound retains a single
chronological gain and every estimate is on the original cutoff. -/
theorem packet9_freshChildBranch_le_of_subwordCaps
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J l j : ℕ) (hj : j + 1 = J + l)
    (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hB₀ : 0 ≤ B₀) (ha₀ : 0 ≤ a₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (side : ℕ → ℝ) (K L₀ L₁ C N COrd : ℝ)
    (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hC : 0 ≤ C) (hCOrd : 0 ≤ COrd)
    (hside : ∀ q, 0 ≤ side q)
    (hLower : ∀ q < rest.length + 1, side q + L₀ ≤ K ∧ 18 * a₀ * side q + L₁ ≤ K)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N) :
    let d := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive d
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d + 1)
    let s := infraredScale D.shell d
    let t := s / 2
    let H (V : Item5PrimitivePrefix D) : Hist d := fun a => V.history a.val
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
    let w q t := packet9RouteBSubwordWeight D.shell θ J q t * decay (1 / 4) ^ l
    let capAt q := ENNReal.ofReal (w q (some 0) * side q)
    let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
    let n := rest.length + 2
    let m := n - 1
    let lam := c₁' / cΓ'
    let W := X.sourceWickAddresses Y d false
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y d false m) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    (∀ V, (V = X ∨ V = Y) → ∀ e v w, ‖V.source d e v w‖ ≤ C) →
    D.item5ShellControl d (X.paired d) κWide c₁' cΓ' M →
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 →
    (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b)) ≤ 1 →
    δo ≤ 1 → lam * δo ≤ 1 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    (Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * a₀ * N ≤ L₁ * decay (1 / 4) ^ l →
    ((Item5CenteredState.selection D d []).card : ℝ) *
      ((2 * (6 * b ^ 2 + 5 * b ^ 4) +
        2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) + 18 * (B₀ * δ)) * a₀) ≤ COrd →
    (∀ q (slots : Fin (q + 1) ↪o Fin n) p,
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ d (some p) ≤ capAt q) →
    ENNReal.ofReal (t ^ (2 - (n : ℝ))) *
      (∑' (v : InheritedGroupedColumn X Y d m pivot) (u : Pt),
        packet9InheritedColumnMassAt X Y d pivot A R v u) ≤
      (ENNReal.ofReal (w m none * (18 * a₀ * side m)) * ENNReal.ofReal (lam * δo / 2) +
        capAt m * ENNReal.ofReal (COrd * g) * ENNReal.ofReal (lam / 2)) +
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n) *
        (ENNReal.ofReal (w m none * K ^ n * max 1 COrd) *
          (ENNReal.ofReal ((max 1 lam) ^ (n + 1)) *
            ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r))) := by
  intro d X Y s t H ζ ξ δo w capAt g n m lam W R hsource hg hlo hmax hξlo hξmax hreserve hδo hlam hLocal hBirthLocal hOrdC hIn
  let Z r (k i : Fin (r + 2)) := if i < k then Y else X
  let U r (k i : Fin (r + 2)) := if i = k then packet9FreshSelectedCover X Y d F τ
    else packet9SourcedCutoffInput (D := D) (H (Z r k i)) ((Z r k i).source d) F τ (fun _ => True)
      ((Z r k i).addressRemainder d)
  let L r (k i : Fin (r + 2)) c := if i = k then
    emptyBirthSelectedLabelMass X (H X) (H Y) F κ τ b (M * s) (fun _ => True) c
    else emptyChildLabelMass (Z r k i) (Z r k i) j F κ τ b (M * s) (fun _ => True) k i c
  let T r (owner : Fin n → Fin (r + 2)) k i :=
    packet9TestedPositiveCoverMass (U r k i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
  let E r (k i : Fin (r + 2)) := ∑ c ∈ Item5CenteredState.selection D d [], ∑' n, ∑ l, L r k i c n l
  let budget r (owner : Fin n → Fin (r + 2)) k i c :=
    if i ∈ Set.range owner then if c = .regular then T r owner k i else 0
    else if c ∈ Item5CenteredState.selection D d [] then ∑' n, ∑ l, L r k i c n l else 0
  let B r (owner : Fin n → Fin (r + 2)) k := ∏ i, if i ∈ Set.range owner then T r owner k i else E r k i
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hθ' : θ ≤ 1 := by linarith only [hθ₂]
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hδo₀ : 0 ≤ δo :=
    mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ
  have hg₀ : 0 ≤ g := by unfold g; positivity
  let a := a₀ * decay (1 / 32) ^ d
  have ha : 0 ≤ a := mul_nonneg ha₀ (pow_nonneg (decay_pos _).le _)
  have htime : decay (1 / 32) ^ d ≤ g := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (J : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show J ≤ j + 1 by omega)
    linarith only [hd]
  have haG : a ≤ a₀ * g := mul_le_mul_of_nonneg_left htime ha₀
  have hw q t : 0 ≤ w q t := by
    have hsJ : 0 < infraredScale D.shell J := div_pos D.shell.dStar.property (by positivity)
    unfold w packet9RouteBSubwordWeight
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hsJ.le _) ?_) (pow_nonneg (decay_pos _).le _)
    split <;> positivity
  have hwg q : w q none = g * w q (some 0) := by
    unfold w packet9RouteBSubwordWeight g
    simp only [Option.isNone_none, Option.isNone_some, ite_true, ite_false, Bool.false_eq_true, mul_one]
    ring
  have hCsum r (owner : Fin n → Fin (r + 2)) k i :
      (∑ c ∈ Item5InputComponent.all, budget r owner k i c) =
        if i ∈ Set.range owner then T r owner k i else E r k i := by
    by_cases hi : i ∈ Set.range owner
    · simp only [budget, hi, ite_true]
      rw [Finset.sum_eq_single .regular]
      · simp
      · intro c _ hc
        simp [hc]
      · simp [Item5InputComponent.all]
    · simp only [budget, hi, ite_false, E, ← Finset.sum_filter]
      congr 1
      ext c
      cases c <;> simp [Item5InputComponent.all]
  have hOrd r (k i : Fin (r + 2)) :
      E r k i ≤ if i = k then ENNReal.ofReal (COrd * g) else ENNReal.ofReal δo := by
    have he := packet9_freshOrdinaryInputs_le_of_commonPredecessors k i hCommon P Q j F
      hδ hδε hb hM ha₀ hB₀ hP hQ hD
    dsimp only at he
    by_cases hi : i = k
    · simp only [hi, ite_true] at he ⊢
      simp only [E, L, ite_true]
      refine he.2.trans (ENNReal.ofReal_le_ofReal ?_)
      let F₀ := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
        2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) + 18 * (B₀ * δ)
      have hF : 0 ≤ F₀ := by unfold F₀; positivity
      change ((Item5CenteredState.selection D d []).card : ℝ) * (F₀ * a) ≤ COrd * g
      calc
        _ ≤ ((Item5CenteredState.selection D d []).card : ℝ) * (F₀ * (a₀ * g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haG hF) (by positivity)
        _ = (((Item5CenteredState.selection D d []).card : ℝ) * (F₀ * a₀)) * g := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hOrdC hg₀
    · simpa only [hi, ite_false, E, L] using (ite_eq_right hi ▸ he).2
  have hS r (owner : Fin n → Fin (r + 2)) k i (hi : i ∈ Set.range owner) :
      let q := (item5AllocationSlots owner i).length - 1
      T r owner k i ≤ if i = k then ENNReal.ofReal (w q none * (18 * a₀ * side q + if q = 0 then L₁ else 0))
        else ENNReal.ofReal (w q (some 0) * (side q + if q = 0 then L₀ else 0)) := by
    intro q
    have hzSrc : ‖1 + KernelChart.z (H (Z r k i))‖ ≤ 2 := by
      unfold Z
      split
      · exact hξmax.trans (by norm_num)
      · exact hmax.trans (by norm_num)
    have hΓSrc : ∀ e v w, ‖(Z r k i).source d e v w‖ ≤ C := by
      apply hsource
      unfold Z
      split <;> simp
    have ht := packet9_freshAllocatedSource_le_of_subwordCaps P Q j F A owner k i hi hκ hb₀ hC hD hA capAt hIn
      hΓSrc hzSrc
    change T r owner k i ≤ _ at ht
    by_cases hik : i = k
    · rw [ite_eq_left hik] at ht ⊢
      have hratio : ENNReal.ofReal (18 * a) * capAt q ≤ ENNReal.ofReal (w q none * (18 * a₀ * side q)) := by
        unfold capAt
        rw [← ENNReal.ofReal_mul (by positivity [ha])]
        apply ENNReal.ofReal_le_ofReal
        rw [hwg]
        calc
          _ ≤ (18 * (a₀ * g)) * (w q (some 0) * side q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haG (by norm_num))
              (mul_nonneg (hw q _) (hside q))
          _ = _ := by ring
      have hloc : (if q = 0 then ENNReal.ofReal
          ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * a * N) else 0) ≤
            ENNReal.ofReal (w q none * (if q = 0 then L₁ else 0)) := by
        by_cases hq : q = 0
        · simp only [hq, ite_true]
          apply ENNReal.ofReal_le_ofReal
          have hw0 : w 0 none = g * decay (1 / 4) ^ l := by
            simp [w, packet9RouteBSubwordWeight, g]
          rw [hw0]
          calc
            _ ≤ (Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * (a₀ * g) * N := by
              have hN : 0 ≤ N := (tsum_nonneg fun e => norm_nonneg (A 0 e)).trans (hA 0).2
              gcongr
            _ = ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * a₀ * N) * g := by ring
            _ ≤ _ := by
              rw [show g * decay (1 / 4) ^ l * L₁ = L₁ * decay (1 / 4) ^ l * g by ring]
              exact mul_le_mul_of_nonneg_right hBirthLocal hg₀
        · simp only [hq, ite_false, mul_zero, ENNReal.ofReal_zero, le_refl]
      refine ht.trans ((add_le_add hloc hratio).trans ?_)
      rw [← ENNReal.ofReal_add (by split <;> positivity [hw q none]) (by positivity [hw q none, hside q]),
        add_comm, ← mul_add]
    · rw [ite_eq_right hik] at ht ⊢
      have hloc : (if q = 0 then ENNReal.ofReal
          (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) else 0) ≤
            ENNReal.ofReal (w q (some 0) * (if q = 0 then L₀ else 0)) := by
        by_cases hq : q = 0
        · simp only [hq, ite_true]
          apply ENNReal.ofReal_le_ofReal
          simpa [w, packet9RouteBSubwordWeight, mul_comm L₀] using hLocal
        · simp only [hq, ite_false, mul_zero, ENNReal.ofReal_zero, le_refl]
      refine ht.trans ((add_le_add le_rfl hloc).trans ?_)
      unfold capAt
      rw [← ENNReal.ofReal_add (mul_nonneg (hw q _) (hside q))
        (by split <;> positivity [hw q (some 0)]), ← mul_add]
  have hFin r (owner : Fin n → Fin (r + 2)) k i c : budget r owner k i c < ⊤ := by
    have hc : c ∈ Item5InputComponent.all := by cases c <;> simp [Item5InputComponent.all]
    refine (Finset.single_le_sum (fun _ _ => zero_le) hc :
      budget r owner k i c ≤ ∑ c ∈ _, budget r owner k i c).trans_lt ?_
    rw [hCsum]
    split
    · exact (hS r owner k i ‹_›).trans_lt (by split <;> exact ENNReal.ofReal_lt_top)
    · exact (hOrd r k i).trans_lt (by split <;> exact ENNReal.ofReal_lt_top)
  have hFinSel : Item5OrdinaryRow.mass (emptyBirthPredecessorRows X d F τ (fun _ => True)) κ b s s < ⊤ := by
    have h := packet9_freshOrdinaryInputs_le_of_commonPredecessors (0 : Fin 1) 0 hCommon P Q j F
      hδ hδε hb hM ha₀ hB₀ hP hQ hD
    dsimp only at h
    rw [ite_eq_left rfl] at h
    exact h.1
  have hFinSib r (k i : Fin (r + 2)) (hi : i ≠ k) :
      Item5OrdinaryRow.mass ((Z r k i).inheritedOrdinaryRegularRows (Z r k i) d F τ (fun _ => True) k i) κ b s s < ⊤ := by
    have h := packet9_freshOrdinaryInputs_le_of_commonPredecessors k i hCommon P Q j F
      hδ hδε hb hM ha₀ hB₀ hP hQ hD
    dsimp only at h
    rw [ite_eq_right hi] at h
    exact h.1
  have hGroup := packet9_testedFreshChildBranch_le_of_coverBounds P.toPrimitive Q.toPrimitive j pivot
    first (second :: rest) (rfl : (second :: rest).length = rest.length + 1) F A (zero_lt_one.trans_le hb) hκ hτ
    hRate hWide hθ hθ' h₁ hΓ hM hg budget hFin
    hlo hmax hξlo hξmax hreserve
    (fun r owner k i c hi hc => by
      change (∑' n, ∑ l, L r k i c n l) ≤ budget r owner k i c
      have hc' : c ∈ Item5CenteredState.selection D d [] := hc
      simp only [budget, ite_eq_right hi, ite_eq_left hc', le_refl])
    (fun r owner k i hi => by
      change T r owner k i ≤ budget r owner k i .regular
      simp only [budget, ite_eq_left hi, ite_true, le_refl])
    hFinSel hFinSib
  have hp r (owner : Fin n → Fin (r + 2)) k :=
    packet9_freshChildProduct_bounds D.shell J l owner k hθ₂
      (fun i => if i ∈ Set.range owner then T r owner k i else E r k i)
      δo K COrd (18 * a₀ * side m) (side m) hK hCOrd
      (fun i hik hi => by simpa only [hi, ite_false, hik] using hOrd r k i)
      (fun hk => by simpa only [hk, ite_false, ite_eq_left rfl, ite_true] using hOrd r k k)
      (fun i hik hi hq => by
        let q := (item5AllocationSlots owner i).length - 1
        have hh := hS r owner k i hi
        dsimp only at hh
        simp only [ite_eq_left hi]
        refine (ite_eq_right hik ▸ hh).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hw q _)))
        have hp : (if q = 0 then L₀ else 0) ≤ L₀ := by split <;> simp [hL₀]
        exact (add_le_add le_rfl hp).trans (hLower q hq).1)
      (fun hk hq => by
        let q := (item5AllocationSlots owner k).length - 1
        have hh := hS r owner k k hk
        dsimp only at hh
        simp only [hk, ite_true]
        refine (ite_eq_left rfl ▸ hh).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hw q _)))
        have hp : (if q = 0 then L₁ else 0) ≤ L₁ := by split <;> simp [hL₁]
        exact (add_le_add le_rfl hp).trans (hLower q hq).2)
      (fun i hik hq => by
        have hi : i ∈ Set.range owner := by
          by_contra hn
          have hempty : item5AllocationSlots owner i = [] := by
            by_contra hne
            obtain ⟨e, _⟩ := List.exists_mem_of_ne_nil _ hne
            exact hn ⟨e.val, e.property⟩
          simp [hempty, n] at hq
        simpa only [hi, ite_true, hik, ite_false, hq, Nat.succ_ne_zero, m, n, show rest.length + 2 - 1 = rest.length + 1 by omega,
          add_zero, ite_true, ite_false]
          using hS r owner k i hi)
      (fun hq => by
        have hk : k ∈ Set.range owner := by
          by_contra hn
          have hempty : item5AllocationSlots owner k = [] := by
            by_contra hne
            obtain ⟨e, _⟩ := List.exists_mem_of_ne_nil _ hne
            exact hn ⟨e.val, e.property⟩
          simp [hempty, n] at hq
        simpa only [hk, ite_true, ite_eq_left rfl, hq, Nat.succ_ne_zero, m, n, show rest.length + 2 - 1 = rest.length + 1 by omega,
          add_zero, ite_true, ite_false]
          using hS r owner k k hk)
  have hArity := packet9_inheritedAritySeries_le_of_switchProducts first (second :: rest) s c₁' cΓ' θ δo
    (ENNReal.ofReal (w m none * (18 * a₀ * side m))) (capAt m) (ENNReal.ofReal (COrd * g))
    (ENNReal.ofReal (w m none * K ^ n * max 1 COrd)) hs.le h₁ hΓ hθ hθ' hδo₀ hδo hlam B
    (fun r owner k hk => (hp r owner k).1 hk)
    (fun r owner k i hik hi => (hp r owner k).2.1 i hik hi)
    (fun r owner k hstrict => by
      rw [ENNReal.ofReal_pow hδo₀]
      simpa only [← hj, s, d, B, n, m, w, show rest.length + 2 - 1 = rest.length + 1 by omega] using (hp r owner k).2.2 hstrict)
  simp only [hCsum] at hGroup
  refine hGroup.trans ((le_of_eq ?_).trans hArity)
  refine tsum_congr fun r => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun owner _ => ?_
  let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
    i.val ∈ Set.range owner)).card
  let pin := (2 : ℝ) ^ ((n : ℝ) - 2) * (cΓ' / c₁') ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))
  let alloc := item5InheritedAllocationFactor (first :: second :: rest) owner
  have hpin : 0 ≤ pin := by unfold pin; positivity
  let arity := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
  change (ENNReal.ofReal pin * (ENNReal.ofReal alloc * arity)) * B r owner k =
    arity * (ENNReal.ofReal (pin * alloc) * B r owner k)
  rw [ENNReal.ofReal_mul hpin]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
