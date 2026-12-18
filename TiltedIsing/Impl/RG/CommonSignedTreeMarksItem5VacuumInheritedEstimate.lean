-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrdinaryBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # Quantitative inherited scalar estimates on the original finite cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- The counted inherited vacuum channel uses previous marked and
unmarked envelopes. The single mark and the possible tag each supply
their own activity, while untouched empty children pay ordinary smallness. -/
theorem weightedVacuumRows_inherited_le_of_predecessorBounds {D : KernelChart} {m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j + 1)
    (word : SourceWord) (hw : word.length = m + 1)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M Cs G δ δOrd q : ℝ} {K qOrd d : ENNReal}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hδOrd : 0 ≤ δOrd) (hδ₁ : δOrd ≤ 1)
    (hsmall : (c₁ / cΓ) * δOrd ≤ 1)
    (hK : 1 ≤ K) (hfinK : K < ⊤) (hqOrd : qOrd < ⊤) (hd : d < ⊤)
    (ordinaryMark : Bool → ENNReal) (side changed : Bool → ℕ → ENNReal)
    (hOrdMark : ∀ tag, ordinaryMark tag ≤ K)
    (hSide : ∀ tag u, u ≤ m → side tag u +
      (if tag then 0 else ENNReal.ofReal (inheritedSingletonConstant b Cs)) ≤ K)
    (hChanged : ∀ tag u, u ≤ m → changed tag u ≤ K) :
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + (X.history (j + 1)).2
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let activity (tag : Bool) := if tag then qOrd else 1
    let g := ENNReal.ofReal G
    let C := D.item5OrdinaryBranchLocalConstant b M
    let S := ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (word.length + 1)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)
    ζ ≠ 0 → ‖ζ‖ ≤ 2 →
    4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 / 2 →
    D.item5ShellControl (j + 1) (X.paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    (∀ e v w, ‖X.source (j + 1) e v w‖ ≤ Cs * G) →
    max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ 1 →
    (∀ tag, keep tag [some (j + 1)] →
      max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ if tag then q else δ) →
    (∀ (r : ℕ) (k : Fin (r + 1)) tag,
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep tag) k k) κ b s s ≤
        d * activity tag * ordinaryMark tag) →
    (∀ (r : ℕ) (k i : Fin (r + 1)), i ≠ k → ∀ tag,
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep tag) k i) κ b s s +
        ENNReal.ofReal (C * (if tag then q else δ)) ≤
          if tag then qOrd else ENNReal.ofReal δOrd) →
    (∀ u ≤ m, ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
        (D.item5PositiveAddressTransport.marked X Y (j + 1) u) F (w tag) κ b s s)
      (d * activity tag * g ^ (u + 1) * changed tag u)) →
    (∀ u ≤ m, ∀ tag (z : Bool), Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1)) z)
        (siblingRelativeTransport X Y (j + 1) z u) F (w tag) κ b s s)
      (activity tag * g ^ (u + 1) * side tag u)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' p : Item5PinnedSources m u, ∑' v,
        Item5Observation.weightedVacuumRow X Y (j + 1) F κ τ tag tags (item5VacuumPinnedWord p) v) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)) *
        ((g * K) ^ (m + 1) * (activity tag * (d * K) * S)) := by
  intro X Y s t ζ keep w activity g C S hζ hζnorm hreserve hshell hCshell hhistory hlocal hreg hregSide hmarked hsibling
  obtain ⟨hh, _, _⟩ := P.inheritedCursors_current Q (j + 1) birth hbirth
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
    (item5AllocationSlots owner i).length
  let pred (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1))
      (a : Bool) (i : Fin (r + 1)) :=
    if i = k then d * activity a * g ^ (l r owner i) * changed a (l r owner i - 1)
    else activity a * g ^ (l r owner i) * side a (l r owner i - 1)
  let B r owner k a i := inheritedAllocatedChildBudget X Y j F κ τ b (M * s) (Cs * G)
    (keep a) k i (l r owner i) (pred r owner k a i)
  have hlength r owner i : l r owner i ≤ m + 1 := by
    exact (Finset.single_le_sum (f := l r owner) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (allocationLength_sum (m + 1) (r + 1) owner)
  have hactFin a : activity a < ⊤ := by cases a <;> simp [activity, hqOrd]
  have hsideFin a u (hu : u ≤ m) : side a u < ⊤ :=
    ((le_self_add).trans (hSide a u hu)).trans_lt hfinK
  have hchangedFin a u (hu : u ≤ m) : changed a u < ⊤ :=
    (hChanged a u hu).trans_lt hfinK
  have hpFin r owner k a i : pred r owner k a i < ⊤ := by
    have hu : l r owner i - 1 ≤ m := by have := hlength r owner i; omega
    have hgFin : g ^ l r owner i < ⊤ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    unfold pred
    split
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hd (hactFin a)) hgFin)
        (hchangedFin a _ hu)
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (hactFin a) hgFin) (hsideFin a _ hu)
  have hrFin r (k i : Fin (r + 1)) a :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep a) k i) κ b s s < ⊤ := by
    by_cases hi : i = k
    · subst i
      exact (hreg r k a).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top hd (hactFin a)) ((hOrdMark a).trans_lt hfinK))
    · refine (le_self_add.trans (hregSide r k i hi a)).trans_lt ?_
      cases a <;> simp [hqOrd]
  have hEmpty r owner (k i : Fin (r + 1)) a (hl : l r owner i = 0) :
      B r owner k a i ≤ if i = k then d * activity a * ordinaryMark a
        else if a then qOrd else ENNReal.ofReal δOrd := by
    unfold B inheritedAllocatedChildBudget
    rw [ite_eq_left hl]
    refine (inheritedEmptyChildBudget_le_of_history X Y j F κ τ b M hb hM hh (keep a) k i
      (if a then q else δ) hζnorm hhistory (fun h => hlocal a h.2) _ (le_refl _)).trans ?_
    by_cases hi : i = k
    · subst i
      simpa only [ne_eq, eq_self, not_true_eq_false, false_and, ite_false, ite_true, add_zero] using hreg r k a
    · rw [ite_eq_right hi]
      refine le_trans ?_ (hregSide r k i hi a)
      apply add_le_add le_rfl
      split
      · exact le_rfl
      · exact zero_le
  have hPos r owner (k i : Fin (r + 1)) a (hl : 0 < l r owner i) :
      B r owner k a i ≤ pred r owner k a i +
        if i ≠ k ∧ a = false ∧ l r owner i = 1 then
          ENNReal.ofReal (inheritedSingletonConstant b Cs) * g else 0 :=
    inheritedAllocatedChildBudget_le_of_positive X Y j F κ τ b (M * s) Cs G tags k i a _
      hl hCs hζnorm
  let G' := g * K
  have hG : g ≤ G' := le_mul_of_one_le_right' hK
  have hActivities r owner k a i : B r owner k a i ≤
      (if i = k then d * K else 1) *
        (if a then qOrd else if i ≠ k ∧ l r owner i = 0 then ENNReal.ofReal δOrd else 1) *
        G' ^ l r owner i := by
    by_cases h0 : l r owner i = 0
    · refine (hEmpty r owner k i a h0).trans ?_
      by_cases hi : i = k
      · subst i
        have hm := mul_le_mul_right (hOrdMark a) (d * activity a)
        simp only [h0, pow_zero, ite_true, ne_eq, eq_self, not_true_eq_false, false_and, ite_false, mul_one]
        change d * activity a * ordinaryMark a ≤ d * K * activity a
        exact hm.trans_eq (by ac_rfl)
      · cases a <;> simp [hi, h0]
    · have hp : 0 < l r owner i := Nat.pos_of_ne_zero h0
      have hpow : g ^ l r owner i ≤ G' ^ l r owner i := pow_le_pow_left' hG _
      refine (hPos r owner k i a hp).trans ?_
      have hm : l r owner i - 1 ≤ m := by have := hlength r owner i; omega
      have hfactor : g ^ l r owner i * K ≤ G' ^ l r owner i := by
        rw [mul_pow]
        exact mul_le_mul_right (le_self_pow₀ hK hp.ne') _
      have ha : (if a then qOrd else if i ≠ k ∧ l r owner i = 0 then ENNReal.ofReal δOrd else 1) =
          activity a := by simp only [h0, and_false, ite_false, activity]
      rw [ha]
      by_cases hi : i = k
      · subst i
        have h := mul_le_mul_right (hChanged a _ hm) (d * activity a * g ^ l r owner k)
        simp only [pred, ne_eq, eq_self, not_true_eq_false, false_and, ite_true, ite_false, add_zero]
        refine h.trans ?_
        rw [show d * activity a * g ^ l r owner k * K = d * K * activity a * g ^ l r owner k by ac_rfl]
        exact mul_le_mul_right hpow _
      · rw [ite_eq_right hi, one_mul]
        simp only [pred, hi, ite_false]
        cases a
        · simp only [activity, Bool.false_eq_true, ite_false, one_mul]
          by_cases ho : l r owner i = 1
          · simp only [ho, hi, Ne, not_false_eq_true, and_self, eq_self, ite_true, pow_one, Nat.sub_self]
            rw [mul_comm (ENNReal.ofReal (inheritedSingletonConstant b Cs)) g, ← mul_add]
            exact mul_le_mul_right (hSide false 0 (Nat.zero_le m)) g
          · simp only [ho, and_false, ite_false, add_zero]
            have h := mul_le_mul_right ((le_self_add).trans (hSide false _ hm)) (g ^ l r owner i)
            exact h.trans hfactor
        · simp only [activity, Bool.true_eq_false, false_and, and_false, ite_true, ite_false, add_zero]
          have h := mul_le_mul_right ((le_self_add).trans (hSide true _ hm)) (qOrd * g ^ l r owner i)
          exact h.trans ((mul_assoc ..).le.trans (mul_le_mul_right hfactor qOrd))
  have hraw := weightedVacuumRows_inherited_le_of_predecessors P Q j birth hbirth word hw F tags tag u
    hκ hτ (zero_lt_one.trans_le hb) hc₁ hcΓ hM pred hζ hζnorm hreserve hshell hCshell
    (fun r owner k a i _ => hpFin r owner k a i) hrFin
    (fun r owner k a i o hli hi => by
      subst i
      have hli' : l r owner k = o + 1 := hli
      have hlength' := hlength r owner k
      rw [hli'] at hlength'
      have hle : o ≤ m := Nat.le_of_succ_le_succ hlength'
      simpa only [pred, ite_true, hli, hli', Nat.add_sub_cancel] using hmarked o hle a)
    (fun r owner k a i o hli hi => by
      have hli' : l r owner i = o + 1 := hli
      have hlength' := hlength r owner i
      rw [hli'] at hlength'
      have hle : o ≤ m := Nat.le_of_succ_le_succ hlength'
      simpa only [pred, hi, ite_false, hli, hli', Nat.add_sub_cancel] using
        hsibling o hle a (decide (i < k)))
  let E (r : ℕ) : (Fin word.length → Fin (r + 1)) ≃ (Fin (m + 1) → Fin (r + 1)) :=
    Equiv.arrowCongr (finCongr hw) (Equiv.refl _)
  have hlen r (o : Fin word.length → Fin (r + 1)) i : l r (E r o) i = (subword word o i).length := by
    let J : {a : Fin word.length // o a = i} ≃ {a : Fin (m + 1) // E r o a = i} :=
      (finCongr hw).subtypeEquivOfSubtype (p := fun a => E r o a = i)
    simpa only [l, Fintype.card_fin] using Fintype.card_congr
      (((item5AllocationSlotsEquiv (E r o) i).trans J.symm).trans (item5SubwordSlotEquiv word o i).symm)
  have hnum := inheritedVacuumSeries_le_of_childActivities word (div_nonneg hc₁ hcΓ.le) hδOrd hδ₁ hsmall
    G' qOrd (d * K) tag (fun r owner => B r (E r owner))
    (fun r owner k a i => by simpa only [hlen] using hActivities r (E r owner) k a i)
  refine hraw.trans ?_
  let factor := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ))
  have herr :
      (∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
        ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
          ∏ i, ((l r owner i).factorial : ℝ)) *
        ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
        (if tag then ∑ p, ∏ i, B r owner k (i == p) i else ∏ i, B r owner k false i)) =
      factor * (∑' r : ℕ, ∑ owner : Fin word.length → Fin (r + 1), ∑ k : Fin (r + 1),
        ENNReal.ofReal ((word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ)) *
        ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
        (if tag then ∑ p, ∏ i, B r (E r owner) k (i == p) i else ∏ i, B r (E r owner) k false i)) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro r
    rw [Finset.mul_sum]
    apply (Fintype.sum_equiv (E r).symm _ _ ?_)
    intro owner
    rw [Equiv.apply_symm_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hp : (∏ i, ((l r owner i).factorial : ℝ)) =
      ∏ i, ((subword word ((E r).symm owner) i).length.factorial : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← hlen, Equiv.apply_symm_apply]
    have hf : ((m + 1).factorial : ℝ) = (word.length.factorial : ℝ) :=
      congrArg (fun m : ℕ => (m.factorial : ℝ)) hw.symm
    rw [hf, hp, mul_assoc ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    simp only [factor, mul_assoc]
  rw [herr]
  exact mul_le_mul_right (by simpa only [hw, S, activity, G'] using hnum) factor

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
