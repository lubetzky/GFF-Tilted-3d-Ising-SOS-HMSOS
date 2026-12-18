-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySineArityCount

import Mathlib.Tactic

/-! # The tagged ordinary sine arity bound from joined predecessors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The actual sine arity bound uses the earlier ordinary restrictions
and the current primitive local coefficients. A distinct tagged sibling
pays its own endpoint activity, including when that activity is zero. -/
theorem ordinaryWickMarkMassAtArity_sine_le_of_joined
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (hD : D.loc = .sine) (hh : X.history (j + 1) = Y.history (j + 1))
    (hg : X.paired (j + 1) = Y.paired (j + 1)) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ M b δ q xR qR m E : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₀ : δ ≤ 1) (hq : 0 ≤ q) (hxR : 0 ≤ xR) (hqR : 0 ≤ qR) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let c := (X.history (j + 1)).1
    let z := (X.history (j + 1)).2
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let θ := Real.sqrt cΓ / b
    let lam := c₁ / cΓ
    let all := fun _ : List (Option ℕ) => True
    let tag := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    let N (P : Item5RemainderSlot → Item5AddressFamily) (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun u => (P u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    ∀ (S : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M),
    ζ ≠ 0 → a + 4 * θ ≤ 1 →
    ‖c‖ ≤ δ → ‖z‖ ≤ δ →
    (some (j + 1) ∈ tags → ‖c‖ + ‖z‖ ≤ q) →
    (∀ P : Item5PrimitivePrefix D, P = X ∨ P = Y →
      N (P.addressRemainder (j + 1)) all ≤ ENNReal.ofReal xR ∧
      N (P.addressRemainder (j + 1)) tag ≤ ENNReal.ofReal qR) →
    N (X.addressRemainderChange Y (j + 1)) all ≤ ENNReal.ofReal m →
    N (X.addressRemainderChange Y (j + 1)) tag ≤ ENNReal.ofReal E →
    let C := max 1 M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
    let x := xR + C * δ
    let q' := qR + C * q
    X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ tag ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal x ^ (r + 1)) +
          ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
            (ENNReal.ofReal m * ENNReal.ofReal q' * ENNReal.ofReal x ^ r)) := by
  intro s H ζ c z a θ lam all tag N S hζ hreserve hc hz htag hOr hMark hBoth C x q'
  let I := Fin (r + 2)
  let keep (p i : I) (ts : List (Option ℕ)) := i = p → tag ts
  let R (k p i : I) := X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep p i) k i
  let G (k i : I) : Hist (j + 1) := fun u => (if i < k then Y else X).history u.val
  let B (k p i : I) := ∑ d ∈ Item5InputComponent.all,
    wickSineLabelActivity b s (X.inheritedSineLabelSlice Y j F κ τ S.radius (keep p i) k i d)
  let L (k i : I) := ∑ d ∈ Item5InputComponent.all,
    wickSineLabelActivity b s (fun _ l => Item5InputComponent.oldUnitLabelSlice D (G k i) κ S.radius d l)
  have hkeep (p i : I) : keep p i = if i = p then tag else all := by
    funext ts
    by_cases hi : i = p <;> simp [keep, hi, all]
  have hR (k p i : I) :
      Item5OrdinaryRow.mass (R k p i) κ b s s ≤
        ENNReal.ofReal (if i = k then if i = p then E else m
          else if i = p then qR else xR) := by
    let P := if i < k then Y else X
    have hP : P = X ∨ P = Y := by by_cases hi : i < k <;> simp [P, hi]
    change N (if i = k then X.addressRemainderChange Y (j + 1) else P.addressRemainder (j + 1))
      (keep p i) ≤ _
    rw [hkeep]
    by_cases hik : i = k
    · by_cases hip : i = p
      · simpa only [ite_eq_left hik, ite_eq_left hip] using hBoth
      · simpa only [ite_eq_left hik, ite_eq_right hip] using hMark
    · by_cases hip : i = p
      · simpa only [ite_eq_right hik, ite_eq_left hip] using (hOr P hP).2
      · simpa only [ite_eq_right hik, ite_eq_right hip] using (hOr P hP).1
  have hfin (k p i : I) := (hR k p i).trans_lt ENNReal.ofReal_lt_top
  have hB (k p i : I) :
      B k p i = Item5OrdinaryRow.mass (R k p i) κ b s s +
        if i ≠ k ∧ keep p i [some (j + 1)] then L k i else 0 := by
    have he := X.inheritedSineLabelSlice_sum_activity Y j F κ τ b S.radius
      (zero_lt_one.trans_le hb) (keep p i) k i (hfin k p i)
    by_cases ht : i ≠ k ∧ keep p i [some (j + 1)]
    · simpa only [ite_eq_left ht] using he
    · simpa only [ite_eq_right ht] using he
  have hLoc (k i : I) (e : ℝ) (he : e ≤ 1) (hce : ‖c‖ ≤ e) (hze : ‖z‖ ≤ e) :
      L k i ≤ ENNReal.ofReal (C * e) := by
    have hH : G k i (Fin.last (j + 1)) = X.history (j + 1) := by
      by_cases hi : i < k <;> simp [G, hi, hh]
    have hzH : KernelChart.z (G k i) = z := congrArg Prod.snd hH
    have hrad : S.radius ≤ max 1 M * s := S.radius_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) S.shell.scale_pos.le)
    refine (Item5InputComponent.oldUnitLabelSlice_activity_le_of_radius D (G k i) κ b
      S.radius (max 1 M) (zero_lt_one.trans_le hb) S.radius_nonneg (le_max_left ..) hrad).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [hH, hzH]
    change max 1 M * D.oldUnitWeightedLocalCost b c z ≤ C * e
    have hcost := sineLocalCost_le D b hb c z e he
      (fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le c).trans hce))
      (fun w u => (norm_le_pi_norm _ u).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le c.2).trans ((norm_snd_le c).trans hce))))
      ((norm_snd_le c.2).trans ((norm_snd_le c).trans hce)) hze
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcost (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left ..))
  have hLocδ (k i : I) := hLoc k i δ hδ₀ hc hz
  have hLocq (k i : I) (ht : some (j + 1) ∈ tags) :
      L k i ≤ ENNReal.ofReal (C * q) := by
    have hce : ‖c‖ ≤ q := (le_add_of_nonneg_right (norm_nonneg z)).trans (htag ht)
    have hze : ‖z‖ ≤ q := (le_add_of_nonneg_left (norm_nonneg c)).trans (htag ht)
    refine (hLoc k i (min δ q) ((min_le_left ..).trans hδ₀) (le_min hc hce) (le_min hz hze)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity))
  refine (X.ordinaryWickMarkMassAtArity_sine_le_of_regularMass Y F j r hD hh hg
    tags hκ hτ (zero_lt_one.trans_le hb) hΓ S hζ hreserve hfin).trans ?_
  refine mul_le_mul_right ?_ _
  apply ordinaryTaggedChildProducts_le r B
  · intro k
    rw [hB, ite_eq_right (fun h => h.1 rfl), add_zero]
    exact (hR k k k).trans_eq (by simp)
  · intro k p hp
    rw [hB, ite_eq_right (fun h => h.1 rfl), add_zero]
    simpa only [ite_eq_left rfl, ite_true, ite_eq_right (Ne.symm hp)] using hR k p k
  · intro k p hp
    rw [hB]
    have hreg : Item5OrdinaryRow.mass (R k p p) κ b s s ≤ ENNReal.ofReal qR := by
      simpa only [ite_eq_right hp, ite_eq_left rfl, ite_true] using hR k p p
    have hlocal : (if p ≠ k ∧ keep p p [some (j + 1)] then L k p else 0) ≤
        ENNReal.ofReal (C * q) := by
      split
      · rename_i h
        obtain ⟨u, hu, ht⟩ := h.2 rfl
        exact hLocq k p (List.mem_singleton.mp hu ▸ ht)
      · exact bot_le
    change _ ≤ ENNReal.ofReal (qR + C * q)
    rw [ENNReal.ofReal_add hqR (by positivity)]
    exact add_le_add hreg hlocal
  · intro k p i hik hip
    rw [hB]
    have hreg : Item5OrdinaryRow.mass (R k p i) κ b s s ≤ ENNReal.ofReal xR := by
      simpa only [ite_eq_right hik, ite_eq_right hip] using hR k p i
    change _ ≤ ENNReal.ofReal (xR + C * δ)
    rw [ite_eq_left ⟨hik, fun he => (hip he).elim⟩, ENNReal.ofReal_add hxR (by positivity)]
    exact add_le_add hreg (hLocδ k i)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
