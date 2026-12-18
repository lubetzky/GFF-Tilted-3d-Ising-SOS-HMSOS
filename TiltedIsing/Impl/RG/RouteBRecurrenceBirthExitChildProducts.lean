-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedMerger

import Mathlib.Tactic

/-! # Parent pin and ordinary sibling prices for a scalar child birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The selected scalar child spends one chronological gain, whether
its allocation is sourced or ordinary. The remaining ordinary children
supply the geometric arity price. -/
theorem packet9_birthVacuumChildProduct_le_of_subwordCaps
    {m r : ℕ} (D : InfraredShellData) (J l : ℕ) (owner : Fin (m+1) → Fin (r+1))
    (k : Fin (r+1)) {θ δ K Cmark : ℝ}
    (hθ : 2 * θ ≤ 1 / 4) (hK : 1 ≤ K) (hδ : 0 ≤ δ) (B : Fin (r+1) → ENNReal) :
    let active := Finset.univ.filter (fun i => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r+1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let q i := (item5AllocationSlots owner i).length - 1
    let w q t := packet9RouteBSubwordWeight D θ J q t * decay (1 / 4)^l
    let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
    (∀ i, i ≠ k → B i ≤ if i ∈ active then ENNReal.ofReal (w (q i) (some 0) * K) else ENNReal.ofReal δ) →
    (B k ≤ if k ∈ active then ENNReal.ofReal (w (q k) none * K) else ENNReal.ofReal (max 1 Cmark * g)) →
    ENNReal.ofReal (infraredScale D (J+l) ^ (-(2 * θ * (p : ℝ)))) * (∏ i, B i) ≤
      ENNReal.ofReal (w m none * K ^ (m+1) * max 1 Cmark) *
        ENNReal.ofReal (δ ^ ((Finset.univ.erase k) \ active).card) := by
  intro active p q w g hRest hMarked
  let tag := if k ∈ active then some k else none
  let V := ENNReal.ofReal (max 1 Cmark * g)
  have h := packet9_inheritedMerger_sum_le_of_childCaps D J l owner k hθ (fun _ : Unit => B)
    (fun _ => K) (fun _ => zero_le_one.trans hK) V (ENNReal.ofReal δ)
  have hTag i (hi : i ≠ k) : tag ≠ some i := by
    by_cases hk : k ∈ active
    · simp [tag, hk, Ne.symm hi]
    · simp [tag, hk]
  have hOld i (hi : i ≠ k) : B i ≤ if i ∈ active then
      ENNReal.ofReal (w (q i) (if tag = some i then none else some 0) * K) else ENNReal.ofReal δ := by
    simpa only [ite_eq_right (hTag i hi)] using hRest i hi
  have hNew : B k ≤ if k ∈ active then ENNReal.ofReal (w (q k)
      (if tag = some k then none else some 0) * K) else V := by
    by_cases hk : k ∈ active <;> simpa only [tag, hk, ite_true, ite_false, V] using hMarked
  have hp := h (fun _ i hi => hOld i hi) (by simpa only [Fintype.sum_unique] using hNew)
  simp only [Fintype.sum_unique, ← ENNReal.ofReal_pow hδ] at hp
  have hcard : active.card ≤ m+1 := by
    have he : active = Finset.univ.image owner := by ext i; simp [active, Set.mem_range]
    rw [he]
    exact Finset.card_image_le.trans_eq (by simp)
  have hKpow : (∏ _i ∈ active, K) ≤ K ^ (m+1) := by
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hK hcard
  have hw t : 0 ≤ w m t := by
    have hs : 0 < infraredScale D J := div_pos D.dStar.property (by positivity)
    unfold w packet9RouteBSubwordWeight
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) ?_) (pow_nonneg (decay_pos _).le _)
    split <;> positivity
  have hg : 0 ≤ g := by unfold g; positivity
  have hweight : g * w m (some 0) = w m none := by
    simp only [g, w, packet9RouteBSubwordWeight, Option.isNone_none, Option.isNone_some,
      Bool.false_eq_true, ite_false, ite_true, mul_one]
    ring
  refine hp.trans (mul_le_mul' ?_ le_rfl)
  change (if k ∈ active then 1 else V) * ENNReal.ofReal (w m (if tag.isSome then none else some 0) *
    ∏ i ∈ active, K) ≤ _
  by_cases hk : k ∈ active
  · simp only [tag, hk, ite_true, Option.isSome_some, one_mul]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hKpow (hw none)).trans
        (le_mul_of_one_le_right (mul_nonneg (hw none) (by positivity)) (le_max_left _ _)))
  · simp only [tag, hk, ite_false, Option.isSome_none, Bool.false_eq_true]
    dsimp only [V]
    rw [← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hg)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (g * w m (some 0)) * (∏ i ∈ active, K) * max 1 Cmark := by ring
      _ ≤ _ := by
        rw [hweight]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKpow (hw none))
          (zero_le_one.trans (le_max_left _ _))

end TiltedIsing.Impl.RG.Weak51
end
