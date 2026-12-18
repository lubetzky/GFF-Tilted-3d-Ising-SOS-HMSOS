-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedInputs
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedArity

import Mathlib.Tactic

/-! # The untouched arity sum in the unmarked cap -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The full-word untouched allocation pays one ordinary activity;
the strict allocations contribute the lower-order forcing series. -/
theorem packet9_untouchedAritySeries_le_of_products
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (s c₁ cΓ θ δ : ℝ) (T H : ENNReal)
    (hs : 0 ≤ s) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hsmall : (c₁ / cΓ) * δ ≤ 1)
    (B : ∀ r, (Fin (rest.length + 1) → Fin (r + 2)) → ENNReal)
    (hFull : ∀ r (owner : Fin (rest.length + 1) → Fin (r + 2)),
      (item5AllocationSlots owner (owner 0)).length = rest.length + 1 →
      B r owner ≤ T * ENNReal.ofReal δ ^ (r + 1)) :
    let word := first :: rest
    let n := rest.length + 1
    let p r (owner : Fin n → Fin (r + 2)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
    let C r (owner : Fin n → Fin (r + 2)) :=
      (2 : ℝ) ^ ((n : ℝ) - 2) * (cΓ / c₁) ^ ((1 - θ) * (p r owner : ℝ)) *
        s ^ (-(2 * θ * (p r owner : ℝ))) * item5InheritedAllocationFactor word owner
    let w r := ENNReal.ofReal
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
    (∀ r (owner : Fin n → Fin (r + 2)), (∀ i, (item5AllocationSlots owner i).length < n) →
      ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ)))) * B r owner ≤
        H * ENNReal.ofReal (δ ^ inheritedOrdinaryCount owner (owner 0) (owner 0))) →
    (∑' r, w r * ∑ owner : Fin n → Fin (r + 2), ENNReal.ofReal (C r owner) * B r owner) ≤
      T * ENNReal.ofReal ((c₁ / cΓ) * δ / 2) +
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ / c₁)) ^ n) *
        (H * (ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (n + 1)) *
          ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r))) := by
  intro word n p C w hStrict
  let rows r (owner : Fin n → Fin (r + 2)) (k : Fin (r + 2)) :=
    if k = owner 0 then B r owner else 0
  have hFull' r (owner : Fin n → Fin (r + 2)) k
      (hk : (item5AllocationSlots owner k).length = n) :
      rows r owner k ≤ T * ENNReal.ofReal δ ^ (r + 1) := by
    by_cases he : k = owner 0
    · subst k
      simpa only [rows, ite_true] using hFull r owner hk
    · simp only [rows, he, ite_false, zero_le]
  have hOther r (owner : Fin n → Fin (r + 2)) k d (hdk : d ≠ k)
      (hd : (item5AllocationSlots owner d).length = n) : rows r owner k = 0 := by
    apply ite_eq_right
    intro he
    subst k
    have hp := List.length_pos_of_mem (item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩)
    rw [allocationLength_eq_zero_of_full owner hd hdk.symm] at hp
    exact (Nat.lt_irrefl _ hp)
  have hStrict' r (owner : Fin n → Fin (r + 2)) k
      (h : ∀ i, (item5AllocationSlots owner i).length < n) :
      ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ)))) * rows r owner k ≤
        H * ENNReal.ofReal (δ ^ inheritedOrdinaryCount owner k k) := by
    by_cases he : k = owner 0
    · subst k
      simpa only [rows, ite_true] using hStrict r owner h
    · simp only [rows, he, ite_false, mul_zero, zero_le]
  have hb := packet9_inheritedAritySeries_le_of_switchProducts first rest s c₁ cΓ θ δ
    T 0 0 H hs h₁ hΓ hθ hθ' hδ hδ' hsmall rows hFull'
    (fun r owner k d hdk hd => by rw [hOther r owner k d hdk hd]; exact zero_le) hStrict'
  have hsum r (owner : Fin n → Fin (r + 2)) :
      (∑ k, ENNReal.ofReal (C r owner) * rows r owner k) = ENNReal.ofReal (C r owner) * B r owner := by
    rw [Finset.sum_eq_single (owner 0)]
    · simp [rows]
    · intro k _ hk
      simp [rows, hk]
    · simp
  refine le_trans (le_of_eq ?_) (by simpa only [zero_mul, add_zero] using hb)
  refine tsum_congr fun r => congrArg (w r * ·) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun owner _ => (hsum r owner).symm

end TiltedIsing.Impl.RG.Weak51
end
