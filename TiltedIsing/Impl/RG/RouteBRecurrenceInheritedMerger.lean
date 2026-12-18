-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSources
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedLowerOrder

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Charge the inherited switches before pricing strict mergers -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem chronologicalChildProduct_le
    {U I : Type} [Fintype U] [Fintype I] [DecidableEq I] (k : I) (A : Finset I)
    (B : U → I → ENNReal) (S : I → ENNReal) (V δ : ENNReal)
    (hB : ∀ u i, i ≠ k → B u i ≤ if i ∈ A then S i else δ)
    (hV : (∑ u, B u k) ≤ if k ∈ A then S k else V) :
    (∑ u, ∏ i, B u i) ≤
      (if k ∈ A then 1 else V) * (∏ i ∈ A, S i) *
        δ ^ ((Finset.univ.erase k) \ A).card := by
  let T := Finset.univ.erase k
  let f i := if i ∈ A then S i else δ
  have hrow (u : U) : (∏ i, B u i) ≤ B u k * ∏ i ∈ T, f i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    exact mul_le_mul' le_rfl (Finset.prod_le_prod fun i hi => hB u i (Finset.ne_of_mem_erase hi))
  have hpart : (∏ i ∈ T, f i) = (∏ i ∈ T ∩ A, S i) * δ ^ (T \ A).card := by
    rw [← Finset.prod_inter_mul_prod_sdiff T A f]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_inter.mp hi).2
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
  calc
    _ ≤ ∑ u, B u k * ∏ i ∈ T, f i := Finset.sum_le_sum fun u _ => hrow u
    _ = (∑ u, B u k) * ∏ i ∈ T, f i := by rw [Finset.sum_mul]
    _ ≤ (if k ∈ A then S k else V) * ∏ i ∈ T, f i := mul_le_mul' hV le_rfl
    _ = _ := by
      rw [hpart]
      have hTA : T ∩ A = A.erase k := by
        ext i
        simp [T]
      rw [hTA]
      by_cases hk : k ∈ A
      · rw [ite_eq_left hk, ite_eq_left hk, one_mul, ← mul_assoc, Finset.mul_prod_erase _ _ hk]
      · simp only [ite_eq_right hk, Finset.erase_eq_of_notMem hk, mul_assoc, T]

/-- A strictly split inherited product pays the parent pins after
summing its unique marked child over the chronological switches.
An ordinary selected child instead contributes its own marked activity. -/
theorem packet9_inheritedMerger_sum_le_of_childCaps
    {U : Type} [Fintype U] {m r : ℕ}
    (D : InfraredShellData) (J l : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (k : Fin (r + 1)) {θ : ℝ} (hθ : 2 * θ ≤ 1 / 4)
    (B : U → Fin (r + 1) → ENNReal) (cap : Fin (r + 1) → ℝ)
    (hcap : ∀ i, 0 ≤ cap i) (V δ : ENNReal) :
    let active := Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let tag := if k ∈ active then some k else none
    let W i := packet9RouteBSubwordWeight D θ J ((item5AllocationSlots owner i).length - 1)
      (if tag = some i then none else some 0) * decay (1 / 4) ^ l
    let S i := ENNReal.ofReal (W i * cap i)
    (∀ u i, i ≠ k → B u i ≤ if i ∈ active then S i else δ) →
    ((∑ u, B u k) ≤ if k ∈ active then S k else V) →
    ENNReal.ofReal (infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ)))) *
      (∑ u, ∏ i, B u i) ≤
    (if k ∈ active then 1 else V) *
      ENNReal.ofReal (packet9RouteBSubwordWeight D θ J m (if tag.isSome then none else some 0) *
        decay (1 / 4) ^ l * ∏ i ∈ active, cap i) *
      δ ^ ((Finset.univ.erase k) \ active).card := by
  intro active p tag W S hB hV
  have ht i (hi : tag = some i) : i ∈ Set.range owner := by
    by_cases hk : k ∈ active
    · have he : k = i := Option.some.inj (by simpa only [tag, hk, ite_true] using hi)
      exact (Finset.mem_filter.mp (he ▸ hk)).2
    · simp [tag, hk] at hi
  have hp := packet9_testedMergerProduct_le_of_sourcedChildCaps D J l owner tag ht hθ S cap hcap
    (fun _ _ => le_rfl)
  let F := ENNReal.ofReal (infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ))))
  let T := if k ∈ active then 1 else V
  let R := δ ^ ((Finset.univ.erase k) \ active).card
  have hc := chronologicalChildProduct_le k active B S V δ
    (fun u i hi => by
      by_cases h : i ∈ active <;> simpa only [h, ite_true, ite_false] using hB u i hi)
    (by by_cases h : k ∈ active <;> simpa only [h, ite_true, ite_false] using hV)
  have hc' : (∑ u, ∏ i, B u i) ≤ T * (∏ i ∈ active, S i) * R := by
    by_cases h : k ∈ active <;> simpa only [T, R, h, ite_true, ite_false] using hc
  calc
    _ ≤ F * (T * (∏ i ∈ active, S i) * R) := mul_le_mul' le_rfl hc'
    _ = T * (F * ∏ i ∈ active, S i) * R := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl

/-- Bound a strict allocation by a common lower-order source cap.
An ordinary mark supplies the same restart gain as a sourced mark,
with its own uniform coefficient. -/
theorem packet9_inheritedMerger_sum_le_of_uniformChildCaps
    {U : Type} [Fintype U] {m r : ℕ}
    (D : InfraredShellData) (J l : ℕ) (owner : Fin (m + 1) → Fin (r + 2))
    (k : Fin (r + 2)) {θ : ℝ} (hθ : 2 * θ ≤ 1 / 4)
    (B : U → Fin (r + 2) → ENNReal) (K C : ℝ)
    (hK : 1 ≤ K) (hC : 0 ≤ C) (δ : ENNReal) :
    let active := Finset.univ.filter (fun i : Fin (r + 2) => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let tag := if k ∈ active then some k else none
    let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
    let V := ENNReal.ofReal (C * g)
    let W i := packet9RouteBSubwordWeight D θ J ((item5AllocationSlots owner i).length - 1)
      (if tag = some i then none else some 0) * decay (1 / 4) ^ l
    (∀ u i, i ≠ k → B u i ≤ if i ∈ active then ENNReal.ofReal (W i * K) else δ) →
    ((∑ u, B u k) ≤ if k ∈ active then ENNReal.ofReal (W k * K) else V) →
    ENNReal.ofReal (infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ)))) *
      (∑ u, ∏ i, B u i) ≤
    ENNReal.ofReal (packet9RouteBSubwordWeight D θ J m none * decay (1 / 4) ^ l *
      K ^ (m + 1) * max 1 C) * δ ^ inheritedOrdinaryCount owner k k := by
  intro active p tag g V W hB hV
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h := packet9_inheritedMerger_sum_le_of_childCaps D J l owner k hθ B
    (fun _ => K) (fun _ => hK₀) V δ hB hV
  have hzero i : (item5AllocationSlots owner i).length = 0 ↔ i ∉ Set.range owner := by
    constructor
    · intro hz hi
      obtain ⟨a, ha⟩ := hi
      exact (List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩)).ne' hz
    · intro hi
      by_contra hn
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (fun h => hn (List.length_eq_zero_iff.mpr h))
      exact hi ⟨a.val, a.property⟩
  have hcount : ((Finset.univ.erase k) \ active).card = inheritedOrdinaryCount owner k k := by
    unfold inheritedOrdinaryCount
    apply congrArg Finset.card
    ext i
    simp [active, hzero, ← and_assoc]
  have hactive : active = Finset.univ.image owner := by
    ext i
    simp [active, Set.mem_range]
  have hpK : (∏ _ ∈ active, K) ≤ K ^ (m + 1) := by
    rw [Finset.prod_const]
    apply pow_le_pow_right₀ hK
    rw [hactive]
    exact Finset.card_image_le.trans_eq (by simp)
  have hW t : 0 ≤ packet9RouteBSubwordWeight D θ J m t * decay (1 / 4) ^ l := by
    have hs : 0 < infraredScale D J := div_pos D.dStar.property (by positivity)
    unfold packet9RouteBSubwordWeight
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) ?_) (pow_nonneg (decay_pos _).le _)
    split <;> positivity
  refine h.trans ?_
  rw [hcount]
  apply mul_le_mul' ?_ le_rfl
  by_cases hk : k ∈ active
  · simp only [active] at hk
    simp only [tag, active, hk, ite_true, Option.isSome_some, Bool.true_eq, one_mul]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hpK (hW none)).trans
        (le_mul_of_one_le_right (by positivity [hW none]) (le_max_left ..)))
  · simp only [active] at hk
    simp only [tag, active, hk, ite_false, Option.isSome_none, Bool.false_eq_true, V]
    rw [← ENNReal.ofReal_mul (by unfold g; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he :
        g * (packet9RouteBSubwordWeight D θ J m (some 0) * decay (1 / 4) ^ l) =
          packet9RouteBSubwordWeight D θ J m none * decay (1 / 4) ^ l := by
      unfold g packet9RouteBSubwordWeight
      simp only [Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ite_false, ite_true, mul_one]
      ring
    calc
      _ = (g * (packet9RouteBSubwordWeight D θ J m (some 0) * decay (1 / 4) ^ l)) *
          (∏ _ ∈ active, K) * C := by ring
      _ = _ := by rw [he]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpK (hW none))
        (le_max_right ..) hC (mul_nonneg (hW none) (pow_nonneg hK₀ _))

end TiltedIsing.Impl.RG.Weak51
end
