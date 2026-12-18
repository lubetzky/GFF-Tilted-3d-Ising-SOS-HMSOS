-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinary
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrderSplit

import TiltedIsing.Impl.RG.RouteBFieldEngineering
import TiltedIsing.Impl.RG.RouteBFieldInheritedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedLowerOrder
import Mathlib.Tactic

/-! # Branch arities with an ordinary mark and one full source word -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Split the inherited allocations into a full-word marked child,
a full-word unmarked child and a split among strict subwords. In the
second term the full-word slot is counted once. -/
theorem packet9_inheritedAllocation_sum_full_mark_add_full_sibling_add_strict
    {m r : ℕ} (B : (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → ENNReal) :
    let n (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :=
      (item5AllocationSlots owner i).length
    (∑ k, ∑ owner, B owner k) =
      (∑ k, ∑ owner, if n owner k = m + 1 then B owner k else 0) +
      (∑ k, ∑ d ∈ Finset.univ.erase k, ∑ owner, if n owner d = m + 1 then B owner k else 0) +
      (∑ k, ∑ owner, if ∀ i, n owner i < m + 1 then B owner k else 0) := by
  intro n
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s := Finset.univ.erase k)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun owner _ => ?_
  have hlen (i : Fin (r + 2)) : n owner i ≤ m + 1 := by
    refine (Finset.single_le_sum (f := n owner) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq ?_
    exact allocationLength_sum (m + 1) (r + 2) owner
  by_cases h : ∃ d, n owner d = m + 1
  · obtain ⟨d, hd⟩ := h
    have hu (i : Fin (r + 2)) (hi : i ≠ d) : n owner i ≠ m + 1 :=
      (allocationLength_eq_zero_of_full owner hd hi).trans_ne (Nat.succ_ne_zero _).symm
    have hs : ¬ ∀ i, n owner i < m + 1 := fun hs => (Nat.ne_of_lt (hs d)) hd
    by_cases hdk : d = k
    · subst d
      have hz : (∑ i ∈ Finset.univ.erase k, if n owner i = m + 1 then B owner k else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (hu i (Finset.ne_of_mem_erase hi))
      rw [if_pos hd, if_neg hs, hz, add_zero, add_zero]
    · have hz : (∑ i ∈ Finset.univ.erase k, if n owner i = m + 1 then B owner k else 0) = B owner k := by
        rw [Finset.sum_eq_single d (fun i _ hi => if_neg (hu i hi)) (fun h =>
          (h (Finset.mem_erase.mpr ⟨hdk, Finset.mem_univ _⟩)).elim), if_pos hd]
      rw [if_neg (hu k (fun hk => hdk hk.symm)), if_neg hs, hz, zero_add, add_zero]
  · have hn (i : Fin (r + 2)) : n owner i ≠ m + 1 := fun he => h ⟨i, he⟩
    have hs (i : Fin (r + 2)) : n owner i < m + 1 := lt_of_le_of_ne (hlen i) (hn i)
    simp [hn, hs]

private theorem ordinarySiblingArity_le
    (lam δ : ℝ) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hsmall : lam * δ ≤ 1) :
    (∑' r : ℕ, ENNReal.ofReal
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) *
      ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
      ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal δ ^ r) ≤ ENNReal.ofReal (lam / 2) := by
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (lam / 4 * (1 / 2 : ℝ) ^ r) := by
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hδ]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpow : (lam * δ) ^ r ≤ 1 := pow_le_one₀ (mul_nonneg hlam hδ) hsmall
      calc
        _ = (lam / 4 * (1 / 2 : ℝ) ^ r) * (lam * δ) ^ r := by
          have hs : (1 / 2 : ℝ) ^ (r + 2) = (1 / 2 : ℝ) ^ r / 4 := by
            rw [pow_add]
            ring
          rw [hs, pow_succ, mul_pow]
          push_cast
          field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hpow
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (show 0 ≤ lam / 4 by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ENNReal)⁻¹ := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_left, hhalf,
        ENNReal.tsum_geometric_two, show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Sum the inherited full-word allocations whose selected mark is on
an ordinary sibling. Summing over the marked and sourced slots cancels
both arity denominators in the original coefficient. -/
theorem packet9_fieldFullWordOrdinaryBranchSeries_le_of_switchProducts
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (s c₁ cΓ θ δ : ℝ)
    (T V : ENNReal) (hs : 0 ≤ s) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hδ : 0 ≤ δ) (hsmall : (c₁ / cΓ) * δ ≤ 1)
    (B : ∀ r, (Fin (first :: rest).length → Fin (r + 2)) → Fin (r + 2) → ENNReal)
    (hB : ∀ r owner k d, d ≠ k → (item5AllocationSlots owner d).length = (first :: rest).length →
      B r owner k ≤ T * V * ENNReal.ofReal δ ^ r) :
    let word := first :: rest
    let C {r : ℕ} (owner : Fin word.length → Fin (r + 2)) :=
      let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
      (2 : ℝ) ^ ((word.length : ℝ) - 2) * (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) *
        s ^ (-(2 * θ * (p : ℝ))) * item5InheritedAllocationFactor word owner
    let w (r : ℕ) := ENNReal.ofReal
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
    (∑' r, w r * ∑ k : Fin (r + 2), ∑ d ∈ Finset.univ.erase k,
      ∑ owner, (if (item5AllocationSlots owner d).length = word.length then ENNReal.ofReal (C owner)
        else 0) * B r owner k) ≤ T * V * ENNReal.ofReal ((c₁ / cΓ) / 2) := by
  intro word C w
  have halloc (r : ℕ) (d : Fin (r + 2)) :
      (∑ owner, if (item5AllocationSlots owner d).length = word.length then ENNReal.ofReal (C owner)
        else 0) = ENNReal.ofReal (1 / 4 : ℝ) := by
    let f (owner : Fin word.length → Fin (r + 2)) :=
      if (item5AllocationSlots owner d).length = word.length then C owner else 0
    have hf (owner) : 0 ≤ f owner := by
      unfold f
      split
      · unfold C item5InheritedAllocationFactor
        positivity
      · rfl
    rw [← packet9_fieldTested_fullAllocation_sum first rest d s c₁ cΓ θ]
    change _ = ENNReal.ofReal (∑ owner, f owner)
    rw [ENNReal.ofReal_sum_of_nonneg (fun owner _ => hf owner)]
    exact Finset.sum_congr rfl fun owner _ => by
      by_cases h : (item5AllocationSlots owner d).length = word.length <;> simp [f, h]
  have hterm (r : ℕ) (k d : Fin (r + 2)) (hdk : d ∈ Finset.univ.erase k) :
      (∑ owner, (if (item5AllocationSlots owner d).length = word.length then ENNReal.ofReal (C owner)
        else 0) * B r owner k) ≤ ENNReal.ofReal (1 / 4 : ℝ) * (T * V * ENNReal.ofReal δ ^ r) := by
    rw [← halloc r d, Finset.sum_mul]
    refine Finset.sum_le_sum fun owner _ => ?_
    by_cases h : (item5AllocationSlots owner d).length = word.length
    · rw [ite_eq_left h]
      exact mul_le_mul' le_rfl (hB r owner k d (Finset.ne_of_mem_erase hdk) h)
    · simp [h]
  calc
    _ ≤ ∑' r : ℕ, w r * ∑ k : Fin (r + 2), ∑ d ∈ Finset.univ.erase k,
        ENNReal.ofReal (1 / 4 : ℝ) * (T * V * ENNReal.ofReal δ ^ r) :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ =>
        Finset.sum_le_sum fun d hdk => hterm r k d hdk)
    _ = T * V * ∑' r : ℕ, w r * ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal δ ^ r := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, show r + 2 - 1 = r + 1 by omega, nsmul_eq_mul]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (ordinarySiblingArity_le _ _ (div_nonneg h₁.le hΓ.le) hδ hsmall)

/-- Sum the strict-subword case after the child products have paid the
parent pins and the marked switch. The remaining arity factor is a
polynomial times a geometric sequence at the common ordinary reserve. -/
theorem packet9_fieldStrictBranchSeries_le_of_switchProducts
    {m : ℕ} (word : SourceWord) (hw : word.length = m + 1)
    (s c₁ cΓ θ δ : ℝ) (T : ENNReal)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hsmall : (c₁ / cΓ) * δ ≤ 1)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → ENNReal) :
    let p r (owner : Fin (m + 1) → Fin (r + 2)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
    let S r (owner : Fin (m + 1) → Fin (r + 2)) :=
      ∀ i, (item5AllocationSlots owner i).length < m + 1
    let C r (owner : Fin (m + 1) → Fin (r + 2)) :=
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
        (cΓ / c₁) ^ ((1 - θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ)))) *
      (ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)))
    (∀ r owner k, S r owner →
      ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ)))) * B r owner k ≤
        T * ENNReal.ofReal (δ ^ inheritedOrdinaryCount owner k k)) →
    (∑' r, ∑ k : Fin (r + 2), ∑ owner : Fin (m + 1) → Fin (r + 2),
      if S r owner then C r owner * B r owner k else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) * (max 1 (cΓ / c₁)) ^ (m + 1)) *
        (T * (ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (word.length + 1)) *
          ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r))) := by
  intro p S C hB
  let lam := c₁ / cΓ
  let ratio := cΓ / c₁
  let K := ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) * (max 1 ratio) ^ (m + 1))
  let F r (owner : Fin (m + 1) → Fin (r + 2)) := ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ))))
  let U r (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2)) :=
    if S r owner then F r owner * B r owner k else 0
  let G r (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2)) (_ : Bool) i :=
    if i = k then U r owner k else 1
  have gprod r owner k t : (∏ i, G r owner k t i) = U r owner k := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : (∏ i ∈ Finset.univ.erase k, G r owner k t i) = 1 :=
      Finset.prod_eq_one fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
    rw [hrest, mul_one]
    exact ite_eq_left rfl
  have hg r owner k (d : Fin (r + 2)) (_ : (item5AllocationSlots owner k).length < m + 1) :
      (∏ i, G r owner k false i) ≤ T * 1 * ENNReal.ofReal (δ ^ inheritedOrdinaryCount owner k d) := by
    rw [gprod r owner k false, mul_one]
    by_cases h : S r owner
    · have hc : inheritedOrdinaryCount owner k d ≤ inheritedOrdinaryCount owner k k := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨hm, hk, _, hz⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hm, hk, hk, hz⟩
      refine (ite_eq_left h).le.trans ((hB r owner k h).trans ?_)
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hδ hδ' hc))
    · rw [show U r owner k = 0 from ite_eq_right h]
      exact zero_le
  have hseries := inheritedLowerOrderSeries_le_of_childProducts word hw lam δ false
    (div_nonneg h₁.le hΓ.le) hδ hδ' hsmall T 1 G
    (by simpa only [Bool.false_eq_true, ite_false] using hg)
  have hratio : 0 ≤ ratio := div_nonneg hΓ.le h₁.le
  have hK r (owner : Fin (m + 1) → Fin (r + 2)) :
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
        ratio ^ ((1 - θ) * (p r owner : ℝ))) ≤ K := by
    let e : {i : Fin (r + 2) // i ≠ owner 0} ↪ Fin (r + 2) := ⟨Subtype.val, Subtype.val_injective⟩
    let I := Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} => i.val ∈ Set.range owner)
    have hI : I.map e ⊆ Finset.univ.image owner := by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩
    have hp : p r owner ≤ m + 1 := by
      change I.card ≤ _
      rw [← Finset.card_map e (s := I)]
      exact (Finset.card_le_card hI).trans (Finset.card_image_le.trans_eq (by simp))
    have hp' : (p r owner : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hp
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ ≤ (max 1 ratio) ^ ((1 - θ) * (p r owner : ℝ)) :=
        Real.rpow_le_rpow hratio (le_max_right ..)
          (mul_nonneg (sub_nonneg.mpr hθ') (Nat.cast_nonneg _))
      _ ≤ (max 1 ratio) ^ (((m + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left ..)
          ((mul_le_of_le_one_left (by positivity) (by linarith)).trans hp')
      _ = _ := Real.rpow_natCast _ _
  refine le_trans ?_ (mul_le_mul' le_rfl (by simpa only [mul_one] using hseries))
  unfold inheritedLowerOrderSeries inheritedBranchSeries
  simp only [← ENNReal.tsum_mul_left, Bool.false_eq_true, ite_false, tsum_fintype, Finset.mul_sum]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun owner _ => Finset.sum_le_sum fun k _ => ?_
  by_cases h : S r owner
  · rw [ite_eq_left h]
    simp only [h k, ite_true, gprod, U, h, show r + 1 + 1 = r + 2 by omega]
    have he : 0 ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
        ratio ^ ((1 - θ) * (p r owner : ℝ)) := by positivity
    unfold C
    rw [ENNReal.ofReal_mul he]
    calc
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
        ratio ^ ((1 - θ) * (p r owner : ℝ)))) *
        ((ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
          ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))) *
          (F r owner * B r owner k)) := by unfold F lam ratio; ac_rfl
      _ ≤ _ := mul_le_mul' (hK r owner) le_rfl
      _ = _ := by simp only [K, ratio, Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right h]
    exact zero_le

/-- Sum the three disjoint allocation classes with their respective
switch bounds. The full-word marked contribution is contractive,
while the other two terms are forcing terms in the marked cap. -/
theorem packet9_inheritedAritySeries_le_of_switchProducts
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (s c₁ cΓ θ δ : ℝ) (Tm Tu V H : ENNReal)
    (hs : 0 ≤ s) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hsmall : (c₁ / cΓ) * δ ≤ 1)
    (B : ∀ r, (Fin (rest.length + 1) → Fin (r + 2)) → Fin (r + 2) → ENNReal)
    (hFull : ∀ r owner k, (item5AllocationSlots owner k).length = rest.length + 1 →
      B r owner k ≤ Tm * ENNReal.ofReal δ ^ (r + 1))
    (hSibling : ∀ r owner k d, d ≠ k → (item5AllocationSlots owner d).length = rest.length + 1 →
      B r owner k ≤ Tu * V * ENNReal.ofReal δ ^ r) :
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
    (∀ r owner k, (∀ i, (item5AllocationSlots owner i).length < n) →
      ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ)))) * B r owner k ≤
        H * ENNReal.ofReal (δ ^ inheritedOrdinaryCount owner k k)) →
    (∑' r, w r * ∑ k : Fin (r + 2), ∑ owner : Fin n → Fin (r + 2), ENNReal.ofReal (C r owner) * B r owner k) ≤
      (Tm * ENNReal.ofReal ((c₁ / cΓ) * δ / 2) + Tu * V * ENNReal.ofReal ((c₁ / cΓ) / 2)) +
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ / c₁)) ^ n) *
        (H * (ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (n + 1)) *
          ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r))) := by
  intro word n p C w hStrict
  let mark r (k : Fin (r + 2)) (owner : Fin n → Fin (r + 2)) :=
    if (item5AllocationSlots owner k).length = n then ENNReal.ofReal (C r owner) else 0
  let exactRow r (k : Fin (r + 2)) (owner : Fin n → Fin (r + 2)) :=
    ENNReal.ofReal (C r owner) * B r owner k
  let full := ∑' r, w r * ∑ k, ∑ owner, mark r k owner * B r owner k
  let sibling := ∑' r, w r * ∑ k, ∑ d ∈ Finset.univ.erase k, ∑ owner, mark r d owner * B r owner k
  let strict := ∑' r, w r * ∑ k, ∑ owner, if ∀ i, (item5AllocationSlots owner i).length < n then
    exactRow r k owner else 0
  have hexact : (∑' r, w r * ∑ k, ∑ owner, exactRow r k owner) = full + sibling + strict := by
    unfold full sibling strict
    simp only [← ENNReal.tsum_add, ← mul_add]
    refine tsum_congr fun r => congrArg (w r * ·) ?_
    refine (packet9_inheritedAllocation_sum_full_mark_add_full_sibling_add_strict (fun owner k => exactRow r k owner)).trans ?_
    simp only [mark, exactRow, n, ite_mul, zero_mul]
  have hfull : full ≤ Tm * ENNReal.ofReal ((c₁ / cΓ) * δ / 2) := by
    have ht := packet9_fieldFullOrderBranchSeries_le first rest s c₁ cΓ θ δ Tm hs h₁ hΓ hδ hsmall
    have hhalf (r : ℕ) : ((2 : ℝ) ^ (r + 2))⁻¹ = (1 / 2 : ℝ) ^ (r + 2) := by
      rw [← inv_pow]
      norm_num
    refine le_trans ?_ (by simpa only [hhalf, Nat.cast_add, Nat.cast_one] using ht)
    refine ENNReal.tsum_le_tsum fun r => mul_le_mul' ?_ ?_
    · simp only [w, Nat.cast_add, Nat.cast_one, le_refl]
    · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun owner _ => ?_
      by_cases hk : (item5AllocationSlots owner k).length = rest.length + 1
      · simp only [mark, n, List.length_cons, hk, ite_true]
        exact mul_le_mul' le_rfl (hFull r owner k hk)
      · simp only [mark, n, List.length_cons, hk, ite_false, zero_mul, zero_le]
  have hSib := packet9_fieldFullWordOrdinaryBranchSeries_le_of_switchProducts
    first rest s c₁ cΓ θ δ Tu V hs h₁ hΓ hδ hsmall B hSibling
  have hstr := packet9_fieldStrictBranchSeries_le_of_switchProducts
    word (show word.length = n from rfl) s c₁ cΓ θ δ H h₁ hΓ hθ hθ' hδ hδ' hsmall B hStrict
  have hstr' : strict ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ / c₁)) ^ n) *
        (H * (ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (n + 1)) *
          ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r))) := by
    refine le_trans ?_ hstr
    simp only [strict, Finset.mul_sum]
    refine ENNReal.tsum_le_tsum fun r => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun owner _ => ?_
    by_cases ho : ∀ i, (item5AllocationSlots owner i).length < rest.length + 1
    · simp only [n, word, List.length_cons, ho, forall_const, ite_true, exactRow,
        Fin.cast_eq_self, Function.comp_id]
      have he : 0 ≤ (2 : ℝ) ^ ((n : ℝ) - 2) * (cΓ / c₁) ^ ((1 - θ) * (p r owner : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hΓ.le h₁.le) _)
      have hpin : 0 ≤ s ^ (-(2 * θ * (p r owner : ℝ))) := Real.rpow_nonneg hs _
      unfold C
      rw [ENNReal.ofReal_mul (mul_nonneg he hpin), ENNReal.ofReal_mul he]
      unfold w
      apply le_of_eq
      simp only [Nat.cast_add, Nat.cast_one]
      ac_rfl
    · simp only [n, ho, ite_false, mul_zero, zero_le]
  exact hexact.le.trans (add_le_add (add_le_add hfull hSib) hstr')

end TiltedIsing.Impl.RG.Weak51
end
