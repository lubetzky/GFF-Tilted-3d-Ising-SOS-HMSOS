-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentBudget

import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity
import Mathlib.Tactic

/-! # The ordinary marked child in the inherited branch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem ordinaryMemory_le (j : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    activities j (1 / 4) Q (fun t => Q * decay (1 / 32) ^ t) ≤
      Q * (1 + (1 - decay (1 / 4) / decay (1 / 32))⁻¹) * decay (1 / 32) ^ j := by
  let r := decay (1 / 4)
  let t := decay (1 / 32)
  have hr := decay_pos (1 / 4)
  have ht := decay_pos (1 / 32)
  have hrt : r < t := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  unfold activities
  simp only [Packet3.memory, ← decay_pow, Nat.sub_zero]
  change Q * r ^ j + (∑ k ∈ Finset.range (j + 1), r ^ (j - k) * (Q * t ^ k)) ≤ _
  have hsum :
      (∑ k ∈ Finset.range (j + 1), r ^ (j - k) * (Q * t ^ k)) =
        Q * ∑ k ∈ Finset.range (j + 1), r ^ (j - k) * t ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrt.le _) hQ)
      (mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le hr.le ht hrt j) hQ)).trans_eq
    (by change Q * t ^ j + Q * ((1 - r / t)⁻¹ * t ^ j) = _; ring)

/-- An empty selected child takes its variation from the ordinary
chronological predecessor. This bound sums all switches strictly before
the current shell, including the initial endpoint. -/
theorem packet9_inheritedOrdinaryChild_sum_le_of_commonPredecessors
    {D : KernelChart} {r : ℕ} (k : Fin r)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    {δ a₀ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1)) :
    let X := P.toPrimitive
    let Z := Q.toPrimitive
    let s := infraredScale D.shell (j + 1)
    let left (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Z t.val)
    let right (u : Option (Fin (j + 1))) := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    (∑ u, inheritedEmptyChildBudget (left u) (right u) j F κ τ b (M * s) (fun _ => True) k k) ≤
      ENNReal.ofReal (B₀ * (a₀ * (1 + (1 - decay (1 / 4) / decay (1 / 32))⁻¹) * decay (1 / 32) ^ j)) := by
  intro X Z s left right
  let a (i : ℕ) := a₀ * decay (1 / 32) ^ i
  let f (u : Option (Fin (j + 1))) :=
    u.elim a₀ (a ∘ Fin.val) * memory (1 / 4) j (u.elim 0 Fin.val)
  have hact (u : Option (Fin (j + 1))) : 0 ≤ u.elim a₀ (a ∘ Fin.val) := by
    cases u
    · exact ha₀
    · exact mul_nonneg ha₀ (pow_nonneg (decay_pos _).le _)
  have hsum : (∑ u, f u) = activities j (1 / 4) a₀ a := by
    rw [Fintype.sum_option]
    unfold activities
    congr 1
    change (∑ i : Fin (j + 1), a i.val * memory (1 / 4) j i.val) = _
    refine (Fin.sum_univ_eq_sum_range (fun n => a n * memory (1 / 4) j n) (j + 1)).trans ?_
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have noTags (V : Item5PrescribedExpansion D) :
      V.OrdinaryEndpointBudget κWide (2 * b) (j + 1) ∅ 1 := by
    simp [Item5PrescribedExpansion.OrdinaryEndpointBudget]
  have hrow (u : Option (Fin (j + 1))) :
      inheritedEmptyChildBudget (left u) (right u) j F κ τ b (M * s) (fun _ => True) k k ≤
        ENNReal.ofReal (B₀ * f u) := by
    let birth := u.map Fin.val
    have hj : birth.getD 0 ≤ j := by
      cases u with
      | none => exact Nat.zero_le _
      | some t => exact Nat.le_of_lt_succ t.isLt
    have h := (hCommon P Q (j + 1) F ∅ hδ hδε zero_le_one le_rfl hP hQ hD
      (noTags P) (noTags Q) birth j hj (Nat.le_succ _) false).2.1
    have hmem : memory (1 / 4) (j + 1) (u.elim 0 Fin.val) ≤
        memory (1 / 4) j (u.elim 0 Fin.val) := by
      unfold memory
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ j) _) (by norm_num)
    have hcut : inheritedEmptyChildBudget (left u) (right u) j F κ τ b (M * s) (fun _ => True) k k ≤
        ENNReal.ofReal (B₀ * u.elim a₀ (a ∘ Fin.val) * memory (1 / 4) (j + 1) (u.elim 0 Fin.val)) := by
      unfold inheritedEmptyChildBudget Item5PrimitivePrefix.inheritedOrdinaryRegularRows
      cases u <;> simpa only [birth, left, right, X, Z, a, Option.map_none, Option.map_some,
        Option.elim_none, Option.elim_some, Option.getD_none, Option.getD_some, Function.comp_apply,
        Bool.false_eq_true, false_implies, ite_false, ne_eq, eq_self, ite_true, not_true_eq_false,
        false_and, add_zero, mul_one, mul_assoc] using h
    refine hcut.trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [f, mul_assoc] using mul_le_mul_of_nonneg_left hmem (mul_nonneg hB₀ (hact u))
  refine (Finset.sum_le_sum fun u _ => hrow u).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => mul_nonneg hB₀ (mul_nonneg (hact u) (by
    unfold memory
    positivity))), ← Finset.mul_sum, hsum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ordinaryMemory_le j ha₀) hB₀)

/-- In the full-word allocation with an ordinary mark, the one sourced
sibling keeps its uniform incoming cap. The switch sum charges the marked
ordinary child once, with an ordinary factor for each remaining child. -/
theorem packet9_fullWordSiblingProduct_sum_le_of_commonPredecessors
    {D : KernelChart} {r : ℕ} (k d : Fin (r + 2)) (hdk : d ≠ k)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    {δ a₀ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (B : Option (Fin (j + 1)) → Fin (r + 2) → ENNReal) (T δOrd : ENNReal) :
    let X := P.toPrimitive
    let Z := Q.toPrimitive
    let s := infraredScale D.shell (j + 1)
    let left (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Z t.val)
    let right (u : Option (Fin (j + 1))) := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    let ordinary u :=
      inheritedEmptyChildBudget (left u) (right u) j F κ τ b (M * s) (fun _ => True) k k
    (∀ u, B u k ≤ ordinary u) →
    (∀ u, B u d ≤ T) →
    (∀ u i, i ≠ k → i ≠ d → B u i ≤ δOrd) →
    (∑ u, ∏ i, B u i) ≤ T * δOrd ^ r *
      ENNReal.ofReal (B₀ * (a₀ * (1 + (1 - decay (1 / 4) / decay (1 / 32))⁻¹) * decay (1 / 32) ^ j)) := by
  intro X Z s left right ordinary hk hd hother
  let I := (Finset.univ.erase k).erase d
  have hmem : d ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hdk, Finset.mem_univ _⟩
  have hcard : I.card = r := by
    unfold I
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp
  have hprod u : (∏ i, B u i) ≤ T * δOrd ^ r * ordinary u := by
    have hI : (∏ i ∈ I, B u i) ≤ δOrd ^ r := by
      refine (Finset.prod_le_prod (g := fun _ => δOrd) (fun i hi => ?_)).trans_eq ?_
      · exact hother u i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
          (Finset.ne_of_mem_erase hi)
      · rw [Finset.prod_const, hcard]
    calc
      _ = ((∏ i ∈ I, B u i) * B u d) * B u k := by
        unfold I
        rw [Finset.prod_erase_mul _ _ hmem, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      _ ≤ (δOrd ^ r * T) * ordinary u := mul_le_mul' (mul_le_mul' hI (hd u)) (hk u)
      _ = _ := by rw [mul_comm (δOrd ^ r) T]
  refine (Finset.sum_le_sum (fun u _ => hprod u)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_right
    (packet9_inheritedOrdinaryChild_sum_le_of_commonPredecessors k hCommon P Q j F hδ hδε ha₀
      hB₀ hP hQ hD) _

end TiltedIsing.Impl.RG.Weak51
end
