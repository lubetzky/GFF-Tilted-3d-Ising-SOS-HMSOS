-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumColourCarry
import Mathlib.Tactic

/-! # Complete incoming mass for the carried vacuum difference -/

public section

namespace TiltedIsing.Impl.Transfer

open scoped Classical

private theorem vacuumCarry_prod_one {r : ℕ} (i : Fin (r + 1)) (a m : ℝ) :
    (∏ j : Fin (r + 1), if j = i then a else m) = a * m ^ r := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  congr 1
  calc
    _ = ∏ _j ∈ Finset.univ.erase i, m :=
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]

private theorem vacuumCarry_prod_two {r : ℕ} (i k : Fin (r + 1)) (hik : k ≠ i) (a b m : ℝ) :
    (∏ j : Fin (r + 1), if j = i then a else if j = k then b else m) =
      a * b * m ^ (r - 1) := by
  classical
  have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hk]
  simp only [ite_eq_right hik]
  rw [← mul_assoc]
  congr 1
  calc
    _ = ∏ _j ∈ (Finset.univ.erase i).erase k, m := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)),
        ite_eq_right (Finset.ne_of_mem_erase hj)]
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hk,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

set_option backward.isDefEq.respectTransparency false in
/-- Sum all complete child profiles with at least one marked vertex.
A marked replacement consumes its own absolute mass. An ordinary
replacement keeps an independently marked child in the product, so its
coefficient is proportional to the marked background mass
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumCarryProfiles_le {I : Type*} [Fintype I]
    (mark : I → Bool) (mass defect : I → ℝ)
    (hmass : ∀ p, 0 ≤ mass p) (hdefect : ∀ p, 0 ≤ defect p) {r : ℕ} :
    let d₁ p := if mark p then defect p else 0
    let d₀ p := if mark p then 0 else defect p
    let m₁ p := if mark p then mass p else 0
    let M := ∑ p, mass p
    let r₁ := ((r + 1 : ℕ) : ℝ)
    (∑ p : Fin (r + 1) → I with ∃ i, mark (p i),
      ∑ i, ∏ j, if j = i then defect (p j) else mass (p j)) ≤
      r₁ * ((∑ p, d₁ p) * M ^ r + (r : ℝ) * ((∑ p, d₀ p) * (∑ p, m₁ p) * M ^ (r - 1))) := by
  classical
  intro d₁ d₀ m₁ M r₁
  let F (i j : Fin (r + 1)) (p : I) := if j = i then d₁ p else mass p
  let G (i k j : Fin (r + 1)) (p : I) := if j = i then d₀ p else if j = k then m₁ p else mass p
  let first (p : Fin (r + 1) → I) (i : Fin (r + 1)) := ∏ j, F i j (p j)
  let second (p : Fin (r + 1) → I) (i k : Fin (r + 1)) := ∏ j, G i k j (p j)
  have hFirst p i : 0 ≤ first p i := by
    apply Finset.prod_nonneg
    intro j _
    dsimp only [F, d₁]
    split_ifs <;> first | exact hmass _ | exact hdefect _ | exact le_rfl
  have hSecond p i k : 0 ≤ second p i k := by
    apply Finset.prod_nonneg
    intro j _
    dsimp only [G, d₀, m₁]
    split_ifs <;> first | exact hmass _ | exact hdefect _ | exact le_rfl
  have hPoint (p : Fin (r + 1) → I) (hp : ∃ k, mark (p k)) (i : Fin (r + 1)) :
      (∏ j, if j = i then defect (p j) else mass (p j)) ≤
        first p i + ∑ k ∈ Finset.univ.erase i, second p i k := by
    by_cases hi : mark (p i)
    · have hEq : (∏ j, if j = i then defect (p j) else mass (p j)) = first p i := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hji : j = i
        · subst j
          simp [F, d₁, hi]
        · simp [F, hji]
      rw [hEq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hSecond p i k)
    · obtain ⟨k, hk⟩ := hp
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      have hEq : (∏ j, if j = i then defect (p j) else mass (p j)) = second p i k := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hji : j = i
        · subst j
          simp [G, d₀, hi]
        · by_cases hjk : j = k
          · subst j
            simp [G, m₁, hki, hk]
          · simp [G, hji, hjk]
      rw [hEq]
      exact (Finset.single_le_sum (fun j _ => hSecond p i j)
        (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).trans
          (le_add_of_nonneg_left (hFirst p i))
  have hSumFirst (i : Fin (r + 1)) : (∑ p, first p i) = (∑ p, d₁ p) * M ^ r := by
    change (∑ p : Fin (r + 1) → I, ∏ j, F i j (p j)) = _
    rw [← Fintype.prod_sum]
    refine (Finset.prod_congr rfl fun j _ => ?_).trans (vacuumCarry_prod_one i _ M)
    dsimp only [F]
    split_ifs <;> rfl
  have hSumSecond (i k : Fin (r + 1)) (hki : k ∈ Finset.univ.erase i) :
      (∑ p, second p i k) = (∑ p, d₀ p) * (∑ p, m₁ p) * M ^ (r - 1) := by
    change (∑ p : Fin (r + 1) → I, ∏ j, G i k j (p j)) = _
    rw [← Fintype.prod_sum]
    refine (Finset.prod_congr rfl fun j _ => ?_).trans
      (vacuumCarry_prod_two i k (Finset.ne_of_mem_erase hki) _ _ M)
    dsimp only [G]
    split_ifs <;> rfl
  have hEach (i : Fin (r + 1)) :
      (∑ p : Fin (r + 1) → I, (first p i + ∑ k ∈ Finset.univ.erase i, second p i k)) =
        (∑ p, d₁ p) * M ^ r + (r : ℝ) * ((∑ p, d₀ p) * (∑ p, m₁ p) * M ^ (r - 1)) := by
    rw [Finset.sum_add_distrib, hSumFirst i, Finset.sum_comm]
    congr 1
    rw [Finset.sum_congr rfl (fun k hk => hSumSecond i k hk), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ ≤ ∑ p : Fin (r + 1) → I with ∃ i, mark (p i),
        ∑ i, (first p i + ∑ k ∈ Finset.univ.erase i, second p i k) := by
      exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun i _ =>
        hPoint p (Finset.mem_filter.mp hp).2 i
    _ ≤ ∑ p : Fin (r + 1) → I, ∑ i, (first p i + ∑ k ∈ Finset.univ.erase i, second p i k) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p _ _
      exact Finset.sum_nonneg fun i _ =>
        add_nonneg (hFirst p i) (Finset.sum_nonneg fun k _ => hSecond p i k)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r₁]

end TiltedIsing.Impl.Transfer

end
