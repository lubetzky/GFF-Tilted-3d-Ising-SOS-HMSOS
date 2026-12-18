-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSuffixMass
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioBudget
import Mathlib.Tactic

/-! # Summing the line marks born before observation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem lineMemory_sum_le (j : ℕ) :
    let b := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    let C := 1 + (1 - (1 / 4 : ℝ) / b)⁻¹ + (1 - (1 / 2 : ℝ) / b)⁻¹
    (∑ k ∈ Finset.range j, radius (k + 1) ^ 2 * memory (3 / 4) (j + 1) (k + 1)) ≤
      C * memory (1 / 2) (j + 1) 0 := by
  intro b C
  have hmem (k : ℕ) : 0 ≤ memory (3 / 4) (j + 1) k := by unfold memory; positivity
  calc
    _ ≤ ∑ k ∈ Finset.range (j + 1), radius (k + 1) ^ 2 * memory (3 / 4) (j + 1) (k + 1) := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hmem _))
    _ ≤ preparedParentDefectMemory (j + 1) := by
      unfold preparedParentDefectMemory
      rw [Finset.sum_range_succ' (fun k => if k = 0 then 0 else
        memory (3 / 4) (j + 1) k * radius k ^ 2)]
      simp only [Nat.succ_ne_zero, ite_false, ite_true, eq_self, add_zero, mul_comm]
      exact le_add_of_nonneg_left (hmem 0)
    _ ≤ _ := (le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hmem k) (innerDefect_radius_pos k).le))).trans
        (printedFixedRatio_memoryBudget_le (j + 1))

/-- At a positive observation shell, the absolute scalar and quartic
readout masses of all earlier folded line births have half-power decay.
The sum uses the actual ordered descendants of each adjacent pair of
line cuts at the same fresh cut and common prescribed ratios. -/
theorem printedFixedRatioFoldedLineCut_inheritedReadoutMass (D : InfraredShellData) :
    ∃ C Q ε : ℝ, 0 < C ∧ 0 < Q ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ (fresh j : ℕ),
        let l := j + 1
        let s := infraredScale D l
        let N (k : ℕ) :=
          let R := printedFixedRatioFoldedLineCut_sides D a w z fresh k l
          let M := printedFixedRatioFoldedLineCut_descendants D a w z fresh k (j - (k + 1))
          printedFixedRatioTerminalMarks (printedFixedRatioReceivingPair D w z l) R.2.1 R.2.2 M.2
        (∑ k ∈ Finset.range j, ∑' i, ENNReal.ofReal (((N k i).localReadout (s / 2)).magnitude : ℝ)) ≤
          ENNReal.ofReal (C * η * memory (1 / 2) l 0) ∧
        (∑ k ∈ Finset.range j, ∑' i, ENNReal.ofReal ‖((N k i).localReadout (s / 2)).quartic‖) ≤
          ENNReal.ofReal (Q * η ^ 2 * memory (1 / 2) l 0) := by
  obtain ⟨cap, hc, H⟩ := printedFixedRatioFoldedLineCut_suffixMass D
  obtain ⟨b₀, _, H⟩ := H cap hc le_rfl
  obtain ⟨_, _, A, Q, ε, _, _, hA, hQ, hε, H⟩ := H b₀ le_rfl
  let b := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let C := 1 + (1 - (1 / 4 : ℝ) / b)⁻¹ + (1 - (1 / 2 : ℝ) / b)⁻¹
  have hb : (1 / 2 : ℝ) < b := by
    have h : (1 / 2 : ℝ) = (2 : ℝ)^(-(1 : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    rw [h]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hC : 0 < C := by
    have hd (a : ℝ) (ha : a ≤ 1 / 2) : 0 ≤ (1 - a / b)⁻¹ := by
      have hp := (by norm_num : (0 : ℝ) < 1 / 2).trans hb
      exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one₀ hp).mpr (ha.trans hb.le)))
    dsimp only [C]
    linarith only [hd (1 / 4) (by norm_num), hd (1 / 2) le_rfl]
  refine ⟨A * C, Q * C, ε, mul_pos hA hC, mul_pos hQ hC, hε, ?_⟩
  intro η hη hηε a w z ha hw hz fresh j l s N
  let m (k : ℕ) := radius (k + 1) ^ 2 * memory (3 / 4) l (k + 1)
  have hm (k : ℕ) : 0 ≤ m k := by dsimp only [m, memory]; positivity
  have Hk (k : ℕ) (hk : k ∈ Finset.range j) :
      (∑' i, ENNReal.ofReal (((N k i).localReadout (s / 2)).magnitude : ℝ)) ≤
        ENNReal.ofReal (A * η * m k) ∧
      (∑' i, ENNReal.ofReal ‖((N k i).localReadout (s / 2)).quartic‖) ≤
        ENNReal.ofReal (Q * η ^ 2 * m k) := by
    have hl : k + 2 + (j - (k + 1)) = l := by
      have hh := Finset.mem_range.mp hk
      dsimp only [l]
      omega
    have hh := (H η hη hηε a w z ha hw hz fresh k (j - (k + 1))).2.2
    rw [hl] at hh
    exact hh
  have hsum (B : ℝ) (hB : 0 ≤ B) :
      (∑ k ∈ Finset.range j, ENNReal.ofReal (B * m k)) ≤
        ENNReal.ofReal (B * (C * memory (1 / 2) l 0)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hB (hm k)), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (lineMemory_sum_le j) hB)
  refine ⟨(Finset.sum_le_sum (fun k hk => (Hk k hk).1)).trans ((hsum _ (mul_nonneg hA.le hη)).trans_eq ?_),
    (Finset.sum_le_sum (fun k hk => (Hk k hk).2)).trans ((hsum _ (mul_nonneg hQ.le (sq_nonneg η))).trans_eq ?_)⟩
  all_goals congr 1; ring

private theorem lineRadius_sq_le_halfMemory (l : ℕ) :
    radius l ^ 2 ≤ memory (1 / 2) l 0 := by
  unfold radius memory
  rw [Nat.sub_zero, inv_pow, ← pow_mul, ← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) l]

/-- The total absolute readout mass of the line replacement, including
the line at the observation shell. The ordinary families in every summand
are the actual adjacent cuts at common prescribed ratios. -/
theorem printedFixedRatioFoldedLineCut_readoutMass (D : InfraredShellData) :
    ∃ C Q ε : ℝ, 0 < C ∧ 0 < Q ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ (fresh j : ℕ),
        let l := j + 1
        let s := infraredScale D l
        let N (k : ℕ) :=
          let R := printedFixedRatioFoldedLineCut_sides D a w z fresh k l
          let M := printedFixedRatioFoldedLineCut_descendants D a w z fresh k (j - (k + 1))
          printedFixedRatioTerminalMarks (printedFixedRatioReceivingPair D w z l) R.2.1 R.2.2 M.2
        let B := printedFixedRatioFoldedLineCut_mark D a w z fresh j 1
        ((∑ k ∈ Finset.range j, ∑' i, ENNReal.ofReal (((N k i).localReadout (s / 2)).magnitude : ℝ)) +
          (∑' i, ENNReal.ofReal (((B i).localReadout (s / 2)).magnitude : ℝ))) ≤
          ENNReal.ofReal (C * η * memory (1 / 2) l 0) ∧
        ((∑ k ∈ Finset.range j, ∑' i, ENNReal.ofReal ‖((N k i).localReadout (s / 2)).quartic‖) +
          (∑' i, ENNReal.ofReal ‖((B i).localReadout (s / 2)).quartic‖)) ≤
          ENNReal.ofReal (Q * η ^ 2 * memory (1 / 2) l 0) := by
  obtain ⟨A₀, Q₀, ε₀, hA₀, hQ₀, hε₀, H₀⟩ := printedFixedRatioFoldedLineCut_inheritedReadoutMass D
  obtain ⟨cap, hc, H⟩ := printedFixedRatioFoldedLineCut_birthMass D
  obtain ⟨b, _, H⟩ := H cap hc le_rfl
  obtain ⟨A₁, Q₁, ε₁, hA₁, hQ₁, hε₁, H₁⟩ := H b le_rfl
  refine ⟨A₀ + A₁, Q₀ + Q₁, min ε₀ ε₁, by positivity, by positivity, lt_min hε₀ hε₁, ?_⟩
  intro η hη hε a w z ha hw hz fresh j l s N B
  obtain ⟨h₀, h₁⟩ := H₀ η hη (hε.trans (min_le_left _ _)) a w z ha hw hz fresh j
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  obtain ⟨_, _, _, _, h₂, h₃⟩ :=
    H₁ η hη (hε.trans (min_le_right _ _)) a w z ha hw hz fresh j 1 hOne
  rw [infraredScale_succ D (j + 1)] at h₂ h₃
  let m := memory (1 / 2) l 0
  have hm : 0 ≤ m := by dsimp only [m, memory]; positivity
  have h (c : ℝ) (hc : 0 ≤ c) :
      ENNReal.ofReal (c * radius l ^ 2) ≤ ENNReal.ofReal (c * m) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (lineRadius_sq_le_halfMemory l) hc)
  refine ⟨(add_le_add h₀ (h₂.trans (h _ (mul_nonneg hA₁.le hη)))).trans_eq ?_,
    (add_le_add h₁ (h₃.trans (h _ (mul_nonneg hQ₁.le (sq_nonneg η))))).trans_eq ?_⟩
  all_goals
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
