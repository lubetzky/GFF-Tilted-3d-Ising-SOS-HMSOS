-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Stabilization
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Summing the fixed-lag estimate with its radius reserve -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The lag weight used to form the characteristic series. -/
@[expose] noncomputable def rootRadius : ℝ := decay (1 / 16)

theorem rootRadius_pos : 0 < rootRadius := decay_pos _

theorem rootRadius_lt_one : rootRadius < 1 := decay_lt_one (by norm_num)

theorem halfRate_pos : 0 < decay (1 / 2) := decay_pos _

theorem halfRate_lt_one : decay (1 / 2) < 1 := decay_lt_one (by norm_num)

theorem sourcePath_div_rootRadius : decay (1 / 8) / rootRadius = rootRadius := by
  unfold rootRadius
  rw [decay_div]
  norm_num

theorem memory_div_rootRadius : decay (3 / 4) / rootRadius = decay (11 / 16) := by
  unfold rootRadius
  rw [decay_div]
  norm_num

theorem memory_div_rootRadius_lt_halfRate :
    decay (3 / 4) / rootRadius < decay (1 / 2) := by
  rw [memory_div_rootRadius]
  apply (div_lt_one halfRate_pos).mp
  rw [decay_div]
  exact decay_lt_one (by norm_num)

/-- Outside the available triangle, the whole limiting lag lies within the
same summable majorant used for the errors in the available rows. -/
theorem omittedLag_le {j l : ℕ} (hl : j < l) :
    decay (3 / 4) ^ l ≤ decay (1 / 2) ^ j * decay (1 / 8) ^ l := by
  have hdec : decay (3 / 4) / decay (1 / 8) ≤ decay (1 / 2) := by
    rw [decay_div]
    apply (div_le_one halfRate_pos).mp
    rw [decay_div]
    exact (decay_lt_one (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 8 - 1 / 2)).le
  have hp := pow_le_pow_left₀
    (div_nonneg (decay_pos _).le (decay_pos _).le) hdec l
  rw [div_pow, div_le_iff₀ (pow_pos (decay_pos _) _)] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one halfRate_pos.le halfRate_lt_one.le hl.le) (pow_nonneg (decay_pos _).le _))

/-- For any multiplier of modulus at least `R = 2^(-1/16)`, the
finite characteristic row differs from its limiting series by a half-rate
tail. The proof takes absolute values after the signed lag difference. -/
theorem characteristic_error_le {K : ℕ → ℂ} {m : ℕ → ℂ} (j : ℕ)
    {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) {ρ : ℂ} (hρ : rootRadius ≤ ‖ρ‖)
    (hm : ∀ l, ‖m l‖ ≤ A * η * decay (3 / 4) ^ l)
    (hK : ∀ l ≤ j, ‖K l - m l‖ ≤
      (A * decay (1 / 8) ^ l) * η * decay (1 / 2) ^ j / (1 - decay (1 / 2))) :
    ‖(∑ l ∈ range (j + 1), K l * (ρ⁻¹) ^ l) - (∑' l, m l * (ρ⁻¹) ^ l)‖ ≤
      (A / ((1 - decay (1 / 2)) * (1 - rootRadius))) * η * decay (1 / 2) ^ j := by
  classical
  let err l : ℂ := ((if l ≤ j then K l else 0) - m l) * (ρ⁻¹) ^ l
  let B := A * η * decay (1 / 2) ^ j / (1 - decay (1 / 2))
  have hB : 0 ≤ B := by
    exact div_nonneg (by positivity [halfRate_pos]) (sub_nonneg.mpr halfRate_lt_one.le)
  have hinv : ‖ρ⁻¹‖ ≤ rootRadius⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ rootRadius_pos hρ
  have herr (l : ℕ) : ‖err l‖ ≤ B * rootRadius ^ l := by
    have hdiff : ‖(if l ≤ j then K l else 0) - m l‖ ≤ B * decay (1 / 8) ^ l := by
      by_cases hl : l ≤ j
      · rw [if_pos hl]
        exact (hK l hl).trans_eq (by dsimp [B]; ring)
      · rw [if_neg hl, zero_sub, norm_neg]
        have hfactor : A * η * decay (1 / 2) ^ j ≤ B := by
          dsimp [B]
          exact le_div_self (by positivity [halfRate_pos]) (sub_pos.mpr halfRate_lt_one)
            (by linarith [halfRate_pos])
        exact (hm l).trans ((mul_le_mul_of_nonneg_left (omittedLag_le (j := j) (l := l) (by omega))
          (mul_nonneg hA hη)).trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hfactor (pow_nonneg (decay_pos _).le _)))
    dsimp only [err]
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (B * decay (1 / 8) ^ l) * rootRadius⁻¹ ^ l :=
        mul_le_mul hdiff (pow_le_pow_left₀ (norm_nonneg _) hinv _) (by positivity)
          (mul_nonneg hB (pow_nonneg (decay_pos _).le _))
      _ = B * rootRadius ^ l := by
        rw [mul_assoc, ← mul_pow, ← div_eq_mul_inv, sourcePath_div_rootRadius]
  have hgeom := (hasSum_geometric_of_lt_one rootRadius_pos.le rootRadius_lt_one).mul_left B
  have herrSum : Summable (fun l => ‖err l‖) :=
    hgeom.summable.of_nonneg_of_le (fun l => norm_nonneg _) herr
  have hfin : HasSum (fun l => (if l ≤ j then K l else 0) * (ρ⁻¹) ^ l)
      (∑ l ∈ range (j + 1), K l * (ρ⁻¹) ^ l) := by
    have hz (l : ℕ) (hl : l ∉ range (j + 1)) :
        (if l ≤ j then K l else 0) * (ρ⁻¹) ^ l = 0 := by
      have hl' : ¬ l ≤ j := by simpa [Nat.lt_succ_iff] using hl
      simp [hl']
    convert (hasSum_sum_of_ne_finset_zero hz : HasSum _ _) using 1
    apply sum_congr rfl
    intro l hl
    simp [Nat.lt_succ_iff.mp (mem_range.mp hl)]
  have hmSum : Summable (fun l => m l * (ρ⁻¹) ^ l) := by
    have heq (l : ℕ) : m l * (ρ⁻¹) ^ l =
        (if l ≤ j then K l else 0) * (ρ⁻¹) ^ l - err l := by
      dsimp [err]
      ring
    simp_rw [heq]
    exact hfin.summable.sub herrSum.of_norm
  have heq : HasSum err
      ((∑ l ∈ range (j + 1), K l * (ρ⁻¹) ^ l) - (∑' l, m l * (ρ⁻¹) ^ l)) := by
    refine (hfin.sub hmSum.hasSum).congr fun l => ?_
    simp only [err, sub_mul]
  rw [← heq.tsum_eq]
  calc
    _ ≤ ∑' l, ‖err l‖ := norm_tsum_le_tsum_norm herrSum
    _ ≤ ∑' l, B * rootRadius ^ l := herrSum.tsum_le_tsum herr hgeom.summable
    _ = _ := by rw [hgeom.tsum_eq]; dsimp [B]; rw [div_mul_eq_div_div]; ring

end TiltedIsing.Impl.Reference.Packet7R1
