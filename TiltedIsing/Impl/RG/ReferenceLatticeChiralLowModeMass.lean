-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeMomentumBounds
import Mathlib.Tactic

/-! # Retained Fourier multiplier budgets -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The absolute mass of each shell on the retained shifted grid is bounded by
the physical area times its radius, uniformly even below scale zero. -/
theorem referenceLatticeChiralShell_mode_mass_bound
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • S).det ≠ 0)
        (N : ℕ) (h : ℤ) (ω : Bool),
        (∑ k : ReferenceLatticeRetainedMode χ (t • S) hB N,
          ‖referenceLatticeTorusShellPropagator χ (t • S) h ω k.1‖) ≤
          C * referenceLatticeVolume (t • S) * (2 : ℝ) ^ h := by
  classical
  obtain ⟨C, hC, hcount⟩ := referenceLattice_compact_dilated_shiftedBall_count K hK hdet
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_active_shell_scale_lower K hK hdet
  refine ⟨2 * C * (4 + c⁻¹ ^ 2), by positivity, ?_⟩
  intro S hS t ht χ hB N h ω
  let B := t • S
  let active := Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
    referenceLatticeTorusShellCutoff χ B h k.1 ≠ 0)
  let r : ℝ := (2 : ℝ) ^ h
  have hr : 0 < r := by dsimp [r]; positivity
  let g := fun k : ReferenceLatticeRetainedMode χ B hB N =>
    referenceLatticeTorusShellPropagator χ B h ω k.1
  change (∑ k, ‖g k‖) ≤ _
  have hsum : (∑ k, ‖g k‖) = ∑ k ∈ active, ‖g k‖ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hka
    have hz : referenceLatticeTorusShellCutoff χ B h k.1 = 0 := by
      by_contra hn
      exact hka (Finset.mem_filter.mpr ⟨hk, hn⟩)
    simp [g, referenceLatticeShellPropagator, hz]
  rw [hsum]
  by_cases ha : active.Nonempty
  · obtain ⟨k, hk⟩ := ha
    have hg : c < t * r := hgap S hS t ht χ h k.1 (Finset.mem_filter.mp hk).2
    have hscale : (2 : ℝ) ^ (h + 1) = 2 * r := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    have hn : (active.card : ℝ) ≤ C * ((t * (2 * r)) ^ 2 + 1) := by
      have hcard := referenceLatticeShellActiveModes_card_le χ B hB N h (0, 0)
      have he (k : ℤ × ℤ) : k + (0, 0) = k := by ext <;> simp
      simp_rw [he] at hcard
      change active.card ≤ (referenceLatticeShiftedBall B ((2 : ℝ) ^ (h + 1))).ncard at hcard
      have hcardR : (active.card : ℝ) ≤
          ((referenceLatticeShiftedBall B ((2 : ℝ) ^ (h + 1))).ncard : ℝ) := by
        exact_mod_cast hcard
      have hb := (hcount S hS t ht ((2 : ℝ) ^ (h + 1)) (by positivity)).2
      rw [hscale] at hcardR hb
      exact hcardR.trans hb
    have hy : 1 ≤ c⁻¹ ^ 2 * (t * r) ^ 2 := by
      have hy' : 1 ≤ c⁻¹ * (t * r) := by
        rw [← div_eq_inv_mul]
        exact (one_le_div hc).2 hg.le
      nlinarith [sq_nonneg (c⁻¹ * (t * r) - 1)]
    have hn' : (active.card : ℝ) ≤ C * (4 + c⁻¹ ^ 2) * (t * r) ^ 2 := by
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hy)]
    have hg' (k : ReferenceLatticeRetainedMode χ B hB N) : ‖g k‖ ≤ 2 / r := by
      have hh := referenceLatticeShellPropagator_norm_le χ (referenceLatticeModeMomentum B) h ω k.1
      rwa [show -(h - 1) = 1 + -h by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg, ← div_eq_mul_inv] at hh
    calc
      _ ≤ ∑ _ ∈ active, (2 / r) := Finset.sum_le_sum fun k _ => hg' k
      _ = (active.card : ℝ) * (2 / r) := by simp
      _ ≤ (C * (4 + c⁻¹ ^ 2) * (t * r) ^ 2) * (2 / r) :=
        mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by
        rw [referenceLatticeVolume_dilate, hvol S hS, mul_one]
        change _ = _ * t ^ 2 * r
        field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.sum_empty]
    have hv := referenceLatticeVolume_pos B hB
    change 0 ≤ (2 * C * (4 + c⁻¹ ^ 2)) * referenceLatticeVolume B * r
    positivity

/-- The entire scale-zero multiplier has absolute mass bounded by a constant
times the physical area. The negative shells sum geometrically down to the gap. -/
theorem referenceLatticeChiralScaleZero_mode_mass_bound
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • S).det ≠ 0) (N : ℕ) (ω : Bool),
        (∑ k : ReferenceLatticeRetainedMode χ (t • S) hB N,
          ‖referenceLatticeTorusScalePropagator χ (t • S) 0 ω k.1‖) ≤
          C * referenceLatticeVolume (t • S) := by
  classical
  obtain ⟨C, hC, hmass⟩ := referenceLatticeChiralShell_mode_mass_bound K hK hdet hvol
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_dilated_momentum_gap K hK hdet
  refine ⟨2 * C, by positivity, ?_⟩
  intro S hS t ht χ hB N ω
  let B := t • S
  let q := referenceLatticeModeMomentum B
  let V := referenceLatticeVolume B
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (div_pos hc ht) (by norm_num : (0 : ℝ) < 2))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hz (k : ℤ × ℤ) : referenceLatticeScalePropagator χ q (-(n : ℤ)) ω k = 0 := by
    have hk := hgap S hS t ht k
    change c / t ≤ momentumNorm (q k) at hk
    have hp : (2 : ℝ) ^ (n : ℤ) = (2 : ℝ) ^ n := zpow_natCast _ _
    have hn' : 2 < (2 : ℝ) ^ n * (c / t) := by
      rw [div_pow, one_pow] at hn
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have := (div_lt_iff₀ hpos).mp hn
      linarith
    have hf : 2 ≤ momentumNorm (((2 : ℝ) ^ n * (q k).1), ((2 : ℝ) ^ n * (q k).2)) := by
      rw [momentumNorm_scale _ _ (by positivity)]
      exact hn'.le.trans (mul_le_mul_of_nonneg_left hk (by positivity))
    unfold referenceLatticeScalePropagator referenceLatticeScaleCutoff
    rw [neg_neg, hp]
    change (χ.chi (((2 : ℝ) ^ n * (q k).1), ((2 : ℝ) ^ n * (q k).2)) : ℂ) / _ = 0
    rw [χ.chi_zero _ hf, Complex.ofReal_zero, zero_div]
  have htelescope (k : ℤ × ℤ) :
      referenceLatticeScalePropagator χ q 0 ω k =
        ∑ i ∈ Finset.range n, referenceLatticeShellPropagator χ q (-(i : ℤ)) ω k := by
    have htel (m : ℕ) :
        (∑ i ∈ Finset.range m, referenceLatticeShellPropagator χ q (-(i : ℤ)) ω k) =
        referenceLatticeScalePropagator χ q 0 ω k -
          referenceLatticeScalePropagator χ q (-(m : ℤ)) ω k := by
      induction m with
      | zero => simp
      | succ m hm =>
        rw [Finset.sum_range_succ, hm, referenceLatticeShellPropagator,
          referenceLatticeShellCutoff]
        push_cast
        rw [show -(m : ℤ) - 1 = -((m : ℤ) + 1) by omega]
        simp only [referenceLatticeScalePropagator, sub_div]
        abel
    rw [htel, hz k, sub_zero]
  have hgeom (m : ℕ) :
      (∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m hm => rw [Finset.sum_range_succ, hm, pow_succ]; ring
  change (∑ k : ReferenceLatticeRetainedMode χ B hB N,
    ‖referenceLatticeScalePropagator χ q 0 ω k.1‖) ≤ 2 * C * V
  simp_rw [htelescope]
  calc
    _ ≤ ∑ k : ReferenceLatticeRetainedMode χ B hB N, ∑ i ∈ Finset.range n,
        ‖referenceLatticeShellPropagator χ q (-(i : ℤ)) ω k.1‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, C * V * (1 / 2 : ℝ) ^ i := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      simpa only [zpow_neg, zpow_natCast, ← inv_pow, one_div] using
        hmass S hS t ht χ hB N (-(i : ℤ)) ω
    _ ≤ _ := by
      rw [← Finset.mul_sum, hgeom]
      have hV := referenceLatticeVolume_pos B hB
      have h := mul_le_mul_of_nonneg_left
        (sub_le_self 2 (show 0 ≤ 2 * (1 / 2 : ℝ) ^ n by positivity))
        (show 0 ≤ C * V by exact mul_nonneg hC.le hV.le)
      linarith

end TiltedIsing.Impl.RG
