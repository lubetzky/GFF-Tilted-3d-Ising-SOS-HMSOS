-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCarryDegree
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledScalarIteration
import Mathlib.Tactic

/-! # Creation-scale grouping on a sampled marked prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Split each retained representative into the
pairless carry from the preceding shell and the newly produced
coefficients. The signed decomposition is exact on every row, hence
also after its active projection. Its creation-scale masses in scalar
units decay at rate `2 ^ (-3 * k / 4)`. All rows, including the ones created
by contractions at the marked vertex alone, are included. The input
mass growth is the one on the actual sampled marked prefix. -/
theorem witnessEndpoint_sampledCreationHistory_of_prefixMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (κ ρ s₀ q : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs₀ : 0 < s₀) (hq : 0 ≤ q)
    (anchor : Q[Γ]) (t : ℕ → ℂ) (m : ℕ → FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (J : ℕ) (ht : ∀ k < J, ‖t k / (Real.sqrt 2 : ℝ)‖ ≤ 1) :
    let s (k : ℕ) := s₀ / (2 : ℝ) ^ k
    let W (k : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s k) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    (∀ k ≤ J, (∑ i, W k i * ‖m k i‖) ≤ q * (7 / 3 : ℝ) ^ k) →
    ∃ born : ℕ → FiniteVolumeBBFSiteWordIndex Γ d → ℂ,
      born 0 = m 0 ∧
      (∀ k i, born (k + 1) i = m (k + 1) i - (t k) ^ (i.1.val + 2) * m k i) ∧
      (∀ j i, m j i = ∑ k ∈ Finset.range (j + 1),
        (∏ a ∈ Finset.Ico k j, t a) ^ (i.1.val + 2) * born k i) ∧
      ∀ k ≤ J, (∑ i, W k i * ‖((s k : ℝ) ^ 2 : ℂ) * born k i‖) ≤
        (3 * s₀ ^ 2 * q) * (2 : ℝ) ^ (-(3 / 4 : ℝ) * k) := by
  intro s W hmass
  let born : ℕ → FiniteVolumeBBFSiteWordIndex Γ d → ℂ
    | 0 => m 0
    | k + 1 => fun i => m (k + 1) i - (t k) ^ (i.1.val + 2) * m k i
  have hborn : ∀ k i, born (k + 1) i = m (k + 1) i - (t k) ^ (i.1.val + 2) * m k i :=
    fun _ _ => rfl
  refine ⟨born, rfl, hborn, ?_, ?_⟩
  · intro j i
    let l := i.1.val + 2
    induction j with
    | zero => simp [born]
    | succ j ih =>
      symm
      rw [Finset.sum_range_succ]
      have hcarry : (∑ k ∈ Finset.range (j + 1),
          (∏ a ∈ Finset.Ico k (j + 1), t a) ^ l * born k i) =
          (t j) ^ l * ∑ k ∈ Finset.range (j + 1),
            (∏ a ∈ Finset.Ico k j, t a) ^ l * born k i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.prod_Ico_succ_top (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_pow]
        ring
      change (_ + (∏ a ∈ Finset.Ico (j + 1) (j + 1), t a) ^ l * born (j + 1) i) = _
      rw [hcarry, ← ih, Finset.Ico_self, Finset.prod_empty, one_pow, one_mul, hborn]
      ring
  · have hs (k : ℕ) : 0 < s k := div_pos hs₀ (by positivity)
    have hW (k : ℕ) (i : FiniteVolumeBBFSiteWordIndex Γ d) : 0 ≤ W k i := by
      unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
      positivity
    have hhalf (k : ℕ) : s (k + 1) = s k / 2 := by
      simp only [s, pow_succ, div_mul_eq_div_div]
    have hMassUnits (k : ℕ) (f : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) :
        (∑ i, W k i * ‖((s k : ℝ) ^ 2 : ℂ) * f i‖) =
          (s k) ^ 2 * (∑ i, W k i * ‖f i‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg (hs k).le]
      ring
    have hmassScaled (k : ℕ) (hk : k ≤ J) :
        (s k) ^ 2 * (∑ i, W k i * ‖m k i‖) ≤ (s₀ ^ 2 * q) * (7 / 12 : ℝ) ^ k := by
      refine (mul_le_mul_of_nonneg_left (hmass k hk) (sq_nonneg _)).trans_eq ?_
      have hscale : (s k) ^ 2 = s₀ ^ 2 / (4 : ℝ) ^ k := by
        change (s₀ / (2 : ℝ) ^ k) ^ 2 = _
        rw [div_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
        norm_num
      calc
        _ = (s₀ ^ 2 * q) * ((7 / 3 : ℝ) ^ k / (4 : ℝ) ^ k) := by rw [hscale]; ring
        _ = _ := by rw [← div_pow]; norm_num
    intro k hk
    rw [hMassUnits]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sampledScalar_rate_le k) (by positivity))
    cases k with
    | zero =>
      refine (hmassScaled 0 (Nat.zero_le J)).trans ?_
      simp only [pow_zero, mul_one]
      nlinarith only [show 0 ≤ s₀ ^ 2 * q by positivity]
    | succ k =>
      have hcarry (i : FiniteVolumeBBFSiteWordIndex Γ d) :
          W (k + 1) i * ‖(t k) ^ (i.1.val + 2) * m k i‖ ≤ 4 * (W k i * ‖m k i‖) := by
        have h := witnessEndpoint_sampledCarryWeight_le Γ κ ρ (s k) hκ hρ (hs k)
          anchor (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) (t k) (m k i)
        dsimp only [W]
        rw [hhalf k]
        refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hW k i) (norm_nonneg _)))
        calc
          _ ≤ (4 : ℝ) * 1 * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_one₀ (norm_nonneg _) (ht k (Nat.lt_of_succ_le hk))) (by norm_num))
              (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num)
          _ = _ := by norm_num
      have hsplit : (∑ i, W (k + 1) i * ‖born (k + 1) i‖) ≤
          (∑ i, W (k + 1) i * ‖m (k + 1) i‖) + 4 * (∑ i, W k i * ‖m k i‖) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        rw [hborn]
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hW (k + 1) i)).trans
          (by rw [mul_add]; exact add_le_add_right (hcarry i) _)
      calc
        _ ≤ (s (k + 1)) ^ 2 * (∑ i, W (k + 1) i * ‖m (k + 1) i‖) +
            (s k) ^ 2 * (∑ i, W k i * ‖m k i‖) := by
          refine (mul_le_mul_of_nonneg_left hsplit (sq_nonneg _)).trans_eq ?_
          rw [hhalf]
          ring
        _ ≤ (s₀ ^ 2 * q) * (7 / 12 : ℝ) ^ (k + 1) + (s₀ ^ 2 * q) * (7 / 12 : ℝ) ^ k :=
          add_le_add (hmassScaled _ hk) (hmassScaled k (Nat.le_of_succ_le hk))
        _ ≤ _ := by
          rw [pow_succ (7 / 12 : ℝ)]
          nlinarith only [show 0 ≤ s₀ ^ 2 * q * (7 / 12 : ℝ) ^ k by positivity]

end TiltedIsing.Impl.Transfer
