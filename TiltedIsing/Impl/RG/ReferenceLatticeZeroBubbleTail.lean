-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroBubbleDecomposition
public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductTail

/-! # Tail estimates for the zero-transfer bubble -/

public section

namespace TiltedIsing.Impl.RG

/-- At zero transfer the shell-pair bubble is symmetric in its shell indices. -/
theorem referenceLatticeFiniteShellPairBubble_zero_swap
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h j : ℤ) (ω : Bool) :
    referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0 =
      referenceLatticeFiniteShellPairBubble χ B hB N j h ω 0 := by
  simp only [referenceLatticeFiniteShellPairBubble, add_zero, mul_comm]

/-- A zero-transfer shell rectangle is supported on pairs at distance at most two. -/
theorem referenceLattice_zeroShellRectangle_eq_near
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (S T : Finset ℤ) (ω : Bool) :
    (∑ h ∈ S, ∑ j ∈ T, referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0) =
      ∑ h ∈ S, ∑ j ∈ T ∩ Finset.Icc (h - 2) (h + 2),
        referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0 := by
  classical
  apply Finset.sum_congr rfl
  intro h hh
  symm
  apply Finset.sum_subset (Finset.inter_subset_left)
  intro j hj hjnot
  apply referenceLatticeFiniteShellPairBubble_zero_of_separated_zeroMomentum
  simp only [Finset.mem_inter, Finset.mem_Icc, not_and] at hjnot
  have hgap := hjnot hj
  omega

/-- Any subrectangle whose first indices lie in a high shell interval has
uniformly small zero-transfer contribution. -/
theorem referenceLattice_compact_zeroShellRectangle_tail_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (l u : ℤ) (ω : Bool)
        (S T : Finset ℤ),
      l ≤ u → u ≤ N → 1 ≤ (2 : ℝ) ^ l * (t * a) →
      S ⊆ Finset.Icc l u →
      ‖∑ h ∈ S, ∑ j ∈ T,
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0‖ ≤
        C * ((2 : ℝ) ^ l * (t * a))⁻¹ := by
  classical
  obtain ⟨a, C, ha, hC, hb⟩ := referenceLattice_compact_nearZeroShell_sum_le χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N l u ω S T hlu hu hl hS
  rw [referenceLattice_zeroShellRectangle_eq_near]
  calc
    _ ≤ ∑ h ∈ S, ∑ j ∈ T ∩ Finset.Icc (h - 2) (h + 2),
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => norm_sum_le _ _)
    _ ≤ ∑ h ∈ Finset.Icc l u, ∑ j ∈ Finset.Icc (h - 2) (h + 2),
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0‖ := by
      calc
        _ ≤ ∑ h ∈ S, ∑ j ∈ Finset.Icc (h - 2) (h + 2),
            ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0‖ := by
          apply Finset.sum_le_sum
          intro h hh
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (by intro j hj hjnot; exact norm_nonneg _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS
          (by intro h hh hhnot; exact Finset.sum_nonneg (by intros; exact norm_nonneg _))
    _ ≤ _ := hb B hBK t ht hB N l u ω hlu hu hl

/-- The outer blocks of a nested zero-transfer shell rectangle have a common
geometric tail bound, uniform over the compact shape family. -/
theorem referenceLattice_compact_zeroShellRectangle_sub_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N H : ℕ) (M : ℤ) (ω : Bool),
      H < N → 1 ≤ (2 : ℝ) ^ ((H : ℤ) + 1) * (t * a) →
      ‖(∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
          ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
            referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0) -
        (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
          ∑ j ∈ Finset.Icc (M + 1) (H : ℤ),
            referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0)‖ ≤
        2 * C * ((2 : ℝ) ^ ((H : ℤ) + 1) * (t * a))⁻¹ := by
  classical
  obtain ⟨a, C, ha, hC, hb⟩ := referenceLattice_compact_zeroShellRectangle_tail_le χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N H M ω hHN hscale
  let A := Finset.Icc (M + 1) (H : ℤ)
  let E := Finset.Icc (M + 1) (N : ℤ)
  have hAE : A ⊆ E := by
    intro x hx
    simp only [A, E, Finset.mem_Icc] at *
    omega
  have hsub : E \ A ⊆ Finset.Icc ((H : ℤ) + 1) (N : ℤ) := by
    intro x hx
    simp only [E, A, Finset.mem_sdiff, Finset.mem_Icc, not_and] at hx ⊢
    omega
  have hle : (H : ℤ) + 1 ≤ N := by omega
  have hrow := hb B hBK t ht hB N ((H : ℤ) + 1) N ω (E \ A) E hle le_rfl hscale hsub
  have hcol := hb B hBK t ht hB N ((H : ℤ) + 1) N ω (E \ A) A hle le_rfl hscale hsub
  have hswap : (∑ h ∈ A, ∑ j ∈ E \ A,
      referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0) =
      ∑ j ∈ E \ A, ∑ h ∈ A,
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N j h ω 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro h hh
    exact referenceLatticeFiniteShellPairBubble_zero_swap χ (t • B) hB N h j ω
  change ‖(∑ h ∈ E, ∑ j ∈ E, _) - (∑ h ∈ A, ∑ j ∈ A, _)‖ ≤ _
  rw [referenceLattice_shellRectangle_sub A E hAE, hswap]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hrow hcol
    _ = _ := by ring

open Filter
open scoped Topology

/-- The zero-transfer torus bubble has a UV limit at every fixed invertible
period lattice. -/
theorem referenceLatticeTorusBubble_zero_tendsto
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) : ∃ c : ℂ,
      Tendsto (fun N : ℕ => referenceLatticeTorusBubble χ B hB N ω 0) atTop (𝓝 c) := by
  classical
  obtain ⟨M, hM, hrect⟩ := referenceLatticeTorusBubble_exists_shellRectangle χ B hB
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_zeroShellRectangle_sub_le χ {B} isCompact_singleton
      (by simpa using hB)
  have hscale : Tendsto (fun H : ℕ => (2 : ℝ) ^ ((H : ℤ) + 1) * (1 * a)) atTop atTop := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).atTop_mul_const
      (show 0 < 2 * a by positivity)
    convert ht using 1
    ext H
    simp [zpow_add₀, zpow_natCast]
    ring
  have htail : Tendsto (fun H : ℕ => 2 * C *
      ((2 : ℝ) ^ ((H : ℤ) + 1) * (1 * a))⁻¹) atTop (𝓝 0) := by
    simpa using hscale.inv_tendsto_atTop.const_mul (2 * C)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp (hscale.eventually_ge_atTop 1)
  obtain ⟨H₁, hH₁⟩ := Filter.eventually_atTop.mp (htail.eventually (gt_mem_nhds hε))
  refine ⟨max H₀ H₁, ?_⟩
  intro m hm n hn
  have hbound : ∀ H N : ℕ, max H₀ H₁ ≤ H → H < N →
      dist (referenceLatticeTorusBubble χ B hB H ω 0)
        (referenceLatticeTorusBubble χ B hB N ω 0) < ε := by
    intro H N hH hHN
    have ht := hb B (by simp) 1 (by norm_num) (by simpa using hB) N H M ω hHN
      (hH₀ H (le_trans (le_max_left _ _) hH))
    simp only [one_smul] at ht
    rw [hrect N ω 0, hrect H ω 0, ← referenceLattice_zeroShellRectangle_stable χ B hB M H N hHN.le ω]
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt ht (hH₁ H (le_trans (le_max_right _ _) hH))
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact hbound m n hm hmn
  · simp [hmn, hε]
  · rw [dist_comm]; exact hbound n m hn hmn

end TiltedIsing.Impl.RG
