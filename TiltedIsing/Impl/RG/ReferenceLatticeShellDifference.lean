-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellDifferenceBase

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Separated pairs with a variable lower-shell range contribute uniformly. -/
theorem referenceLattice_compact_separatedShell_variable_blocks_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (a : ℤ) (S : Finset ℤ) (T : ℤ → Finset ℤ)
        (chirality : Bool) (p : ℤ × ℤ),
      (∀ h ∈ S, ∀ h' ∈ T h, a ≤ h' ∧ h' + 3 ≤ h) →
      0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) →
      (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_separatedShell_sum_le K hK hdet hvol
  refine ⟨4 * C, by positivity, ?_⟩
  intro B hBK t ht χ hB N a S T chirality p hT hp
  let W := Finset.Icc (referenceLatticeBubbleTransitionScale (t • B) p - 1)
    (referenceLatticeBubbleTransitionScale (t • B) p + 2)
  have hz : ∀ h ∈ S, h ∉ W →
      (∑ h' ∈ T h, ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖) = 0 := by
    intro h hh hn
    apply Finset.sum_eq_zero
    intro h' hh'
    have hout : h < referenceLatticeBubbleTransitionScale (t • B) p - 1 ∨
        referenceLatticeBubbleTransitionScale (t • B) p + 2 < h := by
      simp only [W, Finset.mem_Icc, not_and_or, not_le] at hn
      exact hn
    rw [referenceLatticeFiniteShellPairBubble_zero_of_gap_outsideTransition χ (t • B) hB N h h' chirality p hp (hT h hh h' hh').2 hout, norm_zero]
  have heq : (∑ h ∈ S, ∑ h' ∈ T h,
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖) =
      ∑ h ∈ S ∩ W, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖ := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro h hh hn
    exact hz h hh (by intro hw; exact hn (Finset.mem_inter.mpr ⟨hh, hw⟩))
  rw [heq]
  calc
    _ ≤ ∑ _h ∈ S ∩ W, C := by
      apply Finset.sum_le_sum
      intro h hh
      have hhS : h ∈ S := (Finset.mem_inter.mp hh).1
      by_cases hempty : T h = ∅
      · simp [hempty, hC.le]
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hab : a ≤ h - 3 := by have := hT h hhS j hj; omega
        apply hb B hBK t ht χ hB N h a (h - 3) (T h) chirality p
        · intro j hj
          apply Finset.mem_Icc.mpr
          have := hT h hhS j hj
          omega
        · exact hab
        · omega
    _ ≤ ∑ _h ∈ W, C := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (by intro i hi hn; exact hC.le)
    _ = 4 * C := by
      simp [W, Int.card_Icc, show (referenceLatticeBubbleTransitionScale (t • B) p + 2 + 1 -
        (referenceLatticeBubbleTransitionScale (t • B) p - 1)).toNat = 4 by omega]

/-- Reverse-ordered separated pairs with a variable lower-shell range contribute uniformly. -/
theorem referenceLattice_compact_reverseSeparatedShell_variable_blocks_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (a : ℤ) (S : Finset ℤ) (T : ℤ → Finset ℤ)
        (chirality : Bool) (p : ℤ × ℤ),
      (∀ h ∈ S, ∀ h' ∈ T h, a ≤ h' ∧ h' + 3 ≤ h) →
      0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) →
      (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_reverseSeparatedShell_sum_le K hK hdet hvol
  refine ⟨4 * C, by positivity, ?_⟩
  intro B hBK t ht χ hB N a S T chirality p hT hp
  let W := Finset.Icc (referenceLatticeBubbleTransitionScale (t • B) p - 1)
    (referenceLatticeBubbleTransitionScale (t • B) p + 2)
  have hz : ∀ h ∈ S, h ∉ W →
      (∑ h' ∈ T h, ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p‖) = 0 := by
    intro h hh hn
    apply Finset.sum_eq_zero
    intro h' hh'
    have hout : h < referenceLatticeBubbleTransitionScale (t • B) p - 1 ∨
        referenceLatticeBubbleTransitionScale (t • B) p + 2 < h := by
      simp only [W, Finset.mem_Icc, not_and_or, not_le] at hn
      exact hn
    rw [referenceLatticeFiniteShellPairBubble_zero_of_reverseGap_outsideTransition χ (t • B) hB N h' h chirality p hp (hT h hh h' hh').2 hout, norm_zero]
  have heq : (∑ h ∈ S, ∑ h' ∈ T h,
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p‖) =
      ∑ h ∈ S ∩ W, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p‖ := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro h hh hn
    exact hz h hh (by intro hw; exact hn (Finset.mem_inter.mpr ⟨hh, hw⟩))
  rw [heq]
  calc
    _ ≤ ∑ _h ∈ S ∩ W, C := by
      apply Finset.sum_le_sum
      intro h hh
      have hhS : h ∈ S := (Finset.mem_inter.mp hh).1
      by_cases hempty : T h = ∅
      · simp [hempty, hC.le]
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hab : a ≤ h - 3 := by have := hT h hhS j hj; omega
        apply hb B hBK t ht χ hB N h a (h - 3) (T h) chirality p
        · intro j hj
          apply Finset.mem_Icc.mpr
          have := hT h hhS j hj
          omega
        · exact hab
        · omega
    _ ≤ ∑ _h ∈ W, C := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (by intro i hi hn; exact hC.le)
    _ = 4 * C := by
      simp [W, Int.card_Icc, show (referenceLatticeBubbleTransitionScale (t • B) p + 2 + 1 -
        (referenceLatticeBubbleTransitionScale (t • B) p - 1)).toNat = 4 by omega]

/-- Both separated orderings of the nonzero-minus-zero shell sum are uniformly bounded. -/
theorem referenceLattice_compact_separatedShellDifference_variable_blocks_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (a : ℤ) (S : Finset ℤ) (T : ℤ → Finset ℤ)
        (chirality : Bool) (p : ℤ × ℤ),
      (∀ h ∈ S, ∀ h' ∈ T h, a ≤ h' ∧ h' + 3 ≤ h) →
      0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) →
      (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖) +
      (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality 0‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_separatedShell_variable_blocks_sum_le K hK hdet hvol
  obtain ⟨D, hD, hd⟩ := referenceLattice_compact_reverseSeparatedShell_variable_blocks_sum_le K hK hdet hvol
  refine ⟨C + D, by positivity, ?_⟩
  intro B hBK t ht χ hB N a S T chirality p hT hp
  have hf : (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖) =
      ∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖ := by
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro h' hh'
    rw [referenceLatticeFiniteShellPairBubble_zero_of_separated_zeroMomentum χ (t • B) hB N h h' chirality (Or.inl (hT h hh h' hh').2), sub_zero]
  have hr : (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality 0‖) =
      ∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p‖ := by
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro h' hh'
    rw [referenceLatticeFiniteShellPairBubble_zero_of_separated_zeroMomentum χ (t • B) hB N h' h chirality (Or.inr (hT h hh h' hh').2), sub_zero]
  rw [hf, hr]
  exact add_le_add (hb B hBK t ht χ hB N a S T chirality p hT hp)
    (hd B hBK t ht χ hB N a S T chirality p hT hp)

/-- A bounded window of nearby shell differences has a uniform contribution. -/
theorem referenceLattice_compact_nearShellDifference_window_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (a : ℤ) (m : ℕ) (S : Finset ℤ) (T : ℤ → Finset ℤ)
        (chirality : Bool) (p : ℤ × ℤ),
      S ⊆ Finset.Icc a (a + m) →
      (∀ h ∈ S, T h ⊆ Finset.Icc (h - 2) (h + 2)) →
      (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖) ≤
        (m + 1 : ℝ) * C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_nearShell_window_sum_le K hK hdet hvol
  refine ⟨2 * C, by positivity, ?_⟩
  intro B hBK t ht χ hB N a m S T chirality p hS hT
  calc
    _ ≤ (∑ h ∈ S, ∑ h' ∈ T h,
          ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖) +
        (∑ h ∈ S, ∑ h' ∈ T h,
          ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro h hh
      apply Finset.sum_le_sum
      intro h' hh'
      exact norm_sub_le _ _
    _ ≤ (m + 1 : ℝ) * C + (m + 1 : ℝ) * C :=
      add_le_add (hb B hBK t ht χ hB N a m S T chirality p hS hT)
        (hb B hBK t ht χ hB N a m S T chirality 0 hS hT)
    _ = _ := by ring

/-- Nonzero integer transfer coordinates have norm at least one. -/
theorem referenceLattice_integerTransfer_norm_lower (p : ℤ × ℤ) (hp : p ≠ 0) :
    1 ≤ momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) := by
  have habs (n : ℤ) (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
    have h : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast h
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := by
      intro h2
      apply hp
      exact Prod.ext h1 h2
    have hc : |(p.2 : ℝ)| ≤ momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) := by
      unfold momentumNorm
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (p.1 : ℝ)]
    exact (habs p.2 h2).trans hc
  · have hc : |(p.1 : ℝ)| ≤ momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) := by
      unfold momentumNorm
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (p.2 : ℝ)]
    exact (habs p.1 h1).trans hc

/-- Nonzero periodic transfers have a common momentum gap over compact shapes. -/
theorem referenceLattice_compact_periodic_momentum_gap
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ K, ∀ p : ℤ × ℤ, p ≠ 0 →
      c ≤ momentumNorm (referenceLatticePeriodicMomentum B p) := by
  have ht : Continuous (fun B : Matrix (Fin 2) (Fin 2) ℝ => B.transpose) := by fun_prop
  obtain ⟨E, hE, hupper⟩ :=
    referenceLattice_compact_uniform_upper_bound (Matrix.transpose '' K) (hK.image ht)
  refine ⟨2 * Real.pi / E, div_pos (by positivity) hE, ?_⟩
  intro B hB p hp
  have hbound := hupper B.transpose ⟨B, hB, rfl⟩ (referenceLatticePeriodicMomentum B p)
  have hcoord : ((p.1 : ℝ), (p.2 : ℝ)) = (2 * Real.pi)⁻¹ •
      referenceLatticeMatrixApply B.transpose (referenceLatticePeriodicMomentum B p) := by
    rw [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply_smul,
      referenceLatticeMatrixApply_mul, referenceLattice_transpose_mul_inv_transpose B (hdet B hB),
      referenceLatticeMatrixApply_one, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hc := referenceLattice_integerTransfer_norm_lower p hp
  rw [hcoord] at hc
  change (1 : ℝ) ≤ momentumNorm
    ((2 * Real.pi)⁻¹ * (referenceLatticeMatrixApply B.transpose
      (referenceLatticePeriodicMomentum B p)).1, (2 * Real.pi)⁻¹ *
      (referenceLatticeMatrixApply B.transpose (referenceLatticePeriodicMomentum B p)).2) at hc
  rw [momentumNorm_scale _ _ (inv_pos.mpr (by positivity))] at hc
  have hp' : 0 < 2 * Real.pi := by positivity
  have hm : 0 ≤ momentumNorm (referenceLatticePeriodicMomentum B p) := momentumNorm_nonneg _
  apply (div_le_iff₀ hE).2
  rw [mul_comm] at hc
  apply (le_mul_inv_iff₀ hp').mp at hc
  nlinarith

/-- Dilation rescales periodic transfer momenta inversely. -/
theorem referenceLatticePeriodicMomentum_dilate
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (t : ℝ) (ht : 0 < t) (p : ℤ × ℤ) :
    referenceLatticePeriodicMomentum (t • B) p =
      t⁻¹ • referenceLatticePeriodicMomentum B p := by
  have hinv : (t • B)⁻¹ = t⁻¹ • B⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ht.ne', one_smul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)]
  rw [referenceLatticePeriodicMomentum, hinv, Matrix.transpose_smul,
    referenceLatticeMatrixApply_smul_matrix, smul_smul,
    referenceLatticePeriodicMomentum, smul_smul]
  congr 1
  ring

/-- The nonzero periodic momentum gap scales inversely with the dilation. -/
theorem referenceLattice_compact_dilated_periodic_momentum_gap
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ p : ℤ × ℤ, p ≠ 0 →
      c / t ≤ momentumNorm (referenceLatticePeriodicMomentum (t • B) p) := by
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_periodic_momentum_gap K hK hdet
  refine ⟨c, hc, ?_⟩
  intro B hB t ht p hp
  rw [referenceLatticePeriodicMomentum_dilate B (hdet B hB) t ht p]
  change c / t ≤ momentumNorm
    (t⁻¹ * (referenceLatticePeriodicMomentum B p).1,
      t⁻¹ * (referenceLatticePeriodicMomentum B p).2)
  rw [momentumNorm_scale _ _ (inv_pos.mpr ht)]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hgap B hB p hp) (inv_nonneg.mpr ht.le)

/-- A uniform offset above the transition scale satisfies the high-shell hypotheses. -/
theorem referenceLattice_compact_transition_highShell_conditions
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ d : ℕ, ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ p : ℤ × ℤ, p ≠ 0 →
      let a := referenceLatticeBubbleTransitionScale (t • B) p + (d : ℤ)
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (a - 4) ∧
        1 ≤ t * (2 : ℝ) ^ (a - 1) := by
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_dilated_periodic_momentum_gap K hK hdet
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n + 5, ?_⟩
  intro B hBK t ht p hp
  let q := momentumNorm (referenceLatticePeriodicMomentum (t • B) p)
  let T := referenceLatticeBubbleTransitionScale (t • B) p
  have hq : 0 < q := (div_pos hc ht).trans_le (hgap B hBK t ht p hp)
  have htrans := referenceLatticeBubbleTransitionScale_brackets (t • B) p hq
  change (2 : ℝ) ^ T ≤ q ∧ q < (2 : ℝ) ^ (T + 1) at htrans
  have hpow : 1 < c * (2 : ℝ) ^ n := by
    have h := mul_lt_mul_of_pos_right hn (pow_pos (show (0 : ℝ) < 2 by norm_num) n)
    simpa [← mul_pow] using h
  have hbase : c ≤ t * (2 : ℝ) ^ (T + 1) := by
    have hg : c ≤ t * q := by
      have h := (div_le_iff₀ ht).mp (hgap B hBK t ht p hp)
      nlinarith
    exact hg.trans (mul_le_mul_of_nonneg_left htrans.2.le ht.le)
  have hscale : (2 : ℝ) ^ (T + 1) * (2 : ℝ) ^ n ≤
      (2 : ℝ) ^ (T + (n : ℤ) + 4) := by
    rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  dsimp only
  change q ≤ (2 : ℝ) ^ ((T + ((n + 5 : ℕ) : ℤ)) - 4) ∧
    1 ≤ t * (2 : ℝ) ^ ((T + ((n + 5 : ℕ) : ℤ)) - 1)
  constructor
  · apply htrans.2.le.trans
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  · have hm := mul_le_mul_of_nonneg_right hbase (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    have hm' : c * (2 : ℝ) ^ n ≤ t * (2 : ℝ) ^ (T + (n : ℤ) + 4) := by
      calc
        _ ≤ (t * (2 : ℝ) ^ (T + 1)) * (2 : ℝ) ^ n := hm
        _ = t * ((2 : ℝ) ^ (T + 1) * (2 : ℝ) ^ n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscale ht.le
    convert hpow.le.trans hm' using 1 <;> congr 2 <;> omega

/-- Nearby shell differences above a uniform transition offset are uniformly bounded. -/
theorem referenceLattice_compact_transition_highShellDifference_norm_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (b : ℤ) (chirality : Bool)
        (p : ℤ × ℤ) (S : ℤ → Finset ℤ), p ≠ 0 →
      let a := referenceLatticeBubbleTransitionScale (t • B) p + (d : ℤ)
      a ≤ b → (∀ h ∈ Finset.Icc a b, S h ⊆ Finset.Icc (h - 2) (h + 2)) →
      ‖∑ h ∈ Finset.Icc a b, ∑ h' ∈ S h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0)‖ ≤ C := by
  obtain ⟨d, hd⟩ := referenceLattice_compact_transition_highShell_conditions K hK hdet
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_nearShellDifference_subset_norm_le χ K hK hdet hvol
  refine ⟨d, C, hC, ?_⟩
  intro B hBK t ht hB N b chirality p S hp
  dsimp only
  intro hab hS
  let a := referenceLatticeBubbleTransitionScale (t • B) p + (d : ℤ)
  have hc := hd B hBK t ht p hp
  change momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (a - 4) ∧
    1 ≤ t * (2 : ℝ) ^ (a - 1) at hc
  have hprod : momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-a) ≤ 1 := by
    calc
      _ ≤ (2 : ℝ) ^ (a - 4) * (2 : ℝ) ^ (-a) :=
        mul_le_mul_of_nonneg_right hc.1 (zpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-4 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
      _ ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hbound := hb B hBK t ht hB N a b chirality p S hab hS hc.1 hc.2
  calc
    _ ≤ C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-a) := hbound
    _ = C * (momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-a)) := by ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hprod hC.le
    _ = C := mul_one _

end TiltedIsing.Impl.RG
