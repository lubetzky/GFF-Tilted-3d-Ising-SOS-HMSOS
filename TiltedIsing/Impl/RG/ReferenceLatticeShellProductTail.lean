-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductBubbleBounds
public import TiltedIsing.Impl.RG.ReferenceLatticeShellLowRegion
import TiltedIsing.Impl.RG.ReferenceDensityMixedBubble

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The zero-transfer contribution of nearby high shell pairs has a summable
geometric tail, uniformly over a compact family of lattice shapes. -/
theorem referenceLattice_compact_nearZeroShell_sum_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (l u : ℤ) (chirality : Bool),
      l ≤ u → u ≤ N → 1 ≤ (2 : ℝ) ^ l * (t * a) →
      (∑ h ∈ Finset.Icc l u, ∑ j ∈ Finset.Icc (h - 2) (h + 2),
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖) ≤
        C * ((2 : ℝ) ^ l * (t * a))⁻¹ := by
  classical
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_zeroShellPair_rapid_bound χ (Finset.Icc (-2) 2)
      (k := 3) (by norm_num) K hK hdet
  let S : ℝ := ∑' n : {n : ℤ × ℤ // n ≠ 0},
    (momentumNorm ((n.1.1 : ℝ), (n.1.2 : ℝ)))⁻¹ ^ 3
  have hS : 0 ≤ S := tsum_nonneg (fun _ => pow_nonneg (inv_nonneg.mpr (momentumNorm_nonneg _)) _)
  refine ⟨a, 10 * C * S, ha, by positivity, ?_⟩
  intro B hBK t ht hB N l u chirality hlu hu hl
  have hpoint : ∀ h ∈ Finset.Icc l u, ∀ j ∈ Finset.Icc (h - 2) (h + 2),
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ ≤
        (C * S / (t * a)) * (2 : ℝ) ^ (-h) := by
    intro h hh j hj
    have hh' := Finset.mem_Icc.mp hh
    have hj' := Finset.mem_Icc.mp hj
    have hscale : 1 ≤ (2 : ℝ) ^ h * (t * a) := by
      refine hl.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact zpow_le_zpow_right₀ (by norm_num) hh'.1
    have hbound := hb B hBK t ht hB N h j (by exact hh'.2.trans hu)
      (by simp only [Finset.mem_Icc]; omega) chirality
    change ‖_‖ ≤ (C / ((2 : ℝ) ^ h * (t * a)) ^ 3) * S at hbound
    have hx : 0 < (2 : ℝ) ^ h * (t * a) := by positivity
    have hxle : (2 : ℝ) ^ h * (t * a) ≤ ((2 : ℝ) ^ h * (t * a)) ^ 3 := by nlinarith [sq_nonneg ((2 : ℝ) ^ h * (t * a) - 1)]
    calc
      _ ≤ (C / ((2 : ℝ) ^ h * (t * a)) ^ 3) * S := hbound
      _ ≤ (C / ((2 : ℝ) ^ h * (t * a))) * S :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC hx hxle) hS
      _ = _ := by rw [zpow_neg]; field_simp
  calc
    _ ≤ ∑ h ∈ Finset.Icc l u, 5 * ((C * S / (t * a)) * (2 : ℝ) ^ (-h)) := by
      apply Finset.sum_le_sum
      intro h hh
      calc
        _ ≤ ∑ _j ∈ Finset.Icc (h - 2) (h + 2),
          (C * S / (t * a)) * (2 : ℝ) ^ (-h) := Finset.sum_le_sum (hpoint h hh)
        _ = _ := by simp [Int.card_Icc, show (h + 2 + 1 - (h - 2)).toNat = 5 by omega]
    _ = (5 * (C * S / (t * a))) * ∑ h ∈ Finset.Icc l u, (2 : ℝ) ^ (-h) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ ≤ (5 * (C * S / (t * a))) * (2 * (2 : ℝ) ^ (-l)) :=
      mul_le_mul_of_nonneg_left (referenceDensityDyadicInverse_sum_Icc_le l u hlu) (by positivity)
    _ = _ := by rw [zpow_neg, mul_inv_rev]; ring

/-- The same tail bound controls sums over arbitrary subsets of nearby pairs. -/
theorem referenceLattice_compact_nearZeroShell_subset_norm_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (l u : ℤ) (chirality : Bool)
        (T : ℤ → Finset ℤ),
      l ≤ u → u ≤ N → 1 ≤ (2 : ℝ) ^ l * (t * a) →
      (∀ h ∈ Finset.Icc l u, T h ⊆ Finset.Icc (h - 2) (h + 2)) →
      ‖∑ h ∈ Finset.Icc l u, ∑ j ∈ T h,
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ ≤
        C * ((2 : ℝ) ^ l * (t * a))⁻¹ := by
  obtain ⟨a, C, ha, hC, hb⟩ := referenceLattice_compact_nearZeroShell_sum_le χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N l u chirality T hlu hu hl hT
  calc
    _ ≤ ∑ h ∈ Finset.Icc l u, ‖∑ j ∈ T h,
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.Icc l u, ∑ j ∈ Finset.Icc (h - 2) (h + 2),
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ := by
      apply Finset.sum_le_sum
      intro h hh
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (hT h hh)
        (by intro i hi hnot; exact norm_nonneg _))
    _ ≤ _ := hb B hBK t ht hB N l u chirality hlu hu hl

/-- Below the transition window, the nearby shell discrepancy inherits the
zero-transfer geometric tail. -/
theorem referenceLattice_compact_nearShell_lowRegion_tail_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (l u : ℤ) (chirality : Bool)
        (p : ℤ × ℤ) (T : ℤ → Finset ℤ),
      0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) →
      l ≤ u → u ≤ N → 1 ≤ (2 : ℝ) ^ l * (t * a) →
      u ≤ referenceLatticeBubbleTransitionScale (t • B) p - 4 →
      (∀ h ∈ Finset.Icc l u, T h ⊆ Finset.Icc (h - 2) (h + 2)) →
      ‖∑ h ∈ Finset.Icc l u, ∑ j ∈ T h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
         referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0)‖ ≤
        C * ((2 : ℝ) ^ l * (t * a))⁻¹ := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_nearZeroShell_subset_norm_le χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N l u chirality p T hp hlu hu hl htrans hT
  rw [referenceLattice_shellDifference_lowRegion_eq_neg_zeroSum χ (t • B) hB N chirality p hp
    (Finset.Icc l u) T
    (by intro h hh; have := (Finset.mem_Icc.mp hh).2; omega)
    (by intro h hh j hj; have hh' := (Finset.mem_Icc.mp hh).2
        have hj' := Finset.mem_Icc.mp (hT h hh hj); omega), norm_neg]
  exact hb B hBK t ht hB N l u chirality T hlu hu hl hT

/-- Below a uniform infrared scale, every shell-pair bubble vanishes. -/
theorem referenceLattice_compact_shellPair_zero_below_gap
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (h j : ℤ) (chirality : Bool) (p : ℤ × ℤ),
      t * (2 : ℝ) ^ h ≤ c →
      referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p = 0 := by
  classical
  obtain ⟨c, hc, hg⟩ := referenceLattice_compact_shellPair_scale_lower K hK hdet
  refine ⟨c, hc, ?_⟩
  intro B hBK t ht χ hB N h j chirality p hh
  let active := (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hB N =>
    referenceLatticeTorusShellCutoff χ (t • B) h (k.1 + p) ≠ 0)) ∩
    (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hB N =>
    referenceLatticeTorusShellCutoff χ (t • B) j k.1 ≠ 0))
  have hempty : active = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hne
    have hlow := hg B hBK t ht χ hB N h j p hne
    have hpow : (2 : ℝ) ^ min h j ≤ (2 : ℝ) ^ h :=
      zpow_le_zpow_right₀ (by norm_num) (min_le_left h j)
    linarith [mul_le_mul_of_nonneg_left hpow ht.le]
  have hb := referenceLatticeFiniteShellPairBubble_norm_le_active_card χ (t • B) hB N h j chirality p
  change ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p‖ ≤
    (referenceLatticeVolume (t • B))⁻¹ * (active.card : ℝ) * _ at hb
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at hb
  exact norm_le_zero_iff.mp hb

end TiltedIsing.Impl.RG
