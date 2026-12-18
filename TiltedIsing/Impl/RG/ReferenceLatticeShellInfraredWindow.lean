-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductTail
public import TiltedIsing.Impl.RG.ReferenceLatticeShellDifference

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- A dyadic window of fixed width bridges any two positive infrared scales,
independently of the lattice dilation. -/
theorem referenceLattice_dyadic_infrared_window (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ d : ℤ, d ≤ 0 ∧ ∀ t : ℝ, 0 < t → ∃ l : ℤ,
      1 ≤ (2 : ℝ) ^ l * (t * a) ∧ t * (2 : ℝ) ^ (l + d) ≤ c := by
  obtain ⟨m, hm⟩ := exists_mem_Ico_zpow (show 0 < c * a / 2 by positivity)
    (show (1 : ℝ) < 2 by norm_num)
  let d := min m 0
  have hd : d ≤ 0 := min_le_right _ _
  have hdm : (2 : ℝ) ^ d ≤ c * a / 2 :=
    (zpow_le_zpow_right₀ (by norm_num) (min_le_left m 0)).trans hm.1
  refine ⟨d, hd, ?_⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (show 0 < (t * a)⁻¹ by positivity)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n + 1, ?_⟩
  have hta : 0 < t * a := mul_pos ht ha
  have hupper : (2 : ℝ) ^ (n + 1) ≤ 2 * (t * a)⁻¹ := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num only [zpow_one]
    nlinarith [hn.1]
  constructor
  · have h := mul_le_mul_of_nonneg_right hn.2.le hta.le
    rw [inv_mul_cancel₀ (ne_of_gt hta)] at h
    exact h
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have h := mul_le_mul hupper hdm (zpow_nonneg (by norm_num) _) (by positivity)
    have hinv : (t * a)⁻¹ * (t * a) = 1 := inv_mul_cancel₀ (ne_of_gt hta)
    have hh : t * ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ d) ≤
        t * (2 * (t * a)⁻¹ * (c * a / 2)) := mul_le_mul_of_nonneg_left h ht.le
    nlinarith

/-- A uniformly bounded number of shells can lie between the infrared gap
and the beginning of a prescribed dyadic tail. -/
theorem referenceLattice_compact_infrared_window_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∃ l : ℤ,
      1 ≤ (2 : ℝ) ^ l * (t * a) ∧
      ∀ B ∈ K, ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (S : Finset ℤ) (T : ℤ → Finset ℤ) (chirality : Bool) (p : ℤ × ℤ),
      (∀ h ∈ S, h < l) →
      (∀ h ∈ S, T h ⊆ Finset.Icc (h - 2) (h + 2)) →
      (∑ h ∈ S, ∑ j ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖) ≤ C := by
  classical
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_shellPair_zero_below_gap K hK hdet
  obtain ⟨d, hd, hwindow⟩ := referenceLattice_dyadic_infrared_window a c ha hc
  obtain ⟨C, hC, hbound⟩ := referenceLattice_compact_nearShellDifference_window_sum_le K hK hdet hvol
  let m : ℕ := (-d).toNat
  have hm : (m : ℤ) = -d := Int.toNat_of_nonneg (by omega)
  refine ⟨((m : ℝ) + 1) * C, by positivity, ?_⟩
  intro t ht
  obtain ⟨l, hl, hbelow⟩ := hwindow t ht
  refine ⟨l, hl, ?_⟩
  intro B hBK χ hB N S T chirality p hS hT
  let U := S.filter (fun h => l + d < h)
  have hU : U ⊆ Finset.Icc (l + d + 1) (l + d + 1 + m) := by
    intro h hh
    have hs := Finset.mem_filter.mp hh
    have hh' := hS h hs.1
    simp only [Finset.mem_Icc]
    omega
  have hzero : ∀ h ∈ S, h ∉ U → ∀ j ∈ T h,
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ = 0 := by
    intro h hh hn j hj
    have hle : h ≤ l + d := by
      have : ¬ l + d < h := by simpa [U, hh] using hn
      omega
    have hscale : t * (2 : ℝ) ^ h ≤ c :=
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hle) ht.le).trans hbelow
    rw [hgap B hBK t ht χ hB N h j chirality p hscale,
      hgap B hBK t ht χ hB N h j chirality 0 hscale]
    simp
  calc
    _ = ∑ h ∈ U, ∑ j ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro h hh hn
      exact Finset.sum_eq_zero (hzero h hh hn)
    _ ≤ _ := hbound B hBK t ht χ hB N (l + d + 1) m U T chirality p hU
      (by intro h hh; exact hT h (Finset.mem_filter.mp hh).1)

/-- The full nearby low-region discrepancy is uniformly bounded over compact
families of unit-volume lattice shapes. -/
theorem referenceLattice_compact_nearShell_lowRegion_sum_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (u : ℤ) (chirality : Bool)
        (p : ℤ × ℤ) (S : Finset ℤ) (T : ℤ → Finset ℤ),
      0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) →
      u ≤ N → u ≤ referenceLatticeBubbleTransitionScale (t • B) p - 4 →
      (∀ h ∈ S, h ≤ u) →
      (∀ h ∈ S, T h ⊆ Finset.Icc (h - 2) (h + 2)) →
      ‖∑ h ∈ S, ∑ j ∈ T h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
         referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0)‖ ≤ C := by
  classical
  obtain ⟨a, A, ha, hA, htail⟩ := referenceLattice_compact_nearZeroShell_sum_le χ K hK hdet
  obtain ⟨C, hC, hwindow⟩ := referenceLattice_compact_infrared_window_sum_le K hK hdet hvol a ha
  refine ⟨C + A, by positivity, ?_⟩
  intro B hBK t ht hB N u chirality p S T hp hu htrans hS hT
  obtain ⟨l, hl, hw⟩ := hwindow t ht
  let low := S.filter (fun h => h < l)
  let high := S.filter (fun h => ¬ h < l)
  have hlow := hw B hBK χ hB N low T chirality p
    (by intro h hh; exact (Finset.mem_filter.mp hh).2)
    (by intro h hh; exact hT h (Finset.mem_filter.mp hh).1)
  have hhigh : (∑ h ∈ high, ∑ j ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖) ≤ A := by
    by_cases hlu : l ≤ u
    · have hsub : high ⊆ Finset.Icc l u := by
        intro h hh
        have hh' := Finset.mem_filter.mp hh
        exact Finset.mem_Icc.mpr ⟨by omega, hS h hh'.1⟩
      have hsum : (∑ h ∈ high, ∑ j ∈ T h,
          ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
            referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖) ≤
          ∑ h ∈ Finset.Icc l u, ∑ j ∈ Finset.Icc (h - 2) (h + 2),
            ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ := by
        calc
          _ = ∑ h ∈ high, ∑ j ∈ T h,
              ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ := by
            apply Finset.sum_congr rfl
            intro h hh
            apply Finset.sum_congr rfl
            intro j hj
            have hs := (Finset.mem_filter.mp hh).1
            have hj' := Finset.mem_Icc.mp (hT h hs hj)
            rw [referenceLatticeFiniteShellPairBubble_zero_belowTransition χ (t • B) hB N h j chirality p hp
              (by have := hS h hs; omega) (by have := hS h hs; omega)]
            simp
          _ ≤ ∑ h ∈ high, ∑ j ∈ Finset.Icc (h - 2) (h + 2),
              ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ := by
            apply Finset.sum_le_sum
            intro h hh
            exact Finset.sum_le_sum_of_subset_of_nonneg (hT h (Finset.mem_filter.mp hh).1)
              (by intro j hj hn; exact norm_nonneg _)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (by intro h hh hn; exact Finset.sum_nonneg (by intro j hj; exact norm_nonneg _))
      have hb := htail B hBK t ht hB N l u chirality hlu hu hl
      have hinv : ((2 : ℝ) ^ l * (t * a))⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 hl
      exact hsum.trans (hb.trans (by nlinarith))
    · have hempty : high = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro ⟨h, hh⟩
        have hh' := Finset.mem_filter.mp hh
        have := hS h hh'.1
        omega
      simp [hempty, hA]
  calc
    _ ≤ ∑ h ∈ S, ∑ j ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (by intro h hh; exact norm_sum_le _ _))
    _ = (∑ h ∈ low, ∑ j ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖) +
        (∑ h ∈ high, ∑ j ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖) := by
      symm
      exact Finset.sum_filter_add_sum_filter_not S (fun h => h < l) _
    _ ≤ _ := add_le_add hlow hhigh

/-- The high-shell estimate also applies to an arbitrary finite set of shell
indices, with gaps allowed. -/
theorem referenceLattice_compact_transition_highShellDifference_finite_norm_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (chirality : Bool)
        (p : ℤ × ℤ) (S : Finset ℤ) (T : ℤ → Finset ℤ), p ≠ 0 →
      (∀ h ∈ S, referenceLatticeBubbleTransitionScale (t • B) p + (d : ℤ) ≤ h) →
      (∀ h ∈ S, T h ⊆ Finset.Icc (h - 2) (h + 2)) →
      ‖∑ h ∈ S, ∑ j ∈ T h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
         referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0)‖ ≤ C := by
  classical
  obtain ⟨d, C, hC, hbound⟩ :=
    referenceLattice_compact_transition_highShellDifference_norm_le χ K hK hdet hvol
  refine ⟨d, C, hC, ?_⟩
  intro B hBK t ht hB N chirality p S T hp hS hT
  by_cases hne : S.Nonempty
  · let b := S.max' hne
    let a := referenceLatticeBubbleTransitionScale (t • B) p + (d : ℤ)
    let U : ℤ → Finset ℤ := fun h => if h ∈ S then T h else ∅
    have hab : a ≤ b := hS b (Finset.max'_mem S hne)
    have hsub : S ⊆ Finset.Icc a b := by
      intro h hh
      exact Finset.mem_Icc.mpr ⟨hS h hh, Finset.le_max' S h hh⟩
    have heq : (∑ h ∈ Finset.Icc a b, ∑ j ∈ U h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
         referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0)) =
        ∑ h ∈ S, ∑ j ∈ T h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
         referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0) := by
      calc
        _ = ∑ h ∈ S, ∑ j ∈ U h,
            (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
             referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0) := by
          symm
          apply Finset.sum_subset hsub
          intro h hh hn
          simp [U, hn]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro h hh
          simp [U, hh]
    have hU : ∀ h ∈ Finset.Icc a b, U h ⊆ Finset.Icc (h - 2) (h + 2) := by
      intro h hh
      by_cases hs : h ∈ S
      · simpa [U, hs] using hT h hs
      · simp [U, hs]
    have hb := hbound B hBK t ht hB N b chirality p U hp hab hU
    rwa [heq] at hb
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty, hC.le]

/-- Nearby shell differences are uniformly bounded across the infrared,
transition, and ultraviolet regions. -/
theorem referenceLattice_compact_nearShellDifference_finite_norm_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (chirality : Bool)
        (p : ℤ × ℤ) (S : Finset ℤ) (T : ℤ → Finset ℤ), p ≠ 0 →
      (∀ h ∈ S, h ≤ N) →
      (∀ h ∈ S, T h ⊆ Finset.Icc (h - 2) (h + 2)) →
      ‖∑ h ∈ S, ∑ j ∈ T h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
         referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0)‖ ≤ C := by
  classical
  obtain ⟨A, hA, hlow⟩ := referenceLattice_compact_nearShell_lowRegion_sum_le χ K hK hdet hvol
  obtain ⟨d, D, hD, hhigh⟩ := referenceLattice_compact_transition_highShellDifference_finite_norm_le χ K hK hdet hvol
  obtain ⟨E, hE, hmid⟩ := referenceLattice_compact_nearShellDifference_window_sum_le K hK hdet hvol
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_dilated_periodic_momentum_gap K hK hdet
  refine ⟨A + ((d : ℝ) + 4) * E + D, by positivity, ?_⟩
  intro B hBK t ht hB N chirality p S T hp hN hT
  let q := referenceLatticeBubbleTransitionScale (t • B) p
  let L := S.filter (fun h => h ≤ q - 4)
  let R := S.filter (fun h => ¬ h ≤ q - 4)
  let M := R.filter (fun h => h < q + (d : ℤ))
  let H := R.filter (fun h => ¬ h < q + (d : ℤ))
  let f : ℤ → ℂ := fun h => ∑ j ∈ T h,
    (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
     referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0)
  have hp' : 0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) :=
    (div_pos hc ht).trans_le (hgap B hBK t ht p hp)
  have hL : ‖∑ h ∈ L, f h‖ ≤ A := by
    apply hlow B hBK t ht hB N (min (q - 4) N) chirality p L T hp'
      (min_le_right _ _) (min_le_left _ _)
    · intro h hh
      have hs := Finset.mem_filter.mp hh
      exact le_min hs.2 (hN h hs.1)
    · intro h hh
      exact hT h (Finset.mem_filter.mp hh).1
  have hMsub : M ⊆ Finset.Icc (q - 3) (q - 3 + (d + 3 : ℕ)) := by
    intro h hh
    have hm := Finset.mem_filter.mp hh
    have hr := Finset.mem_filter.mp hm.1
    simp only [Finset.mem_Icc]
    omega
  have hMt : ∀ h ∈ M, T h ⊆ Finset.Icc (h - 2) (h + 2) := by
    intro h hh
    exact hT h (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
  have hM : ‖∑ h ∈ M, f h‖ ≤ ((d : ℝ) + 4) * E := by
    calc
      _ ≤ ∑ h ∈ M, ∑ j ∈ T h,
          ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
            referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (by intro h hh; exact norm_sum_le _ _))
      _ ≤ ((d + 3 : ℕ) + 1 : ℝ) * E :=
        hmid B hBK t ht χ hB N (q - 3) (d + 3) M T chirality p hMsub hMt
      _ = _ := by push_cast; ring
  have hH : ‖∑ h ∈ H, f h‖ ≤ D := by
    apply hhigh B hBK t ht hB N chirality p H T hp
    · intro h hh
      have hh' := (Finset.mem_filter.mp hh).2
      omega
    · intro h hh
      exact hT h (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
  have hsplit : (∑ h ∈ S, f h) = (∑ h ∈ L, f h) + (∑ h ∈ M, f h) + (∑ h ∈ H, f h) := by
    have h1 := Finset.sum_filter_add_sum_filter_not S (fun h => h ≤ q - 4) f
    have h2 := Finset.sum_filter_add_sum_filter_not R (fun h => h < q + (d : ℤ)) f
    change (∑ h ∈ L, f h) + (∑ h ∈ R, f h) = ∑ h ∈ S, f h at h1
    change (∑ h ∈ M, f h) + (∑ h ∈ H, f h) = ∑ h ∈ R, f h at h2
    rw [← h1, ← h2]
    ring
  change ‖∑ h ∈ S, f h‖ ≤ _
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add hL hM) hH))

end TiltedIsing.Impl.RG
