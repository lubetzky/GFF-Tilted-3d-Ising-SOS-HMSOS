-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeMixedBubble
public import TiltedIsing.Impl.RG.ReferenceLatticeShellInfraredWindow

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical

/-- A rectangular sum splits into nearby pairs and the two separated orientations. -/
theorem referenceLattice_shellRectangle_split (A B : Finset ℤ) (f : ℤ → ℤ → ℂ) :
    (∑ h ∈ A, ∑ j ∈ B, f h j) =
      (∑ h ∈ A, ∑ j ∈ B.filter (fun j => h - 2 ≤ j ∧ j ≤ h + 2), f h j) +
      (∑ h ∈ A, ∑ j ∈ B.filter (fun j => j + 3 ≤ h), f h j) +
      (∑ j ∈ B, ∑ h ∈ A.filter (fun h => h + 3 ≤ j), f h j) := by
  classical
  rw [show (∑ j ∈ B, ∑ h ∈ A.filter (fun h => h + 3 ≤ j), f h j) =
      ∑ h ∈ A, ∑ j ∈ B.filter (fun j => h + 3 ≤ j), f h j by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hn : h - 2 ≤ j ∧ j ≤ h + 2
  · have hl : ¬ j + 3 ≤ h := by omega
    have hr : ¬ h + 3 ≤ j := by omega
    simp [hn, hl, hr]
  · by_cases hl : j + 3 ≤ h
    · have hr : ¬ h + 3 ≤ j := by omega
      simp [hn, hl, hr]
      omega
    · have hr : h + 3 ≤ j := by omega
      simp [hn, hl, hr]
      omega

/-- The mixed-cutoff bubble difference is bounded uniformly in the shape, area,
and both lower cutoffs. -/
theorem referenceLattice_compact_mixedBubble_difference_norm_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (M M' : ℤ)
        (chirality : Bool) (p : ℤ × ℤ), p ≠ 0 →
      ‖referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality p -
        referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality 0‖ ≤ C := by
  classical
  obtain ⟨C, hC, hnear⟩ := referenceLattice_compact_nearShellDifference_finite_norm_le χ K hK hdet hvol
  obtain ⟨D, hD, hsep⟩ := referenceLattice_compact_separatedShellDifference_variable_blocks_sum_le K hK hdet hvol
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_dilated_periodic_momentum_gap K hK hdet
  refine ⟨C + 2 * D, by positivity, ?_⟩
  intro B hBK t ht hB N M M' chirality p hp
  let A := Finset.Icc (M + 1) (N : ℤ)
  let E := Finset.Icc (M' + 1) (N : ℤ)
  let f : ℤ → ℤ → ℂ := fun h j =>
    referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality p -
      referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j chirality 0
  have hp' : 0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) :=
    (div_pos hc ht).trans_le (hgap B hBK t ht p hp)
  have hn : ‖∑ h ∈ A, ∑ j ∈ E.filter (fun j => h - 2 ≤ j ∧ j ≤ h + 2), f h j‖ ≤ C := by
    apply hnear B hBK t ht hB N chirality p A _ hp
    · intro h hh
      exact (Finset.mem_Icc.mp hh).2
    · intro h hh j hj
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
  have hl := hsep B hBK t ht χ hB N (M' + 1) A
    (fun h => E.filter (fun j => j + 3 ≤ h)) chirality p
    (by intro h hh j hj; exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, (Finset.mem_filter.mp hj).2⟩) hp'
  have hr := hsep B hBK t ht χ hB N (M + 1) E
    (fun j => A.filter (fun h => h + 3 ≤ j)) chirality p
    (by intro j hj h hh; exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩) hp'
  have hl' : ‖∑ h ∈ A, ∑ j ∈ E.filter (fun j => j + 3 ≤ h), f h j‖ ≤ D := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (by intro h hh; exact norm_sum_le _ _)).trans
    exact le_trans (le_add_of_nonneg_right (by positivity)) hl
  have hr' : ‖∑ j ∈ E, ∑ h ∈ A.filter (fun h => h + 3 ≤ j), f h j‖ ≤ D := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (by intro j hj; exact norm_sum_le _ _)).trans
    exact le_trans (le_add_of_nonneg_left (by positivity)) hr
  rw [referenceLatticeMixedCutoffBubble_eq_sum_shellPairs,
      referenceLatticeMixedCutoffBubble_eq_sum_shellPairs]
  change ‖(∑ h ∈ A, ∑ j ∈ E, _) - (∑ h ∈ A, ∑ j ∈ E, _)‖ ≤ _
  simp only [← Finset.sum_sub_distrib]
  change ‖∑ h ∈ A, ∑ j ∈ E, f h j‖ ≤ _
  rw [referenceLattice_shellRectangle_split]
  calc
    _ ≤ ‖∑ h ∈ A, ∑ j ∈ E.filter (fun j => h - 2 ≤ j ∧ j ≤ h + 2), f h j‖ +
        ‖∑ h ∈ A, ∑ j ∈ E.filter (fun j => j + 3 ≤ h), f h j‖ +
        ‖∑ j ∈ E, ∑ h ∈ A.filter (fun h => h + 3 ≤ j), f h j‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C + 2 * D := by linarith

/-- Periodic momenta on an invertible lattice are unbounded. -/
theorem referenceLattice_periodicMomentum_exists_large
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B ∈ K) (R : ℝ) :
    ∃ p : ℤ × ℤ, p ≠ 0 ∧ R ≤ momentumNorm (referenceLatticePeriodicMomentum B p) := by
  obtain ⟨c, hc, hg⟩ := referenceLattice_compact_periodic_momentum_gap K hK hdet
  obtain ⟨n, hn⟩ := exists_nat_gt (max (R / c) 0)
  have hnpos : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hn)
  have hbase : c ≤ momentumNorm (referenceLatticePeriodicMomentum B (1, 0)) :=
    hg B hB (1, 0) (by decide)
  have hscale : referenceLatticePeriodicMomentum B ((n : ℤ), 0) =
      (n : ℝ) • referenceLatticePeriodicMomentum B (1, 0) := by
    ext <;> simp [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply] <;> ring
  refine ⟨((n : ℤ), 0), by simp [hnpos.ne'], ?_⟩
  rw [hscale]
  change R ≤ momentumNorm ((n : ℝ) * (referenceLatticePeriodicMomentum B (1, 0)).1,
    (n : ℝ) * (referenceLatticePeriodicMomentum B (1, 0)).2)
  rw [momentumNorm_scale _ _ (by positivity)]
  have hnc : R / c < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have := (div_lt_iff₀ hc).mp hnc
  nlinarith

/-- Mixed bubbles are uniformly bounded, including the retained zero-transfer
shape contribution. -/
theorem referenceLattice_compact_mixedBubble_uniformBound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (M M' : ℤ)
        (chirality : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality p‖ ≤ C := by
  obtain ⟨C, hC, hdiff⟩ := referenceLattice_compact_mixedBubble_difference_norm_le χ K hK hdet hvol
  refine ⟨2 * C, by positivity, ?_⟩
  intro B hBK t ht hB N M M' chirality p
  obtain ⟨q, hq, hlarge⟩ := referenceLattice_periodicMomentum_exists_large
    {t • B} isCompact_singleton (by simpa using hB) (t • B) (by simp)
    (2 * (2 : ℝ) ^ ((N : ℤ) + 1))
  have hz : referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality q = 0 := by
    rw [referenceLatticeMixedCutoffBubble_eq_sum_shellPairs]
    apply Finset.sum_eq_zero
    intro h hh
    apply Finset.sum_eq_zero
    intro j hj
    apply referenceLatticeFiniteShellPairBubble_zero_of_largeMomentum
    have hh' : h + 1 ≤ (N : ℤ) + 1 := by have := (Finset.mem_Icc.mp hh).2; omega
    have hj' : j + 1 ≤ (N : ℤ) + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    have h1 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hh'
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj'
    linarith
  have hzero : ‖referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality 0‖ ≤ C := by
    have h := hdiff B hBK t ht hB N M M' chirality q hq
    simpa [hz] using h
  by_cases hp : p = 0
  · simpa [hp] using hzero.trans (by linarith)
  · have h := hdiff B hBK t ht hB N M M' chirality p hp
    have ht' := norm_add_le
      (referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality p -
        referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality 0)
      (referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality 0)
    simp only [sub_add_cancel] at ht'
    linarith

/-- If the lower endpoint cutoff vanishes, the shell band equals the full
ultraviolet propagator. -/
theorem referenceLatticeMixedCutoffPropagator_eq_raw_of_lower_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (M : ℤ) (N : ℕ) (hMN : M ≤ N) (ω : Bool) (k : ℤ × ℤ)
    (hzero : referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0) :
    referenceLatticeMixedCutoffPropagator χ B M N ω k =
      referenceLatticeRawPropagatorMultiplier χ B N ω k := by
  unfold referenceLatticeMixedCutoffPropagator
  let n := ((N : ℤ) - M).toNat
  have hN : M + (n : ℤ) = N := by dsimp [n]; omega
  rw [show (∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
      referenceLatticeTorusShellPropagator χ B h ω k) =
      ∑ i ∈ Finset.range n, referenceLatticeTorusShellPropagator χ B (M + 1 + (i : ℤ)) ω k by
    refine Finset.sum_bij' (fun h _ => (h - (M + 1)).toNat)
      (fun i _ => M + 1 + (i : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      simp only [Finset.mem_range]
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      omega
    · intro i hi
      omega
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      congr 1
      omega]
  rw [referenceLatticeShellPropagator_sum_eq_sub_scalePropagator]
  have he : M + 1 + (n : ℤ) - 1 = N := by omega
  have he' : M + 1 - 1 = M := by omega
  rw [he, he']
  simp only [referenceLatticeScalePropagator, hzero, Complex.ofReal_zero, zero_div, sub_zero]
  simp only [referenceLatticeScaleCutoff, referenceLatticeRawPropagatorMultiplier,
    referenceLatticeCutoffMultiplier, referenceDensityPhysicalCutoffScale, referenceDensityUVScale,
    referenceDensityShellDispersion, referenceLatticeTorusMomentum, zpow_neg, zpow_natCast]

/-- Every invertible torus has a lower scale at which the cutoff vanishes
on all its antiperiodic modes. -/
theorem referenceLattice_exists_vanishing_lower_scale
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∃ M : ℤ, M ≤ 0 ∧ ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0 := by
  obtain ⟨c, hc, hgap⟩ := referenceLattice_compact_momentum_gap {B} isCompact_singleton (by simpa using hB)
  let M : ℤ := min 0 (Int.floor (Real.logb 2 (c / 2)))
  have hpow : (2 : ℝ) ^ M ≤ c / 2 := by
    rw [← Real.rpow_intCast]
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp
    exact (show (M : ℝ) ≤ ⌊Real.logb 2 (c / 2)⌋ from by exact_mod_cast min_le_right (0 : ℤ) _).trans
      (Int.floor_le _)
  refine ⟨M, min_le_left _ _, ?_⟩
  intro k
  unfold referenceLatticeScaleCutoff
  apply χ.chi_zero
  change 2 ≤ momentumNorm ((2 : ℝ) ^ (-M) * (referenceLatticeModeMomentum B k).1,
    (2 : ℝ) ^ (-M) * (referenceLatticeModeMomentum B k).2)
  rw [momentumNorm_scale _ _ (zpow_pos (by norm_num) _), zpow_neg]
  have hq := hgap B (by simp) k
  have hpos : 0 < (2 : ℝ) ^ M := zpow_pos (by norm_num) _
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

/-- The full ultraviolet bubble obeys the same shape-uniform bound as the
mixed shell band. -/
theorem referenceLattice_compact_torusBubble_uniformBound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeTorusBubble χ (t • B) hB N ω p‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_compact_mixedBubble_uniformBound χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N ω p
  obtain ⟨M, hM, hz⟩ := referenceLattice_exists_vanishing_lower_scale χ (t • B) hB
  have hMN : M ≤ (N : ℤ) := hM.trans (Int.natCast_nonneg N)
  have hp (k : ℤ × ℤ) : referenceLatticeMixedCutoffPropagator χ (t • B) M N ω k =
      referenceLatticeRawPropagatorMultiplier χ (t • B) N ω k :=
    referenceLatticeMixedCutoffPropagator_eq_raw_of_lower_zero χ (t • B) M N hMN ω k (hz k)
  have heq : referenceLatticeMixedCutoffBubble χ (t • B) hB N M M ω p =
      referenceLatticeTorusBubble χ (t • B) hB N ω p := by
    simp only [referenceLatticeMixedCutoffBubble, referenceLatticeTorusBubble, hp]
  rw [← heq]
  exact hbound B hBK t ht hB N M M ω p

end TiltedIsing.Impl.RG
