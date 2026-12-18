-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeMomentumBounds
import TiltedIsing.Impl.RG.ReferenceDensityMixedBubble

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical

/-- A high-scale shell-pair difference is controlled by the number of modes in the
unshifted shell. The two lower bounds apply only to modes in that shell. -/
theorem referenceLatticeFiniteShellPairBubble_sub_zero_le_active_card
    (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
      (N : ℕ) (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ) (R : ℝ),
      0 ≤ R →
      (∀ k : ReferenceLatticeRetainedMode χ B hB N,
        referenceLatticeTorusShellCutoff χ B h' k.1 ≠ 0 →
        (2 : ℝ) ^ (h - 4) ≤ momentumNorm (referenceLatticeModeMomentum B (k.1 + p)) ∧
        (2 : ℝ) ^ (h - 4) ≤ momentumNorm (referenceLatticeModeMomentum B k.1) ∧
        momentumNorm (referenceLatticeModeMomentum B (k.1 + p) -
          referenceLatticeModeMomentum B k.1) ≤ R) →
      ‖referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p -
        referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality 0‖ ≤
      (referenceLatticeVolume B)⁻¹ *
        (((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
          referenceLatticeTorusShellCutoff χ B h' k.1 ≠ 0)).card : ℝ) *
          (C * (2 : ℝ) ^ (-2 * h) * R * (2 : ℝ) ^ (-(h' - 1)))) := by
  obtain ⟨C, hC, hdiff⟩ := referenceLatticeShellProfilePropagator_finiteDifference χ
  refine ⟨C, hC, ?_⟩
  intro B hB N h h' chirality p R hR hlocal
  let active : Finset (ReferenceLatticeRetainedMode χ B hB N) :=
    Finset.univ.filter (fun k => referenceLatticeTorusShellCutoff χ B h' k.1 ≠ 0)
  let D : ℝ := C * (2 : ℝ) ^ (-2 * h) * R * (2 : ℝ) ^ (-(h' - 1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsum : ‖∑ k : ReferenceLatticeRetainedMode χ B hB N,
      (referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) -
       referenceLatticeTorusShellPropagator χ B h chirality k.1) *
       referenceLatticeTorusShellPropagator χ B h' chirality k.1‖ ≤ (active.card : ℝ) * D := by
    calc
      _ ≤ ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          ‖(referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) -
             referenceLatticeTorusShellPropagator χ B h chirality k.1) *
             referenceLatticeTorusShellPropagator χ B h' chirality k.1‖ := norm_sum_le _ _
      _ ≤ ∑ k : ReferenceLatticeRetainedMode χ B hB N, if k ∈ active then D else 0 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases ha : k ∈ active
        · rw [if_pos ha, norm_mul]
          have hn : referenceLatticeTorusShellCutoff χ B h' k.1 ≠ 0 := (Finset.mem_filter.mp ha).2
          obtain ⟨hq, hr, hdist⟩ := hlocal k hn
          have hf := hdiff h chirality (referenceLatticeModeMomentum B (k.1 + p))
            (referenceLatticeModeMomentum B k.1) hq hr
          have hf' : ‖referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) -
              referenceLatticeTorusShellPropagator χ B h chirality k.1‖ ≤
              C * (2 : ℝ) ^ (-2 * h) * R := by
            have hf₀ : ‖referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) -
                referenceLatticeTorusShellPropagator χ B h chirality k.1‖ ≤
                C * (2 : ℝ) ^ (-2 * h) * momentumNorm
                  (referenceLatticeModeMomentum B (k.1 + p) - referenceLatticeModeMomentum B k.1) := by
              simpa [referenceLatticeShellPropagator, referenceLatticeShellProfilePropagator,
                referenceLatticeShellCutoff, referenceLatticeScaleCutoff, referenceLatticeShellProfileCutoff] using hf
            exact hf₀.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
          exact mul_le_mul hf' (referenceLatticeShellPropagator_norm_le χ _ h' chirality k.1)
            (norm_nonneg _) (by positivity)
        · rw [if_neg ha]
          have hz : referenceLatticeTorusShellCutoff χ B h' k.1 = 0 := by
            by_contra hn
            exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          simp [referenceLatticeShellPropagator, hz]
      _ = (active.card : ℝ) * D := by
        change (∑ k ∈ Finset.univ, if k ∈ active then D else 0) = _
        rw [← Finset.sum_filter]
        simp
  unfold referenceLatticeFiniteShellPairBubble
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [add_zero, ← sub_mul]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (referenceLatticeVolume_pos B hB)]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (referenceLatticeVolume_pos B hB).le)

/-- Compact-shape counting turns the finite-mode comparison into a bound in
terms of the shell scale and the dilation. -/
theorem referenceLattice_compact_shellPair_sub_zero_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (h h' : ℤ) (chirality : Bool)
        (p : ℤ × ℤ) (R : ℝ), 0 ≤ R →
      (∀ k : ReferenceLatticeRetainedMode χ (t • B) hB N,
        referenceLatticeTorusShellCutoff χ (t • B) h' k.1 ≠ 0 →
        (2 : ℝ) ^ (h - 4) ≤ momentumNorm (referenceLatticeModeMomentum (t • B) (k.1 + p)) ∧
        (2 : ℝ) ^ (h - 4) ≤ momentumNorm (referenceLatticeModeMomentum (t • B) k.1) ∧
        momentumNorm (referenceLatticeModeMomentum (t • B) (k.1 + p) -
          referenceLatticeModeMomentum (t • B) k.1) ≤ R) →
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖ ≤
      (t ^ 2)⁻¹ * (C * ((t * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) *
        ((2 : ℝ) ^ (-2 * h) * R * (2 : ℝ) ^ (-(h' - 1)))) := by
  obtain ⟨A, hA, hdiff⟩ := referenceLatticeFiniteShellPairBubble_sub_zero_le_active_card χ
  obtain ⟨D, hD, hcount⟩ := referenceLattice_compact_dilated_shiftedBall_count K hK hdet
  refine ⟨D * A, by positivity, ?_⟩
  intro B hBK t ht hB N h h' chirality p R hR hlocal
  have hb := hdiff (t • B) hB N h h' chirality p R hR hlocal
  rw [referenceLatticeVolume_dilate, hvol B hBK, mul_one] at hb
  have hc := referenceLatticeShellActiveModes_card_le χ (t • B) hB N h' 0
  simp only [add_zero] at hc
  have hc' : (((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hB N =>
      referenceLatticeTorusShellCutoff χ (t • B) h' k.1 ≠ 0)).card : ℝ)) ≤
      D * ((t * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) := by
    have hc₀ : (((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ (t • B) hB N =>
        referenceLatticeTorusShellCutoff χ (t • B) h' k.1 ≠ 0)).card : ℝ)) ≤
        ((referenceLatticeShiftedBall (t • B) ((2 : ℝ) ^ (h' + 1))).ncard : ℝ) := by
      exact_mod_cast hc
    exact hc₀.trans (hcount B hBK t ht _ (by positivity)).2
  have hm := mul_le_mul_of_nonneg_right hc' (show 0 ≤
    A * (2 : ℝ) ^ (-2 * h) * R * (2 : ℝ) ^ (-(h' - 1)) by positivity)
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg t))
  calc
    _ ≤ (D * ((t * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1)) *
        (A * (2 : ℝ) ^ (-2 * h) * R * (2 : ℝ) ^ (-(h' - 1))) := hm
    _ = _ := by ring

/-- In the high-scale regime, shell support and a small external momentum provide
all local hypotheses for the compact-shape finite difference estimate. -/
theorem referenceLattice_compact_shellPair_sub_zero_le_of_smallMomentum
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (h h' : ℤ) (chirality : Bool)
        (p : ℤ × ℤ), h ≤ h' + 2 →
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (h - 4) →
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖ ≤
      (t ^ 2)⁻¹ * (C * ((t * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) *
        ((2 : ℝ) ^ (-2 * h) *
          momentumNorm (referenceLatticePeriodicMomentum (t • B) p) *
          (2 : ℝ) ^ (-(h' - 1)))) := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_compact_shellPair_sub_zero_le χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N h h' chirality p hclose hp
  apply hbound B hBK t ht hB N h h' chirality p _ (momentumNorm_nonneg _) 
  intro k hk
  have hs := referenceLatticeShellCutoff_ne_zero_support χ
    (referenceLatticeModeMomentum (t • B)) h' k.1 hk
  have hscale : (2 : ℝ) ^ (h - 3) ≤ (2 : ℝ) ^ (h' - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hdouble : (2 : ℝ) ^ (h - 3) = 2 * (2 : ℝ) ^ (h - 4) := by
    rw [show h - 3 = (h - 4) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hshift : referenceLatticeModeMomentum (t • B) (k.1 + p) -
      referenceLatticeModeMomentum (t • B) k.1 =
        referenceLatticePeriodicMomentum (t • B) p := by
    ext <;> simp [referenceLatticeModeMomentum, referenceLatticePeriodicMomentum,
      referenceLatticeMatrixApply, referenceDensityModeCoordinate] <;> ring
  have htriangle : momentumNorm (referenceLatticeModeMomentum (t • B) k.1) ≤
      momentumNorm (referenceLatticeModeMomentum (t • B) (k.1 + p)) +
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) := by
    have heq : referenceDensityShellDispersion false (referenceLatticeModeMomentum (t • B) k.1) =
        referenceDensityShellDispersion false (referenceLatticeModeMomentum (t • B) (k.1 + p)) -
        referenceDensityShellDispersion false (referenceLatticePeriodicMomentum (t • B) p) := by
      apply Complex.ext <;>
        simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
          referenceLatticeModeMomentum, referenceLatticePeriodicMomentum,
          referenceLatticeMatrixApply, referenceDensityModeCoordinate] <;> ring
    simpa only [referenceDensityShellDispersion_norm] using
      (show ‖referenceDensityShellDispersion false (referenceLatticeModeMomentum (t • B) k.1)‖ ≤
        ‖referenceDensityShellDispersion false (referenceLatticeModeMomentum (t • B) (k.1 + p))‖ +
        ‖referenceDensityShellDispersion false (referenceLatticePeriodicMomentum (t • B) p)‖ by
        rw [heq]; exact norm_sub_le _ _)
  rw [hdouble] at hscale
  constructor
  · linarith [hs.1]
  constructor
  · linarith [hs.1, zpow_pos (by norm_num : (0 : ℝ) < 2) (h - 4)]
  · rw [hshift]

/-- Above the infrared scale, the high-scale comparison is uniform in the dilation. -/
theorem referenceLattice_compact_shellPair_sub_zero_le_of_infrared_scale
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (h h' : ℤ) (chirality : Bool)
        (p : ℤ × ℤ), h ≤ h' + 2 →
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (h - 4) →
      1 ≤ t * (2 : ℝ) ^ (h' + 1) →
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖ ≤
      C * ((2 : ℝ) ^ (h' + 1)) ^ 2 *
        ((2 : ℝ) ^ (-2 * h) *
          momentumNorm (referenceLatticePeriodicMomentum (t • B) p) *
          (2 : ℝ) ^ (-(h' - 1))) := by
  obtain ⟨C, hC, hb⟩ :=
    referenceLattice_compact_shellPair_sub_zero_le_of_smallMomentum χ K hK hdet hvol
  refine ⟨2 * C, by positivity, ?_⟩
  intro B hBK t ht hB N h h' chirality p hclose hp hir
  have hbase := hb B hBK t ht hB N h h' chirality p hclose hp
  have hsquare : 1 ≤ (t * (2 : ℝ) ^ (h' + 1)) ^ 2 := by nlinarith
  have hfactor : 0 ≤ (2 : ℝ) ^ (-2 * h) *
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) *
      (2 : ℝ) ^ (-(h' - 1)) := by
    exact mul_nonneg (mul_nonneg (le_of_lt (zpow_pos (by norm_num) _))
      (momentumNorm_nonneg _)) (le_of_lt (zpow_pos (by norm_num) _))
  have hinequality : (t ^ 2)⁻¹ *
      (C * ((t * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) *
        ((2 : ℝ) ^ (-2 * h) * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) *
          (2 : ℝ) ^ (-(h' - 1)))) ≤
      (t ^ 2)⁻¹ * (C * (2 * (t * (2 : ℝ) ^ (h' + 1)) ^ 2) *
        ((2 : ℝ) ^ (-2 * h) * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) *
          (2 : ℝ) ^ (-(h' - 1)))) := by
    gcongr
    linarith
  refine hbase.trans (hinequality.trans ?_)
  have htne : t ≠ 0 := ne_of_gt ht
  have heq : (t ^ 2)⁻¹ * (C * (2 * (t * (2 : ℝ) ^ (h' + 1)) ^ 2) *
        ((2 : ℝ) ^ (-2 * h) * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) *
          (2 : ℝ) ^ (-(h' - 1)))) =
      2 * C * ((2 : ℝ) ^ (h' + 1)) ^ 2 *
        ((2 : ℝ) ^ (-2 * h) * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) *
          (2 : ℝ) ^ (-(h' - 1))) := by
    field_simp
    <;> ring
  exact le_of_eq heq

/-- The scale factor in the high-scale estimate decays geometrically when the
shell indices are within two scales. -/
theorem referenceLattice_shellDifference_scale_le (h h' : ℤ) (hh' : h' ≤ h + 2) :
    ((2 : ℝ) ^ (h' + 1)) ^ 2 *
      ((2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1))) ≤
      32 * (2 : ℝ) ^ (-h) := by
  have heq : ((2 : ℝ) ^ (h' + 1)) ^ 2 *
      ((2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1))) =
      8 * (2 : ℝ) ^ (h' - 2 * h) := by
    rw [pow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hx : h' + 1 + (h' + 1) + (-2 * h + -(h' - 1)) =
        3 + (h' - 2 * h) := by omega
    rw [hx, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [heq]
  have hpow : (2 : ℝ) ^ (h' - 2 * h) ≤ (2 : ℝ) ^ (-h + 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hscale : (2 : ℝ) ^ (-h + 2) = 4 * (2 : ℝ) ^ (-h) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring
  rw [hscale] at hpow
  nlinarith

/-- Nearby high shells have a dilation-uniform geometric finite-difference bound. -/
theorem referenceLattice_compact_shellPair_sub_zero_geometric
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (h h' : ℤ) (chirality : Bool)
        (p : ℤ × ℤ), h ≤ h' + 2 → h' ≤ h + 2 →
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (h - 4) →
      1 ≤ t * (2 : ℝ) ^ (h' + 1) →
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
        referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖ ≤
      C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-h) := by
  obtain ⟨C, hC, hb⟩ :=
    referenceLattice_compact_shellPair_sub_zero_le_of_infrared_scale χ K hK hdet hvol
  refine ⟨32 * C, by positivity, ?_⟩
  intro B hBK t ht hB N h h' chirality p hclose hclose' hp hir
  have hbase := hb B hBK t ht hB N h h' chirality p hclose hp hir
  have hs := referenceLattice_shellDifference_scale_le h h' hclose'
  have hn := momentumNorm_nonneg (referenceLatticePeriodicMomentum (t • B) p)
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le hn)
  calc
    _ ≤ C * ((2 : ℝ) ^ (h' + 1)) ^ 2 *
        ((2 : ℝ) ^ (-2 * h) * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) *
          (2 : ℝ) ^ (-(h' - 1))) := hbase
    _ = (C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p)) *
        (((2 : ℝ) ^ (h' + 1)) ^ 2 *
          ((2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)))) := by ring
    _ ≤ (C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p)) *
        (32 * (2 : ℝ) ^ (-h)) := hm
    _ = _ := by ring

/-- Summing nearby high-shell differences gives a bound independent of the upper scale. -/
theorem referenceLattice_compact_nearShellDifference_sum_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (a b : ℤ) (chirality : Bool)
        (p : ℤ × ℤ), a ≤ b →
      (∀ h ∈ Finset.Icc a b,
        momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (h - 4)) →
      (∀ h ∈ Finset.Icc a b, ∀ h' ∈ Finset.Icc (h - 2) (h + 2),
        1 ≤ t * (2 : ℝ) ^ (h' + 1)) →
      (∑ h ∈ Finset.Icc a b, ∑ h' ∈ Finset.Icc (h - 2) (h + 2),
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖) ≤
        C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-a) := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_shellPair_sub_zero_geometric χ K hK hdet hvol
  refine ⟨10 * C, by positivity, ?_⟩
  intro B hBK t ht hB N a b chirality p hab hp hir
  have hsum : ∀ h ∈ Finset.Icc a b,
      (∑ h' ∈ Finset.Icc (h - 2) (h + 2),
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖) ≤
        5 * (C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-h)) := by
    intro h hh
    calc
      _ ≤ ∑ _h' ∈ Finset.Icc (h - 2) (h + 2),
          C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-h) := by
        apply Finset.sum_le_sum
        intro h' hh'
        have hmem := Finset.mem_Icc.mp hh'
        exact hb B hBK t ht hB N h h' chirality p (by omega) (by omega) (hp h hh) (hir h hh h' hh')
      _ = _ := by simp [Int.card_Icc, show (h + 2 + 1 - (h - 2)).toNat = 5 by omega]
  calc
    _ ≤ ∑ h ∈ Finset.Icc a b,
        5 * (C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-h)) :=
      Finset.sum_le_sum hsum
    _ = (5 * C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p)) *
        ∑ h ∈ Finset.Icc a b, (2 : ℝ) ^ (-h) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h hh; ring
    _ ≤ (5 * C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p)) *
        (2 * (2 : ℝ) ^ (-a)) :=
      mul_le_mul_of_nonneg_left (referenceDensityDyadicInverse_sum_Icc_le a b hab)
        (mul_nonneg (mul_nonneg (by norm_num) hC.le) (momentumNorm_nonneg _))
    _ = _ := by ring

/-- A single condition at the lowest scale controls the whole nearby high-shell sum. -/
theorem referenceLattice_compact_nearShellDifference_norm_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (a b : ℤ) (chirality : Bool)
        (p : ℤ × ℤ), a ≤ b →
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (a - 4) →
      1 ≤ t * (2 : ℝ) ^ (a - 1) →
      ‖∑ h ∈ Finset.Icc a b, ∑ h' ∈ Finset.Icc (h - 2) (h + 2),
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0)‖ ≤
        C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-a) := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_nearShellDifference_sum_le χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N a b chirality p hab hp hir
  have hp' : ∀ h ∈ Finset.Icc a b,
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (h - 4) := by
    intro h hh
    exact hp.trans (zpow_le_zpow_right₀ (by norm_num) (by have := Finset.mem_Icc.mp hh; omega))
  have hir' : ∀ h ∈ Finset.Icc a b, ∀ h' ∈ Finset.Icc (h - 2) (h + 2),
      1 ≤ t * (2 : ℝ) ^ (h' + 1) := by
    intro h hh h' hh'
    have hpow : (2 : ℝ) ^ (a - 1) ≤ (2 : ℝ) ^ (h' + 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by
        have := Finset.mem_Icc.mp hh
        have := Finset.mem_Icc.mp hh'
        omega)
    exact hir.trans (mul_le_mul_of_nonneg_left hpow ht.le)
  calc
    _ ≤ ∑ h ∈ Finset.Icc a b, ‖∑ h' ∈ Finset.Icc (h - 2) (h + 2),
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0)‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.Icc a b, ∑ h' ∈ Finset.Icc (h - 2) (h + 2),
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖ := by
      apply Finset.sum_le_sum
      intro h hh
      exact norm_sum_le _ _
    _ ≤ _ := hb B hBK t ht hB N a b chirality p hab hp' hir'

/-- The high-shell estimate also applies to arbitrary subsets of the nearby shells. -/
theorem referenceLattice_compact_nearShellDifference_subset_norm_le
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hB : (t • B).det ≠ 0) (N : ℕ) (a b : ℤ) (chirality : Bool)
        (p : ℤ × ℤ) (S : ℤ → Finset ℤ), a ≤ b →
      (∀ h ∈ Finset.Icc a b, S h ⊆ Finset.Icc (h - 2) (h + 2)) →
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (a - 4) →
      1 ≤ t * (2 : ℝ) ^ (a - 1) →
      ‖∑ h ∈ Finset.Icc a b, ∑ h' ∈ S h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0)‖ ≤
        C * momentumNorm (referenceLatticePeriodicMomentum (t • B) p) * (2 : ℝ) ^ (-a) := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_nearShellDifference_sum_le χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N a b chirality p S hab hS hp hir
  have hp' : ∀ h ∈ Finset.Icc a b,
      momentumNorm (referenceLatticePeriodicMomentum (t • B) p) ≤ (2 : ℝ) ^ (h - 4) := by
    intro h hh
    exact hp.trans (zpow_le_zpow_right₀ (by norm_num) (by have := Finset.mem_Icc.mp hh; omega))
  have hir' : ∀ h ∈ Finset.Icc a b, ∀ h' ∈ Finset.Icc (h - 2) (h + 2),
      1 ≤ t * (2 : ℝ) ^ (h' + 1) := by
    intro h hh h' hh'
    apply hir.trans
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply zpow_le_zpow_right₀ (by norm_num)
    have := Finset.mem_Icc.mp hh
    have := Finset.mem_Icc.mp hh'
    omega
  calc
    _ ≤ ∑ h ∈ Finset.Icc a b, ‖∑ h' ∈ S h,
        (referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0)‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.Icc a b, ∑ h' ∈ Finset.Icc (h - 2) (h + 2),
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p -
          referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality 0‖ := by
      apply Finset.sum_le_sum
      intro h hh
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (hS h hh)
        (by intro i hi hnot; exact norm_nonneg _))
    _ ≤ _ := hb B hBK t ht hB N a b chirality p hab hp' hir'

/-- For a fixed upper shell, all sufficiently separated lower shells have a uniform sum. -/
theorem referenceLattice_compact_separatedShell_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (h a b : ℤ) (S : Finset ℤ) (chirality : Bool) (p : ℤ × ℤ),
      S ⊆ Finset.Icc a b → a ≤ b → b + 3 ≤ h →
      (∑ h' ∈ S, ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_shellPair_norm_le K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht χ hB N h a b S chirality p hS hab hgap
  calc
    _ ≤ ∑ h' ∈ S, C * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
      apply Finset.sum_le_sum
      intro h' hh'
      exact hb B hBK t ht χ hB N h h' chirality p
    _ = C * ∑ h' ∈ S, (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by rw [Finset.mul_sum]
    _ ≤ C * (1 / 4) := mul_le_mul_of_nonneg_left
      (referenceDensityDyadicSeparation_sum_subset_le S a b h hS hab hgap) hC.le
    _ ≤ C := by linarith

/-- The dyadic transition index for a nonzero periodic external momentum. -/
noncomputable def referenceLatticeBubbleTransitionScale (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) : ℤ :=
  Int.floor (Real.logb 2 (momentumNorm (referenceLatticePeriodicMomentum B p)))

/-- The transition scale brackets the physical external momentum between consecutive powers of
two. -/
theorem referenceLatticeBubbleTransitionScale_brackets (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ)
    (hp : 0 < momentumNorm (referenceLatticePeriodicMomentum B p)) :
    (2 : ℝ) ^ referenceLatticeBubbleTransitionScale B p ≤
        momentumNorm (referenceLatticePeriodicMomentum B p) ∧
      momentumNorm (referenceLatticePeriodicMomentum B p) <
        (2 : ℝ) ^ (referenceLatticeBubbleTransitionScale B p + 1) := by
  let q := momentumNorm (referenceLatticePeriodicMomentum B p)
  let t := referenceLatticeBubbleTransitionScale B p
  have htlo : (t : ℝ) ≤ Real.logb 2 q := by
    dsimp [t, referenceLatticeBubbleTransitionScale]
    exact Int.floor_le _
  have hthi : Real.logb 2 q < (t : ℝ) + 1 := by
    dsimp [t, referenceLatticeBubbleTransitionScale]
    exact Int.lt_floor_add_one _
  have hpowLoReal : (2 : ℝ) ^ (t : ℝ) ≤ q :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hp).mp htlo
  have hpowHiReal : q < (2 : ℝ) ^ ((t : ℝ) + 1) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hp).mp hthi
  have hpowHiReal' : q < (2 : ℝ) ^ ((↑(t + 1) : ℝ)) := by
    simpa only [Int.cast_add, Int.cast_one] using hpowHiReal
  constructor
  · simpa only [Real.rpow_intCast] using hpowLoReal
  · change q < (2 : ℝ) ^ (t + 1)
    simpa only [Real.rpow_intCast] using hpowHiReal'

/-- A separated active shell pair forces its larger scale into a fixed window around the dyadic
scale of the external momentum. This is the correct support statement behind the separated-shell
sum: distant shell pairs need not vanish for arbitrary external momentum. -/
theorem referenceLatticeShellPair_active_separatedScale_window
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceLatticeTorusShellCutoff χ B h (k + p) ≠ 0)
    (hh' : referenceLatticeTorusShellCutoff χ B h' k ≠ 0)
    (hgap : h' + 3 ≤ h)
    (hp : 0 < momentumNorm (referenceLatticePeriodicMomentum B p)) :
    referenceLatticeBubbleTransitionScale B p - 1 ≤ h ∧
      h ≤ referenceLatticeBubbleTransitionScale B p + 2 := by
  let t := referenceLatticeBubbleTransitionScale B p
  let q := momentumNorm (referenceLatticePeriodicMomentum B p)
  have htrans : (2 : ℝ) ^ t ≤ q ∧ q < (2 : ℝ) ^ (t + 1) := by
    simpa [t, q] using referenceLatticeBubbleTransitionScale_brackets B p hp
  have hlow : (2 : ℝ) ^ (h - 2) < q :=
    referenceLatticeShellPair_active_externalMomentum_ge_of_gap χ B h h' k p hh hh' hgap
  have hupper0 := referenceLatticeShellPair_active_externalMomentum_le χ B h h' k p hh hh'
  have hexp : h' + 1 ≤ h + 1 := by omega
  have hscale : (2 : ℝ) ^ (h' + 1) ≤ (2 : ℝ) ^ (h + 1) :=
    zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) hexp
  have hupper : q < (2 : ℝ) ^ (h + 2) := by
    calc
      q < (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) := hupper0
      _ ≤ (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h + 1) := by gcongr
      _ = (2 : ℝ) ^ (h + 2) := by
        have hz1 : (2 : ℝ) ^ (h + 1) = (2 : ℝ) ^ h * 2 := by
          rw [show h + 1 = h + (1 : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) h 1]
          norm_num
        have hz2 : (2 : ℝ) ^ (h + 2) = (2 : ℝ) ^ h * 4 := by
          rw [show h + 2 = h + (2 : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) h 2]
          norm_num
        rw [hz1, hz2]
        ring
  constructor
  ·
    by_contra hn
    have ht : h + 2 ≤ referenceLatticeBubbleTransitionScale B p := by omega
    have hpows : (2 : ℝ) ^ (h + 2) ≤
        (2 : ℝ) ^ referenceLatticeBubbleTransitionScale B p :=
      zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) ht
    linarith [hupper, htrans.1]
  ·
    by_contra hn
    have ht : referenceLatticeBubbleTransitionScale B p + 1 ≤ h - 2 := by omega
    have hpows : (2 : ℝ) ^ (referenceLatticeBubbleTransitionScale B p + 1) ≤
        (2 : ℝ) ^ (h - 2) :=
      zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) ht
    linarith [hlow, htrans.2]

/-- Two shells below the external transition scale cannot overlap after the momentum shift. -/
theorem referenceLatticeFiniteShellPairBubble_zero_belowTransition
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hp : 0 < momentumNorm (referenceLatticePeriodicMomentum B p))
    (hh : h ≤ referenceLatticeBubbleTransitionScale B p - 2)
    (hh' : h' ≤ referenceLatticeBubbleTransitionScale B p - 2) :
    referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p = 0 := by
  have htrans := referenceLatticeBubbleTransitionScale_brackets B p hp
  have hpowh : (2 : ℝ) ^ (h + 1) ≤
      (2 : ℝ) ^ (referenceLatticeBubbleTransitionScale B p - 1) :=
    zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hpowh' : (2 : ℝ) ^ (h' + 1) ≤
      (2 : ℝ) ^ (referenceLatticeBubbleTransitionScale B p - 1) :=
    zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hdouble : 2 * (2 : ℝ) ^
      (referenceLatticeBubbleTransitionScale B p - 1) =
        (2 : ℝ) ^ referenceLatticeBubbleTransitionScale B p := by
    rw [show referenceLatticeBubbleTransitionScale B p =
        (referenceLatticeBubbleTransitionScale B p - 1) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hradii : (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) ≤
      (2 : ℝ) ^ referenceLatticeBubbleTransitionScale B p := by
    calc
      _ ≤ (2 : ℝ) ^ (referenceLatticeBubbleTransitionScale B p - 1) +
          (2 : ℝ) ^ (referenceLatticeBubbleTransitionScale B p - 1) :=
            add_le_add hpowh hpowh'
      _ = _ := by rw [← two_mul]; exact hdouble
  exact referenceLatticeFiniteShellPairBubble_zero_of_largeMomentum χ B hB N h h'
    chirality p (hradii.trans htrans.1)


/-- Separated shell pairs vanish at zero external momentum in either ordering. -/
theorem referenceLatticeFiniteShellPairBubble_zero_of_separated_zeroMomentum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (hgap : h' + 3 ≤ h ∨ h + 3 ≤ h') :
    referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality 0 = 0 := by
  have hp : momentumNorm (referenceLatticePeriodicMomentum B 0) = 0 := by
    simp [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply,
      momentumNorm]
  rcases hgap with hgap | hgap
  · apply referenceLatticeFiniteShellPairBubble_zero_of_gap_smallMomentum χ B hB N h h' chirality 0 hgap
    rw [hp]
    exact le_of_lt (zpow_pos (by norm_num) _)
  · apply referenceLatticeFiniteShellPairBubble_zero_of_reverseGap_smallMomentum χ B hB N h h' chirality 0 hgap
    rw [hp]
    exact le_of_lt (zpow_pos (by norm_num) _)

/-- Outside the transition window, separated shell-pair bubbles vanish. -/
theorem referenceLatticeFiniteShellPairBubble_zero_of_gap_outsideTransition
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ)
    (hp : 0 < momentumNorm (referenceLatticePeriodicMomentum B p))
    (hgap : h' + 3 ≤ h)
    (hout : h < referenceLatticeBubbleTransitionScale B p - 1 ∨
      referenceLatticeBubbleTransitionScale B p + 2 < h) :
    referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p = 0 := by
  rcases hout with hlo | hhi
  · apply referenceLatticeFiniteShellPairBubble_zero_belowTransition χ B hB N h h' chirality p hp <;> omega
  · apply referenceLatticeFiniteShellPairBubble_zero_of_gap_smallMomentum χ B hB N h h' chirality p hgap
    have htrans := (referenceLatticeBubbleTransitionScale_brackets B p hp).2
    have hpow : (2 : ℝ) ^ (referenceLatticeBubbleTransitionScale B p + 1) ≤
        (2 : ℝ) ^ (h - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (le_of_lt htrans).trans hpow

/-- A separated lower-shell block contributes uniformly over all upper scales. -/
theorem referenceLattice_compact_separatedShell_blocks_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (a b : ℤ) (S : Finset ℤ) (T : ℤ → Finset ℤ)
        (chirality : Bool) (p : ℤ × ℤ),
      a ≤ b → (∀ h ∈ S, T h ⊆ Finset.Icc a b ∧ b + 3 ≤ h) →
      0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) →
      (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_separatedShell_sum_le K hK hdet hvol
  refine ⟨4 * C, by positivity, ?_⟩
  intro B hBK t ht χ hB N a b S T chirality p hab hT hp
  let W := Finset.Icc (referenceLatticeBubbleTransitionScale (t • B) p - 1)
    (referenceLatticeBubbleTransitionScale (t • B) p + 2)
  have hz : ∀ h ∈ S, h ∉ W →
      (∑ h' ∈ T h, ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖) = 0 := by
    intro h hh hn
    apply Finset.sum_eq_zero
    intro h' hh'
    have hgap : h' + 3 ≤ h := by
      have hh' := Finset.mem_Icc.mp ((hT h hh).1 hh')
      have hg := (hT h hh).2
      omega
    have hout : h < referenceLatticeBubbleTransitionScale (t • B) p - 1 ∨
        referenceLatticeBubbleTransitionScale (t • B) p + 2 < h := by
      simp only [W, Finset.mem_Icc, not_and_or, not_le] at hn
      exact hn
    rw [referenceLatticeFiniteShellPairBubble_zero_of_gap_outsideTransition χ (t • B) hB N h h' chirality p hp hgap hout, norm_zero]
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
      exact hb B hBK t ht χ hB N h a b (T h) chirality p (hT h hhS).1 hab (hT h hhS).2
    _ ≤ ∑ _h ∈ W, C := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (by intro i hi hn; exact hC.le)
    _ = 4 * C := by
      simp [W, Int.card_Icc, show (referenceLatticeBubbleTransitionScale (t • B) p + 2 + 1 -
        (referenceLatticeBubbleTransitionScale (t • B) p - 1)).toNat = 4 by omega]

/-- For a fixed upper shell, the reverse ordering has the same geometric bound. -/
theorem referenceLattice_compact_reverseSeparatedShell_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (h a b : ℤ) (S : Finset ℤ) (chirality : Bool) (p : ℤ × ℤ),
      S ⊆ Finset.Icc a b → a ≤ b → b + 3 ≤ h →
      (∑ h' ∈ S, ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_shellPair_norm_le K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht χ hB N h a b S chirality p hS hab hgap
  calc
    _ ≤ ∑ h' ∈ S, C * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
      apply Finset.sum_le_sum
      intro h' hh'
      have heq : (h' - h).natAbs = (h - h').natAbs := by
        rw [show h' - h = -(h - h') by omega, Int.natAbs_neg]
      simpa only [heq] using hb B hBK t ht χ hB N h' h chirality p
    _ = C * ∑ h' ∈ S, (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by rw [Finset.mul_sum]
    _ ≤ C * (1 / 4) := mul_le_mul_of_nonneg_left
      (referenceDensityDyadicSeparation_sum_subset_le S a b h hS hab hgap) hC.le
    _ ≤ C := by linarith

/-- Reverse-ordered separated pairs vanish outside the external-momentum window. -/
theorem referenceLatticeFiniteShellPairBubble_zero_of_reverseGap_outsideTransition
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ)
    (hp : 0 < momentumNorm (referenceLatticePeriodicMomentum B p))
    (hgap : h + 3 ≤ h')
    (hout : h' < referenceLatticeBubbleTransitionScale B p - 1 ∨
      referenceLatticeBubbleTransitionScale B p + 2 < h') :
    referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p = 0 := by
  rcases hout with hlo | hhi
  · apply referenceLatticeFiniteShellPairBubble_zero_belowTransition χ B hB N h h' chirality p hp <;> omega
  · apply referenceLatticeFiniteShellPairBubble_zero_of_reverseGap_smallMomentum χ B hB N h h' chirality p hgap
    have htrans := (referenceLatticeBubbleTransitionScale_brackets B p hp).2
    have hpow : (2 : ℝ) ^ (referenceLatticeBubbleTransitionScale B p + 1) ≤
        (2 : ℝ) ^ (h' - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (le_of_lt htrans).trans hpow

/-- A reverse-ordered separated lower-shell block contributes uniformly over all upper scales. -/
theorem referenceLattice_compact_reverseSeparatedShell_blocks_sum_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (a b : ℤ) (S : Finset ℤ) (T : ℤ → Finset ℤ)
        (chirality : Bool) (p : ℤ × ℤ),
      a ≤ b → (∀ h ∈ S, T h ⊆ Finset.Icc a b ∧ b + 3 ≤ h) →
      0 < momentumNorm (referenceLatticePeriodicMomentum (t • B) p) →
      (∑ h ∈ S, ∑ h' ∈ T h,
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_reverseSeparatedShell_sum_le K hK hdet hvol
  refine ⟨4 * C, by positivity, ?_⟩
  intro B hBK t ht χ hB N a b S T chirality p hab hT hp
  let W := Finset.Icc (referenceLatticeBubbleTransitionScale (t • B) p - 1)
    (referenceLatticeBubbleTransitionScale (t • B) p + 2)
  have hz : ∀ h ∈ S, h ∉ W →
      (∑ h' ∈ T h, ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h' h chirality p‖) = 0 := by
    intro h hh hn
    apply Finset.sum_eq_zero
    intro h' hh'
    have hgap : h' + 3 ≤ h := by
      have hh' := Finset.mem_Icc.mp ((hT h hh).1 hh')
      have hg := (hT h hh).2
      omega
    have hout : h < referenceLatticeBubbleTransitionScale (t • B) p - 1 ∨
        referenceLatticeBubbleTransitionScale (t • B) p + 2 < h := by
      simp only [W, Finset.mem_Icc, not_and_or, not_le] at hn
      exact hn
    rw [referenceLatticeFiniteShellPairBubble_zero_of_reverseGap_outsideTransition χ (t • B) hB N h' h chirality p hp hgap hout, norm_zero]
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
      exact hb B hBK t ht χ hB N h a b (T h) chirality p (hT h hhS).1 hab (hT h hhS).2
    _ ≤ ∑ _h ∈ W, C := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (by intro i hi hn; exact hC.le)
    _ = 4 * C := by
      simp [W, Int.card_Icc, show (referenceLatticeBubbleTransitionScale (t • B) p + 2 + 1 -
        (referenceLatticeBubbleTransitionScale (t • B) p - 1)).toNat = 4 by omega]

/-- A bounded window of nearby shell pairs has a uniform contribution. -/
theorem referenceLattice_compact_nearShell_window_sum_le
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
        ‖referenceLatticeFiniteShellPairBubble χ (t • B) hB N h h' chirality p‖) ≤
        (m + 1 : ℝ) * C := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_compact_shellPair_norm_le K hK hdet hvol
  refine ⟨5 * C, by positivity, ?_⟩
  intro B hBK t ht χ hB N a m S T chirality p hS hT
  have hone : ∀ h h' : ℤ, (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) ≤ 1 := by
    intro h h'
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  calc
    _ ≤ ∑ h ∈ S, ∑ _h' ∈ Finset.Icc (h - 2) (h + 2), C := by
      apply Finset.sum_le_sum
      intro h hh
      calc
        _ ≤ ∑ h' ∈ T h, C := by
          apply Finset.sum_le_sum
          intro h' hh'
          exact (hb B hBK t ht χ hB N h h' chirality p).trans
            (by nlinarith [hone h h'])
        _ ≤ ∑ _h' ∈ Finset.Icc (h - 2) (h + 2), C :=
          Finset.sum_le_sum_of_subset_of_nonneg (hT h hh) (by intro i hi hn; exact hC.le)
    _ = ∑ _h ∈ S, 5 * C := by
      apply Finset.sum_congr rfl
      intro h hh
      simp [Int.card_Icc, show (h + 2 + 1 - (h - 2)).toNat = 5 by omega]
    _ ≤ ∑ _h ∈ Finset.Icc a (a + m), 5 * C :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (by intro i hi hn; positivity)
    _ = (m + 1 : ℝ) * (5 * C) := by
      simp [Int.card_Icc, show (a + (m : ℤ) + 1 - a).toNat = m + 1 by omega]


end TiltedIsing.Impl.RG
